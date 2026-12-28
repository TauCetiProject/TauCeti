/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.LocallyCorepresentable
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.AffineSpace
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.Perfect.IsPRadical.Basic

/-!
# The dimension of perfect affine schemes

Let `k` be a field of characteristic `p` and `B` a `k`-algebra. The functor `Hom(B, -)` on perfect
`k`-algebras is the perfection of `Spec B`. This file computes its points, which are the prime
ideals of `B`, and its dimension, which is the supremum of the transcendence degrees over `k` of the
residue fields of `B`. If `B` is of finite type over `k`, this is the Krull dimension of `B`.
Consequently the dimension of a functor which is covered by open charts, each of them the perfection
of an affine scheme of finite type, is the supremum of the Krull dimensions of these schemes.

The computation rests on the following fact: the residue field `κ(P)` of a prime `P` of `B` and its
perfection have the same transcendence degree, and every map from `B` to a perfect field with kernel
`P` factors through the perfection of `κ(P)`.

## Main definitions

* `TauCeti.FunctorOfPoints.Perfect.pointSet.toPrimeSpectrum`: the prime ideal defined by a point of
  `Hom(B, -)`.

## Main results

* `TauCeti.FunctorOfPoints.Perfect.pointSet.bijective_toPrimeSpectrum`: the points of `Hom(B, -)`
  are the prime ideals of `B`.
* `TauCeti.FunctorOfPoints.Perfect.pointSet.trdeg_eq_toENat_trdeg_residueField`: the transcendence
  degree of a point is that of the residue field of the prime ideal.
* `TauCeti.FunctorOfPoints.Perfect.dimension_ι_comp_coyoneda_eq_ringKrullDim`: for `B` of
  finite type, the dimension of `Hom(B, -)` is the Krull dimension of `B`.
* `TauCeti.FunctorOfPoints.Perfect.dimension_affineSpaceFunctor`: the dimension of affine space is
  the number of coordinates.
* `TauCeti.FunctorOfPoints.Perfect.dimension_eq_iSup_ringKrullDim_of_isOpenChart`: the
  dimension of a functor with a covering by open charts.

## References

* [Stacks Project, Lemma 33.20.3](https://stacks.math.columbia.edu/tag/0A21), for the dimension of
  schemes locally of finite type over a field in terms of transcendence degrees.
-/

public section

open CategoryTheory CommAlgCat TauCeti.CommAlgCat Opposite

universe w u

namespace TauCeti.FunctorOfPoints.Perfect

variable {p : ℕ} [Fact p.Prime]

/-! ### Points and prime ideals -/

section Points

variable {R : Type u} [CommRing R] {B : CommAlgCat.{w} R}

/-- The prime ideal of `B` defined by a point of `Hom(B, -)`: the kernel of any map from `B` to a
perfect field which represents the point. -/
def pointSet.toPrimeSpectrum :
    pointSet ((isPerfectFpAlgebra.{w} (R := R) p).ι ⋙ coyoneda.obj (op B)) → PrimeSpectrum B :=
  pointSet.lift (fun K hK (φ : B ⟶ K.obj) ↦
    ⟨RingHom.ker (φ.hom : B →+* K.obj), let := hK.toField; RingHom.ker_isPrime _⟩)
    fun K L hK hL χ (φ : B ⟶ K.obj) ↦ by
      let := hK.toField
      let := hL.toField
      ext b
      exact map_eq_zero_iff (χ.hom.hom : K.obj →+* L.obj) (RingHom.injective _)

/-- The prime ideal of the point represented by `φ : B ⟶ K` is the kernel of `φ`. -/
@[simp]
theorem pointSet.asIdeal_toPrimeSpectrum_mk {K : PerfectFpAlgCat.{w} p R} (hK : IsField K.obj)
    (φ : B ⟶ K.obj) :
    (toPrimeSpectrum (mk (F := (isPerfectFpAlgebra.{w} (R := R) p).ι ⋙ coyoneda.obj (op B))
      hK φ)).asIdeal = RingHom.ker (φ.hom : B →+* K.obj) :=
  congrArg PrimeSpectrum.asIdeal (lift_mk _ _ _ _)

/-- Every point of an affine scheme is given by a ring map to a perfect field. -/
private theorem pointSet.exists_mk_eq
    (x : pointSet ((isPerfectFpAlgebra.{w} (R := R) p).ι ⋙ coyoneda.obj (op B))) :
    ∃ (K : PerfectFpAlgCat.{w} p R) (hK : IsField K.obj) (φ : B ⟶ K.obj), mk hK φ = x := by
  induction x with | mk K hK φ => exact ⟨K, hK, φ, rfl⟩

end Points

variable {k : Type u} [Field k] [CharP k p] {B : CommAlgCat.{w} k}

/-- An extension field `κ` of `k` has a perfect extension field `K` which is `p`-radical over it, so
that both have the same transcendence degree over `k`. -/
private theorem exists_isPRadical_trdeg_eq (κ : Type w) [Field κ] [Algebra k κ] :
    ∃ (K : PerfectFpAlgCat.{w} p k) (_ : IsField K.obj) (i : κ →ₐ[k] K.obj),
      IsPRadical (i : κ →+* K.obj) p ∧ Algebra.trdeg k K.obj = Algebra.trdeg k κ := by
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k _).injective p
  let K := PerfectClosure κ p
  let i : κ →+* K := PerfectClosure.of _ p
  let _ : Algebra k K := (i.comp (algebraMap k κ)).toAlgebra
  let _ : Algebra κ K := i.toAlgebra
  have : IsScalarTower k κ K := .of_algebraMap_eq fun _ ↦ rfl
  have hi : IsPRadical i p := inferInstance
  have : Algebra.IsAlgebraic κ K :=
    (Algebra.isIntegral_def.2 (IsPRadical.isIntegral i p)).isAlgebraic
  refine ⟨⟨of k K, isPerfectFpAlgebra_iff.2 ⟨inferInstanceAs (PerfectRing K p),
    CharP.cast_eq_zero K p⟩⟩, Field.toIsField K, IsScalarTower.toAlgHom k _ K, hi, ?_⟩
  exact (trdeg_add_eq k κ (A := K)).symm.trans (by rw [trdeg_eq_zero (R := κ), add_zero])

/-- Every prime ideal `P` of `B` is the kernel of a map from `B` to a perfect field `K` with the
transcendence degree of the residue field of `P`, through which all maps from `B` to perfect fields
with kernel `P` factor. -/
private theorem exists_ker_eq_trdeg_eq (P : Ideal B) [P.IsPrime] :
    ∃ (K : PerfectFpAlgCat.{w} p k) (_ : IsField K.obj) (φ : B ⟶ K.obj),
      RingHom.ker (φ.hom : B →+* K.obj) = P ∧
      Algebra.trdeg k K.obj = Algebra.trdeg k P.ResidueField ∧
      ∀ (L : PerfectFpAlgCat.{w} p k) (_ : IsField L.obj) (ψ : B ⟶ L.obj),
        RingHom.ker (ψ.hom : B →+* L.obj) = P → ∃ χ : K ⟶ L, φ ≫ χ.hom = ψ := by
  obtain ⟨K, hK, i, hi, ht⟩ := exists_isPRadical_trdeg_eq (p := p) (k := k) P.ResidueField
  let := hK.toField
  refine ⟨K, hK, ofHom (i.comp (IsScalarTower.toAlgHom k B P.ResidueField)), ?_, ht, ?_⟩
  · ext b
    simp
  · intro L hL ψ hψ
    let := hL.toField
    have := L.property.perfectRing
    have := L.property.charP_of_nontrivial
    let j : P.ResidueField →ₐ[k] L.obj := Ideal.ResidueField.liftₐ P ψ.hom hψ.ge fun b hb ↦
      IsUnit.mk0 _ fun h ↦ hb (hψ.le h)
    have := K.property.charP_of_nontrivial
    have : CharP P.ResidueField p := charP_of_injective_algebraMap (algebraMap k _).injective p
    have hl (x : P.ResidueField) :
        PerfectRing.lift (i : P.ResidueField →+* K.obj) (j : P.ResidueField →+* L.obj) p (i x) =
          j x := PerfectRing.lift_comp_apply ..
    refine ⟨ObjectProperty.homMk (ofHom
      { PerfectRing.lift (i : P.ResidueField →+* K.obj) (j : P.ResidueField →+* L.obj) p with
        commutes' r := ?_ }), ?_⟩
    · simpa using hl (algebraMap k _ r)
    · ext b
      exact (hl _).trans (Ideal.ResidueField.liftₐ_algebraMap ..)

/-- **The points of a perfect affine scheme are prime ideals.** For a field `k` of characteristic
`p` and a `k`-algebra `B`, a point of `Hom(B, -)` is determined by its prime ideal, and every prime
ideal of `B` arises. -/
theorem pointSet.bijective_toPrimeSpectrum :
    Function.Bijective (toPrimeSpectrum (p := p) (B := B)) := by
  refine ⟨fun x y h ↦ ?_, fun P ↦ ?_⟩
  · obtain ⟨L, hL, φ, rfl⟩ := x.exists_mk_eq
    obtain ⟨M, hM, ψ, rfl⟩ := y.exists_mk_eq
    replace h := congrArg PrimeSpectrum.asIdeal h
    rw [asIdeal_toPrimeSpectrum_mk, asIdeal_toPrimeSpectrum_mk] at h
    have : (RingHom.ker (φ.hom : B →+* L.obj)).IsPrime := let := hL.toField; RingHom.ker_isPrime _
    obtain ⟨K, hK, θ, -, -, H⟩ :=
      exists_ker_eq_trdeg_eq (p := p) (RingHom.ker (φ.hom : B →+* L.obj))
    obtain ⟨χ, rfl⟩ := H L hL φ rfl
    obtain ⟨χ', rfl⟩ := H M hM ψ h.symm
    exact (mk_map hK hL χ _).trans (mk_map hK hM χ' _).symm
  · obtain ⟨K, hK, φ, hφ, -⟩ := exists_ker_eq_trdeg_eq (p := p) P.asIdeal
    exact ⟨mk hK φ, PrimeSpectrum.ext ((asIdeal_toPrimeSpectrum_mk hK φ).trans hφ)⟩

omit [CharP k p] in
/-- The transcendence degree of a point of `Hom(B, -)` is the transcendence degree over `k` of the
residue field of the corresponding prime ideal of `B`. -/
theorem pointSet.trdeg_eq_toENat_trdeg_residueField
    (x : pointSet ((isPerfectFpAlgebra.{w} (R := k) p).ι ⋙ coyoneda.obj (op B))) :
    x.trdeg = (Algebra.trdeg k x.toPrimeSpectrum.asIdeal.ResidueField).toENat := by
  -- The field over which `x` is defined has characteristic `p`, so `k` does as well.
  have : CharP k p := by
    obtain ⟨M, hM, -, -⟩ := x.exists_mk_eq
    have := hM.nontrivial
    exact (RingHom.charP_iff _ (algebraMap k M.obj).injective p).2 M.property.charP_of_nontrivial
  obtain ⟨K, hK, φ, hφ, ht, H⟩ := exists_ker_eq_trdeg_eq (p := p) x.toPrimeSpectrum.asIdeal
  have hx : mk hK φ = x := bijective_toPrimeSpectrum.injective
    (PrimeSpectrum.ext ((asIdeal_toPrimeSpectrum_mk hK φ).trans hφ))
  rw [← ht]
  refine le_antisymm (hx ▸ trdeg_mk_le hK _) (le_trdeg_iff.2 fun L hL (ψ : B ⟶ L.obj) hψ ↦ ?_)
  obtain ⟨χ, -⟩ := H L hL ψ (by rw [← hψ, asIdeal_toPrimeSpectrum_mk])
  let := hK.toField
  let := hL.toField
  exact Cardinal.toENat.monotone' (trdeg_le_of_injective χ.hom.hom (RingHom.injective _))

/-- The dimension of `Hom(B, -)` is the supremum of the transcendence degrees over `k` of the
residue fields of `B`. No finiteness of `B` is assumed. -/
theorem dimension_ι_comp_coyoneda :
    dimension ((isPerfectFpAlgebra.{w} (R := k) p).ι ⋙ coyoneda.obj (op B)) =
      ⨆ P : PrimeSpectrum B, ((Algebra.trdeg k P.asIdeal.ResidueField).toENat : WithBot ℕ∞) := by
  refine eq_of_forall_ge_iff fun d ↦ ?_
  rw [dimension_le_iff, iSup_le_iff, pointSet.bijective_toPrimeSpectrum.surjective.forall]
  simp only [pointSet.trdeg_eq_toENat_trdeg_residueField]

/-- **The dimension is the Krull dimension.** For a `k`-algebra `B` of finite type, the dimension of
the functor `Hom(B, -)` on perfect `k`-algebras is the Krull dimension of `B`. -/
theorem dimension_ι_comp_coyoneda_eq_ringKrullDim (B : CommAlgCat.{w} k) [Algebra.FiniteType k B] :
    dimension ((isPerfectFpAlgebra.{w} (R := k) p).ι ⋙ coyoneda.obj (op B)) = ringKrullDim B := by
  rw [dimension_ι_comp_coyoneda, ringKrullDim_eq_iSup_toENat_trdeg_residueField k]

omit [CharP k p] in
/-- The functors corepresented by the perfection of `B` and by `B` have the same dimension. -/
theorem dimension_coyoneda_perfection (B : CommAlgCat.{w} k) :
    dimension (coyoneda.obj (op ((perfection p k).obj B))) =
      dimension ((isPerfectFpAlgebra.{w} (R := k) p).ι ⋙ coyoneda.obj (op B)) :=
  dimension_congr ((perfectionAdjunction p k).compCoyonedaIso.app (op B))

omit [CharP k p] in
/-- The dimension of the functor corepresented by a perfect `k`-algebra `E` is the supremum of the
transcendence degrees over `k` of the residue fields of `E`. -/
theorem dimension_coyoneda (E : PerfectFpAlgCat.{w} p k) :
    dimension (coyoneda.obj (op E)) =
      ⨆ P : PrimeSpectrum E.obj,
        ((Algebra.trdeg k P.asIdeal.ResidueField).toENat : WithBot ℕ∞) := by
  rcases subsingleton_or_nontrivial E.obj with _ | _
  · -- The zero ring has no prime ideals and no maps to a field.
    rw [iSup_of_empty, dimension_eq_bot_iff]
    refine fun K hK ↦ ⟨fun φ : E ⟶ K ↦ ?_⟩
    have := hK.nontrivial
    exact not_subsingleton K.obj (φ.hom.hom : E.obj →+* K.obj).codomain_trivial
  · have := E.property.charP_of_nontrivial
    have : CharP k p := (RingHom.charP_iff _ (algebraMap k E.obj).injective p).2 this
    exact (dimension_eq_of_equiv
      (fun _ _ ↦ (isPerfectFpAlgebra.{w} (R := k) p).fullyFaithfulι.homEquiv)
      fun _ _ _ _ _ _ ↦ (isPerfectFpAlgebra.{w} (R := k) p).ι.map_comp _ _).trans
        dimension_ι_comp_coyoneda

section Charts

variable {k : Type u} [Field k] [CharP k p]

/-- The dimension of affine space over `k`, on perfect `k`-algebras, is the number of
coordinates. -/
theorem dimension_affineSpaceFunctor (V : Type u) [Finite V] :
    dimension ((isPerfectFpAlgebra.{u} (R := k) p).ι ⋙ opOp (CommAlgCat.{u} k) ⋙
      affineSpaceFunctor k V) = Nat.card V := by
  refine (dimension_eq_of_equiv
    (G := (isPerfectFpAlgebra.{u} (R := k) p).ι ⋙ coyoneda.obj (op (of k (MvPolynomial V k))))
    (fun K _ ↦ ((affineSpaceFunctorIsoYoneda k V).app (op (op K.obj))).toEquiv.trans (opEquiv _ _))
    fun _ _ _ _ φ x ↦ congrArg Quiver.Hom.unop
      ((affineSpaceFunctorIsoYoneda k V).hom.naturality_apply φ.hom.op.op x)).trans ?_
  rw [dimension_ι_comp_coyoneda_eq_ringKrullDim]
  exact MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite.trans
    (by rw [ringKrullDim_eq_zero_of_field, zero_add])

/-- **The dimension of a perfect scheme locally of perfectly finite type.** Let `F` be covered on
points over perfect fields by open charts which are perfections of affine schemes `Spec (B i)` of
finite type over `k`. Then the dimension of `F` is the supremum of the Krull dimensions of the
`B i`. -/
theorem dimension_eq_iSup_ringKrullDim_of_isOpenChart {F : PerfectFpAlgCat.{u} p k ⥤ Type u}
    {ι : Sort*} {B : ι → CommAlgCat.{u} k} [∀ i, Algebra.FiniteType k (B i)]
    {x : ∀ i, F.obj ((perfection p k).obj (B i))}
    (hx : ∀ i, IsOpenChart (x i))
    (hcov : ∀ K : PerfectFpAlgCat.{u} p k, IsField K.obj → ∀ y : F.obj K,
      ∃ i, ∃ φ, F.map φ (x i) = y) :
    dimension F = ⨆ i, ringKrullDim (B i) := by
  refine (dimension_eq_iSup (fun i ↦ coyonedaEquiv.symm (x i)) (fun i ↦ (hx i).isFieldwiseEmbedding)
    fun y ↦ ?_).trans (iSup_congr fun i ↦
      (dimension_coyoneda_perfection (B i)).trans (dimension_ι_comp_coyoneda_eq_ringKrullDim (B i)))
  induction y with | mk K hK y =>
  obtain ⟨i, φ, rfl⟩ := hcov K hK y
  exact ⟨i, pointSet.mk hK φ, pointSet.map_mk ..⟩

end Charts

end TauCeti.FunctorOfPoints.Perfect
