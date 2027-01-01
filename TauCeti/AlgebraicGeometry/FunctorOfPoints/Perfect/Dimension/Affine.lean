/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.LocallyCorepresentable
public import TauCeti.Algebra.Category.CommAlgCat.Perfect.AffineLine
import TauCeti.FieldTheory.Perfect
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis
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

If `B` is a domain, the generic point has the largest transcendence degree, that of `B` over `k`,
and every nonempty open subset contains it. So nonempty open subsets of an integral perfect affine
scheme, for instance of an affine space, have the dimension of the whole scheme.

The computation rests on the following fact: the residue field `κ(P)` of a prime `P` of `B` and its
perfection have the same transcendence degree, and every map from `B` to a perfect field with kernel
`P` factors through the perfection of `κ(P)`.

## Main definitions

* `TauCeti.FunctorOfPoints.Perfect.pointSet.toPrimeSpectrum`: the prime ideal defined by a point of
  `Hom(B, -)`.

## Main results

* `TauCeti.FunctorOfPoints.Perfect.pointSet.toPrimeSpectrum_bijective`: the points of `Hom(B, -)`
  are the prime ideals of `B`.
* `TauCeti.FunctorOfPoints.Perfect.pointSet.trdeg_eq_toENat_trdeg_residueField`: the transcendence
  degree of a point is that of the residue field of the prime ideal.
* `TauCeti.FunctorOfPoints.Perfect.dimension_ι_comp_coyoneda_eq_ringKrullDim`: for `B` of
  finite type, the dimension of `Hom(B, -)` is the Krull dimension of `B`.
* `TauCeti.FunctorOfPoints.Perfect.dimension_eq_toENat_trdeg_of_corepresentableBy`: the dimension
  of a functor corepresented by a domain is the transcendence degree of the domain.
* `TauCeti.FunctorOfPoints.Perfect.dimension_toFunctor_eq_of_exists_ideal`: a nonempty open
  subfunctor of a functor corepresented by a domain has the same dimension.
* `TauCeti.FunctorOfPoints.Perfect.dimension_affineSpace` and
  `TauCeti.FunctorOfPoints.Perfect.dimension_toFunctor_eq_card_of_exists_ideal`: the dimension of
  affine space, and of its nonempty open subfunctors, is the number of coordinates.
* `TauCeti.FunctorOfPoints.Perfect.dimension_affineSpace_of_finite`: the same for finitely many
  coordinates, indexed by a type in any universe.
* `TauCeti.FunctorOfPoints.Perfect.dimension_toFunctor_eq_one_of_forall_mem_iff`: the complement
  of finitely many rational points of the affine line has dimension one.
* `TauCeti.FunctorOfPoints.Perfect.dimension_eq_iSup_ringKrullDim_of_isOpenChart`: the
  dimension of a functor with a covering by open charts.

## References

* [Stacks Project, Lemma 33.20.3](https://stacks.math.columbia.edu/tag/0A21), for the dimension of
  schemes locally of finite type over a field in terms of transcendence degrees.
-/

public section

open CategoryTheory CommAlgCat TauCeti.CommAlgCat Opposite

universe w v u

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

end Points

variable {k : Type u} [Field k] [CharP k p] {B : CommAlgCat.{w} k}

/-- An extension field `κ` of `k` has a perfect extension field `K` which is `p`-radical over it, so
that both have the same transcendence degree over `k`. This is `trdeg_eq_of_isAlgebraic_top` for the
perfect closure of `κ`, as an object of the category of perfect `k`-algebras. -/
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
  exact (trdeg_eq_of_isAlgebraic_top (S := κ) (A := K)).symm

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
theorem pointSet.toPrimeSpectrum_bijective :
    Function.Bijective (toPrimeSpectrum (p := p) (B := B)) := by
  refine ⟨fun x y h ↦ ?_, fun P ↦ ?_⟩
  · obtain ⟨L, hL, (φ : B ⟶ L.obj), rfl⟩ := x.exists_mk_eq
    obtain ⟨M, hM, (ψ : B ⟶ M.obj), rfl⟩ := y.exists_mk_eq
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
  have : CharP k p := x.charP
  obtain ⟨K, hK, φ, hφ, ht, H⟩ := exists_ker_eq_trdeg_eq (p := p) x.toPrimeSpectrum.asIdeal
  have hx : mk hK φ = x := toPrimeSpectrum_bijective.injective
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
  rw [dimension_le_iff, iSup_le_iff, pointSet.toPrimeSpectrum_bijective.surjective.forall]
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
  · have : CharP k p := E.property.charP_base
    exact (dimension_eq_of_equiv
      (fun _ _ ↦ (isPerfectFpAlgebra.{w} (R := k) p).fullyFaithfulι.homEquiv)
      fun _ _ _ _ _ _ ↦ (isPerfectFpAlgebra.{w} (R := k) p).ι.map_comp _ _).trans
        dimension_ι_comp_coyoneda

/-! ### Integral perfect affine schemes and their open subsets -/

section Domain

omit [CharP k p] in
/-- A functor corepresented by `E` has the dimension of `Hom(E, -)`. The functor may take values in
a universe other than that of `E`. -/
theorem dimension_eq_dimension_coyoneda {F : PerfectFpAlgCat.{w} p k ⥤ Type v}
    {E : PerfectFpAlgCat.{w} p k} (h : F.CorepresentableBy E) :
    dimension F = dimension (coyoneda.obj (op E)) :=
  (dimension_eq_of_equiv (fun _ _ ↦ h.homEquiv) fun _ _ _ _ φ f ↦ h.homEquiv_comp φ f).symm

omit [CharP k p] in
/-- If `F` is corepresented by a perfect `k`-algebra `E` which is a domain, the dimension of `F` is
the transcendence degree of `E` over `k`. -/
theorem dimension_eq_toENat_trdeg_of_corepresentableBy {F : PerfectFpAlgCat.{w} p k ⥤ Type v}
    {E : PerfectFpAlgCat.{w} p k} [IsDomain E.obj] (h : F.CorepresentableBy E) :
    dimension F = (Algebra.trdeg k E.obj).toENat := by
  rw [dimension_eq_dimension_coyoneda h, dimension_coyoneda, iSup_toENat_trdeg_residueField]

omit [CharP k p] in
/-- If `F` is corepresented by `E`, a point of `F` given by an injective map from `E` to a perfect
field has at least the transcendence degree of `E` over `k`. -/
theorem pointSet.toENat_trdeg_le_trdeg_mk {F : PerfectFpAlgCat.{w} p k ⥤ Type v}
    {E K : PerfectFpAlgCat.{w} p k} (h : F.CorepresentableBy E) (hK : IsField K.obj) {φ : E ⟶ K}
    (hφ : Function.Injective φ.hom.hom) :
    (Algebra.trdeg k E.obj).toENat ≤ (mk hK (h.homEquiv φ)).trdeg :=
  le_trdeg_iff.2 fun L hL y hy ↦ by
    obtain ⟨M, hM, a, b, hab⟩ := mk_eq_mk_iff.1 hy
    obtain ⟨ψ, rfl⟩ := h.homEquiv.surjective y
    rw [← h.homEquiv_comp, ← h.homEquiv_comp, h.homEquiv.apply_eq_iff_eq] at hab
    let := hK.toField
    have := hM.nontrivial
    have hψ : Function.Injective (ψ ≫ a).hom.hom := hab ▸
      (b.hom.hom : K.obj →+* M.obj).injective.comp hφ
    exact Cardinal.toENat.monotone' (trdeg_le_of_injective ψ.hom.hom (.of_comp hψ))

omit [CharP k p] in
/-- **Nonempty open subsets of an integral affine scheme have full dimension.** Let `F` be
corepresented by a perfect `k`-algebra which is a domain, and `G` a subfunctor of `F` which is open:
for every `x ∈ F(A)` there is an ideal `J` of `A` such that a map `φ : A ⟶ B` carries `x` into
`G(B)` exactly when `φ` sends `J` to the unit ideal. If `G(K)` is not empty for some nonzero `K`,
then `G` has the dimension of `F`. -/
theorem dimension_toFunctor_eq_of_exists_ideal {F : PerfectFpAlgCat.{w} p k ⥤ Type v}
    {E : PerfectFpAlgCat.{w} p k} [IsDomain E.obj] (h : F.CorepresentableBy E) {G : Subfunctor F}
    (hG : ∀ {A : PerfectFpAlgCat.{w} p k} (x : F.obj A), ∃ J : Ideal A.obj,
      ∀ {B : PerfectFpAlgCat.{w} p k} (φ : A ⟶ B),
        F.map φ x ∈ G.obj B ↔ J.map (φ.hom.hom : A.obj →+* B.obj) = ⊤)
    (hne : ∃ K : PerfectFpAlgCat.{w} p k, Nontrivial K.obj ∧ (G.obj K).Nonempty) :
    dimension G.toFunctor = dimension F := by
  have hι : IsFieldwiseEmbedding G.ι := isFieldwiseEmbedding_ι_of_exists_ideal fun x ↦ by
    obtain ⟨J, hJ⟩ := hG x
    exact ⟨⊥, J, fun φ ↦ by rw [hJ, and_iff_right bot_le]⟩
  refine hι.dimension_le.antisymm ?_
  obtain ⟨J, hJ⟩ := hG (h.homEquiv (𝟙 E))
  simp only [← h.homEquiv_comp, Category.id_comp] at hJ
  -- The open subset `G` is the complement of the zero locus of the ideal `J` of `E`, which is not
  -- zero because `G` is not empty. So `G` contains the generic point.
  obtain ⟨a, haJ, ha⟩ : ∃ a ∈ J, a ≠ 0 := by
    obtain ⟨K, hK, x, hx⟩ := hne
    obtain ⟨φ, rfl⟩ := h.homEquiv.surjective x
    refine J.ne_bot_iff.1 fun hJ₀ ↦ bot_ne_top (α := Ideal K.obj) ?_
    rw [← (hJ φ).1 hx, hJ₀, Ideal.map_bot]
  have := E.property.perfectRing
  have := E.property.charP_of_nontrivial
  have : PerfectRing (FractionRing E.obj) p := IsFractionRing.perfectRing E.obj p
  let K : PerfectFpAlgCat.{w} p k := ⟨of k (FractionRing E.obj), isPerfectFpAlgebra_iff.2
    ⟨inferInstanceAs (PerfectRing (FractionRing E.obj) p), by
      rw [← map_natCast (algebraMap E.obj _), E.property.natCast_eq_zero, map_zero]⟩⟩
  have hK : IsField K.obj := Field.toIsField (FractionRing E.obj)
  let η : E ⟶ K := ObjectProperty.homMk (ofHom (IsScalarTower.toAlgHom k E.obj _))
  have hη : Function.Injective η.hom.hom := IsFractionRing.injective E.obj (FractionRing E.obj)
  have hx : h.homEquiv η ∈ G.obj K := (hJ η).2 <| Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_map_of_mem _ haJ) (IsUnit.mk0 (G₀ := FractionRing E.obj) _
      ((map_ne_zero_iff (algebraMap E.obj _) hη).2 ha))
  let y : pointSet G.toFunctor := pointSet.mk hK ⟨_, hx⟩
  rw [dimension_eq_toENat_trdeg_of_corepresentableBy h]
  calc ((Algebra.trdeg k E.obj).toENat : WithBot ℕ∞)
    _ ≤ (pointSet.map G.ι y).trdeg := WithBot.coe_le_coe.2 <| by
      rw [pointSet.map_mk]
      exact pointSet.toENat_trdeg_le_trdeg_mk h hK hη
    _ = y.trdeg := by rw [hι.trdeg_map]
    _ ≤ dimension G.toFunctor := trdeg_le_dimension y

end Domain

/-! ### Affine space -/

section AffineSpace

open PerfectFpAlgCat

variable (V : Type v)

/-- The dimension of affine space over `k`, on perfect `k`-algebras, is the number of
coordinates, which may be infinite. -/
theorem dimension_affineSpace : dimension (affineSpace.{max u v} p k V) = ENat.card V := by
  rw [dimension_eq_dimension_coyoneda (affineSpaceCorepresentableBy p k V),
    dimension_coyoneda_perfection, dimension_ι_comp_coyoneda, iSup_toENat_trdeg_residueField,
    MvPolynomial.trdeg_of_isDomain, Cardinal.toENat_lift, ENat.card]

/-- The dimension of a finite-dimensional affine space over `k` is the number of coordinates. In
contrast to `TauCeti.FunctorOfPoints.Perfect.dimension_affineSpace`, the universe of the index type
is not bounded by that of the algebras. -/
theorem dimension_affineSpace_of_finite [Finite V] :
    dimension (affineSpace.{u} p k V) = ENat.card V := by
  let e := Finite.equivFin V
  rw [ENat.card_congr e, ← dimension_affineSpace.{0} (p := p) (k := k)]
  -- By `affineSpace_map_apply`, maps of algebras act on the coordinates, which `e` relabels.
  exact dimension_eq_of_equiv (fun K _ ↦ e.arrowCongr (.refl K.obj)) fun _ _ _ _ _ _ ↦ rfl

variable {V} in
omit [CharP k p] in
/-- **The dimension of a nonempty open subset of affine space** over `k` is the number of
coordinates. As in `dimension_toFunctor_eq_of_exists_ideal`, open means that for every `x` in the
affine space over `A`, the subset contains the image of `x` along `φ : A ⟶ B` exactly when `φ` sends
a certain ideal `J` of `A` to the unit ideal, and nonempty means that it has a point over some
nonzero `K`. -/
theorem dimension_toFunctor_eq_card_of_exists_ideal {G : Subfunctor (affineSpace.{max u v} p k V)}
    (hG : ∀ {A : PerfectFpAlgCat.{max u v} p k} (x : (affineSpace.{max u v} p k V).obj A),
      ∃ J : Ideal A.obj, ∀ {B : PerfectFpAlgCat.{max u v} p k} (φ : A ⟶ B),
        (affineSpace.{max u v} p k V).map φ x ∈ G.obj B ↔
          J.map (φ.hom.hom : A.obj →+* B.obj) = ⊤)
    (hne : ∃ K : PerfectFpAlgCat.{max u v} p k, Nontrivial K.obj ∧ (G.obj K).Nonempty) :
    dimension G.toFunctor = ENat.card V := by
  have : CharP k p := let ⟨K, _, _⟩ := hne; K.property.charP_base
  have : IsDomain ((perfection p k).obj (of k (MvPolynomial V k))).obj :=
    isDomain_perfection_obj (by simp [Ideal.isPrime_bot])
  rw [dimension_toFunctor_eq_of_exists_ideal (affineSpaceCorepresentableBy p k V) hG hne,
    dimension_affineSpace]

/-- **The complement of finitely many rational points of the affine line has dimension one.** Let
`G` be a subfunctor of the affine line over `k` whose points over every perfect field are the
elements which are not in the finite subset `s` of `k`. Then `G` has dimension one. The points of
`G` over other rings do not matter. -/
theorem dimension_toFunctor_eq_one_of_forall_mem_iff {G : Subfunctor (affineSpace.{u} p k Unit)}
    (s : Finset k) (hG : ∀ T : PerfectFpAlgCat.{u} p k, IsField T.obj → ∀ t : Unit → T.obj,
      t ∈ G.obj T ↔ ∀ c ∈ s, t () ≠ algebraMap k T.obj c) :
    dimension G.toFunctor = 1 := by
  -- The open subfunctor where the product of the differences with the points of `s` is a unit.
  have hmap {S T : PerfectFpAlgCat.{u} p k} (f : S ⟶ T) (t : Unit → S.obj) :
      ∏ c ∈ s, (f.hom.hom (t ()) - algebraMap k T.obj c) =
        f.hom.hom (∏ c ∈ s, (t () - algebraMap k S.obj c)) := by simp
  let U : Subfunctor (affineSpace.{u} p k Unit) :=
    { obj T := {t : Unit → T.obj | IsUnit (∏ c ∈ s, (t () - algebraMap k T.obj c))}
      -- By `affineSpace_map_apply`, `f` acts on the coordinate `t ()`. Membership in `U` means by
      -- definition that the product is a unit.
      map {S T} f t ht := (hmap f t ▸ IsUnit.map f.hom.hom ht :) }
  have hU (T : PerfectFpAlgCat.{u} p k) (hT : IsField T.obj) : G.obj T = U.obj T := by
    let := hT.toField
    ext t
    refine (hG T hT t).trans (.trans ?_ (isUnit_iff_ne_zero (G₀ := T.obj)).symm)
    simp [Finset.prod_eq_zero_iff, sub_eq_zero]
  rw [dimension_toFunctor_eq_of_bijOn (T := U) (𝟙 _) fun T hT ↦ hU T hT ▸ Set.bijOn_id _,
    dimension_toFunctor_eq_card_of_exists_ideal (G := U) (fun {A} (x : Unit → A.obj) ↦
      ⟨Ideal.span {∏ c ∈ s, (x () - algebraMap k A.obj c)}, fun {B} φ ↦ ?_⟩) ?_]
  · simp
  · -- An algebraically closed field is infinite, so it has a point outside of `s`.
    let Ω := AlgebraicClosure k
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (s.map ⟨_, (algebraMap k Ω).injective⟩)
    refine ⟨⟨of k Ω, isPerfectFpAlgebra_iff.2 ⟨inferInstance, CharP.cast_eq_zero Ω p⟩⟩,
      inferInstanceAs (Nontrivial Ω), fun _ ↦ t, ?_⟩
    refine IsUnit.mk0 (G₀ := Ω) _ (Finset.prod_ne_zero_iff.2 fun c hc ↦ sub_ne_zero.2 fun h ↦ ht ?_)
    exact Finset.mem_map.2 ⟨c, hc, h.symm⟩
  · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    -- Again by `affineSpace_map_apply` and the definition of `U`.
    exact iff_of_eq (congrArg IsUnit (hmap φ x))

end AffineSpace

section Charts

variable {k : Type u} [Field k] [CharP k p]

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
