/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Frobenius.FiniteField
public import Mathlib.FieldTheory.IsSepClosed
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Frobenius.TwistedStabilizer
import TauCeti.Algebra.HopfAlgebra.Subalgebra.Adjoin
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Connected
import TauCeti.AlgebraicGeometry.Frobenius.FieldPoints
import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Grp
import TauCeti.GroupTheory.FixedSubgroup.Coset

/-!
# Lang's theorem for affine groups which need not be of finite type

Let `k` be a finite field with `q` elements, `K` a separably closed extension of `k`, and
`G = Spec H` a geometrically connected affine group over `k`. Lang's theorem says that the Lang map
`x ↦ x⁻¹ F(x)` of `G(K)` is surjective, where `F` is the `q`-Frobenius. The theorem for group
schemes of finite type is `TauCeti.GroupScheme.exists_inv_mul_qPowerFrobeniusOver_comp_eq`. This
file removes the finiteness hypothesis in the affine case, so that the theorem applies to
proalgebraic groups such as closed subgroups of a positive loop group.

The coordinate ring `H` is the directed union of its finitely generated Hopf subalgebras `A`. The
solutions `x` of `x⁻¹ F(x) = y` in the corresponding quotients of `G` form an inverse system of
sets, which are nonempty by the finite type case and finite because the Lang map has finite fibres.
So the inverse limit is nonempty.

As in the finite type case, it follows that a coset of a geometrically connected closed subgroup
which is stable under `F` contains a rational point: the torsor of such a coset is trivial. This
holds for points over any domain, since the coset can be compared with its extension to an
algebraically closed field.

## Main results

* `TauCeti.FiniteField.exists_inv_mul_frobeniusPoints_eq`: Lang's theorem for a geometrically
  connected affine group over a finite field.
* `TauCeti.FiniteField.exists_mem_quotientPointsSubgroup_inv_mul_frobeniusPoints_eq`: Lang's
  theorem for a geometrically connected closed subgroup, on points of the ambient group.
* `TauCeti.FiniteField.exists_inv_mul_mapValue_ofId_mem_of_inv_mul_frobeniusPoints_mem`: a
  Frobenius-stable coset of a geometrically connected closed subgroup has a rational point.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555-563.
* J. S. Milne, *Algebraic Groups*, Theorem 17.96 for the finite type case.
-/

public section

open CategoryTheory WithConv
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped CategoryTheory.MonObj

namespace TauCeti.FiniteField

universe u

variable {k : Type u} [Field k] [Fintype k]

section FiniteType

/-- Lang's theorem for groups of finite type, in terms of points of the coordinate ring. -/
private theorem exists_inv_mul_frobeniusPoints_eq_of_finiteType (H : CommHopfAlgCat.{u} k)
    [Algebra.FiniteType k H] (hH : geometricallyConnectedCommHopfAlgProperty k H)
    (K : Type u) [Field K] [IsSepClosed K] [Algebra k K] (y : WithConv (H →ₐ[k] K)) :
    ∃ x : WithConv (H →ₐ[k] K), x⁻¹ * frobeniusPoints k 1 x = y := by
  obtain ⟨p, hp⟩ := CharP.exists k
  obtain ⟨a, hprime, ha⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hprime⟩
  rw [← Nat.card_eq_fintype_card] at ha
  let G := (hopfSpec (CommRingCat.of k)).obj (Opposite.op H)
  have : GeometricallyConnected G.X.hom :=
    (geometricallyConnectedCommHopfAlg_iff_geometricallyConnected_hopfSpec k H).mp hH
  have : LocallyOfFinitePresentation G.X.hom :=
    (algebraFinitePresentation_iff_locallyOfFinitePresentation_hopfSpec k H).mp
      (Algebra.FinitePresentation.of_finiteType.mp ‹_›)
  obtain ⟨x, hx⟩ := GroupScheme.exists_inv_mul_qPowerFrobeniusOver_comp_eq k a ha G (𝟙 G) K
    (Spec.mapMulEquiv y)
  rw [Grp.id_hom_hom, Category.comp_id] at hx
  obtain ⟨x, rfl⟩ := Spec.mapMulEquiv.surjective x
  refine ⟨x, Spec.mapMulEquiv.injective ?_⟩
  rw [map_mul, map_inv, mapMulEquiv_frobeniusPoints ha]
  -- By definition of `hopfSpec`, `G.X` is `(Spec H).asOver (Spec k)` with its group structure.
  exact hx

end FiniteType

section System

variable {H : CommHopfAlgCat.{u} k} {K : Type u} [Field K] [Algebra k K]

/-- A `K`-point of the quotient group with coordinate ring the Hopf subalgebra `A ⊆ H` solves the
Lang equation of the image of `y`. -/
private def IsLangSolution (y : WithConv (H →ₐ[k] K)) {A : Subalgebra k H} (hA : A.IsHopfSubalgebra)
    (x : WithConv (A →ₐ[k] K)) : Prop :=
  letI := hA.hopfAlgebra
  x⁻¹ * frobeniusPoints k 1 x = BialgHom.mapDomain hA.valBialgHom y

/-- The Lang equation which defines `IsLangSolution`. -/
private theorem isLangSolution_iff {y : WithConv (H →ₐ[k] K)} {A : Subalgebra k H}
    {hA : A.IsHopfSubalgebra} {x : WithConv (A →ₐ[k] K)} :
    letI := hA.hopfAlgebra
    IsLangSolution y hA x ↔
      x⁻¹ * frobeniusPoints k 1 x = BialgHom.mapDomain hA.valBialgHom y :=
  Iff.rfl

/-- Solutions of a Lang equation restrict to smaller Hopf subalgebras. -/
private theorem IsLangSolution.comp_inclusion {y : WithConv (H →ₐ[k] K)} {A B : Subalgebra k H}
    {hB : B.IsHopfSubalgebra} {x : WithConv (B →ₐ[k] K)} (hx : IsLangSolution y hB x)
    (hA : A.IsHopfSubalgebra) (hAB : A ≤ B) :
    IsLangSolution y hA (toConv (x.ofConv.comp (Subalgebra.inclusion hAB))) := by
  let := hA.hopfAlgebra
  let := hB.hopfAlgebra
  have hmem (a : A) : hA.valBialgHom a ∈ B := by
    rw [hA.valBialgHom_apply]
    exact hAB a.property
  let i : A →ₐc[k] B := hB.codRestrict hA.valBialgHom hmem
  have hi : BialgHom.mapDomain i x = toConv (x.ofConv.comp (Subalgebra.inclusion hAB)) := by
    ext a
    have ha : i a = Subalgebra.inclusion hAB a := Subtype.ext <| by
      rw [hB.coe_codRestrict_apply, hA.valBialgHom_apply, Subalgebra.coe_inclusion]
    rw [BialgHom.mapDomain_apply_apply, ha, ofConv_toConv, AlgHom.comp_apply]
  have hiB : BialgHom.mapDomain i (BialgHom.mapDomain hB.valBialgHom y) =
      BialgHom.mapDomain hA.valBialgHom y := by
    ext a
    simp only [BialgHom.mapDomain_apply_apply, hB.valBialgHom_apply, i, hB.coe_codRestrict_apply]
  rw [isLangSolution_iff] at hx ⊢
  rw [← hi, ← mapDomain_frobeniusPoints_apply, ← map_inv, ← map_mul, hx, hiB]

/-- A Lang equation is solvable on every finitely generated Hopf subalgebra. -/
private theorem nonempty_isLangSolution [IsSepClosed K]
    (hH : geometricallyConnectedCommHopfAlgProperty k H) (y : WithConv (H →ₐ[k] K))
    {A : Subalgebra k H} (hA : A.IsHopfSubalgebra) (hfg : A.FG) :
    Nonempty {x : WithConv (A →ₐ[k] K) // IsLangSolution y hA x} := by
  let := hA.hopfAlgebra
  have : Algebra.FiniteType k A := A.fg_iff_finiteType.mp hfg
  obtain ⟨x, hx⟩ := exists_inv_mul_frobeniusPoints_eq_of_finiteType (.of k A)
    (.of_injective A.val Subtype.val_injective hH) K (BialgHom.mapDomain hA.valBialgHom y)
  exact ⟨⟨x, isLangSolution_iff.mpr hx⟩⟩

/-- A Lang equation has finitely many solutions on a finitely generated Hopf subalgebra. -/
private theorem finite_isLangSolution (y : WithConv (H →ₐ[k] K))
    {A : Subalgebra k H} (hA : A.IsHopfSubalgebra) (hfg : A.FG) :
    Finite {x : WithConv (A →ₐ[k] K) // IsLangSolution y hA x} := by
  let := hA.hopfAlgebra
  have : Algebra.FiniteType k A := A.fg_iff_finiteType.mp hfg
  simp only [isLangSolution_iff]
  exact (finite_setOf_inv_mul_frobeniusPoints_eq one_ne_zero
    (BialgHom.mapDomain hA.valBialgHom y)).to_subtype

/-- The inverse system of the solutions of a Lang equation on the finitely generated Hopf
subalgebras. -/
private def langSystem (y : WithConv (H →ₐ[k] K)) :
    {A : Subalgebra k H // A.IsHopfSubalgebra ∧ A.FG}ᵒᵖ ⥤ Type u where
  obj A := {x : WithConv (A.unop.val →ₐ[k] K) // IsLangSolution y A.unop.property.left x}
  map {A B} f := ↾fun x ↦ ⟨_, x.property.comp_inclusion B.unop.property.left (leOfHom f.unop)⟩

/-- The transition maps of `langSystem` restrict solutions to smaller Hopf subalgebras. -/
private theorem ofConv_langSystem_map_apply (y : WithConv (H →ₐ[k] K))
    {A B : {A : Subalgebra k H // A.IsHopfSubalgebra ∧ A.FG}ᵒᵖ} (f : A ⟶ B)
    (x : (langSystem y).obj A) :
    ((langSystem y).map f x).val.ofConv =
      x.val.ofConv.comp (Subalgebra.inclusion (leOfHom f.unop)) :=
  rfl

/-- **Lang's theorem for affine groups.** Let `G = Spec H` be a geometrically connected affine
group over a finite field `k`, not necessarily of finite type, and let `K` be a separably closed
extension of `k`. Then every `y ∈ G(K)` is of the form `x⁻¹ F(x)`, where `F` is the Frobenius of
`G` over `k`. -/
theorem exists_inv_mul_frobeniusPoints_eq [IsSepClosed K]
    (hH : geometricallyConnectedCommHopfAlgProperty k H) (y : WithConv (H →ₐ[k] K)) :
    ∃ x : WithConv (H →ₐ[k] K), x⁻¹ * frobeniusPoints k 1 x = y := by
  let J := {A : Subalgebra k H // A.IsHopfSubalgebra ∧ A.FG}
  have : Nonempty J :=
    let ⟨A, hA, hfg, _⟩ := CommHopfAlgCat.exists_isHopfSubalgebra_fg_subset H Set.finite_empty
    ⟨⟨A, hA, hfg⟩⟩
  have (A : Jᵒᵖ) : Nonempty ((langSystem y).obj A) :=
    nonempty_isLangSolution hH y A.unop.property.left A.unop.property.right
  have (A : Jᵒᵖ) : Finite ((langSystem y).obj A) :=
    finite_isLangSolution y A.unop.property.left A.unop.property.right
  -- A compatible system of solutions glues to a point of `H`.
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system (langSystem y)
  have hcompat (A B : J) (h : A.val ≤ B.val) :
      (s (.op A)).val.ofConv = (s (.op B)).val.ofConv.comp (Subalgebra.inclusion h) := by
    rw [← hs (homOfLE (Subtype.coe_le_coe.mp h)).op, ofConv_langSystem_map_apply]
  have hdir : Directed (· ≤ ·) fun A : J ↦ A.val := (Subtype.val_monotone _).directed_le
  have htop : ⊤ ≤ ⨆ A : J, A.val := fun h _ ↦
    let ⟨A, hA, hfg, hh⟩ :=
      CommHopfAlgCat.exists_isHopfSubalgebra_fg_subset H (Set.finite_singleton h)
    le_iSup (fun A : J ↦ A.val) ⟨A, hA, hfg⟩ (hh rfl)
  let x : H →ₐ[k] K := (Subalgebra.iSupLift (fun A : J ↦ A.val)
    hdir (fun A ↦ (s (.op A)).val.ofConv) hcompat ⊤ htop).comp
    Subalgebra.topEquiv.symm.toAlgHom
  have hx (A : J) (a : A.val) : x a = (s (.op A)).val.ofConv a := by
    have ha : Subalgebra.topEquiv.symm (a : H) = Subalgebra.inclusion le_top a :=
      Subtype.ext (by rw [Subalgebra.topEquiv_symm_apply_coe, Subalgebra.coe_inclusion])
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, ha, Subalgebra.iSupLift_inclusion]
  -- The Lang equation can be checked on each finitely generated Hopf subalgebra.
  refine ⟨toConv x, WithConv.ext (AlgHom.ext fun h ↦ ?_)⟩
  obtain ⟨A, hA, hfg, hh⟩ :=
    CommHopfAlgCat.exists_isHopfSubalgebra_fg_subset H (Set.finite_singleton h)
  let := hA.hopfAlgebra
  have hxA : BialgHom.mapDomain hA.valBialgHom (toConv x) = (s (.op ⟨A, hA, hfg⟩)).val := by
    ext a
    rw [BialgHom.mapDomain_apply_apply, ofConv_toConv, hA.valBialgHom_apply, hx ⟨A, hA, hfg⟩]
  have hs' := isLangSolution_iff.mp (s (.op ⟨A, hA, hfg⟩)).property
  rw [← hxA, ← mapDomain_frobeniusPoints_apply, ← map_inv, ← map_mul] at hs'
  simpa only [BialgHom.mapDomain_apply_apply, hA.valBialgHom_apply] using
    congr(($hs').ofConv ⟨h, hh rfl⟩)

end System

section Cosets

variable {H : CommHopfAlgCat.{u} k}

/-- **Lang's theorem inside an ambient group.** Let `S`, cut out by the Hopf ideal `I`, be a
geometrically connected closed subgroup of an affine group `G` over a finite field `k`, and let `K`
be a separably closed extension of `k`. Then every `y ∈ S(K)` is of the form `s⁻¹ F(s)` with
`s ∈ S(K)`, where `F` is the Frobenius of `G`. -/
theorem exists_mem_quotientPointsSubgroup_inv_mul_frobeniusPoints_eq {K : Type u} [Field K]
    [IsSepClosed K] [Algebra k K] (I : HopfIdeal k H)
    (hI : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H I))
    {y : WithConv (H →ₐ[k] K)} (hy : y ∈ CommHopfAlgCat.quotientPointsSubgroup H I (.of k K)) :
    ∃ s : WithConv (H →ₐ[k] K), s ∈ CommHopfAlgCat.quotientPointsSubgroup H I (.of k K) ∧
      s⁻¹ * frobeniusPoints k 1 s = y := by
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨s, hs⟩ := exists_inv_mul_frobeniusPoints_eq hI y
  let j := BialgHom.mapDomain (A := K) (CommHopfAlgCat.mkQuotient H I).hom
  have hj (y) : CommHopfAlgCat.quotientPointsHom H I (.of k K) y = j y :=
    congrFun (CommHopfAlgCat.coe_quotientPointsHom H I (.of k K)) y
  refine ⟨j s, ⟨s, hj s⟩, ?_⟩
  rw [← mapDomain_frobeniusPoints_apply, ← map_inv, ← map_mul, hs]
  exact (hj y).symm

/-- The case of a separably closed extension `K` of `k`. -/
private theorem exists_inv_mul_mapValue_ofId_mem_of_isSepClosed {K : Type u} [Field K]
    [IsSepClosed K] [Algebra k K] (I : HopfIdeal k H)
    (hI : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H I))
    {g : WithConv (H →ₐ[k] K)}
    (hg : g⁻¹ * frobeniusPoints k 1 g ∈ CommHopfAlgCat.quotientPointsSubgroup H I (.of k K)) :
    ∃ g₀ : WithConv (H →ₐ[k] k),
      g⁻¹ * AlgHom.mapValue (Algebra.ofId k K) g₀ ∈
        CommHopfAlgCat.quotientPointsSubgroup H I (.of k K) := by
  -- By Lang's theorem for `S`, `g⁻¹ F(g) = s⁻¹ F(s)` for some `s ∈ S(K)`.
  obtain ⟨s, hs, hsg⟩ := exists_mem_quotientPointsSubgroup_inv_mul_frobeniusPoints_eq I hI hg
  -- Hence the coset of `g` contains an element fixed by the Frobenius, which is rational.
  obtain ⟨c, hc, hfix⟩ :=
    ((frobeniusPoints k 1).exists_mem_map_mul_eq_self_iff
      (CommHopfAlgCat.quotientPointsSubgroup H I (.of k K)) g).mpr ⟨s, hs, by rw [hsg]⟩
  rw [← mem_fixedSubgroup, ← range_mapValue_ofId] at hfix
  obtain ⟨g₀, hg₀⟩ := hfix
  exact ⟨g₀, by rwa [hg₀, inv_mul_cancel_left]⟩

/-- **Rational points of the cosets of a connected subgroup.** Let `S`, cut out by the Hopf ideal
`I`, be a geometrically connected closed subgroup of an affine group `G` over a finite field `k`,
let `A` be a domain over `k` and `F` the Frobenius. If the coset `g S(A)` of `g ∈ G(A)` is stable
under `F`, that is, `g⁻¹ F(g) ∈ S(A)`, then it contains a `k`-rational point of `G`. -/
theorem exists_inv_mul_mapValue_ofId_mem_of_inv_mul_frobeniusPoints_mem (I : HopfIdeal k H)
    (hI : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H I))
    {A : Type u} [CommRing A] [IsDomain A] [Algebra k A] {g : WithConv (H →ₐ[k] A)}
    (hg : g⁻¹ * frobeniusPoints k 1 g ∈ CommHopfAlgCat.quotientPointsSubgroup H I (.of k A)) :
    ∃ g₀ : WithConv (H →ₐ[k] k),
      g⁻¹ * AlgHom.mapValue (Algebra.ofId k A) g₀ ∈
        CommHopfAlgCat.quotientPointsSubgroup H I (.of k A) := by
  -- Compare with the points over an algebraic closure of the fraction field of `A`.
  let φ : A →ₐ[k] AlgebraicClosure (FractionRing A) :=
    (IsScalarTower.toAlgHom k (FractionRing A) _).comp (IsScalarTower.toAlgHom k A _)
  have hφ : Function.Injective φ :=
    (algebraMap (FractionRing A) _).injective.comp (IsFractionRing.injective A (FractionRing A))
  obtain ⟨g₀, hg₀⟩ := exists_inv_mul_mapValue_ofId_mem_of_isSepClosed I hI
    (g := AlgHom.mapValue φ g) (by
      rw [← mapValue_frobeniusPoints_apply, ← map_inv, ← map_mul]
      exact CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup H I φ hg)
  refine ⟨g₀, (CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup_iff H I hφ _).mp ?_⟩
  rwa [map_mul, map_inv, AlgHom.mapValue_mapValue, Algebra.comp_ofId]

end Cosets

end TauCeti.FiniteField
