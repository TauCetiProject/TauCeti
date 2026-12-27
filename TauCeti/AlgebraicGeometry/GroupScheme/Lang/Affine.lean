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
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Frobenius.TwistedStabilizer
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Connected
import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Grp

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
which is stable under `F` contains a rational point: the torsor of such a coset is trivial.

## Main results

* `TauCeti.FiniteField.exists_inv_mul_frobeniusPoints_eq`: Lang's theorem for a geometrically
  connected affine group over a finite field.
* `TauCeti.FiniteField.exists_mapValue_ofId_mul_of_inv_mul_frobeniusPoints_mem`: a
  Frobenius-stable coset of a geometrically connected closed subgroup has a rational point.
* `TauCeti.FiniteField.exists_inv_mul_mem_of_pointsMulEquiv`: the same result, for a group whose
  points are described by a group isomorphic to them.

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

/-- The Frobenius on points corresponds to the absolute Frobenius of `Spec K` under the
identification of the points of `H` with morphisms of schemes. -/
private theorem mapMulEquiv_frobeniusPoints {p a : ℕ} [Fact p.Prime] [CharP k p]
    (ha : Nat.card k = p ^ a) (H : CommHopfAlgCat.{u} k) (K : Type u) [Field K] [Algebra k K]
    (x : WithConv (H →ₐ[k] K)) :
    Spec.mapMulEquiv (frobeniusPoints k 1 x) =
      qPowerFrobeniusOver k a ha _ ≫ Spec.mapMulEquiv x := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  rw [frobeniusPoints_eq_mapValue, ← CommHopfAlgCat.specMap_comp_mapMulEquiv]
  congr 1
  apply Over.OverMorphism.ext
  rw [qPowerFrobeniusOver_left, qPowerFrobenius_eq_iterated]
  refine Eq.trans ?_ (Spec_map_iterateFrobenius K a)
  refine (OverClass.asOverHom_left _ _).trans ?_
  congr 2
  ext z
  simp [iterateFrobenius_def, ← ha]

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
  exact hx

end FiniteType

section System

variable {H : CommHopfAlgCat.{u} k} {K : Type u} [Field K] [Algebra k K]

/-- A `K`-point of the quotient group with coordinate ring the Hopf subalgebra `A ⊆ H` solves the
Lang equation of the image of `y`. -/
private def IsLangSolution (y : WithConv (H →ₐ[k] K)) {A : Subalgebra k H} (hA : A.IsHopfSubalgebra)
    (x : A →ₐ[k] K) : Prop :=
  letI := hA.hopfAlgebra
  (toConv x)⁻¹ * frobeniusPoints k 1 (toConv x) = BialgHom.mapDomain hA.valBialgHom y

/-- Solutions of a Lang equation restrict to smaller Hopf subalgebras. -/
private theorem IsLangSolution.comp_inclusion {y : WithConv (H →ₐ[k] K)} {A B : Subalgebra k H}
    {hB : B.IsHopfSubalgebra} {x : B →ₐ[k] K} (hx : IsLangSolution y hB x)
    (hA : A.IsHopfSubalgebra) (hAB : A ≤ B) :
    IsLangSolution y hA (x.comp (Subalgebra.inclusion hAB)) := by
  let := hA.hopfAlgebra
  let := hB.hopfAlgebra
  let i : A →ₐc[k] B := hB.codRestrict hA.valBialgHom fun a ↦ hAB a.property
  have hi : BialgHom.mapDomain i (toConv x) = toConv (x.comp (Subalgebra.inclusion hAB)) := by
    ext a
    rw [BialgHom.mapDomain_apply]
    exact congrArg x (Subtype.ext
      (hB.coe_codRestrict_apply hA.valBialgHom (fun a ↦ hAB a.property) a))
  have hiB : BialgHom.mapDomain i (BialgHom.mapDomain hB.valBialgHom y) =
      BialgHom.mapDomain hA.valBialgHom y := by
    ext a
    simp only [BialgHom.mapDomain_apply]
    exact congrArg y.ofConv (hB.coe_codRestrict_apply hA.valBialgHom (fun a ↦ hAB a.property) a)
  rw [IsLangSolution, ← hi, ← mapDomain_frobeniusPoints_apply, ← map_inv, ← map_mul, ← hiB]
  exact congrArg _ hx

/-- A Lang equation is solvable on every finitely generated Hopf subalgebra. -/
private theorem nonempty_isLangSolution [IsSepClosed K]
    (hH : geometricallyConnectedCommHopfAlgProperty k H) (y : WithConv (H →ₐ[k] K))
    {A : Subalgebra k H} (hA : A.IsHopfSubalgebra) (hfg : A.FG) :
    Nonempty {x : A →ₐ[k] K // IsLangSolution y hA x} := by
  let := hA.hopfAlgebra
  have : Algebra.FiniteType k A := A.fg_iff_finiteType.mp hfg
  obtain ⟨x, hx⟩ := exists_inv_mul_frobeniusPoints_eq_of_finiteType (.of k A)
    (.of_injective A.val Subtype.val_injective hH) K (BialgHom.mapDomain hA.valBialgHom y)
  exact ⟨⟨x.ofConv, hx⟩⟩

/-- A Lang equation has finitely many solutions on a finitely generated Hopf subalgebra. -/
private theorem finite_isLangSolution (y : WithConv (H →ₐ[k] K))
    {A : Subalgebra k H} (hA : A.IsHopfSubalgebra) (hfg : A.FG) :
    Finite {x : A →ₐ[k] K // IsLangSolution y hA x} := by
  let := hA.hopfAlgebra
  have : Algebra.FiniteType k A := A.fg_iff_finiteType.mp hfg
  have := (finite_setOf_inv_mul_frobeniusPoints_eq one_ne_zero
    (BialgHom.mapDomain hA.valBialgHom y)).to_subtype
  exact Finite.of_injective (fun x ↦ (⟨toConv x.val, x.property⟩ : {x : WithConv (A →ₐ[k] K) //
    x⁻¹ * frobeniusPoints k 1 x = BialgHom.mapDomain hA.valBialgHom y})) fun x z h ↦
      Subtype.ext congr(($h).val.ofConv)

/-- The inverse system of the solutions of a Lang equation on the finitely generated Hopf
subalgebras. -/
private def langSystem (y : WithConv (H →ₐ[k] K)) :
    {A : Subalgebra k H // A.IsHopfSubalgebra ∧ A.FG}ᵒᵖ ⥤ Type u where
  obj A := {x : A.unop.val →ₐ[k] K // IsLangSolution y A.unop.property.left x}
  map {A B} f := ↾fun x ↦ ⟨_, x.property.comp_inclusion B.unop.property.left (leOfHom f.unop)⟩

omit [Fintype k] in
/-- Every finite subset of `H` lies in a finitely generated Hopf subalgebra. -/
private theorem exists_subset_langIndex {s : Set H} (hs : s.Finite) :
    ∃ A : {A : Subalgebra k H // A.IsHopfSubalgebra ∧ A.FG}, s ⊆ A.val :=
  let ⟨A, hA, hfg, hs⟩ := CommHopfAlgCat.exists_isHopfSubalgebra_fg_subset H hs
  ⟨⟨A, hA, hfg⟩, hs⟩

omit [Fintype k] in
/-- The finitely generated Hopf subalgebras of `H` are directed. -/
private theorem isDirectedOrder_langIndex :
    IsDirectedOrder {A : Subalgebra k H // A.IsHopfSubalgebra ∧ A.FG} := by
  refine ⟨fun A B ↦ ?_⟩
  obtain ⟨s, hs⟩ := A.property.right
  obtain ⟨t, ht⟩ := B.property.right
  obtain ⟨C, hC⟩ := exists_subset_langIndex (s.finite_toSet.union t.finite_toSet)
  exact ⟨C, hs.symm.trans_le (Algebra.adjoin_le (Set.subset_union_left.trans hC)),
    ht.symm.trans_le (Algebra.adjoin_le (Set.subset_union_right.trans hC))⟩

/-- **Lang's theorem for affine groups.** Let `G = Spec H` be a geometrically connected affine
group over a finite field `k`, not necessarily of finite type, and let `K` be a separably closed
extension of `k`. Then every `y ∈ G(K)` is of the form `x⁻¹ F(x)`, where `F` is the Frobenius of
`G` over `k`. -/
theorem exists_inv_mul_frobeniusPoints_eq [IsSepClosed K]
    (hH : geometricallyConnectedCommHopfAlgProperty k H) (y : WithConv (H →ₐ[k] K)) :
    ∃ x : WithConv (H →ₐ[k] K), x⁻¹ * frobeniusPoints k 1 x = y := by
  let J := {A : Subalgebra k H // A.IsHopfSubalgebra ∧ A.FG}
  have : IsDirectedOrder J := isDirectedOrder_langIndex
  have : Nonempty J := (exists_subset_langIndex Set.finite_empty).nonempty
  have (A : Jᵒᵖ) : Nonempty ((langSystem y).obj A) :=
    nonempty_isLangSolution hH y A.unop.property.left A.unop.property.right
  have (A : Jᵒᵖ) : Finite ((langSystem y).obj A) :=
    finite_isLangSolution y A.unop.property.left A.unop.property.right
  -- A compatible system of solutions glues to a point of `H`.
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system (langSystem y)
  have hcompat (A B : J) (h : A.val ≤ B.val) :
      (s (.op A)).val = (s (.op B)).val.comp (Subalgebra.inclusion h) :=
    congrArg Subtype.val (hs (homOfLE (show A ≤ B from h)).op).symm
  have htop : ⊤ ≤ ⨆ A : J, A.val := fun h _ ↦
    let ⟨A, hA⟩ := exists_subset_langIndex (Set.finite_singleton h)
    le_iSup (fun A : J ↦ A.val) A (hA rfl)
  let x : H →ₐ[k] K := (Subalgebra.iSupLift (fun A : J ↦ A.val)
    (directed_of_isDirected_le fun _ _ ↦ id) (fun A ↦ (s (.op A)).val) hcompat ⊤ htop).comp
    Subalgebra.topEquiv.symm.toAlgHom
  have hx (A : J) : x.comp A.val.val = (s (.op A)).val := by
    ext a
    exact Subalgebra.iSupLift_of_mem (fun A : J ↦ A.val) (dir := directed_of_isDirected_le
      fun _ _ ↦ id) (hf := hcompat) (hT := htop) (i := A) ⟨a.val, Algebra.mem_top⟩ a.property
  -- The Lang equation can be checked on each finitely generated Hopf subalgebra.
  refine ⟨toConv x, WithConv.ext (AlgHom.ext fun h ↦ ?_)⟩
  obtain ⟨A, hA⟩ := exists_subset_langIndex (Set.finite_singleton h)
  let := A.property.left.hopfAlgebra
  have hs := (s (.op A)).property
  rw [← hx A] at hs
  have hs' : BialgHom.mapDomain A.property.left.valBialgHom
      ((toConv x)⁻¹ * frobeniusPoints k 1 (toConv x)) =
        BialgHom.mapDomain A.property.left.valBialgHom y := by
    rw [map_mul, map_inv, mapDomain_frobeniusPoints_apply, BialgHom.mapDomain_apply]
    exact hs
  simp only [BialgHom.mapDomain_apply] at hs'
  exact congr(($hs').ofConv ⟨h, hA rfl⟩)

end System

section Cosets

variable {H : CommHopfAlgCat.{u} k} {K : Type u} [Field K] [IsSepClosed K] [Algebra k K]

/-- **Rational points of the cosets of a connected subgroup.** Let `S`, cut out by the Hopf ideal
`I`, be a geometrically connected closed subgroup of an affine group `G` over a finite field `k`,
let `K` be a separably closed extension of `k` and `F` the Frobenius. If the coset `g S(K)` of
`g ∈ G(K)` is stable under `F`, that is, `g⁻¹ F(g) ∈ S(K)`, then it contains a `k`-rational point
of `G`. -/
theorem exists_mapValue_ofId_mul_of_inv_mul_frobeniusPoints_mem (I : HopfIdeal k H)
    (hI : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H I))
    {g : WithConv (H →ₐ[k] K)}
    (hg : g⁻¹ * frobeniusPoints k 1 g ∈ CommHopfAlgCat.quotientPointsSubgroup H I (.of k K)) :
    ∃ g₀ : WithConv (H →ₐ[k] k),
      g⁻¹ * AlgHom.mapValue (Algebra.ofId k K) g₀ ∈
        CommHopfAlgCat.quotientPointsSubgroup H I (.of k K) := by
  obtain ⟨y, hy⟩ := hg
  -- By Lang's theorem for `S`, `g⁻¹ F(g) = s⁻¹ F(s)` for some `s ∈ S(K)`.
  obtain ⟨s, hs⟩ := exists_inv_mul_frobeniusPoints_eq hI y
  let j := BialgHom.mapDomain (A := K) (CommHopfAlgCat.mkQuotient H I).hom
  have hj (y) : j y ∈ CommHopfAlgCat.quotientPointsSubgroup H I (.of k K) :=
    ⟨y, congrFun (CommHopfAlgCat.coe_quotientPointsHom H I (.of k K)) y⟩
  have hs' : (j s)⁻¹ * frobeniusPoints k 1 (j s) = g⁻¹ * frobeniusPoints k 1 g := by
    rw [← mapDomain_frobeniusPoints_apply, ← map_inv, ← map_mul, hs, ← hy]
    exact (congrFun (CommHopfAlgCat.coe_quotientPointsHom H I (.of k K)) y).symm
  -- Hence `g s⁻¹` is fixed by the Frobenius, so it is rational.
  have hfix : g * (j s)⁻¹ ∈ fixedSubgroup (frobeniusPoints k 1 (H := H) (A := K)) := by
    have h : frobeniusPoints k 1 (j s) = j s * (g⁻¹ * frobeniusPoints k 1 g) := by
      rw [← hs', mul_inv_cancel_left]
    rw [mem_fixedSubgroup, map_mul, map_inv, h]
    group
  rw [← range_mapValue_ofId] at hfix
  obtain ⟨g₀, hg₀⟩ := hfix
  exact ⟨g₀, by rw [hg₀, inv_mul_cancel_left]; exact inv_mem (hj s)⟩

/-- The rational points of a Frobenius-stable coset of a connected closed subgroup, for a
description `e`, `e₀` of the points of the group over `K` and over `k`: if `F` and `i` are the
Frobenius and the inclusion of the rational points in this description, and `S` is the subgroup of
the points of the closed subgroup, then every `g` with `g⁻¹ F(g) ∈ S` satisfies `g S = i(g₀) S` for
a rational point `g₀`. -/
theorem exists_inv_mul_mem_of_pointsMulEquiv (I : HopfIdeal k H)
    (hI : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H I))
    {M₀ M : Type*} [Group M₀] [Group M]
    (e₀ : WithConv (H →ₐ[k] k) ≃* M₀) (e : WithConv (H →ₐ[k] K) ≃* M) {F : M → M} {i : M₀ → M}
    (hF : ∀ q, e (AlgHom.mapValue (_root_.FiniteField.frobeniusAlgHom k K) q) = F (e q))
    (hi : ∀ q, e (AlgHom.mapValue (Algebra.ofId k K) q) = i (e₀ q)) {S : Subgroup M}
    (hS : ∀ q, q ∈ CommHopfAlgCat.quotientPointsSubgroup H I (.of k K) ↔ e q ∈ S) {g : M}
    (hg : g⁻¹ * F g ∈ S) : ∃ g₀, g⁻¹ * i g₀ ∈ S := by
  obtain ⟨q, rfl⟩ := e.surjective g
  obtain ⟨q₀, hq₀⟩ := exists_mapValue_ofId_mul_of_inv_mul_frobeniusPoints_mem I hI
    (g := q) ((hS _).mpr (by rwa [map_mul, map_inv, frobeniusPoints_eq_mapValue, pow_one, hF]))
  exact ⟨e₀ q₀, by rw [← hi, ← map_inv, ← map_mul]; exact (hS _).mp hq₀⟩

end Cosets

end TauCeti.FiniteField
