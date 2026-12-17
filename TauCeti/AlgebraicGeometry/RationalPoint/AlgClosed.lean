/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Closed points over an algebraically closed field

Over an algebraically closed field `k`, every closed point of a scheme locally of finite type
over `k` is a `k`-rational point, so its residue degree over `k` is one
(`AlgebraicGeometry.Scheme.Hom.residueDegree_eq_one_of_isClosed`). Summing residue degrees over
a set of closed points therefore counts the points
(`AlgebraicGeometry.Scheme.Hom.finsum_mem_residueDegree_eq_ncard` and
`AlgebraicGeometry.Scheme.Hom.finsum_mem_natCast_residueDegree_eq_ncard`).

If the scheme is also reduced, its rational points determine every morphism from it to a scheme
(`AlgebraicGeometry.Scheme.Hom.ext_of_algClosedPoints`). Each closed point where two morphisms
agree has a neighbourhood on which both maps have the same affine target. These neighbourhoods
cover the source by the Jacobson property. On each of them the rational points are dense, so the
two maps agree by the density test for separated targets,
`AlgebraicGeometry.ext_of_dense_iUnion_range_of_isSeparated`.
-/

public section

open CategoryTheory Limits Topology

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}

/-- Over an algebraically closed field, a closed point of a scheme locally of finite type has
residue degree one. -/
theorem residueDegree_eq_one_of_isClosed (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {x : X} (hx : IsClosed ({x} : Set X)) : f.residueDegree x = 1 := by
  simpa only [pointOfClosedPoint_apply] using
    TauCeti.AlgebraicGeometry.residueDegree_eq_one_of_section
      (pointOfClosedPoint_comp f x hx) (default : Spec (.of k))

/-- Over an algebraically closed field, the sum of residue degrees (cast into any additive
commutative monoid with one, such as `ℤ`) of a locally finite-type morphism over a set of closed
points counts those points. Both sides are `0` when the set is infinite, by the conventions of
`finsum` and `Set.ncard`. -/
theorem finsum_mem_natCast_residueDegree_eq_ncard (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {s : Set X} (hs : ∀ x ∈ s, IsClosed ({x} : Set X)) {M : Type*} [AddCommMonoidWithOne M] :
    ∑ᶠ x ∈ s, (f.residueDegree x : M) = (s.ncard : M) := by
  rw [finsum_mem_congr rfl fun x hx ↦ by
    rw [f.residueDegree_eq_one_of_isClosed (hs x hx), Nat.cast_one]]
  obtain hinf | hfin := s.infinite_or_finite
  · rw [hinf.ncard, Nat.cast_zero]
    by_cases h1 : (1 : M) = 0
    · simp [h1]
    · exact finsum_mem_eq_zero_of_infinite (by simpa [Function.support_const h1] using hinf)
  · simp [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card s hfin]

/-- Over an algebraically closed field, the sum of residue degrees of a locally finite-type
morphism over a set of closed points counts those points. Both sides are `0` when the set is
infinite, by the conventions of `finsum` and `Set.ncard`. -/
theorem finsum_mem_residueDegree_eq_ncard (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {s : Set X} (hs : ∀ x ∈ s, IsClosed ({x} : Set X)) :
    ∑ᶠ x ∈ s, f.residueDegree x = s.ncard := by
  simpa using f.finsum_mem_natCast_residueDegree_eq_ncard hs (M := ℕ)

section HomExt

variable {Y : Scheme.{u}} (b : X ⟶ Spec (.of k)) [LocallyOfFiniteType b] [IsReduced X]

/-- Maps from a reduced scheme locally of finite type over an algebraically closed field
agree if they agree on its rational points. The target is an arbitrary scheme. -/
theorem ext_of_algClosedPoints {f g : X ⟶ Y}
    (h : ∀ (p : Spec (.of k) ⟶ X), p ≫ b = 𝟙 _ → p ≫ f = p ≫ g) : f = g := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace b
  refine Scheme.hom_ext_of_forall f g fun x ↦ ?_
  obtain ⟨z, hxz, hz⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
  have he : f z = g z := by
    have e := congrArg (fun m : Spec (.of k) ⟶ Y ↦ m default)
      (h (pointOfClosedPoint b z hz) (pointOfClosedPoint_comp b z hz))
    have ez : (pointOfClosedPoint b z hz) default = z := pointOfClosedPoint_apply b z hz _
    rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ez] at e
  obtain ⟨U, hU⟩ := (TopologicalSpace.IsOpenCover.mk (iSup_affineOpens_eq_top Y)).exists_mem
    (f z)
  -- on the neighbourhood `V` of `x`, both maps land in the affine open `U`
  let V : X.Opens := f ⁻¹ᵁ U.val ⊓ g ⁻¹ᵁ U.val
  refine ⟨V, (specializes_iff_mem_closure.mpr hxz).mem_open V.isOpen
    ⟨f.mem_preimage.mpr hU, g.mem_preimage.mpr (he ▸ hU)⟩, ?_⟩
  rw [← f.resLE_comp_ι (U := U.val) (V := V) inf_le_left,
    ← g.resLE_comp_ι (U := U.val) (V := V) inf_le_right]
  apply congrArg (· ≫ U.val.ι)
  have : IsAffine (U.val : Scheme) := U.property
  have : IsReduced V := isReduced_of_isOpenImmersion V.ι
  let bV := V.ι ≫ b
  have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace bV
  -- the rational points of `V` are dense, as they hit every closed point
  have hdense : Dense (⋃ p : {p : Spec (.of k) ⟶ V // p ≫ bV = 𝟙 _}, Set.range p.val) := by
    refine (dense_iff_closure_eq.mpr closure_closedPoints).mono fun y hy ↦ ?_
    exact Set.mem_iUnion.mpr ⟨⟨pointOfClosedPoint bV y hy, pointOfClosedPoint_comp bV y hy⟩,
      default, pointOfClosedPoint_apply bV y hy _⟩
  refine ext_of_dense_iUnion_range_of_isSeparated (terminal.from (U.val : Scheme))
    (terminal.hom_ext _ _) (fun p : {p : Spec (.of k) ⟶ V // p ≫ bV = 𝟙 _} ↦ p.val) hdense
    fun p ↦ ?_
  apply (cancel_mono U.val.ι).mp
  rw [Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
    ← Category.assoc, ← Category.assoc]
  exact h (p.val ≫ V.ι) ((Category.assoc _ _ _).trans p.property)

end HomExt

end AlgebraicGeometry.Scheme.Hom
