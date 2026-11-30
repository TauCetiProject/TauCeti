/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
import TauCeti.Geometry.Manifold.Sobolev.LocalMap.Locality
import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Calculus

/-!
# The intrinsic weak pseudoholomorphic equation

On a fixed real surface atlas, the Sobolev condition and weak differential do not require a
choice of complex structure. We impose the Cauchy–Riemann equation on that differential, off
a chart-null set. This allows the source almost complex structure to vary on one Sobolev carrier.

The almost-everywhere equation is independent of the weak differential witness. Restriction
and the sheaf property follow from the corresponding properties of local Sobolev maps and
chart-null sets. The model may have boundary, with boundary-reaching Sobolev bounds supplied
by the local Sobolev predicate.

## Main declarations

* `TauCeti.IsCauchyRiemannEquationAEOn`: the equation for a specified differential field.
* `TauCeti.IsWeakPseudoholomorphicOnGroupoid`: the weak equation on a fixed Sobolev carrier.
* `TauCeti.isWeakPseudoholomorphicOnGroupoid_iff_locally`: locality on open sets.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 and Appendix B.
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {HX X : Type*} [TopologicalSpace HX] [TopologicalSpace X] [ChartedSpace HX X]
  {IX : ModelWithCorners ℝ ℂ HX} {G : StructureGroupoid HX}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold IX ∞ X] [IsManifold I ∞ M] {ℓ : ℕ∞}
  {j : ContMDiffAlmostComplexStructure IX ℓ X}
  {J : ContMDiffAlmostComplexStructureFamily I M IX X ℓ}
  {ν : InhomogeneousTerm j J} {p : ENNReal} {u : X → M} {s t : Set X}
  {du du' : ∀ x, TangentSpace IX x →L[ℝ] TangentSpace I (u x)}

/-- The intrinsic Cauchy–Riemann equation with a specified differential field holds off a
chart-null subset of `s`. The definition compares continuous linear maps on each tangent fibre. -/
def IsCauchyRiemannEquationAEOn (ν : InhomogeneousTerm j J) (u : X → M)
    (du : ∀ x, TangentSpace IX x →L[ℝ] TangentSpace I (u x)) (s : Set X) : Prop :=
  IsNullSet IX {x ∈ s | du x + (J.tangentEndomorphism (x, u x)).comp
    ((du x).comp (j.toEndomorphism x)) ≠ (2 : ℝ) • ν.val.tangentHom (x, u x)}

/-- The intrinsic equation holds when the set of points where it fails is chart-null. -/
theorem isCauchyRiemannEquationAEOn_iff :
    IsCauchyRiemannEquationAEOn ν u du s ↔
      IsNullSet IX {x ∈ s | du x + (J.tangentEndomorphism (x, u x)).comp
        ((du x).comp (j.toEndomorphism x)) ≠ (2 : ℝ) • ν.val.tangentHom (x, u x)} :=
  Iff.rfl

/-- A weak pseudoholomorphic map for an arbitrary almost complex structure `j` on the source
has first-order local Sobolev regularity in the fixed structure groupoid `G` and admits a
weak differential satisfying the intrinsic Cauchy–Riemann equation. -/
def IsWeakPseudoholomorphicOnGroupoid (G : StructureGroupoid HX)
    (ν : InhomogeneousTerm j J) (p : ENNReal) (u : X → M) (s : Set X) : Prop :=
  MemWkpLocMapOnGroupoid G IX I p 1 u s ∧
    ∃ du, HasWeakMFDerivOnGroupoid G IX I u du s ∧ IsCauchyRiemannEquationAEOn ν u du s

/-- Read a weak solution as Sobolev membership and existence of a weak differential satisfying
the intrinsic equation. -/
theorem isWeakPseudoholomorphicOnGroupoid_iff :
    IsWeakPseudoholomorphicOnGroupoid G ν p u s ↔
      MemWkpLocMapOnGroupoid G IX I p 1 u s ∧
        ∃ du, HasWeakMFDerivOnGroupoid G IX I u du s ∧ IsCauchyRiemannEquationAEOn ν u du s :=
  Iff.rfl

namespace IsCauchyRiemannEquationAEOn

/-- The equation restricts to any subset. -/
theorem mono (h : IsCauchyRiemannEquationAEOn ν u du s) (hts : t ⊆ s) :
    IsCauchyRiemannEquationAEOn ν u du t :=
  isCauchyRiemannEquationAEOn_iff.2
    ((isCauchyRiemannEquationAEOn_iff.1 h).mono fun _ hx ↦ ⟨hts hx.1, hx.2⟩)

/-- Replacing the field by an almost-everywhere equal one preserves the equation. -/
theorem congr_deriv_of_isNullSet (h : IsCauchyRiemannEquationAEOn ν u du s)
    (hdu : IsNullSet IX {x ∈ s | du x ≠ du' x}) : IsCauchyRiemannEquationAEOn ν u du' s := by
  classical
  rw [isCauchyRiemannEquationAEOn_iff] at h ⊢
  apply (IsNullSet.union h hdu).mono
  intro x hx
  by_cases hEq : du x = du' x
  · exact Or.inl ⟨hx.1, fun hbad ↦ hx.2 (hEq ▸ hbad)⟩
  · exact Or.inr ⟨hx.1, hEq⟩

end IsCauchyRiemannEquationAEOn

namespace IsWeakPseudoholomorphicOnGroupoid

/-- Assemble a weak solution from Sobolev membership and a weak differential satisfying the
intrinsic equation. -/
theorem intro (hu : MemWkpLocMapOnGroupoid G IX I p 1 u s)
    (hdu : HasWeakMFDerivOnGroupoid G IX I u du s) (heq : IsCauchyRiemannEquationAEOn ν u du s) :
    IsWeakPseudoholomorphicOnGroupoid G ν p u s :=
  isWeakPseudoholomorphicOnGroupoid_iff.2 ⟨hu, du, hdu, heq⟩

/-- A weak solution for `G` is a first-order local Sobolev map in `G`. -/
theorem memWkpLocMapOnGroupoid (h : IsWeakPseudoholomorphicOnGroupoid G ν p u s) :
    MemWkpLocMapOnGroupoid G IX I p 1 u s := (isWeakPseudoholomorphicOnGroupoid_iff.1 h).1

/-- A weak solution is continuous on its domain. -/
theorem continuousOn (h : IsWeakPseudoholomorphicOnGroupoid G ν p u s) : ContinuousOn u s :=
  h.memWkpLocMapOnGroupoid.continuousOn

/-- Restriction preserves weak solutions. -/
theorem mono (h : IsWeakPseudoholomorphicOnGroupoid G ν p u s) (hts : t ⊆ s) :
    IsWeakPseudoholomorphicOnGroupoid G ν p u t := by
  obtain ⟨hu, du, hdu, heq⟩ := isWeakPseudoholomorphicOnGroupoid_iff.1 h
  exact IsWeakPseudoholomorphicOnGroupoid.intro (hu.mono hts) (hdu.mono hts) (heq.mono hts)

/-- The equation holds with every weak differential on an open set. -/
theorem isCauchyRiemannEquationAEOn_of_hasWeakMFDerivOnGroupoid [HasGroupoid X G]
    (h : IsWeakPseudoholomorphicOnGroupoid G ν p u s) (hs : IsOpen s)
    (hdu : HasWeakMFDerivOnGroupoid G IX I u du s) : IsCauchyRiemannEquationAEOn ν u du s := by
  obtain ⟨_, _, hD, heq⟩ := isWeakPseudoholomorphicOnGroupoid_iff.1 h
  exact heq.congr_deriv_of_isNullSet (hD.isNullSet_ne hs hdu)

end IsWeakPseudoholomorphicOnGroupoid

section Locality

variable [HasGroupoid X G] [I.Boundaryless]
  [LindelofSpace X]
  (hG : G.maximalAtlas X ⊆ IsManifold.maximalAtlas IX 1 X)
include hG

/-- On open sets, local Sobolev regularity and the equation for every weak differential
characterize the intrinsic weak equation. -/
theorem isWeakPseudoholomorphicOnGroupoid_iff_forall_hasWeakMFDerivOnGroupoid (hs : IsOpen s) :
    IsWeakPseudoholomorphicOnGroupoid G ν p u s ↔
      MemWkpLocMapOnGroupoid G IX I p 1 u s ∧
      ∀ du, HasWeakMFDerivOnGroupoid G IX I u du s → IsCauchyRiemannEquationAEOn ν u du s := by
  refine ⟨fun h ↦ ⟨h.memWkpLocMapOnGroupoid,
    fun _ ↦ h.isCauchyRiemannEquationAEOn_of_hasWeakMFDerivOnGroupoid hs⟩,
    fun ⟨hu, heq⟩ ↦ ?_⟩
  obtain ⟨du, hdu⟩ := hu.exists_hasWeakMFDerivOnGroupoid hG hs
  exact IsWeakPseudoholomorphicOnGroupoid.intro hu hdu (heq du hdu)

/-- The intrinsic weak equation is local on open subsets, for a fixed groupoid and a fixed
choice of source and target structures and inhomogeneous term. -/
theorem isWeakPseudoholomorphicOnGroupoid_iff_locally [CompleteSpace E] (hs : IsOpen s) :
    IsWeakPseudoholomorphicOnGroupoid G ν p u s ↔
      ∀ x ∈ s, ∃ U, IsOpen U ∧ x ∈ U ∧ IsWeakPseudoholomorphicOnGroupoid G ν p u (s ∩ U) := by
  refine ⟨fun h _ _ ↦ ⟨univ, isOpen_univ, mem_univ _, h.mono inter_subset_left⟩, fun h ↦ ?_⟩
  rw [isWeakPseudoholomorphicOnGroupoid_iff_forall_hasWeakMFDerivOnGroupoid hG hs]
  refine ⟨memWkpLocMapOnGroupoid_iff_locally.2 ?_, fun du hdu ↦ ?_⟩
  · intro x hx
    obtain ⟨U, hU, hxU, hu⟩ := h x hx
    refine ⟨s ∩ U, inter_mem self_mem_nhdsWithin ?_, hu.memWkpLocMapOnGroupoid⟩
    exact mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)
  · refine isCauchyRiemannEquationAEOn_iff.2 (isNullSet_iff_forall_exists_nhds.2 fun x hx ↦ ?_)
    obtain ⟨U, hU, hxU, hu⟩ := h x hx.1
    have huEq := hu.isCauchyRiemannEquationAEOn_of_hasWeakMFDerivOnGroupoid (hs.inter hU)
      (hdu.mono inter_subset_left)
    exact ⟨U, hU.mem_nhds hxU, (isCauchyRiemannEquationAEOn_iff.1 huEq).mono
      fun _ hy ↦ ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

/-- A map solves the intrinsic equation on a union of open sets exactly when it solves it on
each member of that union. -/
theorem isWeakPseudoholomorphicOnGroupoid_iUnion_iff [CompleteSpace E] {ι : Type*} {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) : IsWeakPseudoholomorphicOnGroupoid G ν p u (⋃ i, U i) ↔
      ∀ i, IsWeakPseudoholomorphicOnGroupoid G ν p u (U i) := by
  refine ⟨fun h i ↦ h.mono (subset_iUnion U i), fun h ↦ ?_⟩
  apply (isWeakPseudoholomorphicOnGroupoid_iff_locally hG (isOpen_iUnion hU)).2
  intro x hx
  obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
  exact ⟨U i, hU i, hxi, (h i).mono inter_subset_right⟩

end Locality

end TauCeti
