/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.WeightedIntegral.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Volume
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
import TauCeti.Geometry.Manifold.Groupoid.WeightedIntegral.Family
import TauCeti.Geometry.Manifold.Orientation.TopForm.Family
import TauCeti.Geometry.Manifold.Topology

/-!
# Volume forms of families of nondegenerate two-forms

Let `τ` be a smooth two-form on a product `N × M`, a smooth family of two-forms on `M` with
parameter in the manifold `N`: its members are the slices `α_p = ι_p^* τ` along the inclusions
`ι_p : y ↦ (p, y)`. Suppose that all the slices are nondegenerate. Then the `α_p`, for `p` in a
preconnected set of parameters, all define the same symplectic orientation of `M`
(`TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation_eq_of_mpullback_prodMk`), since the volume
forms `α_p ^ n / n!` vanish nowhere and depend continuously on `p`. As `N` is locally connected, the
orientation is locally constant in `p`.

If moreover `M` is the manifold of objects of a groupoid with continuous target map, and a compact
set meets every isomorphism class, then the weighted integral of `α_p ^ n / n!` in the symplectic
orientation (`TauCeti.Quiver.weightedIntegral`) depends continuously on `p`
(`TauCeti.SmoothTwoForm.continuous_weightedIntegral_volumeForm_of_mpullback_prodMk`). The weighted
integrals of `α_p ^ n / n!` are nonnegative, with no condition on the topology of the groupoid
(`TauCeti.SmoothTwoForm.IsNondegenerate.weightedIntegral_volumeForm_nonneg`).

These are statements about weighted integrals: the forms need not be closed or invariant under the
arrows, and the groupoid need not present an orbifold. They apply to orbifold volumes when the
groupoid is a proper étale presentation of an orbifold and the `α_p` are symplectic forms invariant
under its arrows. Then `α_p` is a symplectic form on the orbifold, and the weighted integral of
`α_p ^ n / n!` is its symplectic volume.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation_eq_of_mpullback_prodMk`: the symplectic
  orientation of a smooth family of nondegenerate two-forms is constant on preconnected sets of
  parameters.
* `TauCeti.SmoothTwoForm.IsNondegenerate.weightedIntegral_volumeForm_nonneg`: weighted integrals of
  the volume forms of nondegenerate two-forms are nonnegative.
* `TauCeti.SmoothTwoForm.continuous_weightedIntegral_volumeForm_of_mpullback_prodMk`: the weighted
  integral of the volume form is continuous along a smooth family of nondegenerate two-forms.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Section 2.1 and Chapter 3.
* A. Weinstein, *The volume of a differentiable stack*, Lett. Math. Phys. 90 (2009), 353–371
  (symplectic volumes of étale groupoids with cutoff functions).
-/

public section

noncomputable section

open Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
  {τ : SmoothTwoForm (J.prod I) (N × M)} {α : N → SmoothTwoForm I M}

/-- **The symplectic orientation is constant along a smooth family of nondegenerate two-forms.** Let
`S` be a preconnected set of parameters in a manifold `N`, and let `α_p`, for `p ∈ S`, be
nondegenerate two-forms on `M`, the slices `ι_p^* τ` of one smooth two-form `τ` on `N × M`. Then all
the `α_p` with `p ∈ S` define the same symplectic orientation. Nothing is assumed of the `α_p` with
`p ∉ S`. -/
theorem IsNondegenerate.volumeOrientation_eq_of_mpullback_prodMk {S : Set N}
    (hS : IsPreconnected S) (hα : ∀ p ∈ S, (α p).IsNondegenerate)
    (hατ : ∀ p ∈ S, (α p).val = mpullback I (J.prod I) (Prod.mk p) τ.val)
    (hn : finrank ℝ E = 2 * n) {p q : N} (hp : p ∈ S) (hq : q ∈ S) :
    (hα p hp).volumeOrientation hn = (hα q hq).volumeOrientation hn := by
  rw [volumeOrientation_eq_ofTopForm, volumeOrientation_eq_ofTopForm]
  refine Manifold.Orientation.ofTopForm_eq_of_forall_continuousOn hS hn
    (θ := fun p ↦ ((α p).volumeForm n).val)
    (fun p _ ↦ ((α p).volumeForm n).isSmoothForm.of_le bot_le)
    (fun p hp ↦ (hα p hp).volumeForm_apply_ne_zero hn) (fun x ↦ ?_) hp hq
  refine (((τ.volumeForm n).isSmoothForm.of_le bot_le).continuous_mpullback_prodMk_apply
    x).continuousOn.congr fun p hp ↦ ?_
  simp only [← mpullback_volumeForm (hατ p hp).symm]

section Groupoid

variable {C : Type*} [CategoryTheory.Groupoid C] [TopologicalSpace C] [ChartedSpace H C]
  [IsManifold I ∞ C] [TopologicalSpace (Quiver.Total C)] {K : Set C}

/-- **Weighted integrals of symplectic volume forms are nonnegative.** Let the objects of a
groupoid form a manifold with a nondegenerate two-form `β`. Then the weighted integral of
`β ^ n / n!` in the symplectic orientation is nonnegative. No condition on the topology of the
groupoid is needed: the weighted integral is zero when there is no continuous cutoff function or the
integrand is not integrable. For an invariant symplectic form on a proper étale presentation of an
orbifold, this is the symplectic volume of the orbifold. -/
theorem IsNondegenerate.weightedIntegral_volumeForm_nonneg
    {β : SmoothTwoForm I C} (hβ : β.IsNondegenerate) (hn : finrank ℝ E = 2 * n) :
    0 ≤ Quiver.weightedIntegral (hβ.volumeOrientation hn) (β.volumeForm n).val := by
  by_cases hcut : ∃ c : C → ℝ, Quiver.IsCutoff c ∧ Continuous c
  · obtain ⟨c, hc, -, hint⟩ :=
      Quiver.exists_isCutoff_forall_weightedIntegral_eq (I := I) (k := 2 * n) hcut
    rw [hint, volumeOrientation_eq_ofTopForm]
    exact integralTopForm_ofTopForm_smul_nonneg hn _ _ hc.nonneg
  · rw [Quiver.weightedIntegral_of_not_exists hcut]

/-- **Weighted integrals of volume forms are continuous along a smooth family of two-forms.** Let
the objects of a groupoid `C` with continuous target map form a manifold, and let a compact set of
objects meet every isomorphism class. Let `β_p`, for `p` in a manifold `N`, be nondegenerate
two-forms on the objects, the slices `ι_p^* τ` of one smooth two-form `τ` on `N × C`. Then the
weighted integral of `β_p ^ n / n!`, in the symplectic orientation of `β_p`, is continuous in `p`.
For invariant symplectic forms on a proper étale presentation of an orbifold, these are the
symplectic volumes of the orbifold. -/
theorem continuous_weightedIntegral_volumeForm_of_mpullback_prodMk
    {τ : SmoothTwoForm (J.prod I) (N × C)} {β : N → SmoothTwoForm I C}
    (hβ : ∀ p, (β p).IsNondegenerate)
    (hβτ : ∀ p, (β p).val = mpullback I (J.prod I) (Prod.mk p) τ.val)
    (hn : finrank ℝ E = 2 * n) (ht : Continuous (Quiver.Total.right : Quiver.Total C → C))
    (hK : IsCompact K) (hKC : ∀ y, ∃ x ∈ K, Nonempty (x ⟶ y)) :
    Continuous fun p ↦
      Quiver.weightedIntegral ((hβ p).volumeOrientation hn) ((β p).volumeForm n).val := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  -- Near `p₀` all the volume forms are integrated in the symplectic orientation at `p₀`.
  have : LocallyPathConnectedSpace N := J.locallyPathConnectedSpace_of_chartedSpace N
  have hor : ∀ᶠ p in 𝓝 p₀, (hβ p).volumeOrientation hn = (hβ p₀).volumeOrientation hn :=
    Filter.eventually_of_mem (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun p hp ↦
      IsNondegenerate.volumeOrientation_eq_of_mpullback_prodMk isPreconnected_connectedComponent
        (fun p _ ↦ hβ p) (fun p _ ↦ hβτ p) hn hp mem_connectedComponent
  suffices hc : Continuous fun p ↦
      Quiver.weightedIntegral ((hβ p₀).volumeOrientation hn) ((β p).volumeForm n).val from
    hc.continuousAt.congr (hor.mono fun p hp ↦ by simp only [hp])
  refine Quiver.continuous_weightedIntegral_of_continuousOn_inChartAt ht _ hK
    (fun p y _ ↦ ?_) fun x ↦ ?_
  · obtain ⟨x, hx, ⟨a⟩⟩ := hKC y
    exact ⟨⟨x, y, a⟩, hx, rfl⟩
  · simp only [← mpullback_volumeForm (hβτ _).symm]
    exact ((τ.volumeForm n).isSmoothForm.of_le bot_le).continuousOn_inChartAt_mpullback_prodMk x

end Groupoid

end SmoothTwoForm

end TauCeti
