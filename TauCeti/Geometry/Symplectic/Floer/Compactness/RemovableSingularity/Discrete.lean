/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity
import TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Topology.Codiscrete

/-!
# Removal of a discrete set of finite-energy punctures in a closed manifold

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, taming a smooth almost complex structure `J₀`, and let `u` be a `C¹`,
`J₀`-holomorphic map on `U \ Z` for an open set `U` of `ℝ × ℝ` and a set `Z` without accumulation
points in `U` (`Zᶜ ∈ Filter.codiscreteWithin U`), for instance a finite set. If the energy density
of `u` is integrable on `U`, then `u` extends across the points of `Z` in `U` to a smooth map on
`U` which is `J₀`-holomorphic on all of `U`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_eqOn_and_contMDiffOn_of_finite_energy`).

This is the form in which the removal of singularities is applied to the limits of Gromov–Floer
compactness, which converge off the finitely many bubbling points: the limit of rescaled Floer
solutions at a bubbling point is holomorphic for the structure frozen there off its own bubbling
points, and extends across them.

Each point `z` of `Z` in `U` has a punctured disc `B_R(z) \ {z}` in `U \ Z`, across which the
removal of one puncture
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiffOn_update_of_finite_energy`) fills `u`
smoothly with its limit at `z`. Doing this at every such point gives a map which near each point of
`U` agrees either with `u`, smooth off `Z` by elliptic regularity, or with one of these fillings.
It is holomorphic off `Z` because the Floer equation only depends on the germ of the map
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq`), and at the points
of `Z` by continuity
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_ne`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.5
  (removal of singularities).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M}

open Classical in
/-- **Smooth removal of a discrete set of finite-energy punctures in a closed manifold.** Let `ω`
be a nondegenerate two-form on a compact boundaryless manifold `M` taming a smooth almost complex
structure `J₀`, uniformly tame with respect to an injective differentiable map `e : M → F` with
constant `c > 0`. Let `U` be an open set of `ℝ × ℝ` and `Z` a set without accumulation points in
`U`, such as a finite set. Let `u` be `C¹` and `J₀`-holomorphic on `U \ Z`, with integrable energy
density `ω(∂ₛu, ∂ₜu)` on `U`. Then there is a map `v`, equal to `u` on `U \ Z`, which is smooth and
`J₀`-holomorphic on `U`. -/
theorem IsNondegenerate.exists_eqOn_and_contMDiffOn_of_finite_energy
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {u : ℝ × ℝ → M} {U Z : Set (ℝ × ℝ)} (hU : IsOpen U) (hZ : Zᶜ ∈ codiscreteWithin U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (U \ Z))
    (hhol : ∀ z ∈ U \ Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) U) :
    ∃ v : ℝ × ℝ → M, EqOn v u (U \ Z) ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v U ∧
      ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (v z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v z).toLinearMap := by
  have : Nonempty M := ⟨u 0⟩
  -- `U \ Z` is open, and `u` is smooth on it by elliptic regularity.
  have hUZ : IsOpen (U \ Z) := hU.sdiff_of_compl_mem_codiscreteWithin hZ
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u (U \ Z) :=
    ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero J₀ hUZ hu hhol
  -- At each point of `Z` in `U`, the filling of `u` by its limit is smooth on a small disc.
  have hfill (z : ℝ × ℝ) (hz : z ∈ U ∩ Z) : ∃ q : M, ∃ R > 0, ball z R ⊆ U ∧
      (∀ y ∈ ball z R, y ≠ z → y ∉ Z) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (update u z q) (ball z R) := by
    obtain ⟨R, hR, hsub⟩ :=
      Metric.mem_nhdsWithin_iff.1 (hU.sdiff_mem_nhdsNE_of_compl_mem_codiscreteWithin hZ hz.1)
    have hRU : ball z R ⊆ U := fun y hy ↦ by
      by_cases hyz : y = z
      · exact hyz ▸ hz.1
      · exact (hsub ⟨hy, hyz⟩).1
    obtain ⟨q, -, hq⟩ := hω.exists_contMDiffOn_update_of_finite_energy J₀ hJ₀ he he_inj hc hJc
      hR (hu.mono hsub) (fun y hy ↦ hhol y (hsub hy)) (hint.mono_set hRU)
    exact ⟨q, R, hR, hRU, fun y hy hyz ↦ (hsub ⟨hy, hyz⟩).2, hq⟩
  choose! q R hR hRU hRZ hq using hfill
  set v : ℝ × ℝ → M := fun y ↦ if y ∈ Z then q y else u y with hv
  have hvu : EqOn v u (U \ Z) := fun y hy ↦ by simp [hv, hy.2]
  -- Near a point of `U \ Z` the map `v` is `u`; near a point `z` of `U ∩ Z` it is the filling.
  have hout (y : ℝ × ℝ) (hy : y ∈ U \ Z) : v =ᶠ[𝓝 y] u :=
    (hUZ.eventually_mem hy).mono fun _ hy' ↦ hvu hy'
  have hin (z : ℝ × ℝ) (hz : z ∈ U ∩ Z) : v =ᶠ[𝓝 z] update u z (q z) := by
    filter_upwards [ball_mem_nhds z (hR z hz)] with y hy
    by_cases hyz : y = z
    · subst hyz
      simp [hv, hz.2]
    · simp [hv, hRZ z hz y hy hyz, hyz]
  have hsmooth (y : ℝ × ℝ) (hy : y ∈ U) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v y := by
    by_cases hyZ : y ∈ Z
    · exact ((hq y ⟨hy, hyZ⟩).contMDiffAt (ball_mem_nhds y (hR y ⟨hy, hyZ⟩))).congr_of_eventuallyEq
        (hin y ⟨hy, hyZ⟩)
    · exact (hsm.contMDiffAt (hUZ.mem_nhds ⟨hy, hyZ⟩)).congr_of_eventuallyEq (hout y ⟨hy, hyZ⟩)
  have hholv (y : ℝ × ℝ) (hy : y ∈ U \ Z) : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (v y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap :=
    ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hout y hy) (hhol y hy)
  refine ⟨v, hvu, fun y hy ↦ (hsmooth y hy).contMDiffWithinAt, fun y hy ↦ ?_⟩
  by_cases hyZ : y ∈ Z
  · -- At a filled point, holomorphy extends from the punctured disc.
    have hyUZ : y ∈ U ∩ Z := ⟨hy, hyZ⟩
    exact isComplexLinearMap_perturbedMFDeriv_zero_of_forall_ne ω J₀ isOpen_ball
      (fun y' hy' ↦ ((hsmooth y' (hRU y hyUZ hy')).of_le (by norm_cast)).contMDiffWithinAt)
      (mem_ball_self (hR y hyUZ))
      fun y' hy' hne ↦ hholv y' ⟨hRU y hyUZ hy', hRZ y hyUZ y' hy' hne⟩
  · exact hholv y ⟨hy, hyZ⟩

end TauCeti.SmoothTwoForm
