/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Bidual
import TauCeti.Analysis.Normed.Operator.RingOpNorm.OpenMapping
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# The Grothendieck property

A normed space is Grothendieck if every sequence in its continuous dual that converges in the
weak-star topology also converges in the weak topology to the same limit. The property is
equivalent to the corresponding assertion for null sequences. Reflexive spaces have the property.
It passes to continuous linear retracts, including topologically complemented submodules. Over
`ℝ` or `ℂ`, it also passes to open quotients and along surjective bounded linear maps between
Banach spaces.

## References

* P. van den Bosch, *GrothendieckMarcinkiewicz*, `GM.IsGrothendieck`,
  `GM.isGrothendieck_iff_convergent`, `GM.IsReflexive.isGrothendieck` and
  `GM.IsGrothendieck.of_retract` and `GM.IsGrothendieck.of_surjective` (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/tree/d21e468561467f1c8944006c718fea52ce016e4b>
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (𝕜 E) in
/-- A space is Grothendieck if weak-star convergent sequences in its continuous dual also
converge weakly to the same limit. Adapted from `GM.IsGrothendieck` in van den Bosch's
*GrothendieckMarcinkiewicz* (Apache-2.0). -/
def IsGrothendieck : Prop :=
  ∀ (u : ℕ → StrongDual 𝕜 E) (u₀ : StrongDual 𝕜 E),
    Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop (𝓝 (StrongDual.toWeakDual u₀)) →
      Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (u n)) atTop
        (𝓝 (toWeakSpace 𝕜 (StrongDual 𝕜 E) u₀))

/-- The weak-star to weak convergence implication defining the Grothendieck property. -/
theorem isGrothendieck_def :
    IsGrothendieck 𝕜 E ↔ ∀ (u : ℕ → StrongDual 𝕜 E) (u₀ : StrongDual 𝕜 E),
    Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop (𝓝 (StrongDual.toWeakDual u₀)) →
      Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (u n)) atTop
        (𝓝 (toWeakSpace 𝕜 (StrongDual 𝕜 E) u₀)) :=
  Iff.rfl

/-- The Grothendieck property expressed in terms of scalar evaluations in the space and bidual. -/
theorem isGrothendieck_iff_forall_eval_tendsto :
    IsGrothendieck 𝕜 E ↔ ∀ (u : ℕ → StrongDual 𝕜 E) (u₀ : StrongDual 𝕜 E),
      (∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x))) →
      ∀ φ : StrongDual 𝕜 (StrongDual 𝕜 E), Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ u₀)) := by
  simp only [isGrothendieck_def, WeakDual.tendsto_iff_forall_eval_tendsto,
    StrongDual.toWeakDual_apply, tendsto_toWeakSpace_iff_forall_eval_tendsto]

/-- It suffices to test the Grothendieck property on weak-star null sequences.
Adapted from `GM.isGrothendieck_iff_convergent` in van den Bosch's formalization. -/
theorem isGrothendieck_iff_forall_eval_tendsto_zero :
    IsGrothendieck 𝕜 E ↔ ∀ u : ℕ → StrongDual 𝕜 E,
      (∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 0)) →
      ∀ φ : StrongDual 𝕜 (StrongDual 𝕜 E), Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0) := by
  rw [isGrothendieck_iff_forall_eval_tendsto]
  constructor
  · intro h u hu φ
    simpa using h u 0 (by simpa using hu) φ
  · intro h u u₀ hu φ
    apply tendsto_sub_nhds_zero_iff.mp
    simpa only [map_sub] using h (fun n ↦ u n - u₀)
      (fun x ↦ by
        simpa only [sub_apply] using tendsto_sub_nhds_zero_iff.mpr (hu x)) φ

/-- The Grothendieck property is equivalent to weak convergence to zero of every
weak-star null sequence in the continuous dual. -/
theorem isGrothendieck_iff_tendsto_zero :
    IsGrothendieck 𝕜 E ↔ ∀ u : ℕ → StrongDual 𝕜 E,
      Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (u n)) atTop (𝓝 0) := by
  have hzero (y : E) : (0 : WeakDual 𝕜 E) y = 0 := by
    rw [← WeakDual.pairing_apply_apply, map_zero, LinearMap.zero_apply]
  rw [← map_zero (toWeakSpace 𝕜 (StrongDual 𝕜 E)),
    isGrothendieck_iff_forall_eval_tendsto_zero]
  simp only [WeakDual.tendsto_iff_forall_eval_tendsto, StrongDual.toWeakDual_apply, hzero,
    tendsto_toWeakSpace_iff_forall_eval_tendsto]
  simp only [map_zero]

/-- Reflexive spaces are Grothendieck. This uses the bidual evaluation argument from
`GM.IsReflexive.isGrothendieck` in van den Bosch's formalization. -/
theorem _root_.Function.Surjective.isGrothendieck_of_inclusionInDoubleDual
    (h : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) : IsGrothendieck 𝕜 E := by
  rw [isGrothendieck_iff_forall_eval_tendsto]
  intro u u₀ hu φ
  obtain ⟨x, rfl⟩ := h φ
  simpa only [NormedSpace.dual_def] using hu x

/-- The Grothendieck property passes along a continuous linear map whose bidual is
surjective. -/
theorem IsGrothendieck.of_surjective_bidual (hE : IsGrothendieck 𝕜 E) (T : E →L[𝕜] F)
    (hT : Function.Surjective (ContinuousLinearMap.precomp 𝕜 (T.precomp 𝕜) :
      StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F))) :
    IsGrothendieck 𝕜 F := by
  rw [isGrothendieck_iff_forall_eval_tendsto] at hE ⊢
  intro u u₀ hu φ
  obtain ⟨ψ, rfl⟩ := hT φ
  simpa only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply] using
    hE (fun n ↦ (u n).comp T) (u₀.comp T) (fun x ↦ hu (T x)) ψ

/-- A continuous linear retract of a Grothendieck space is Grothendieck.
Adapted from `GM.IsGrothendieck.of_retract` in van den Bosch's formalization. -/
theorem IsGrothendieck.of_retract (hE : IsGrothendieck 𝕜 E) (P : E →L[𝕜] F) (J : F →L[𝕜] E)
    (hPJ : Function.LeftInverse P J) : IsGrothendieck 𝕜 F := by
  exact hE.of_surjective_bidual P
    ((hPJ.precomp (G := 𝕜)).precomp (G := 𝕜)).surjective

/-- A continuous linear equivalence preserves the Grothendieck property. -/
theorem _root_.ContinuousLinearEquiv.isGrothendieck_iff (e : E ≃L[𝕜] F) :
    IsGrothendieck 𝕜 E ↔ IsGrothendieck 𝕜 F :=
  ⟨fun h ↦ h.of_retract e.toContinuousLinearMap e.symm.toContinuousLinearMap e.right_inv,
    fun h ↦ h.of_retract e.symm.toContinuousLinearMap e.toContinuousLinearMap e.left_inv⟩

/-- The Grothendieck property passes to topologically complemented submodules, i.e. those
admitting a continuous linear projection. -/
theorem IsGrothendieck.of_closedComplemented (hE : IsGrothendieck 𝕜 E) {p : Submodule 𝕜 E}
    (hp : p.ClosedComplemented) : IsGrothendieck 𝕜 p := by
  obtain ⟨P, hP⟩ := hp
  exact hE.of_retract P p.subtypeL fun x ↦ by
    simpa only [Submodule.subtypeL_apply] using hP x

/-- The Grothendieck property passes to open continuous linear quotients over `ℝ` or `ℂ`.
Adapted from `GM.IsGrothendieck.of_surjective` in van den Bosch's formalization. -/
theorem IsGrothendieck.of_isOpenMap {𝕂 X Y : Type*}
    [NontriviallyNormedField 𝕂] [IsRCLikeNormedField 𝕂]
    [SeminormedAddCommGroup X] [NormedSpace 𝕂 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕂 Y]
    (hX : IsGrothendieck 𝕂 X) (T : X →L[𝕂] Y) (hT : IsOpenMap T) :
    IsGrothendieck 𝕂 Y :=
  hX.of_surjective_bidual T (T.surjective_precomp_precomp_of_isOpenMap hT)

/-- Over `ℝ` or `ℂ`, the Grothendieck property passes to surjective bounded linear images
between Banach spaces. -/
theorem IsGrothendieck.of_surjective {𝕂 X Y : Type*}
    [NontriviallyNormedField 𝕂] [IsRCLikeNormedField 𝕂]
    [SeminormedAddCommGroup X] [NormedSpace 𝕂 X] [CompleteSpace X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕂 Y] [CompleteSpace Y]
    (hX : IsGrothendieck 𝕂 X) (T : X →L[𝕂] Y) (hT : Function.Surjective T) :
    IsGrothendieck 𝕂 Y :=
  hX.of_surjective_bidual T (T.surjective_precomp_precomp_of_isOpenMap_separationQuotient (by
    let A := (SeparationQuotient.mkCLM 𝕂 Y).comp T
    exact A.toLinearMap.isOpenMap_of_isTate A.continuous
      (SeparationQuotient.surjective_mk.comp hT)))

end TauCeti
