/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The Grothendieck property

A normed space is Grothendieck if every sequence in its continuous dual that converges in the
weak-star topology also converges in the weak topology to the same limit. The property is
equivalent to the corresponding assertion for null sequences. Reflexive spaces have the property.
It passes to continuous linear retracts (including complemented submodules) and to images of
surjective bounded linear maps between Banach spaces over `ℝ` or `ℂ`.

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

/-- The Grothendieck property expressed in terms of scalar evaluations in the space and bidual. -/
theorem isGrothendieck_iff_forall_eval_tendsto :
    IsGrothendieck 𝕜 E ↔ ∀ (u : ℕ → StrongDual 𝕜 E) (u₀ : StrongDual 𝕜 E),
      (∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x))) →
      ∀ φ : StrongDual 𝕜 (StrongDual 𝕜 E), Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ u₀)) := by
  unfold IsGrothendieck
  simp only [WeakDual.tendsto_iff_forall_eval_tendsto, StrongDual.toWeakDual_apply,
    (LinearMap.IsWeak.isInducing (WeakSpace.pairing 𝕜 (StrongDual 𝕜 E))).tendsto_nhds_iff,
    Function.comp_def, tendsto_pi_nhds, WeakSpace.pairing_apply_toWeakSpace_apply]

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
    have hsub := h (fun n ↦ u n - u₀) (fun x ↦ by simpa using (hu x).sub_const (u₀ x)) φ
    simpa using hsub.add_const (φ u₀)

/-- Reflexive spaces are Grothendieck. This uses the bidual evaluation argument from
`GM.IsReflexive.isGrothendieck` in van den Bosch's formalization. -/
theorem isGrothendieck_of_surjective_inclusionInDoubleDual
    (h : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) : IsGrothendieck 𝕜 E := by
  rw [isGrothendieck_iff_forall_eval_tendsto]
  intro u u₀ hu φ
  obtain ⟨x, rfl⟩ := h φ
  exact hu x

/-- A continuous linear retract of a Grothendieck space is Grothendieck.
Adapted from `GM.IsGrothendieck.of_retract` in van den Bosch's formalization. -/
theorem IsGrothendieck.of_retract (hE : IsGrothendieck 𝕜 E) (P : E →L[𝕜] F) (J : F →L[𝕜] E)
    (hPJ : Function.LeftInverse P J) : IsGrothendieck 𝕜 F := by
  rw [isGrothendieck_iff_forall_eval_tendsto] at hE ⊢
  intro u u₀ hu φ
  have h := hE (fun n ↦ (u n).comp P) (u₀.comp P) (fun x ↦ hu (P x))
    (φ.comp (J.precomp 𝕜))
  have heval (v : StrongDual 𝕜 F) : (v.comp P).comp J = v :=
    ContinuousLinearMap.ext fun x ↦ congrArg v (hPJ x)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply, heval] using h

/-- The Grothendieck property passes to complemented submodules. -/
theorem IsGrothendieck.of_closedComplemented (hE : IsGrothendieck 𝕜 E) {p : Submodule 𝕜 E}
    (hp : p.ClosedComplemented) : IsGrothendieck 𝕜 p := by
  obtain ⟨P, hP⟩ := hp
  exact hE.of_retract P p.subtypeL hP

/-- The Grothendieck property passes to surjective images between real or complex Banach
spaces. This uses the open mapping and Hahn–Banach argument from `GM.IsGrothendieck.of_surjective`
in van den Bosch's formalization. -/
theorem IsGrothendieck.of_surjective {𝕂 X Y : Type*} [RCLike 𝕂]
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕂 Y] [CompleteSpace Y]
    (hX : IsGrothendieck 𝕂 X) (T : X →L[𝕂] Y) (hT : Function.Surjective T) :
    IsGrothendieck 𝕂 Y := by
  rw [isGrothendieck_iff_forall_eval_tendsto] at hX ⊢
  intro u u₀ hu φ
  let A : StrongDual 𝕂 Y →L[𝕂] StrongDual 𝕂 X := T.precomp 𝕂
  -- The open mapping theorem bounds the inverse of `A` on its range.
  obtain ⟨C, hC, hpre⟩ := T.exists_preimage_norm_le hT
  have hA : AntilipschitzWith ⟨C, hC.le⟩ A := by
    apply A.antilipschitz_of_bound
    intro v
    refine v.opNorm_le_bound (mul_nonneg hC.le (norm_nonneg _)) fun y ↦ ?_
    obtain ⟨x, rfl, hx⟩ := hpre y
    calc
      ‖v (T x)‖ = ‖A v x‖ := rfl
      _ ≤ ‖A v‖ * ‖x‖ := (A v).le_opNorm x
      _ ≤ C * ‖A v‖ * ‖T x‖ := by
        rw [mul_comm C, mul_assoc]
        gcongr
  let e := A.equivRange hA.injective (hA.isClosed_range A.uniformContinuous)
  -- Extend the bidual functional from the range of `A` by Hahn–Banach.
  obtain ⟨ψ, hψ, -⟩ := exists_extension_norm_eq A.range (φ.comp e.symm.toContinuousLinearMap)
  have heval (v : StrongDual 𝕂 Y) : ψ (v.comp T) = φ v := by
    calc
      ψ (v.comp T) = (φ.comp e.symm.toContinuousLinearMap) (e v) := hψ (e v)
      _ = φ v := by simp
  simpa only [heval] using hX (fun n ↦ (u n).comp T) (u₀.comp T) (fun x ↦ hu (T x)) ψ

end TauCeti
