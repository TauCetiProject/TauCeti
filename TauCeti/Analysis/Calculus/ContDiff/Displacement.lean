/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Support
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Derivative bounds for displacements of the identity

A map `v ↦ v + u v` close to the identity is described by its displacement `u`, and it is
`C^n`-close to the identity when the derivatives of `u` of order at most `n` are small. This file
controls the displacements produced by the two usual constructions of such maps, building on the
Leibniz and Faà di Bruno bounds of `TauCeti.Analysis.Calculus.ContDiff.Bounds`.

* A displacement `w` defined along the image of a map is carried to the target by a left inverse
  `r` and cut off by a compactly supported function `χ`, giving `v ↦ χ v • w (r v)`. Its
  derivatives are bounded by one constant times those of `w` on `r '' tsupport χ`, uniformly in
  `w` (`TauCeti.exists_norm_iteratedFDeriv_smul_comp_le`).
* The composite of `v ↦ v + u₁ v` and `v ↦ v + u₂ v` has displacement
  `v ↦ u₁ v + u₂ (v + u₁ v)`, whose derivatives are small when those of `u₁` and `u₂` are
  (`TauCeti.norm_iteratedFDeriv_add_comp_le`) and whose support lies in the union of their
  supports (`TauCeti.tsupport_add_comp_subset`).
* Displacing the values of a map `a` by `u` gives `x ↦ a x + u (a x)`, whose derivative differs
  from that of `a` by at most `‖Du‖ * ‖Da‖` (`TauCeti.norm_fderiv_add_comp_sub_le`).
-/

public section

open Function Set
open scoped ContDiff

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Derivatives of a cut-off displacement.** Let `χ` be a compactly supported `C^n` function, and
let `r` be `C^n` on an open set `R` containing the support of `χ`, with values in an open set `D`.
Then one constant `C` works for all maps `w` which are `C^n` on `D`: if the derivatives of `w` of
order at most `n` are bounded by `ε` on `r '' tsupport χ`, then those of `v ↦ χ v • w (r v)` are
bounded by `C * max ε 0` everywhere. -/
theorem exists_norm_iteratedFDeriv_smul_comp_le {n : ℕ} {χ : E → 𝕜} {r : E → F} {R : Set E}
    {D : Set F} (hχ : ContDiff 𝕜 n χ) (hc : HasCompactSupport χ) (hR : IsOpen R)
    (hr : ContDiffOn 𝕜 n r R) (hD : IsOpen D) (hrD : MapsTo r R D) (hχR : tsupport χ ⊆ R) :
    ∃ C, 0 ≤ C ∧ ∀ w : F → G, ContDiffOn 𝕜 n w D → ∀ ε : ℝ,
      (∀ k ≤ n, ∀ x ∈ r '' tsupport χ, ‖iteratedFDeriv 𝕜 k w x‖ ≤ ε) →
      ∀ k ≤ n, ∀ v, ‖iteratedFDeriv 𝕜 k (fun v ↦ χ v • w (r v)) v‖ ≤ C * max ε 0 := by
  obtain ⟨M, -, hM⟩ := hr.exists_nonneg_bound_iteratedFDeriv_of_isOpen hR hc hχR
  obtain ⟨L, hL0, hL⟩ := hχ.contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_univ
    hc (subset_univ _)
  refine ⟨2 ^ n * L * (n.factorial * max 1 M ^ n), by positivity, fun w hw ε hwε k hk v ↦ ?_⟩
  by_cases hv : v ∈ tsupport χ
  · -- On the support of `χ`, combine the Leibniz bound with the Faà di Bruno bound for `w ∘ r`.
    have hwr : ContDiffOn 𝕜 n (w ∘ r) R := hw.comp hr hrD
    refine (norm_iteratedFDeriv_smul_le_of_uniform_bounds hR (hχR hv) hχ.contDiffOn hwr
      (fun i hi ↦ hL i hi v hv) (B := n.factorial * max ε 0 * max 1 M ^ n) (fun i hi ↦ ?_) k
      hk).trans_eq (by ring)
    have hi' : (i : ℕ∞ω) ≤ n := by exact_mod_cast hi
    refine (norm_iteratedFDeriv_comp_le_of_contDiffAt (D := max 1 M)
      ((hw.contDiffAt (hD.mem_nhds (hrD (hχR hv)))).of_le hi')
      ((hr.contDiffAt (hR.mem_nhds (hχR hv))).of_le hi')
      (fun j hj ↦ (hwε j (hj.trans hi) _ (mem_image_of_mem r hv)).trans (le_max_left ε 0))
      fun j hj hji ↦ ((hM j (hji.trans hi) v hv).trans (le_max_right 1 M)).trans
        (le_self_pow₀ (le_max_left 1 M) (by omega))).trans ?_
    gcongr
    exact le_max_left 1 M
  · -- Off the support of `χ`, all derivatives vanish.
    have h0 : v ∉ tsupport fun v ↦ χ v • w (r v) := fun h ↦ hv (tsupport_smul_subset_left χ _ h)
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ h0 (tsupport_iteratedFDeriv_subset k h), norm_zero]
    positivity

/-- **Derivatives of the displacement of a composite.** Let the displacements `u₁` and `u₂` of the
maps `v ↦ v + u₁ v` and `v ↦ v + u₂ v` be `C^n`, with derivatives of order at most `n` bounded by
`ε₁ ≤ 1` and by `ε₂`. Then the derivatives of order at most `n` of the displacement
`v ↦ u₁ v + u₂ (v + u₁ v)` of their composite are bounded by `ε₁ + n! ε₂ 2ⁿ`. -/
theorem norm_iteratedFDeriv_add_comp_le {n : ℕ} {u₁ u₂ : E → E} {ε₁ ε₂ : ℝ}
    (hu₁ : ContDiff 𝕜 n u₁) (hu₂ : ContDiff 𝕜 n u₂) (h1 : ε₁ ≤ 1)
    (h₁ : ∀ k ≤ n, ∀ v, ‖iteratedFDeriv 𝕜 k u₁ v‖ ≤ ε₁)
    (h₂ : ∀ k ≤ n, ∀ v, ‖iteratedFDeriv 𝕜 k u₂ v‖ ≤ ε₂) {k : ℕ} (hk : k ≤ n) (v : E) :
    ‖iteratedFDeriv 𝕜 k (fun v ↦ u₁ v + u₂ (v + u₁ v)) v‖ ≤ ε₁ + n.factorial * ε₂ * 2 ^ n := by
  have hk' : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  have hid : ContDiff 𝕜 n fun v ↦ v + u₁ v := contDiff_id.add hu₁
  have hcomp : ContDiff 𝕜 n fun v ↦ u₂ (v + u₁ v) := hu₂.comp hid
  rw [fun_iteratedFDeriv_add_apply (hu₁.contDiffAt.of_le hk') (hcomp.contDiffAt.of_le hk')]
  -- The derivatives of `v ↦ v + u₁ v` of positive order are bounded by `1 + ε₁ ≤ 2`.
  refine norm_add_le_of_le (h₁ k hk v) (norm_iteratedFDeriv_comp_le_factorial_mul_pow hu₂ hid hk v
    one_le_two (fun j hj ↦ h₂ j hj _) fun j hj hjn ↦ ?_)
  have hj' : (j : ℕ∞ω) ≤ n := by exact_mod_cast hjn
  rw [fun_iteratedFDeriv_add_apply contDiffAt_fun_id (hu₁.contDiffAt.of_le hj')]
  exact (norm_add_le_of_le (norm_iteratedFDeriv_id_le_one hj v) ((h₁ j hjn v).trans h1)).trans_eq
    one_add_one_eq_two

/-- The displacement `v ↦ u₁ v + u₂ (v + u₁ v)` of the composite of the maps `v ↦ v + u₁ v` and
`v ↦ v + u₂ v` has topological support in the union of those of `u₁` and `u₂`. -/
theorem tsupport_add_comp_subset {X : Type*} [TopologicalSpace X] [AddZeroClass X]
    (u₁ u₂ : X → X) : tsupport (fun v ↦ u₁ v + u₂ (v + u₁ v)) ⊆ tsupport u₁ ∪ tsupport u₂ := by
  refine closure_minimal (fun v hv ↦ ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
  by_contra h
  rw [mem_union, not_or] at h
  have h1 := image_eq_zero_of_notMem_tsupport h.1
  exact hv (by simp [h1, image_eq_zero_of_notMem_tsupport h.2])

/-- **First derivative of a displaced map.** Displacing the values of `a` by `u` changes the
derivative of `a` at `x` by at most `‖Du (a x)‖ * ‖Da x‖`. The value itself changes by `u (a x)`. -/
theorem norm_fderiv_add_comp_sub_le {a : E → F} {u : F → F} {x : E}
    (hu : DifferentiableAt 𝕜 u (a x)) (ha : DifferentiableAt 𝕜 a x) :
    ‖fderiv 𝕜 (fun x ↦ a x + u (a x)) x - fderiv 𝕜 a x‖ ≤
      ‖fderiv 𝕜 u (a x)‖ * ‖fderiv 𝕜 a x‖ := by
  have h : HasFDerivAt (fun x ↦ a x + u (a x)) _ x :=
    ha.hasFDerivAt.add (hu.hasFDerivAt.comp x ha.hasFDerivAt)
  rw [h.fderiv, add_sub_cancel_left]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end TauCeti
