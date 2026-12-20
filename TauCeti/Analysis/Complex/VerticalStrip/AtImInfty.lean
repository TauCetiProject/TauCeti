/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Hadamard

/-!
# Going to `Im τ → ∞` inside a closed vertical strip

The filter `atImInftyInStrip a b` on `ℂ` sends the imaginary part to infinity while keeping the
real part in `[a, b]`, that is, inside Mathlib's closed vertical strip
`verticalClosedStrip a b`. It is nontrivial exactly when `a ≤ b`, witnessed by the vertical line
through `a`.

## Main declarations

* `TauCeti.Complex.HadamardThreeLines.atImInftyInStrip`: the filter
  `comap im atTop ⊓ 𝓟 (verticalClosedStrip a b)`.
* `TauCeti.Complex.HadamardThreeLines.mem_atImInftyInStrip_iff`: a set belongs to the filter
  exactly when it contains every point of the strip above some height.
* `TauCeti.Complex.HadamardThreeLines.tendsto_atImInftyInStrip_iff`: a map tends to the filter
  exactly when its imaginary part tends to infinity and it eventually lies in the strip.
* `TauCeti.Complex.HadamardThreeLines.atImInftyInStrip_le_comap_im`: the filter refines
  `comap im atTop`.
* `TauCeti.Complex.HadamardThreeLines.tendsto_add_I_mul_atTop_atImInftyInStrip`,
  `TauCeti.Complex.HadamardThreeLines.neBot_atImInftyInStrip`: for `a ≤ b`, the vertical line
  `a + I y` tends to the filter, which is therefore nontrivial.
-/

public section

open Filter Set Complex Complex.HadamardThreeLines

namespace TauCeti.Complex.HadamardThreeLines

/-- The filter of points whose imaginary part tends to infinity inside the closed vertical strip
`a ≤ Re τ ≤ b`. -/
def atImInftyInStrip (a b : ℝ) : Filter ℂ :=
  comap im atTop ⊓ 𝓟 (verticalClosedStrip a b)

theorem atImInftyInStrip_def (a b : ℝ) :
    atImInftyInStrip a b = comap im atTop ⊓ 𝓟 (verticalClosedStrip a b) :=
  (rfl)

/-- A set belongs to `atImInftyInStrip a b` exactly when it contains every point of the closed
strip `a ≤ Re τ ≤ b` above some height. -/
theorem mem_atImInftyInStrip_iff {a b : ℝ} {s : Set ℂ} :
    s ∈ atImInftyInStrip a b ↔ ∃ A : ℝ, ∀ τ ∈ verticalClosedStrip a b, A ≤ τ.im → τ ∈ s := by
  simp only [atImInftyInStrip_def, mem_inf_principal, (atTop_basis.comap im).mem_iff, true_and,
    subset_def, mem_preimage, mem_Ici]
  exact exists_congr fun A ↦ forall_congr' fun τ ↦ forall_comm

/-- A map tends to `atImInftyInStrip a b` exactly when its imaginary part tends to infinity and
it eventually takes values in the closed strip `a ≤ Re τ ≤ b`. -/
theorem tendsto_atImInftyInStrip_iff {α : Type*} {l : Filter α} {f : α → ℂ} {a b : ℝ} :
    Tendsto f l (atImInftyInStrip a b) ↔
      Tendsto (fun x ↦ (f x).im) l atTop ∧ ∀ᶠ x in l, f x ∈ verticalClosedStrip a b := by
  rw [atImInftyInStrip_def, tendsto_inf, tendsto_comap_iff, tendsto_principal, Function.comp_def]

/-- The filter `atImInftyInStrip a b` refines `comap im atTop`: the imaginary part tends to
infinity along it. -/
theorem atImInftyInStrip_le_comap_im (a b : ℝ) : atImInftyInStrip a b ≤ comap im atTop :=
  inf_le_left

/-- Eventually along `atImInftyInStrip a b`, the imaginary part is at least any given `y`. -/
theorem eventually_le_im_atImInftyInStrip (a b y : ℝ) :
    ∀ᶠ τ in atImInftyInStrip a b, y ≤ τ.im :=
  (tendsto_comap.eventually (eventually_ge_atTop y)).filter_mono
    (atImInftyInStrip_le_comap_im a b)

/-- Eventually along `atImInftyInStrip a b`, points lie in the closed strip `a ≤ Re τ ≤ b`. -/
theorem eventually_mem_verticalClosedStrip_atImInftyInStrip (a b : ℝ) :
    ∀ᶠ τ in atImInftyInStrip a b, τ ∈ verticalClosedStrip a b :=
  (eventually_mem_principal _).filter_mono inf_le_right

/-- The upward vertical line through `a` tends to infinity inside the closed strip. -/
theorem tendsto_add_I_mul_atTop_atImInftyInStrip {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun y : ℝ ↦ (a : ℂ) + I * y) atTop (atImInftyInStrip a b) :=
  tendsto_atImInftyInStrip_iff.2
    ⟨tendsto_id.congr fun y ↦ by simp, .of_forall fun y ↦ by simp [verticalClosedStrip, hab]⟩

/-- The filter `atImInftyInStrip a b` is nontrivial for `a ≤ b`. -/
theorem neBot_atImInftyInStrip {a b : ℝ} (hab : a ≤ b) : (atImInftyInStrip a b).NeBot :=
  (tendsto_add_I_mul_atTop_atImInftyInStrip hab).neBot

end TauCeti.Complex.HadamardThreeLines
