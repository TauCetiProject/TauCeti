/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.Finiteness.LocallyFinite
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Locally finite vectors over `ℤ_p`

Two checks for `TauCeti.locallyFinitePart` with `k = ℤ_p`.

* Multiplication by `p⁻¹` preserves the one-dimensional `ℚ_p`-space `ℚ_p`, but no finitely
  generated `ℤ_p`-submodule of `ℚ_p` containing `1` is stable under it: such a submodule would
  make `p⁻¹` integral over the integrally closed ring `ℤ_p`. Since `ℚ_p = ℤ_p[p⁻¹]`, the
  `ℤ_p`-submodules stable under `p⁻¹` are the `ℚ_p`-submodules, so for `ℚ_p` acting on itself the
  locally finite part is zero.
* When the acting ring is `ℤ_p` itself, every vector `v` lies in the finitely generated
  submodule `ℤ_p v`, and the locally finite part is everything.
-/

public section

namespace TauCeti.LocallyFinitePartChecks

variable {p : ℕ} [Fact p.Prime]

/-- No finitely generated `ℤ_p`-submodule of `ℚ_p` containing `1` is stable under multiplication
by `p⁻¹`. -/
theorem exists_inv_mul_notMem {N : Submodule ℤ_[p] ℚ_[p]} (hN : N.FG) (h1 : (1 : ℚ_[p]) ∈ N) :
    ∃ x ∈ N, (p : ℚ_[p])⁻¹ * x ∉ N := by
  by_contra! h
  have hint : IsIntegral ℤ_[p] (p : ℚ_[p])⁻¹ :=
    isIntegral_of_smul_mem_submodule N (fun hbot ↦ by simp [hbot] at h1) hN _ fun x hx ↦ by
      simpa only [smul_eq_mul] using h x hx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hle : ‖(p : ℚ_[p])⁻¹‖ ≤ 1 := by simpa [← hy] using y.norm_le_one
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [norm_inv, Padic.norm_p, inv_inv] at hle
  linarith

/-- For `ℚ_p` acting on itself, the only vector lying in a `ℚ_p`-stable finitely generated
`ℤ_p`-submodule is `0`. -/
theorem locallyFinitePart_padic_eq_bot : locallyFinitePart ℤ_[p] ℚ_[p] ℚ_[p] ℚ_[p] = ⊥ := by
  refine eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot _).mpr ?_
  obtain ⟨N, hN, hv⟩ := mem_locallyFinitePart.mp hv
  by_contra hv0
  have h1 : (1 : ℚ_[p]) ∈ N.restrictScalars ℤ_[p] := by
    rw [Submodule.restrictScalars_mem, ← inv_mul_cancel₀ hv0, ← smul_eq_mul]
    exact N.smul_mem v⁻¹ hv
  obtain ⟨x, hx, hpx⟩ := exists_inv_mul_notMem hN h1
  rw [Submodule.restrictScalars_mem] at hx hpx
  rw [← smul_eq_mul] at hpx
  exact hpx (N.smul_mem _ hx)

/-- When `ℤ_p` acts on `ℚ_p` by scalars, every vector is locally finite. -/
theorem locallyFinitePart_padicInt_eq_top : locallyFinitePart ℤ_[p] ℤ_[p] ℚ_[p] ℚ_[p] = ⊤ :=
  locallyFinitePart_eq_top

end TauCeti.LocallyFinitePartChecks
