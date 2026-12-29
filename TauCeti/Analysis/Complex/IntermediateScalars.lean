/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Fields between the real and the complex numbers

Let `𝕜` be a field between `ℝ` and `ℂ`, given by algebra structures `ℝ → 𝕜 → ℂ`. Since `ℂ` has
degree two over `ℝ`, the image of `𝕜` in `ℂ` is `ℝ` or `ℂ`. Statements about real-valued and
complex-valued functionals can therefore be proved together, for functionals with values in `𝕜`.
This file has the fact used to recognize values in `𝕜`. If `𝕜` is a normed field, it is complete by
`NormedField.completeSpace_of_normedSpace_real`.

## Main declarations

* `Complex.mem_range_algebraMap_iff_conj`: a complex number lies in `𝕜` exactly when complex
  conjugation fixes it, if conjugation fixes `𝕜`. The condition is empty when `𝕜` is `ℂ`, and says
  that the number is real when `𝕜` is `ℝ`.
-/

public section

open Set
open scoped ComplexConjugate

namespace Complex

/-- **Membership in a field between `ℝ` and `ℂ`.** A complex number comes from `𝕜` exactly when
complex conjugation fixes it, provided conjugation fixes the image of `𝕜`. For `𝕜 = ℝ` this is
`Complex.conj_eq_iff_real`, and for `𝕜 = ℂ` both sides hold for every complex number. Only the
algebra structures `ℝ → 𝕜 → ℂ` are used, so `𝕜` may be any commutative semiring with them. -/
theorem mem_range_algebraMap_iff_conj {𝕜 : Type*} [CommSemiring 𝕜] [Algebra ℝ 𝕜]
    [Algebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] {z : ℂ} :
    z ∈ range (algebraMap 𝕜 ℂ) ↔
      ((∀ a : 𝕜, conj (algebraMap 𝕜 ℂ a) = algebraMap 𝕜 ℂ a) → conj z = z) := by
  refine ⟨fun ⟨a, ha⟩ h ↦ ha ▸ h a, fun h ↦ ?_⟩
  have := Subalgebra.isSimpleOrder_of_finrank finrank_real_complex
  -- The image of `𝕜` is a real subalgebra of `ℂ`, so it is `ℝ` or `ℂ`.
  rcases eq_bot_or_eq_top (IsScalarTower.toAlgHom ℝ 𝕜 ℂ).range with hbot | htop
  · obtain ⟨r, hr⟩ := conj_eq_iff_real.1 <| h fun a ↦ by
      have ha : algebraMap 𝕜 ℂ a ∈ (IsScalarTower.toAlgHom ℝ 𝕜 ℂ).range := ⟨a, rfl⟩
      obtain ⟨r, hr⟩ := Algebra.mem_bot.1 (hbot ▸ ha)
      rw [← hr, coe_algebraMap, conj_ofReal]
    exact ⟨algebraMap ℝ 𝕜 r, by rw [← IsScalarTower.algebraMap_apply, hr, coe_algebraMap]⟩
  · exact (htop ▸ Algebra.mem_top : z ∈ (IsScalarTower.toAlgHom ℝ 𝕜 ℂ).range)

end Complex
