/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Norming

/-!
# Finite supremum spaces and finite representability

Every finite-dimensional real or complex normed space embeds into a finite scalar
supremum space with any prescribed distortion greater than one. The embedding is
contractive, and its inverse on its range has norm at most the prescribed distortion.

Consequently, a space containing almost isometric copies of every finite scalar
supremum space contains almost isometric copies of every finite-dimensional normed
space. In the language of finite representability, every normed space is finitely
representable in such a space.

The finite supremum norm is the usual norm on `Fin n → 𝕜`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 96–98.
-/

public section

namespace TauCeti

variable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every finite-dimensional real or complex normed space embeds contractively into
a finite scalar supremum space, with inverse bound any `D > 1`. The zero space is allowed. -/
theorem exists_embedding_fin_sup [FiniteDimensional 𝕜 E] {D : ℝ} (hD : 1 < D) :
    ∃ (n : ℕ) (T : E →L[𝕜] (Fin n → 𝕜)),
      ∀ x, ‖T x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ D * ‖T x‖ := by
  classical
  obtain ⟨s, hs, hnorm⟩ :=
    (⊤ : Submodule 𝕜 E).exists_finset_strongDual_norming hD
  let e := (Fintype.equivFin s).symm
  let T : E →L[𝕜] (Fin (Fintype.card s) → 𝕜) :=
    ContinuousLinearMap.pi fun i ↦ (e i).val
  refine ⟨Fintype.card s, T, fun x ↦ ⟨?_, ?_⟩⟩
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
    intro i
    exact ((e i).val.le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x) (hs _ (e i).property))
  · obtain ⟨g, hg, hxg⟩ := hnorm x (Submodule.mem_top)
    have hcoord := norm_le_pi_norm (T x) (e.symm ⟨g, hg⟩)
    have hval : T x (e.symm ⟨g, hg⟩) = g x := by simp [T]
    rw [hval] at hcoord
    exact hxg.trans (mul_le_mul_of_nonneg_left hcoord (by linarith))

variable {𝕜 E}

/-- If every finite scalar supremum space embeds into `F` with arbitrarily small
distortion, every normed space over the same field is finitely representable in `F`.
The maps in the hypothesis may use a different positive scale at each length and error. -/
theorem finitelyRepresentable_of_fin_sup {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (hF : ∀ (n : ℕ) (D : ℝ), 1 < D →
      ∃ (T : (Fin n → 𝕜) →L[𝕜] F) (b : ℝ), 0 < b ∧
        ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * b * ‖x‖) :
    FinitelyRepresentable 𝕜 E F := by
  apply finitelyRepresentable_of_forall_lt_one
  intro S hS ε hε hε1
  let D := 1 + ε / 3
  have hD : 1 < D := by dsimp [D]; linarith
  obtain ⟨n, T, hT⟩ := exists_embedding_fin_sup 𝕜 S hD
  obtain ⟨U, b, hb, hU⟩ := hF n D hD
  refine ⟨(b⁻¹ : 𝕜) • U.comp T, fun x ↦ ⟨?_, ?_⟩⟩
  · have hlower : (1 - ε) * ‖x‖ ≤ ‖T x‖ := by
      have h := (hT x).2
      have hprod : (1 - ε) * D ≤ 1 := by dsimp [D]; nlinarith
      nlinarith [norm_nonneg (T x), norm_nonneg x]
    calc
      (1 - ε) * ‖x‖ ≤ ‖T x‖ := hlower
      _ ≤ ‖((b⁻¹ : 𝕜) • U.comp T) x‖ := by
        simpa [norm_smul, abs_of_pos hb, abs_of_pos (inv_pos.mpr hb),
          ← mul_assoc, hb.ne'] using
          mul_le_mul_of_nonneg_left (hU (T x)).1 (inv_pos.mpr hb).le
  · calc
      ‖((b⁻¹ : 𝕜) • U.comp T) x‖ ≤ D * ‖T x‖ := by
        simpa [norm_smul, abs_of_pos hb, abs_of_pos (inv_pos.mpr hb),
          ← mul_assoc, hb.ne', mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_left (hU (T x)).2 (inv_pos.mpr hb).le
      _ ≤ (1 + ε) * ‖x‖ := by
        have hDε : D ≤ 1 + ε := by dsimp [D]; linarith
        exact (mul_le_mul_of_nonneg_left (hT x).1 (zero_lt_one.trans hD).le).trans
          (mul_le_mul_of_nonneg_right hDε (norm_nonneg x))

end TauCeti
