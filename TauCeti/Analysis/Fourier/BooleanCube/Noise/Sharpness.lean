/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Vector
public import TauCeti.Analysis.Fourier.BooleanCube.Noise.TwoPointMoment

/-!
# Necessary conditions for vector-valued cube hypercontractivity

Functions of one coordinate test hypercontractivity on every Boolean cube of positive
dimension. The uniform moment of `x + walsh {i} • y` is exactly `twoPointMoment p x y`
(`cubeNorm_norm_add_walsh_singleton_smul`), and noise
multiplies `y` by its parameter. Consequently, on every nonzero real normed space,
contractivity from `L^p` to `L^q`, for `1 ≤ p ≤ q` and `0 ≤ ρ`, forces both `ρ ≤ 1` and
`ρ ^ 2 * (q - 1) ≤ p - 1`. The first condition is needed even when `p = q = 1`.
Complex normed spaces are covered by restriction of scalars. Neither completeness nor
measurability assumptions are needed on these finite probability spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Lemma 6.2.2 and Theorem 6.2.3, pp. 18–21.
-/

public section

open Real

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Necessity of the hypercontractive threshold.** If vector-valued noise contracts
`L^p` into `L^q` on a cube with at least one coordinate and a target with a vector of
nonzero norm, then its nonnegative parameter satisfies the sharp two-point conditions.
In particular, at `p = 1 < q` only the averaging parameter can contract. -/
theorem le_one_and_sq_mul_sub_le_of_cubeNorm_norm_cubeNoise_le
    [Nonempty ι] [NontrivialTopology E] {p q ρ : ℝ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hρ : 0 ≤ ρ)
    (h : ∀ f : (ι → ZMod 2) → E,
      cubeNorm q (fun ε ↦ ‖cubeNoise ρ f ε‖) ≤ cubeNorm p (fun ε ↦ ‖f ε‖)) :
    ρ ≤ 1 ∧ ρ ^ 2 * (q - 1) ≤ p - 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply (twoPointMoment_smul_le_iff (E := E) hp hpq hρ).1
  intro x y
  have hn : cubeNoise ρ (fun ε ↦ x + walsh {i} ε • y) =
      fun ε ↦ x + walsh {i} ε • (ρ • y) := by
    funext ε
    rw [show (fun ε ↦ x + walsh {i} ε • y) =
      (fun _ : ι → ZMod 2 ↦ x) + fun ε ↦ walsh {i} ε • y from rfl, map_add]
    simp
  simpa only [hn, cubeNorm_norm_add_walsh_singleton_smul] using
    h (fun ε ↦ x + walsh {i} ε • y)

end TauCeti
