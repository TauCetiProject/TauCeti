/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Topology.Instances.Matrix

/-!
# Convergence of complex matrices from their quadratic forms

By polarization, a complex matrix `M` is determined by the values of its form `aᴴ M a` at the
vectors `eᵢ + c eⱼ` with `c ∈ {1, I}`. Hence convergence of the forms at these finitely many
vectors gives convergence of the matrices. This passes from a limit theorem for the quadratic form
in one direction, such as an isotropic law for a random matrix, to a limit theorem for the
compression to a subspace of fixed dimension.

## Main results

* `Matrix.tendsto_of_forall_tendsto_star_dotProduct_mulVec`: convergence of complex matrices from
  the convergence of their forms at the vectors `eᵢ + c eⱼ`, `c ∈ {1, I}`.
-/

public section

open Filter Topology

namespace Matrix

/-- **Convergence of matrices by polarization.** If the forms `aᴴ M a` of complex matrices tend to
`aᴴ L a` at the vectors `a = eᵢ + c eⱼ` with `c ∈ {1, I}`, then the matrices tend to `L`. -/
theorem tendsto_of_forall_tendsto_star_dotProduct_mulVec {m α : Type*} [Fintype m] [DecidableEq m]
    {l : Filter α} {M : α → Matrix m m ℂ} {L : Matrix m m ℂ}
    (h : ∀ i j, ∀ c ∈ ({1, Complex.I} : Set ℂ),
      Tendsto (fun k ↦ star (Pi.single i 1 + c • Pi.single j 1 : m → ℂ) ⬝ᵥ
        M k *ᵥ (Pi.single i 1 + c • Pi.single j 1)) l
        (𝓝 (star (Pi.single i 1 + c • Pi.single j 1 : m → ℂ) ⬝ᵥ
          L *ᵥ (Pi.single i 1 + c • Pi.single j 1)))) : Tendsto M l (𝓝 L) := by
  have hform (A : Matrix m m ℂ) (i j : m) (c : ℂ) :
      star (Pi.single i 1 + c • Pi.single j 1 : m → ℂ) ⬝ᵥ A *ᵥ (Pi.single i 1 + c • Pi.single j 1) =
          A i i + c * A i j + star c * A j i + star c * c * A j j := by
    simpa [mul_assoc] using star_smul_add_smul_dotProduct_mulVec_smul_add_smul A 1 c 1 c
      (Pi.single i 1) (Pi.single j 1) (Pi.single i 1) (Pi.single j 1)
  simp only [hform] at h
  -- For `i = j` and `c = 1` the form is four times the diagonal entry.
  have h0 (i : m) : Tendsto (fun k ↦ M k i i) l (𝓝 (L i i)) := by
    have hdiag (A : Matrix m m ℂ) :
        1 / 4 * (A i i + 1 * A i i + star 1 * A i i + star 1 * 1 * A i i) = A i i := by
      rw [star_one]
      ring
    have hii := (h i i 1 (by simp)).const_mul (1 / 4)
    rw [hdiag] at hii
    exact hii.congr fun k ↦ hdiag (M k)
  refine tendsto_iff_tendsto_apply.2 fun i j ↦ ?_
  -- The off-diagonal entries are combinations of the forms at `c = 1` and `c = I`.
  have hentry (A : Matrix m m ℂ) : 1 / 2 * ((A i i + 1 * A i j + star 1 * A j i +
      star 1 * 1 * A j j - A i i - A j j) - Complex.I * ((A i i + Complex.I * A i j +
        star Complex.I * A j i + star Complex.I * Complex.I * A j j) - A i i - A j j)) = A i j := by
    simp only [star_one, Complex.star_def, Complex.conj_I]
    linear_combination (-(1 / 2) * (A i j - A j i) + 1 / 2 * Complex.I * A j j) * Complex.I_sq
  have h1 := ((h i j 1 (by simp)).sub (h0 i)).sub (h0 j)
  have hI := ((h i j Complex.I (by simp)).sub (h0 i)).sub (h0 j)
  have hij := (h1.sub (hI.const_mul Complex.I)).const_mul (1 / 2)
  simpa only [hentry] using hij

end Matrix
