/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Combinatorics.Optimization.Qubit.Mixer
import TauCeti.Analysis.Matrix.Eigenvalues.Multiplicity
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.CollatzWielandt
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# The top eigenvalue of the interpolation between the mixer and a cost

For a cost function `C : (ι → Bool) → ℝ` on the configurations of the qubits `ι` and a real `s`,
consider the Hermitian matrix `A(s) = (1 - s) • mixer ι + s • diagHam C`, which interpolates
between the transverse-field mixer at `s = 0` and the diagonal Hamiltonian of `C` at `s = 1`.
Its top eigenvector is the state that adiabatic evolution along this path follows, which is how
the alternating states of the quantum approximate optimization algorithm approach the maximum of
`C` at large depth.

For `s < 1`, the off-diagonal entries of `A(s)` are `1 - s > 0` at the pairs of configurations
that differ in one bit and `0` elsewhere, and the graph of one-bit flips is connected. Hence for
`c` large the real matrix `c + A(s)` is irreducible and nonnegative, and the Perron–Frobenius
theorem applies to it. This gives:

* a top eigenvalue `r` with an eigenvector whose entries are strictly positive reals, bounding
  every real eigenvalue of `A(s)` from above (the moduli of the eigenvalues of `c + A(s)` are at
  most its Perron root);
* simplicity of `r`: every complex eigenvector for `r` is a complex multiple of the positive one,
  since its real and imaginary parts are real eigenvectors of `c + A(s)` for the Perron root; so
  in the decreasing list of eigenvalues of `A(s)` the first entry is strictly larger than all the
  others;
* for `0 < s ≤ 1`, the expected cost `∑ x, C x * ‖v x‖ ^ 2` in every unit eigenvector `v` for the
  top eigenvalue is at least `max C - n (1 - s) / s`, where `n` is the number of qubits. The top
  eigenvalue is at least `s * C x` for each `x`, read off for `s < 1` from the row `x` of the
  positive eigenvector equation and for `s = 1` from the spectrum of `diagHam C`. It is at most
  `(1 - s) n + s ∑ x, C x * ‖v x‖ ^ 2`, because the quadratic form of the mixer is at most `n`
  times the squared norm.

## Main results

* `TauCeti.isHermitian_smul_mixer_add_smul_diagHam`: `A(s)`, and every real combination of the
  mixer and `diagHam C`, is Hermitian.
* `TauCeti.exists_pos_eigenvector_interpolation`: for `s < 1`, `A(s)` has an eigenvector with
  strictly positive real entries whose eigenvalue bounds the real spectrum from above.
* `TauCeti.eigenvalues₀_interpolation_lt`: for `s < 1`, the top eigenvalue of `A(s)` is simple.
* `TauCeti.sup'_sub_le_sum_mul_norm_sq`: for `0 < s ≤ 1`, a unit eigenvector for the top
  eigenvalue has expected cost at least `max C - n (1 - s) / s`.

## References

* E. Farhi, J. Goldstone and S. Gutmann, *A quantum approximate optimization algorithm*,
  arXiv:1411.4028, 2014, Section VI, where the simplicity of the top eigenvalue along the
  interpolation is stated.
-/

noncomputable section

public section

open Finset Matrix Module

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real linear combination `a • mixer ι + b • diagHam C` is Hermitian; in particular so is
`(1 - s) • mixer ι + s • diagHam C` for every real `s`. -/
theorem isHermitian_smul_mixer_add_smul_diagHam (C : (ι → Bool) → ℝ) (a b : ℝ) :
    ((a : ℂ) • mixer ι + (b : ℂ) • diagHam C).IsHermitian :=
  (isHermitian_mixer.smul (Complex.conj_ofReal _)).add
    ((isHermitian_diagHam C).smul (Complex.conj_ofReal _))

/-! ### The real form of the interpolation -/

/-- The real matrix whose complexification is `(1 - s) • mixer ι + s • diagHam C`: its entry at
`(x, y)` is `1 - s` times the number of bits whose flip takes `x` to `y`, plus `s * C x` on the
diagonal. -/
private def interpMatrix (C : (ι → Bool) → ℝ) (s : ℝ) : Matrix (ι → Bool) (ι → Bool) ℝ :=
  of fun x y ↦ (1 - s) * #{i | bitFlip i x = y} + if x = y then s * C x else 0

private theorem map_interpMatrix (C : (ι → Bool) → ℝ) (s : ℝ) :
    (interpMatrix C s).map ((↑) : ℝ → ℂ) =
      ((1 - s : ℝ) : ℂ) • mixer ι + ((s : ℝ) : ℂ) • diagHam C := by
  ext x y
  rcases eq_or_ne x y with rfl | hxy
  · have h := mixer_apply_self x
    rw [mixer_apply] at h
    simp [interpMatrix, h]
  · simp [interpMatrix, mixer_apply, diagHam_apply_of_ne C hxy, hxy]

private theorem interpMatrix_mulVec (C : (ι → Bool) → ℝ) (s : ℝ) (u : (ι → Bool) → ℝ) :
    interpMatrix C s *ᵥ u = fun x ↦ (1 - s) * ∑ i, u (bitFlip i x) + s * C x * u x := by
  ext x
  have h := congrFun (map_ofReal_mulVec (interpMatrix C s) u) x
  rw [map_interpMatrix, add_mulVec, smul_mulVec, smul_mulVec, mixer_mulVec,
    diagHam_mulVec] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [← Complex.ofReal_inj, ← h]
  push_cast
  ring

/-- A real vector is an eigenvector of the real form exactly when its complexification is an
eigenvector of `(1 - s) • mixer ι + s • diagHam C`, for the same eigenvalue. -/
private theorem interpMatrix_mulVec_eq_smul_iff (C : (ι → Bool) → ℝ) (s r : ℝ)
    (u : (ι → Bool) → ℝ) :
    interpMatrix C s *ᵥ u = r • u ↔
      (((1 - s : ℝ) : ℂ) • mixer ι + ((s : ℝ) : ℂ) • diagHam C) *ᵥ (fun x ↦ (u x : ℂ)) =
        (r : ℂ) • fun x ↦ (u x : ℂ) := by
  rw [← map_interpMatrix, map_ofReal_mulVec, funext_iff, funext_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  norm_cast

/-- The real and imaginary parts of a complex eigenvector of
`(1 - s) • mixer ι + s • diagHam C` are real eigenvectors of the real form. -/
private theorem interpMatrix_mulVec_re_im (C : (ι → Bool) → ℝ) (s r : ℝ)
    {w : (ι → Bool) → ℂ}
    (hw : (((1 - s : ℝ) : ℂ) • mixer ι + ((s : ℝ) : ℂ) • diagHam C) *ᵥ w = (r : ℂ) • w) :
    interpMatrix C s *ᵥ (fun x ↦ (w x).re) = r • (fun x ↦ (w x).re) ∧
      interpMatrix C s *ᵥ (fun x ↦ (w x).im) = r • (fun x ↦ (w x).im) := by
  rw [mulVec_re, mulVec_im, map_interpMatrix, hw]
  constructor <;> ext x <;> simp

/-- A shift making every diagonal entry of `c + interpMatrix C s` at least `1`. -/
private def interpShift (C : (ι → Bool) → ℝ) (s : ℝ) : ℝ :=
  1 + ∑ x, |s * C x|

private theorem one_le_interpShift_add (C : (ι → Bool) → ℝ) (s : ℝ) (x : ι → Bool) :
    1 ≤ interpShift C s + s * C x := by
  have h₁ := single_le_sum (f := fun x ↦ |s * C x|) (fun _ _ ↦ abs_nonneg _) (mem_univ x)
  have h₂ := neg_abs_le (s * C x)
  simp only [interpShift]
  linarith

/-- For `s < 1`, the shifted real form `c + interpMatrix C s` is irreducible: its entries are
nonnegative, its diagonal is positive, and its entries at one-bit flips are positive, and the
one-bit flips connect all configurations. -/
private theorem isIrreducible_interpMatrix_add (C : (ι → Bool) → ℝ) {s : ℝ} (hs : s < 1) :
    (interpMatrix C s + interpShift C s • 1).IsIrreducible := by
  set B := interpMatrix C s + interpShift C s • 1
  have hB (x y : ι → Bool) : B x y = (1 - s) * #{i | bitFlip i x = y} +
      if x = y then interpShift C s + s * C x else 0 := by
    rcases eq_or_ne x y with rfl | hxy
    · simp [B, interpMatrix]
      ring
    · simp [B, interpMatrix, hxy]
  have hite (x y : ι → Bool) : 0 ≤ if x = y then interpShift C s + s * C x else 0 := by
    split_ifs
    · linarith [one_le_interpShift_add C s x]
    · exact le_rfl
  have hnn (x y : ι → Bool) : 0 ≤ B x y := by
    rw [hB]
    exact add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (hite x y)
  have hflip (x : ι → Bool) (i : ι) : 0 < B x (bitFlip i x) := by
    rw [hB]
    have hcard : (0 : ℝ) < #{j | bitFlip j x = bitFlip i x} := by
      exact_mod_cast card_pos.2 ⟨i, by simp⟩
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hcard) (hite _ _)
  rw [isIrreducible_iff_forall_transGen hnn]
  intro x y
  refine .head' ?_ (reflTransGen_of_forall_bitFlip hflip x y)
  simp only [hB, ↓reduceIte]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    (by linarith [one_le_interpShift_add C s x])

/-- For `s < 1`, every complex eigenvector of `(1 - s) • mixer ι + s • diagHam C`, for the
eigenvalue `r` of an eigenvector `v` with strictly positive real entries, is a complex multiple
of `v`. -/
private theorem exists_eq_smul_of_mulVec_eq_smul_interpolation (C : (ι → Bool) → ℝ) {s r : ℝ}
    (hs : s < 1) {v : (ι → Bool) → ℝ} (hv : ∀ x, 0 < v x)
    (hAv : interpMatrix C s *ᵥ v = r • v) {w : (ι → Bool) → ℂ}
    (hw : (((1 - s : ℝ) : ℂ) • mixer ι + ((s : ℝ) : ℂ) • diagHam C) *ᵥ w = (r : ℂ) • w) :
    ∃ a : ℂ, w = a • fun x ↦ (v x : ℂ) := by
  have hB := isIrreducible_interpMatrix_add C hs
  have hshift {u : (ι → Bool) → ℝ} (hu : interpMatrix C s *ᵥ u = r • u) :
      (interpMatrix C s + interpShift C s • 1) *ᵥ u = (r + interpShift C s) • u := by
    rw [add_mulVec, hu, smul_mulVec, one_mulVec, add_smul]
  obtain ⟨hre, him⟩ := interpMatrix_mulVec_re_im C s r hw
  obtain ⟨a, ha⟩ := hB.exists_eq_smul_of_mulVec_eq_smul hv (hshift hAv) (hshift hre)
  obtain ⟨b, hb⟩ := hB.exists_eq_smul_of_mulVec_eq_smul hv (hshift hAv) (hshift him)
  refine ⟨a + b * Complex.I, funext fun x ↦ Complex.ext ?_ ?_⟩
  · simpa using congrFun ha x
  · simpa using congrFun hb x

/-! ### The Perron eigenvector and the top eigenvalue -/

/-- **The positive top eigenvector of the interpolation.** For `s < 1`, the matrix
`(1 - s) • mixer ι + s • diagHam C` has an eigenvector `v` whose entries are strictly positive
reals, and its eigenvalue `r` bounds every real eigenvalue from above. -/
theorem exists_pos_eigenvector_interpolation (C : (ι → Bool) → ℝ) {s : ℝ} (hs : s < 1) :
    ∃ (r : ℝ) (v : (ι → Bool) → ℝ), (∀ x, 0 < v x) ∧
      (((1 - s : ℝ) : ℂ) • mixer ι + ((s : ℝ) : ℂ) • diagHam C) *ᵥ (fun x ↦ (v x : ℂ)) =
        (r : ℂ) • (fun x ↦ (v x : ℂ)) ∧
      ∀ μ ∈ spectrum ℝ (((1 - s : ℝ) : ℂ) • mixer ι + ((s : ℝ) : ℂ) • diagHam C), μ ≤ r := by
  set c := interpShift C s
  have hB := isIrreducible_interpMatrix_add C hs
  obtain ⟨r', -, v, hv, hBv⟩ := hB.exists_mulVec_eq_smul
  have hAv : interpMatrix C s *ᵥ v = (r' - c) • v := by
    rw [add_mulVec, smul_mulVec, one_mulVec] at hBv
    rw [sub_smul, ← hBv, add_sub_cancel_right]
  refine ⟨r' - c, v, hv, (interpMatrix_mulVec_eq_smul_iff C s _ v).1 hAv, fun μ hμ ↦ ?_⟩
  -- A complex eigenvector for `μ` is one of `c + A(s)` for `μ + c`, whose modulus is at most the
  -- Perron root `r'`.
  rw [← spectrum.algebraMap_mem_iff ℂ, mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨z, hz, hAz⟩ := hμ
  have hmap : (interpMatrix C s + c • 1).map ((↑) : ℝ → ℂ) =
      (((1 - s : ℝ) : ℂ) • mixer ι + ((s : ℝ) : ℂ) • diagHam C) + (c : ℂ) • 1 := by
    rw [← map_interpMatrix]
    ext x y
    rcases eq_or_ne x y with rfl | hxy <;> simp [*]
  have hBz : (interpMatrix C s + c • 1).map ((↑) : ℝ → ℂ) *ᵥ z = ((μ + c : ℝ) : ℂ) • z := by
    rw [hmap, add_mulVec, hAz, smul_mulVec, one_mulVec, Complex.ofReal_add, add_smul]
    rfl
  have h := norm_le_of_mulVec_le_smul hB.nonneg hv hBv.le hz hBz
  rw [Complex.norm_real] at h
  linarith [le_abs_self (μ + c), Real.norm_eq_abs (μ + c)]

/-- **The top eigenvalue of the interpolation is simple.** For `s < 1`, in the decreasing list
`eigenvalues₀` of the eigenvalues of `(1 - s) • mixer ι + s • diagHam C`, counted with
multiplicity, every entry after the first is strictly smaller than the first. -/
theorem eigenvalues₀_interpolation_lt (C : (ι → Bool) → ℝ) {s : ℝ} (hs : s < 1)
    (hA : (((1 - s : ℝ) : ℂ) • mixer ι + ((s : ℝ) : ℂ) • diagHam C).IsHermitian)
    {i j : Fin (Fintype.card (ι → Bool))} (hi : (i : ℕ) = 0) (hj : (j : ℕ) ≠ 0) :
    hA.eigenvalues₀ j < hA.eigenvalues₀ i := by
  obtain ⟨r, v, hv, hAv, hr⟩ := exists_pos_eigenvector_interpolation C hs
  set v' : (ι → Bool) → ℂ := fun x ↦ (v x : ℂ)
  have hv' : v' ≠ 0 := fun h ↦ (hv default).ne' (by simpa [v'] using congrFun h default)
  -- The eigenspace of `r` is the line spanned by the positive eigenvector.
  have hspan : End.eigenspace (((1 - s : ℝ) : ℂ) • mixer ι + ((s : ℝ) : ℂ) •
      diagHam C).mulVecLin (r : ℂ) = ℂ ∙ v' := by
    refine le_antisymm (fun w hw ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · rw [End.mem_eigenspace_iff, mulVecLin_apply] at hw
      obtain ⟨a, rfl⟩ := exists_eq_smul_of_mulVec_eq_smul_interpolation C hs hv
        ((interpMatrix_mulVec_eq_smul_iff C s r v).2 hAv) hw
      exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v')
    · rw [End.mem_eigenspace_iff, mulVecLin_apply]
      exact hAv
  have hcard : #{l | hA.eigenvalues₀ l = r} = 1 :=
    (hA.card_filter_eigenvalues₀_eq r).trans <| by
      rw [← finrank_span_singleton (K := ℂ) hv', ← hspan]
      simp
  obtain ⟨k, hk⟩ := card_eq_one.1 hcard
  have hmem (l : Fin (Fintype.card (ι → Bool))) : hA.eigenvalues₀ l = r ↔ l = k := by
    simpa using Finset.ext_iff.1 hk l
  have hik : i ≤ k := Fin.le_def.2 (hi ▸ Nat.zero_le _)
  have hij : i ≤ j := Fin.le_def.2 (hi ▸ Nat.zero_le _)
  -- The first eigenvalue is `r`: it is at most `r` and at least the eigenvalue at `k`.
  have hir : hA.eigenvalues₀ i = r :=
    le_antisymm (hr _ (hA.eigenvalues₀_mem_spectrum_real i))
      ((hmem k).2 rfl ▸ hA.eigenvalues₀_antitone hik)
  refine (hA.eigenvalues₀_antitone hij).lt_of_ne fun h ↦ hj ?_
  rw [(hmem j).1 (h.trans hir), ← (hmem i).1 hir, hi]

/-! ### The expected cost of the top eigenvector -/

/-- For `s ≤ 1` and a real eigenvector `u` of the real form for `r`,
`r ∑ x, u x ^ 2 ≤ (1 - s) n ∑ x, u x ^ 2 + s ∑ x, C x * u x ^ 2`: the quadratic form of the mixer
is at most `n` times the squared norm. -/
private theorem mul_sum_sq_le_of_interpMatrix_mulVec_eq_smul (C : (ι → Bool) → ℝ) {s r : ℝ}
    (hs : s ≤ 1) {u : (ι → Bool) → ℝ} (hu : interpMatrix C s *ᵥ u = r • u) :
    r * ∑ x, u x ^ 2 ≤
      (1 - s) * Fintype.card ι * ∑ x, u x ^ 2 + s * ∑ x, C x * u x ^ 2 := by
  have h₁ : ∑ x, u x * (interpMatrix C s *ᵥ u) x = r * ∑ x, u x ^ 2 := by
    rw [hu, mul_sum]
    exact sum_congr rfl fun x _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h₂ : ∑ x, u x * (interpMatrix C s *ᵥ u) x =
      (1 - s) * ∑ x, ∑ i, u x * u (bitFlip i x) + s * ∑ x, C x * u x ^ 2 := by
    rw [interpMatrix_mulVec, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    simp only [mul_add, mul_sum]
    ring_nf
  -- `2 u x u y ≤ u x ^ 2 + u y ^ 2`, and each flip permutes the configurations.
  have h₃ : ∑ x, ∑ i, u x * u (bitFlip i x) ≤ Fintype.card ι * ∑ x, u x ^ 2 := by
    calc ∑ x, ∑ i, u x * u (bitFlip i x)
        ≤ ∑ x, ∑ i, (u x ^ 2 + u (bitFlip i x) ^ 2) / 2 :=
          sum_le_sum fun x _ ↦ sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (u x - u (bitFlip i x))]
      _ = ∑ i, (∑ x, u x ^ 2 + ∑ x, u (bitFlip i x) ^ 2) / 2 := by
          rw [sum_comm]
          simp only [← sum_div, sum_add_distrib]
      _ = Fintype.card ι * ∑ x, u x ^ 2 := by
          simp only [Equiv.sum_comp (bitFlip _) fun x ↦ u x ^ 2, add_self_div_two, sum_const,
            card_univ, nsmul_eq_mul]
  rw [← h₁, h₂, mul_assoc]
  have := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.2 hs)
  linarith

/-- For `s ≤ 1`, an upper bound `r` of the real spectrum of `(1 - s) • mixer ι + s • diagHam C` is
at least `s * C x` for every configuration `x`. For `s < 1` this is read off from the row `x` of the
equation of the positive eigenvector; for `s = 1` the matrix is `diagHam C`, whose spectrum is the
range of `C`. -/
private theorem mul_le_of_forall_mem_spectrum_le (C : (ι → Bool) → ℝ) {s r : ℝ} (hs : s ≤ 1)
    (hr : ∀ μ ∈ spectrum ℝ (((1 - s : ℝ) : ℂ) • mixer ι + ((s : ℝ) : ℂ) • diagHam C), μ ≤ r)
    (x : ι → Bool) : s * C x ≤ r := by
  rcases hs.lt_or_eq with hs | rfl
  · obtain ⟨r₀, v₀, hv₀, hAv₀, -⟩ := exists_pos_eigenvector_interpolation C hs
    have hr₀ : r₀ ≤ r :=
      hr _ ((spectrum.algebraMap_mem_iff ℂ).1 (mem_spectrum_iff_exists_mulVec_eq_smul.2
        ⟨_, fun h ↦ (hv₀ default).ne' (by simpa using congrFun h default), hAv₀⟩))
    have h := congrFun ((interpMatrix_mulVec_eq_smul_iff C s r₀ v₀).2 hAv₀) x
    rw [interpMatrix_mulVec] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have hsum : 0 ≤ (1 - s) * ∑ i, v₀ (bitFlip i x) :=
      mul_nonneg (by linarith) (sum_nonneg fun i _ ↦ (hv₀ _).le)
    exact (le_of_mul_le_mul_right (by linarith) (hv₀ x)).trans hr₀
  · simp only [sub_self, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one,
      one_smul, spectrum_diagHam] at hr
    simpa using hr _ ⟨x, rfl⟩

/-- **The expected cost of the top eigenvector.** For `0 < s ≤ 1`, let `v` be a unit eigenvector
of `(1 - s) • mixer ι + s • diagHam C` for its largest real eigenvalue `r`. Then the expected cost
`∑ x, C x * ‖v x‖ ^ 2` of measuring `v` in the computational basis is at least
`max C - n (1 - s) / s`, where `n` is the number of qubits. -/
theorem sup'_sub_le_sum_mul_norm_sq (C : (ι → Bool) → ℝ) {s r : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    {v : (ι → Bool) → ℂ} (hv : ∑ x, ‖v x‖ ^ 2 = 1)
    (hAv : (((1 - s : ℝ) : ℂ) • mixer ι + ((s : ℝ) : ℂ) • diagHam C) *ᵥ v = (r : ℂ) • v)
    (hr : ∀ μ ∈ spectrum ℝ (((1 - s : ℝ) : ℂ) • mixer ι + ((s : ℝ) : ℂ) • diagHam C), μ ≤ r) :
    univ.sup' univ_nonempty C - Fintype.card ι * (1 - s) / s ≤ ∑ x, C x * ‖v x‖ ^ 2 := by
  obtain ⟨x₀, -, hx₀⟩ := exists_mem_eq_sup' univ_nonempty C
  -- `s * max C ≤ r` by `mul_le_of_forall_mem_spectrum_le`. For the upper bound on `r`, the real
  -- and imaginary parts of `v` are real eigenvectors for `r`.
  obtain ⟨hre, him⟩ := interpMatrix_mulVec_re_im C s r hAv
  have h₁ := mul_sum_sq_le_of_interpMatrix_mulVec_eq_smul C hs₁ hre
  have h₂ := mul_sum_sq_le_of_interpMatrix_mulVec_eq_smul C hs₁ him
  have hnorm (x : ι → Bool) : ‖v x‖ ^ 2 = (v x).re ^ 2 + (v x).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hv' : ∑ x, (v x).re ^ 2 + ∑ x, (v x).im ^ 2 = 1 := by
    rw [← sum_add_distrib, ← hv]
    exact sum_congr rfl fun x _ ↦ (hnorm x).symm
  have hC : ∑ x, C x * (v x).re ^ 2 + ∑ x, C x * (v x).im ^ 2 = ∑ x, C x * ‖v x‖ ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by rw [hnorm]; ring
  have hup : r ≤ (1 - s) * Fintype.card ι + s * ∑ x, C x * ‖v x‖ ^ 2 := by
    have h₃ : r * ∑ x, (v x).re ^ 2 + r * ∑ x, (v x).im ^ 2 = r := by
      rw [← mul_add, hv', mul_one]
    have h₄ : (1 - s) * Fintype.card ι * ∑ x, (v x).re ^ 2 +
        (1 - s) * Fintype.card ι * ∑ x, (v x).im ^ 2 = (1 - s) * Fintype.card ι := by
      rw [← mul_add, hv', mul_one]
    rw [← hC]
    linarith
  rw [hx₀, sub_le_iff_le_add]
  refine le_of_mul_le_mul_right ?_ hs₀
  rw [add_mul, div_mul_cancel₀ _ hs₀.ne']
  linarith [mul_le_of_forall_mem_spectrum_le C hs₁ hr x₀]

end TauCeti
