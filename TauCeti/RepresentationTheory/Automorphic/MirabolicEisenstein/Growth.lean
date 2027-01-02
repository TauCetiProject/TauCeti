/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Adelic.GeneralLinear
public import TauCeti.RepresentationTheory.Automorphic.MirabolicEisenstein.Continuation
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Theta.Growth
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Determinant
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Growth of mirabolic Eisenstein series

Let `K` be a number field with adeles `𝔸`, `ι` a finite type with `n` elements, `Φ ∈ S(𝔸^ι)`, `η` a
Hecke character and `ν` a Haar measure on the idele class group. This file studies the continued
mirabolic Eisenstein series `E(g, s) = mirabolicEisensteinContinuation ν η Φ s g` as a function of
`g ∈ GL_ι(𝔸)`. For every `s` it is continuous and of moderate growth: it is at most `C H(g) ^ N`,
where `H(g)` is the height of `g` and `g⁻¹` (`Matrix.GeneralLinearGroup.dualAugmentedHeight`). The
constants `C` and `N` can be chosen uniformly for `s` in a compact set which contains none of the
possible poles. This is the estimate behind the analytic continuation of Rankin–Selberg integrals
`∫ φ(g) φ'(g) E(g, s) dg` for cusp forms `φ` and `φ'`.

The proof splits `E` into its polar part and two functions which are entire in `s`. Let

`T(g, s; Φ, η) = |det g| ^ s ∫_{‖c‖ ≥ 1} η (c) ‖c‖ ^ (n s) ∑_{ξ ≠ 0} Φ (c ξ g) dν(c)`

(`mirabolicEisensteinTail`), the part over `‖c‖ ≥ 1` of the integral which defines `E`. Then

`E(g, s) = T(g, s; Φ, η) + T(ᵗg⁻¹, 1 - s; 𝓕 Φ, η⁻¹)`
`  + |det g| ^ (s - 1) 𝓕 Φ (0) P(η ‖·‖ ^ (n s - n)) - |det g| ^ s Φ (0) P(η ‖·‖ ^ (n s))`

with `P` the polar terms of `HeckeCharacter.polarTerm`, and `T` satisfies the bound uniformly in
vertical strips.

## Main definitions

* `TauCeti.GlobalNumberFields.mirabolicEisensteinTail ν η Φ s g`: the function `T` above.

## Main results

* `TauCeti.GlobalNumberFields.mirabolicEisensteinContinuation_eq_tail_add_tail_add`: the
  decomposition of `E`.
* `TauCeti.GlobalNumberFields.mirabolicEisensteinTail_mul`,
  `TauCeti.GlobalNumberFields.mirabolicEisensteinTail_map_mul`: right translation of `T`, and its
  left invariance under `GL_ι(K)`.
* `TauCeti.GlobalNumberFields.differentiable_mirabolicEisensteinTail`,
  `TauCeti.GlobalNumberFields.continuous_mirabolicEisensteinTail`,
  `TauCeti.GlobalNumberFields.exists_forall_norm_mirabolicEisensteinTail_le`: `T` is entire in `s`,
  continuous in `g`, and at most `C H(g) ^ N` uniformly for `s` in a vertical strip.
* `TauCeti.GlobalNumberFields.exists_forall_norm_mirabolicEisensteinTail_add_tail_le`: the same
  bound for the sum of the two functions `T` in the decomposition.
* `TauCeti.GlobalNumberFields.continuous_mirabolicEisensteinContinuation`: `E` is continuous in `g`.
* `TauCeti.GlobalNumberFields.exists_forall_norm_mirabolicEisensteinContinuation_le`: `E` is at most
  `C H(g) ^ N`, locally uniformly in `s` away from the possible poles.
* `TauCeti.GlobalNumberFields.hasModerateGrowth_mirabolicEisensteinContinuation`: `E` has moderate
  growth in `g` for every `s`.

## References

* J. W. Cogdell, *Lectures on `L`-functions, converse theorems, and functoriality for `GL_n`*,
  in *Lectures on Automorphic `L`-functions*, Fields Institute Monographs 20 (2004).
* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), §4.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup MeasureTheory NumberField
open scoped NumberField.AdeleRing NNReal MatrixGroups

namespace TauCeti.GlobalNumberFields

open HeckeCharacter

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (IdeleClassGroup (𝓞 K) K)]

/-- **The part of the mirabolic Eisenstein series over `‖c‖ ≥ 1`**: with `n = #ι`, it is
`|det g| ^ s ∫_{‖c‖ ≥ 1} η (c) ‖c‖ ^ (n s) θ (c) dν(c)`, where `θ` is the theta function of
`x ↦ Φ (x g)`. For `Φ ∈ S(𝔸^ι)` the integral converges for every `s`. -/
def mirabolicEisensteinTail (ν : Measure (IdeleClassGroup (𝓞 K) K)) (η : HeckeCharacter K)
    (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ) (g : GL ι 𝔸[K]) : ℂ :=
  (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s *
    adelePiThetaMellinTail ν (fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K])))
      (η * normPow K (Fintype.card ι * s))

theorem mirabolicEisensteinTail_def (ν : Measure (IdeleClassGroup (𝓞 K) K))
    (η : HeckeCharacter K) (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ) (g : GL ι 𝔸[K]) :
    mirabolicEisensteinTail ν η Φ s g =
      (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s *
        adelePiThetaMellinTail ν (fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K])))
          (η * normPow K (Fintype.card ι * s)) :=
  (rfl)

section Algebra

variable (ν : Measure (IdeleClassGroup (𝓞 K) K)) (η : HeckeCharacter K) (Φ : (ι → 𝔸[K]) → ℂ)
  (s : ℂ)

/-- The part over `‖c‖ ≥ 1` is homogeneous in `Φ`. -/
theorem mirabolicEisensteinTail_const_mul (r : ℂ) (g : GL ι 𝔸[K]) :
    mirabolicEisensteinTail ν η (fun x ↦ r * Φ x) s g = r * mirabolicEisensteinTail ν η Φ s g := by
  simp only [mirabolicEisensteinTail_def]
  rw [adelePiThetaMellinTail_const_mul ν r fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K])), mul_left_comm]

/-- The part over `‖c‖ ≥ 1` for `Φ = 0` is `0`. -/
@[simp]
theorem mirabolicEisensteinTail_zero :
    mirabolicEisensteinTail ν η (0 : (ι → 𝔸[K]) → ℂ) s = 0 := by
  ext g
  simp [mirabolicEisensteinTail_def]

/-- The parts over `‖c‖ ≥ 1` for `Φ` and `x ↦ Φ (-x)` agree. -/
@[simp]
theorem mirabolicEisensteinTail_comp_neg :
    mirabolicEisensteinTail ν η (fun x ↦ Φ (-x)) s = mirabolicEisensteinTail ν η Φ s := by
  ext g
  simp only [mirabolicEisensteinTail_def, adelePiThetaMellinTail_def, ← neg_vecMul]
  rw [adelePiTheta_comp_neg fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K]))]

/-- **Right translation of the part over `‖c‖ ≥ 1`**: its value at `g h` for `Φ` is `|det h| ^ s`
times its value at `g` for `x ↦ Φ (x h)`. -/
theorem mirabolicEisensteinTail_mul (g h : GL ι 𝔸[K]) :
    mirabolicEisensteinTail ν η Φ s (g * h) =
      (((ideleNorm (det h) : ℝ≥0) : ℝ) : ℂ) ^ s *
        mirabolicEisensteinTail ν η (fun x ↦ Φ (x ᵥ* (h : Matrix ι ι 𝔸[K]))) s g := by
  simp only [mirabolicEisensteinTail_def, ideleNorm_det_mul_cpow, Units.val_mul, vecMul_vecMul]
  ring

/-- **The part over `‖c‖ ≥ 1` is left invariant under `GL_ι(K)`.** -/
@[simp]
theorem mirabolicEisensteinTail_map_mul (γ : GL ι K) (g : GL ι 𝔸[K]) :
    mirabolicEisensteinTail ν η Φ s (γ.map (algebraMap K 𝔸[K]) * g) =
      mirabolicEisensteinTail ν η Φ s g := by
  have h := adelePiTheta_comp_vecMul_map (fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K]))) γ
  simp only [vecMul_vecMul] at h
  simp only [mirabolicEisensteinTail_def, adelePiThetaMellinTail_def, ideleNorm_det_mul_cpow,
    ideleNorm_det_map, Units.val_mul, h, Units.val_one, NNReal.coe_one, Complex.ofReal_one,
    Complex.one_cpow, one_mul]

end Algebra

/-- **The polar decomposition of the mirabolic Eisenstein series.** With `n = #ι`, the series is the
sum of its part over `‖c‖ ≥ 1`, of the same part of the series for `𝓕 Φ` and `η⁻¹` at `ᵗg⁻¹` and
`1 - s`, and of the two polar terms. -/
theorem mirabolicEisensteinContinuation_eq_tail_add_tail_add
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) (η : HeckeCharacter K) (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ)
    (g : GL ι 𝔸[K]) :
    mirabolicEisensteinContinuation ν η Φ s g = mirabolicEisensteinTail ν η Φ s g +
      mirabolicEisensteinTail ν η⁻¹ (adelePiFourier K ι Φ) (1 - s) (inverseTranspose g) +
      ((((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ (s - 1) * (adelePiFourier K ι Φ 0 *
          polarTerm ν (η * normPow K (Fintype.card ι * s - Fintype.card ι))) -
        (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ s *
          (Φ 0 * polarTerm ν (η * normPow K (Fintype.card ι * s)))) := by
  have hd : (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (coe_ideleNorm_pos _).ne'
  have hχ : (η * normPow K (Fintype.card ι * s))⁻¹ * normPow K (Fintype.card ι) =
      η⁻¹ * normPow K (Fintype.card ι * (1 - s)) := by
    rw [mul_normPow_inv_mul_normPow, mul_one_sub]
  have hχ' : η * normPow K (Fintype.card ι * s) * normPow K (-Fintype.card ι) =
      η * normPow K (Fintype.card ι * s - Fintype.card ι) := by
    rw [sub_eq_add_neg, normPow_add, mul_assoc η]
  -- the part for the Fourier transform of `x ↦ Φ (x g)`, in terms of `𝓕 Φ`
  have hF := adelePiThetaMellinTail_const_mul ν (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ)⁻¹
    (fun y ↦ adelePiFourier K ι Φ (y ᵥ* (inverseTranspose g : Matrix ι ι 𝔸[K])))
    (η⁻¹ * normPow K (Fintype.card ι * (1 - s)))
  have hdet : (((ideleNorm (det (inverseTranspose g)) : ℝ≥0) : ℝ) : ℂ) ^ (1 - s) =
      (((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ (s - 1) := by
    rw [ideleNorm_det_inverseTranspose_cpow, neg_sub]
  simp only [mirabolicEisensteinContinuation_def, adelePiThetaMellin_def,
    mirabolicEisensteinTail_def, adelePiFourier_comp_vecMul_eq_const_mul, hχ, hχ', hF, hdet,
    Complex.cpow_sub _ _ hd, Complex.cpow_one, zero_vecMul]
  ring

section Haar

variable [BorelSpace (IdeleClassGroup (𝓞 K) K)]
  (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] (η : HeckeCharacter K)
  {Φ : (ι → 𝔸[K]) → ℂ}

/-! ### The part over `‖c‖ ≥ 1` -/

/-- The part over `‖c‖ ≥ 1` is additive in `Φ ∈ S(𝔸^ι)`. -/
theorem mirabolicEisensteinTail_add {Φ' : (ι → 𝔸[K]) → ℂ} (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hΦ' : Φ' ∈ adelePiSchwartzBruhat K ι) (s : ℂ) (g : GL ι 𝔸[K]) :
    mirabolicEisensteinTail ν η (Φ + Φ') s g =
      mirabolicEisensteinTail ν η Φ s g + mirabolicEisensteinTail ν η Φ' s g := by
  have h := adelePiThetaMellinTail_add ν (comp_vecMul_mem_adelePiSchwartzBruhat g hΦ)
    (comp_vecMul_mem_adelePiSchwartzBruhat g hΦ') (η * normPow K (Fintype.card ι * s))
  rw [Pi.add_def] at h
  simp only [mirabolicEisensteinTail_def, Pi.add_apply, h, mul_add]

/-- The part of the mirabolic Eisenstein series over `‖c‖ ≥ 1` is an entire function of `s`. -/
theorem differentiable_mirabolicEisensteinTail (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (g : GL ι 𝔸[K]) : Differentiable ℂ fun s ↦ mirabolicEisensteinTail ν η Φ s g := by
  simp only [mirabolicEisensteinTail_def]
  exact (differentiable_ideleNorm_cpow _).fun_mul ((differentiable_adelePiThetaMellinTail ν
    (comp_vecMul_mem_adelePiSchwartzBruhat g hΦ) η).fun_comp (by fun_prop))

/-- The part of the mirabolic Eisenstein series over `‖c‖ ≥ 1` is continuous in `g`. -/
theorem continuous_mirabolicEisensteinTail (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (s : ℂ) :
    Continuous (mirabolicEisensteinTail ν η Φ s) :=
  (continuous_ideleNorm_det_cpow s).mul (continuous_adelePiThetaMellinTail_comp_vecMul ν hΦ _)

/-- **Growth of the part of the mirabolic Eisenstein series over `‖c‖ ≥ 1`.** On every vertical
strip `a ≤ Re s ≤ b` it is at most `C H(g) ^ N` for constants `C` and `N` which do not depend on `s`
or `g`, where `H` is the height of `g` and `g⁻¹`. -/
theorem exists_forall_norm_mirabolicEisensteinTail_le (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (a b : ℝ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b → ∀ g : GL ι 𝔸[K],
      ‖mirabolicEisensteinTail ν η Φ s g‖ ≤ C * dualAugmentedHeight g ^ N := by
  obtain ⟨C, N, hC, h⟩ := exists_forall_ideleNorm_det_rpow_le K ι a b
  obtain ⟨C', N', hC', h'⟩ := exists_forall_norm_adelePiThetaMellinTail_comp_vecMul_le ν hΦ
    (η.shift + Fintype.card ι * b)
  refine ⟨C * C', N + N', by positivity, fun s hs g ↦ ?_⟩
  have hH := dualAugmentedHeight_pos g
  rw [mirabolicEisensteinTail_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos
    (coe_ideleNorm_pos _), pow_add, mul_mul_mul_comm]
  gcongr
  · exact h _ hs g
  · refine h' _ ?_ g
    rw [shift_mul, shift_normPow]
    simpa using mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg _)

/-- The sum of the two parts over `‖c‖ ≥ 1` in the decomposition
`mirabolicEisensteinContinuation_eq_tail_add_tail_add` is at most `C H(g) ^ N` on every vertical
strip `a ≤ Re s ≤ b`, for constants `C` and `N` which do not depend on `s` or `g`. -/
theorem exists_forall_norm_mirabolicEisensteinTail_add_tail_le
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (a b : ℝ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b → ∀ g : GL ι 𝔸[K],
      ‖mirabolicEisensteinTail ν η Φ s g +
          mirabolicEisensteinTail ν η⁻¹ (adelePiFourier K ι Φ) (1 - s) (inverseTranspose g)‖ ≤
        C * dualAugmentedHeight g ^ N := by
  obtain ⟨C, N, hC, h⟩ := exists_forall_norm_mirabolicEisensteinTail_le ν η hΦ a b
  obtain ⟨C', N', hC', h'⟩ := exists_forall_norm_mirabolicEisensteinTail_le ν η⁻¹
    (adelePiFourier_mem_adelePiSchwartzBruhat hΦ) (1 - b) (1 - a)
  refine ⟨C + C', N + N', by positivity, fun s hs g ↦ (norm_add_le _ _).trans ?_⟩
  have hH := one_le_dualAugmentedHeight g
  have hs' : (1 - s).re ∈ Set.Icc (1 - b) (1 - a) := by
    rw [Complex.sub_re, Complex.one_re]
    exact ⟨sub_le_sub_left hs.2 1, sub_le_sub_left hs.1 1⟩
  have h2 := h' (1 - s) hs' (inverseTranspose g)
  rw [dualAugmentedHeight_inverseTranspose] at h2
  rw [add_mul]
  exact add_le_add ((h s hs g).trans (by gcongr; omega)) (h2.trans (by gcongr; omega))

/-! ### The Eisenstein series -/

/-- **The continued mirabolic Eisenstein series is continuous in `g`.** -/
theorem continuous_mirabolicEisensteinContinuation (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (s : ℂ) :
    Continuous (mirabolicEisensteinContinuation ν η Φ s) := by
  rw [funext (mirabolicEisensteinContinuation_eq_tail_add_tail_add ν η Φ s)]
  exact ((continuous_mirabolicEisensteinTail ν η hΦ s).add ((continuous_mirabolicEisensteinTail ν _
    (adelePiFourier_mem_adelePiSchwartzBruhat hΦ) _).comp continuous_inverseTranspose)).add
      (((continuous_ideleNorm_det_cpow _).mul continuous_const).sub
        ((continuous_ideleNorm_det_cpow _).mul continuous_const))

/-- The bound for the mirabolic Eisenstein series on a set of `s` of bounded real part on which the
two polar terms are bounded. -/
private theorem exists_forall_norm_mirabolicEisensteinContinuation_le_of_bounded
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) {S : Set ℂ} {a b B : ℝ}
    (hS : ∀ s ∈ S, s.re ∈ Set.Icc a b)
    (h0 : ∀ s ∈ S, ‖polarTerm ν (η * normPow K (Fintype.card ι * s))‖ ≤ B)
    (h1 : ∀ s ∈ S, ‖polarTerm ν (η * normPow K (Fintype.card ι * s - Fintype.card ι))‖ ≤ B) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ s ∈ S, ∀ g : GL ι 𝔸[K],
      ‖mirabolicEisensteinContinuation ν η Φ s g‖ ≤ C * dualAugmentedHeight g ^ N := by
  obtain ⟨C₁, N₁, hC₁, h₁⟩ := exists_forall_norm_mirabolicEisensteinTail_add_tail_le ν η hΦ a b
  obtain ⟨C₂, N₂, hC₂, h₂⟩ := exists_forall_ideleNorm_det_rpow_le K ι (a - 1) b
  refine ⟨C₁ + (C₂ * (‖adelePiFourier K ι Φ 0‖ * max B 0) + C₂ * (‖Φ 0‖ * max B 0)),
    N₁ + N₂, by positivity, fun s hs g ↦ ?_⟩
  have hH := one_le_dualAugmentedHeight g
  have hdet (t : ℂ) (ht : t.re ∈ Set.Icc (a - 1) b) :
      ‖(((ideleNorm (det g) : ℝ≥0) : ℝ) : ℂ) ^ t‖ ≤
        C₂ * dualAugmentedHeight g ^ (N₁ + N₂) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (coe_ideleNorm_pos _)]
    exact (h₂ _ ht g).trans (by gcongr; omega)
  obtain ⟨hsa, hsb⟩ := hS s hs
  rw [mirabolicEisensteinContinuation_eq_tail_add_tail_add, add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add ?_ ?_)))
  · exact (h₁ s ⟨hsa, hsb⟩ g).trans (by gcongr; omega)
  · rw [norm_mul, norm_mul, mul_right_comm]
    gcongr
    · exact hdet _ ⟨by simpa using hsa, by rw [Complex.sub_re, Complex.one_re]; linarith⟩
    · exact (h1 s hs).trans (le_max_left _ _)
  · rw [norm_mul, norm_mul, mul_right_comm]
    gcongr
    · exact hdet _ ⟨by linarith, hsb⟩
    · exact (h0 s hs).trans (le_max_left _ _)

/-- **Moderate growth of mirabolic Eisenstein series, locally uniformly in `s`.** Let `S` be a
compact set of complex numbers `s` for which neither `η ‖·‖ ^ (n s)` nor `η ‖·‖ ^ (n s - n)` is
trivial, so that `S` contains none of the possible poles. Then there are `C` and `N` with
`|E(g, s)| ≤ C H(g) ^ N` for all `s ∈ S` and `g ∈ GL_ι(𝔸)`, where `H` is the height of `g` and
`g⁻¹`. -/
theorem exists_forall_norm_mirabolicEisensteinContinuation_le (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    {S : Set ℂ} (hS : IsCompact S) (h0 : ∀ s ∈ S, η * normPow K (Fintype.card ι * s) ≠ 1)
    (h1 : ∀ s ∈ S, η * normPow K (Fintype.card ι * s - Fintype.card ι) ≠ 1) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ s ∈ S, ∀ g : GL ι 𝔸[K],
      ‖mirabolicEisensteinContinuation ν η Φ s g‖ ≤ C * dualAugmentedHeight g ^ N := by
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  obtain ⟨B₀, hB₀⟩ := hS.exists_bound_of_continuousOn fun s hs ↦
    ((differentiableAt_polarTerm_mul_normPow ν (h0 s hs)).fun_comp' s
      (f := fun s ↦ Fintype.card ι * s) (by fun_prop)).continuousAt.continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := hS.exists_bound_of_continuousOn fun s hs ↦
    ((differentiableAt_polarTerm_mul_normPow ν (h1 s hs)).fun_comp' s
      (f := fun s ↦ Fintype.card ι * s - Fintype.card ι)
        (by fun_prop)).continuousAt.continuousWithinAt
  exact exists_forall_norm_mirabolicEisensteinContinuation_le_of_bounded ν η hΦ
    (fun s hs ↦ abs_le.1 ((Complex.abs_re_le_norm s).trans (hR s hs)))
    (fun s hs ↦ (hB₀ s hs).trans (le_max_left B₀ B₁))
    (fun s hs ↦ (hB₁ s hs).trans (le_max_right B₀ B₁))

/-- **The continued mirabolic Eisenstein series has moderate growth** in `g ∈ GL_ι(𝔸)`, for
every `s`. At a pole this is a statement on the value which the definition assigns there. -/
theorem hasModerateGrowth_mirabolicEisensteinContinuation (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (s : ℂ) :
    HasModerateGrowth (dualAugmentedHeight : GL ι 𝔸[K] → ℝ)
      (mirabolicEisensteinContinuation ν η Φ s) := by
  obtain ⟨C, N, -, h⟩ := exists_forall_norm_mirabolicEisensteinContinuation_le_of_bounded ν η hΦ
    (S := {s}) (a := s.re) (b := s.re) (by simp)
    (Set.forall_mem_singleton.2 (le_max_left _ _)) (Set.forall_mem_singleton.2 (le_max_right _ _))
  exact (HasModerateGrowth.iff_nat one_le_dualAugmentedHeight).2 ⟨C, N, h s rfl⟩

end Haar

end TauCeti.GlobalNumberFields
