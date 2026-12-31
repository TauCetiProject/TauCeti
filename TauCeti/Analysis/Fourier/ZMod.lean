/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
public import TauCeti.Data.ZMod.MulCastHom
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.Ico
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# The discrete Fourier transform on `ZMod N`: Parseval, convolution, bounds and reductions

The unnormalized transform `𝓕 Φ k = ∑ⱼ e(-j k / N) Φ j` satisfies Parseval's identity
`∑ₖ ⟪𝓕 Φ k, 𝓕 Ψ k⟫ = N ∑ⱼ ⟪Φ j, Ψ j⟫`, the factor `N` reflecting the normalization, and it turns
the cyclic convolution `(Φ ⋆ Ψ) x = ∑ₐ Φ a Ψ (x - a)` into the pointwise product. These are the
basic identities of discrete Fourier analysis on the cyclic group. They are stated for Mathlib's
`ZMod.dft` and Mathlib's discrete convolution, with vector values. For scalar values, the finite
Fourier transform on the dual of a module, `AddChar.fourierTransform`, has its own convolution
identity `AddChar.fourierTransform_convolution`, and `AddChar.fourierTransform_stdAddChar_mul`
compares it with `ZMod.dft` up to `k ↦ -k`.

For `v ∣ N`, a function `f` on `ZMod v` pulls back to `ZMod N` along the reduction
`j ↦ (j.val : ZMod v)`. Its discrete Fourier transform modulo `N` is supported on the multiples
of `L = N / v`, where it is `L` times the transform of `f` modulo `v`:
`𝓕 (f ∘ reduction) (L m) = L • 𝓕 f m`. At the multiples of `L` the additive characters modulo `N`
are those modulo `v`, and every fibre of the reduction has `L` elements. Off the multiples of `L`,
translating by `v`, which fixes the reduction, multiplies the transform by a nontrivial root of
unity, so the transform vanishes.

This is how the Fourier coefficients of a Dirichlet character modulo `v` appear in sums over the
residues modulo a multiple `N` of `v`.

On `(ZMod N)²` with the symplectic characters `x ↦ stdAddChar (a₁ x₀ - a₀ x₁)`, the reduction
`(ZMod (A N))² → (ZMod N)²` is dual to the multiplication by `A`, `ZMod.mulCastHom`: summed over
a fibre of the reduction, the characters modulo `A N` detect the multiples of `A`. For a family
of functions indexed by torsion points whose value at `A y` modulo `A N` is its value at `y`
modulo `N`, such as Eisenstein series, this turns the independence of the level into a
distribution relation for the symplectic transform.

The values of the standard additive character are `N`-th roots of unity, so the transform of a
function with values in a subring `R ⊆ ℂ` containing them again has its values in `R`.

## Main results

* `ZMod.dft_comp_linearMap`: applying a complex-linear map to a signal commutes with its DFT.
* `ZMod.sum_inner_dft_dft`: **Parseval's identity** `∑ₖ ⟪𝓕 Φ k, 𝓕 Ψ k⟫ = N ∑ⱼ ⟪Φ j, Ψ j⟫` for
  functions with values in a complex inner product space, and `ZMod.sum_norm_sq_dft`, its form
  `∑ₖ ‖𝓕 Φ k‖ ^ 2 = N ∑ⱼ ‖Φ j‖ ^ 2`.
* `ZMod.dft_addConvolution`: **the cyclic convolution theorem** for the discrete convolution
  through a bilinear map `L`, `𝓕 (Φ ⋆₊[L] Ψ) k = L (𝓕 Φ k) (𝓕 Ψ k)`, and
  `ZMod.dft_addRingConvolution`, its form `𝓕 (Φ ⋆ᵣ₊ Ψ) = 𝓕 Φ * 𝓕 Ψ` for functions with values in
  a `ℂ`-algebra, such as `ℂ` itself.
* `DirichletCharacter.IsPrimitive.invDFT_apply` evaluates the normalized inverse transform
  by Mathlib’s primitive Gauss-sum formula.
* `ZMod.norm_invDFT_le_of_forall_norm_le`: a pointwise bound on a function also bounds every
  coefficient of its inverse Fourier transform.
* `ZMod.fourier_val_div_eq_stdAddChar`: the Fourier mode `n` at `j.val / N` on the circle is the
  standard additive character at `j * n`, and `ZMod.val_div_natCast_mem_Icc`: `j.val / N` lies in
  `[0, 1]`.
* `ZMod.stdAddChar_mul_intCast`: the same identity read from the character,
  `stdAddChar (j * n) = e(n * (j.val / N))` with `e = Real.fourierChar`.
* `ZMod.cexp_mul_val_div_eq_stdAddChar`: the same identity for the complex exponential at the
  node `2π j.val / N`.
* `ZMod.fourier_mul_val_div_eq_stdAddChar`: the same identity on `AddCircle T` at the node
  `T * j.val / N`.
* `ZMod.sum_inv_mul_stdAddChar_mul`: the averaged orthogonality of the characters, which keeps
  exactly the terms with `l ≡ k (mod N)`.
* `ZMod.inv_mul_sum_cexp_centeredNode`: the average of `exp(2πidx)` over the nodes
  `ZMod.centeredNode j = -1/2 + j.val / N` of the period `[-1/2, 1/2)` is `(-1)^d` if `N ∣ d`,
  and `0` otherwise.
* `ZMod.sum_Ico_inv_smul_stdAddChar_smul_dft`: Fourier inversion with the frequencies taken over
  any `N` consecutive integers.
* `ZMod.dft_comp_natCast_val`: the transform of a function of the reduction modulo `v ∣ N`.
* `ZMod.dft_apply_mem`: the transform of an `R`-valued function is `R`-valued when `R` contains
  the `N`-th roots of unity.
* `ZMod.map_dft_of_comp_unitMul`: a cyclotomic coefficient map `σ` sends `𝓕 Φ k` to `𝓕 Ψ k`
  when `Ψ (d * j) = σ (Φ j)`.
* `ZMod.sum_stdAddChar_symplectic_mul`: the symplectic characters
  `x ↦ stdAddChar (a₁ x₀ - a₀ x₁)` of `(ZMod N)²` are orthogonal, and
  `ZMod.sum_stdAddChar_symplectic`: each sums to zero unless `a = 0`.
* `ZMod.sum_filter_castHom_stdAddChar_symplectic`: summed over a fibre of the reduction
  `(ZMod (A N))² → (ZMod N)²`, the symplectic characters modulo `A N` at `x` vanish unless
  `x = A y`, where they give `A²` times the symplectic character modulo `N` at `y`; and
  `ZMod.sum_filter_castHom_sum_stdAddChar_symplectic_smul`, the same for symplectic transforms.
* `ZMod.dft_stdAddChar_mul`: the transform of the character `j ↦ stdAddChar (b * j)` is `N`
  times the indicator function of `b`.
* `ZMod.dft_const`: the transform of a constant function `c` is `N c` times the indicator
  function of `0`.

## References

* M. Vetterli, J. Kovačević, V. K. Goyal, *Foundations of Signal Processing*, Cambridge
  University Press, 2014: equation (3.171), p. 257, the circular convolution property, and
  equation (3.179), p. 258, Parseval's equality.
-/

public section

open scoped InnerProductSpace DiscreteConvolution

namespace ZMod

/-- Applying a complex-linear map to the values of a signal commutes with the discrete Fourier
transform. -/
theorem dft_comp_linearMap {N : ℕ} [NeZero N] {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (φ : E →ₗ[ℂ] F) (f : ZMod N → E) : 𝓕 (φ ∘ f) = φ ∘ 𝓕 f := by
  funext k
  simp only [dft_apply, Function.comp_apply, map_sum, LinearMap.map_smul]

/-- The normalized inverse discrete Fourier transform preserves uniform norm bounds. -/
theorem norm_invDFT_le_of_forall_norm_le {N : ℕ} [NeZero N] {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {Φ : ZMod N → E} {C : ℝ}
    (hΦ : ∀ a, ‖Φ a‖ ≤ C) (k : ZMod N) : ‖𝓕⁻ Φ k‖ ≤ C := by
  rw [invDFT_apply]
  simp only [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ a : ZMod N, ‖Φ a‖ := by
      gcongr
      simpa [norm_smul, AddChar.norm_apply] using
        norm_sum_le Finset.univ (fun a : ZMod N ↦ stdAddChar (a * k) • Φ a)
    _ ≤ (N : ℝ)⁻¹ * ∑ _a : ZMod N, C := by gcongr; exact hΦ _
    _ = C := by simp [ZMod.card, nsmul_eq_mul, NeZero.ne N]

variable {v N : ℕ} [NeZero v] [NeZero N] {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The Fourier mode `n` at the residue representative `j.val / N` of the circle is the standard
additive character at `j * n`. -/
theorem fourier_val_div_eq_stdAddChar (j : ZMod N) (n : ℤ) :
    AddCircle.fourier n ((j.val / (N : ℝ) : ℝ) : UnitAddCircle) =
      stdAddChar (j * (n : ZMod N)) := by
  rw [AddCircle.fourier_coe_apply, stdAddChar_apply]
  have h := toCircle_intCast (N := N) (n * j.val)
  rw [Int.cast_mul, Int.cast_natCast, natCast_zmod_val, mul_comm] at h
  rw [h]
  push_cast
  congr 1
  ring

/-- **Integer phase of the standard additive character.** For `j : ZMod N` and an integer `n`,
`stdAddChar (j * n) = e(n * (j.val / N))`, where `e(t) = exp (2 π i t)` is `Real.fourierChar`. This
is `fourier_val_div_eq_stdAddChar` with the Fourier mode written as a value of
`Real.fourierChar`. -/
theorem stdAddChar_mul_intCast (j : ZMod N) (n : ℤ) :
    stdAddChar (j * (n : ZMod N)) = (Real.fourierChar ((n : ℝ) * ((j.val : ℝ) / N)) : ℂ) := by
  rw [← fourier_val_div_eq_stdAddChar, AddCircle.fourier_coe_apply, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

/-- The exponential `e^{i n x}` at the node `x = 2π j.val / N` is the standard additive
character at `j * n`. This is `stdAddChar_mul_intCast` with `Real.fourierChar` written as the
complex exponential. -/
theorem cexp_mul_val_div_eq_stdAddChar (j : ZMod N) (n : ℤ) :
    Complex.exp (n * (2 * Real.pi * j.val / N : ℝ) * Complex.I) =
      stdAddChar (j * (n : ZMod N)) := by
  rw [stdAddChar_mul_intCast, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

/-- The residue representative `j.val / N` lies in the unit interval. -/
theorem val_div_natCast_mem_Icc (j : ZMod N) : (j.val / (N : ℝ) : ℝ) ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr (NeZero.pos N))).mpr (by exact_mod_cast (val_lt j).le)⟩

/-- The Fourier mode `n` on `AddCircle T`, `T ≠ 0`, at the node `T * j.val / N` is the standard
additive character at `j * n`. This is `fourier_val_div_eq_stdAddChar` rescaled from the unit
circle. -/
theorem fourier_mul_val_div_eq_stdAddChar {T : ℝ} (hT : T ≠ 0) (j : ZMod N) (n : ℤ) :
    AddCircle.fourier n ((T * j.val / N : ℝ) : AddCircle T) = stdAddChar (j * (n : ZMod N)) := by
  rw [← fourier_val_div_eq_stdAddChar, AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  field_simp

/-- **Orthogonality of the characters, averaged.** Summing `N⁻¹ w^{-jk} w^{jl} c` over
`j : ZMod N`, with `w^{jm} = stdAddChar (j * m)`, gives `c` if `l ≡ k (mod N)` and `0`
otherwise. -/
theorem sum_inv_mul_stdAddChar_mul (k l : ℤ) (c : ℂ) :
    ∑ j : ZMod N, (N : ℂ)⁻¹ * (stdAddChar (-(j * (k : ZMod N))) *
      (stdAddChar (j * (l : ZMod N)) * c)) =
      if ((l - k : ℤ) : ZMod N) = 0 then c else 0 := by
  have h (j : ZMod N) :
      stdAddChar (-(j * (k : ZMod N))) * (stdAddChar (j * (l : ZMod N)) * c) =
      stdAddChar (j * ((l - k : ℤ) : ZMod N)) * c := by
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    push_cast
    ring_nf
  simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul,
    AddChar.sum_mulShift _ (isPrimitive_stdAddChar N), card]
  split_ifs
  · exact inv_mul_cancel_left₀ ((Nat.cast_ne_zero (R := ℂ)).2 (NeZero.ne N)) c
  · simp

/-- The `j`-th of the `N` equispaced nodes `-1/2 + j/N`, `0 ≤ j < N`, of the period
`[-1/2, 1/2)`. -/
noncomputable def centeredNode (j : ZMod N) : ℝ := -(1 / 2) + j.val / N

omit [NeZero N] in
/-- The defining formula of `ZMod.centeredNode`. -/
theorem centeredNode_def (j : ZMod N) : j.centeredNode = -(1 / 2) + j.val / N := (rfl)

omit [NeZero N] in
/-- The centered nodes lie in the period `[-1/2, 1/2)`. -/
theorem centeredNode_mem_Ico (j : ZMod N) : j.centeredNode ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2) := by
  rcases eq_zero_or_neZero N with rfl | _
  · norm_num [centeredNode_def]
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h : (j.val : ℝ) / N < 1 := (div_lt_one hN).2 (by exact_mod_cast j.val_lt)
  have h' : 0 ≤ (j.val : ℝ) / N := by positivity
  rw [centeredNode_def]
  constructor <;> linarith

omit [NeZero N] in
/-- The centered nodes have absolute value at most `1/2`. -/
theorem abs_centeredNode_le (j : ZMod N) : |j.centeredNode| ≤ 1 / 2 :=
  abs_le.2 ⟨j.centeredNode_mem_Ico.1, j.centeredNode_mem_Ico.2.le⟩

/-- At a centered node, an exponential of integral frequency `d` is the standard additive character
up to the sign `(-1)^d` caused by the origin `-1/2` of the nodes. -/
theorem cexp_mul_centeredNode (j : ZMod N) (d : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * d * j.centeredNode) =
      (-1) ^ d * stdAddChar (j * (d : ZMod N)) := by
  have hsign : (-1 : ℂ) ^ d = Complex.exp (d * (-(Real.pi * Complex.I))) := by
    rw [Complex.exp_intCast_mul, Complex.exp_neg_pi_mul_I]
  rw [← cexp_mul_val_div_eq_stdAddChar, hsign, ← Complex.exp_add, centeredNode_def]
  congr 1
  push_cast
  ring

/-- **Character sum at the centered nodes.** The average of `x ↦ exp(2πidx)` over the nodes
`-1/2 + j/N`, `0 ≤ j < N`, is `(-1)^d` if `N` divides the integer `d`, and `0` otherwise. -/
theorem inv_mul_sum_cexp_centeredNode (d : ℤ) :
    (N : ℂ)⁻¹ * ∑ j : ZMod N, Complex.exp (2 * Real.pi * Complex.I * d * j.centeredNode) =
      if (N : ℤ) ∣ d then (-1) ^ d else 0 := by
  have h := sum_inv_mul_stdAddChar_mul (N := N) 0 d ((-1) ^ d)
  simp only [Int.cast_zero, mul_zero, neg_zero, AddChar.map_zero_eq_one, one_mul, sub_zero,
    intCast_zmod_eq_zero_iff_dvd] at h
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [cexp_mul_centeredNode, mul_comm (_ ^ d)]

/-- **Fourier inversion over consecutive frequencies.** A function on `ZMod N` is recovered from
its transform by summing `N⁻¹ • e(jk/N) • 𝓕 f k` over any `N` consecutive integer frequencies
`k`, not only over the representatives `0, …, N - 1`. -/
theorem sum_Ico_inv_smul_stdAddChar_smul_dft (f : ZMod N → E) (a : ℤ) (j : ZMod N) :
    ∑ k ∈ Finset.Ico a (a + N), (N : ℂ)⁻¹ • stdAddChar (j * (k : ZMod N)) • 𝓕 f k = f j := by
  rw [sum_Ico_intCast_eq_sum a fun k ↦ (N : ℂ)⁻¹ • stdAddChar (j * k) • 𝓕 f k,
    ← Finset.smul_sum]
  conv_rhs => rw [← LinearEquiv.symm_apply_apply dft f, invDFT_apply]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm j])

/-- **The Fourier transform of a function of the reduction modulo a divisor.** For `v ∣ N` and
`L = N / v`, the discrete Fourier transform modulo `N` of `j ↦ f (j mod v)` is `L • 𝓕 f m` at
`k = L m`, and vanishes at the `k` that are not multiples of `L`. -/
theorem dft_comp_natCast_val (hv : v ∣ N) (f : ZMod v → E) (k : ℤ) :
    𝓕 (fun j : ZMod N ↦ f (j.val : ZMod v)) (k : ZMod N) =
      if ((N / v : ℕ) : ℤ) ∣ k then (N / v) • 𝓕 f ((k / (N / v : ℕ) : ℤ) : ZMod v) else 0 := by
  set L := N / v
  have hN : N = v * L := (Nat.mul_div_cancel' hv).symm
  have hL : L ≠ 0 := fun h ↦ NeZero.ne N (by rw [hN, h, mul_zero])
  rw [dft_apply]
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := hk
    rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hL), dft_apply,
      ← sum_comp_natCast_val hv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    -- the character modulo `N` at `-j L m` is the character modulo `v` at `-j m`
    have h₁ : -(j * ((L * m : ℤ) : ZMod N)) = (((L : ℤ) * -((j.val : ℤ) * m) : ℤ) : ZMod N) := by
      push_cast
      rw [natCast_zmod_val]
      ring
    have h₂ : -(((j.val : ℕ) : ZMod v) * (m : ZMod v)) = ((-((j.val : ℤ) * m) : ℤ) : ZMod v) := by
      push_cast
      ring
    rw [h₁, h₂, stdAddChar_intCast_natCast_mul hN]
  · -- translating by `v` fixes the reduction and multiplies the transform by `e(-v k / N) ≠ 1`
    set T : ZMod N → E := fun j ↦ stdAddChar (-(j * (k : ZMod N))) • f (j.val : ZMod v)
    have hred (j : ZMod N) : (((j + v).val : ℕ) : ZMod v) = (j.val : ZMod v) := by
      rw [natCast_val, natCast_val, cast_add hv, cast_natCast hv, natCast_self, add_zero]
    have hshift : ∑ j, T j = stdAddChar (-((v : ZMod N) * (k : ZMod N))) • ∑ j, T j := by
      rw [Finset.smul_sum]
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (v : ZMod N)) T]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [T, Equiv.coe_addRight, hred, smul_smul]
      rw [← AddChar.map_add_eq_mul]
      congr 2
      ring
    have hne : stdAddChar (-((v : ZMod N) * (k : ZMod N))) ≠ 1 := by
      intro h
      rw [← AddChar.map_zero_eq_one (stdAddChar (N := N)), injective_stdAddChar.eq_iff,
        neg_eq_zero] at h
      have h' : ((v * k : ℤ) : ZMod N) = 0 := by
        push_cast
        exact h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hN, Nat.cast_mul] at h'
      exact hk ((mul_dvd_mul_iff_left (by exact_mod_cast NeZero.ne v)).mp h')
    have h0 : (1 - stdAddChar (-((v : ZMod N) * (k : ZMod N)))) • ∑ j, T j = 0 := by
      rw [sub_smul, one_smul, ← hshift, sub_self]
    exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne.symm)

/-- **Integrality of the discrete Fourier transform.** If a subring `R ⊆ ℂ` contains the `N`-th
roots of unity, the discrete Fourier transform of an `R`-valued function on `ZMod N` is
`R`-valued. -/
theorem dft_apply_mem {R : Subring ℂ} (hR : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ R) {Φ : ZMod N → ℂ}
    (hΦ : ∀ j, Φ j ∈ R) (k : ZMod N) : 𝓕 Φ k ∈ R := by
  rw [dft_apply]
  refine R.sum_mem fun j _ ↦ ?_
  rw [smul_eq_mul]
  refine R.mul_mem (hR _ ?_) (hΦ j)
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_self, zero_mul, AddChar.map_zero_eq_one]

omit [NeZero v] [AddCommGroup E] [Module ℂ E] in
/-- Let `σ` be a coefficient map with `σ (stdAddChar j) = stdAddChar (d * j)` for a unit `d`.
If the input `Ψ` is obtained from `Φ` by conjugating its values and moving the residue variable,
`Ψ (d * j) = σ (Φ j)`, then `σ (𝓕 Φ k) = 𝓕 Ψ k` at the same frequency `k`. No continuity of the
coefficient map is required. -/
theorem map_dft_of_comp_unitMul {σ : ℂ →+* ℂ} {d : (ZMod N)ˣ}
    (hσ : ∀ j : ZMod N, σ (stdAddChar j) = stdAddChar ((d : ZMod N) * j))
    {Φ Ψ : ZMod N → ℂ} (hΦ : ∀ j, Ψ ((d : ZMod N) * j) = σ (Φ j)) (k : ZMod N) :
    σ (𝓕 Φ k) = 𝓕 Ψ k := by
  have hmap : σ (𝓕 Φ k) = 𝓕 (fun j ↦ σ (Φ j)) ((d : ZMod N) * k) := by
    simp only [dft_apply, smul_eq_mul, map_sum, map_mul, hσ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_neg, mul_left_comm]
  simp only [hmap, ← hΦ, dft_comp_unitMul, Units.inv_mul_cancel_left]

/-- The symplectic characters of `(ZMod N)²` are orthogonal: summed over `x`, the product of
`stdAddChar (a₁ x₀ - a₀ x₁)` and `stdAddChar (x₁ y₀ - x₀ y₁)` is `N²` if `y = a` and `0`
otherwise. -/
theorem sum_stdAddChar_symplectic_mul (a y : Fin 2 → ZMod N) :
    ∑ x : Fin 2 → ZMod N,
      stdAddChar (a 1 * x 0 - a 0 * x 1) * stdAddChar (x 1 * y 0 - x 0 * y 1) =
        if y = a then (N : ℂ) ^ 2 else 0 := by
  have hsplit (x : Fin 2 → ZMod N) :
      stdAddChar (a 1 * x 0 - a 0 * x 1) * stdAddChar (x 1 * y 0 - x 0 * y 1) =
        stdAddChar (x 0 * (a 1 - y 1)) * stdAddChar (x 1 * (y 0 - a 0)) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    ring_nf
  have hψ := isPrimitive_stdAddChar N
  simp_rw [hsplit]
  rw [← (piFinTwoEquiv fun _ ↦ ZMod N).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  rw [← Finset.sum_mul_sum, AddChar.sum_mulShift _ hψ, AddChar.sum_mulShift _ hψ, card]
  have hya : y = a ↔ a 1 - y 1 = 0 ∧ y 0 - a 0 = 0 := by
    simp only [sub_eq_zero]
    refine ⟨by rintro rfl; simp, fun ⟨h1, h0⟩ ↦ ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1]
  by_cases h1 : a 1 - y 1 = 0 <;> by_cases h0 : y 0 - a 0 = 0 <;> simp [hya, h0, h1, sq]

omit [NeZero v] in
/-- The symplectic character `x ↦ stdAddChar (a₁ x₀ - a₀ x₁)` of `(ZMod N)²` sums to `N²` if
`a = 0` and to `0` otherwise. -/
theorem sum_stdAddChar_symplectic (a : Fin 2 → ZMod N) :
    ∑ x : Fin 2 → ZMod N, stdAddChar (a 1 * x 0 - a 0 * x 1) =
      if a = 0 then (N : ℂ) ^ 2 else 0 := by
  simpa [eq_comm] using sum_stdAddChar_symplectic_mul a 0

section Reduction

/-! ### Symplectic characters and the reduction modulo `N`

For `A, N ≥ 1` the reduction `ZMod (A * N) → ZMod N` and the multiplication by `A`,
`ZMod.mulCastHom A : ZMod N → ZMod (A * N)`, are dual to each other under the symplectic
characters: summing the characters modulo `A N` over a fibre of the
reduction picks out the multiples of `A`. -/

variable {A : ℕ} [NeZero A]

omit [NeZero v] in
/-- The indicator function of a fibre of the reduction `(ZMod (A N))² → (ZMod N)²`, written with
the symplectic characters modulo `N`; the characters at `a' mod N` are read modulo `A N` through
`stdAddChar_castHom_mul`, with `ι y` the multiple `A y`. -/
private lemma ite_comp_castHom_eq_sum_stdAddChar_symplectic
    {ι : (Fin 2 → ZMod N) → Fin 2 → ZMod (A * N)}
    (hι : ∀ y i, ι y i = mulCastHom A (mul_comm N A) (y i)) (a : Fin 2 → ZMod N)
    (a' : Fin 2 → ZMod (A * N)) :
    (if castHom (dvd_mul_left N A) (ZMod N) ∘ a' = a then (1 : ℂ) else 0) =
      ((N : ℂ) ^ 2)⁻¹ * ∑ y, stdAddChar (a 1 * y 0 - a 0 * y 1) *
        stdAddChar (-(a' 1 * ι y 0 - a' 0 * ι y 1)) := by
  set π := castHom (dvd_mul_left N A) (ZMod N)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h := sum_stdAddChar_symplectic (a - π ∘ a')
  have hsplit (y : Fin 2 → ZMod N) :
      stdAddChar ((a - π ∘ a') 1 * y 0 - (a - π ∘ a') 0 * y 1) =
        stdAddChar (a 1 * y 0 - a 0 * y 1) * stdAddChar (-(a' 1 * ι y 0 - a' 0 * ι y 1)) := by
    have he : (a - π ∘ a') 1 * y 0 - (a - π ∘ a') 0 * y 1 =
        (a 1 * y 0 - a 0 * y 1) + -(π (a' 1) * y 0 - π (a' 0) * y 1) := by
      simp only [Pi.sub_apply, Function.comp_apply]
      ring
    rw [he]
    simp only [π, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, AddChar.map_sub_eq_div,
      stdAddChar_castHom_mul A (mul_comm N A), hι]
  simp_rw [hsplit, sub_eq_zero, eq_comm (a := a)] at h
  rw [h]
  split_ifs <;> simp [hN]

omit [NeZero v] in
/-- **Symplectic characters summed over a fibre of the reduction.** For `x ∈ (ZMod (A N))²`, the
sum of the symplectic characters `stdAddChar (a'₁ x₀ - a'₀ x₁)` modulo `A N` over the `A²` residues
`a'` that reduce to `a` modulo `N` is `A² stdAddChar (a₁ y₀ - a₀ y₁)` if `x = A y` for some
`y ∈ (ZMod N)²`, and zero if `x` is not of this form. -/
theorem sum_filter_castHom_stdAddChar_symplectic (a : Fin 2 → ZMod N)
    (x : Fin 2 → ZMod (A * N)) :
    ∑ a' ∈ {a' : Fin 2 → ZMod (A * N) | castHom (dvd_mul_left N A) (ZMod N) ∘ a' = a},
      stdAddChar (a' 1 * x 0 - a' 0 * x 1) =
        (A : ℂ) ^ 2 * ∑ y : Fin 2 → ZMod N,
          if x = (fun i ↦ mulCastHom A (mul_comm N A) (y i)) then
            stdAddChar (a 1 * y 0 - a 0 * y 1) else 0 := by
  set ι : (Fin 2 → ZMod N) → Fin 2 → ZMod (A * N) := fun y i ↦ mulCastHom A (mul_comm N A) (y i)
  -- the indicator function of the fibre, by the orthogonality of the characters modulo `N`
  have hind := ite_comp_castHom_eq_sum_stdAddChar_symplectic (ι := ι) (fun _ _ ↦ rfl) a
  set π := castHom (dvd_mul_left N A) (ZMod N)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  -- the orthogonality of the characters modulo `A N`
  have horth (y : Fin 2 → ZMod N) : ∑ a' : Fin 2 → ZMod (A * N),
      stdAddChar (-(a' 1 * ι y 0 - a' 0 * ι y 1)) * stdAddChar (a' 1 * x 0 - a' 0 * x 1) =
        if x = ι y then ((A * N : ℕ) : ℂ) ^ 2 else 0 := by
    have h := sum_stdAddChar_symplectic (ι y - x)
    simp_rw [sub_eq_zero, eq_comm (a := ι y)] at h
    rw [← h]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [Pi.sub_apply]
    ring
  rw [Finset.sum_filter]
  calc _ = ∑ a' : Fin 2 → ZMod (A * N),
          (if π ∘ a' = a then (1 : ℂ) else 0) * stdAddChar (a' 1 * x 0 - a' 0 * x 1) := by
        simp only [ite_mul, one_mul, zero_mul]
    _ = ((N : ℂ) ^ 2)⁻¹ * ∑ y, stdAddChar (a 1 * y 0 - a 0 * y 1) *
          ∑ a' : Fin 2 → ZMod (A * N), stdAddChar (-(a' 1 * ι y 0 - a' 0 * ι y 1)) *
            stdAddChar (a' 1 * x 0 - a' 0 * x 1) := by
        simp_rw [hind, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = (A : ℂ) ^ 2 * ∑ y, if x = ι y then stdAddChar (a 1 * y 0 - a 0 * y 1) else 0 := by
        simp_rw [horth, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs
        · push_cast
          field_simp
        · simp

omit [NeZero v] in
/-- **The symplectic transform summed over a fibre of the reduction.** For a function `f` on
`(ZMod (A N))²`, summing its symplectic transform `a' ↦ ∑ₓ stdAddChar (a'₁ x₀ - a'₀ x₁) • f x`
over the residues `a'` that reduce to `a` modulo `N` gives `A²` times the symplectic transform
modulo `N`, at `a`, of `y ↦ f (A y)`. -/
theorem sum_filter_castHom_sum_stdAddChar_symplectic_smul (a : Fin 2 → ZMod N)
    (f : (Fin 2 → ZMod (A * N)) → E) :
    ∑ a' ∈ {a' : Fin 2 → ZMod (A * N) | castHom (dvd_mul_left N A) (ZMod N) ∘ a' = a},
      ∑ x, stdAddChar (a' 1 * x 0 - a' 0 * x 1) • f x =
        (A : ℂ) ^ 2 • ∑ y : Fin 2 → ZMod N, stdAddChar (a 1 * y 0 - a 0 * y 1) •
          f (fun i ↦ mulCastHom A (mul_comm N A) (y i)) := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_filter_castHom_stdAddChar_symplectic, mul_smul,
    ← Finset.smul_sum, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end Reduction

omit [NeZero v] in
/-- The discrete Fourier transform of the additive character `j ↦ e^{2πi b j / N}` is `N` times
the indicator function of `b`. -/
theorem dft_stdAddChar_mul (b : ZMod N) :
    𝓕 (fun j ↦ stdAddChar (b * j)) = fun k ↦ if k = b then (N : ℂ) else 0 := by
  ext k
  rw [dft_apply]
  simp only [smul_eq_mul, ← AddChar.map_add_eq_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [show -(j * k) + b * j = j * (b - k) by ring],
    AddChar.sum_mulShift _ (isPrimitive_stdAddChar N), card]
  simp only [sub_eq_zero, eq_comm, Nat.cast_ite, Nat.cast_zero]

omit [NeZero v] in
/-- The discrete Fourier transform of the constant function `c` is `N c` times the indicator
function of `0`. -/
theorem dft_const (c : E) :
    𝓕 (fun _ : ZMod N ↦ c) = fun k ↦ if k = 0 then (N : ℂ) • c else 0 := by
  ext k
  have h := congr_fun (dft_stdAddChar_mul (N := N) 0) k
  simp only [zero_mul, AddChar.map_zero_eq_one, dft_apply, smul_eq_mul, mul_one] at h
  rw [dft_apply, ← Finset.sum_smul, h]
  split_ifs <;> simp

section Parseval

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Parseval's identity** for the unnormalized discrete Fourier transform on `ZMod N`:
`∑ₖ ⟪𝓕 Φ k, 𝓕 Ψ k⟫ = N ∑ⱼ ⟪Φ j, Ψ j⟫`. For `H = ℂ`, where `⟪a, b⟫ = conj a * b`, this is
`∑ₖ conj (𝓕 Φ k) * 𝓕 Ψ k = N ∑ⱼ conj (Φ j) * Ψ j`. -/
theorem sum_inner_dft_dft (Φ Ψ : ZMod N → H) :
    ∑ k, ⟪𝓕 Φ k, 𝓕 Ψ k⟫_ℂ = N * ∑ j, ⟪Φ j, Ψ j⟫_ℂ := by
  -- expanding the left transform and summing over `k` first gives the double transform of `Φ`
  have h (j : ZMod N) :
      ⟪𝓕 (𝓕 Φ) (-j), Ψ j⟫_ℂ = ∑ k, stdAddChar (-(j * k)) * ⟪𝓕 Φ k, Ψ j⟫_ℂ := by
    simp [dft_apply (𝓕 Φ), sum_inner, inner_smul_left, ← AddChar.map_neg_eq_conj, mul_comm]
  simp_rw [dft_dft, neg_neg, inner_smul_left, Complex.conj_natCast] at h
  simp_rw [Finset.mul_sum, h, dft_apply Ψ, inner_sum, inner_smul_right]
  exact Finset.sum_comm

/-- **Parseval's identity** in norm form: `∑ₖ ‖𝓕 Φ k‖ ^ 2 = N ∑ⱼ ‖Φ j‖ ^ 2`. -/
theorem sum_norm_sq_dft (Φ : ZMod N → H) : ∑ k, ‖𝓕 Φ k‖ ^ 2 = N * ∑ j, ‖Φ j‖ ^ 2 := by
  have h := sum_inner_dft_dft Φ Φ
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
  exact_mod_cast h

end Parseval

section Convolution

open DiscreteConvolution

variable {E' F : Type*} [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F] [Module ℂ F]
  [TopologicalSpace F]

/-- **The cyclic convolution theorem.** The discrete Fourier transform of the convolution
`(Φ ⋆₊[L] Ψ) x = ∑ₐ L (Φ a) (Ψ (x - a))` on `ZMod N` through a `ℂ`-bilinear map `L` is
`k ↦ L (𝓕 Φ k) (𝓕 Ψ k)`. -/
@[simp]
theorem dft_addConvolution (L : E →ₗ[ℂ] E' →ₗ[ℂ] F) (Φ : ZMod N → E) (Ψ : ZMod N → E') :
    𝓕 (Φ ⋆₊[L] Ψ) = fun k ↦ L (𝓕 Φ k) (𝓕 Ψ k) := by
  ext k
  simp only [dft_apply, addConvolution_eq_tsum_sub, tsum_fintype, map_sum, LinearMap.map_smul₂,
    LinearMap.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  -- for fixed `y`, substitute `x = d + y` and split `e(-(d + y) k / N) = e(-d k / N) e(-y k / N)`
  refine Finset.sum_congr rfl fun y _ ↦
    (Fintype.sum_equiv (Equiv.addRight y) _ _ fun d ↦ ?_).symm
  rw [Equiv.coe_addRight, add_sub_cancel_right, add_mul, neg_add, AddChar.map_add_eq_mul, mul_smul,
    LinearMap.map_smul]

/-- **The cyclic convolution theorem** for functions with values in a `ℂ`-algebra, not necessarily
unital or associative: the discrete Fourier transform of `(Φ ⋆ᵣ₊ Ψ) x = ∑ₐ Φ a * Ψ (x - a)` on
`ZMod N` is the pointwise product `𝓕 Φ * 𝓕 Ψ`. -/
@[simp]
theorem dft_addRingConvolution {R : Type*} [NonUnitalNonAssocRing R] [Module ℂ R]
    [SMulCommClass ℂ R R] [IsScalarTower ℂ R R] [TopologicalSpace R] (Φ Ψ : ZMod N → R) :
    𝓕 (Φ ⋆ᵣ₊ Ψ) = 𝓕 Φ * 𝓕 Ψ := by
  have h : Φ ⋆ᵣ₊ Ψ = Φ ⋆₊[LinearMap.mul ℂ R] Ψ := by
    ext x
    simp only [addRingConvolution_eq_tsum_sub, addConvolution_eq_tsum_sub, LinearMap.mul_apply']
  ext k
  simp only [h, dft_addConvolution, LinearMap.mul_apply', Pi.mul_apply]

end Convolution

end ZMod

open scoped ZMod

/-- The normalized inverse Fourier coefficient of a primitive character at `k` is its Gauss
sum divided by the modulus, times the inverse character at `k`. -/
theorem DirichletCharacter.IsPrimitive.invDFT_apply {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (k : ZMod N) :
    𝓕⁻ (χ : ZMod N → ℂ) k = (gaussSum χ ZMod.stdAddChar / (N : ℂ)) * χ⁻¹ k := by
  rw [ZMod.invDFT_apply', hχ.fourierTransform_eq_inv_mul_gaussSum, neg_neg, smul_eq_mul]
  ring
