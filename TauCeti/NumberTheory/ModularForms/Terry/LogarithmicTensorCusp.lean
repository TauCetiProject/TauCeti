/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Tensor products of logarithmic cusp blocks

This file follows `TauCetiRoadmap/VectorValuedModularFunctions/README.md`,
TauCetiRoadmap PR #4974.  The accepted source-file packet has SHA-256
`74215b68e69d4dc5ccc2172c43e18b66d65cb5f6020813b88fc2dcd95ec048db`.

The algebraic part of a logarithmic cusp expansion is controlled by a nilpotent
endomorphism.  On a tensor product the nilpotent part is the Kronecker sum

`N ⊗ 1 + 1 ⊗ K`.

The definitions below use Mathlib's native algebraic tensor product and its
native `LinearMap.rTensor` and `LinearMap.lTensor` operations.  In particular,
the nilpotence bound is obtained from the standard theorem for a sum of two
commuting nilpotents; it is not a matrix-coordinate reimplementation.
-/

public section

open scoped TensorProduct

namespace ModularForm
namespace LogarithmicTensorCusp

noncomputable section

variable {R V W U : Type*}
variable [CommSemiring R]
variable [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid U]
variable [Module R V] [Module R W] [Module R U]

/-- The nilpotent part of the exponent on `V ⊗ W`: `N ⊗ 1 + 1 ⊗ K`. -/
def tensorNilpotent (N : Module.End R V) (K : Module.End R W) :
    Module.End R (V ⊗[R] W) :=
  N.rTensor W + K.lTensor V

/-- The two summands in the tensor nilpotent commute. -/
theorem tensorNilpotent_commute (N : Module.End R V) (K : Module.End R W) :
    Commute (N.rTensor W) (K.lTensor V) := by
  calc
    N.rTensor W * K.lTensor V = TensorProduct.map N K :=
      LinearMap.rTensor_comp_lTensor V N K
    _ = K.lTensor V * N.rTensor W :=
      (LinearMap.lTensor_comp_rTensor V N K).symm

/-- The tensor nilpotent acts on a pure tensor by the expected Leibniz rule. -/
@[simp]
theorem tensorNilpotent_tmul (N : Module.End R V) (K : Module.End R W)
    (v : V) (w : W) :
    tensorNilpotent N K (v ⊗ₜ[R] w) = N v ⊗ₜ[R] w + v ⊗ₜ[R] K w := by
  simp [tensorNilpotent]

/-- A power of the tensor nilpotent on a pure tensor is the binomial
convolution of the powers of its two factors. -/
theorem tensorNilpotent_pow_tmul (N : Module.End R V) (K : Module.End R W)
    (d : ℕ) (v : V) (w : W) :
    (tensorNilpotent N K ^ d) (v ⊗ₜ[R] w) =
      ∑ p ∈ Finset.antidiagonal d,
        d.choose p.1 • ((N ^ p.1) v ⊗ₜ[R] (K ^ p.2) w) := by
  rw [tensorNilpotent, (tensorNilpotent_commute N K).add_pow']
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro p _hp
  simp only [LinearMap.smul_apply, LinearMap.rTensor_pow, LinearMap.lTensor_pow, mul_apply_eq_comp,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

/-- If `N ^ a = 0` and `K ^ b = 0`, then their tensor Kronecker sum vanishes
at exponent `a + b - 1`.  This statement also covers zero modules and
non-minimal valid bounds. -/
theorem tensorNilpotent_pow_add_sub_one_eq_zero
    (N : Module.End R V) (K : Module.End R W) {a b : ℕ}
    (hN : N ^ a = 0) (hK : K ^ b = 0) :
    tensorNilpotent N K ^ (a + b - 1) = 0 := by
  have hNr : (N.rTensor W) ^ a = 0 := by
    rw [LinearMap.rTensor_pow, hN, LinearMap.rTensor_zero]
  have hKl : (K.lTensor V) ^ b = 0 := by
    rw [LinearMap.lTensor_pow, hK, LinearMap.lTensor_zero]
  exact (tensorNilpotent_commute N K).add_pow_add_eq_zero_of_pow_eq_zero hNr hKl

/-- A larger exponent also kills the tensor nilpotent. -/
theorem tensorNilpotent_pow_eq_zero_of_add_le_succ
    (N : Module.End R V) (K : Module.End R W) {a b d : ℕ}
    (hN : N ^ a = 0) (hK : K ^ b = 0) (h : a + b ≤ d + 1) :
    tensorNilpotent N K ^ d = 0 := by
  have hNr : (N.rTensor W) ^ a = 0 := by
    rw [LinearMap.rTensor_pow, hN, LinearMap.rTensor_zero]
  have hKl : (K.lTensor V) ^ b = 0 := by
    rw [LinearMap.lTensor_pow, hK, LinearMap.lTensor_zero]
  exact (tensorNilpotent_commute N K).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
    hNr hKl h

section CuspExponent

variable {V₁ W₁ : Type*} [AddCommGroup V₁] [AddCommGroup W₁]
variable [Module ℂ V₁] [Module ℂ W₁]

/-- The scalar factor `exp(2πi r τ / w)` in a width-`w` logarithmic block. -/
def scalarCuspExponential (w : ℝ) (r τ : ℂ) : ℂ :=
  Complex.exp (((2 * Real.pi * Complex.I : ℂ) / w) * r * τ)

/-- The finite exponential polynomial of a nilpotent endomorphism.  When
`N ^ bound = 0`, this is the full exponential series of `z • N`. -/
def nilpotentExponential (bound : ℕ) (z : ℂ) (N : Module.End ℂ V₁) :
    Module.End ℂ V₁ :=
  ∑ j ∈ Finset.range bound, (z ^ j / j.factorial) • N ^ j

/-- The finite exponential is independent of the chosen valid nilpotence
bound.  In particular, enlarging a non-minimal bound does not change the
operator represented by the finite sum. -/
theorem nilpotentExponential_eq_of_pow_eq_zero
    (N : Module.End ℂ V₁) {a b : ℕ} (hNa : N ^ a = 0) (hNb : N ^ b = 0)
    (z : ℂ) : nilpotentExponential a z N = nilpotentExponential b z N := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hNb hNa (le_of_not_ge hab)).symm
  apply Finset.sum_subset (Finset.range_mono hab)
  intro n _hnb hna
  have han : a ≤ n := by
    simpa [Finset.mem_range] using hna
  rw [pow_eq_zero_of_le han hNa, smul_zero]

/-- The actual width-scaled exponential operator
`exp(2πi(rI+N)τ/w)`, with the nilpotent exponential written as its finite
polynomial at a supplied valid bound. -/
def cuspExponential (w : ℝ) (r : ℂ) (N : Module.End ℂ V₁)
    (bound : ℕ) (τ : ℂ) : Module.End ℂ V₁ :=
  scalarCuspExponential w r τ •
    nilpotentExponential bound (((2 * Real.pi * Complex.I : ℂ) / w) * τ) N

/-- The actual cusp exponential is independent of the supplied valid
nilpotence bound. -/
theorem cuspExponential_eq_of_pow_eq_zero
    (w : ℝ) (r τ : ℂ) (N : Module.End ℂ V₁) {a b : ℕ}
    (hNa : N ^ a = 0) (hNb : N ^ b = 0) :
    cuspExponential w r N a τ = cuspExponential w r N b τ := by
  rw [cuspExponential, cuspExponential,
    nilpotentExponential_eq_of_pow_eq_zero N hNa hNb]

private theorem choose_div_factorial (i j : ℕ) :
    ((i + j).choose i : ℂ) / (i + j).factorial =
      (1 / i.factorial : ℂ) * (1 / j.factorial : ℂ) := by
  field_simp
  have hnat : (i + j).choose i * i.factorial * j.factorial = (i + j).factorial := by
    simpa [add_comm, mul_comm, mul_left_comm, mul_assoc] using
      Nat.add_choose_mul_factorial_mul_factorial j i
  exact_mod_cast hnat

private theorem sum_antidiagonal_range_eq_sum_product
    {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → A) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hleft : ∀ i j, a ≤ i → f i j = 0)
    (hright : ∀ i j, b ≤ j → f i j = 0) :
    ∑ d ∈ Finset.range (a + b - 1), ∑ p ∈ Finset.antidiagonal d, f p.1 p.2 =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f i j := by
  classical
  rw [Finset.sum_sigma']
  let s := (Finset.range (a + b - 1)).sigma fun d ↦ Finset.antidiagonal d
  let t := (Finset.range a).product (Finset.range b)
  let s' := s.filter fun q ↦ q.2.1 < a ∧ q.2.2 < b
  calc
    ∑ q ∈ s, f q.2.1 q.2.2 = ∑ q ∈ s', f q.2.1 q.2.2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hqs hqs'
      have hpred : ¬(q.2.1 < a ∧ q.2.2 < b) := by
        intro hp
        exact hqs' (Finset.mem_filter.mpr ⟨hqs, hp⟩)
      by_cases hi : a ≤ q.2.1
      · exact hleft _ _ hi
      · apply hright
        by_contra hj
        apply hpred
        omega
    _ = ∑ p ∈ t, f p.1 p.2 := by
      apply Finset.sum_bij (fun q _ ↦ q.2)
      · intro q _hq
        simpa [t, Finset.mem_range] using (Finset.mem_filter.mp _hq).2
      · intro q₁ hq₁ q₂ hq₂ heq
        rcases q₁ with ⟨d₁, p₁⟩
        rcases q₂ with ⟨d₂, p₂⟩
        simp only at heq
        subst p₂
        have hd₁ : p₁.1 + p₁.2 = d₁ := by
          exact Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp
            (Finset.mem_filter.mp hq₁).1).2
        have hd₂ : p₁.1 + p₁.2 = d₂ := by
          exact Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp
            (Finset.mem_filter.mp hq₂).1).2
        cases hd₁.symm.trans hd₂
        rfl
      · intro p hp
        refine ⟨⟨p.1 + p.2, p⟩, ?_, rfl⟩
        have hp' := Finset.mem_product.mp hp
        have hi := Finset.mem_range.mp hp'.1
        have hj := Finset.mem_range.mp hp'.2
        simp only [s', Finset.mem_filter, s, Finset.mem_sigma,
          Finset.mem_range, Finset.mem_antidiagonal]
        constructor
        · constructor
          · have hab : a + b - 1 = (a - 1) + (b - 1) + 1 := by omega
            rw [hab]
            omega
          · trivial
        · exact ⟨Finset.mem_range.mp hp'.1, Finset.mem_range.mp hp'.2⟩
      · intro q _hq
        rfl
    _ = ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f i j := by
      simpa [t] using Finset.sum_product' (Finset.range a) (Finset.range b) f

/-- The finite exponential polynomial carries Kronecker sums to tensor
products.  The truncation at `a + b - 1` is exact for any valid positive
nilpotence bounds, not only minimal ones. -/
theorem nilpotentExponential_tensor
    (N : Module.End ℂ V₁) (K : Module.End ℂ W₁) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : N ^ a = 0) (hK : K ^ b = 0) (z : ℂ) :
    TensorProduct.map (nilpotentExponential a z N) (nilpotentExponential b z K) =
      nilpotentExponential (a + b - 1) z (tensorNilpotent N K) := by
  apply TensorProduct.ext'
  intro v w
  simp only [nilpotentExponential, TensorProduct.map_tmul, LinearMap.sum_apply,
    LinearMap.smul_apply, tensorNilpotent_pow_tmul]
  rw [TensorProduct.sum_tmul]
  simp_rw [TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
  let f : ℕ → ℕ → V₁ ⊗[ℂ] W₁ := fun i j ↦
    ((z ^ i / i.factorial) * (z ^ j / j.factorial)) •
      ((N ^ i) v ⊗ₜ[ℂ] (K ^ j) w)
  have hf := sum_antidiagonal_range_eq_sum_product f ha hb
    (fun i j hi ↦ by
      simp [f, pow_eq_zero_of_le hi hN])
    (fun i j hj ↦ by
      simp [f, pow_eq_zero_of_le hj hK])
  rw [← hf]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hpadd : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
  subst d
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  symm
  change ((z ^ (p.1 + p.2) / ↑(p.1 + p.2).factorial) *
      (↑((p.1 + p.2).choose p.1) : ℂ)) •
        ((N ^ p.1) v ⊗ₜ[ℂ] (K ^ p.2) w) = f p.1 p.2
  unfold f
  congr 1
  calc
    (z ^ (p.1 + p.2) / ↑(p.1 + p.2).factorial) *
        (↑((p.1 + p.2).choose p.1) : ℂ) =
        z ^ (p.1 + p.2) *
          ((↑((p.1 + p.2).choose p.1) : ℂ) / ↑(p.1 + p.2).factorial) := by ring
    _ = z ^ (p.1 + p.2) *
          ((1 / p.1.factorial : ℂ) * (1 / p.2.factorial : ℂ)) := by
      rw [choose_div_factorial]
    _ = (z ^ p.1 / p.1.factorial) * (z ^ p.2 / p.2.factorial) := by
      rw [pow_add]
      ring

/-- Scalar exponentials multiply when logarithmic shifts are added. -/
theorem scalarCuspExponential_add (w : ℝ) (r s τ : ℂ) :
    scalarCuspExponential w (r + s) τ =
      scalarCuspExponential w r τ * scalarCuspExponential w s τ := by
  rw [scalarCuspExponential, scalarCuspExponential, scalarCuspExponential,
    ← Complex.exp_add]
  congr 1
  ring

/-- Adding a scalar exponent is the same as scaling the input series before
applying the remaining scalar-plus-nilpotent exponential. -/
theorem cuspExponential_add_apply
    (w : ℝ) (r s τ : ℂ) (N : Module.End ℂ V₁) (a : ℕ) (v : V₁) :
    cuspExponential w (r + s) N a τ v =
      cuspExponential w r N a τ (scalarCuspExponential w s τ • v) := by
  rw [cuspExponential, cuspExponential, scalarCuspExponential_add]
  simp only [LinearMap.smul_apply, LinearMap.map_smul, smul_smul]

/-- The actual width-scaled cusp exponentials tensor to the exponential of
the summed scalar shift and Kronecker-sum nilpotent. -/
theorem cuspExponential_tensor
    (w : ℝ) (r s τ : ℂ) (N : Module.End ℂ V₁) (K : Module.End ℂ W₁)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : N ^ a = 0) (hK : K ^ b = 0) :
    TensorProduct.map (cuspExponential w r N a τ) (cuspExponential w s K b τ) =
      cuspExponential w (r + s) (tensorNilpotent N K) (a + b - 1) τ := by
  rw [cuspExponential, cuspExponential, cuspExponential,
    scalarCuspExponential_add]
  apply TensorProduct.ext'
  intro v wv
  simp only [TensorProduct.map_tmul, LinearMap.smul_apply,
    TensorProduct.smul_tmul_smul]
  rw [← LinearMap.congr_fun (nilpotentExponential_tensor N K ha hb hN hK
    (((2 * Real.pi * Complex.I : ℂ) / w) * τ)) (v ⊗ₜ[ℂ] wv)]
  rw [TensorProduct.map_tmul]

/-- The actual tensor exponent `(r+s)I + N⊗I + I⊗K`. -/
def tensorExponent (r s : ℂ) (N : Module.End ℂ V₁) (K : Module.End ℂ W₁) :
    Module.End ℂ (V₁ ⊗[ℂ] W₁) :=
  (r + s) • LinearMap.id + tensorNilpotent N K

@[simp]
theorem tensorExponent_tmul (r s : ℂ) (N : Module.End ℂ V₁) (K : Module.End ℂ W₁)
    (v : V₁) (w : W₁) :
    tensorExponent r s N K (v ⊗ₜ[ℂ] w) =
      (r + s) • (v ⊗ₜ[ℂ] w) + N v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] K w := by
  simp [tensorExponent, add_assoc]

end CuspExponent

section Sharpness

variable {𝕜 V₁ W₁ : Type*} [Field 𝕜] [CharZero 𝕜]
variable [AddCommGroup V₁] [AddCommGroup W₁] [Module 𝕜 V₁] [Module 𝕜 W₁]

/-- A pure tensor of two nonzero vectors over a semifield is nonzero.  This is
the only point in the sharpness argument where positive-dimensional factors
matter. -/
theorem tmul_ne_zero {v : V₁} {w : W₁} (hv : v ≠ 0) (hw : w ≠ 0) :
    v ⊗ₜ[𝕜] w ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one 𝕜 hv
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one 𝕜 hw
  let B : V₁ →ₗ[𝕜] W₁ →ₗ[𝕜] 𝕜 :=
    { toFun := fun x ↦ (f x) • g
      map_add' := fun x y ↦ by ext z; simp [add_mul]
      map_smul' := fun c x ↦ by ext z; simp [mul_assoc] }
  intro h
  have h' := congrArg (TensorProduct.lift B) h
  simp [B, hf, hg] at h'

/-- If the displayed powers of both factors are their last nonzero powers,
then the summed nilpotency bound is sharp. -/
theorem tensorNilpotent_pow_add_sub_two_ne_zero
    (N : Module.End 𝕜 V₁) (K : Module.End 𝕜 W₁) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : N ^ a = 0) (hK : K ^ b = 0)
    (hNtop : N ^ (a - 1) ≠ 0) (hKtop : K ^ (b - 1) ≠ 0) :
    tensorNilpotent N K ^ (a + b - 2) ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, (N ^ (a - 1)) v ≠ 0 := by
    by_contra! h
    apply hNtop
    ext x
    simpa using h x
  obtain ⟨w, hw⟩ : ∃ w, (K ^ (b - 1)) w ≠ 0 := by
    by_contra! h
    apply hKtop
    ext x
    simpa using h x
  intro hL
  have hab : a + b - 2 = (a - 1) + (b - 1) := by omega
  have happ := LinearMap.congr_fun hL (v ⊗ₜ[𝕜] w)
  rw [tensorNilpotent_pow_tmul] at happ
  rw [Finset.sum_eq_single (a - 1, b - 1)] at happ
  · have hchoose : ((a + b - 2).choose (a - 1) : 𝕜) ≠ 0 := by
      exact Nat.cast_ne_zero.2 (Nat.choose_ne_zero (by omega))
    have hterm : (a + b - 2).choose (a - 1) •
        ((N ^ (a - 1)) v ⊗ₜ[𝕜] (K ^ (b - 1)) w) ≠ 0 := by
      rw [← Nat.cast_smul_eq_nsmul 𝕜]
      exact smul_ne_zero hchoose (tmul_ne_zero hv hw)
    exact hterm happ
  · intro p hp hne
    have hpadd := Finset.mem_antidiagonal.mp hp
    by_cases hpa : a ≤ p.1
    · rw [pow_eq_zero_of_le hpa hN, LinearMap.zero_apply, TensorProduct.zero_tmul, smul_zero]
    · have hp1ne : p.1 ≠ a - 1 := by
        intro hp1
        have hp2 : p.2 = b - 1 := by omega
        exact hne (Prod.ext hp1 hp2)
      have hpb : b ≤ p.2 := by omega
      rw [pow_eq_zero_of_le hpb hK, LinearMap.zero_apply, TensorProduct.tmul_zero, smul_zero]
  · intro hnot
    exact (hnot (Finset.mem_antidiagonal.mpr hab.symm)).elim

end Sharpness

section NormalCauchyProduct

variable {E F T : Type*}
variable [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup T]
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ T]
variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace T]

/-- The Cauchy product for an actual continuous bilinear map.  Absolute
summability of the two input series supplies, rather than assumes, both the
summability and the value of the antidiagonal series. -/
theorem hasSum_antidiagonal_of_summable_norm
    (B : E →L[ℂ] F →L[ℂ] T) {f : ℕ → E} {g : ℕ → F}
    (hf : Summable (fun n ↦ ‖f n‖)) (hg : Summable (fun n ↦ ‖g n‖)) :
    HasSum (fun d ↦ ∑ p : Finset.antidiagonal d, B (f p.val.fst) (g p.val.snd))
      (B (∑' n, f n) (∑' n, g n)) := by
  have hmajorant : Summable (fun p : ℕ × ℕ ↦ ‖B‖ * (‖f p.1‖ * ‖g p.2‖)) :=
    (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left ‖B‖
  have hpair : Summable (fun p : ℕ × ℕ ↦ B (f p.1) (g p.2)) :=
    hmajorant.of_norm_bounded fun p ↦ by
      simpa [mul_assoc] using B.le_opNorm₂ (f p.1) (g p.2)
  have hinner : ∀ n, HasSum (fun m ↦ B (f n) (g m)) (B (f n) (∑' m, g m)) :=
    fun n ↦ hg.of_norm.hasSum.mapL (B (f n))
  have houter : HasSum (fun n ↦ B (f n) (∑' m, g m))
      (B (∑' n, f n) (∑' m, g m)) :=
    hf.of_norm.hasSum.mapL (B.flip (∑' m, g m))
  have hpairSum : HasSum (fun p : ℕ × ℕ ↦ B (f p.1) (g p.2))
      (B (∑' n, f n) (∑' n, g n)) := by
    have hgrouped := hpair.hasSum.prod_fiberwise hinner
    exact houter.unique hgrouped ▸ hpair.hasSum
  have hsigma : HasSum
      (fun p : Σ d : ℕ, Finset.antidiagonal d ↦
        B (f (p.snd : ℕ × ℕ).fst) (g (p.snd : ℕ × ℕ).snd))
      (B (∑' n, f n) (∑' n, g n)) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff).2 hpairSum
  simpa using
    hsigma.sigma (fun d ↦ hasSum_fintype (fun p : Finset.antidiagonal d ↦
      B (f p.val.fst) (g p.val.snd)))

/-- Normal convergence on `U`, expressed by a single summable uniform norm
majorant.  The represented function is the actual `tsum` of `term`. -/
structure NormallyConvergentOn {X E : Type*} [NormedAddCommGroup E]
    (U : Set X) (term : ℕ → X → E) where
  /-- A uniform scalar majorant for the terms. -/
  majorant : ℕ → ℝ
  majorant_nonneg : ∀ n, 0 ≤ majorant n
  summable_majorant : Summable majorant
  norm_le : ∀ n x, x ∈ U → ‖term n x‖ ≤ majorant n

/-- Normal convergence gives absolute summability at every point of the
specified cusp region. -/
theorem NormallyConvergentOn.summable_norm
    {X E : Type*} [NormedAddCommGroup E] {U : Set X} {term : ℕ → X → E}
    (h : NormallyConvergentOn U term) {x : X} (hx : x ∈ U) :
    Summable (fun n ↦ ‖term n x‖) :=
  h.summable_majorant.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ h.norm_le n x hx)

/-- Termwise equality transports normal convergence. -/
def NormallyConvergentOn.congr
    {X E : Type*} [NormedAddCommGroup E] {U : Set X} {f g : ℕ → X → E}
    (hf : NormallyConvergentOn U f) (hfg : ∀ n x, f n x = g n x) :
    NormallyConvergentOn U g where
  majorant := hf.majorant
  majorant_nonneg := hf.majorant_nonneg
  summable_majorant := hf.summable_majorant
  norm_le := fun n x hx ↦ by rw [← hfg]; exact hf.norm_le n x hx

/-- Multiplication by an actually bounded scalar function preserves normal
convergence, with the bound incorporated into the new majorant. -/
def NormallyConvergentOn.smul
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set X} {f : ℕ → X → E} (hf : NormallyConvergentOn U f)
    (c : X → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ x, x ∈ U → ‖c x‖ ≤ C) :
    NormallyConvergentOn U (fun n x ↦ c x • f n x) where
  majorant := fun n ↦ C * hf.majorant n
  majorant_nonneg := fun n ↦ mul_nonneg hC (hf.majorant_nonneg n)
  summable_majorant := hf.summable_majorant.mul_left C
  norm_le := by
    intro n x hx
    rw [norm_smul]
    exact mul_le_mul (hc x hx) (hf.norm_le n x hx) (norm_nonneg _) hC

/-- The antidiagonal Cauchy term of two vector series under a continuous
bilinear map. -/
def cauchyTerm {X : Type*} (B : E →L[ℂ] F →L[ℂ] T)
    (f : ℕ → X → E) (g : ℕ → X → F) (d : ℕ) (x : X) : T :=
  ∑ p : Finset.antidiagonal d, B (f p.val.fst x) (g p.val.snd x)

/-- The Weierstrass M-test data for a Cauchy product is derived from the two
input majorants and the bilinear operator norm. -/
def NormallyConvergentOn.cauchy
    {X : Type*} {U : Set X} {f : ℕ → X → E} {g : ℕ → X → F}
    (B : E →L[ℂ] F →L[ℂ] T)
    (hf : NormallyConvergentOn U f) (hg : NormallyConvergentOn U g) :
    NormallyConvergentOn U (cauchyTerm B f g) where
  majorant := fun d ↦ ‖B‖ *
    ∑ p ∈ Finset.antidiagonal d, hf.majorant p.1 * hg.majorant p.2
  majorant_nonneg := fun d ↦ mul_nonneg (norm_nonneg B) <|
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (hf.majorant_nonneg _) (hg.majorant_nonneg _)
  summable_majorant := by
    exact (summable_sum_mul_antidiagonal_of_summable_mul <|
      hf.summable_majorant.mul_of_nonneg hg.summable_majorant
        hf.majorant_nonneg hg.majorant_nonneg).mul_left ‖B‖
  norm_le := by
    intro d x hx
    calc
      ‖cauchyTerm B f g d x‖ ≤
          ∑ p : Finset.antidiagonal d, ‖B (f p.val.fst x) (g p.val.snd x)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ p : Finset.antidiagonal d,
          ‖B‖ * (hf.majorant p.val.fst * hg.majorant p.val.snd) := by
        gcongr with p _hp
        calc
          ‖B (f p.val.fst x) (g p.val.snd x)‖ ≤
              ‖B‖ * ‖f p.val.fst x‖ * ‖g p.val.snd x‖ := B.le_opNorm₂ _ _
          _ = ‖B‖ * (‖f p.val.fst x‖ * ‖g p.val.snd x‖) := mul_assoc _ _ _
          _ ≤ ‖B‖ * (hf.majorant p.val.fst * ‖g p.val.snd x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hf.norm_le _ _ hx) (norm_nonneg _)) (norm_nonneg B)
          _ ≤ ‖B‖ * (hf.majorant p.val.fst * hg.majorant p.val.snd) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hg.norm_le _ _ hx) (hf.majorant_nonneg _)) (norm_nonneg B)
      _ = ‖B‖ * ∑ p : Finset.antidiagonal d,
          hf.majorant p.val.fst * hg.majorant p.val.snd := by rw [Finset.mul_sum]
      _ = ‖B‖ * ∑ p ∈ Finset.antidiagonal d,
          hf.majorant p.1 * hg.majorant p.2 := by
        congr 1
        symm
        calc
          (∑ p ∈ Finset.antidiagonal d, hf.majorant p.1 * hg.majorant p.2) =
              ∑ p ∈ (Finset.antidiagonal d).attach,
                hf.majorant p.val.fst * hg.majorant p.val.snd :=
            (Finset.sum_attach _ _).symm
          _ = ∑ p : Finset.antidiagonal d,
                hf.majorant p.val.fst * hg.majorant p.val.snd := by
            rw [Finset.attach_eq_univ]

/-- The normally convergent Cauchy series sums to the bilinear image of the
two actual input sums. -/
theorem tsum_cauchyTerm
    {X : Type*} {U : Set X} {f : ℕ → X → E} {g : ℕ → X → F}
    (B : E →L[ℂ] F →L[ℂ] T)
    (hf : NormallyConvergentOn U f) (hg : NormallyConvergentOn U g)
    {x : X} (hx : x ∈ U) :
    (∑' d, cauchyTerm B f g d x) = B (∑' n, f n x) (∑' n, g n x) := by
  have hf' : Summable (fun n ↦ ‖f n x‖) :=
    hf.summable_majorant.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ hf.norm_le n x hx)
  have hg' : Summable (fun n ↦ ‖g n x‖) :=
    hg.summable_majorant.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ hg.norm_le n x hx)
  exact (hasSum_antidiagonal_of_summable_norm B
    hf' hg').tsum_eq

end NormalCauchyProduct

section LaurentConvolution

variable {A B : Type*}
variable [AddCommMonoid A] [AddCommMonoid B]
variable [Module R A] [Module R B]

/-- The finite coefficient convolution for Laurent families bounded below by
`lowerA` and `lowerB`.  The upper endpoint forces the second index to remain
above its lower cutoff. -/
def laurentConvolution (a : ℤ → A) (b : ℤ → B)
    (lowerA lowerB h : ℤ) : A ⊗[R] B :=
  ∑ n ∈ Finset.Icc lowerA (h - lowerB), a n ⊗ₜ[R] b (h - n)

/-- The convolution has the sum of the two lower cutoffs. -/
theorem laurentConvolution_eq_zero_of_lt (a : ℤ → A) (b : ℤ → B)
    {lowerA lowerB h : ℤ} (hh : h < lowerA + lowerB) :
    laurentConvolution (R := R) a b lowerA lowerB h = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  have hn' := Finset.mem_Icc.mp hn
  omega

/-- Normalizing the sum of two real parts shifts coefficient positions by the
integer carry `e`.  Thus position `h` uses precisely pairs satisfying
`n + m + e = h`. -/
def normalizedLaurentConvolution (a : ℤ → A) (b : ℤ → B)
    (lowerA lowerB e h : ℤ) : A ⊗[R] B :=
  laurentConvolution a b lowerA lowerB (h - e)

theorem normalizedLaurentConvolution_eq_sum (a : ℤ → A) (b : ℤ → B)
    (lowerA lowerB e h : ℤ) :
    normalizedLaurentConvolution (R := R) a b lowerA lowerB e h =
      ∑ n ∈ Finset.Icc lowerA (h - e - lowerB),
        a n ⊗ₜ[R] b (h - e - n) :=
  by rw [normalizedLaurentConvolution, laurentConvolution]

/-- After normalization, the lower cutoff is shifted upward by the carry. -/
theorem normalizedLaurentConvolution_eq_zero_of_lt
    (a : ℤ → A) (b : ℤ → B) {lowerA lowerB e h : ℤ}
    (hh : h < lowerA + lowerB + e) :
    normalizedLaurentConvolution (R := R) a b lowerA lowerB e h = 0 := by
  apply laurentConvolution_eq_zero_of_lt (R := R)
  omega

end LaurentConvolution

section ActualBlocks

variable {X : Type*}
variable {V₁ W₁ T₁ : Type*}
variable [NormedAddCommGroup V₁] [NormedAddCommGroup W₁] [NormedAddCommGroup T₁]
variable [NormedSpace ℂ V₁] [NormedSpace ℂ W₁] [NormedSpace ℂ T₁]

/-- The actual `n`th Laurent term, including its width-scaled cusp monomial. -/
def cuspLaurentTerm (w : ℝ) (τ : X → ℂ) (lower : ℤ) (a : ℤ → V₁)
    (n : ℕ) (x : X) : V₁ :=
  scalarCuspExponential w ((lower + n : ℤ) : ℂ) (τ x) • a (lower + n)

/-- A continuous realization of the algebraic tensor product in a complete
normed space.  The algebraic equivalence keeps the native tensor nilpotent,
while `tmul` supplies precisely the continuity needed for Cauchy products. -/
structure ContinuousTensorProduct
    (V W T : Type*) [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedAddCommGroup T] [NormedSpace ℂ V] [NormedSpace ℂ W] [NormedSpace ℂ T] where
  /-- The algebraic tensor product identified with the analytic realization. -/
  equiv : (V ⊗[ℂ] W) ≃ₗ[ℂ] T
  /-- The continuous bilinear realization of pure tensors. -/
  tmul : V →L[ℂ] (W →L[ℂ] T)
  tmul_apply : ∀ v w, tmul v w = equiv (v ⊗ₜ[ℂ] w)

/-- A finite, lower-bounded Laurent convolution indexed by antidiagonals. -/
def boundedLaurentConvolution (P : ContinuousTensorProduct V₁ W₁ T₁)
    (a : ℤ → V₁) (b : ℤ → W₁) (lowerA lowerB h : ℤ) : T₁ :=
  if _hlt : h < lowerA + lowerB then 0 else
    ∑ p : Finset.antidiagonal (h - (lowerA + lowerB)).toNat,
      P.tmul (a (lowerA + p.val.fst)) (b (lowerB + p.val.snd))

@[simp]
theorem boundedLaurentConvolution_add_nat
    (P : ContinuousTensorProduct V₁ W₁ T₁)
    (a : ℤ → V₁) (b : ℤ → W₁) (lowerA lowerB : ℤ) (d : ℕ) :
    boundedLaurentConvolution P a b lowerA lowerB (lowerA + lowerB + d) =
      ∑ p : Finset.antidiagonal d,
        P.tmul (a (lowerA + p.val.fst)) (b (lowerB + p.val.snd)) := by
  rw [boundedLaurentConvolution]
  split
  · omega
  · have heq : lowerA + lowerB + (d : ℤ) - (lowerA + lowerB) = (d : ℤ) := by omega
    rw [heq, Int.toNat_natCast]

theorem boundedLaurentConvolution_eq_zero_of_lt
    (P : ContinuousTensorProduct V₁ W₁ T₁)
    (a : ℤ → V₁) (b : ℤ → W₁) {lowerA lowerB h : ℤ}
    (hh : h < lowerA + lowerB) :
    boundedLaurentConvolution P a b lowerA lowerB h = 0 := by
  simp [boundedLaurentConvolution, hh]

/-- The Cauchy term of two actual cusp Laurent expansions is exactly the
corresponding Laurent term of their finite coefficient convolution. -/
theorem cauchyTerm_cuspLaurentTerm
    (P : ContinuousTensorProduct V₁ W₁ T₁) (w : ℝ) (τ : X → ℂ)
    (a : ℤ → V₁) (b : ℤ → W₁) (lowerA lowerB : ℤ)
    (d : ℕ) (x : X) :
    cauchyTerm P.tmul (cuspLaurentTerm w τ lowerA a)
        (cuspLaurentTerm w τ lowerB b) d x =
      cuspLaurentTerm w τ (lowerA + lowerB)
        (boundedLaurentConvolution P a b lowerA lowerB) d x := by
  rw [cuspLaurentTerm, boundedLaurentConvolution_add_nat, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _hp
  change P.tmul
      (scalarCuspExponential w ((lowerA + (p.val.fst : ℤ) : ℤ) : ℂ) (τ x) •
        a (lowerA + p.val.fst))
      (scalarCuspExponential w ((lowerB + (p.val.snd : ℤ) : ℤ) : ℂ) (τ x) •
        b (lowerB + p.val.snd)) = _
  calc
    _ = scalarCuspExponential w ((lowerA + (p.val.fst : ℤ) : ℤ) : ℂ) (τ x) •
        P.tmul (a (lowerA + p.val.fst))
          (scalarCuspExponential w ((lowerB + (p.val.snd : ℤ) : ℤ) : ℂ) (τ x) •
            b (lowerB + p.val.snd)) := P.tmul.map_smul₂ _ _ _
    _ = scalarCuspExponential w ((lowerA + (p.val.fst : ℤ) : ℤ) : ℂ) (τ x) •
        (scalarCuspExponential w ((lowerB + (p.val.snd : ℤ) : ℤ) : ℂ) (τ x) •
          P.tmul (a (lowerA + p.val.fst)) (b (lowerB + p.val.snd))) := by
      rw [(P.tmul (a (lowerA + p.val.fst))).map_smul]
    _ = (scalarCuspExponential w ((lowerA + (p.val.fst : ℤ) : ℤ) : ℂ) (τ x) *
          scalarCuspExponential w ((lowerB + (p.val.snd : ℤ) : ℤ) : ℂ) (τ x)) •
        P.tmul (a (lowerA + p.val.fst)) (b (lowerB + p.val.snd)) := by rw [smul_smul]
    _ = _ := by
      have hpadd : p.val.fst + p.val.snd = d := Finset.mem_antidiagonal.mp p.property
      have hpaddComplex : (p.val.fst : ℂ) + (p.val.snd : ℂ) = (d : ℂ) := by
        exact_mod_cast hpadd
      have hindices :
          ((lowerA + (p.val.fst : ℤ) : ℤ) : ℂ) +
              ((lowerB + (p.val.snd : ℤ) : ℤ) : ℂ) =
            ((lowerA + lowerB + (d : ℤ) : ℤ) : ℂ) := by
        push_cast
        rw [← hpaddComplex]
        ring
      rw [← scalarCuspExponential_add, P.tmul_apply]
      rw [hindices]

/-- The native tensor nilpotent transported to its continuous realization. -/
def ContinuousTensorProduct.nilpotent
    (P : ContinuousTensorProduct V₁ W₁ T₁)
    (N : Module.End ℂ V₁) (K : Module.End ℂ W₁) : Module.End ℂ T₁ :=
  P.equiv.conjRingEquiv (tensorNilpotent N K)

theorem ContinuousTensorProduct.nilpotent_pow_eq_zero
    (P : ContinuousTensorProduct V₁ W₁ T₁)
    (N : Module.End ℂ V₁) (K : Module.End ℂ W₁) {a b : ℕ}
    (hN : N ^ a = 0) (hK : K ^ b = 0) :
    P.nilpotent N K ^ (a + b - 1) = 0 := by
  change (P.equiv.conjRingEquiv (tensorNilpotent N K)) ^ (a + b - 1) = 0
  calc
    _ = P.equiv.conjRingEquiv (tensorNilpotent N K ^ (a + b - 1)) :=
      (map_pow P.equiv.conjRingEquiv (tensorNilpotent N K) _).symm
    _ = 0 := by rw [tensorNilpotent_pow_add_sub_one_eq_zero N K hN hK]; exact map_zero _

/-- Conjugating a nilpotent endomorphism commutes with its finite cusp
exponential, including evaluation on a transported vector. -/
theorem cuspExponential_conj_apply
    {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    [Module ℂ E₁] [Module ℂ E₂] (e : E₁ ≃ₗ[ℂ] E₂)
    (w : ℝ) (r τ : ℂ) (N : Module.End ℂ E₁) (bound : ℕ) (v : E₁) :
    cuspExponential w r (e.conjRingEquiv N) bound τ (e v) =
      e (cuspExponential w r N bound τ v) := by
  have hpow : ∀ j : ℕ, ((e.conjRingEquiv N) ^ j) (e v) = e ((N ^ j) v) := by
    intro j
    calc
      ((e.conjRingEquiv N) ^ j) (e v) =
          (e.conjRingEquiv (N ^ j)) (e v) := by
        exact congrArg (fun f : Module.End ℂ E₂ ↦ f (e v))
          (map_pow e.conjRingEquiv N j).symm
      _ = e ((N ^ j) v) := by
        change e.conj (N ^ j) (e v) = _
        simp
  simp only [cuspExponential, nilpotentExponential, LinearMap.smul_apply,
    LinearMap.sum_apply]
  rw [map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _hj
  let c : ℂ := (((2 * Real.pi * Complex.I : ℂ) / (w : ℂ) * τ) ^ j / (j.factorial : ℂ))
  change c • ((e.conjRingEquiv N) ^ j) (e v) = e (c • (N ^ j) v)
  calc
    _ = c • e ((N ^ j) v) := congrArg (c • ·) (hpow j)
    _ = e (c • (N ^ j) v) := (e.map_smul _ _).symm

/-- An actual supplied logarithmic cusp expansion.  Its Laurent series is
definitionally the `tsum` of the displayed cusp monomials, and normal
convergence is explicit M-test data on `U`. -/
structure LogarithmicBlock
    (X V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (U : Set X) (w : ℝ) (τ : X → ℂ) where
  /-- Scalar part of the logarithmic exponent. -/
  shift : ℂ
  /-- Nilpotent part of the logarithmic exponent. -/
  nilpotent : Module.End ℂ V
  /-- Positive truncation bound for the nilpotent exponential. -/
  bound : ℕ
  bound_pos : 1 ≤ bound
  nilpotent_pow : nilpotent ^ bound = 0
  /-- Lower cutoff of the Laurent coefficient family. -/
  lower : ℤ
  /-- Laurent coefficients of the supplied expansion. -/
  coeff : ℤ → V
  /-- Value of the supplied logarithmic block. -/
  value : X → V
  coeff_eq_zero_of_lt : ∀ {n}, n < lower → coeff n = 0
  /-- Uniform summable-majorant data on the chosen cusp region. -/
  normal : NormallyConvergentOn U (cuspLaurentTerm w τ lower coeff)
  value_eq : ∀ x, x ∈ U → value x =
    cuspExponential w shift nilpotent bound (τ x)
      (∑' n, cuspLaurentTerm w τ lower coeff n x)

/-- Construct the actual tensor block.  Its convergence and its represented
sum are consequences of the native continuous Cauchy-product theorem. -/
def LogarithmicBlock.tensor
    [CompleteSpace V₁] [CompleteSpace W₁] [CompleteSpace T₁]
    {U : Set X} {w : ℝ} {τ : X → ℂ}
    (P : ContinuousTensorProduct V₁ W₁ T₁)
    (F : LogarithmicBlock X V₁ U w τ) (G : LogarithmicBlock X W₁ U w τ) :
    LogarithmicBlock X T₁ U w τ where
  shift := F.shift + G.shift
  nilpotent := P.nilpotent F.nilpotent G.nilpotent
  bound := F.bound + G.bound - 1
  bound_pos := by have := Nat.add_le_add F.bound_pos G.bound_pos; omega
  nilpotent_pow := P.nilpotent_pow_eq_zero F.nilpotent G.nilpotent
    F.nilpotent_pow G.nilpotent_pow
  lower := F.lower + G.lower
  coeff := boundedLaurentConvolution P F.coeff G.coeff F.lower G.lower
  value := fun x ↦ P.tmul (F.value x) (G.value x)
  coeff_eq_zero_of_lt := fun hn ↦ boundedLaurentConvolution_eq_zero_of_lt P _ _ hn
  normal := (F.normal.cauchy P.tmul G.normal).congr fun n x ↦
    cauchyTerm_cuspLaurentTerm P w τ F.coeff G.coeff F.lower G.lower n x
  value_eq := by
    intro x hx
    rw [F.value_eq x hx, G.value_eq x hx, P.tmul_apply,
      ← TensorProduct.map_tmul,
      cuspExponential_tensor w F.shift G.shift (τ x) F.nilpotent G.nilpotent
        F.bound_pos G.bound_pos F.nilpotent_pow G.nilpotent_pow,
      ← cuspExponential_conj_apply P.equiv]
    congr 1
    symm
    calc
      (∑' n, cuspLaurentTerm w τ (F.lower + G.lower)
          (boundedLaurentConvolution P F.coeff G.coeff F.lower G.lower) n x) =
          ∑' n, cauchyTerm P.tmul (cuspLaurentTerm w τ F.lower F.coeff)
            (cuspLaurentTerm w τ G.lower G.coeff) n x := by
        apply tsum_congr
        intro n
        exact (cauchyTerm_cuspLaurentTerm P w τ F.coeff G.coeff
          F.lower G.lower n x).symm
      _ = P.tmul
          (∑' n, cuspLaurentTerm w τ F.lower F.coeff n x)
          (∑' n, cuspLaurentTerm w τ G.lower G.coeff n x) :=
        tsum_cauchyTerm P.tmul F.normal G.normal hx
      _ = P.equiv ((∑' n, cuspLaurentTerm w τ F.lower F.coeff n x) ⊗ₜ[ℂ]
          (∑' n, cuspLaurentTerm w τ G.lower G.coeff n x)) :=
        P.tmul_apply _ _

@[simp] theorem LogarithmicBlock.tensor_shift
    [CompleteSpace V₁] [CompleteSpace W₁] [CompleteSpace T₁]
    {U : Set X} {w : ℝ} {τ : X → ℂ}
    (P : ContinuousTensorProduct V₁ W₁ T₁)
    (F : LogarithmicBlock X V₁ U w τ) (G : LogarithmicBlock X W₁ U w τ) :
    (F.tensor P G).shift = F.shift + G.shift := by simp [LogarithmicBlock.tensor]

@[simp] theorem LogarithmicBlock.tensor_nilpotent
    [CompleteSpace V₁] [CompleteSpace W₁] [CompleteSpace T₁]
    {U : Set X} {w : ℝ} {τ : X → ℂ}
    (P : ContinuousTensorProduct V₁ W₁ T₁)
    (F : LogarithmicBlock X V₁ U w τ) (G : LogarithmicBlock X W₁ U w τ) :
    (F.tensor P G).nilpotent = P.nilpotent F.nilpotent G.nilpotent := by
  simp [LogarithmicBlock.tensor]

/-- Integer carry in the normalization of the sum of two logarithmic shifts. -/
def integerCarry (r s : ℂ) : ℤ :=
  ⌊(r + s).re⌋

/-- The normalized complex shift after removing its integer carry. -/
def normalizedShift (r s : ℂ) : ℂ :=
  r + s - (integerCarry r s : ℂ)

theorem shift_eq_normalizedShift_add_carry (r s : ℂ) :
    r + s = normalizedShift r s + (integerCarry r s : ℂ) := by
  simp [normalizedShift]

/-- The normalized real part is nonnegative, without any prior range
assumption on the two shifts. -/
theorem normalizedShift_re_nonneg (r s : ℂ) :
    0 ≤ (normalizedShift r s).re := by
  change 0 ≤ (r + s).re - (⌊(r + s).re⌋ : ℝ)
  rw [Int.self_sub_floor]
  exact Int.fract_nonneg _

/-- The normalized real part is strictly below one, without any prior range
assumption on the two shifts. -/
theorem normalizedShift_re_lt_one (r s : ℂ) :
    (normalizedShift r s).re < 1 := by
  change (r + s).re - (⌊(r + s).re⌋ : ℝ) < 1
  rw [Int.self_sub_floor]
  exact Int.fract_lt_one _

/-- For individually normalized shifts, the normalization carry is exactly
zero or one. -/
theorem integerCarry_eq_zero_or_one (r s : ℂ)
    (hr0 : 0 ≤ r.re) (hr1 : r.re < 1) (hs0 : 0 ≤ s.re) (hs1 : s.re < 1) :
    integerCarry r s = 0 ∨ integerCarry r s = 1 := by
  have h0 : (0 : ℝ) ≤ (r + s).re := by
    change 0 ≤ r.re + s.re
    linarith
  have h2 : (r + s).re < (2 : ℝ) := by
    change r.re + s.re < 2
    linarith
  by_cases h1 : (r + s).re < 1
  · left
    rw [integerCarry, Int.floor_eq_iff]
    norm_num
    exact ⟨h0, h1⟩
  · right
    rw [integerCarry, Int.floor_eq_iff]
    norm_num
    exact ⟨le_of_not_gt h1, h2⟩

/-- On a positive-width cusp region, every nonnegative integral cusp monomial
has norm at most one. -/
theorem norm_scalarCuspExponential_int_le_one
    {w : ℝ} (hw : 0 < w) (e : ℤ) (he : 0 ≤ e) (τ : ℂ) (hτ : 0 ≤ τ.im) :
    ‖scalarCuspExponential w (e : ℂ) τ‖ ≤ 1 := by
  rw [scalarCuspExponential, Complex.norm_exp, Real.exp_le_one_iff]
  have heR : 0 ≤ (e : ℝ) := by exact_mod_cast he
  calc
    ((((2 * Real.pi * Complex.I : ℂ) / (w : ℂ)) * (e : ℂ) * τ).re) =
        -(2 * Real.pi / w) * (e : ℝ) * τ.im := by
      norm_num [Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re,
        Complex.div_ofReal_im]
    _ ≤ 0 := by
      have hc : 0 ≤ 2 * Real.pi / w :=
        div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hw.le
      nlinarith [mul_nonneg (mul_nonneg hc heR) hτ]

/-- Exact normalized coefficient formula: index `h` contains precisely the
pairs satisfying `n + m + e = h`. -/
def normalizedTensorCoefficient
    (a : ℤ → V₁) (b : ℤ → W₁) (lowerA lowerB : ℤ) (r s : ℂ) (h : ℤ) :
    V₁ ⊗[ℂ] W₁ :=
  normalizedLaurentConvolution a b lowerA lowerB (integerCarry r s) h

theorem normalizedTensorCoefficient_eq_sum
    (a : ℤ → V₁) (b : ℤ → W₁) (lowerA lowerB : ℤ) (r s : ℂ) (h : ℤ) :
    normalizedTensorCoefficient a b lowerA lowerB r s h =
      ∑ n ∈ Finset.Icc lowerA (h - integerCarry r s - lowerB),
        a n ⊗ₜ[ℂ] b (h - integerCarry r s - n) :=
  normalizedLaurentConvolution_eq_sum _ _ _ _ _ _

theorem normalizedTensorCoefficient_eq_zero_of_lt
    (a : ℤ → V₁) (b : ℤ → W₁) {lowerA lowerB h : ℤ} (r s : ℂ)
    (hh : h < lowerA + lowerB + integerCarry r s) :
    normalizedTensorCoefficient a b lowerA lowerB r s h = 0 :=
  normalizedLaurentConvolution_eq_zero_of_lt _ _ hh

/-- Coefficients of the realized tensor series after translating by the
integer carry. -/
def normalizedBoundedLaurentConvolution
    (P : ContinuousTensorProduct V₁ W₁ T₁)
    (a : ℤ → V₁) (b : ℤ → W₁) (lowerA lowerB : ℤ)
    (r s : ℂ) (h : ℤ) : T₁ :=
  boundedLaurentConvolution P a b lowerA lowerB (h - integerCarry r s)

@[simp]
theorem normalizedBoundedLaurentConvolution_add_nat
    (P : ContinuousTensorProduct V₁ W₁ T₁)
    (a : ℤ → V₁) (b : ℤ → W₁) (lowerA lowerB : ℤ)
    (r s : ℂ) (d : ℕ) :
    normalizedBoundedLaurentConvolution P a b lowerA lowerB r s
        (lowerA + lowerB + integerCarry r s + d) =
      ∑ p : Finset.antidiagonal d,
        P.tmul (a (lowerA + p.val.fst)) (b (lowerB + p.val.snd)) := by
  rw [normalizedBoundedLaurentConvolution]
  rw [show lowerA + lowerB + integerCarry r s + (d : ℤ) - integerCarry r s =
    lowerA + lowerB + (d : ℤ) by omega]
  exact boundedLaurentConvolution_add_nat P a b lowerA lowerB d

theorem normalizedBoundedLaurentConvolution_eq_zero_of_lt
    (P : ContinuousTensorProduct V₁ W₁ T₁)
    (a : ℤ → V₁) (b : ℤ → W₁) {lowerA lowerB h : ℤ}
    (r s : ℂ) (hh : h < lowerA + lowerB + integerCarry r s) :
    normalizedBoundedLaurentConvolution P a b lowerA lowerB r s h = 0 := by
  apply boundedLaurentConvolution_eq_zero_of_lt
  omega

/-- Termwise carry identity for the actual cusp Laurent series. -/
theorem cuspLaurentTerm_normalizedBounded
    (P : ContinuousTensorProduct V₁ W₁ T₁)
    (w : ℝ) (τ : X → ℂ) (a : ℤ → V₁) (b : ℤ → W₁)
    (lowerA lowerB : ℤ) (r s : ℂ) (d : ℕ) (x : X) :
    cuspLaurentTerm w τ (lowerA + lowerB + integerCarry r s)
        (normalizedBoundedLaurentConvolution P a b lowerA lowerB r s) d x =
      scalarCuspExponential w (integerCarry r s : ℂ) (τ x) •
        cuspLaurentTerm w τ (lowerA + lowerB)
          (boundedLaurentConvolution P a b lowerA lowerB) d x := by
  rw [cuspLaurentTerm, cuspLaurentTerm,
    normalizedBoundedLaurentConvolution_add_nat,
    boundedLaurentConvolution_add_nat, smul_smul, ← scalarCuspExponential_add]
  congr 2
  norm_num
  ring

/-- The carry-normalized tensor block.  Normal convergence is proved from
the input majorants and an actual uniform bound for the cusp monomial on the
chosen region; no closure predicate is assumed. -/
def LogarithmicBlock.normalizedTensor
    [CompleteSpace V₁] [CompleteSpace W₁] [CompleteSpace T₁]
    {U : Set X} {w : ℝ} {τ : X → ℂ}
    (P : ContinuousTensorProduct V₁ W₁ T₁)
    (F : LogarithmicBlock X V₁ U w τ) (G : LogarithmicBlock X W₁ U w τ)
    (hw : 0 < w)
    (hsum : 0 ≤ (F.shift + G.shift).re)
    (hτ : ∀ x, x ∈ U → 0 ≤ (τ x).im) :
    LogarithmicBlock X T₁ U w τ := by
  let H := F.tensor P G
  let e := integerCarry F.shift G.shift
  refine
    { shift := normalizedShift F.shift G.shift
      nilpotent := H.nilpotent
      bound := H.bound
      bound_pos := H.bound_pos
      nilpotent_pow := H.nilpotent_pow
      lower := H.lower + e
      coeff := normalizedBoundedLaurentConvolution P F.coeff G.coeff
        F.lower G.lower F.shift G.shift
      value := H.value
      coeff_eq_zero_of_lt := ?_
      normal := ?_
      value_eq := ?_ }
  · intro n hn
    apply normalizedBoundedLaurentConvolution_eq_zero_of_lt
    simpa [H, e, LogarithmicBlock.tensor] using hn
  · have hscaled := H.normal.smul
        (fun x ↦ scalarCuspExponential w (e : ℂ) (τ x)) 1 (by positivity) (by
          intro x hx
          apply norm_scalarCuspExponential_int_le_one hw e
          · simpa [e, integerCarry] using Int.floor_nonneg.2 hsum
          · exact hτ x hx)
    refine hscaled.congr ?_
    intro n x
    simpa [H, e, LogarithmicBlock.tensor] using
      (cuspLaurentTerm_normalizedBounded P w τ F.coeff G.coeff
        F.lower G.lower F.shift G.shift n x).symm
  · intro x hx
    rw [H.value_eq x hx]
    rw [show H.shift = F.shift + G.shift by rfl,
      shift_eq_normalizedShift_add_carry, cuspExponential_add_apply]
    congr 1
    symm
    have hsummable : Summable
        (fun n ↦ cuspLaurentTerm w τ H.lower H.coeff n x) :=
      (H.normal.summable_norm hx).of_norm
    calc
      (∑' n, cuspLaurentTerm w τ (H.lower + e)
          (normalizedBoundedLaurentConvolution P F.coeff G.coeff
            F.lower G.lower F.shift G.shift) n x) =
          ∑' n, scalarCuspExponential w (e : ℂ) (τ x) •
            cuspLaurentTerm w τ H.lower H.coeff n x := by
        apply tsum_congr
        intro n
        simpa [H, e, LogarithmicBlock.tensor] using
          cuspLaurentTerm_normalizedBounded P w τ F.coeff G.coeff
            F.lower G.lower F.shift G.shift n x
      _ = scalarCuspExponential w (e : ℂ) (τ x) •
          ∑' n, cuspLaurentTerm w τ H.lower H.coeff n x :=
        hsummable.tsum_const_smul _

/-- On a zero tensor carrier no positive minimal nilpotency index is asserted;
the tensor nilpotent is simply the unique endomorphism. -/
theorem tensorNilpotent_eq_zero_of_subsingleton
    [Subsingleton (V₁ ⊗[ℂ] W₁)] (N : Module.End ℂ V₁) (K : Module.End ℂ W₁) :
    tensorNilpotent N K = 0 :=
  Subsingleton.elim _ _

end ActualBlocks

section Functoriality

variable {G X : Type*}

/-- Pointwise tensor product of two vector-valued functions. -/
def tensorFunction (F : X → V) (H : X → W) (x : X) : V ⊗[R] W :=
  F x ⊗ₜ[R] H x

/-- Two supplied transformation laws tensor to the native tensor-product
representation law.  No intertwining law is assumed for either factor. -/
theorem tensorFunction_transform
    (F : X → V) (H : X → W) (act : G → X → X)
    (ρ : G → Module.End R V) (σ : G → Module.End R W)
    (jF jH : G → X → R)
    (hF : ∀ g x, F (act g x) = jF g x • ρ g (F x))
    (hH : ∀ g x, H (act g x) = jH g x • σ g (H x))
    (g : G) (x : X) :
    tensorFunction F H (act g x) =
      (jF g x * jH g x) • TensorProduct.map (ρ g) (σ g) (tensorFunction F H x) := by
  rw [tensorFunction, hF, hH, tensorFunction, TensorProduct.map_tmul]
  exact TensorProduct.smul_tmul_smul _ _ _ _

/-- For a nonvanishing common automorphy factor, arbitrary integer weights add
under tensor product. -/
theorem tensorFunction_transform_weight
    [Module ℂ V] [Module ℂ W]
    (F : X → V) (H : X → W) (act : G → X → X)
    (ρ : G → Module.End ℂ V) (σ : G → Module.End ℂ W)
    (j : G → X → ℂ) (k l : ℤ) (hj : ∀ g x, j g x ≠ 0)
    (hF : ∀ g x, F (act g x) = (j g x) ^ k • ρ g (F x))
    (hH : ∀ g x, H (act g x) = (j g x) ^ l • σ g (H x))
    (g : G) (x : X) :
    tensorFunction (R := ℂ) F H (act g x) =
      (j g x) ^ (k + l) •
        TensorProduct.map (ρ g) (σ g) (tensorFunction (R := ℂ) F H x) := by
  simpa [zpow_add₀ (hj g x)] using
    tensorFunction_transform (R := ℂ) F H act ρ σ
      (fun g x ↦ (j g x) ^ k) (fun g x ↦ (j g x) ^ l) hF hH g x

/-- Actual normally convergent logarithmic expansions supplied at every cusp
tensor to actual normally convergent expansions at every cusp.  Thus the
all-cusp conclusion is constructed from the expansion data rather than from an
abstract tensor-stability premise. -/
def logarithmicBlockTensorAllCusps
    {Cusp X V W T : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup T]
    [NormedSpace ℂ V] [NormedSpace ℂ W] [NormedSpace ℂ T]
    [CompleteSpace V] [CompleteSpace W] [CompleteSpace T]
    (U : Cusp → Set X) (w : Cusp → ℝ) (τ : Cusp → X → ℂ)
    (P : ContinuousTensorProduct V W T)
    (F : ∀ c, LogarithmicBlock X V (U c) (w c) (τ c))
    (H : ∀ c, LogarithmicBlock X W (U c) (w c) (τ c)) :
    ∀ c, LogarithmicBlock X T (U c) (w c) (τ c) :=
  fun c ↦ (F c).tensor P (H c)

/-- The tensor nilpotent is transported to the reversed tensor product by the
native tensor flip. -/
theorem comm_comp_tensorNilpotent
    (N : Module.End R V) (K : Module.End R W) :
    (TensorProduct.comm R V W).toLinearMap.comp (tensorNilpotent N K) =
      (tensorNilpotent K N).comp (TensorProduct.comm R V W).toLinearMap := by
  apply TensorProduct.ext'
  intro v w
  simpa [tensorNilpotent, LinearMap.comp_apply] using
    (add_comm (w ⊗ₜ[R] N v) (K w ⊗ₜ[R] v))

/-- Associativity transport on pure logarithmic tensors is exactly the native
tensor associator. -/
@[simp]
theorem assoc_tmul_tmul (v : V) (w : W) (u : U) :
    TensorProduct.assoc R V W U ((v ⊗ₜ[R] w) ⊗ₜ[R] u) =
      v ⊗ₜ[R] (w ⊗ₜ[R] u) :=
  rfl

end Functoriality

end

end LogarithmicTensorCusp
end ModularForm

end
