/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExponentialPolynomial.Split
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Positive split matrices under polynomial representations

If the powers of one matrix are polynomial expressions in the powers
of a positive split matrix, it has a positive real eigenbasis. The
argument uses the regular extension. For a positive exponential, the
generator and the dilation at time one have the same value.
-/

public section

open Matrix.GeneralLinearGroup (map_eq_toHomUnits_iff)

open Matrix Module

namespace TauCeti.ExponentialPolynomial

private def PositiveSamples (a : ℕ → ℝ) : Prop :=
  ∃ f : Point → ℂ, Regular f ∧ (∀ n : ℕ, f (generator ^ n) = (a n : ℂ)) ∧
    f (dilation 1) = f generator

namespace PositiveSamples

variable {a b : ℕ → ℝ}

private theorem const (c : ℝ) : PositiveSamples (fun _ ↦ c) :=
  ⟨_, Regular.const c, fun _ ↦ rfl, rfl⟩

private theorem add (ha : PositiveSamples a) (hb : PositiveSamples b) :
    PositiveSamples (fun n ↦ a n + b n) := by
  obtain ⟨f, hf, h, he⟩ := ha
  obtain ⟨g, hg, h', he'⟩ := hb
  exact ⟨_, hf.add hg, fun n ↦ by rw [h, h', Complex.ofReal_add], congrArg₂ (· + ·) he he'⟩

private theorem mul (ha : PositiveSamples a) (hb : PositiveSamples b) :
    PositiveSamples (fun n ↦ a n * b n) := by
  obtain ⟨f, hf, h, he⟩ := ha
  obtain ⟨g, hg, h', he'⟩ := hb
  exact ⟨_, hf.mul hg, fun n ↦ by rw [h, h', Complex.ofReal_mul], congrArg₂ (· * ·) he he'⟩

private theorem pow {r : ℝ} (hr : 0 < r) : PositiveSamples (fun n ↦ r ^ n) := by
  let z := Units.mk0 (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')
  refine ⟨_, Regular.atom z 1, fun n ↦ ?_, ?_⟩
  · rw [generator_pow_fst, Polynomial.eval_one, mul_one, Complex.ofReal_pow]
    simp only [z, Units.val_mk0]
  · simp [z, abs_of_pos hr]

private theorem sum {κ : Type*} (s : Finset κ) {a : κ → ℕ → ℝ}
    (ha : ∀ k, PositiveSamples (a k)) : PositiveSamples (fun n ↦ ∑ k ∈ s, a k n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (ha i).add ih

private theorem eval {κ : Type*} {a : ℕ → κ → ℝ}
    (h : ∀ i, PositiveSamples (fun n ↦ a n i)) (p : MvPolynomial κ ℝ) :
    PositiveSamples (fun n ↦ MvPolynomial.eval (a n) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using const r
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (h i)

private theorem matrix_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : GeneralLinearGroup ι ℝ} (b : Basis ι ℝ (ι → ℝ)) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (hb : ∀ i, s.val *ᵥ b i = d i • b i) (i j : ι) :
    PositiveSamples (fun n ↦ (s ^ n).val i j) := by
  have he (k : ι) (n : ℕ) : (s ^ n).val *ᵥ b k = d k ^ n • b k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul, ih,
        smul_smul, pow_succ']
  let v : ι → ℝ := Pi.single j 1
  have hv (n : ℕ) :
      (s ^ n).val i j = ∑ k, b.repr v k * (d k ^ n * b k i) := by
    have h := congrArg (fun y ↦ ((s ^ n).val *ᵥ y) i) (b.sum_repr v)
    simpa only [v, Matrix.mulVec_sum, Matrix.mulVec_smul, he, Matrix.mulVec_single_one,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using h.symm
  simp only [hv]
  exact sum _ fun k ↦ (const _).mul ((pow (hd k)).mul (const _))

end PositiveSamples

private theorem PositiveSamples.eq_dilation {f : Point → ℂ} (hf : Regular f)
    {a : ℕ → ℝ} (ha : PositiveSamples a) (he : ∀ n : ℕ, f (generator ^ n) = (a n : ℂ)) :
    f (dilation 1) = f generator := by
  obtain ⟨g, hg, h, hd⟩ := ha
  have heq := hf.eq_of_forall_generator_pow hg (fun n ↦ (he n).trans (h n).symm)
  rw [heq, hd, heq generator]

end TauCeti.ExponentialPolynomial

namespace TauCeti

open ExponentialPolynomial

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- If a matrix has a positive real eigenbasis, then any matrix whose
powers are polynomial expressions in its powers has such a basis. -/
theorem exists_basis_mulVec_eq_smul_of_polynomial_powers
    {s : GeneralLinearGroup ι ℝ} {t : GeneralLinearGroup κ ℝ}
    (b : Basis ι ℝ (ι → ℝ)) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hb : ∀ i, s.val *ᵥ b i = d i • b i)
    (hp : ∀ i j, ∃ p : MvPolynomial (ι × ι) ℝ, ∀ n : ℕ,
      (t ^ n).val i j = MvPolynomial.eval (Function.uncurry (s ^ n).val) p) :
    ∃ (b' : Basis κ ℝ (κ → ℝ)) (d' : κ → ℝ), (∀ i, 0 < d' i) ∧
      ∀ i, t.val *ᵥ b' i = d' i • b' i := by
  obtain ⟨F, hf, ht⟩ :=
    exists_isRegularMatrixFamily (t.isUnit.map Complex.ofRealHom.mapMatrix)
  obtain ⟨u, he⟩ := exists_real_path hf ht isRealPoint_dilation
    dilation_add (fun _ h ↦ h.continuous_dilation)
  have hu : u (Multiplicative.ofAdd 1) = t := by
    apply GeneralLinearGroup.map_injective (f := Complex.ofRealHom) Complex.ofReal_injective
    rw [(map_eq_toHomUnits_iff (M := Point) (F := F)).mpr (he 1),
      (map_eq_toHomUnits_iff (M := Point) (F := F)).mpr ht.symm]
    rw [Units.ext_iff, MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits]
    ext i j
    obtain ⟨p, hp'⟩ := hp i j
    have hs := PositiveSamples.eval (a := fun n ↦ Function.uncurry (s ^ n).val)
      (fun ij ↦ PositiveSamples.matrix_pow b hd hb ij.1 ij.2) p
    refine hs.eq_dilation ((isRegularMatrixFamily_iff.mp hf) i j) fun n ↦ ?_
    rw [map_generator_pow_apply ht, ← hp']
  obtain ⟨b', d', hd', hb'⟩ := exists_basis_of_dilation
    (h := fun t ↦ u (Multiplicative.ofAdd t)) hf he
    (fun s t ↦ by simp only [ofAdd_add, map_mul])
  exact ⟨b', d', hd', fun i ↦ by simpa [hu] using hb' 1 i⟩

end TauCeti
