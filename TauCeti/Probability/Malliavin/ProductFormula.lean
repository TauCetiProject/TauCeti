/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Contraction
public import TauCeti.Probability.Malliavin.MultipleIntegral
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.Data.Nat.Choose.Central

/-!
# The product formula for multiple Wiener–Itô integrals

Let `W` be an isonormal Gaussian process indexed by `L²(T, μ)`, for a σ-finite measure `μ`, and let
`I_q` be the multiple Wiener–Itô integral of order `q`. For symmetric kernels `f` of order `p` and
`g` of order `q`, almost surely

`I_p(f) I_q(g) = ∑_{r ≤ min p q} r! (p choose r) (q choose r) I_{p+q-2r}(f ⊗ᵣ g)`,

where `f ⊗ᵣ g = TauCeti.contraction μ r f g` is the contraction of `r` variables. The case
`q = 1` is `I_p(f) I_1(g) = I_{p+1}(f ⊗ g) + p I_{p-1}(f ⊗₁ g)`, where the contraction `f ⊗ g` of no
variables is the tensor product.

Both sides are continuous bilinear maps from the kernels to `L¹(P)`, so it is enough to compare them
on tensor powers `f = h^{⊗p}` and `g = k^{⊗q}`. There the left side is a product of two Wick powers.
The multiple integral of a kernel depends only on the inner products of the kernel with tensor
powers, and `⟪h^{⊗p} ⊗ᵣ k^{⊗q}, l^{⊗(p+q-2r)}⟫ = ⟪h, k⟫^r ⟪h, l⟫^{p-r} ⟪k, l⟫^{q-r}`. So the
integrals on the right side are, up to constant factors, coefficients of the polynomials
`s ↦ :W(s h + k)ⁿ:`, and the formula follows by comparing coefficients in the polynomial identity
`TauCeti.sum_choose_mul_eval_hermiteHeat_mul`.

## Main results

* `TauCeti.IsMultipleWienerIntegral.mul_ae_eq`: the product formula.
* `TauCeti.IsMultipleWienerIntegral.mul_one_ae_eq`: its case `q = 1`.
* `TauCeti.inner_contraction_kernelTensorPow`: the inner products of a contraction of two tensor
  powers with tensor powers.
* `TauCeti.IsMultipleWienerIntegral.apply_eq_of_inner_eq`: two kernels with the same inner products
  with all tensor powers have the same multiple integral.
* `TauCeti.symmetricKernels_one`: every kernel of order `1` is symmetric.
* `TauCeti.eq_of_forall_kernelTensorPow`: continuous bilinear maps that agree on tensor powers agree
  on symmetric kernels.
* `TauCeti.IsIsonormal.memLp_wickPower_mul`: products of two Wick powers have finite moments of
  every order.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, Propositions
  1.1.2 and 1.1.3, pp. 11–12. The proof here compares coefficients instead of using induction on
  `q`.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Theorem 2.7.10, p. 41.
-/

public section

open Finset MeasureTheory Polynomial
open scoped ENNReal RealInnerProductSpace Nat

namespace TauCeti

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

/-- **Contraction of tensor powers.** For `r ≤ min p q`, the inner product of the contraction
`h^{⊗p} ⊗ᵣ k^{⊗q}` with the tensor power `l^{⊗(p+q-2r)}` is
`⟪h, k⟫^r ⟪h, l⟫^{p-r} ⟪k, l⟫^{q-r}`. -/
theorem inner_contraction_kernelTensorPow [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (h k l : Lp ℝ 2 μ) :
    ⟪contraction μ r (kernelTensorPow μ h p) (kernelTensorPow μ k q),
      kernelTensorPow μ l (p + q - 2 * r)⟫ =
        ⟪h, k⟫ ^ r * (⟪h, l⟫ ^ (p - r) * ⟪k, l⟫ ^ (q - r)) := by
  have hN : p + q - 2 * r = (p - r) + (q - r) := by omega
  have e := measurePreserving_append_kernelMeasure μ hN
  -- A product along a concatenated tuple splits into two products.
  have hprod {m n N : ℕ} (hN : N = m + n) (a : T → ℝ) (s : Fin m → T) (t : Fin n → T) :
      ∏ i, a ((Fin.append s t ∘ Fin.cast hN) i) = (∏ i, a (s i)) * ∏ i, a (t i) := by
    simp only [Function.comp_apply]
    rw [Fin.prod_congr' (fun i ↦ a (Fin.append s t i)) hN, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  -- An integral of a product of coordinate functions is a power of an inner product.
  have hint (n : ℕ) (a b : Lp ℝ 2 μ) :
      ∫ t, (∏ i, a (t i)) * ∏ i, b (t i) ∂kernelMeasure μ n = ⟪a, b⟫ ^ n := by
    rw [← inner_kernelTensorPow, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_kernelTensorPow μ a n, coeFn_kernelTensorPow μ b n] with t h₁ h₂
    simp [h₁, h₂, mul_comm]
  have hae := (coeFn_contraction_of_ae_eq hr (coeFn_kernelTensorPow μ h p)
    (coeFn_kernelTensorPow μ k q)).mul (coeFn_kernelTensorPow μ l (p + q - 2 * r))
  rw [L2.inner_def]
  calc ∫ x, ⟪contraction μ r (kernelTensorPow μ h p) (kernelTensorPow μ k q) x,
        kernelTensorPow μ l (p + q - 2 * r) x⟫ ∂kernelMeasure μ (p + q - 2 * r)
      = ∫ x, (∫ u, (∏ i, h (contractionArgLeft p q r x u i)) *
          (∏ i, k (contractionArgRight p q r x u i)) ∂kernelMeasure μ r) * ∏ i, l (x i)
          ∂kernelMeasure μ (p + q - 2 * r) := by
        refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
        simpa [mul_comm] using hx
    _ = ∫ z, ⟪h, k⟫ ^ r * (((∏ i, h (z.1 i)) * ∏ i, l (z.1 i)) *
          ((∏ i, k (z.2 i)) * ∏ i, l (z.2 i)))
          ∂(kernelMeasure μ (p - r)).prod (kernelMeasure μ (q - r)) := by
        rw [← e.map_eq, integral_map e.aemeasurable]
        · refine integral_congr_ae (.of_forall fun z ↦ ?_)
          simp only [contractionArgLeft_append hr, contractionArgRight_append hr,
            hprod, ← hint r h k, ← integral_mul_const]
          refine integral_congr_ae (.of_forall fun u ↦ ?_)
          ring
        · rw [e.map_eq]
          exact ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)).congr hae
    _ = ⟪h, k⟫ ^ r * (⟪h, l⟫ ^ (p - r) * ⟪k, l⟫ ^ (q - r)) := by
        rw [integral_const_mul]
        exact congrArg _ ((integral_prod_mul
          (fun s : Fin (p - r) → T ↦ (∏ i, h (s i)) * ∏ i, l (s i))
          fun t : Fin (q - r) → T ↦ (∏ i, k (t i)) * ∏ i, l (t i)).trans
            (congrArg₂ (· * ·) (hint _ h l) (hint _ k l)))

namespace IsMultipleWienerIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Lp ℝ 2 μ → Ω → ℝ}
  {I : (q : ℕ) → Lp ℝ 2 (kernelMeasure μ q) →L[ℝ] Lp ℝ 2 P}

/-- Two kernels with the same inner products with all tensor powers have the same multiple
integral. -/
theorem apply_eq_of_inner_eq (hI : IsMultipleWienerIntegral μ W P I) {q : ℕ}
    {f g : Lp ℝ 2 (kernelMeasure μ q)}
    (h : ∀ l, ⟪f, kernelTensorPow μ l q⟫ = ⟪g, kernelTensorPow μ l q⟫) : I q f = I q g := by
  rw [← sub_eq_zero, ← map_sub]
  refine hI.apply_eq_zero q _ ((Submodule.mem_orthogonal' _ _).2 fun u hu ↦ ?_)
  have := symmetricKernels_le (K := (ℝ ∙ (f - g))ᗮ) (Submodule.isClosed_orthogonal _)
    (fun l ↦ by simp [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, h]) hu
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 this

end IsMultipleWienerIntegral

/-- The coefficients in the comparison of the terms of order `s ^ p`. -/
private theorem choose_mul_doubleFactorial_mul_choose {p q r : ℕ} (hp : r ≤ p) :
    (p + q).choose (2 * r) * (2 * r - 1)‼ * 2 ^ r * (p + q - 2 * r).choose (p - r) =
      (p + q).choose p * (r ! * p.choose r * q.choose r) := by
  rcases lt_or_ge q r with hq | hq
  · -- Both sides vanish.
    rw [Nat.choose_eq_zero_of_lt hq, mul_zero, mul_zero]
    rcases lt_or_ge (p + q) (2 * r) with h | h
    · rw [Nat.choose_eq_zero_of_lt h, zero_mul, zero_mul, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (by omega : p + q - 2 * r < p - r), mul_zero]
  have h := Nat.add_choose_mul_choose_mul_choose (i := p) (r := r) hq
  rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose,
    Nat.choose_symm_of_eq_add (by omega : p + q - 2 * r = q - r + (p - r))] at h
  calc _ = (p + q).choose (2 * r) * (2 ^ r * (2 * r - 1)‼) * (p + q - 2 * r).choose (p - r) := by
        ring
    _ = (p + q).choose (2 * r) * r.centralBinom * (p + q - 2 * r).choose (p - r) * r ! := by
        rw [← Nat.centralBinom_mul_factorial]
        ring
    _ = _ := by
        rw [← h]
        ring

/-- Comparison of the coefficients of `s ^ p` in the polynomial identity between the products of
Wick powers and the Wick powers of `s h + k`. -/
private theorem eq_sum_of_forall_sum_pow_eq {p q : ℕ} {c : ℝ} {x : ℕ → ℝ} {y : ℕ → ℕ → ℝ}
    (hxy : ∀ s : ℝ, ∑ j ∈ range (p + q + 1), (p + q).choose j * s ^ j * x j =
      ∑ r ∈ range ((p + q) / 2 + 1),
        (((p + q).choose (2 * r) * (2 * r - 1)‼ : ℕ) : ℝ) * (2 * s * c) ^ r *
          ∑ a ∈ range (p + q - 2 * r + 1), (p + q - 2 * r).choose a * s ^ a * y r a) :
    x p = ∑ r ∈ range (min p q + 1),
      ((r ! * p.choose r * q.choose r : ℕ) : ℝ) * (c ^ r * y r (p - r)) := by
  let A : ℝ[X] := ∑ j ∈ range (p + q + 1), monomial j ((p + q).choose j * x j)
  let B : ℝ[X] := ∑ r ∈ range ((p + q) / 2 + 1), ∑ a ∈ range (p + q - 2 * r + 1),
    monomial (r + a) ((((p + q).choose (2 * r) * (2 * r - 1)‼ * 2 ^ r *
      (p + q - 2 * r).choose a : ℕ) : ℝ) * (c ^ r * y r a))
  have hAB : A = B := Polynomial.funext fun s ↦ by
    simp only [A, B, eval_finsetSum, eval_monomial]
    refine ((sum_congr rfl fun j _ ↦ by ring).trans (hxy s)).trans
      (sum_congr rfl fun r _ ↦ ?_)
    rw [mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    push_cast
    ring
  have hp := congrArg (fun F : ℝ[X] ↦ F.coeff p) hAB
  simp only [A, B, finsetSum_coeff, coeff_monomial_apply] at hp
  rw [sum_eq_single_of_mem p (by simp) fun j _ hj ↦ ite_eq_right hj.symm, ite_eq_left rfl] at hp
  have hpos : ((p + q).choose p : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right p q)).ne'
  refine mul_left_cancel₀ hpos ?_
  rw [hp, mul_sum]
  symm
  refine sum_subset_zero_on_sdiff (range_subset_range.2 (by omega)) (fun r hr ↦ ?_) fun r hr ↦ ?_
  · rw [mem_sdiff, mem_range, mem_range] at hr
    exact sum_eq_zero fun a ha ↦ ite_eq_right (by rw [mem_range] at ha; omega)
  · have hr' : r ≤ min p q := Nat.lt_succ_iff.1 (mem_range.1 hr)
    rw [sum_eq_single_of_mem (p - r) (by rw [mem_range]; omega)
      fun a _ ha ↦ ite_eq_right (by omega), ite_eq_left (by omega),
      choose_mul_doubleFactorial_mul_choose (by omega)]
    push_cast
    ring

namespace IsIsonormal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ω : Type*}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : H → Ω → ℝ}

/-- Every product of two Wick powers of an isonormal process has finite moments of every order. -/
theorem memLp_wickPower_mul (hW : IsIsonormal W P) (p q : ℕ) (h k : H) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    MemLp (fun ω ↦ wickPower W p h ω * wickPower W q k ω) r P := by
  have h₂ : 2 * r ≠ ∞ := ENNReal.mul_ne_top (by simp) hr
  have : ENNReal.HolderTriple (2 * r) (2 * r) r := by
    simpa only [mul_comm (2 : ℝ≥0∞) r,
      ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
      using ENNReal.HolderTriple.div_two (2 * r)
  exact (hW.memLp_wickPower p h h₂).fun_mul (hW.memLp_wickPower q k h₂)

/-- The binomial sum of the products `sʲ :W(h)ʲ: :W(k)^{N-j}:` in terms of the Wick powers of
`s h + k`. -/
private theorem sum_smul_toL2_wickPower_mul (hW : IsIsonormal W P) (N : ℕ) (h k : H) (s : ℝ) :
    ∑ j ∈ range (N + 1), (N.choose j * s ^ j) •
        toL2 P (fun ω ↦ wickPower W j h ω * wickPower W (N - j) k ω) =
      ∑ r ∈ range (N / 2 + 1),
        (((N.choose (2 * r) * (2 * r - 1)‼ : ℕ) : ℝ) * (2 * s * ⟪h, k⟫) ^ r) •
          toL2 P (wickPower W (N - 2 * r) (s • h + k)) := by
  have hnorm : ‖s • h + k‖ ^ 2 = s ^ 2 * ‖h‖ ^ 2 + 2 * s * ⟪h, k⟫ + ‖k‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]
    ring
  refine Lp.ext ((Lp.coeFn_finsetSum_smul _ _ _).trans
    (.trans ?_ (Lp.coeFn_finsetSum_smul _ _ _).symm))
  filter_upwards [
    ae_all_iff.2 fun j ↦ (hW.memLp_wickPower_mul j (N - j) h k (r := 2) (by simp)).coeFn_toL2,
    ae_all_iff.2 fun n ↦ (hW.memLp_wickPower n (s • h + k) (p := 2) (by simp)).coeFn_toL2,
    ae_all_iff.2 fun n ↦ hW.wickPower_ae_eq_eval_hermiteHeat n h,
    ae_all_iff.2 fun n ↦ hW.wickPower_ae_eq_eval_hermiteHeat n k,
    ae_all_iff.2 fun n ↦ hW.wickPower_ae_eq_eval_hermiteHeat n (s • h + k),
    hW.isLinearRandomField.apply_add (s • h) k, hW.isLinearRandomField.apply_smul s h]
    with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hx : W (s • h + k) ω = s * W h ω + W k ω := by
    rw [h₆, Pi.add_apply, h₇, Pi.smul_apply, smul_eq_mul]
  simp only [smul_eq_mul, h₁, h₂, h₃, h₄, h₅, hx, hnorm]
  exact sum_choose_mul_eval_hermiteHeat_mul N s _ _ _ _ _

end IsIsonormal

/-- Every kernel of order `1` is symmetric. -/
@[simp]
theorem symmetricKernels_one : symmetricKernels μ 1 = ⊤ := by
  refine (Submodule.eq_top_iff').2 fun g ↦ ?_
  -- `g` is the tensor power of order `1` of `t ↦ g (fun _ ↦ t)`.
  have e : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) T) (kernelMeasure μ 1) μ :=
    measurePreserving_funUnique μ (Fin 1)
  convert kernelTensorPow_mem_symmetricKernels μ (Lp.compMeasurePreserving _ e.symm g) 1
  rw [kernelTensorPow_one]
  refine (Lp.toL2_coeFn g).symm.trans (toL2_congr_ae ?_)
  filter_upwards [e.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving g e.symm)]
    with t ht
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
    MeasurableEquiv.symm_apply_apply] at ht
  exact ht.symm

/-- Two continuous bilinear maps that agree on tensor powers agree on symmetric kernels. -/
theorem eq_of_forall_kernelTensorPow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p q : ℕ}
    {A B : Lp ℝ 2 (kernelMeasure μ p) →L[ℝ] Lp ℝ 2 (kernelMeasure μ q) →L[ℝ] E}
    (hAB : ∀ h k, A (kernelTensorPow μ h p) (kernelTensorPow μ k q) =
      B (kernelTensorPow μ h p) (kernelTensorPow μ k q))
    {f : Lp ℝ 2 (kernelMeasure μ p)} {g : Lp ℝ 2 (kernelMeasure μ q)}
    (hf : f ∈ symmetricKernels μ p) (hg : g ∈ symmetricKernels μ q) : A f g = B f g := by
  have key (h : Lp ℝ 2 μ) : A (kernelTensorPow μ h p) g = B (kernelTensorPow μ h p) g :=
    symmetricKernels_le ((A (kernelTensorPow μ h p)).isClosed_eqLocus (B (kernelTensorPow μ h p)))
      (hAB h) hg
  exact symmetricKernels_le ((A.flip g).isClosed_eqLocus (B.flip g)) key hf

namespace IsMultipleWienerIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Lp ℝ 2 μ → Ω → ℝ}
  {I : (q : ℕ) → Lp ℝ 2 (kernelMeasure μ q) →L[ℝ] Lp ℝ 2 P} [SigmaFinite μ]

/-- For `a ≤ n` there is a kernel of order `n` with the inner products of `h^{⊗a} ⊗ k^{⊗(n-a)}` with
tensor powers. -/
private theorem exists_inner_eq (h k : Lp ℝ 2 μ) (n a : ℕ) (ha : a ≤ n) :
    ∃ K : Lp ℝ 2 (kernelMeasure μ n), ∀ l,
      ⟪K, kernelTensorPow μ l n⟫ = ⟪h, l⟫ ^ a * ⟪k, l⟫ ^ (n - a) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  exact ⟨contraction μ 0 (kernelTensorPow μ h a) (kernelTensorPow μ k b), fun l ↦ by
    simpa using inner_contraction_kernelTensorPow (Nat.zero_le _) h k l⟩

omit [SigmaFinite μ] in
/-- If the kernels `K a` have the inner products of `h^{⊗a} ⊗ k^{⊗(n-a)}` with tensor powers, then
`:W(s h + k)ⁿ:` has the binomial expansion with coefficients `I_n(K a)`. -/
private theorem apply_kernelTensorPow_smul_add (hI : IsMultipleWienerIntegral μ W P I)
    {h k : Lp ℝ 2 μ} {n : ℕ} {K : ℕ → Lp ℝ 2 (kernelMeasure μ n)}
    (hK : ∀ a ≤ n, ∀ l, ⟪K a, kernelTensorPow μ l n⟫ = ⟪h, l⟫ ^ a * ⟪k, l⟫ ^ (n - a)) (s : ℝ) :
    toL2 P (wickPower W n (s • h + k)) =
      ∑ a ∈ range (n + 1), (n.choose a * s ^ a) • I n (K a) := by
  rw [← hI.apply_kernelTensorPow]
  simp only [← map_smul, ← map_sum]
  refine hI.apply_eq_of_inner_eq fun l ↦ ?_
  rw [inner_kernelTensorPow, inner_add_left, real_inner_smul_left, add_pow, sum_inner]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [real_inner_smul_left, hK a (by simpa [Nat.lt_succ_iff] using ha)]
  ring

/-- The product formula for tensor powers, that is, for a product of two Wick powers. -/
private theorem toL2_wickPower_mul (hW : IsIsonormal W P) (hI : IsMultipleWienerIntegral μ W P I)
    (p q : ℕ) (h k : Lp ℝ 2 μ) :
    toL2 P (fun ω ↦ wickPower W p h ω * wickPower W q k ω) =
      ∑ r ∈ range (min p q + 1), ((r ! * p.choose r * q.choose r : ℕ) : ℝ) •
        I (p + q - 2 * r) (contraction μ r (kernelTensorPow μ h p) (kernelTensorPow μ k q)) := by
  choose! K hK using exists_inner_eq (μ := μ) h k
  -- The integral of a contraction in terms of the kernels `K`.
  have hcontr (r : ℕ) (hr : r ≤ min p q) :
      I (p + q - 2 * r) (contraction μ r (kernelTensorPow μ h p) (kernelTensorPow μ k q)) =
        ⟪h, k⟫ ^ r • I (p + q - 2 * r) (K (p + q - 2 * r) (p - r)) := by
    rw [← map_smul]
    refine hI.apply_eq_of_inner_eq fun l ↦ ?_
    rw [inner_contraction_kernelTensorPow hr, real_inner_smul_left, hK _ _ (by omega),
      show p + q - 2 * r - (p - r) = q - r by omega]
  refine ext_inner_right ℝ fun z ↦ ?_
  have h := eq_sum_of_forall_sum_pow_eq (c := ⟪h, k⟫)
    (x := fun j ↦ ⟪toL2 P (fun ω ↦ wickPower W j h ω * wickPower W (p + q - j) k ω), z⟫)
    (y := fun r a ↦ ⟪I (p + q - 2 * r) (K (p + q - 2 * r) a), z⟫) fun s ↦ by
      have hs := congrArg (⟪·, z⟫) (hW.sum_smul_toL2_wickPower_mul (p + q) h k s)
      simpa only [hI.apply_kernelTensorPow_smul_add (hK _), sum_inner, real_inner_smul_left]
        using hs
  rw [Nat.add_sub_cancel_left] at h
  rw [h, sum_inner]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [hcontr r (Nat.lt_succ_iff.1 (mem_range.1 hr)), real_inner_smul_left, real_inner_smul_left]

/-- **Product formula for multiple Wiener–Itô integrals.** For symmetric kernels `f` of order `p`
and `g` of order `q`, almost surely
`I_p(f) I_q(g) = ∑_{r ≤ min p q} r! (p choose r) (q choose r) I_{p+q-2r}(f ⊗ᵣ g)`. -/
theorem mul_ae_eq (hW : IsIsonormal W P)
    (hI : IsMultipleWienerIntegral μ W P I) {p q : ℕ} {f : Lp ℝ 2 (kernelMeasure μ p)}
    {g : Lp ℝ 2 (kernelMeasure μ q)} (hf : f ∈ symmetricKernels μ p)
    (hg : g ∈ symmetricKernels μ q) :
    (fun ω ↦ I p f ω * I q g ω) =ᵐ[P]
      ⇑(∑ r ∈ range (min p q + 1), ((r ! * p.choose r * q.choose r : ℕ) : ℝ) •
          I (p + q - 2 * r) (contraction μ r f g)) := by
  have := hW.isProbabilityMeasure
  -- Both sides are continuous bilinear maps into `L¹(P)`.
  let M := (ContinuousLinearMap.mul ℝ ℝ).holderL P 2 2 1
  let one : Lp ℝ 2 P := toL2 P fun _ ↦ 1
  let R : Lp ℝ 2 (kernelMeasure μ p) →L[ℝ] Lp ℝ 2 (kernelMeasure μ q) →L[ℝ] Lp ℝ 2 P :=
    ∑ r : Fin (min p q + 1), (((r : ℕ)! * p.choose r * q.choose r : ℕ) : ℝ) •
      ContinuousLinearMap.compL ℝ _ _ _ (I (p + q - 2 * r)) ∘L
        contractionL μ (Nat.lt_succ_iff.1 r.isLt)
  have hR (f g) : R f g = ∑ r ∈ range (min p q + 1), ((r ! * p.choose r * q.choose r : ℕ) : ℝ) •
      I (p + q - 2 * r) (contraction μ r f g) := by
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦ ((r ! * p.choose r * q.choose r : ℕ) : ℝ) •
      I (p + q - 2 * r) (contraction μ r f g))]
    simp [R]
  have hM (x y : Lp ℝ 2 P) : M x y =ᵐ[P] fun ω ↦ x ω * y ω := by
    simpa [M] using ContinuousLinearMap.coeFn_holder (r := 1) (ContinuousLinearMap.mul ℝ ℝ) x y
  have hone (x : Lp ℝ 2 P) : M x one =ᵐ[P] x := by
    filter_upwards [hM x one, (memLp_const (1 : ℝ) (p := 2) (μ := P)).coeFn_toL2] with ω h₁ h₂
    rw [h₁, h₂, mul_one]
  have key := eq_of_forall_kernelTensorPow
    (A := M.bilinearComp (I p) (I q)) (B := ContinuousLinearMap.compL ℝ _ _ _ (M.flip one) ∘L R)
    (fun h k ↦ by
      refine Lp.ext ?_
      simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, hR,
        ← hI.toL2_wickPower_mul hW, hI.apply_kernelTensorPow]
      filter_upwards [hM (toL2 P (wickPower W p h)) (toL2 P (wickPower W q k)),
        hone (toL2 P fun ω ↦ wickPower W p h ω * wickPower W q k ω),
        (hW.memLp_wickPower_mul p q h k (r := 2) (by simp)).coeFn_toL2,
        (hW.memLp_wickPower p h (p := 2) (by simp)).coeFn_toL2,
        (hW.memLp_wickPower q k (p := 2) (by simp)).coeFn_toL2] with ω h₁ h₂ h₃ h₄ h₅
      rw [h₁, h₂, h₃, h₄, h₅]) hf hg
  simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, hR] at key
  exact (hM _ _).symm.trans (key ▸ hone _)

/-- **Product with an integral of order one.** For a symmetric kernel `f` of order `p` and a kernel
`g` of order `1`, almost surely `I_p(f) I_1(g) = I_{p+1}(f ⊗ g) + p I_{p-1}(f ⊗₁ g)`. For `p = 0`
the last term is `0`. -/
theorem mul_one_ae_eq (hW : IsIsonormal W P)
    (hI : IsMultipleWienerIntegral μ W P I) {p : ℕ} {f : Lp ℝ 2 (kernelMeasure μ p)}
    (hf : f ∈ symmetricKernels μ p) (g : Lp ℝ 2 (kernelMeasure μ 1)) :
    (fun ω ↦ I p f ω * I 1 g ω) =ᵐ[P]
      ⇑(I (p + 1 - 2 * 0) (contraction μ 0 f g) +
        (p : ℝ) • I (p + 1 - 2 * 1) (contraction μ 1 f g)) := by
  refine (hI.mul_ae_eq hW hf (g := g) (by simp)).trans (.of_eq ?_)
  cases p with
  | zero => simp
  | succ p => simp [sum_range_succ]

end IsMultipleWienerIntegral

end TauCeti
