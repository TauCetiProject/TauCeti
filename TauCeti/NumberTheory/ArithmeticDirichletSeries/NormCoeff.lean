/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Infinite
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Complex.Order
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Algebra.GroupWithZero.Torsion
import TauCeti.Algebra.Group.Submonoid.Operations
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Regrouping ideal arithmetic functions by absolute norm

This file defines `TauCeti.normCoeff`, the ordinary arithmetic function obtained by summing an
`IdealArithmeticFunction` over each fibre of the absolute norm.  These fibres are finite by
`Ring.HasFiniteQuotients.finite_absNorm_eq`,
  so the coefficients are honest finite sums.  The resulting
function has value zero at `0`, as required by Mathlib's `ArithmeticFunction` carrier; that value
is available from `ArithmeticFunction.map_zero`.

The construction is bundled as a complex-linear map.  The basic API exposes the finite norm fibre
`TauCeti.normFiber` and its finiteness, records the value at one, proves compatibility with
complex conjugation, and records in `TauCeti.norm_normCoeff_eq_sum_norm_of_nonneg` that no
cancellation occurs inside a fibre when the values of `f` are nonnegative.  Regrouping is
compatible with transporting along an isomorphism of number fields: `TauCeti.normCoeff_map` says
that an isomorphism `e : K ≃+* L` leaves every norm coefficient unchanged.

Regrouping loses information as soon as a norm fibre has more than one element:
`TauCeti.exists_forall_normCoeff_nonneg_not_forall_nonneg` produces a nonzero ideal arithmetic
function, with a negative value, whose norm coefficients all vanish.  The explicit witness, `-1`
and `1` at two distinct ideals of the same norm, is `TauCeti.normCoeff_ite_eq_zero`.  This is the
rejection test that forbids weakening the nonnegativity hypothesis of the converse regrouping
theorem to nonnegativity of the coefficients themselves.

`TauCeti/NumberTheory/ArithmeticDirichletSeries/Regroup.lean` uses these coefficients to regroup an
absolutely convergent series over nonzero ideals into a Mathlib `LSeries`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Chapters II--III.
-/

public section

namespace TauCeti

open scoped nonZeroDivisors NumberField ComplexOrder

variable (K : Type*) [Field K] [NumberField K]

/-- The fibre of nonzero integral ideals with a fixed absolute norm is finite. -/
theorem finite_normFiber (n : ℕ) :
    {I : (Ideal (𝓞 K))⁰ | Ideal.absNorm (I : Ideal (𝓞 K)) = n}.Finite := by
  exact (Ring.HasFiniteQuotients.finite_absNorm_eq n).preimage Subtype.val_injective.injOn

/-- The finite set of nonzero integral ideals with a fixed absolute norm. -/
noncomputable def normFiber (n : ℕ) : Finset ((Ideal (𝓞 K))⁰) :=
  (finite_normFiber K n).toFinset

/-- Membership in an absolute-norm fibre. -/
@[simp]
theorem mem_normFiber {I : (Ideal (𝓞 K))⁰} {n : ℕ} :
    I ∈ normFiber K n ↔ Ideal.absNorm (I : Ideal (𝓞 K)) = n := by
  simp [normFiber]

/-- The absolute-norm fibre, viewed as a set, is the preimage of `{n}` under the absolute norm. -/
theorem coe_normFiber (n : ℕ) :
    (normFiber K n : Set ((Ideal (𝓞 K))⁰))
      = (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {n} := by
  ext I
  simp

/-- No nonzero integral ideal has absolute norm zero. -/
@[simp]
theorem normFiber_zero : normFiber K 0 = ∅ := by
  ext I
  rw [mem_normFiber]
  constructor
  · intro hI
    exact mem_nonZeroDivisors_iff_ne_zero.mp I.property (Ideal.absNorm_eq_zero_iff.mp hI) |>.elim
  · simp

/-- The unit ideal is the unique nonzero integral ideal of absolute norm one. -/
@[simp]
theorem normFiber_one : normFiber K 1 = {1} := by
  ext I
  simp [Ideal.absNorm_eq_one_iff, Subtype.ext_iff]

/-- A nonzero ideal lies in the norm fibre of `m` if and only if its square lies in the norm
fibre of `m ^ 2`. -/
theorem sq_mem_normFiber_iff (A : (Ideal (𝓞 K))⁰) (m : ℕ) :
    A ^ 2 ∈ normFiber K (m ^ 2) ↔ A ∈ normFiber K m := by
  rw [mem_normFiber, mem_normFiber, SubmonoidClass.coe_pow, map_pow, Nat.pow_left_inj two_ne_zero]

open Classical in
/-- Summing any function over the square ideals of absolute norm `m ^ 2` equals summing its
values at `A ^ 2` over the ideals `A` of absolute norm `m`. -/
theorem sum_normFiber_sq_filter_isSquare {M : Type*} [AddCommMonoid M] (m : ℕ)
    (f : (Ideal (𝓞 K))⁰ → M) :
    ∑ B ∈ (normFiber K (m ^ 2)).filter IsSquare, f B = ∑ A ∈ normFiber K m, f (A ^ 2) := by
  refine (Finset.sum_bij (fun A _ ↦ A ^ 2)
    (fun A hA ↦ Finset.mem_filter.mpr ⟨(sq_mem_normFiber_iff K A m).mpr hA, ⟨A, sq A⟩⟩)
    (fun _ _ _ _ h ↦ pow_left_injective two_ne_zero h)
    (fun B hB ↦ by
      obtain ⟨hBm, A, rfl⟩ := Finset.mem_filter.mp hB
      rw [← sq] at hBm ⊢
      exact ⟨A, (sq_mem_normFiber_iff K A m).mp hBm, rfl⟩)
    fun _ _ ↦ rfl).symm

/-- Regroup ideal arithmetic functions by absolute norm as a complex-linear map.

The coefficient at `n` is the finite sum of `f I` over the nonzero integral ideals `I` whose
absolute norm is `n`.  Use `normCoeff_apply` for this formula. -/
noncomputable def normCoeff : IdealArithmeticFunction K →ₗ[ℂ] ArithmeticFunction ℂ where
  toFun f :=
    { toFun n := ∑ᶠ I ∈ {I : (Ideal (𝓞 K))⁰ | Ideal.absNorm (I : Ideal (𝓞 K)) = n}, f I
      map_zero' := by
        apply finsum_mem_eq_zero_of_forall_eq_zero
        intro I hI
        exact
          (mem_nonZeroDivisors_iff_ne_zero.mp I.property (Ideal.absNorm_eq_zero_iff.mp hI)).elim }
  map_add' f g := by
    ext n
    simp only [Pi.add_apply]
    exact finsum_mem_add_distrib (finite_normFiber K n)
  map_smul' c f := by
    ext n
    simp only [Pi.smul_apply]
    exact (DistribSMul.toAddMonoidHom ℂ c).map_finsum_mem f (finite_normFiber K n) |>.symm

/-- The value of `normCoeff f` is the finite sum of `f` over the corresponding absolute-norm
fibre. -/
theorem normCoeff_apply (f : IdealArithmeticFunction K) (n : ℕ) :
    normCoeff K f n =
      ∑ᶠ I ∈ {I : (Ideal (𝓞 K))⁰ | Ideal.absNorm (I : Ideal (𝓞 K)) = n}, f I :=
  (rfl)

/-- The value of `normCoeff f` as a sum over the finite absolute-norm fibre. -/
theorem normCoeff_eq_sum_normFiber (f : IdealArithmeticFunction K) (n : ℕ) :
    normCoeff K f n = ∑ I ∈ normFiber K n, f I := by
  rw [normCoeff_apply, finsum_mem_eq_finite_toFinset_sum _ (finite_normFiber K n)]
  simp only [normFiber]

/-- The summand defining a norm coefficient has finite support. -/
theorem hasFiniteSupport_normCoeff_summand (f : IdealArithmeticFunction K) (n : ℕ) :
    (Set.indicator
      {I : (Ideal (𝓞 K))⁰ | Ideal.absNorm (I : Ideal (𝓞 K)) = n} f).HasFiniteSupport :=
  (finite_normFiber K n).subset Set.support_indicator_subset

/-- The norm coefficient at `1` is the value at the unit ideal. -/
@[simp]
theorem normCoeff_apply_one (f : IdealArithmeticFunction K) : normCoeff K f 1 = f 1 := by
  rw [normCoeff_eq_sum_normFiber, normFiber_one]
  simp

/-- Regrouping commutes with coefficientwise complex conjugation. -/
@[simp]
theorem normCoeff_star_apply (f : IdealArithmeticFunction K) (n : ℕ) :
    normCoeff K (star f) n = star (normCoeff K f n) := by
  simp only [normCoeff_apply]
  exact ((starAddEquiv : ℂ ≃+ ℂ).map_finsum_mem f (finite_normFiber K n)).symm

/-- **A factor depending on the ideal only through its norm pulls out of the regrouping.** The
fibre summed over is exactly the ideals of absolute norm `n`, so such a factor is constant on it. -/
@[simp]
theorem normCoeff_fun_mul_comp_absNorm (f : IdealArithmeticFunction K) (g : ℕ → ℂ) (n : ℕ) :
    normCoeff K (fun I ↦ f I * g (Ideal.absNorm (I : Ideal (𝓞 K)))) n = normCoeff K f n * g n := by
  rw [normCoeff_eq_sum_normFiber, normCoeff_eq_sum_normFiber, Finset.sum_mul]
  exact Finset.sum_congr rfl fun I hI ↦ by rw [(mem_normFiber K).1 hI]

/-- **Regrouping absorbs a norm twist.** Twisting an ideal arithmetic function by `N(I) ^ (-z)`
twists its `n`-th norm coefficient by `n ^ (-z)`. This is the compatibility of `normCoeff` with the
norm twists of a weight, general and purely imaginary alike, since the unitary twist is the
multiplicative one. -/
@[simp]
theorem normCoeff_mul_absNorm_cpow (f : IdealArithmeticFunction K) (z : ℂ) (n : ℕ) :
    normCoeff K (fun I ↦ f I * (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-z)) n =
      normCoeff K f n * (n : ℂ) ^ (-z) :=
  normCoeff_fun_mul_comp_absNorm K f (fun m ↦ (m : ℂ) ^ (-z)) n

open NumberField in
/-- **Regrouping is transported by an isomorphism of fields.** An isomorphism `e : K ≃+* L` matches
the nonzero ideals of `𝓞 L` with those of `𝓞 K` preserving absolute norms, so it matches the norm
fibres and leaves every norm coefficient unchanged. -/
@[simp]
theorem normCoeff_map {L : Type*} [Field L] [NumberField L] (e : K ≃+* L)
    (f : IdealArithmeticFunction K) (n : ℕ) :
    normCoeff L (IdealArithmeticFunction.map e f) n = normCoeff K f n := by
  classical
  rw [normCoeff_eq_sum_normFiber, normCoeff_eq_sum_normFiber]
  refine Finset.sum_nbij'
    (fun J ↦ ⟨Ideal.comap (RingOfIntegers.mapRingEquiv e) (J : Ideal (𝓞 L)),
      mem_nonZeroDivisors_of_ne_zero (by
        simpa [Ideal.comap_mapRingEquiv_eq_bot_iff] using nonZeroDivisors.coe_ne_zero J)⟩)
    (fun I ↦ ⟨Ideal.comap (RingOfIntegers.mapRingEquiv e.symm) (I : Ideal (𝓞 K)),
      mem_nonZeroDivisors_of_ne_zero (by
        simpa [Ideal.comap_mapRingEquiv_eq_bot_iff] using nonZeroDivisors.coe_ne_zero I)⟩)
    ?_ ?_ ?_ ?_ ?_ <;> intro a ha
  · simpa [mem_normFiber, Ideal.absNorm_comap_of_ringEquiv] using (mem_normFiber L).1 ha
  · simpa [mem_normFiber, Ideal.absNorm_comap_of_ringEquiv] using (mem_normFiber K).1 ha
  · ext
    simp [Ideal.comap_mapRingEquiv_trans, RingEquiv.symm_trans_self,
      Ideal.comap_mapRingEquiv_refl]
  · ext
    simp [Ideal.comap_mapRingEquiv_trans, RingEquiv.self_trans_symm,
      Ideal.comap_mapRingEquiv_refl]
  · rw [IdealArithmeticFunction.map_apply, ← IdealArithmeticFunction.zeroExtend_coe f]

/-- **Absence of cancellation inside norm fibres**, for a nonnegative ideal arithmetic function:
the absolute value of a norm coefficient is the sum of the absolute values over the fibre. -/
theorem norm_normCoeff_eq_sum_norm_of_nonneg (f : IdealArithmeticFunction K) (hf : ∀ I, 0 ≤ f I)
    (n : ℕ) : ‖normCoeff K f n‖ = ∑ I ∈ normFiber K n, ‖f I‖ := by
  have h : normCoeff K f n = ((∑ I ∈ normFiber K n, ‖f I‖ : ℝ) : ℂ) := by
    rw [normCoeff_eq_sum_normFiber]
    push_cast
    exact Finset.sum_congr rfl fun I _ ↦ Complex.eq_coe_norm_of_nonneg (hf I)
  rw [h, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]

/-- Regrouping preserves pointwise nonnegativity on ideals. -/
theorem normCoeff_nonneg {f : IdealArithmeticFunction K} (hf : ∀ I, 0 ≤ f I) :
    0 ≤ (normCoeff K f : ℕ → ℂ) := fun n ↦ by
  rw [normCoeff_eq_sum_normFiber]
  exact Finset.sum_nonneg fun I _ ↦ hf I

/-! ### The cancellation rejection test -/

/-- **The two-summand witness `-1 + 1 = 0`.** If two distinct nonzero integral ideals `A` and `B`
share an absolute norm, the ideal arithmetic function taking the value `-1` at `A`, `1` at `B` and
`0` elsewhere regroups to the zero arithmetic function: the only nonzero fibre sum is
`-1 + 1 = 0`. -/
theorem normCoeff_ite_eq_zero {A B : (Ideal (𝓞 K))⁰} (hAB : A ≠ B)
    (hN : Ideal.absNorm (A : Ideal (𝓞 K)) = Ideal.absNorm (B : Ideal (𝓞 K))) :
    normCoeff K (fun I ↦ if I = A then -1 else if I = B then 1 else 0) = 0 := by
  ext n
  rw [normCoeff_eq_sum_normFiber, _root_.zero_apply]
  have hf0 : ∀ I, I ≠ A → I ≠ B →
      (if I = A then (-1 : ℂ) else if I = B then 1 else 0) = 0 := by
    intro I h₁ h₂
    simp [h₁, h₂]
  by_cases hn : Ideal.absNorm (A : Ideal (𝓞 K)) = n
  · rw [Finset.sum_eq_add_of_mem A B ((mem_normFiber K).mpr hn)
      ((mem_normFiber K).mpr (hN ▸ hn)) hAB fun I _ hI ↦ hf0 I hI.1 hI.2]
    simp [Ne.symm hAB]
  · refine Finset.sum_eq_zero fun I hI ↦ hf0 I ?_ ?_
    · exact fun h ↦ hn (h ▸ (mem_normFiber K).mp hI)
    · exact fun h ↦ hn (hN.trans (h ▸ (mem_normFiber K).mp hI))

/-- **Rejection test.** A nonnegative sum over an absolute-norm fibre does not force the individual
ideal summands to be nonnegative. As soon as two distinct nonzero integral ideals share an absolute
norm — for instance the two primes above `5` in `ℚ(i)` — the two-summand witness `-1 + 1 = 0` of
`TauCeti.normCoeff_ite_eq_zero` is a nonzero ideal arithmetic function with a negative value
whose regrouping is the zero arithmetic function, hence has nonnegative coefficients.

So the hypothesis of `TauCeti.summable_idealTerm_of_nonneg` cannot be weakened to nonnegativity of
`TauCeti.normCoeff f`, and `TauCeti.normCoeff` is not injective. -/
theorem exists_forall_normCoeff_nonneg_not_forall_nonneg {A B : (Ideal (𝓞 K))⁰} (hAB : A ≠ B)
    (hN : Ideal.absNorm (A : Ideal (𝓞 K)) = Ideal.absNorm (B : Ideal (𝓞 K))) :
    ∃ f : IdealArithmeticFunction K, f ≠ 0 ∧ normCoeff K f = 0 ∧ ¬ ∀ I, 0 ≤ f I := by
  refine ⟨_, fun h ↦ ?_, normCoeff_ite_eq_zero K hAB hN, fun h ↦ ?_⟩
  · simpa using congrFun h A
  · have := h A
    norm_num [Complex.le_def] at this

/-! ### Norm fibres and coefficients in degree one -/

section DegreeOne

open NumberField

variable {K}

/-- In degree one over `ℚ`, the absolute-norm fibre at `n ≠ 0` consists solely of the principal
ideal `(n : 𝓞 K)`. -/
theorem normFiber_of_finrank_eq_one (hK : Module.finrank ℚ K = 1) {n : ℕ} (hn : n ≠ 0) :
    normFiber K n =
      {⟨Ideal.span {(n : 𝓞 K)},
        mem_nonZeroDivisors_of_ne_zero
          (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hn))⟩} := by
  ext I
  rw [mem_normFiber, Finset.mem_singleton, Subtype.ext_iff]
  dsimp only
  constructor
  · intro hI
    rw [← hI]
    exact (RingOfIntegers.ideal_span_absNorm_eq_self_of_finrank_eq_one hK _).symm
  · intro hI
    rw [hI]
    exact RingOfIntegers.absNorm_span_natCast_of_finrank_eq_one hK n

/-- **Norm coefficients in degree one.** When `Module.finrank ℚ K = 1`, the `n`-th norm coefficient
of `f` is `f.zeroExtend (Ideal.span {(n : 𝓞 K)})` for every `n : ℕ` (including `n = 0`, where both
sides are `0`). -/
theorem normCoeff_apply_of_finrank_eq_one (hK : Module.finrank ℚ K = 1)
    (f : IdealArithmeticFunction K) (n : ℕ) :
    normCoeff K f n = f.zeroExtend (Ideal.span {(n : 𝓞 K)}) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [normCoeff_eq_sum_normFiber, normFiber_of_finrank_eq_one hK hn, Finset.sum_singleton]
    exact (f.zeroExtend_coe ⟨Ideal.span {(n : 𝓞 K)}, _⟩).symm

end DegreeOne

end TauCeti
