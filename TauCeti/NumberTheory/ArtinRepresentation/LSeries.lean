/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import TauCeti.NumberTheory.ArtinRepresentation.LocalPolynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import TauCeti.Analysis.Normed.Field.ProdOneSubMul
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic

/-!
# The Artin `L`-function on the half-plane of absolute convergence

For an Artin representation `ρ` of a number field `F`, the Euler factor at a finite place `v` is
`P_v(ρ, N(v) ^ (-s))⁻¹`, where `P_v` is the local polynomial `TauCeti.ArtinRep.localPolynomial`,
the reversed characteristic polynomial of arithmetic Frobenius on the inertia invariants. The
Artin `L`-function is the product of these factors over all finite places, ramified ones included.

The reciprocal roots of `P_v` are roots of unity and there are at most `dim V` of them, so
the Euler factor differs from `1` by at most a constant times `N(v) ^ (-Re s)`, the constant
depending only on `dim V` and on a lower bound for `Re s`. Hence the product converges absolutely
and locally uniformly on `Re s > 1`, to a holomorphic function without zeros which is bounded by
`ζ_F(Re s) ^ dim V`.

## Main definitions

* `TauCeti.ArtinRep.eulerFactor`: the Euler factor at a finite place.
* `TauCeti.ArtinRep.LSeries`: the Artin `L`-function, as the product of the Euler factors.

## Main results

* `TauCeti.ArtinRep.norm_eulerFactor_sub_one_le`: the uniform local estimate.
* `TauCeti.ArtinRep.hasProdLocallyUniformlyOn_eulerFactor`: local uniform convergence of the Euler
  product on `Re s > 1`.
* `TauCeti.ArtinRep.differentiableOn_LSeries`, `TauCeti.ArtinRep.LSeries_ne_zero`,
  `TauCeti.ArtinRep.norm_LSeries_le`: holomorphy, nonvanishing and the Dedekind majorant.
* `TauCeti.ArtinRep.LSeries_prod`, `TauCeti.ArtinRep.LSeries_trivial`: additivity in direct sums
  and the comparison with the Dedekind zeta function.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §10.
* J. W. Cogdell, *On Artin L-functions*, p. 12.
* K. S. Kedlaya, *Notes on analytic number theory*, §22.2.
-/

public noncomputable section

open IsDedekindDomain NumberField Polynomial

namespace TauCeti.ArtinRep

variable {F : Type*} [Field F] [NumberField F] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [FiniteDimensional ℂ V] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W]

/-! ### The Euler factor at a finite place -/

/-- The **Euler factor** `P_v(ρ, N(v) ^ (-s))⁻¹` of an Artin representation at a finite place `v`,
ramified or not. -/
def eulerFactor (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) : ℂ :=
  ((ρ.localPolynomial v).eval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹

theorem eulerFactor_def (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    ρ.eulerFactor v s = ((ρ.localPolynomial v).eval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ :=
  (rfl)

/-- The Euler factor of a zero representation is `1`. -/
@[simp] theorem eulerFactor_of_subsingleton [Subsingleton V] (ρ : ArtinRep F V)
    (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) : ρ.eulerFactor v s = 1 := by
  simp [eulerFactor_def]

/-- The Euler factor depends only on the isomorphism class of the representation. -/
theorem eulerFactor_eq_of_equiv {ρ : ArtinRep F V} {τ : ArtinRep F W}
    (φ : ρ.toRepresentation.Equiv τ.toRepresentation) (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    ρ.eulerFactor v s = τ.eulerFactor v s := by
  rw [eulerFactor_def, eulerFactor_def, localPolynomial_eq_of_equiv φ]

/-- The Euler factor of a direct sum is the product of the Euler factors. -/
@[simp] theorem eulerFactor_prod (ρ : ArtinRep F V) (τ : ArtinRep F W)
    (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    (ρ.prod τ).eulerFactor v s = ρ.eulerFactor v s * τ.eulerFactor v s := by
  simp [eulerFactor_def, mul_comm]

/-- The Euler factor of a trivial representation is a power of the Euler factor of the Dedekind
zeta function. -/
@[simp] theorem eulerFactor_trivial (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    (trivial F V).eulerFactor v s =
      (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ ^ Module.finrank ℂ V := by
  simp [eulerFactor_def]

/-- The variable `N(v) ^ (-s)` of the local polynomial has norm `N(v) ^ (-Re s)`. -/
private theorem norm_absNorm_cpow_neg (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos
    (zero_lt_one.trans (Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top)), Complex.neg_re]

/-- On `Re s > 0` the variable of the local polynomial lies in the open unit disc. -/
private theorem absNorm_rpow_neg_lt_one (v : HeightOneSpectrum (𝓞 F)) {x : ℝ} (hx : 0 < x) :
    (Ideal.absNorm v.asIdeal : ℝ) ^ (-x) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top) (neg_neg_of_pos hx)

/-- The Artin local polynomial has no zero in the open unit disc. -/
theorem eval_localPolynomial_ne_zero (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F)) {z : ℂ}
    (hz : ‖z‖ < 1) : (ρ.localPolynomial v).eval z ≠ 0 := fun h ↦
  hz.ne (ρ.isOfFinOrder_of_isRoot_localPolynomial v h).norm_eq_one

/-- The Euler factor does not vanish on `Re s > 0`. -/
theorem eulerFactor_ne_zero (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F)) {s : ℂ}
    (hs : 0 < s.re) : ρ.eulerFactor v s ≠ 0 :=
  inv_ne_zero <| ρ.eval_localPolynomial_ne_zero v <|
    (norm_absNorm_cpow_neg v s).trans_lt (absNorm_rpow_neg_lt_one v hs)

/-- The Euler factor is holomorphic on `Re s > 0`. -/
theorem differentiableAt_eulerFactor (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F)) {s : ℂ}
    (hs : 0 < s.re) : DifferentiableAt ℂ (ρ.eulerFactor v) s := by
  have hN : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top)).ne'
  have h : DifferentiableAt ℂ (fun z : ℂ ↦ (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)) s :=
    differentiableAt_id.neg.const_cpow (.inl hN)
  exact ((Polynomial.differentiable (ρ.localPolynomial v)).differentiableAt.comp s h).inv
    (ρ.eval_localPolynomial_ne_zero v <|
      (norm_absNorm_cpow_neg v s).trans_lt (absNorm_rpow_neg_lt_one v hs))

/-- **The Euler factor is bounded by the `dim V`-th power of the Dedekind Euler factor** at
`Re s`. -/
theorem norm_eulerFactor_le (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F)) {s : ℂ}
    (hs : 0 < s.re) : ‖ρ.eulerFactor v s‖ ≤
      (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re))⁻¹ ^ Module.finrank ℂ V := by
  obtain ⟨α, hα, h⟩ := ρ.exists_localPolynomial_eq_prod v
  rw [eulerFactor_def, h]
  simpa [eval_prod] using norm_inv_prod_one_sub_mul_le α Finset.univ
    (by simpa using ρ.natDegree_localPolynomial_le v) (fun i _ ↦ (hα i).norm_eq_one.le)
    (norm_absNorm_cpow_neg v s).le (absNorm_rpow_neg_lt_one v hs)

/-- **The uniform local estimate for Artin Euler factors.** On `Re s ≥ x > 0` the Euler factor
differs from `1` by at most a multiple of `N(v) ^ (-Re s)`, the constant depending only on `x` and
the dimension of the representation. -/
theorem norm_eulerFactor_sub_one_le (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F)) {x : ℝ}
    (hx : 0 < x) {s : ℂ} (hs : x ≤ s.re) : ‖ρ.eulerFactor v s - 1‖ ≤
      Module.finrank ℂ V * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) *
        (1 - (2 : ℝ) ^ (-x))⁻¹ ^ Module.finrank ℂ V := by
  obtain ⟨α, hα, h⟩ := ρ.exists_localPolynomial_eq_prod v
  have hN : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := two_le_absNorm_asIdeal_real v
  have hz : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-x) := by
    rw [norm_absNorm_cpow_neg]
    calc (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos two_pos hN (by linarith)
      _ ≤ (2 : ℝ) ^ (-x) := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hs)
  rw [eulerFactor_def, h, ← norm_absNorm_cpow_neg]
  simpa [eval_prod] using norm_inv_prod_one_sub_mul_sub_one_le α Finset.univ
    (by simpa using ρ.natDegree_localPolynomial_le v) (fun i _ ↦ (hα i).norm_eq_one.le) hz
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hx))

/-! ### The Euler product -/

/-- The **Artin `L`-function** `∏ᵥ P_v(ρ, N(v) ^ (-s))⁻¹`, the product running over all finite
places. The product converges for `Re s > 1`, and this function is only meaningful there: it is
not the meromorphic continuation. -/
def LSeries (ρ : ArtinRep F V) (s : ℂ) : ℂ :=
  ∏' v : HeightOneSpectrum (𝓞 F), ρ.eulerFactor v s

theorem LSeries_def (ρ : ArtinRep F V) (s : ℂ) :
    ρ.LSeries s = ∏' v : HeightOneSpectrum (𝓞 F), ρ.eulerFactor v s :=
  (rfl)

/-- The deviations of the Euler factors from `1` are absolutely summable on `Re s > 1`. -/
theorem summable_norm_eulerFactor_sub_one (ρ : ArtinRep F V) {s : ℂ} (hs : 1 < s.re) :
    Summable fun v : HeightOneSpectrum (𝓞 F) ↦ ‖ρ.eulerFactor v s - 1‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun v ↦ ρ.norm_eulerFactor_sub_one_le v (zero_lt_one.trans hs) le_rfl)
    (((summable_absNorm_rpow_primes_of_one_lt hs).mul_left _).mul_right _)

/-- **The Artin Euler product converges on `Re s > 1`.** -/
theorem hasProd_eulerFactor (ρ : ArtinRep F V) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 F) ↦ ρ.eulerFactor v s) (ρ.LSeries s) := by
  have h := multipliable_one_add_of_summable (ρ.summable_norm_eulerFactor_sub_one hs)
  simpa only [add_sub_cancel, ← LSeries_def] using h.hasProd

/-- **The Artin Euler product converges locally uniformly on `Re s > 1`.** -/
theorem hasProdLocallyUniformlyOn_eulerFactor (ρ : ArtinRep F V) :
    HasProdLocallyUniformlyOn (fun (v : HeightOneSpectrum (𝓞 F)) s ↦ ρ.eulerFactor v s)
      ρ.LSeries {s | 1 < s.re} := by
  refine hasProdLocallyUniformlyOn_of_forall_compact
    (isOpen_lt continuous_const Complex.continuous_re) fun K hK hKc ↦ ?_
  obtain ⟨x, hx, hxK⟩ : ∃ x : ℝ, 1 < x ∧ ∀ s ∈ K, x ≤ s.re := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨2, one_lt_two, by simp⟩
    · obtain ⟨s, hs, hmin⟩ := hKc.exists_isMinOn hne Complex.continuous_re.continuousOn
      exact ⟨s.re, hK hs, fun t ht ↦ hmin ht⟩
  have hu := ((summable_absNorm_rpow_primes_of_one_lt (K := F) hx).mul_left
    (Module.finrank ℂ V : ℝ)).mul_right ((1 - (2 : ℝ) ^ (-x))⁻¹ ^ Module.finrank ℂ V)
  have h := hu.hasProdUniformlyOn_one_add (f := fun v s ↦ ρ.eulerFactor v s - 1) hKc
    (.of_forall fun v s hs ↦ ?_) fun v s hs ↦ ?_
  · simpa only [add_sub_cancel, ← LSeries_def] using h
  · refine (ρ.norm_eulerFactor_sub_one_le v (zero_lt_one.trans hx) (hxK s hs)).trans ?_
    have h2 : (2 : ℝ) ^ (-x) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hN : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal :=
      one_le_two.trans (two_le_absNorm_asIdeal_real v)
    have := sub_pos.mpr h2
    gcongr
    exact hxK s hs
  · exact ((ρ.differentiableAt_eulerFactor v
      (zero_lt_one.trans (hK hs))).continuousAt.sub continuousAt_const).continuousWithinAt

/-- **The Artin `L`-function is holomorphic on `Re s > 1`.** -/
theorem differentiableOn_LSeries (ρ : ArtinRep F V) :
    DifferentiableOn ℂ ρ.LSeries {s | 1 < s.re} :=
  (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    ρ.hasProdLocallyUniformlyOn_eulerFactor).differentiableOn
    (.of_forall fun _ _ hs ↦ DifferentiableWithinAt.fun_finsetProd fun v _ ↦
      (ρ.differentiableAt_eulerFactor v (zero_lt_one.trans hs)).differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_re)

/-- **The Artin `L`-function has no zeros on `Re s > 1`.** -/
theorem LSeries_ne_zero (ρ : ArtinRep F V) {s : ℂ} (hs : 1 < s.re) : ρ.LSeries s ≠ 0 := by
  have h := tprod_one_add_ne_zero_of_summable (f := fun v ↦ ρ.eulerFactor v s - 1)
    (fun v ↦ by simpa using ρ.eulerFactor_ne_zero v (zero_lt_one.trans hs))
    (ρ.summable_norm_eulerFactor_sub_one hs)
  simpa only [add_sub_cancel, ← LSeries_def] using h

/-! ### Isomorphisms, direct sums and the Dedekind zeta function -/

/-- The Artin `L`-function depends only on the isomorphism class of the representation. -/
theorem LSeries_eq_of_equiv {ρ : ArtinRep F V} {τ : ArtinRep F W}
    (φ : ρ.toRepresentation.Equiv τ.toRepresentation) : ρ.LSeries = τ.LSeries :=
  funext fun s ↦ tprod_congr fun v ↦ eulerFactor_eq_of_equiv φ v s

/-- The Artin `L`-function of a zero representation is `1`. -/
@[simp] theorem LSeries_of_subsingleton [Subsingleton V] (ρ : ArtinRep F V) (s : ℂ) :
    ρ.LSeries s = 1 := by
  simp [LSeries_def]

/-- **Additivity**: the Artin `L`-function of a direct sum is the product of the Artin
`L`-functions, for `Re s > 1`. -/
theorem LSeries_prod (ρ : ArtinRep F V) (τ : ArtinRep F W) {s : ℂ} (hs : 1 < s.re) :
    (ρ.prod τ).LSeries s = ρ.LSeries s * τ.LSeries s := by
  refine ((ρ.prod τ).hasProd_eulerFactor hs).unique ?_
  simpa only [eulerFactor_prod] using (ρ.hasProd_eulerFactor hs).mul (τ.hasProd_eulerFactor hs)

/-- The Artin `L`-function of a trivial representation is the `dim V`-th power of the Dedekind zeta
function, for `Re s > 1`. -/
theorem LSeries_trivial {s : ℂ} (hs : 1 < s.re) :
    (trivial F V).LSeries s = dedekindZeta F s ^ Module.finrank ℂ V := by
  refine ((trivial F V).hasProd_eulerFactor hs).unique ?_
  simpa only [eulerFactor_trivial] using
    (dedekindZeta_eulerProduct_hasProd (K := F) hs).pow (Module.finrank ℂ V)

/-- **The Dedekind majorant**: `|L(s, ρ)| ≤ ζ_F(Re s) ^ dim V` for `Re s > 1`. -/
theorem norm_LSeries_le (ρ : ArtinRep F V) {s : ℂ} (hs : 1 < s.re) :
    ‖ρ.LSeries s‖ ≤ ‖dedekindZeta F s.re‖ ^ Module.finrank ℂ V := by
  have hζ := (dedekindZeta_eulerProduct_hasProd (K := F) (s := (s.re : ℂ)) (by simpa)).norm.pow
    (Module.finrank ℂ V)
  refine le_of_tendsto_of_tendsto' (ρ.hasProd_eulerFactor hs).norm hζ fun S ↦ ?_
  rw [norm_prod, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ ?_
  refine (ρ.norm_eulerFactor_le v (zero_lt_one.trans hs)).trans_eq ?_
  have h1 := absNorm_rpow_neg_lt_one v (zero_lt_one.trans hs)
  have h2 : (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s.re : ℂ))) =
      ((1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_cpow (Nat.cast_nonneg _)]
    rfl
  rw [h2, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr h1).le]

end TauCeti.ArtinRep
