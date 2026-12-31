/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Complex.VerticalStrip.RapidDecay.Basic
public import TauCeti.Analysis.Complex.VerticalStrip.ShiftedSymbol
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Moderate and rapid spectral symbols on vertical strips

An entire function `μ` on `ℂⁿ = ι → ℂ` is a *moderate symbol* if on each vertical strip
`‖Re z‖ ≤ M` it grows at most polynomially: some vertical strip seminorm
`p_{M,r}(μ) = sup_{‖Re z‖ ≤ M} ‖μ z‖ (1 + ‖z‖) ^ r` (`TauCeti.eVerticalStripSeminorm`) is finite,
where the exponent `r` may depend on `M`. It is a *rapid symbol* if every `p_{M,r}(μ)` is finite.
On the complexified Cartan dual of a real reductive group, with respect to a basis of the real
Cartan dual, these are the symbol spaces `M` and `N` of Beuzart-Plessis, Liu, Zhang and Zhu for the
trivial real-form involution, from whose Weyl-invariant elements Schwartz multipliers on real
reductive groups are built.

Both spaces are the case of the trivial pair `(⊤, {0})` of the symbol spaces on lattice-translated
strips of `TauCeti.Analysis.Complex.VerticalStrip.ShiftedSymbol`, where their algebraic closure
properties are proved. This file adds what is special to vertical strips.

The moderate symbols form a unital subalgebra `TauCeti.moderateSymbols ι` of the functions on
`ι → ℂ`, containing every polynomial with the exponent `-deg` on every strip. The rapid symbols
form a subspace `TauCeti.rapidSymbols ι` of it, and the product of a moderate and a rapid symbol
is rapid, so the rapid symbols are an ideal of the moderate ones. A rapid symbol is the same as an
entire function decaying rapidly on vertical strips in the sense of
`TauCeti.HasRapidVerticalDecay`, so the interpolants of
`TauCeti.Analysis.Complex.VerticalStrip.RapidDecay.Interpolation` are rapid symbols. Both spaces
are stable under translation. Moderate symbols pull back along the complexification of a
real-linear map, given by a real matrix, and rapid symbols along that of an injective one.

## Main definitions

* `TauCeti.moderateSymbols ι`: the subalgebra of moderate symbols.
* `TauCeti.rapidSymbols ι`: the subspace of rapid symbols.

## Main results

* `TauCeti.mem_moderateSymbols_iff_exists_norm_le`: a moderate symbol is an entire function
  bounded on each vertical strip by a multiple of `(1 + ‖z‖) ^ k`, for some `k : ℕ`.
* `MvPolynomial.eval_mem_moderateSymbols`: polynomials are moderate symbols.
* `TauCeti.shiftedModerateSymbols_singleton_top_zero`,
  `TauCeti.shiftedRapidSymbols_singleton_top_zero`: the symbol spaces of a set `Θ` of pairs are the
  vertical strip symbols for the trivial pair `(⊤, {0})`, and are contained in them whenever `Θ`
  contains it (`TauCeti.shiftedModerateSymbols_le_moderateSymbols`,
  `TauCeti.shiftedRapidSymbols_le_rapidSymbols`).
* `TauCeti.comp_mulVec_mem_moderateSymbols`, `TauCeti.comp_mulVec_mem_rapidSymbols`: moderate
  symbols pull back along real matrices, and rapid symbols along injective ones.
* `TauCeti.exists_eVerticalStripSeminorm_comp_mulVec_le`: along an injective real matrix `A`,
  pullback widens the strip by the factor `‖A‖` and costs a constant factor in each seminorm.
* `TauCeti.mem_rapidSymbols_iff_hasRapidVerticalDecay`: rapid symbols are the entire functions
  decaying rapidly on vertical strips.
* `TauCeti.rapidSymbols_le_moderateSymbols`, `TauCeti.mul_mem_rapidSymbols`: rapid symbols are
  moderate, and form an ideal among them.
* `TauCeti.cexp_sum_sq_mem_rapidSymbols`, `TauCeti.one_notMem_rapidSymbols`: the Gaussian
  `exp (∑ i, z i ^ 2)` is a rapid symbol, while the constant `1` is not in positive dimension.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021), §2.1, Definition 2.3,
  and §2.2, Definition 2.8 and Remark 2.9.
-/

public section

open Complex MvPolynomial

open scoped ENNReal Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] {Θ : Set (Submodule ℝ (ι → ℝ) × Set (ι → ℝ))}
  {μ ν : (ι → ℂ) → ℂ}

/-! ### Moderate symbols -/

/-- The **moderate symbols** on `ι → ℂ`: the entire functions `μ` such that for every width `M`
some vertical strip seminorm `p_{M,r}(μ)` is finite, that is, `μ` grows at most polynomially on
each vertical strip `‖Re z‖ ≤ M`. They form a unital subalgebra of the functions on `ι → ℂ`. -/
def moderateSymbols (ι : Type*) [Fintype ι] : Subalgebra ℂ ((ι → ℂ) → ℂ) :=
  shiftedModerateSymbols {(⊤, {0})}

/-- For the trivial involution, whose pair is `(⊤, {0})`, the moderate symbols are the moderate
symbols on vertical strips. -/
@[simp]
theorem shiftedModerateSymbols_singleton_top_zero :
    shiftedModerateSymbols {((⊤ : Submodule ℝ (ι → ℝ)), ({0} : Set (ι → ℝ)))} =
      moderateSymbols ι := by
  rw [moderateSymbols]

/-- If `Θ` contains the trivial pair `(⊤, {0})`, its moderate symbols are moderate symbols on
vertical strips. -/
theorem shiftedModerateSymbols_le_moderateSymbols (h : ((⊤ : Submodule ℝ (ι → ℝ)),
    ({0} : Set (ι → ℝ))) ∈ Θ) :
    shiftedModerateSymbols Θ ≤ moderateSymbols ι :=
  shiftedModerateSymbols_singleton_top_zero (ι := ι) ▸
    shiftedModerateSymbols_anti (Set.singleton_subset_iff.2 h)

theorem mem_moderateSymbols_iff :
    μ ∈ moderateSymbols ι ↔
      Differentiable ℂ μ ∧ ∀ M : ℝ, ∃ r : ℝ, eVerticalStripSeminorm M r μ ≠ ∞ := by
  simp only [moderateSymbols, mem_shiftedModerateSymbols_iff, Set.forall_mem_singleton,
    eWeightedSupSeminorm_shiftedStrip_top_singleton_zero]

theorem differentiable_of_mem_moderateSymbols (hμ : μ ∈ moderateSymbols ι) :
    Differentiable ℂ μ :=
  (mem_moderateSymbols_iff.1 hμ).1

/-- A moderate symbol is an entire function bounded on each vertical strip by a multiple of
`(1 + ‖z‖) ^ k`, for some natural number `k` depending on the strip. -/
theorem mem_moderateSymbols_iff_exists_norm_le :
    μ ∈ moderateSymbols ι ↔ Differentiable ℂ μ ∧ ∀ M : ℝ, ∃ C : ℝ, ∃ k : ℕ, ∀ z : ι → ℂ,
      ‖fun i ↦ (z i).re‖ ≤ M → ‖μ z‖ ≤ C * (1 + ‖z‖) ^ k := by
  simp only [moderateSymbols, mem_shiftedModerateSymbols_iff_exists_norm_le,
    Set.forall_mem_singleton, shiftedStrip_top_singleton_zero, Set.mem_ofPred_eq]

/-- A moderate symbol has a polynomial bound with nonnegative constant on each vertical strip. -/
theorem exists_norm_le_of_mem_moderateSymbols (hμ : μ ∈ moderateSymbols ι) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ z : ι → ℂ,
      ‖fun i ↦ (z i).re‖ ≤ M → ‖μ z‖ ≤ C * (1 + ‖z‖) ^ k := by
  obtain ⟨C, k, hC⟩ := (mem_moderateSymbols_iff_exists_norm_le.1 hμ).2 M
  exact ⟨max C 0, le_max_right C 0, k, fun z hz ↦
    (hC z hz).trans (by gcongr; exact le_max_left C 0)⟩

/-- **Translation.** Translating a moderate symbol gives a moderate symbol. -/
theorem comp_add_mem_moderateSymbols (hμ : μ ∈ moderateSymbols ι) (a : ι → ℂ) :
    (fun z ↦ μ (z + a)) ∈ moderateSymbols ι := by
  rw [mem_moderateSymbols_iff] at hμ ⊢
  refine ⟨hμ.1.comp (differentiable_id.add_const a), fun M ↦ ?_⟩
  obtain ⟨r, hr⟩ := hμ.2 (M + ‖fun i ↦ (a i).re‖)
  exact ⟨r, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr)
    (eVerticalStripSeminorm_comp_add_le M r μ a)⟩

/-- **Pullback along a real-linear map.** Let `A` be a real matrix, viewed as a linear map
`(ι → ℝ) → (κ → ℝ)`. If `μ` is a moderate symbol on `κ → ℂ`, then `μ` composed with the
complexification `z ↦ A *ᵥ z` of that map is a moderate symbol on `ι → ℂ`: it sends the strip of
width `M` into the strip of width `‖A‖ M`. -/
theorem comp_mulVec_mem_moderateSymbols {κ : Type*} [Fintype κ] {μ : (κ → ℂ) → ℂ}
    (hμ : μ ∈ moderateSymbols κ) (A : Matrix κ ι ℝ) :
    (fun z ↦ μ (A.map (↑) *ᵥ z)) ∈ moderateSymbols ι := by
  let := Matrix.linftyOpNormedAddCommGroup (m := κ) (n := ι) (α := ℝ)
  let := Matrix.linftyOpNormedAddCommGroup (m := κ) (n := ι) (α := ℂ)
  set A' : Matrix κ ι ℂ := A.map (↑)
  refine mem_moderateSymbols_iff_exists_norm_le.2
    ⟨(differentiable_of_mem_moderateSymbols hμ).comp
      (Matrix.mulVecLin A').toContinuousLinearMap.differentiable, fun M ↦ ?_⟩
  obtain ⟨C, hC0, k, hC⟩ := exists_norm_le_of_mem_moderateSymbols hμ (‖A‖ * M)
  refine ⟨C * (1 + ‖A'‖) ^ k, k, fun z hz ↦ ?_⟩
  have hw : 1 + ‖A' *ᵥ z‖ ≤ (1 + ‖A'‖) * (1 + ‖z‖) := by
    nlinarith [Matrix.linfty_opNorm_mulVec A' z, norm_nonneg A', norm_nonneg z]
  calc ‖μ (A' *ᵥ z)‖ ≤ C * (1 + ‖A' *ᵥ z‖) ^ k := hC _ (Matrix.norm_re_map_ofReal_mulVec_le A hz)
    _ ≤ C * ((1 + ‖A'‖) * (1 + ‖z‖)) ^ k := by gcongr
    _ = C * (1 + ‖A'‖) ^ k * (1 + ‖z‖) ^ k := by rw [mul_pow, mul_assoc]

end TauCeti

namespace MvPolynomial

open TauCeti

variable {ι : Type*} [Fintype ι]

/-- Every polynomial is a moderate symbol. -/
theorem eval_mem_moderateSymbols (p : MvPolynomial ι ℂ) :
    (fun z ↦ eval z p) ∈ moderateSymbols ι :=
  shiftedModerateSymbols_singleton_top_zero (ι := ι) ▸ p.eval_mem_shiftedModerateSymbols _

end MvPolynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι] {Θ : Set (Submodule ℝ (ι → ℝ) × Set (ι → ℝ))}
  {μ ν : (ι → ℂ) → ℂ}

/-! ### Rapid symbols -/

/-- The **rapid symbols** on `ι → ℂ`: the entire functions `μ` all of whose vertical strip
seminorms `p_{M,r}(μ)` are finite, that is, `μ` decays faster than every power of `1 + ‖z‖` on
each vertical strip `‖Re z‖ ≤ M`. They form a subspace of the moderate symbols, and an ideal among
them (`TauCeti.mul_mem_rapidSymbols`). -/
def rapidSymbols (ι : Type*) [Fintype ι] : Submodule ℂ ((ι → ℂ) → ℂ) :=
  shiftedRapidSymbols {(⊤, {0})}

/-- For the trivial involution, whose pair is `(⊤, {0})`, the rapid symbols are the rapid symbols
on vertical strips. -/
@[simp]
theorem shiftedRapidSymbols_singleton_top_zero :
    shiftedRapidSymbols {((⊤ : Submodule ℝ (ι → ℝ)), ({0} : Set (ι → ℝ)))} = rapidSymbols ι := by
  rw [rapidSymbols]

/-- If `Θ` contains the trivial pair `(⊤, {0})`, its rapid symbols are rapid symbols on vertical
strips. -/
theorem shiftedRapidSymbols_le_rapidSymbols (h : ((⊤ : Submodule ℝ (ι → ℝ)),
    ({0} : Set (ι → ℝ))) ∈ Θ) :
    shiftedRapidSymbols Θ ≤ rapidSymbols ι :=
  shiftedRapidSymbols_singleton_top_zero (ι := ι) ▸
    shiftedRapidSymbols_anti (Set.singleton_subset_iff.2 h)

theorem mem_rapidSymbols_iff :
    μ ∈ rapidSymbols ι ↔ Differentiable ℂ μ ∧ ∀ M r : ℝ, eVerticalStripSeminorm M r μ ≠ ∞ := by
  simp only [rapidSymbols, mem_shiftedRapidSymbols_iff, Set.forall_mem_singleton,
    eWeightedSupSeminorm_shiftedStrip_top_singleton_zero]

theorem differentiable_of_mem_rapidSymbols (hμ : μ ∈ rapidSymbols ι) : Differentiable ℂ μ :=
  (mem_rapidSymbols_iff.1 hμ).1

/-- Rapid symbols are exactly the entire functions decaying rapidly on vertical strips; in
particular natural exponents `r` suffice in the definition. -/
theorem mem_rapidSymbols_iff_hasRapidVerticalDecay :
    μ ∈ rapidSymbols ι ↔ Differentiable ℂ μ ∧ HasRapidVerticalDecay μ := by
  simp only [mem_rapidSymbols_iff, eVerticalStripSeminorm_def,
    forall_eWeightedSupSeminorm_ne_top_iff_hasRapidDecay, hasRapidDecay_iff,
    hasRapidVerticalDecay_def, Subtype.forall, Set.domRestrict_apply, Set.mem_ofPred_eq]

/-- Rapid symbols are moderate symbols. -/
theorem rapidSymbols_le_moderateSymbols :
    rapidSymbols ι ≤ Subalgebra.toSubmodule (moderateSymbols ι) := by
  rw [rapidSymbols, moderateSymbols]
  exact shiftedRapidSymbols_le_shiftedModerateSymbols

/-- **Rapid symbols are an ideal of the moderate symbols.** The product of a moderate symbol and
a rapid symbol is a rapid symbol. -/
theorem mul_mem_rapidSymbols (hμ : μ ∈ moderateSymbols ι) (hν : ν ∈ rapidSymbols ι) :
    μ * ν ∈ rapidSymbols ι := by
  rw [rapidSymbols] at hν ⊢
  rw [moderateSymbols] at hμ
  exact mul_mem_shiftedRapidSymbols hμ hν

/-- **Translation.** Translating a rapid symbol gives a rapid symbol. -/
theorem comp_add_mem_rapidSymbols (hμ : μ ∈ rapidSymbols ι) (a : ι → ℂ) :
    (fun z ↦ μ (z + a)) ∈ rapidSymbols ι := by
  rw [mem_rapidSymbols_iff] at hμ ⊢
  exact ⟨hμ.1.comp (differentiable_id.add_const a), fun M r ↦ ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hμ.2 _ r))
    (eVerticalStripSeminorm_comp_add_le M r μ a)⟩

open scoped Matrix.Norms.Operator in
/-- **Pullback estimate along an injective real-linear map.** Let `A` be a real matrix whose
linear map `(ι → ℝ) → (κ → ℝ)` is injective. There is a constant `K ≥ 0` such that pulling back
along the complexification `z ↦ A *ᵥ z` satisfies `p_{M,r}(μ ∘ A) ≤ K ^ |r| p_{‖A‖ M, r}(μ)` for
every width `M`, real exponent `r` and function `μ`, where `‖A‖` is the `L∞` operator norm. -/
theorem exists_eVerticalStripSeminorm_comp_mulVec_le {κ : Type*} [Fintype κ] {A : Matrix κ ι ℝ}
    (hA : Function.Injective A.mulVec) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M r : ℝ) (μ : (κ → ℂ) → ℂ),
      eVerticalStripSeminorm M r (fun z ↦ μ (A.map (↑) *ᵥ z)) ≤
        ENNReal.ofReal (K ^ |r|) * eVerticalStripSeminorm (‖A‖ * M) r μ := by
  -- The complexification of `A` satisfies `‖z‖ ≤ c ‖A *ᵥ z‖` and `‖A *ᵥ z‖ ≤ ‖A‖ ‖z‖`.
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_norm_le_mul_norm_map_ofReal_mulVec hA
  set a := ‖A.map ((↑) : ℝ → ℂ)‖
  have ha : 0 ≤ a := norm_nonneg _
  refine ⟨max (1 + c) (1 + a), le_max_of_le_left (by positivity), fun M r μ ↦
    eVerticalStripSeminorm_comp_le (fun z hz ↦ Matrix.norm_re_map_ofReal_mulVec_le A hz)
      (fun z _ ↦ ?_) (fun z _ ↦ ?_) r μ⟩
  · nlinarith [hc z, norm_nonneg (A.map ((↑) : ℝ → ℂ) *ᵥ z), le_max_left (1 + c) (1 + a)]
  · nlinarith [Matrix.linfty_opNorm_mulVec (A.map ((↑) : ℝ → ℂ)) z, norm_nonneg z,
      le_max_right (1 + c) (1 + a)]

/-- **Pullback along an injective real-linear map.** Let `A` be a real matrix whose linear map
`(ι → ℝ) → (κ → ℝ)` is injective. If `μ` is a rapid symbol on `κ → ℂ`, then `μ` composed with the
complexification `z ↦ A *ᵥ z` of that map is a rapid symbol on `ι → ℂ`. -/
theorem comp_mulVec_mem_rapidSymbols {κ : Type*} [Fintype κ] {μ : (κ → ℂ) → ℂ}
    (hμ : μ ∈ rapidSymbols κ) {A : Matrix κ ι ℝ} (hA : Function.Injective A.mulVec) :
    (fun z ↦ μ (A.map (↑) *ᵥ z)) ∈ rapidSymbols ι := by
  obtain ⟨K, -, hK⟩ := exists_eVerticalStripSeminorm_comp_mulVec_le hA
  rw [mem_rapidSymbols_iff] at hμ ⊢
  refine ⟨hμ.1.comp ?_, fun M r ↦ ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hμ.2 _ r)) (hK M r μ)⟩
  exact (Matrix.mulVecLin (A.map ((↑) : ℝ → ℂ))).toContinuousLinearMap.differentiable

/-- The Gaussian `exp (∑ i, z i ^ 2)` is a rapid symbol. -/
theorem cexp_sum_sq_mem_rapidSymbols : (fun z : ι → ℂ ↦ cexp (∑ i, z i ^ 2)) ∈ rapidSymbols ι :=
  mem_rapidSymbols_iff_hasRapidVerticalDecay.2 ⟨by fun_prop, hasRapidVerticalDecay_cexp_sum_sq⟩

/-- In positive dimension the constant `1`, a moderate symbol, is not a rapid symbol: along the
imaginary directions it does not decay. -/
theorem one_notMem_rapidSymbols [Nonempty ι] : (1 : (ι → ℂ) → ℂ) ∉ rapidSymbols ι := by
  intro h
  obtain ⟨C, hC⟩ :=
    hasRapidVerticalDecay_def.1 (mem_rapidSymbols_iff_hasRapidVerticalDecay.1 h).2 0 1
  have hz := hC (fun _ ↦ ((|C| : ℝ) : ℂ) * I) (by simp)
  simp only [pi_norm_const, norm_mul, norm_I, norm_real, Real.norm_eq_abs, abs_abs, mul_one,
    pow_one, Pi.one_apply, norm_one] at hz
  linarith [le_abs_self C]

end TauCeti

/-! ### Examples -/

open TauCeti in
/-- The exponential `exp z` is a moderate symbol on `ℂ`, although it grows exponentially along the
real axis: on the strip `|Re z| ≤ M` it is bounded by `exp M`. -/
example : (fun z : Fin 1 → ℂ ↦ Complex.exp (z 0)) ∈ moderateSymbols (Fin 1) := by
  refine mem_moderateSymbols_iff_exists_norm_le.2 ⟨by fun_prop, fun M ↦ ⟨Real.exp M, 0,
    fun z hz ↦ ?_⟩⟩
  rw [Complex.norm_exp, pow_zero, mul_one, Real.exp_le_exp]
  exact (le_abs_self _).trans ((norm_le_pi_norm (fun i ↦ (z i).re) 0).trans hz)

open TauCeti in
/-- The Gaussian `exp (-z ^ 2)` is not a moderate symbol: otherwise its product with the rapid
symbol `exp (z ^ 2)`, the constant `1`, would be rapid. -/
example : (fun z : Fin 1 → ℂ ↦ Complex.exp (-∑ i, z i ^ 2)) ∉ moderateSymbols (Fin 1) := by
  intro h
  have heq : ((fun z : Fin 1 → ℂ ↦ Complex.exp (-∑ i, z i ^ 2)) *
      fun z ↦ Complex.exp (∑ i, z i ^ 2)) = 1 := by
    ext z
    simp [← Complex.exp_add]
  exact one_notMem_rapidSymbols (heq ▸ mul_mem_rapidSymbols h cexp_sum_sq_mem_rapidSymbols)
