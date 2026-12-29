/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Recursion
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import TauCeti.Analysis.Complex.Polynomial.Circle
import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Density of polynomials on the unit circle

For a nonzero finite measure `μ` on the unit circle, the polynomials are dense in `L²(μ)` if and
only if the Verblunsky coefficients of `μ` are not square summable. This is the Kolmogorov–Krein
theorem.

A polynomial `1 - z P` of degree at most `n` reverses to a monic polynomial of degree `n`. Hence
the distance in `L²(μ)` from `z⁻¹` to the polynomials of degree less than `n` is `‖Φₙ‖`, for the
monic orthogonal polynomial `Φₙ = monicOP μ n`, and `z⁻¹` is a limit of polynomials exactly when
these norms have infimum `0`. If it is, then so is every `z⁻ᵏ P`, since
`z⁻¹ P = P(0) z⁻¹ + Q` with a polynomial `Q`. These functions are uniformly dense in the continuous
functions by the Stone–Weierstrass theorem, and continuous functions are dense in `L²(μ)`.

For a nontrivial measure `‖Φₙ‖² = μ(circle) ∏_{j<n} (1 - |αⱼ|²)`, and the products tend to `0`
exactly when `∑ |αⱼ|²` diverges. A nonzero measure carried by a finite set satisfies both sides:
`Φₙ` has norm `0` for large `n`, and the coefficients do not tend to `0`, because they are
values of a continuous function at the powers of an element of a compact group.

## Main statements

* `MeasureTheory.Measure.polynomial_dense_iff`: the **Kolmogorov–Krein theorem**, the polynomials
  are dense in `L²(μ)` if and only if `∑ |αₙ|²` diverges.
* `MeasureTheory.Measure.polynomial_dense_iff_forall_exists_polyInner_monicOP_lt`: for every
  measure, the polynomials are dense in `L²(μ)` if and only if the norms of the monic orthogonal
  polynomials have infimum `0`.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), §2 of the preprint
  arXiv:math/0502485v1, Theorem 2.2.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorem 8.5.2, p. 245.
-/

public section

open Filter MeasureTheory Polynomial ComplexConjugate Topology

namespace TauCeti

variable {μ : Measure Circle}

/-! ## Approximation of `z⁻¹` by polynomials -/

/-- The square of the distance from `z⁻¹` to a polynomial `P` is the norm of `1 - z P`. -/
private theorem integral_norm_inv_sub_eval_sq (μ : Measure Circle) (P : ℂ[X]) :
    ∫ z : Circle, ‖(z : ℂ)⁻¹ - P.eval (z : ℂ)‖ ^ 2 ∂μ =
      (polyInner μ (1 - X * P) (1 - X * P)).re := by
  rw [polyInner_self_eq_integral_norm_sq, Complex.ofReal_re]
  congr 1 with z
  have h : (1 - X * P).eval (z : ℂ) = z * ((z : ℂ)⁻¹ - P.eval (z : ℂ)) := by
    rw [mul_sub, mul_inv_cancel₀ z.coe_ne_zero]
    simp
  rw [h, norm_mul, Circle.norm_coe, one_mul]

/-- The function `z⁻¹` is a limit of polynomials in `L²(μ)` exactly when the norms of the monic
orthogonal polynomials have infimum `0`. -/
private theorem forall_exists_integral_norm_inv_sub_lt_iff (μ : Measure Circle) :
    (∀ ε > (0 : ℝ), ∃ P : ℂ[X], ∫ z : Circle, ‖(z : ℂ)⁻¹ - P.eval (z : ℂ)‖ ^ 2 ∂μ < ε) ↔
      ∀ ε > (0 : ℝ), ∃ n, (polyInner μ (monicOP μ n) (monicOP μ n)).re < ε := by
  simp only [integral_norm_inv_sub_eval_sq]
  refine forall₂_congr fun ε _ ↦ ⟨?_, ?_⟩
  · rintro ⟨P, hP⟩
    -- The reversal of `1 - X P` is monic.
    have hdeg : (1 - X * P).natDegree ≤ P.natDegree + 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_mul_le).trans (by rw [natDegree_X, add_comm])
    have hcoeff : (reversedPoly (P.natDegree + 1) (1 - X * P)).coeff (P.natDegree + 1) = 1 := by
      simp [coeff_reversedPoly, revAt_le]
    have hle : (reversedPoly (P.natDegree + 1) (1 - X * P)).natDegree ≤ P.natDegree + 1 :=
      natDegree_reversedPoly_le hdeg
    refine ⟨P.natDegree + 1, (polyInner_monicOP_le μ (monic_of_natDegree_le_of_coeff_eq_one _ hle
      hcoeff) (natDegree_eq_of_le_of_coeff_ne_zero hle (hcoeff ▸ one_ne_zero))).trans_lt ?_⟩
    rwa [polyInner_reversedPoly_reversedPoly μ hdeg hdeg]
  · rintro ⟨n, hn⟩
    refine ⟨-(reversedPoly n (monicOP μ n)).divX, ?_⟩
    have h : 1 - X * -(reversedPoly n (monicOP μ n)).divX = reversedPoly n (monicOP μ n) := by
      conv_rhs => rw [← divX_mul_X_add (reversedPoly n (monicOP μ n)),
        coeff_zero_reversedPoly_monicOP, C_1]
      ring
    rwa [h, polyInner_reversedPoly_reversedPoly μ (natDegree_monicOP μ n).le
      (natDegree_monicOP μ n).le]

/-! ## Laurent polynomials -/

/-- The inclusion of the circle in the plane. -/
private noncomputable def coeMap : C(Circle, ℂ) := ⟨fun z ↦ z, by fun_prop⟩

@[simp]
private theorem coeMap_apply (z : Circle) : coeMap z = z := rfl

private theorem star_coeMap_mul_coeMap : star coeMap * coeMap = 1 := by
  ext z
  simp [← Circle.coe_inv_eq_conj]

/-- On the circle every element of the star algebra generated by `z` is `z⁻ᵏ P` for a
polynomial `P`. -/
private theorem exists_star_pow_mul_aeval_eq {g : C(Circle, ℂ)}
    (hg : g ∈ StarAlgebra.adjoin ℂ {coeMap}) :
    ∃ (k : ℕ) (P : ℂ[X]), g = star coeMap ^ k * aeval coeMap P := by
  induction hg using StarAlgebra.adjoin_induction with
  | mem g hg => exact ⟨0, X, by simp_all⟩
  | algebraMap c => exact ⟨0, C c, by simp⟩
  | add g h _ _ hg hh =>
    obtain ⟨k, P, rfl⟩ := hg
    obtain ⟨l, Q, rfl⟩ := hh
    refine ⟨k + l, X ^ l * P + X ^ k * Q, ?_⟩
    have hk := congrArg (· ^ k) star_coeMap_mul_coeMap
    have hl := congrArg (· ^ l) star_coeMap_mul_coeMap
    simp only [mul_pow, one_pow] at hk hl
    simp only [map_add, map_mul, map_pow, aeval_X]
    linear_combination -(star coeMap ^ k * aeval coeMap P) * hl -
      (star coeMap ^ l * aeval coeMap Q) * hk
  | mul g h _ _ hg hh =>
    obtain ⟨k, P, rfl⟩ := hg
    obtain ⟨l, Q, rfl⟩ := hh
    exact ⟨k + l, P * Q, by rw [map_mul]; ring⟩
  | star g _ hg =>
    obtain ⟨k, P, rfl⟩ := hg
    refine ⟨P.natDegree, X ^ k * reversedPoly P.natDegree P, ?_⟩
    ext z
    have h : conj (z : ℂ) ^ P.natDegree * (z : ℂ) ^ P.natDegree = 1 := by
      rw [← mul_pow, Complex.conj_mul', Circle.norm_coe]
      simp
    simp only [ContinuousMap.star_apply, mul_apply, pow_apply, coeMap_apply,
      aeval_continuousMap_apply, star_mul', star_pow, RCLike.star_def,
      Complex.conj_conj, eval_mul, eval_pow, eval_X, eval_reversedPoly le_rfl]
    linear_combination -((z : ℂ) ^ k * conj (P.eval (z : ℂ))) * h

section Dense

variable [IsFiniteMeasure μ]

/-- The square of the norm of a continuous function in `L²(μ)`. -/
private theorem norm_toLp_sq (g : C(Circle, ℂ)) :
    ‖ContinuousMap.toLp 2 μ ℂ g‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g] with z hz
  rw [hz]

/-- Multiplication by `z⁻¹` preserves the norm of `L²(μ)`. -/
private theorem norm_toLp_star_coeMap_pow_mul (k : ℕ) (g : C(Circle, ℂ)) :
    ‖ContinuousMap.toLp 2 μ ℂ (star coeMap ^ k * g)‖ = ‖ContinuousMap.toLp 2 μ ℂ g‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toLp_sq, norm_toLp_sq]
  simp

variable (μ) in
/-- The closure of the polynomials in `L²(μ)`. -/
private noncomputable def polyClosure : Submodule ℂ (Lp ℂ 2 μ) :=
  (LinearMap.range ((ContinuousMap.toLp 2 μ ℂ).toLinearMap ∘ₗ
    (aeval (R := ℂ) coeMap).toLinearMap)).topologicalClosure

private theorem isClosed_polyClosure : IsClosed (polyClosure μ : Set (Lp ℂ 2 μ)) :=
  Submodule.isClosed_topologicalClosure _

private theorem mem_polyClosure_iff {F : Lp ℂ 2 μ} :
    F ∈ polyClosure μ ↔
      ∀ ε > 0, ∃ P : ℂ[X], ‖F - ContinuousMap.toLp 2 μ ℂ (aeval coeMap P)‖ < ε := by
  rw [polyClosure, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  simp [dist_eq_norm]

/-- A square integrable function lies in the closure of the polynomials exactly when its mean
square distance to them is `0`. -/
private theorem toLp_mem_polyClosure_iff {f : Circle → ℂ} (hf : MemLp f 2 μ) :
    hf.toLp f ∈ polyClosure μ ↔
      ∀ ε > (0 : ℝ), ∃ P : ℂ[X], ∫ z, ‖f z - P.eval (z : ℂ)‖ ^ 2 ∂μ < ε := by
  have h (P : ℂ[X]) : ‖hf.toLp f - ContinuousMap.toLp 2 μ ℂ (aeval coeMap P)‖ ^ 2 =
      ∫ z, ‖f z - P.eval (z : ℂ)‖ ^ 2 ∂μ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (aeval coeMap P),
      Lp.coeFn_sub (hf.toLp f) (ContinuousMap.toLp 2 μ ℂ (aeval coeMap P))] with z h₁ h₂ h₃
    rw [h₃, Pi.sub_apply, h₁, h₂, aeval_continuousMap_apply]
    rfl
  rw [mem_polyClosure_iff]
  refine ⟨fun H ε hε ↦ ?_, fun H ε hε ↦ ?_⟩
  · obtain ⟨P, hP⟩ := H (√ε) (Real.sqrt_pos.2 hε)
    exact ⟨P, h P ▸ (Real.lt_sqrt (norm_nonneg _)).1 hP⟩
  · obtain ⟨P, hP⟩ := H (ε ^ 2) (by positivity)
    exact ⟨P, lt_of_pow_lt_pow_left₀ 2 hε.le ((h P).trans_lt hP)⟩

/-- If `z⁻¹` is a limit of polynomials, then so is `z⁻ᵏ P` for every polynomial `P`: write
`z⁻¹ P = P(0) z⁻¹ + Q` with a polynomial `Q`. -/
private theorem toLp_star_coeMap_pow_mul_mem
    (h : ContinuousMap.toLp 2 μ ℂ (star coeMap) ∈ polyClosure μ) (k : ℕ) (P : ℂ[X]) :
    ContinuousMap.toLp 2 μ ℂ (star coeMap ^ k * aeval coeMap P) ∈ polyClosure μ := by
  induction k generalizing P with
  | zero => exact mem_polyClosure_iff.2 fun ε hε ↦ ⟨P, by simpa using hε⟩
  | succ k ih =>
    have hz : ContinuousMap.toLp 2 μ ℂ (star coeMap ^ k * star coeMap) ∈ polyClosure μ := by
      rw [← SetLike.mem_coe, ← isClosed_polyClosure.closure_eq,
        Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨Q, hQ⟩ := mem_polyClosure_iff.1 h ε hε
      refine ⟨_, ih Q, ?_⟩
      rwa [dist_eq_norm, ← map_sub, ← mul_sub, norm_toLp_star_coeMap_pow_mul, map_sub]
    have hP : star coeMap ^ (k + 1) * aeval coeMap P =
        star coeMap ^ k * aeval coeMap P.divX + P.coeff 0 • (star coeMap ^ k * star coeMap) := by
      conv_lhs => rw [← divX_mul_X_add P]
      rw [map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, pow_succ, mul_add,
        mul_smul_comm, mul_one]
      linear_combination star coeMap ^ k * aeval coeMap P.divX * star_coeMap_mul_coeMap
    rw [hP, map_add, map_smul]
    exact add_mem (ih _) (Submodule.smul_mem _ _ hz)

/-- If `z⁻¹` is a limit of polynomials in `L²(μ)`, then the polynomials are dense. -/
private theorem polyClosure_eq_top
    (h : ContinuousMap.toLp 2 μ ℂ (star coeMap) ∈ polyClosure μ) : polyClosure μ = ⊤ := by
  have hsep : (StarAlgebra.adjoin ℂ {coeMap}).toSubalgebra.SeparatesPoints := fun z w hzw ↦
    ⟨coeMap, ⟨coeMap, StarAlgebra.self_mem_adjoin_singleton ℂ _, rfl⟩,
      fun H ↦ hzw (Circle.ext H)⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep
  have hC (g : C(Circle, ℂ)) : ContinuousMap.toLp 2 μ ℂ g ∈ polyClosure μ := by
    have hg : g ∈ closure (StarAlgebra.adjoin ℂ {coeMap} : Set C(Circle, ℂ)) := by
      rw [← StarSubalgebra.topologicalClosure_coe, htop]
      trivial
    refine closure_minimal (t := ContinuousMap.toLp 2 μ ℂ ⁻¹' (polyClosure μ : Set (Lp ℂ 2 μ)))
      (fun g hg ↦ ?_) (isClosed_polyClosure.preimage (ContinuousMap.toLp 2 μ ℂ).continuous) hg
    obtain ⟨k, P, rfl⟩ := exists_star_pow_mul_aeval_eq hg
    exact toLp_star_coeMap_pow_mul_mem h k P
  refine Submodule.eq_top_iff'.2 fun F ↦ ?_
  exact isClosed_polyClosure.closure_subset_iff.2 (Set.range_subset_iff.2 hC)
    (ContinuousMap.toLp_denseRange ℂ μ ℂ ENNReal.ofNat_ne_top F)

end Dense

/-- For a measure of infinite mass, the constant `1` is not at finite distance from a square
integrable function `f`, so the integral of `‖f - 1‖ ^ 2` is `0` by convention. -/
private theorem integral_norm_sub_eval_one_sq_eq_zero (hfin : ¬IsFiniteMeasure μ) {f : Circle → ℂ}
    (hf : MemLp f 2 μ) : ∫ z, ‖f z - (1 : ℂ[X]).eval (z : ℂ)‖ ^ 2 ∂μ = 0 := by
  refine integral_undef fun hint ↦ hfin ?_
  simp only [eval_one] at hint
  have h1 : MemLp (fun _ : Circle ↦ (1 : ℂ)) 2 μ := by
    simpa using hf.sub ((memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable.sub
      aestronglyMeasurable_const)).2 hint)
  exact ⟨((memLp_const_iff ENNReal.ofNat_ne_top).1 h1).resolve_left one_ne_zero⟩

/-- **Density of polynomials and the norms of the orthogonal polynomials.** For a measure `μ` on
the unit circle, the polynomials are dense in `L²(μ)` if and only if the norms in `L²(μ)` of the
monic orthogonal polynomials have infimum `0`. The measure may be trivial or zero. For a measure of
infinite mass both sides hold, by the convention that the integral of a nonintegrable function
is `0`. -/
theorem _root_.MeasureTheory.Measure.polynomial_dense_iff_forall_exists_polyInner_monicOP_lt
    (μ : Measure Circle) :
    (∀ f : Circle → ℂ, MemLp f 2 μ → ∀ ε > (0 : ℝ),
        ∃ P : ℂ[X], ∫ z, ‖f z - P.eval (z : ℂ)‖ ^ 2 ∂μ < ε) ↔
      ∀ ε > (0 : ℝ), ∃ n, (polyInner μ (monicOP μ n) (monicOP μ n)).re < ε := by
  by_cases hfin : IsFiniteMeasure μ
  swap
  · refine iff_of_true (fun f hf ε hε ↦ ⟨1, ?_⟩) fun ε hε ↦ ⟨0, ?_⟩
    · rwa [integral_norm_sub_eval_one_sq_eq_zero hfin hf]
    · rwa [monicOP_eq_X_pow_of_not_isFiniteMeasure hfin,
        polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure hfin, Complex.zero_re]
  rw [← forall_exists_integral_norm_inv_sub_lt_iff]
  have hmem : MemLp (fun z : Circle ↦ (z : ℂ)⁻¹) 2 μ := by
    have hc : Continuous fun z : Circle ↦ (z : ℂ)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun z ↦ z.coe_ne_zero
    exact .of_bound hc.aestronglyMeasurable 1 (.of_forall fun z ↦ by simp)
  refine ⟨fun h ↦ h _ hmem, fun h f hf ↦ ?_⟩
  rw [← toLp_mem_polyClosure_iff hf, polyClosure_eq_top]
  · trivial
  rw [← toLp_mem_polyClosure_iff hmem] at h
  convert h using 1
  refine Lp.ext ?_
  filter_upwards [hmem.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (star coeMap)]
    with z h₁ h₂
  rw [h₁, h₂]
  simp [← Circle.coe_inv_eq_conj]

/-! ## Measures carried by a finite set -/

/-- For a measure carried by a finite set, a finite set of atoms carries it. -/
private theorem exists_finset_atoms (h : ¬IsNontrivial μ) :
    ∃ s : Finset Circle, μ (↑s)ᶜ = 0 ∧ ∀ ζ ∈ s, μ {ζ} ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : Finset Circle, μ (↑t)ᶜ = 0 := by
    simpa only [isNontrivial_iff, not_forall, not_not] using h
  refine ⟨t.filter fun ζ ↦ μ {ζ} ≠ 0, ?_, fun ζ hζ ↦ (Finset.mem_filter.1 hζ).2⟩
  refine measure_mono_null (t := (↑t)ᶜ ∪ ⋃ ζ ∈ t.filter fun ζ ↦ μ {ζ} = 0, {ζ}) (fun z hz ↦ ?_)
    (measure_union_null ht ((measure_biUnion_null_iff (Finset.countable_toSet _)).2
      fun ζ hζ ↦ (Finset.mem_filter.1 hζ).2))
  by_cases hzt : z ∈ t <;> simp_all

/-- If the finite set `s` carries `μ`, then `Φₙ` has norm `0` for `n` at least the number of points
of `s`, by comparison with a multiple of `∏ (X - ζ)`. -/
private theorem polyInner_monicOP_self_eq_zero {s : Finset Circle} (hs : μ (↑s)ᶜ = 0) {n : ℕ}
    (hn : s.card ≤ n) : polyInner μ (monicOP μ n) (monicOP μ n) = 0 := by
  let p : ℂ[X] := X ^ (n - s.card) * ∏ ζ ∈ s, (X - C (ζ : ℂ))
  have hp : p.Monic := (monic_X_pow _).mul (monic_prod_of_monic _ _ fun ζ _ ↦ monic_X_sub_C _)
  have hdeg : p.natDegree = n := by
    rw [(monic_X_pow _).natDegree_mul (monic_prod_of_monic _ _ fun ζ _ ↦ monic_X_sub_C _),
      natDegree_X_pow, natDegree_prod_of_monic _ _ fun ζ _ ↦ monic_X_sub_C _]
    simp [hn]
  have hp0 : polyInner μ p p = 0 := by
    rw [polyInner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 hs] with z hz
    have hz : p.eval (z : ℂ) = 0 := by
      simp only [p, eval_mul, eval_prod]
      rw [Finset.prod_eq_zero (i := z) (by simpa using hz) (by simp), mul_zero]
    simp [hz]
  have h := polyInner_monicOP_le μ hp hdeg
  rw [hp0, Complex.zero_re] at h
  rw [polyInner_self_eq_integral_norm_sq] at h ⊢
  rw [Complex.ofReal_re] at h
  rw [h.antisymm (integral_nonneg fun _ ↦ by positivity), Complex.ofReal_zero]

/-- A nonzero finite measure carried by a finite set is carried by the set `s` of its atoms, and
`Xⁿ - Φₙ` with `n ≥ card s` interpolates `zⁿ` at the points of `s`. So the constant coefficient of
`Φₙ` is a combination of the numbers `ζⁿ` with `ζ ∈ s`, whose weights, the values at `0` of the
Lagrange basis polynomials, have sum `1`. -/
private theorem exists_coeff_zero_monicOP_eq_neg_sum [IsFiniteMeasure μ] [NeZero μ]
    (h : ¬IsNontrivial μ) :
    ∃ (s : Finset Circle) (b : Circle → ℂ), ∑ ζ ∈ s, b ζ = 1 ∧
      ∀ n, s.card ≤ n → (monicOP μ n).coeff 0 = -∑ ζ ∈ s, (ζ : ℂ) ^ n * b ζ := by
  classical
  obtain ⟨s, hs, hatom⟩ := exists_finset_atoms h
  have hne : s.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    exact NeZero.ne μ (Measure.measure_univ_eq_zero.1 (by simpa using hs))
  have hinj : Set.InjOn (fun z : Circle ↦ (z : ℂ)) s := fun _ _ _ _ h ↦ Circle.ext h
  refine ⟨s, fun ζ ↦ (Lagrange.basis s (fun z : Circle ↦ (z : ℂ)) ζ).eval 0, ?_, fun n hn ↦ ?_⟩
  · simpa [eval_finsetSum] using congrArg (eval 0) (Lagrange.sum_basis hinj hne)
  have hdeg : (X ^ n - monicOP μ n).degree < (s.card : WithBot ℕ) := by
    have h : X ^ n - monicOP μ n = ∑ k : Fin n,
        C (polyInner μ (monicOP μ k) (X ^ n) / polyInner μ (monicOP μ k) (monicOP μ k)) *
          monicOP μ k := by rw [monicOP_def, sub_sub_cancel]
    rw [h]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun k _ ↦ ?_)
    rcases lt_or_ge (k : ℕ) s.card with hk | hk
    · rw [← smul_eq_C_mul]
      refine (degree_smul_le _ _).trans_lt ?_
      rw [degree_monicOP]
      exact_mod_cast hk
    · rw [polyInner_monicOP_self_eq_zero hs hk, div_zero, C_0, zero_mul, degree_zero]
      exact WithBot.bot_lt_coe _
  have heval : ∀ ζ ∈ s, (X ^ n - monicOP μ n).eval (ζ : ℂ) = (ζ : ℂ) ^ n := fun ζ hζ ↦ by
    have h := ae_eval_eq_zero_of_polyInner_self_eq_zero (polyInner_monicOP_self_eq_zero hs hn)
    have h0 : (monicOP μ n).eval (ζ : ℂ) = 0 := by
      by_contra hne
      exact hatom ζ hζ (measure_mono_null (by simpa using hne) (ae_iff.1 h))
    simp [h0]
  have h := congrArg (eval 0) (Lagrange.eq_interpolate_of_eval_eq _ hinj hdeg heval)
  rw [Lagrange.interpolate_apply, eval_finsetSum] at h
  simp only [eval_sub, eval_pow, eval_X, zero_pow (hne.card_pos.trans_le hn).ne', zero_sub,
    eval_mul, eval_C] at h
  rw [coeff_zero_eq_eval_zero, ← h, neg_neg]

/-- The Verblunsky coefficients of a nonzero finite measure carried by a finite set do not tend to
`0`: from some index on they are, up to conjugation, values `F(gⁿ)` of a continuous function on a
compact group, and `1` is a cluster point of the powers `gⁿ`. -/
private theorem not_tendsto_norm_verblunsky [IsFiniteMeasure μ] [NeZero μ] (h : ¬IsNontrivial μ) :
    ¬Tendsto (fun n ↦ ‖verblunsky μ n‖) atTop (𝓝 0) := by
  intro hlim
  obtain ⟨s, b, hb, hcoeff⟩ := exists_coeff_zero_monicOP_eq_neg_sum h
  let F : (Circle → Circle) → ℂ := fun x ↦ ∑ ζ ∈ s, (x ζ : ℂ) * b ζ
  have hF : Continuous F := by fun_prop
  have hF1 : F 1 = 1 := by simpa [F] using hb
  have hF0 : Tendsto (fun n ↦ F (id ^ n)) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_zero_iff_norm_tendsto_zero.2
      (hlim.congr' ?_))
    filter_upwards [eventually_ge_atTop s.card] with n hn
    rw [verblunsky_def, norm_neg, RCLike.norm_conj, hcoeff _ (hn.trans n.le_succ),
      norm_neg]
    simp [F]
  have hcl := (mapClusterPt_one_atTop_pow (id : Circle → Circle)).continuousAt_comp hF.continuousAt
  have := ClusterPt.mono hcl hF0
  exact one_ne_zero (hF1.symm.trans (eq_of_nhds_neBot this))

/-! ## The Kolmogorov–Krein theorem -/

/-- **The Kolmogorov–Krein theorem.** For a nonzero finite measure `μ` on the unit circle, the
polynomials are dense in `L²(μ)` if and only if the Verblunsky coefficients of `μ` are not square
summable. The measure may be carried by a finite set. For `μ = 0` the statement fails: all
coefficients are `0` and every function is `0` almost everywhere. -/
theorem _root_.MeasureTheory.Measure.polynomial_dense_iff (μ : Measure Circle) [IsFiniteMeasure μ]
    [NeZero μ] :
    (∀ f : Circle → ℂ, MemLp f 2 μ → ∀ ε > (0 : ℝ),
        ∃ P : ℂ[X], ∫ z, ‖f z - P.eval (z : ℂ)‖ ^ 2 ∂μ < ε) ↔
      ¬Summable fun n ↦ ‖verblunsky μ n‖ ^ 2 := by
  rw [μ.polynomial_dense_iff_forall_exists_polyInner_monicOP_lt]
  by_cases hμ : IsNontrivial μ
  swap
  · obtain ⟨s, hs, -⟩ := exists_finset_atoms hμ
    refine iff_of_true (fun ε hε ↦ ⟨s.card, ?_⟩) fun hsum ↦ not_tendsto_norm_verblunsky hμ ?_
    · rwa [polyInner_monicOP_self_eq_zero hs le_rfl, Complex.zero_re]
    · simpa using hsum.tendsto_atTop_zero.sqrt
  have hm : 0 < μ.real Set.univ := measureReal_univ_pos
  have hprod := hasProd_one_sub_zero_iff (u := fun n ↦ ‖verblunsky μ n‖ ^ 2)
    (fun _ ↦ sq_nonneg _) fun n ↦ pow_le_one₀ (norm_nonneg _) (norm_verblunsky_lt_one hμ n).le
  have hne : ¬∃ n, ‖verblunsky μ n‖ ^ 2 = 1 := by
    rintro ⟨n, hn⟩
    exact (pow_lt_one₀ (norm_nonneg _) (norm_verblunsky_lt_one hμ n) two_ne_zero).ne hn
  simp only [hne, false_or] at hprod
  simp only [polyInner_monicOP_self hμ, Complex.ofReal_re]
  refine ⟨fun H hsum ↦ ?_, fun H ε hε ↦ ?_⟩
  · -- The decreasing products have a nonzero limit, which bounds them from below.
    have hmul : Multipliable fun n ↦ 1 - ‖verblunsky μ n‖ ^ 2 := by
      simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hsum.neg
    have hlim : Tendsto (verblunskyProd μ) atTop (𝓝 (∏' n, (1 - ‖verblunsky μ n‖ ^ 2))) := by
      simpa only [← verblunskyProd_def] using hmul.hasProd.tendsto_prod_nat
    have hanti : Antitone (verblunskyProd μ) := antitone_nat_of_succ_le fun n ↦ by
      rw [verblunskyProd_succ]
      exact mul_le_of_le_one_right (verblunskyProd_pos hμ n).le (sub_le_self _ (sq_nonneg _))
    have h0 : ∏' n, (1 - ‖verblunsky μ n‖ ^ 2) ≠ 0 := fun h ↦
      hprod.1 (h ▸ hmul.hasProd) hsum
    have hpos := (ge_of_tendsto' hlim fun n ↦ (verblunskyProd_pos hμ n).le).lt_of_ne' h0
    obtain ⟨n, hn⟩ := H _ (mul_pos hm hpos)
    exact (lt_of_mul_lt_mul_left hn hm.le).not_ge (hanti.le_of_tendsto hlim n)
  · have h := (hprod.2 H).tendsto_prod_nat.const_mul (μ.real Set.univ)
    rw [mul_zero] at h
    simpa only [verblunskyProd_def] using (h.eventually_lt_const hε).exists

end TauCeti
