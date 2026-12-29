/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.RayleighQuotients
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Diagonal
public import TauCeti.Examples.Analysis.InnerProductSpace.LinearPMap.Spectral.EssentialSpectrum
public import TauCeti.Examples.Analysis.InnerProductSpace.Variational.WeightedPair.Basic
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Diagonal
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.ReducedBottom
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# The form of `diag(1, 2, 3, …)` and its Rayleigh quotients

On `ℓ²(ℕ, ℂ)` let `A` be the diagonal operator with entries `n + 1`. It represents the closed form
with domain `{x | ∑ (n + 1) |xₙ|² < ∞}` and values `∑ (n + 1) conj (xₙ) yₙ`. The model of this form
is `V = ℓ²(ℕ, ℂ)` with its inner product, included in `ℓ²(ℕ, ℂ)` by the diagonal operator `j` with
entries `1 / √(n + 1)`: the range of `j` is this form domain, and `‖u‖² = ∑ (n + 1) |(j u)ₙ|²`.

* The vector `w` with entries `(n + 1) ^ (-3 / 2)`, written `j v` with `vₙ = 1 / (n + 1)` (the
  vector `v` is `TauCeti.Examples.WeightedPair.x`), lies in the form domain and not in `dom A`,
  although `{u | j u ∈ dom A}` is dense in `V`.
* The line `ℂ w` does not reduce `A`. It meets `dom A` only in `0`, so it has no Rayleigh quotients
  for `A`, while its Rayleigh quotients for the form are the single number
  `(π² / 6) / ∑ 1 / (n + 1)³`. The infima over `dom A` and over the form domain differ.
* The closed span `K` of the basis vectors with an entry `n + 1` that is even reduces `A`. The
  spectrum of the reduced part is `{2, 4, 6, …}`, its least point `2` is the infimum of the
  Rayleigh quotients of the form on `K`, and it is attained at the basis vector with entry `2`. On
  the whole space the infimum is `1`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter LinearPMap Set Topology
open scoped ENNReal InnerProductSpace lp

namespace TauCeti.Examples.FormRayleighQuotients

open EssentialSpectrum (stdBasis)

/-! ### The form and its operator -/

/-- The bounded family `1 / √(n + 1)`. -/
def invSqrt : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n ↦ (((√((n : ℝ) + 1))⁻¹ : ℝ) : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    simp only [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [n.cast_nonneg (α := ℝ)]))⟩⟩

/-- The entries of the family `invSqrt`. -/
@[simp]
theorem invSqrt_apply (n : ℕ) : invSqrt n = (((√((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) :=
  (rfl)

/-- The inclusion of the form domain: the diagonal operator with entries `1 / √(n + 1)`. -/
def incl : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := stdBasis.diagonal invSqrt

/-- The inclusion multiplies the entries by `1 / √(n + 1)`. -/
@[simp]
theorem incl_apply (u : ℓ²(ℕ, ℂ)) (n : ℕ) :
    incl u n = (((√((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) * u n := by
  rw [← HilbertBasis.inner_default_apply, ← stdBasis.repr_apply_apply, incl, stdBasis.repr_diagonal,
    stdBasis.repr_apply_apply, HilbertBasis.inner_default_apply, invSqrt_apply]

/-- The inclusion multiplies the basis vector with index `n` by `1 / √(n + 1)`. -/
theorem incl_stdBasis (n : ℕ) :
    incl (stdBasis n) = (((√((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) • stdBasis n := by
  rw [incl, HilbertBasis.diagonal_apply_self, invSqrt_apply]

private theorem inv_sqrt_ne_zero (n : ℕ) : (((√((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (by positivity)

private theorem inv_sqrt_mul_inv_sqrt (n : ℕ) :
    (((√((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) * (((√((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ) =
      1 := by
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h.le,
    inv_mul_cancel₀ h.ne', Complex.ofReal_one]

/-- The inclusion of the form domain is injective. -/
theorem incl_injective : Function.Injective incl :=
  (injective_iff_map_eq_zero _).2 fun u hu ↦ lp.ext <| funext fun n ↦ by
    have h : incl u n = 0 := by rw [hu, FunLike.coe_zero, Pi.zero_apply]
    rw [incl_apply] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_sqrt_ne_zero n)

/-- The span of the basis vectors is dense. -/
private theorem dense_span_stdBasis :
    Dense (Submodule.span ℂ (range stdBasis) : Set ℓ²(ℕ, ℂ)) :=
  Submodule.dense_iff_topologicalClosure_eq_top.2 stdBasis.dense_span

/-- The inclusion of the form domain has dense range. -/
theorem denseRange_incl : DenseRange incl := by
  refine dense_span_stdBasis.mono (Submodule.span_le (p := LinearMap.range
    (incl : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ))) |>.2 (range_subset_iff.2 fun n ↦ ?_))
  refine ⟨(((√((n : ℝ) + 1))⁻¹ : ℝ) : ℂ)⁻¹ • stdBasis n, ?_⟩
  rw [coe_coe, _root_.map_smul, incl_stdBasis, inv_smul_smul₀ (inv_sqrt_ne_zero n)]

/-- **Check.** The values of the form: `‖u‖² = ∑ (n + 1) |(incl u)ₙ|²`. -/
theorem hasSum_norm_sq (u : ℓ²(ℕ, ℂ)) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖incl u n‖ ^ 2) (‖u‖ ^ 2) := by
  refine (lp.hasSum_norm_sq u).congr_fun fun n ↦ ?_
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [incl_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt h.le]
  field_simp

/-- The vector with entries `√(n + 1) xₙ`, for `x` with `∑ (n + 1) |xₙ|² < ∞`. -/
private def sqrtMul (x : ℓ²(ℕ, ℂ)) (hx : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * ‖x n‖ ^ 2) :
    ℓ²(ℕ, ℂ) :=
  ⟨fun n ↦ ((√((n : ℝ) + 1) : ℝ) : ℂ) * x n, memℓp_gen (hx.congr fun n ↦ by
    have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    norm_num
    rw [mul_pow, sq_abs, Real.sq_sqrt h.le])⟩

private theorem sqrtMul_apply {x : ℓ²(ℕ, ℂ)}
    (hx : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * ‖x n‖ ^ 2) (n : ℕ) :
    sqrtMul x hx n = ((√((n : ℝ) + 1) : ℝ) : ℂ) * x n :=
  rfl

/-- **Check.** The form domain: a vector `x` lies in the range of the inclusion exactly when
`∑ (n + 1) |xₙ|² < ∞`. -/
theorem mem_range_incl_iff {x : ℓ²(ℕ, ℂ)} :
    x ∈ range incl ↔ Summable fun n : ℕ ↦ ((n : ℝ) + 1) * ‖x n‖ ^ 2 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact (hasSum_norm_sq u).summable
  · refine fun hx ↦ ⟨sqrtMul x hx, lp.ext <| funext fun n ↦ ?_⟩
    have h : (0 : ℝ) < √((n : ℝ) + 1) := by positivity
    rw [incl_apply, sqrtMul_apply, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h.ne',
      Complex.ofReal_one, one_mul]

/-- The form in the model: the inner product of `ℓ²(ℕ, ℂ)`. -/
abbrev form : ℓ²(ℕ, ℂ) →L⋆[ℂ] ℓ²(ℕ, ℂ) →L[ℂ] ℂ := innerSL ℂ

/-- The form is Hermitian. -/
theorem form_eq_star (u v : ℓ²(ℕ, ℂ)) : form u v = star (form v u) :=
  (inner_conj_symm u v).symm

/-- The form is coercive on `V`, with constant `1` and without a shift. -/
theorem form_coercive (u : ℓ²(ℕ, ℂ)) :
    1 * ‖u‖ ^ 2 ≤ RCLike.re (form u u) + 0 * ‖incl u‖ ^ 2 := by
  rw [one_mul, zero_mul, add_zero, innerSL_apply_apply, inner_self_eq_norm_sq]

/-- The form has the lower bound `1`. -/
theorem one_mul_norm_incl_sq_le_re_form (u : ℓ²(ℕ, ℂ)) :
    1 * ‖incl u‖ ^ 2 ≤ RCLike.re (form u u) := by
  rw [one_mul, innerSL_apply_apply, inner_self_eq_norm_sq]
  refine hasSum_le (fun n ↦ ?_) (lp.hasSum_norm_sq (incl u)) (hasSum_norm_sq u)
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [n.cast_nonneg (α := ℝ)])

/-- The diagonal operator with entries `n + 1` on `ℓ²(ℕ, ℂ)`. -/
abbrev diagSucc : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ) :=
  stdBasis.diagonalPMap fun n ↦ (((n : ℝ) + 1 : ℝ) : ℂ)

/-- The operator `diagSucc` is self-adjoint. -/
theorem isSelfAdjoint_diagSucc : IsSelfAdjoint diagSucc :=
  stdBasis.isSelfAdjoint_diagonalPMap (funext fun _ ↦ Complex.conj_ofReal _)

private theorem forall_inner_eq_iff {u y : ℓ²(ℕ, ℂ)} :
    (∀ v, form u v = ⟪y, incl v⟫_ℂ) ↔ u = incl y := by
  have h : (∀ v, form u v = ⟪y, incl v⟫_ℂ) ↔ form u = innerSL ℂ y ∘L incl :=
    ⟨fun h ↦ ContinuousLinearMap.ext h, fun h v ↦ DFunLike.congr_fun h v⟩
  have hb (n : ℕ) : form u (stdBasis n) = (innerSL ℂ y ∘L incl) (stdBasis n) ↔
      u n = incl y n := by
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply, incl_stdBasis,
      inner_smul_right, ← inner_conj_symm, ← inner_conj_symm y, HilbertBasis.inner_default_apply,
      HilbertBasis.inner_default_apply, incl_apply, ← (starRingEnd ℂ).injective.eq_iff, map_mul,
      Complex.conj_ofReal, Complex.conj_conj, Complex.conj_conj]
  rw [h]
  exact ⟨fun h ↦ lp.ext <| funext fun n ↦ (hb n).1 (by rw [h]),
    fun h ↦ stdBasis.ext_continuousLinearMap fun n ↦ (hb n).2 (by rw [← h])⟩

/-- **Check.** The form represents the diagonal operator with entries `n + 1`. -/
theorem closedFormOperator_eq_diagSucc :
    closedFormOperator incl incl_injective denseRange_incl form = diagSucc :=
  (eq_closedFormOperator_of_mem_graph_iff _ _ _ _ fun x y ↦ by
    simp only [forall_inner_eq_iff, stdBasis.mem_graph_diagonalPMap_iff,
      HilbertBasis.inner_default_apply, exists_eq_right]
    have h : (∀ n : ℕ, y n = (((n : ℝ) + 1 : ℝ) : ℂ) * x n) ↔ incl (incl y) = x := by
      have hext : (∀ n, incl (incl y) n = x n) ↔ incl (incl y) = x :=
        ⟨fun h ↦ lp.ext (funext h), fun h n ↦ by rw [h]⟩
      refine Iff.trans (forall_congr' fun n ↦ ?_) hext
      have hn := inv_sqrt_mul_inv_sqrt n
      rw [incl_apply, incl_apply, ← mul_assoc]
      refine ⟨fun hy ↦ by rw [hy, ← mul_assoc, hn, one_mul], fun hx ↦ ?_⟩
      rw [← hx, ← mul_assoc, mul_comm (((n : ℝ) + 1 : ℝ) : ℂ), hn, one_mul]
    exact h).symm

/-! ### A vector of the form domain outside the operator domain -/

private theorem norm_x_apply (n : ℕ) :
    ‖(WeightedPair.x : ℓ²(ℕ, ℂ)) n‖ = ((n : ℝ) + 1)⁻¹ := by
  rw [WeightedPair.x_apply, norm_div, norm_one, one_div, ← Nat.cast_succ, Complex.norm_natCast,
    Nat.cast_succ]

/-- **Check.** For the vector `v` with entries `1 / (n + 1)`, `‖v‖² = ∑ 1 / (n + 1)² = π² / 6`. -/
theorem norm_x_sq : ‖(WeightedPair.x : ℓ²(ℕ, ℂ))‖ ^ 2 = Real.pi ^ 2 / 6 := by
  refine (lp.hasSum_norm_sq _).unique ?_
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).2 hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero] at h
  refine h.congr_fun fun n ↦ ?_
  rw [norm_x_apply, inv_pow, one_div, Nat.cast_add, Nat.cast_one]

private theorem norm_incl_x_apply_sq (n : ℕ) :
    ‖incl WeightedPair.x n‖ ^ 2 = 1 / ((n : ℝ) + 1) ^ 3 := by
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [incl_apply, norm_mul, norm_x_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    mul_pow, inv_pow, Real.sq_sqrt h.le]
  field_simp

/-- **Check.** `‖incl v‖² = ∑ 1 / (n + 1)³`. -/
theorem norm_incl_x_sq : ‖incl WeightedPair.x‖ ^ 2 = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 :=
  ((lp.hasSum_norm_sq _).congr_fun fun n ↦ (norm_incl_x_apply_sq n).symm).tsum_eq.symm

/-- **Check.** The vector `incl v`, with entries `(n + 1) ^ (-3 / 2)`, does not lie in the domain
of `diagSucc`: its image would have the entries `1 / √(n + 1)`. -/
theorem incl_x_notMem_domain : incl WeightedPair.x ∉ diagSucc.domain := by
  rw [stdBasis.mem_diagonalPMap_domain_iff]
  intro h
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (h.congr fun n ↦ ?_))
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [HilbertBasis.inner_default_apply, norm_mul, mul_pow, norm_incl_x_apply_sq, Complex.norm_real,
    Real.norm_of_nonneg h.le, Nat.cast_add, Nat.cast_one]
  field_simp

/-- **Check.** The vectors `u` with `incl u` in the domain of `diagSucc` are dense in the form
domain. -/
theorem dense_preimage_domain : Dense {u | incl u ∈ diagSucc.domain} :=
  dense_span_stdBasis.mono (Submodule.span_le (p := diagSucc.domain.comap
    (incl : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ))) |>.2 (range_subset_iff.2 fun n ↦ by
      rw [SetLike.mem_coe, Submodule.mem_comap, coe_coe, incl_stdBasis]
      exact Submodule.smul_mem _ _ (stdBasis.self_mem_diagonalPMap_domain _ n)))

/-! ### A line that does not reduce the operator -/

private theorem incl_x_ne_zero : incl WeightedPair.x ≠ 0 := by
  refine (map_ne_zero_iff incl incl_injective).2 fun h ↦ ?_
  have h' := norm_x_sq
  rw [h, norm_zero, zero_pow two_ne_zero] at h'
  exact (by positivity : Real.pi ^ 2 / 6 ≠ 0) h'.symm

/-- **Check.** The line spanned by `incl v` meets the domain of `diagSucc` only in `0`, so
`diagSucc` has no Rayleigh quotients on it. -/
theorem rayleighQuotients_span_incl_x :
    diagSucc.rayleighQuotients (ℂ ∙ incl WeightedPair.x) = ∅ := by
  rw [rayleighQuotients_def, image_eq_empty, eq_empty_iff_forall_notMem]
  rintro x ⟨hx, h0⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← ha, zero_smul])
  refine incl_x_notMem_domain ((Submodule.smul_mem_iff _ ha0).1 ?_)
  rw [ha]
  exact x.property

/-- **Check.** The line spanned by `incl v` does not reduce `diagSucc`. -/
theorem not_isReducing_span_incl_x : ¬diagSucc.IsReducing (ℂ ∙ incl WeightedPair.x) := fun h ↦ by
  have hne := h.rayleighQuotients_nonempty isSelfAdjoint_diagSucc.dense_domain
    (by simpa using incl_x_ne_zero)
  rw [rayleighQuotients_span_incl_x] at hne
  exact not_nonempty_empty hne

/-- **Check.** The form has the single Rayleigh quotient `(π² / 6) / ∑ 1 / (n + 1)³` on the line
spanned by `incl v`. -/
theorem formRayleighQuotients_span_incl_x :
    formRayleighQuotients incl form (ℂ ∙ incl WeightedPair.x) =
      {Real.pi ^ 2 / 6 / ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3} := by
  have hx := div_mem_formRayleighQuotients (p := form)
    (Submodule.mem_span_singleton_self (R := ℂ) (incl WeightedPair.x)) incl_x_ne_zero
  rw [innerSL_apply_apply, inner_self_eq_norm_sq, norm_x_sq, norm_incl_x_sq] at hx
  refine Subset.antisymm ?_ (singleton_subset_iff.2 hx)
  rw [formRayleighQuotients_def, ← norm_x_sq, ← norm_incl_x_sq]
  rintro _ ⟨u, ⟨hu, h0⟩, rfl⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hu
  obtain rfl : a • WeightedPair.x = u := incl_injective (by rw [_root_.map_smul, ha])
  have ha0 : ‖a‖ ^ 2 ≠ 0 := by
    have : a ≠ 0 := fun h ↦ h0 (by rw [h, zero_smul, _root_.map_zero])
    positivity
  simp only [mem_singleton_iff, innerSL_apply_apply]
  rw [inner_self_eq_norm_sq, _root_.map_smul, norm_smul, norm_smul, mul_pow, mul_pow,
    mul_div_mul_left _ _ ha0]

/-! ### A reducing subspace -/

/-- The closed span of the basis vectors on which `diagSucc` has an even entry `n + 1`. -/
def evenSpan : Submodule ℂ ℓ²(ℕ, ℂ) :=
  (Submodule.span ℂ (stdBasis '' {n | Odd n})).topologicalClosure

/-- The definition of `evenSpan`. -/
theorem evenSpan_def :
    evenSpan = (Submodule.span ℂ (stdBasis '' {n | Odd n})).topologicalClosure :=
  (rfl)

instance instCompleteSpaceEvenSpan : CompleteSpace evenSpan :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private theorem starProjection_evenSpan :
    evenSpan.starProjection = stdBasis.projection {n | Odd n} :=
  (stdBasis.projection_eq_starProjection _).symm

/-- The basis vector with index `2 k + 1` lies in `evenSpan`. -/
theorem stdBasis_mem_evenSpan (k : ℕ) : stdBasis (2 * k + 1) ∈ evenSpan :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, odd_two_mul_add_one k, rfl⟩)

/-- **Check.** The subspace `evenSpan` reduces `diagSucc`. -/
theorem isReducing_evenSpan : diagSucc.IsReducing evenSpan :=
  isReducing_iff_starProjection_mem_graph.2 fun _ _ hxy ↦ by
    rw [starProjection_evenSpan]
    exact stdBasis.projection_mem_graph_diagonalPMap _ hxy

/-- The basis vectors with odd index, as vectors of `evenSpan`. -/
private def evenVec (k : ℕ) : evenSpan := ⟨stdBasis (2 * k + 1), stdBasis_mem_evenSpan k⟩

private theorem coe_evenVec (k : ℕ) : (evenVec k : ℓ²(ℕ, ℂ)) = stdBasis (2 * k + 1) :=
  rfl

private theorem orthonormal_evenVec : Orthonormal ℂ evenVec :=
  (stdBasis.orthonormal.comp (fun k : ℕ ↦ 2 * k + 1) fun _ _ h ↦ by simpa using h).codRestrict
    evenSpan stdBasis_mem_evenSpan

/-- The basis vectors with odd index form a Hilbert basis of `evenSpan`. -/
private def evenBasis : HilbertBasis ℕ ℂ evenSpan :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_evenVec <| (Submodule.eq_bot_iff _).2 fun y hy ↦ by
    refine Subtype.ext (stdBasis.eq_zero_of_forall_inner_eq_zero fun n ↦ ?_)
    rw [← inner_conj_symm, map_eq_zero]
    by_cases hn : Odd n
    · obtain ⟨k, rfl⟩ := hn
      have h : ⟪evenVec k, y⟫_ℂ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self k)) hy
      rwa [Submodule.coe_inner, coe_evenVec] at h
    · have h := Submodule.starProjection_eq_self_iff.2 y.property
      rw [starProjection_evenSpan] at h
      rw [← h, stdBasis.inner_projection_right]
      exact indicator_of_notMem hn _

private theorem evenBasis_apply (k : ℕ) : evenBasis k = evenVec k := by
  rw [evenBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- **Check.** The spectrum of the part of `diagSucc` in `evenSpan` is `{2, 4, 6, …}`. -/
theorem spectrum_restrict_evenSpan :
    (diagSucc.restrict isReducing_evenSpan.isInvariant.apply_mem).spectrum =
      range fun k : ℕ ↦ ((2 * k + 2 : ℕ) : ℂ) := by
  have h := (isReducing_evenSpan.isSelfAdjoint_restrict
    isSelfAdjoint_diagSucc).spectrum_eq_closure_range_of_hilbertBasis (b := evenBasis)
    (lam := fun k ↦ ((2 * k + 2 : ℕ) : ℝ)) fun k ↦ by
      refine ⟨(mem_restrict_domain _).2 ?_, Subtype.ext ?_⟩
      · rw [evenBasis_apply]
        exact stdBasis.self_mem_diagonalPMap_domain _ _
      · simp only [evenBasis_apply]
        rw [LinearPMap.coe_restrict_apply]
        refine (stdBasis.diagonalPMap_apply_self _ (2 * k + 1)).trans ?_
        rw [Submodule.coe_smul]
        congr 1
        push_cast
        ring
  rw [h]
  simp only [RCLike.ofReal_natCast]
  -- The range is the image of a set of integers under the closed embedding `ℤ → ℂ`.
  have hrange : (range fun k : ℕ ↦ ((2 * k + 2 : ℕ) : ℂ)) =
      ((↑) : ℤ → ℂ) '' range fun k : ℕ ↦ ((2 * k + 2 : ℕ) : ℤ) := by
    simp only [← range_comp, Function.comp_def, Int.cast_natCast]
  rw [hrange]
  exact (Complex.isClosedEmbedding_intCast.isClosedMap _ (isClosed_discrete _)).closure_eq

/-- **Check.** The infimum of the Rayleigh quotients of the form on `evenSpan` is `2`. -/
theorem sInf_formRayleighQuotients_evenSpan :
    sInf (formRayleighQuotients incl form evenSpan) = 2 := by
  have : Nontrivial evenSpan := ⟨⟨evenBasis 0, 0, evenBasis.orthonormal.ne_zero 0⟩⟩
  rw [sInf_formRayleighQuotients_eq_rayleighBottom incl incl_injective denseRange_incl
    form_eq_star one_pos form_coercive
    (by rw [closedFormOperator_eq_diagSucc]; exact isReducing_evenSpan),
    closedFormOperator_eq_diagSucc]
  refine (isReducing_evenSpan.isLeast_rayleighBottom isSelfAdjoint_diagSucc
    (closedFormOperator_eq_diagSucc ▸ bddBelow_realSpectrum_closedFormOperator incl incl_injective
      denseRange_incl form_eq_star one_pos form_coercive)).unique ⟨?_, fun t ht ↦ ?_⟩
  · rw [mem_realSpectrum_iff, spectrum_restrict_evenSpan]
    exact ⟨0, by norm_num⟩
  · rw [mem_realSpectrum_iff, spectrum_restrict_evenSpan] at ht
    obtain ⟨k, hk⟩ := ht
    beta_reduce at hk
    have hk' : ((2 * k + 2 : ℕ) : ℝ) = t :=
      Complex.ofReal_injective (by rw [Complex.ofReal_natCast]; exact hk)
    rw [← hk']
    push_cast
    linarith [k.cast_nonneg (α := ℝ)]

/-- The basis vector with index `n` gives the Rayleigh quotient `n + 1` of the form. -/
theorem succ_mem_formRayleighQuotients {K : Submodule ℂ ℓ²(ℕ, ℂ)} {n : ℕ}
    (hn : stdBasis n ∈ K) : (n : ℝ) + 1 ∈ formRayleighQuotients incl form K := by
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hq := div_mem_formRayleighQuotients (p := form) (u := stdBasis n) (K := K)
    (by rw [incl_stdBasis]; exact K.smul_mem _ hn)
    ((map_ne_zero_iff incl incl_injective).2 (stdBasis.orthonormal.ne_zero n))
  rwa [innerSL_apply_apply, inner_self_eq_norm_sq, incl_stdBasis, norm_smul,
    stdBasis.orthonormal.1 n, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_one,
    inv_pow, Real.sq_sqrt h.le, one_pow, one_div, inv_inv] at hq

/-- **Check.** The infimum `2` on `evenSpan` is attained, at the basis vector with entry `2`. -/
theorem two_mem_formRayleighQuotients_evenSpan :
    2 ∈ formRayleighQuotients incl form evenSpan := by
  have h := succ_mem_formRayleighQuotients (stdBasis_mem_evenSpan 0)
  norm_num at h
  exact h

/-- **Check.** The infimum of the Rayleigh quotients of the form on the whole space is `1`. -/
theorem sInf_formRayleighQuotients_top : sInf (formRayleighQuotients incl form ⊤) = 1 := by
  have h : IsLeast (formRayleighQuotients incl form ⊤) 1 :=
    ⟨by simpa using succ_mem_formRayleighQuotients (n := 0) (K := ⊤) Submodule.mem_top,
      (mem_lowerBounds_formRayleighQuotients_iff incl_injective).2 fun u _ ↦
        one_mul_norm_incl_sq_le_re_form u⟩
  exact h.csInf_eq

end TauCeti.Examples.FormRayleighQuotients
