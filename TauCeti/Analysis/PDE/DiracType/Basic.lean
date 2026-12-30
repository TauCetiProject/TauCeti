/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.LineDeriv.VariableBilinear

/-!
# First-order operators of Dirac type in a frame

Let `E` be a finite-dimensional real space and `F`, `F'` real inner product spaces. Given vector
fields `e i` on `E` and families of operators `c i x : F → F'`, consider the first-order operator

`P u = ∑ i, c i (∂_{e i} u)`

(`TauCeti.diracFrameOperator`). It is of *Dirac type* on a set `U` if at every point of `U` the
fields `e i` span `E` and the coefficients satisfy the Clifford relations

`⟪c i v, c j w⟫ + ⟪c i w, c j v⟫ = 2 δ_ij ⟪v, w⟫`,

which by polarization say that every `c i` is isometric and that `c i v ⊥ c j v` for `i ≠ j`
(`TauCeti.IsCliffordFrameOn`). This is the form which the Dirac operator of a Clifford module takes
in a chart, in a local orthonormal frame `e i` of the tangent bundle and an orthonormal frame of the
module, up to a term of order zero. No relation between `F` and `F'` is needed, so the chiral
operators, which exchange the two halves of a graded module, are included.

The main result is the **a priori estimate** `∫ ‖Dv‖² ≤ C (∫ ‖P v‖² + ∫ ‖v‖²)` for `C¹` maps `v`
supported in a compact set `K` on which `P` is of Dirac type
(`TauCeti.IsCliffordFrameOn.exists_integral_norm_fderiv_sq_le`). By the Clifford relations
`‖P v‖² = ∑ i, ‖∂_{e i} v‖²` up to terms `⟪c i (∂_{e i} v), c j (∂_{e j} v)⟫`, `i ≠ j`, which are
skew in the two derivatives and so integrate to a quantity of first order
(`TauCeti.exists_abs_integral_bilinear_fderiv_le_of_skew`).

## Main definitions

* `TauCeti.diracFrameOperator c e`: the operator `u ↦ ∑ i, c i (∂_{e i} u)`.
* `TauCeti.IsCliffordFrameOn c e U`: the Clifford relations and the spanning condition on `U`.

## Main results

* `TauCeti.IsCliffordFrameOn.inner_add_inner`, `TauCeti.IsCliffordFrameOn.of_inner_add_inner`: the
  polarized Clifford relations, and a Clifford frame from them.
* `OrthonormalBasis.isCliffordFrameOn`: a Clifford multiplication on a Euclidean space
  satisfies the relations in every orthonormal basis.
* `TauCeti.diracFrameOperator_smul`: the Leibniz rule `P (χ u) = χ P u + ∑ i, (∂_{e i} χ) c i u`.
* `TauCeti.exists_norm_sq_le_sum_of_span_eq_top`: a continuous spanning frame controls operators,
  uniformly on compact sets.
* `TauCeti.IsCliffordFrameOn.exists_integral_norm_fderiv_sq_le`: the a priori estimate.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §5 (Dirac operators in local frames).
* B. Booß-Bavnbek, M. Marcolli, B.-L. Wang, *Weak UCP and perturbed monopole equations*,
  Internat. J. Math. 13 (2002), 987–1008, §2.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

namespace TauCeti

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  {c : ι → E → F →L[ℝ] F'} {e : ι → E → E} {K U : Set E}

/-- The first-order operator `u ↦ ∑ i, c i (∂_{e i} u)` with coefficients `c i x : F → F'`
along the vector fields `e i`. -/
def diracFrameOperator (c : ι → E → F →L[ℝ] F') (e : ι → E → E) (u : E → F) (x : E) : F' :=
  ∑ i, c i x (fderiv ℝ u x (e i x))

theorem diracFrameOperator_def (u : E → F) (x : E) :
    diracFrameOperator c e u x = ∑ i, c i x (fderiv ℝ u x (e i x)) := by
  rw [diracFrameOperator]

/-- **The Clifford relations in a frame.** At every point of `U` the vectors `e i x` span `E`,
every coefficient `c i x` preserves norms, and `c i x v ⊥ c j x v` for `i ≠ j`. The last two
conditions are the Clifford relations `c i* c j + c j* c i = 2 δ_ij`
(`TauCeti.IsCliffordFrameOn.inner_add_inner`). -/
structure IsCliffordFrameOn (c : ι → E → F →L[ℝ] F') (e : ι → E → E) (U : Set E) : Prop where
  /-- The frame spans the tangent space at every point. -/
  span_eq_top : ∀ x ∈ U, Submodule.span ℝ (range fun i ↦ e i x) = ⊤
  /-- The coefficients preserve norms. -/
  norm_map : ∀ x ∈ U, ∀ i v, ‖c i x v‖ = ‖v‖
  /-- Different coefficients map a vector to orthogonal vectors. -/
  inner_eq_zero : ∀ x ∈ U, ∀ i j, i ≠ j → ∀ v, ⟪c i x v, c j x v⟫ = 0

omit [Fintype ι] in
theorem IsCliffordFrameOn.mono (h : IsCliffordFrameOn c e U) (hK : K ⊆ U) :
    IsCliffordFrameOn c e K :=
  ⟨fun x hx ↦ h.span_eq_top x (hK hx), fun x hx ↦ h.norm_map x (hK hx),
    fun x hx ↦ h.inner_eq_zero x (hK hx)⟩

omit [Fintype ι] in
/-- The Clifford relations depend only on the values of the frame on the set. -/
theorem IsCliffordFrameOn.congr (h : IsCliffordFrameOn c e U) {c' : ι → E → F →L[ℝ] F'}
    {e' : ι → E → E} (hc : ∀ i, EqOn (c' i) (c i) U) (he : ∀ i, EqOn (e' i) (e i) U) :
    IsCliffordFrameOn c' e' U :=
  ⟨fun x hx ↦ by simpa only [he _ hx] using h.span_eq_top x hx,
    fun x hx i v ↦ by rw [hc i hx, h.norm_map x hx],
    fun x hx i j hij v ↦ by rw [hc i hx, hc j hx, h.inner_eq_zero x hx i j hij]⟩

omit [Fintype ι] in
/-- **The polarized Clifford relations** `c i* c j + c j* c i = 2 δ_ij`. -/
theorem IsCliffordFrameOn.inner_add_inner [DecidableEq ι] (h : IsCliffordFrameOn c e U) {x : E}
    (hx : x ∈ U) (i j : ι) (v w : F) :
    ⟪c i x v, c j x w⟫ + ⟪c i x w, c j x v⟫ = if i = j then 2 * ⟪v, w⟫ else 0 := by
  split_ifs with hij
  · subst hij
    have h1 := norm_add_sq_real (c i x v) (c i x w)
    rw [← map_add, h.norm_map x hx, h.norm_map x hx, h.norm_map x hx, norm_add_sq_real] at h1
    rw [real_inner_comm (c i x v) (c i x w)]
    linarith
  · have h1 := h.inner_eq_zero x hx i j hij (v + w)
    simp only [map_add, inner_add_left, inner_add_right, h.inner_eq_zero x hx i j hij] at h1
    linarith

omit [Fintype ι] in
/-- A spanning frame whose coefficients satisfy the polarized Clifford relations
`c i* c j + c j* c i = 2 δ_ij` is a Clifford frame. The converse is
`TauCeti.IsCliffordFrameOn.inner_add_inner`. -/
theorem IsCliffordFrameOn.of_inner_add_inner [DecidableEq ι]
    (hspan : ∀ x ∈ U, Submodule.span ℝ (range fun i ↦ e i x) = ⊤)
    (hinner : ∀ x ∈ U, ∀ i j v w,
      ⟪c i x v, c j x w⟫ + ⟪c i x w, c j x v⟫ = if i = j then 2 * ⟪v, w⟫ else 0) :
    IsCliffordFrameOn c e U where
  span_eq_top := hspan
  norm_map x hx i v := by
    have h1 := hinner x hx i i v v
    simp only [ite_true, real_inner_self_eq_norm_sq] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  inner_eq_zero x hx i j hij v := by
    have h1 := hinner x hx i j v v
    simp only [hij, ite_false] at h1
    linarith

/-- **Clifford multiplication on a Euclidean space.** If `γ : E → Hom(F, F')` is a Clifford
multiplication, `‖γ v w‖ = ‖v‖ ‖w‖`, then the coefficients `γ (b i)` in an orthonormal basis `b`
satisfy the Clifford relations everywhere. -/
theorem _root_.OrthonormalBasis.isCliffordFrameOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis ι ℝ E) {γ : E →L[ℝ] F →L[ℝ] F'}
    (hγ : ∀ v w, ‖γ v w‖ = ‖v‖ * ‖w‖) :
    IsCliffordFrameOn (fun i _ ↦ γ (b i)) (fun i (_ : E) ↦ b i) univ where
  span_eq_top _ _ := by simpa using b.toBasis.span_eq
  norm_map _ _ i v := by simp [hγ]
  inner_eq_zero _ _ i j hij v := by
    have hadd : γ (b i) v + γ (b j) v = γ (b i + b j) v := by simp
    have h1 := norm_add_sq_real (γ (b i) v) (γ (b j) v)
    have h2 : ‖b i + b j‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, b.inner_eq_zero hij, b.norm_eq_one, b.norm_eq_one]
      norm_num
    simp only [hadd, hγ, mul_pow, h2, b.norm_eq_one] at h1
    linarith

/-- The operator depends only on the germ of the map and the values of the coefficients. -/
theorem diracFrameOperator_congr {c' : ι → E → F →L[ℝ] F'} {e' : ι → E → E} {u u' : E → F} {x : E}
    (hc : ∀ i, c' i x = c i x) (he : ∀ i, e' i x = e i x) (hu : u' =ᶠ[nhds x] u) :
    diracFrameOperator c' e' u' x = diracFrameOperator c e u x := by
  simp only [diracFrameOperator_def, hc, he, hu.fderiv_eq]

@[simp]
theorem diracFrameOperator_const (a : F) : diracFrameOperator c e (fun _ ↦ a) = 0 := by
  ext x
  simp [diracFrameOperator_def]

@[simp]
theorem diracFrameOperator_zero : diracFrameOperator c e (0 : E → F) = 0 :=
  diracFrameOperator_const 0

theorem diracFrameOperator_add {u w : E → F} {x : E} (hu : DifferentiableAt ℝ u x)
    (hw : DifferentiableAt ℝ w x) :
    diracFrameOperator c e (u + w) x = diracFrameOperator c e u x + diracFrameOperator c e w x := by
  simp [diracFrameOperator_def, fderiv_add hu hw, Finset.sum_add_distrib]

@[simp]
theorem diracFrameOperator_neg (u : E → F) :
    diracFrameOperator c e (-u) = -diracFrameOperator c e u := by
  ext x
  simp [diracFrameOperator_def, fderiv_neg]

theorem diracFrameOperator_sub {u w : E → F} {x : E} (hu : DifferentiableAt ℝ u x)
    (hw : DifferentiableAt ℝ w x) :
    diracFrameOperator c e (u - w) x = diracFrameOperator c e u x - diracFrameOperator c e w x := by
  simp [diracFrameOperator_def, fderiv_sub hu hw]

theorem diracFrameOperator_const_smul {u : E → F} {x : E} (hu : DifferentiableAt ℝ u x) (a : ℝ) :
    diracFrameOperator c e (a • u) x = a • diracFrameOperator c e u x := by
  simp [diracFrameOperator_def, fderiv_const_smul hu, Finset.smul_sum]

/-- **The Leibniz rule** `P (χ u) = χ P u + ∑ i, (∂_{e i} χ) c i u`. -/
theorem diracFrameOperator_smul {χ : E → ℝ} {u : E → F} {x : E} (hχ : DifferentiableAt ℝ χ x)
    (hu : DifferentiableAt ℝ u x) :
    diracFrameOperator c e (fun y ↦ χ y • u y) x =
      χ x • diracFrameOperator c e u x + ∑ i, fderiv ℝ χ x (e i x) • c i x (u x) := by
  simp [diracFrameOperator_def, fderiv_fun_smul hχ hu, Finset.sum_add_distrib, Finset.smul_sum]

theorem continuous_diracFrameOperator (hc : ∀ i, Continuous (c i)) (he : ∀ i, Continuous (e i))
    {u : E → F} (hu : ContDiff ℝ 1 u) : Continuous (diracFrameOperator c e u) :=
  continuous_finsetSum _ fun i _ ↦
    (hc i).clm_apply ((hu.continuous_fderiv one_ne_zero).clm_apply (he i))

/-- The operator does not increase supports. -/
theorem diracFrameOperator_of_notMem_tsupport {u : E → F} {x : E} (hx : x ∉ tsupport u) :
    diracFrameOperator c e u x = 0 := by
  simp [diracFrameOperator_def, fderiv_of_notMem_tsupport ℝ hx]

/-- A nonzero linear form has a nonzero value on some member of a spanning family, so the sum of the
squares of its values is positive. -/
theorem sum_sq_pos_of_span_eq_top {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup M] [Module R M] {b : ι → M} (hb : Submodule.span R (range b) = ⊤)
    {ξ : M →ₗ[R] R} (hξ : ξ ≠ 0) : 0 < ∑ i, ξ (b i) ^ 2 := by
  refine (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).lt_of_ne' fun h0 ↦ hξ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _] at h0
  exact LinearMap.ext_on_range hb fun i ↦ by simpa using h0 i (Finset.mem_univ i)

variable [FiniteDimensional ℝ E]

/-- **A spanning frame controls operators**, uniformly on compact sets:
`‖A‖² ≤ C ∑ i, ‖A (e i x)‖²` for all `x ∈ K` and all operators `A`. -/
theorem exists_norm_sq_le_sum_of_span_eq_top {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hspan : ∀ x ∈ K, Submodule.span ℝ (range fun i ↦ e i x) = ⊤) (hK : IsCompact K)
    (he : ∀ i, ContinuousOn (e i) K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ A : E →L[ℝ] G, ‖A‖ ^ 2 ≤ C * ∑ i, ‖A (e i x)‖ ^ 2 := by
  -- It suffices to bound linear forms, and these by compactness of their unit sphere.
  suffices hdual : ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ : E →L[ℝ] ℝ, ‖ξ‖ ^ 2 ≤ C * ∑ i, ξ (e i x) ^ 2 by
    obtain ⟨C, hC, hξ⟩ := hdual
    refine ⟨C, hC, fun x hx A ↦ ?_⟩
    rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
    refine A.opNorm_le_bound (Real.sqrt_nonneg _) fun w ↦ ?_
    obtain ⟨g, hg, hgw⟩ := exists_dual_vector'' ℝ (A w)
    have h1 : ‖g ∘L A‖ ≤ √(C * ∑ i, ‖A (e i x)‖ ^ 2) := by
      refine Real.le_sqrt_of_sq_le ((hξ x hx _).trans ?_)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hC
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by simpa using g.le_of_opNorm_le hg (A (e i x))) 2
    calc ‖A w‖ = (g ∘L A) w := by simpa using hgw.symm
      _ ≤ ‖(g ∘L A) w‖ := le_abs_self _
      _ ≤ _ := (g ∘L A).le_of_opNorm_le h1 w
  have : ProperSpace (E →L[ℝ] ℝ) := FiniteDimensional.proper_real _
  have hcomp : IsCompact (K ×ˢ Metric.sphere (0 : E →L[ℝ] ℝ) 1) := hK.prod (isCompact_sphere _ _)
  have hcont : ContinuousOn (fun z : E × (E →L[ℝ] ℝ) ↦ ∑ i, z.2 (e i z.1) ^ 2)
      (K ×ˢ Metric.sphere (0 : E →L[ℝ] ℝ) 1) :=
    continuousOn_finsetSum _ fun i _ ↦ (continuousOn_snd.clm_apply
      ((he i).comp continuousOn_fst fun _ hz ↦ (mem_prod.1 hz).1)).pow 2
  have hpos : ∀ z ∈ K ×ˢ Metric.sphere (0 : E →L[ℝ] ℝ) 1, 0 < ∑ i, z.2 (e i z.1) ^ 2 := by
    rintro ⟨x, ξ⟩ ⟨hx, hξ⟩
    exact sum_sq_pos_of_span_eq_top (ξ := (ξ : E →ₗ[ℝ] ℝ)) (hspan x hx)
      (ContinuousLinearMap.coe_injective.ne (ne_zero_of_mem_unit_sphere ⟨ξ, hξ⟩))
  obtain ⟨m, hm, hmle⟩ := hcomp.exists_forall_le' hcont hpos
  refine ⟨m⁻¹, by positivity, fun x hx ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have h1 := hmle (x, ‖ξ‖⁻¹ • ξ) ⟨hx, by simp [norm_smul, hn.ne']⟩
  have h2 : ∑ i, (‖ξ‖⁻¹ • ξ) (e i x) ^ 2 = (‖ξ‖ ^ 2)⁻¹ * ∑ i, ξ (e i x) ^ 2 := by
    simp [mul_pow, Finset.mul_sum]
  rw [h2, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  rwa [inv_mul_eq_div, le_div_iff₀ hm, mul_comm]

omit [FiniteDimensional ℝ E] in
/-- The square of the operator is the sum of the squares of the derivatives along the frame, up to
products along two different members of the frame. -/
theorem IsCliffordFrameOn.norm_sq_diracFrameOperator [DecidableEq ι] (h : IsCliffordFrameOn c e U)
    {x : E} (hx : x ∈ U) (u : E → F) :
    ‖diracFrameOperator c e u x‖ ^ 2 = ∑ i, ‖fderiv ℝ u x (e i x)‖ ^ 2 +
      ∑ i, ∑ j, if i = j then 0 else
        ⟪c i x (fderiv ℝ u x (e i x)), c j x (fderiv ℝ u x (e j x))⟫ := by
  have hsplit (i j : ι) : ⟪c i x (fderiv ℝ u x (e i x)), c j x (fderiv ℝ u x (e j x))⟫ =
      (if i = j then ‖fderiv ℝ u x (e i x)‖ ^ 2 else 0) + if i = j then 0 else
        ⟪c i x (fderiv ℝ u x (e i x)), c j x (fderiv ℝ u x (e j x))⟫ := by
    split_ifs with hij
    · rw [← hij, real_inner_self_eq_norm_sq, h.norm_map x hx, add_zero]
    · rw [zero_add]
  rw [← real_inner_self_eq_norm_sq, diracFrameOperator_def, sum_inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_congr rfl fun j _ ↦ hsplit i j, Finset.sum_add_distrib,
    Fintype.sum_ite_eq]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [CompleteSpace F]

omit [Fintype ι] in
/-- The products along two different members of the frame integrate to a first-order quantity. -/
private theorem IsCliffordFrameOn.exists_abs_integral_inner_le [DecidableEq ι]
    (h : IsCliffordFrameOn c e K) (hK : IsCompact K) (hc : ∀ i, ContDiff ℝ 1 (c i))
    (he : ∀ i, ContDiff ℝ 1 (e i)) (i j : ι) :
    ∃ C, 0 ≤ C ∧ ∀ v : E → F, ContDiff ℝ 1 v → tsupport v ⊆ K →
      |∫ x, if i = j then 0 else
        ⟪c i x (fderiv ℝ v x (e i x)), c j x (fderiv ℝ v x (e j x))⟫ ∂μ| ≤
        C * ∫ x, ‖v x‖ * ‖fderiv ℝ v x‖ ∂μ := by
  by_cases hij : i = j
  · exact ⟨0, le_rfl, fun v _ _ ↦ by simp [hij]⟩
  simpa [hij] using exists_abs_integral_bilinear_fderiv_le_of_skew (μ := μ)
    (B := fun x ↦ (innerSL ℝ : F' →L[ℝ] F' →L[ℝ] ℝ).bilinearComp (c i x) (c j x))
    (contDiffOn_univ.1 (contDiffOn_const.clm_bilinearComp (hc i).contDiffOn (hc j).contDiffOn))
    hK (fun x hx a b ↦ by
      have := h.inner_add_inner hx i j a b
      rw [ite_eq_right hij] at this
      simpa using eq_neg_of_add_eq_zero_left this) (he i) (he j)

/-- The integrated Clifford relations: `∑ i, ∫ ‖∂_{e i} v‖² ≤ ∫ ‖P v‖² + C ∫ ‖v‖ ‖Dv‖`. -/
private theorem IsCliffordFrameOn.exists_sum_integral_norm_sq_le (h : IsCliffordFrameOn c e K)
    (hK : IsCompact K) (hc : ∀ i, ContDiff ℝ 1 (c i)) (he : ∀ i, ContDiff ℝ 1 (e i)) :
    ∃ C, ∀ v : E → F, ContDiff ℝ 1 v → tsupport v ⊆ K →
      ∑ i, ∫ x, ‖fderiv ℝ v x (e i x)‖ ^ 2 ∂μ ≤ ∫ x, ‖diracFrameOperator c e v x‖ ^ 2 ∂μ +
        C * ∫ x, ‖v x‖ * ‖fderiv ℝ v x‖ ∂μ := by
  classical
  choose S _ hSle using h.exists_abs_integral_inner_le (μ := μ) hK hc he
  refine ⟨∑ i, ∑ j, S i j, fun v hv hvK ↦ ?_⟩
  have hv0 (x) (hx : x ∉ K) : fderiv ℝ v x = 0 :=
    fderiv_of_notMem_tsupport ℝ fun hx' ↦ hx (hvK hx')
  have hde (i : ι) : Continuous fun x ↦ fderiv ℝ v x (e i x) :=
    (hv.continuous_fderiv one_ne_zero).clm_apply (he i).continuous
  have hie (i : ι) : Integrable (fun x ↦ ‖fderiv ℝ v x (e i x)‖ ^ 2) μ :=
    ((hde i).norm.pow 2).integrable_of_hasCompactSupport
      (.intro hK fun x hx ↦ by simp [hv0 x hx])
  have hiS (i j : ι) : Integrable (fun x ↦ if i = j then (0 : ℝ) else
      ⟪c i x (fderiv ℝ v x (e i x)), c j x (fderiv ℝ v x (e j x))⟫) μ := by
    by_cases hij : i = j
    · simp [hij]
    simpa [hij] using (((hc i).continuous.clm_apply (hde i)).inner
      ((hc j).continuous.clm_apply (hde j))).integrable_of_hasCompactSupport (μ := μ)
      (.intro hK fun x hx ↦ by simp [hv0 x hx])
  have hP : ∫ x, ‖diracFrameOperator c e v x‖ ^ 2 ∂μ = ∑ i, ∫ x, ‖fderiv ℝ v x (e i x)‖ ^ 2 ∂μ +
      ∑ i, ∑ j, ∫ x, if i = j then (0 : ℝ) else
        ⟪c i x (fderiv ℝ v x (e i x)), c j x (fderiv ℝ v x (e j x))⟫ ∂μ := by
    rw [← integral_finsetSum _ fun i _ ↦ hie i]
    simp_rw [← integral_finsetSum _ fun j _ ↦ hiS _ j]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hiS i j,
      ← integral_add (integrable_finsetSum _ fun i _ ↦ hie i)
        (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hiS i j)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · exact h.norm_sq_diracFrameOperator hx v
    · simp [diracFrameOperator_def, hv0 x hx]
  have hle : -((∑ i, ∑ j, S i j) * ∫ x, ‖v x‖ * ‖fderiv ℝ v x‖ ∂μ) ≤
      ∑ i, ∑ j, ∫ x, if i = j then (0 : ℝ) else
        ⟪c i x (fderiv ℝ v x (e i x)), c j x (fderiv ℝ v x (e j x))⟫ ∂μ := by
    simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      (abs_le.1 (hSle i j v hv hvK)).1
  linarith

/-- The a priori estimate for globally defined coefficients. -/
private theorem IsCliffordFrameOn.exists_integral_norm_fderiv_sq_le_of_contDiff
    (h : IsCliffordFrameOn c e K) (hK : IsCompact K) (hc : ∀ i, ContDiff ℝ 1 (c i))
    (he : ∀ i, ContDiff ℝ 1 (e i)) :
    ∃ C, 0 ≤ C ∧ ∀ v : E → F, ContDiff ℝ 1 v → tsupport v ⊆ K →
      ∫ x, ‖fderiv ℝ v x‖ ^ 2 ∂μ ≤
        C * (∫ x, ‖diracFrameOperator c e v x‖ ^ 2 ∂μ + ∫ x, ‖v x‖ ^ 2 ∂μ) := by
  obtain ⟨κ, hκ, hκle⟩ := exists_norm_sq_le_sum_of_span_eq_top (G := F) h.span_eq_top hK
    fun i ↦ (he i).continuous.continuousOn
  obtain ⟨s, hs⟩ := h.exists_sum_integral_norm_sq_le (μ := μ) hK hc he
  refine ⟨2 * κ + (κ * s) ^ 2, by positivity, fun v hv hvK ↦ ?_⟩
  have hsum := hs v hv hvK
  have hDc := hv.continuous_fderiv one_ne_zero
  have hv0 (x) (hx : x ∉ K) : fderiv ℝ v x = 0 :=
    fderiv_of_notMem_tsupport ℝ fun hx' ↦ hx (hvK hx')
  have hiD : Integrable (fun x ↦ ‖fderiv ℝ v x‖ ^ 2) μ :=
    (hDc.norm.pow 2).integrable_of_hasCompactSupport
      (.intro hK fun x hx ↦ by simp [hv0 x hx])
  have hie (i : ι) : Integrable (fun x ↦ ‖fderiv ℝ v x (e i x)‖ ^ 2) μ :=
    ((hDc.clm_apply (he i).continuous).norm.pow 2).integrable_of_hasCompactSupport
      (.intro hK fun x hx ↦ by simp [hv0 x hx])
  have hD : ∫ x, ‖fderiv ℝ v x‖ ^ 2 ∂μ ≤ κ * ∑ i, ∫ x, ‖fderiv ℝ v x (e i x)‖ ^ 2 ∂μ := by
    rw [← integral_finsetSum _ fun i _ ↦ hie i, ← integral_const_mul]
    refine integral_mono hiD ((integrable_finsetSum _ fun i _ ↦ hie i).const_mul _) fun x ↦ ?_
    by_cases hx : x ∈ K
    · exact hκle x hx _
    · simp [hv0 x hx]
  -- Absorb the first-order term.
  have hJ := two_mul_mul_integral_norm_mul_norm_fderiv_le (μ := μ) hv
    (hK.of_isClosed_subset (isClosed_tsupport v) hvK) (κ * s)
  have hP0 : 0 ≤ ∫ x, ‖diracFrameOperator c e v x‖ ^ 2 ∂μ := integral_nonneg fun x ↦ by positivity
  have hv0' : 0 ≤ ∫ x, ‖v x‖ ^ 2 ∂μ := integral_nonneg fun x ↦ by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum hκ, mul_nonneg hκ hv0',
    mul_nonneg (sq_nonneg (κ * s)) hP0]

/-- **The a priori estimate for operators of Dirac type.** Let `K` be a compact subset of an open
set `U`, and let the frame `(c, e)` be `C¹` on `U` and satisfy the Clifford relations on `K`. Then
there is a constant `C` with `∫ ‖Dv‖² ≤ C (∫ ‖P v‖² + ∫ ‖v‖²)` for all `C¹` maps `v` supported
in `K`. -/
theorem IsCliffordFrameOn.exists_integral_norm_fderiv_sq_le (h : IsCliffordFrameOn c e K)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hc : ∀ i, ContDiffOn ℝ 1 (c i) U)
    (he : ∀ i, ContDiffOn ℝ 1 (e i) U) :
    ∃ C, 0 ≤ C ∧ ∀ v : E → F, ContDiff ℝ 1 v → tsupport v ⊆ K →
      ∫ x, ‖fderiv ℝ v x‖ ^ 2 ∂μ ≤
        C * (∫ x, ‖diracFrameOperator c e v x‖ ^ 2 ∂μ + ∫ x, ‖v x‖ ^ 2 ∂μ) := by
  choose c' hc' _ _ _ hcc' using fun i ↦
    (hc i).exists_contDiff_eventuallyEq_on_isCompact (n := 1) hK hU hKU
  choose e' he' _ _ _ hee' using fun i ↦
    (he i).exists_contDiff_eventuallyEq_on_isCompact (n := 1) hK hU hKU
  have h' : IsCliffordFrameOn c' e' K :=
    h.congr (fun i x hx ↦ (hcc' i x hx).eq_of_nhds) fun i x hx ↦ (hee' i x hx).eq_of_nhds
  obtain ⟨C, hC, hle⟩ := h'.exists_integral_norm_fderiv_sq_le_of_contDiff (μ := μ) hK hc' he'
  refine ⟨C, hC, fun v hv hvK ↦ ?_⟩
  have hP : diracFrameOperator c e v = diracFrameOperator c' e' v := by
    ext x
    by_cases hx : x ∈ K
    · exact diracFrameOperator_congr (fun i ↦ (hcc' i x hx).eq_of_nhds.symm)
        (fun i ↦ (hee' i x hx).eq_of_nhds.symm) .rfl
    · simp [diracFrameOperator_of_notMem_tsupport fun hx' ↦ hx (hvK hx')]
  rw [hP]
  exact hle v hv hvK

end TauCeti
