/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Fredholm.Compatibility
public import TauCeti.Analysis.Fredholm.FiniteRank

/-!
# Fredholm equations with finite-rank separable kernels

The operator defined by the real or complex kernel
`k(x, y) = ∑ j, fⱼ(x) conj(gⱼ(y))` acts on `L²` by the finite sum of rank-one operators
`u ↦ ∑ j, ⟪gⱼ, u⟫ • fⱼ`. No continuity of the factors is required.

The operator norm is bounded by the sum of the products of the factor norms. Adding the identity
gives a Fredholm operator of index zero, which is bijective exactly when its homogeneous equation
has only the zero solution. For a right-hand side `h`, the map
`u ↦ (⟪gᵢ, u⟫)ᵢ` identifies the solution set with the solutions of the matrix equation whose
coefficients are `δᵢⱼ + ⟪gᵢ, fⱼ⟫`.
-/

public section

open scoped BigOperators ComplexConjugate InnerProduct InnerProductSpace

namespace InnerProductSpace

open ContinuousLinearMap Module Submodule

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [Fintype ι]

/-- The operator of a finite separable kernel is the sum of the corresponding rank-one maps. -/
noncomputable def separableKernelOperator (f g : ι → H) : H →L[𝕜] H :=
  ∑ j, rankOne 𝕜 (f j) (g j)

/-- Evaluate the separable-kernel operator as a sum of scalar multiples of its left factors. -/
@[simp]
theorem separableKernelOperator_apply (f g : ι → H) (u : H) :
    separableKernelOperator (𝕜 := 𝕜) f g u = ∑ j, ⟪g j, u⟫_𝕜 • f j := by
  simp [separableKernelOperator]

/-- The operator norm is bounded by the sum of the rank-one operator norms. -/
theorem norm_separableKernelOperator_le (f g : ι → H) :
    ‖separableKernelOperator (𝕜 := 𝕜) f g‖ ≤ ∑ j, ‖f j‖ * ‖g j‖ := by
  simpa only [separableKernelOperator, norm_rankOne] using
    norm_sum_le Finset.univ (fun j ↦ rankOne 𝕜 (f j) (g j))

/-- The range is contained in the span of the left factors. -/
theorem range_separableKernelOperator_le_span (f g : ι → H) :
    (separableKernelOperator (𝕜 := 𝕜) f g).range ≤ span 𝕜 (Set.range f) := by
  rintro y ⟨u, rfl⟩
  simp only [ContinuousLinearMap.coe_coe, separableKernelOperator_apply]
  exact sum_mem fun j _ ↦ smul_mem _ _ (subset_span (Set.mem_range_self j))

/-- The rank is at most the number of terms in the kernel. -/
theorem rank_separableKernelOperator_le (f g : ι → H) :
    (separableKernelOperator (𝕜 := 𝕜) f g).rank ≤ Fintype.card ι := by
  have hSpan : FiniteDimensional 𝕜 (span 𝕜 (Set.range f)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f)
  calc
    _ ≤ Module.rank 𝕜 (span 𝕜 (Set.range f)) :=
      Submodule.rank_mono (range_separableKernelOperator_le_span (𝕜 := 𝕜) f g)
    _ = finrank 𝕜 (span 𝕜 (Set.range f)) := (Module.finrank_eq_rank 𝕜 _).symm
    _ ≤ Fintype.card ι := Nat.cast_le.mpr (finrank_range_le_card (R := 𝕜) f)

/-- The operator of a finite separable kernel has finite rank. -/
theorem hasFiniteRange_separableKernelOperator (f g : ι → H) :
    (separableKernelOperator (𝕜 := 𝕜) f g : H →ₗ[𝕜] H).HasFiniteRange :=
  Module.Finite.iff_fg.mp <| Module.rank_lt_aleph0_iff.mp
    ((rank_separableKernelOperator_le (𝕜 := 𝕜) f g).trans_lt Cardinal.natCast_lt_aleph0)

/-- Adding the identity to the separable-kernel operator gives a Fredholm operator. -/
theorem isFredholm_one_add_separableKernelOperator (f g : ι → H) :
    (1 + separableKernelOperator (𝕜 := 𝕜) f g).IsFredholm :=
  IsFredholm.id.add_hasFiniteRange (hasFiniteRange_separableKernelOperator (𝕜 := 𝕜) f g)

/-- The identity plus a separable-kernel operator has index zero. -/
theorem index_one_add_separableKernelOperator (f g : ι → H) :
    (1 + separableKernelOperator (𝕜 := 𝕜) f g).index = 0 := by
  rw [one_def, index_add_of_hasFiniteRange IsFredholm.id
    (hasFiniteRange_separableKernelOperator (𝕜 := 𝕜) f g), index_id]

/-- The Fredholm alternative: the identity plus a separable-kernel operator is bijective
exactly when the homogeneous equation has only the zero solution. -/
theorem bijective_one_add_separableKernelOperator_iff (f g : ι → H) :
    Function.Bijective (1 + separableKernelOperator (𝕜 := 𝕜) f g : H →L[𝕜] H) ↔
      ∀ u, u + separableKernelOperator (𝕜 := 𝕜) f g u = 0 → u = 0 := by
  let T := 1 + separableKernelOperator (𝕜 := 𝕜) f g
  have := (isFredholm_one_add_separableKernelOperator (𝕜 := 𝕜) f g).finite_coker
  have hi : Function.Injective T ↔ ∀ u, T u = 0 → u = 0 :=
    injective_iff_map_eq_zero (T : H →ₗ[𝕜] H)
  have hb : Function.Bijective T ↔ Function.Injective T :=
    ⟨fun h ↦ h.injective,
      fun h ↦ T.bijective_of_injective_of_index_eq_zero h
        (index_one_add_separableKernelOperator (𝕜 := 𝕜) f g)⟩
  simpa only [T, add_apply, one_apply_eq_self] using hb.trans hi

/-- Taking a coefficient of the separable-kernel operator is a finite matrix multiplication. -/
theorem inner_separableKernelOperator (f g : ι → H) (u v : H) :
    ⟪v, separableKernelOperator (𝕜 := 𝕜) f g u⟫_𝕜 =
      ∑ j, ⟪v, f j⟫_𝕜 * ⟪g j, u⟫_𝕜 := by
  simp only [separableKernelOperator_apply, inner_sum, inner_smul_right, mul_comm]

/-- The original equation and the finite coefficient system have equivalent solution sets.
The inverse sends a coefficient vector `c` to `h - ∑ j, c j • f j`. -/
noncomputable def separableKernelSolutionsEquiv (f g : ι → H) (h : H) :
    {u : H // u + separableKernelOperator (𝕜 := 𝕜) f g u = h} ≃
      {c : ι → 𝕜 // ∀ i, c i + ∑ j, ⟪g i, f j⟫_𝕜 * c j = ⟪g i, h⟫_𝕜} where
  toFun u := ⟨fun i ↦ ⟪g i, u.val⟫_𝕜, fun i ↦ by
    simpa only [inner_add_right, inner_separableKernelOperator] using
      congrArg (fun y ↦ ⟪g i, y⟫_𝕜) u.property⟩
  invFun c := by
    let u := h - ∑ j, c.val j • f j
    have hu (i : ι) : ⟪g i, u⟫_𝕜 = c.val i := by
      dsimp only [u]
      rw [inner_sub_right, inner_sum, ← c.property i]
      simp only [inner_smul_right, mul_comm, add_sub_cancel_right]
    exact ⟨u, by simp only [u, separableKernelOperator_apply, hu, sub_add_cancel]⟩
  left_inv u := Subtype.ext <| by
    have hEq := u.property
    rw [separableKernelOperator_apply] at hEq
    exact (eq_sub_of_add_eq hEq).symm
  right_inv c := Subtype.ext <| funext fun i ↦ by
    simp only [inner_sub_right, inner_sum, inner_smul_right]
    simpa only [mul_comm, add_sub_cancel_right] using
      congrArg (fun x ↦ x - ∑ j, ⟪g i, f j⟫_𝕜 * c.val j) (c.property i).symm

/-- The adjoint exchanges the two families of factors. -/
theorem adjoint_separableKernelOperator [CompleteSpace H] (f g : ι → H) :
    (separableKernelOperator (𝕜 := 𝕜) f g)† = separableKernelOperator (𝕜 := 𝕜) g f := by
  simp only [separableKernelOperator, map_sum, adjoint_rankOne]

private theorem exists_add_separableKernelOperator_eq_iff_of_completeSpace
    [CompleteSpace H] (f g : ι → H) (h : H) :
    (∃ u, u + separableKernelOperator (𝕜 := 𝕜) f g u = h) ↔
      ∀ v, v + separableKernelOperator (𝕜 := 𝕜) g f v = 0 → ⟪v, h⟫_𝕜 = 0 := by
  let T := 1 + separableKernelOperator (𝕜 := 𝕜) f g
  simpa only [T, map_add, adjoint_one, adjoint_separableKernelOperator, LinearMap.mem_ker,
    LinearMap.mem_range, ContinuousLinearMap.coe_coe, add_apply, one_apply_eq_self] using
    T.mem_range_iff_forall_mem_ker_adjoint_inner_eq_zero
      (isFredholm_one_add_separableKernelOperator (𝕜 := 𝕜) f g).isClosed_range (y := h)

/-- The equation is solvable precisely when its right-hand side is orthogonal to every solution
of the homogeneous equation for the operator with its two families of factors exchanged. -/
theorem exists_add_separableKernelOperator_eq_iff (f g : ι → H) (h : H) :
    (∃ u, u + separableKernelOperator (𝕜 := 𝕜) f g u = h) ↔
      ∀ v, v + separableKernelOperator (𝕜 := 𝕜) g f v = 0 → ⟪v, h⟫_𝕜 = 0 := by
  -- The finite-dimensional span contains every solution of either equation.
  let V := span 𝕜 (Set.range f ∪ Set.range g ∪ {h})
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜
    (((Set.finite_range f).union (Set.finite_range g)).union (Set.finite_singleton h))
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  let fV (i : ι) : V := ⟨f i, subset_span (Or.inl (Or.inl (Set.mem_range_self i)))⟩
  let gV (i : ι) : V := ⟨g i, subset_span (Or.inl (Or.inr (Set.mem_range_self i)))⟩
  let hV : V := ⟨h, subset_span (Or.inr rfl)⟩
  have liftEq (a b : ι → V) (u z : V) :
      u + separableKernelOperator (𝕜 := 𝕜) a b u = z ↔
        (u : H) + separableKernelOperator (𝕜 := 𝕜) (fun j ↦ (a j : H))
          (fun j ↦ (b j : H)) (u : H) = (z : H) := by
    rw [← Subtype.coe_inj]
    simp only [separableKernelOperator_apply]
    rw [← Submodule.subtype_apply, map_add, map_sum]
    rfl
  have mem_of_eq (a b : ι → V) (z : V) {u : H}
      (hu : u + separableKernelOperator (𝕜 := 𝕜) (fun j ↦ (a j : H))
        (fun j ↦ (b j : H)) u = (z : H)) : u ∈ V := by
    rw [separableKernelOperator_apply] at hu
    rw [eq_sub_of_add_eq hu]
    exact V.sub_mem z.property (V.sum_mem fun j _ ↦ V.smul_mem _ (a j).property)
  have completeCase := exists_add_separableKernelOperator_eq_iff_of_completeSpace (𝕜 := 𝕜) fV gV hV
  constructor
  · rintro ⟨u, hu⟩ v hv
    let uV : V := ⟨u, mem_of_eq fV gV hV hu⟩
    let vV : V := ⟨v, mem_of_eq gV fV 0 hv⟩
    exact completeCase.mp ⟨uV, (liftEq fV gV uV hV).mpr hu⟩ vV ((liftEq gV fV vV 0).mpr hv)
  · intro hh
    obtain ⟨u, hu⟩ := completeCase.mpr fun v hv ↦ hh v ((liftEq gV fV v 0).mp hv)
    exact ⟨u, (liftEq fV gV u hV).mp hu⟩

end InnerProductSpace

namespace MeasureTheory.L2

open ContinuousLinearMap InnerProductSpace

variable {𝕜 X ι : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} [Fintype ι]

/-- The rank-one sum acts almost everywhere by integration against the separable kernel, even
when the factors are only square-integrable. -/
theorem separableKernelOperator_ae_eq_integral (f g : ι → Lp 𝕜 2 μ) (u : Lp 𝕜 2 μ) :
    (fun x ↦ separableKernelOperator (𝕜 := 𝕜) f g u x) =ᵐ[μ]
      fun x ↦ ∫ y, (∑ j, f j x * conj (g j y)) * u y ∂μ := by
  simp only [separableKernelOperator_apply]
  refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
  have hsmul : ∀ᵐ x ∂μ, ∀ j ∈ (Finset.univ : Finset ι),
      (⟪g j, u⟫_𝕜 • f j) x = ⟪g j, u⟫_𝕜 * f j x :=
    (Filter.eventually_all_finset Finset.univ).2 fun j _ ↦ Lp.coeFn_smul _ _
  filter_upwards [hsmul] with x hx
  have hint (j : ι) : Integrable (fun y ↦ conj (g j y) * u y) μ := by
    simpa only [RCLike.inner_apply'] using integrable_inner (𝕜 := 𝕜) (g j) u
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum Finset.univ (fun j _ ↦ (hint j).const_mul (f j x))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hx j hj, integral_const_mul, inner_def, mul_comm]
  simp only [RCLike.inner_apply']

end MeasureTheory.L2
