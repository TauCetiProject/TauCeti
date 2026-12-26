/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.HeisenbergModel.StoneVonNeumann
import TauCeti.Analysis.InnerProductSpace.PartialIsometry
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# The completion of a reproducing model as a space of square-integrable functions

Let `e` be a vacuum for a Heisenberg datum `β` and a measure `μ` on `W`, `M(β, e)` the reproducing
model (`TauCeti.ReproducingModel`) and `ℋ` its completion for the inner product
`⟨v, w⟩ = ∫ conj (v x) * w x dμ(x)` (`TauCeti.ReproducingModel.HilbertCompletion`), with the
embedding `j : M(β, e) → ℋ`.

Every element of the model is square-integrable. Its class in `L²(μ)` determines it, with the
norm of the model as `L¹` norm, and the classes of the elements of the model are the integrable
`F ∈ L²(μ)` reproduced by the kernel of the vacuum: `F x = ∫ F y * (β y x * e (x - y)) dμ(y)` for
almost every `x`. The class map turns `⟨·, ·⟩` into the inner product of `L²(μ)`, so it extends to
a linear isometry `ℋ → L²(μ)`, whose image is the closure in `L²(μ)` of the classes of the
elements of the model. Moreover:

* for translation invariant `μ`, the class of `f ∈ ℋ` is represented by the function
  `x ↦ ⟪j (ϱ(x) e), f⟫`, where `ϱ(x) e` is the translate `y ↦ β x y * e (y - x)` of the vacuum
  vector;
* for translation invariant `μ`, the image of `ℋ` in `L²(μ)` is the space of all the
  square-integrable `F` reproduced by the kernel of the vacuum; so the classes of the elements of
  the model are the integrable elements of the image of `ℋ`;
* if `ξ` is a vacuum vector of a representation `ϱ` of `β` on a Hilbert space `H`, with vacuum
  isometry `V : ℋ → H`, the class of `f ∈ ℋ` is represented by `x ↦ ⟪ϱ(x) ξ, V f⟫`.

If moreover `μ` is translation invariant and the commutant of `ϱ` consists of scalars, `V` is a
unitary isomorphism (`TauCeti.HeisenbergDatum.Representation.vacuumEquiv`), and `V⁻¹` followed by
the isometry into `L²(μ)` maps `H` isometrically onto the reproduced functions. At `f = V⁻¹ φ`,
the representative `x ↦ ⟪ϱ(x) ξ, V f⟫` simplifies by
`TauCeti.HeisenbergDatum.Representation.vacuumIsometry_vacuumEquiv_symm_apply` to
`x ↦ ⟪ϱ(x) ξ, φ⟫`; and `simp` with
`TauCeti.HeisenbergDatum.Representation.vacuumEquiv_symm_apply_self` and
`TauCeti.ReproducingModel.completionToL2_toHilbertCompletion` shows that `ξ` is sent to the class
of `e`.

## Main definitions

* `TauCeti.ReproducingModel.toL2`: the class in `L²(μ)` of an element of the model.
* `TauCeti.ReproducingModel.completionToL2`: its extension to `ℋ`, a linear isometry
  `ℋ → L²(μ)`.

## Main results

* `TauCeti.ReproducingModel.memLp_two`: an element of the model is square-integrable.
* `TauCeti.ReproducingModel.coeFn_toL2`, `TauCeti.ReproducingModel.norm_eq_integral_norm_toL2`,
  `TauCeti.ReproducingModel.toL2_injective`: `toL2 v` is represented by `v`,
  `‖v‖ = ∫ ‖toL2 v x‖ dμ(x)`, and `toL2` is injective.
* `TauCeti.ReproducingModel.mem_range_toL2_iff`: `F` is the class of an element of the model if
  and only if it is integrable and `F x = ∫ F y * (β y x * e (x - y)) dμ(y)` for almost every `x`.
* `TauCeti.ReproducingModel.inner_toL2`: `⟪toL2 v, toL2 w⟫ = ⟨v, w⟩`.
* `TauCeti.ReproducingModel.completionToL2_toHilbertCompletion`,
  `TauCeti.ReproducingModel.range_completionToL2`: the isometry sends `j v` to `toL2 v`, and its
  image is the closure of the image of `toL2`.
* `TauCeti.ReproducingModel.coeFn_completionToL2`: for translation invariant `μ`, the class of `f`
  is represented by `x ↦ ⟪j (ϱ(x) e), f⟫`.
* `TauCeti.ReproducingModel.mem_range_completionToL2_iff`: for translation invariant `μ`, `F` is
  in the image of `ℋ` if and only if `F x = ∫ F y * (β y x * e (x - y)) dμ(y)` for almost every
  `x`.
* `TauCeti.ReproducingModel.coeFn_completionToL2_eq_inner_vacuumIsometry`: for a vacuum vector
  `ξ`, the class of `f` is represented by `x ↦ ⟪ϱ(x) ξ, V f⟫`.

## References

* The model, its Heisenberg operators and the form `⟨·, ·⟩` are those of
  `TauCeti.Analysis.HeisenbergModel.Model`; the completion `ℋ` is that of
  `TauCeti.Analysis.HeisenbergModel.HilbertCompletion`, and the extension of isometries to it is
  that of `TauCeti.Analysis.InnerProductSpace.SesquilinearForm.Completion`; the coefficients of a
  vacuum vector are those of `TauCeti.Analysis.HeisenbergModel.VacuumVector`, and the vacuum
  isometry and its inverse are those of `TauCeti.Analysis.HeisenbergModel.StoneVonNeumann`.
-/

public noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.ReproducingModel

open ContinuousLinearMap (denseRange_toHilbertCompletion
  fromHilbertCompletionIsometry_toHilbertCompletion inner_toHilbertCompletion)

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W]
  {β : HeisenbergDatum W} {μ : Measure W} {e : W → ℂ} [he : β.IsVacuum μ e]

/-! ### The class of an element of the model in `L²` -/

/-- An element of the model is square-integrable, as it is integrable and bounded by its norm
(`TauCeti.ReproducingModel.norm_apply_le`). -/
theorem memLp_two (v : ReproducingModel β μ e) : MemLp v 2 μ :=
  (memLp_one_iff_integrable.2 v.integrable).of_le_of_le
    (memLp_top_of_bound v.integrable.1 ‖v‖ (.of_forall (norm_apply_le v))) one_ne_zero one_le_two
    le_top

/-- The class in `L²(μ)` of an element of the model, a complex-linear map. -/
def toL2 : ReproducingModel β μ e →ₗ[ℂ] Lp ℂ 2 μ where
  toFun v := v.memLp_two.toLp v
  map_add' v w := MemLp.toLp_add v.memLp_two w.memLp_two
  map_smul' c v := MemLp.toLp_const_smul c v.memLp_two

/-- `toL2 v` is the class `MemLp.toLp` of the square-integrable function `v`. -/
theorem toL2_apply (v : ReproducingModel β μ e) : toL2 v = v.memLp_two.toLp v :=
  (rfl)

/-- The class `toL2 v` is represented by the function `v`. -/
theorem coeFn_toL2 (v : ReproducingModel β μ e) : (toL2 v : W → ℂ) =ᵐ[μ] v := by
  rw [toL2_apply]
  exact v.memLp_two.coeFn_toLp

/-- The norm of `v` in the model is the `L¹` norm `∫ ‖toL2 v x‖ dμ(x)` of its class in `L²(μ)`. -/
theorem norm_eq_integral_norm_toL2 (v : ReproducingModel β μ e) :
    ‖v‖ = ∫ x, ‖toL2 v x‖ ∂μ := by
  rw [norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 v] with x hx
  rw [hx]

/-- An element of the model is determined by its class in `L²(μ)`. -/
theorem toL2_injective : Function.Injective (toL2 : ReproducingModel β μ e → Lp ℂ 2 μ) :=
  -- The norm `∫ ‖toL2 v x‖ dμ(x)` of `v` vanishes when `toL2 v = 0`.
  (injective_iff_map_eq_zero toL2).2 fun v hv ↦ by
    rw [← norm_eq_zero, norm_eq_integral_norm_toL2, hv]
    exact integral_eq_zero_of_ae ((Lp.coeFn_zero ℂ 2 μ).mono fun x hx ↦ by
      simp only [hx, Pi.zero_apply, norm_zero])

/-- **The image of the model in `L²`**: a class `F ∈ L²(μ)` is the class `toL2 v` of an element of
the model if and only if it is integrable and reproduced by the kernel of the vacuum,
`F x = ∫ F y * (β y x * e (x - y)) dμ(y)` for almost every `x`. -/
theorem mem_range_toL2_iff {F : Lp ℂ 2 μ} :
    F ∈ Set.range (toL2 : ReproducingModel β μ e → Lp ℂ 2 μ) ↔
      Integrable F μ ∧ ∀ᵐ x ∂μ, ∫ y, F y * (β y x * e (x - y)) ∂μ = F x := by
  refine ⟨?_, fun ⟨hint, hF⟩ ↦ ?_⟩
  · rintro ⟨v, rfl⟩
    refine ⟨v.integrable.congr (coeFn_toL2 v).symm, ?_⟩
    filter_upwards [coeFn_toL2 v] with x hx
    rw [hx, ← v.integral_mul_kernel x]
    exact integral_congr_ae ((coeFn_toL2 v).mono fun y hy ↦ by simp only [hy])
  -- The kernel integral `P` of `F` agrees with `F` almost everywhere, so it is integrable and
  -- reproduced at every point.
  set P := fun x ↦ ∫ y, F y * (β y x * e (x - y)) ∂μ
  have hP : P =ᵐ[μ] F := hF
  have hrep (x : W) : ∫ y, P y * (β y x * e (x - y)) ∂μ = P x :=
    integral_congr_ae (hP.mono fun y hy ↦ by simp only [hy])
  refine ⟨mk P (hint.congr hP.symm) hrep, Lp.ext ?_⟩
  filter_upwards [coeFn_toL2 (mk P (hint.congr hP.symm) hrep), hP] with x hx hPx
  rw [hx, mk_apply, hPx]

variable [SecondCountableTopology W]

/-- The class map into `L²(μ)` turns the form `⟨v, w⟩ = ∫ conj (v x) * w x dμ(x)` of the model
into the inner product of `L²(μ)`. -/
@[simp]
theorem inner_toL2 (v w : ReproducingModel β μ e) : ⟪toL2 v, toL2 w⟫_ℂ = innerSL v w := by
  rw [toL2_apply v, L2.toLp_inner_of_ae_eq v.memLp_two (coeFn_toL2 w), innerSL_apply]
  simp only [RCLike.inner_apply']

/-! ### The completion in `L²` -/

variable (β μ e) in
/-- The linear isometry of the Hilbert space completion `ℋ` of the model into `L²(μ)` that sends
`toHilbertCompletion v` to the class `toL2 v` of `v`
(`TauCeti.ReproducingModel.completionToL2_toHilbertCompletion`). -/
def completionToL2 : HilbertCompletion β μ e →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  innerSL.fromHilbertCompletionIsometry (conj_innerSL · ·) re_innerSL_self_pos toL2 inner_toL2

/-- The isometry `ℋ → L²(μ)` sends `toHilbertCompletion v` to the class `toL2 v` of `v`. -/
@[simp]
theorem completionToL2_toHilbertCompletion (v : ReproducingModel β μ e) :
    completionToL2 β μ e (toHilbertCompletion v) = toL2 v :=
  fromHilbertCompletionIsometry_toHilbertCompletion _ _ v

/-- The image of the isometry `ℋ → L²(μ)` is the closure in `L²(μ)` of the classes of the elements
of the model. -/
theorem range_completionToL2 :
    Set.range (completionToL2 β μ e) =
      closure (Set.range (toL2 : ReproducingModel β μ e → Lp ℂ 2 μ)) := by
  -- `toL2` is `completionToL2 ∘ j`, `j` has dense range, and the image of an isometry out of a
  -- complete space is closed.
  have h : completionToL2 β μ e ''
      Set.range (toHilbertCompletion : ReproducingModel β μ e → HilbertCompletion β μ e) =
        Set.range (toL2 : ReproducingModel β μ e → Lp ℂ 2 μ) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext completionToL2_toHilbertCompletion)
  rw [← h, (completionToL2 β μ e).isometry.isClosedEmbedding.closure_image_eq,
    denseRange_toHilbertCompletion.closure_range, Set.image_univ]

/-- If bounded linear functionals `ℓ x` of the completion extend the evaluations,
`ℓ x (j v) = v x`, then the class of `f` in `L²(μ)` is represented by `x ↦ ℓ x f`. -/
private theorem coeFn_completionToL2_eq_of_apply {ℓ : W → HilbertCompletion β μ e →L[ℂ] ℂ}
    (hℓ : ∀ x v, ℓ x (toHilbertCompletion v) = v x) (f : HilbertCompletion β μ e) :
    (completionToL2 β μ e f : W → ℂ) =ᵐ[μ] fun x ↦ ℓ x f := by
  -- Approximate `f` by vectors `j (v n)` of the model. The classes `toL2 (v n)` converge in `L²`,
  -- hence almost everywhere along a subsequence, and `v n x = ℓ x (j (v n))` converges to `ℓ x f`
  -- for every `x`.
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_toHilbertCompletion f)
  choose v hv using hu
  have hjv : Tendsto (fun n ↦ toHilbertCompletion (v n)) atTop (𝓝 f) := by
    simpa only [hv] using hlim
  have hL2 : Tendsto (fun n ↦ toL2 (v n)) atTop (𝓝 (completionToL2 β μ e f)) := by
    simpa only [Function.comp_def, completionToL2_toHilbertCompletion] using
      ((completionToL2 β μ e).continuous.tendsto f).comp hjv
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.2 fun n ↦ coeFn_toL2 (v n)] with x hx hvx
  refine tendsto_nhds_unique hx ?_
  simpa only [Function.comp_def, hℓ, hvx] using
    (((ℓ x).continuous).tendsto f).comp (hjv.comp hns.tendsto_atTop)

/-! ### The image of the completion: the reproduced functions -/

section Invariant

variable [μ.IsAddLeftInvariant]

/-- For translation invariant `μ`, the class in `L²(μ)` of a vector `f` of the completion is
represented by the function `x ↦ ⟪j (ϱ(x) e), f⟫`, where `ϱ(x) e` is the translate
`y ↦ β x y * e (y - x)` of the vacuum vector. -/
theorem coeFn_completionToL2 (f : HilbertCompletion β μ e) :
    (completionToL2 β μ e f : W → ℂ) =ᵐ[μ]
      fun x ↦ ⟪toHilbertCompletion (heisenbergRep x vacuum), f⟫_ℂ :=
  -- `⟪j (ϱ(x) e), j v⟫ = ⟨ϱ(x) e, v⟩ = v x` is the reproducing property of the model.
  coeFn_completionToL2_eq_of_apply
    (ℓ := fun x ↦ _root_.innerSL ℂ (toHilbertCompletion (heisenbergRep x vacuum)))
    (fun x v ↦ by rw [innerSL_apply_apply, inner_toHilbertCompletion, innerSL_heisenbergRep_vacuum])
    f

/-- For `F ∈ L²(μ)`, the kernel integral `∫ F y * (β y x * e (x - y)) dμ(y)` is the inner product
of `F` with the class of the translate `ϱ(x) e` of the vacuum vector. -/
private theorem integral_mul_kernel_eq_inner (F : Lp ℂ 2 μ) (x : W) :
    ∫ y, F y * (β y x * e (x - y)) ∂μ =
      ⟪toL2 (heisenbergRep x (vacuum : ReproducingModel β μ e)), F⟫_ℂ := by
  rw [toL2_apply, L2.toLp_inner_of_ae_eq (memLp_two _) EventuallyEq.rfl]
  congr 1 with y
  -- `conj (β x y * e (y - x)) = β y x * e (x - y)`, as `e` is real and even.
  have h : e (y - x) = e (x - y) := by rw [← neg_sub, he.apply_neg]
  simp [β.conj_apply, he.conj_apply, h, mul_comm]

/-- For `F ∈ L²(μ)` and the isometry `T : ℋ → L²(μ)`, the kernel integral of `F` is represented
by `T (T* F)`: at `x` it is `⟪T (j (ϱ(x) e)), F⟫ = ⟪j (ϱ(x) e), T* F⟫`. -/
private theorem integral_mul_kernel_ae_eq (F : Lp ℂ 2 μ) :
    (fun x ↦ ∫ y, F y * (β y x * e (x - y)) ∂μ) =ᵐ[μ]
      completionToL2 β μ e ((completionToL2 β μ e).toContinuousLinearMap.adjoint F) := by
  filter_upwards [coeFn_completionToL2 ((completionToL2 β μ e).toContinuousLinearMap.adjoint F)]
    with x hx
  simp [hx, integral_mul_kernel_eq_inner, ContinuousLinearMap.adjoint_inner_right]

/-- **The image of the completion in `L²`**: for translation invariant `μ`, a class `F ∈ L²(μ)` is
in the image of the isometry `ℋ → L²(μ)` (the closure of the classes of the elements of the model,
`TauCeti.ReproducingModel.range_completionToL2`) if and only if it is reproduced by the kernel of
the vacuum: `F x = ∫ F y * (β y x * e (x - y)) dμ(y)` for almost every `x`. Its integrable
elements are the classes of the elements of the model
(`TauCeti.ReproducingModel.mem_range_toL2_iff`). -/
theorem mem_range_completionToL2_iff {F : Lp ℂ 2 μ} :
    F ∈ Set.range (completionToL2 β μ e) ↔
      ∀ᵐ x ∂μ, ∫ y, F y * (β y x * e (x - y)) ∂μ = F x := by
  set T := (completionToL2 β μ e).toContinuousLinearMap
  have h := integral_mul_kernel_ae_eq (β := β) (e := e) F
  refine ⟨fun hF ↦ ?_, fun hF ↦ ⟨T.adjoint F, Lp.ext (h.symm.trans hF)⟩⟩
  -- `T T*` fixes the range of the isometry `T`.
  rwa [(completionToL2 β μ e).apply_adjoint_apply_of_mem_range hF] at h

end Invariant

/-! ### Vacuum vectors -/

section VacuumVector

open HeisenbergDatum.Representation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ϱ : β.Representation H) {ξ : H} (hξ : ∀ y, ⟪ξ, ϱ y ξ⟫_ℂ = e y)

/-- For a vacuum vector `ξ` of a representation `ϱ` on a Hilbert space `H`
(`⟪ξ, ϱ y ξ⟫ = e y` for every `y`), with vacuum isometry `V : ℋ → H`, the class in `L²(μ)` of a
vector `f` of the completion is represented by `x ↦ ⟪ϱ(x) ξ, V f⟫`. -/
theorem coeFn_completionToL2_eq_inner_vacuumIsometry (f : HilbertCompletion β μ e) :
    (completionToL2 β μ e f : W → ℂ) =ᵐ[μ] fun x ↦ ⟪ϱ x ξ, ϱ.vacuumIsometry μ hξ f⟫_ℂ :=
  -- `⟪ϱ(x) ξ, V (j v)⟫ = v x` is the coefficient of the vacuum vector.
  coeFn_completionToL2_eq_of_apply
    (ℓ := fun x ↦ _root_.innerSL ℂ (ϱ x ξ) ∘L (ϱ.vacuumIsometry μ hξ).toContinuousLinearMap)
    (fun x v ↦ by simp [ϱ.inner_apply_integrated hξ]) f

end VacuumVector

end TauCeti.ReproducingModel
