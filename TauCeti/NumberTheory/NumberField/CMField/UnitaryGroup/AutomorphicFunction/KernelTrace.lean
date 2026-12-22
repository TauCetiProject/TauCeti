/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.KernelForm
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.ConvIndicator
import TauCeti.Analysis.InnerProductSpace.SesquilinearForm
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.KernelBound
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Traces on automorphic forms as integrals of the kernel

Let `V` be a framed hermitian space of signs `s` over a CM field `E`, of dimension `n`, let `e` be
an idempotent kernel on `G_∞(s)` with `|e(z)| ‖z‖ ^ B` bounded for some `B > 4 n²`, and let `K` be a
compact open subgroup of `G_f`. Write `π` for the action of `G_f` on bounded automorphic functions
by right translation, and `e_K` for the average over `K`. An element `a` of the group algebra
`ℂ[G_f]` acts on the space `𝒜(V, e, K)` of forms of type `e` and level `K` by `e_K ∘ π(a)`
(`TauCeti.FramedHermitianSpace.levelOperator`).

If `Γ_V \ G(s)` has finite volume and `𝒜(V, e, K)` has finite dimension, the trace of this operator
is the integral of an automorphic kernel over the diagonal:
`vol(K) tr(e_K ∘ π(a)) = ∫ x, ∑ γ, e((x⁻¹ γ x)_∞) (a ⋆ 1_K)((x⁻¹ γ x)_f)`, the integral being over
`Γ_V \ G(s)`. The functions `a ⋆ 1_K` (`TauCeti.convIndicator`) are all the locally constant
functions with compact support that are right invariant under `K`
(`TauCeti.mem_range_convIndicator_iff`).

## Main definitions

* `TauCeti.FramedHermitianSpace.levelOperator`: the operator `e_K ∘ π(a)` on `𝒜(V, e, K)`.

## Main results

* `TauCeti.FramedHermitianSpace.partialKernel_convIndicator_eq_sum`: the kernel of `e ⊗ (a ⋆ 1_K)`
  in an orthonormal basis of `𝒜(V, e, K)`.
* `TauCeti.FramedHermitianSpace.haar_mul_trace_levelOperator`: the trace as an integral.
* `TauCeti.FramedHermitianSpace.haar_mul_trace_eq_integral_partialKernel`: the case where `π(a)`
  preserves `𝒜(V, e, K)`.

## Attribution

Adapted from `New.Space.tsum_kernel_eq_sum`, `New.Space.partialKernel_convIndicator_eq_sum` and
`New.Space.volume_mul_trace_eq` in `src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean). There `π(a)` is assumed to preserve
`𝒜(V, e, K)`.
-/

public section

noncomputable section

open Matrix MeasureTheory NumberField Representation
open scoped ComplexConjugate

namespace TauCeti.FramedHermitianSpace

open adelicUnitaryGroup infiniteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-! ### The operators -/

section Operator

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
  {K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}
  (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))

/-- The average `e_K` over a compact open subgroup `K` of `G_f`, on bounded automorphic functions.
-/
private def levelAverage : V.BoundedAutomorphicFunction →ₗ[ℂ] V.BoundedAutomorphicFunction :=
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hK
  smoothAverage (V.boundedAutomorphicRepresentation.comp K.toSubgroup.subtype)
    (hasUnitProOrder_of_algebra ℚ)

/-- The average over `K` maps forms of type `e` to forms of type `e` and level `K`. -/
private theorem levelAverage_mem {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.formsOfType μ e) :
    V.levelAverage hK F ∈ V.formsOfTypeOfLevel μ e K := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hK
  let σ : Representation ℂ K.toSubgroup V.BoundedAutomorphicFunction :=
    V.boundedAutomorphicRepresentation.comp K.toSubgroup.subtype
  let W : Subrepresentation σ :=
    ⟨(V.formsOfType μ e).toSubmodule, fun k ↦ (V.formsOfType μ e).apply_mem_toSubmodule k.val⟩
  refine (mem_formsOfTypeOfLevel_iff _ _).2
    ⟨smoothAverage_apply_mem σ (hasUnitProOrder_of_algebra ℚ) W hF, fun k hk g ↦ ?_⟩
  have h := smoothAverage_apply_mem_invariants σ (hasUnitProOrder_of_algebra ℚ) F ⟨k, hk⟩
  rw [← V.boundedAutomorphicRepresentation_apply k]
  exact congrArg (fun F' : V.BoundedAutomorphicFunction ↦ F' g) h

/-- The average over `K` fixes the forms of type `e` and level `K`. -/
private theorem levelAverage_of_mem {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.formsOfTypeOfLevel μ e K) : V.levelAverage hK F = F := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hK
  refine smoothAverage_apply_of_mem_invariants _ (hasUnitProOrder_of_algebra ℚ) fun k ↦ ?_
  ext g
  exact (V.boundedAutomorphicRepresentation_apply k.val F g).trans
    (((mem_formsOfTypeOfLevel_iff _ _).1 hF).2 k.val k.property g)

/-- The group algebra of `G_f` preserves the forms of type `e`. -/
private theorem asAlgebraHom_mem_formsOfType (a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι))
    {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.formsOfType μ e) :
    V.boundedAutomorphicRepresentation.asAlgebraHom a F ∈ V.formsOfType μ e := by
  rw [asAlgebraHom_apply]
  exact (V.formsOfType μ e).toSubmodule.sum_mem fun h _ ↦
    (V.formsOfType μ e).toSubmodule.smul_mem _ ((V.formsOfType μ e).apply_mem_toSubmodule h hF)

/-- The operator `e_K ∘ π(a)` on the forms of type `e` and level `K`, for a compact open subgroup
`K` of `G_f` and an element `a` of the group algebra of `G_f`: act by `a` through right translation,
then average over `K`. -/
def levelOperator (a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) :
    Module.End ℂ (V.formsOfTypeOfLevel μ e K) :=
  (V.levelAverage hK ∘ₗ V.boundedAutomorphicRepresentation.asAlgebraHom a).restrict fun _ hF ↦
    V.levelAverage_mem μ e hK
      (V.asAlgebraHom_mem_formsOfType μ e a ((mem_formsOfTypeOfLevel_iff _ _).1 hF).1)

/-- `levelOperator` averages the action of `a` over `K`. -/
theorem coe_levelOperator_apply [CompactSpace K.toSubgroup]
    (a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) (F : V.formsOfTypeOfLevel μ e K) :
    (V.levelOperator μ e hK a F : V.BoundedAutomorphicFunction) =
      smoothAverage (V.boundedAutomorphicRepresentation.comp K.toSubgroup.subtype)
        (hasUnitProOrder_of_algebra ℚ) (V.boundedAutomorphicRepresentation.asAlgebraHom a F) :=
  (rfl)

/-- Where the action of `a` on a form of type `e` and level `K` has level `K` again, `levelOperator`
is the action of `a`. -/
theorem coe_levelOperator_apply_of_mem {a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)}
    {F : V.formsOfTypeOfLevel μ e K}
    (h : V.boundedAutomorphicRepresentation.asAlgebraHom a F ∈ V.formsOfTypeOfLevel μ e K) :
    (V.levelOperator μ e hK a F : V.BoundedAutomorphicFunction) =
      V.boundedAutomorphicRepresentation.asAlgebraHom a F :=
  V.levelAverage_of_mem μ e hK h

end Operator

/-! ### The kernel in an orthonormal basis -/

variable {μ : Measure (infiniteAdelicUnitaryGroup E s)}
  {e : infiniteAdelicUnitaryGroup E s → ℂ} {B : ℕ}
  {K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}

/-- The conjugate of the kernel of `e ⊗ 1_K` at `x` is a form of type `e` and level `K`. -/
private theorem exists_kernelForm [μ.IsMulLeftInvariant] (he : IsIdempotentKernel e μ)
    (hB : 4 * Fintype.card ι ^ 2 < B) (h_decay : ∃ C : ℝ, ∀ z, ‖e z‖ * size z ^ B ≤ C)
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))) (x : adelicUnitaryGroup E s) :
    ∃ F ∈ V.formsOfTypeOfLevel μ e K, ∀ g, conj (F g) =
      V.partialKernel e ((K : Set (finiteAdelicUnitaryGroup E ι)).indicator 1) Set.univ x g := by
  classical
  exact V.exists_mem_formsOfTypeOfLevel_conj_eq_partialKernel he hB h_decay K
    (.intro hK fun _ hy ↦ Set.indicator_of_notMem hy _) (fun u hu y ↦ by
      simp only [Set.indicator, SetLike.mem_coe, mul_mem_cancel_right hu, Pi.one_apply]) x

variable [IsFiniteMeasure (V.rationalPoints.cutoffMeasure (prodHaar E s μ))]

/-- The Petersson product on the forms of type `e` and level `K`. -/
private def formsPetersson :
    V.formsOfTypeOfLevel μ e K →ₗ⋆[ℂ] V.formsOfTypeOfLevel μ e K →ₗ[ℂ] ℂ :=
  (V.peterssonForm (V.rationalPoints.cutoffMeasure (prodHaar E s μ))).domRestrict₁₂ _ _

private theorem formsPetersson_apply (v w : V.formsOfTypeOfLevel μ e K) :
    V.formsPetersson v w =
      petersson (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) v.val w.val :=
  peterssonForm_apply v.val w.val

private theorem isSymm_formsPetersson :
    (V.formsPetersson : V.formsOfTypeOfLevel μ e K →ₗ⋆[ℂ] _ →ₗ[ℂ] ℂ).IsSymm :=
  ⟨fun v w ↦ by simpa only [formsPetersson_apply] using conj_petersson _ v.val w.val⟩

variable [μ.IsHaarMeasure]

/-- The rational points act on `G(s)` with an orbit cutoff. -/
private theorem hasOrbitCutoff_count [MeasurableSpace (adelicUnitaryGroup E s)]
    [BorelSpace (adelicUnitaryGroup E s)] :
    HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s) := by
  have : IsClosed (V.rationalPoints : Set (adelicUnitaryGroup E s)) :=
    V.rationalPoints.isClosed_of_discreteTopology
  exact Subgroup.hasOrbitCutoff_of_isClosed _

/-- The Petersson product on the forms of type `e` and level `K` is positive definite. -/
private theorem re_formsPetersson_self_pos (v : V.formsOfTypeOfLevel μ e K) (hv : v ≠ 0) :
    0 < RCLike.re (V.formsPetersson v v) := by
  have : Countable V.rationalPoints := V.rationalPoints.countable_of_discreteTopology
  have : MeasurableMul₂ (adelicUnitaryGroup E s) := ContinuousMul.measurableMul₂
  have := V.hasOrbitCutoff_count
  rw [formsPetersson_apply, RCLike.re_to_complex]
  refine (re_petersson_self_nonneg _ _).lt_of_ne' fun h ↦ hv (Subtype.ext ?_)
  rw [petersson_self, Complex.ofReal_re] at h
  exact (peterssonForm_cutoffMeasure_self_eq_zero_iff (μ := prodHaar E s μ) v.val).1
    (by rw [peterssonForm_apply, petersson_self, h, Complex.ofReal_zero])

/-- The Petersson product with a form of level `K` does not see the average over `K`. -/
private theorem peterssonForm_levelAverage
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))) {v : V.BoundedAutomorphicFunction}
    (hv : v ∈ V.formsOfTypeOfLevel μ e K) (F : V.BoundedAutomorphicFunction) :
    V.peterssonForm (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) v (V.levelAverage hK F) =
      V.peterssonForm (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) v F := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hK
  have : (prodHaar E s μ).IsMulRightInvariant :=
    V.rationalPoints.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure
  have : Countable V.rationalPoints := V.rationalPoints.countable_of_discreteTopology
  have : MeasurableMul₂ (adelicUnitaryGroup E s) := ContinuousMul.measurableMul₂
  have := V.hasOrbitCutoff_count
  -- the average is self-adjoint, as right translation preserves the Petersson product
  have h := isSelfAdjoint_smoothAverage
    (V.boundedAutomorphicRepresentation.comp K.toSubgroup.subtype) (hasUnitProOrder_of_algebra ℚ)
    (V.peterssonForm (V.rationalPoints.cutoffMeasure (prodHaar E s μ)))
    (fun k F F' ↦ peterssonForm_boundedAutomorphicRepresentation k.val F F') F v
  exact h.trans (congrArg (V.peterssonForm _ · F) (V.levelAverage_of_mem μ e hK hv))

section Basis

variable {J : Type*} [Fintype J] [DecidableEq J] (b : Module.Basis J ℂ (V.formsOfTypeOfLevel μ e K))
  (hb : ∀ i j, V.peterssonForm (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) (b i).val
    (b j).val = if i = j then 1 else 0)

include hb

/-- The kernel of `e ⊗ 1_K` in a basis of forms that is orthonormal for the Petersson product. -/
private theorem partialKernel_indicator_eq_sum (he : IsIdempotentKernel e μ)
    (hB : 4 * Fintype.card ι ^ 2 < B) (h_decay : ∃ C : ℝ, ∀ z, ‖e z‖ * size z ^ B ≤ C)
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))) (x g : adelicUnitaryGroup E s) :
    V.partialKernel e ((K : Set (finiteAdelicUnitaryGroup E ι)).indicator 1) Set.univ x g =
      (finiteAdelicUnitaryGroup.haar E ι).real K * ∑ i, (b i).val x * conj ((b i).val g) := by
  obtain ⟨F, hFm, hF⟩ := V.exists_kernelForm he hB h_decay hK x
  have h_expand := congrArg (fun v : V.formsOfTypeOfLevel μ e K ↦ v.val g)
    (LinearMap.sum_apply_smul_eq_of_orthonormal (h := V.formsPetersson) hb ⟨F, hFm⟩)
  have h_eval : ∑ i, V.formsPetersson (b i) ⟨F, hFm⟩ * (b i).val g = F g := by
    rw [← h_expand]
    simp
  rw [← hF g, ← h_eval, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, formsPetersson_apply, conj_petersson,
    V.petersson_eq_haar_mul_of_conj_eq_partialKernel he.integrable hK hF (b i).property, mul_assoc]

/-- **The kernel in an orthonormal basis.** Let `e` be an idempotent kernel with `|e(z)| ‖z‖ ^ B`
bounded, where `B > 4 n²`, let `K` be a compact open subgroup of `G_f`, and let `Γ_V \ G(s)` have
finite volume. For a basis `b` of the forms of type `e` and level `K` that is orthonormal for the
Petersson product, and an element `a` of the group algebra of `G_f`, the kernel of `e ⊗ (a ⋆ 1_K)`
at `(x, g)` is `vol(K) ∑ i, (π(a) (b i))(x) conj((b i)(g))`. -/
theorem partialKernel_convIndicator_eq_sum (he : IsIdempotentKernel e μ)
    (hB : 4 * Fintype.card ι ^ 2 < B) (h_decay : ∃ C : ℝ, ∀ z, ‖e z‖ * size z ^ B ≤ C)
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))
    (a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) (x g : adelicUnitaryGroup E s) :
    V.partialKernel e (convIndicator ℂ K hK a).val Set.univ x g =
      (finiteAdelicUnitaryGroup.haar E ι).real K *
        ∑ i, V.boundedAutomorphicRepresentation.asAlgebraHom a (b i).val x *
          conj ((b i).val g) := by
  classical
  have h_summable (a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) :
      Summable fun γ ↦
        V.kernelTerm e (convIndicator ℂ K hK a).val (Set.univ.indicator 1) x γ g := by
    have hc := LocallyConstant.mem_compactlySupported.1 (convIndicator ℂ K hK a).property
    obtain ⟨_, _, h⟩ := V.exists_tsum_norm_kernelTerm_le hB h_decay hc
      (hc.exists_bound_of_continuous (convIndicator ℂ K hK a).val.continuous)
    exact (h Set.univ x g).1.of_norm
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [partialKernel_def, kernelTerm_def]
  | add a a' ha ha' =>
    have h_add := V.partialKernel_add (h_summable a) (h_summable a')
    rw [ha, ha'] at h_add
    simpa [add_mul, Finset.sum_add_distrib, mul_add] using h_add
  | single h c =>
    -- translating `1_K` by `h` translates the kernel in the first variable
    have h_fun : ⇑(convIndicator ℂ K hK (MonoidAlgebra.single h c)).val =
        c • fun y ↦ (K : Set (finiteAdelicUnitaryGroup E ι)).indicator
          (1 : finiteAdelicUnitaryGroup E ι → ℂ) (h⁻¹ * y * 1) := by
      ext y
      simp [Set.indicator, Set.mem_smul_set_iff_inv_smul_mem]
    rw [h_fun, partialKernel_const_smul, partialKernel_comp_inv_mul_mul,
      V.partialKernel_indicator_eq_sum b hb he hB h_decay hK]
    simp only [map_one, mul_one, asAlgebraHom_single, LinearMap.smul_apply, Submodule.coe_smul,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, boundedAutomorphicRepresentation_apply,
      mul_assoc, ← Finset.mul_sum]
    ring

end Basis

/-! ### The trace -/

variable [FiniteDimensional ℂ (V.formsOfTypeOfLevel μ e K)]

/-- **The trace on forms as an integral of the kernel.** Let `e` be an idempotent kernel with
`|e(z)| ‖z‖ ^ B` bounded, where `B > 4 n²`, let `K` be a compact open subgroup of `G_f`, let
`Γ_V \ G(s)` have finite volume and let the space of forms of type `e` and level `K` have finite
dimension. For an element `a` of the group algebra of `G_f`, the function
`x ↦ ∑ γ, e((x⁻¹ γ x)_∞) (a ⋆ 1_K)((x⁻¹ γ x)_f)` is integrable over `Γ_V \ G(s)`, and its integral
is `vol(K)` times the trace of `e_K ∘ π(a)` on this space. -/
theorem haar_mul_trace_levelOperator (he : IsIdempotentKernel e μ)
    (hB : 4 * Fintype.card ι ^ 2 < B) (h_decay : ∃ C : ℝ, ∀ z, ‖e z‖ * size z ^ B ≤ C)
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))
    (a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) :
    Integrable (fun x ↦ V.partialKernel e (convIndicator ℂ K hK a).val Set.univ x x)
        (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) ∧
      (finiteAdelicUnitaryGroup.haar E ι).real K *
          LinearMap.trace ℂ (V.formsOfTypeOfLevel μ e K) (V.levelOperator μ e hK a) =
        ∫ x, V.partialKernel e (convIndicator ℂ K hK a).val Set.univ x x
          ∂V.rationalPoints.cutoffMeasure (prodHaar E s μ) := by
  set ν := V.rationalPoints.cutoffMeasure (prodHaar E s μ)
  obtain ⟨b, hb⟩ := LinearMap.IsSymm.exists_basis_orthonormal (𝕜 := ℂ)
    (E := V.formsOfTypeOfLevel μ e K) (h := V.formsPetersson) V.isSymm_formsPetersson
    V.re_formsPetersson_self_pos
  let Tb (i) := V.boundedAutomorphicRepresentation.asAlgebraHom a (b i).val
  have h_kernel (x) : V.partialKernel e (convIndicator ℂ K hK a).val Set.univ x x =
      (finiteAdelicUnitaryGroup.haar E ι).real K * ∑ i, conj ((b i).val x) * Tb i x := by
    rw [V.partialKernel_convIndicator_eq_sum b hb he hB h_decay hK]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  have h_int (i) : Integrable (fun x ↦ conj ((b i).val x) * Tb i x) ν :=
    V.integrable_conj_mul ν (b i).val (Tb i)
  simp only [h_kernel]
  refine ⟨(integrable_finsetSum _ fun i _ ↦ h_int i).const_mul _, ?_⟩
  have h_trace : LinearMap.trace ℂ (V.formsOfTypeOfLevel μ e K) (V.levelOperator μ e hK a) =
      ∑ i, V.formsPetersson (b i) (V.levelOperator μ e hK a (b i)) :=
    LinearMap.trace_eq_sum_of_orthonormal (𝕜 := ℂ) (E := V.formsOfTypeOfLevel μ e K)
      (h := V.formsPetersson) hb _
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ h_int i, h_trace]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    (V.peterssonForm_levelAverage hK (b i).property (Tb i)).trans
      ((peterssonForm_apply _ _).trans (petersson_def ν _ _))

/-- **The trace of an action that preserves the level.** Let `e` be an idempotent kernel with
`|e(z)| ‖z‖ ^ B` bounded, where `B > 4 n²`, let `K` be a compact open subgroup of `G_f`, let
`Γ_V \ G(s)` have finite volume and let the space of forms of type `e` and level `K` have finite
dimension. If `T` is an endomorphism of this space that acts as an element `a` of the group algebra
of `G_f`, then `vol(K)` times the trace of `T` is the integral over `Γ_V \ G(s)` of
`x ↦ ∑ γ, e((x⁻¹ γ x)_∞) (a ⋆ 1_K)((x⁻¹ γ x)_f)`. -/
theorem haar_mul_trace_eq_integral_partialKernel (he : IsIdempotentKernel e μ)
    (hB : 4 * Fintype.card ι ^ 2 < B) (h_decay : ∃ C : ℝ, ∀ z, ‖e z‖ * size z ^ B ≤ C)
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))
    {a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)}
    {T : Module.End ℂ (V.formsOfTypeOfLevel μ e K)}
    (hT : ∀ F, (T F).val = V.boundedAutomorphicRepresentation.asAlgebraHom a F.val) :
    (finiteAdelicUnitaryGroup.haar E ι).real K *
        LinearMap.trace ℂ (V.formsOfTypeOfLevel μ e K) T =
      ∫ x, V.partialKernel e (convIndicator ℂ K hK a).val Set.univ x x
        ∂V.rationalPoints.cutoffMeasure (prodHaar E s μ) := by
  have h : T = V.levelOperator μ e hK a := LinearMap.ext fun F ↦ Subtype.ext <| by
    rw [V.coe_levelOperator_apply_of_mem μ e hK (hT F ▸ (T F).property), hT]
  rw [h, (V.haar_mul_trace_levelOperator he hB h_decay hK a).2]

end TauCeti.FramedHermitianSpace
