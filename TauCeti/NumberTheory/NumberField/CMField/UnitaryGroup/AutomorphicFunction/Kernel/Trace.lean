/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Kernel.Form
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.LevelOperator
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.ConvIndicator
import TauCeti.LinearAlgebra.BilinearForm.Dual.Family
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

## Main results

* `TauCeti.FramedHermitianSpace.partialKernel_convIndicator_eq_sum`: the kernel of `e ⊗ (a ⋆ 1_K)`
  in an orthonormal basis of `𝒜(V, e, K)`.
* `TauCeti.FramedHermitianSpace.exists_basis_formsOfTypeOfLevel_orthonormal`: such a basis exists
  when `𝒜(V, e, K)` has finite dimension, and
  `TauCeti.FramedHermitianSpace.exists_basis_partialKernel_convIndicator_eq_sum`: one basis gives
  the kernel for every `a`.
* `TauCeti.FramedHermitianSpace.integrable_partialKernel_convIndicator_self`: the kernel is
  integrable on the diagonal.
* `TauCeti.FramedHermitianSpace.measureReal_mul_trace_levelOperator_eq_integral_partialKernel`: the
  trace as an integral.
* `TauCeti.FramedHermitianSpace.measureReal_mul_trace_eq_integral_partialKernel`: the case where
  `π(a)` preserves `𝒜(V, e, K)`.

## Attribution

Adapted from `New.Space.tsum_kernel_eq_sum`, `New.Space.partialKernel_convIndicator_eq_sum` and
`New.Space.volume_mul_trace_eq` in `src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean). The last of these assumes that
`π(a)` preserves `𝒜(V, e, K)`; here this is the case
`TauCeti.FramedHermitianSpace.measureReal_mul_trace_eq_integral_partialKernel`.
-/

public section

noncomputable section

open Matrix MeasureTheory NumberField Representation
open scoped ComplexConjugate

namespace TauCeti.FramedHermitianSpace

open adelicUnitaryGroup infiniteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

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

variable [IsFiniteMeasure (V.rationalPoints.cutoffMeasure (prodHaar E s μ))] [μ.IsHaarMeasure]

section Basis

variable {J : Type*} [Fintype J] [DecidableEq J] (b : Module.Basis J ℂ (V.formsOfTypeOfLevel μ e K))
  (hb : ∀ i j, V.peterssonForm (V.rationalPoints.cutoffMeasure (prodHaar E s μ))
    (b i).val (b j).val = if i = j then 1 else 0)

include hb

omit [Fintype J] [μ.IsHaarMeasure] in
/-- The coordinates in a basis of forms that is orthonormal for the Petersson product. -/
private theorem repr_apply_eq_peterssonForm (v : V.formsOfTypeOfLevel μ e K) (i : J) :
    b.repr v i =
      V.peterssonForm (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) (b i).val v.val := by
  -- `b` is dual to itself for the flipped form
  simpa only [LinearMap.flip_apply, LinearMap.domRestrict₁₂_apply] using
    b.repr_apply_eq_apply_of_dual (v := b)
      (B := ((V.peterssonForm (V.rationalPoints.cutoffMeasure (prodHaar E s μ))).domRestrict₁₂
        (V.formsOfTypeOfLevel μ e K) (V.formsOfTypeOfLevel μ e K)).flip)
      (fun i j ↦ by simp only [LinearMap.flip_apply, LinearMap.domRestrict₁₂_apply, hb, eq_comm])
      v i

/-- The kernel of `e ⊗ 1_K` in a basis of forms that is orthonormal for the Petersson product. -/
private theorem partialKernel_indicator_eq_sum (he : IsIdempotentKernel e μ)
    (hB : 4 * Fintype.card ι ^ 2 < B) (h_decay : ∃ C : ℝ, ∀ z, ‖e z‖ * size z ^ B ≤ C)
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))) (x g : adelicUnitaryGroup E s) :
    V.partialKernel e ((K : Set (finiteAdelicUnitaryGroup E ι)).indicator 1) Set.univ x g =
      (finiteAdelicUnitaryGroup.haar E ι).real K * ∑ i, (b i).val x * conj ((b i).val g) := by
  obtain ⟨F, hFm, hF⟩ := V.exists_kernelForm he hB h_decay hK x
  have h_eval : ∑ i, petersson (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) (b i).val F *
      (b i).val g = F g := by
    have h := congrArg (fun v : V.formsOfTypeOfLevel μ e K ↦ v.val g) (b.sum_repr ⟨F, hFm⟩)
    simpa [V.repr_apply_eq_peterssonForm b hb] using h
  rw [← hF g, ← h_eval, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, conj_petersson,
    V.petersson_eq_measureReal_mul_of_conj_eq_partialKernel he.integrable hK hF (b i).property,
    OpenSubgroup.coe_toSubgroup, mul_assoc]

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

omit [IsFiniteMeasure (V.rationalPoints.cutoffMeasure (prodHaar E s μ))] in
/-- The rational points act on `G(s)` with an orbit cutoff. -/
private theorem hasOrbitCutoff_count [MeasurableSpace (adelicUnitaryGroup E s)]
    [BorelSpace (adelicUnitaryGroup E s)] :
    HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s) := by
  have : IsClosed (V.rationalPoints : Set (adelicUnitaryGroup E s)) :=
    V.rationalPoints.isClosed_of_discreteTopology
  exact Subgroup.hasOrbitCutoff_of_isClosed _

variable (μ e) in
/-- **Orthonormal bases of forms.** Let `K` be a subgroup of `G_f`, let `Γ_V \ G(s)` have finite
volume and let the space of forms of type `e` and level `K` have finite dimension. Then this space
has a basis that is orthonormal for the Petersson product over `Γ_V \ G(s)`. -/
theorem exists_basis_formsOfTypeOfLevel_orthonormal
    (K : Subgroup (finiteAdelicUnitaryGroup E ι))
    [FiniteDimensional ℂ (V.formsOfTypeOfLevel μ e K)] :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ (V.formsOfTypeOfLevel μ e K))) ℂ
        (V.formsOfTypeOfLevel μ e K),
      ∀ i j, V.peterssonForm (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) (b i).val
        (b j).val = if i = j then 1 else 0 := by
  have : Countable V.rationalPoints := V.rationalPoints.countable_of_discreteTopology
  have : MeasurableMul₂ (adelicUnitaryGroup E s) := ContinuousMul.measurableMul₂
  have := V.hasOrbitCutoff_count
  exact exists_basis_peterssonForm_orthonormal (prodHaar E s μ) _

/-- **The kernel in some orthonormal basis.** Let `e` be an idempotent kernel with `|e(z)| ‖z‖ ^ B`
bounded, where `B > 4 n²`, let `K` be a compact open subgroup of `G_f`, let `Γ_V \ G(s)` have finite
volume and let the space of forms of type `e` and level `K` have finite dimension. This space has a
basis `b`, orthonormal for the Petersson product, such that for every element `a` of the group
algebra of `G_f` the kernel of `e ⊗ (a ⋆ 1_K)` at `(x, g)` is
`vol(K) ∑ i, (π(a) (b i))(x) conj((b i)(g))`. -/
theorem exists_basis_partialKernel_convIndicator_eq_sum
    [FiniteDimensional ℂ (V.formsOfTypeOfLevel μ e K)] (he : IsIdempotentKernel e μ)
    (hB : 4 * Fintype.card ι ^ 2 < B) (h_decay : ∃ C : ℝ, ∀ z, ‖e z‖ * size z ^ B ≤ C)
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ (V.formsOfTypeOfLevel μ e K))) ℂ
        (V.formsOfTypeOfLevel μ e K),
      (∀ i j, V.peterssonForm (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) (b i).val
        (b j).val = if i = j then 1 else 0) ∧
      ∀ (a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) (x g : adelicUnitaryGroup E s),
        V.partialKernel e (convIndicator ℂ K hK a).val Set.univ x g =
          (finiteAdelicUnitaryGroup.haar E ι).real K *
            ∑ i, V.boundedAutomorphicRepresentation.asAlgebraHom a (b i).val x *
              conj ((b i).val g) := by
  obtain ⟨b, hb⟩ := V.exists_basis_formsOfTypeOfLevel_orthonormal μ e K
  exact ⟨b, hb, V.partialKernel_convIndicator_eq_sum b hb he hB h_decay hK⟩

/-! ### The trace -/

/-- The Petersson product of a form of type `e` and level `K` with an average over `K`. -/
private theorem petersson_smoothAverage {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    [CompactSpace K] (v : V.formsOfTypeOfLevel μ e K) (F : V.BoundedAutomorphicFunction) :
    petersson (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) v.val
        (smoothAverage (V.boundedAutomorphicRepresentation.comp K.subtype)
          (hasUnitProOrder_of_algebra ℚ) F) =
      petersson (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) v.val F := by
  have : (prodHaar E s μ).IsMulRightInvariant :=
    V.rationalPoints.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure
  have : Countable V.rationalPoints := V.rationalPoints.countable_of_discreteTopology
  have : MeasurableMul₂ (adelicUnitaryGroup E s) := ContinuousMul.measurableMul₂
  have := V.hasOrbitCutoff_count
  simp only [← peterssonForm_apply]
  refine map_smoothAverage_of_forall_apply_eq _ _ (V.peterssonForm _ v.val) fun k ↦ ?_
  -- `k` fixes `v` and preserves the Petersson product
  have hv : V.boundedAutomorphicRepresentation k.val v.val = v.val := by
    ext g
    simpa using ((mem_formsOfTypeOfLevel_iff _ _).1 v.property).2 k k.property g
  have h := peterssonForm_boundedAutomorphicRepresentation (μ := prodHaar E s μ) k.val v.val F
  rw [hv] at h
  simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype] using h

variable [FiniteDimensional ℂ (V.formsOfTypeOfLevel μ e K)]

/-- **The kernel is integrable on the diagonal.** Let `e` be an idempotent kernel with
`|e(z)| ‖z‖ ^ B` bounded, where `B > 4 n²`, let `K` be a compact open subgroup of `G_f`, let
`Γ_V \ G(s)` have finite volume and let the space of forms of type `e` and level `K` have finite
dimension. For an element `a` of the group algebra of `G_f`, the function
`x ↦ ∑ γ, e((x⁻¹ γ x)_∞) (a ⋆ 1_K)((x⁻¹ γ x)_f)` is integrable over `Γ_V \ G(s)`. -/
theorem integrable_partialKernel_convIndicator_self (he : IsIdempotentKernel e μ)
    (hB : 4 * Fintype.card ι ^ 2 < B) (h_decay : ∃ C : ℝ, ∀ z, ‖e z‖ * size z ^ B ≤ C)
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))
    (a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) :
    Integrable (fun x ↦ V.partialKernel e (convIndicator ℂ K hK a).val Set.univ x x)
      (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) := by
  obtain ⟨b, -, h_kernel⟩ := V.exists_basis_partialKernel_convIndicator_eq_sum he hB h_decay hK
  simp only [h_kernel, mul_comm _ (conj _)]
  exact (integrable_finsetSum _ fun i _ ↦ V.integrable_conj_mul _ (b i).val
    (V.boundedAutomorphicRepresentation.asAlgebraHom a (b i).val)).const_mul _

/-- **The trace on forms as an integral of the kernel.** Let `e` be an idempotent kernel with
`|e(z)| ‖z‖ ^ B` bounded, where `B > 4 n²`, let `K` be a compact open subgroup of `G_f`, let
`Γ_V \ G(s)` have finite volume and let the space of forms of type `e` and level `K` have finite
dimension. For an element `a` of the group algebra of `G_f`, `vol(K)` times the trace of
`e_K ∘ π(a)` on this space is the integral over `Γ_V \ G(s)` of
`x ↦ ∑ γ, e((x⁻¹ γ x)_∞) (a ⋆ 1_K)((x⁻¹ γ x)_f)`. -/
theorem measureReal_mul_trace_levelOperator_eq_integral_partialKernel
    (he : IsIdempotentKernel e μ)
    (hB : 4 * Fintype.card ι ^ 2 < B) (h_decay : ∃ C : ℝ, ∀ z, ‖e z‖ * size z ^ B ≤ C)
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))
    (a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) :
    (finiteAdelicUnitaryGroup.haar E ι).real K *
        LinearMap.trace ℂ (V.formsOfTypeOfLevel μ e K)
          (V.levelOperator (K := K.toSubgroup) hK μ e a) =
      ∫ x, V.partialKernel e (convIndicator ℂ K hK a).val Set.univ x x
        ∂V.rationalPoints.cutoffMeasure (prodHaar E s μ) := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hK
  set ν := V.rationalPoints.cutoffMeasure (prodHaar E s μ)
  obtain ⟨b, hb, h_kernel⟩ := V.exists_basis_partialKernel_convIndicator_eq_sum he hB h_decay hK
  let Tb (i) := V.boundedAutomorphicRepresentation.asAlgebraHom a (b i).val
  let T := V.levelOperator (K := K.toSubgroup) hK μ e a
  have h_trace : LinearMap.trace ℂ (V.formsOfTypeOfLevel μ e K) T =
      ∑ i, V.peterssonForm ν (b i).val (T (b i)).val := by
    simp only [LinearMap.trace_eq_matrix_trace ℂ b T, Matrix.trace, Matrix.diag_apply,
      LinearMap.toMatrix_apply, V.repr_apply_eq_peterssonForm b hb, ν]
  simp only [h_kernel, mul_comm _ (conj _)]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ V.integrable_conj_mul ν (b i).val (Tb i),
    h_trace]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [peterssonForm_apply, coe_levelOperator_apply,
    V.petersson_smoothAverage (K := K.toSubgroup), petersson_def]

/-- **The trace of an action that preserves the level.** Let `e` be an idempotent kernel with
`|e(z)| ‖z‖ ^ B` bounded, where `B > 4 n²`, let `K` be a compact open subgroup of `G_f`, let
`Γ_V \ G(s)` have finite volume and let the space of forms of type `e` and level `K` have finite
dimension. If `T` is an endomorphism of this space that acts as an element `a` of the group algebra
of `G_f`, then `vol(K)` times the trace of `T` is the integral over `Γ_V \ G(s)` of
`x ↦ ∑ γ, e((x⁻¹ γ x)_∞) (a ⋆ 1_K)((x⁻¹ γ x)_f)`. -/
theorem measureReal_mul_trace_eq_integral_partialKernel (he : IsIdempotentKernel e μ)
    (hB : 4 * Fintype.card ι ^ 2 < B) (h_decay : ∃ C : ℝ, ∀ z, ‖e z‖ * size z ^ B ≤ C)
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))
    {a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)}
    {T : Module.End ℂ (V.formsOfTypeOfLevel μ e K)}
    (hT : ∀ F, (T F).val = V.boundedAutomorphicRepresentation.asAlgebraHom a F.val) :
    (finiteAdelicUnitaryGroup.haar E ι).real K *
        LinearMap.trace ℂ (V.formsOfTypeOfLevel μ e K) T =
      ∫ x, V.partialKernel e (convIndicator ℂ K hK a).val Set.univ x x
        ∂V.rationalPoints.cutoffMeasure (prodHaar E s μ) := by
  have h : T = V.levelOperator (K := K.toSubgroup) hK μ e a := by
    ext F : 2
    rw [V.coe_levelOperator_apply_of_mem (K := K.toSubgroup) hK μ e (hT F ▸
      (V.mem_boundedAutomorphicFunctionsOfLevel_iff _ _).2
        ((mem_formsOfTypeOfLevel_iff _ _).1 (T F).property).2), hT]
  rw [h, V.measureReal_mul_trace_levelOperator_eq_integral_partialKernel he hB h_decay hK a]

end TauCeti.FramedHermitianSpace
