/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
public import TauCeti.RepresentationTheory.Automorphic.CuspForm
public import TauCeti.RepresentationTheory.Automorphic.KFinite
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.Basic
import TauCeti.RepresentationTheory.Automorphic.ConvolutionIdentity

/-!
# Automorphic forms are the `K`-finite smooth automorphic forms

Let `G` be a real reductive group with maximal compact subgroup `K`, let `D` be the group of finite
adelic points, `Γ` a subgroup of `G × D` and `H` a height on `G × D`. An automorphic form is assumed
to have moderate growth, with no condition on its derivatives. This file proves that all its
derivatives nevertheless satisfy the same growth estimate, with the same exponent
(`TauCeti.adelicSmoothFunctions.mem_uniformGrowth_of_isBigO`). The reason is Harish-Chandra's
theorem that such a function is a convolution `f = f * α` with a test function `α` on `G`, whose
derivatives are the convolutions of `f` with derivatives of `α`.

Hence the automorphic forms are exactly the `K`-finite vectors in the space of smooth automorphic
forms (`TauCeti.adelicSmoothFunctions.kFiniteEquiv`), on which the whole group `G × D` acts by right
translation.

## Main definitions

* `TauCeti.adelicSmoothFunctions.kFiniteEquiv`: the linear equivalence between the `K`-finite
  vectors of the representation of `G × D` on the smooth automorphic forms and the automorphic
  forms. It does not change the underlying function.

## Main results

* `TauCeti.adelicSmoothFunctions.mem_uniformGrowth_of_isBigO`: a function which is finite under `K`
  and the centre of the enveloping algebra and is `O(H ^ N)` has all derivatives `O(H ^ N)`.
* `TauCeti.adelicSmoothFunctions.isAutomorphicForm_iff_isGFinite`: a smooth automorphic form is an
  automorphic form for a subgroup `K` of `G` exactly if it is `K`-finite.
* `TauCeti.adelicSmoothFunctions.gFiniteSubmodule_smoothAutomorphicFormsSubrepresentation`: for any
  subgroup `K` of `G`, the `K`-finite vectors in the smooth automorphic forms are the automorphic
  forms.
* `TauCeti.adelicSmoothFunctions.isAutomorphicForm_iff_mem_smoothAutomorphicForms_and_isGFinite`:
  the automorphic forms are the `K`-finite smooth automorphic forms.
* `TauCeti.adelicSmoothFunctions.IsAutomorphicForm.representation`: the enveloping algebra preserves
  automorphic forms.
* `TauCeti.adelicSmoothFunctions.IsAutomorphicForm.lie`,
  `TauCeti.adelicSmoothFunctions.lie_mem_cuspForms`: the Lie algebra preserves automorphic forms and
  cusp forms.
* `TauCeti.adelicSmoothFunctions.automorphicForms_eq_smoothAutomorphicForms`: if `K` is finite,
  the two notions agree.

## References

* Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966), §8.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§1.6 and 4.3.
* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.7.1, p. 23.
-/

public section

noncomputable section

open Asymptotics MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

open TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {H : GroupHeight (G × D)} {Γ : Subgroup (G × D)} {f : adelicSmoothFunctions I G D}

/-- A smooth automorphic form is an automorphic form for the subgroup `K` if and only if it is
`K`-finite. Here `K` may be any subgroup of `G`. -/
theorem isAutomorphicForm_iff_isGFinite [CompleteSpace E] {K : Subgroup G}
    (hf : f ∈ smoothAutomorphicForms I H Γ) :
    IsAutomorphicForm Γ K H f ↔ Representation.IsGFinite ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp K.subtype)) f :=
  ⟨fun h ↦ h.compactFinite, fun h ↦ ⟨smoothAutomorphicForms_le_leftInvariant hf, h,
    (mem_smoothAutomorphicForms.1 hf).2,
    hasModerateGrowth_of_mem_smoothAutomorphicForms H.one_le hf⟩⟩

variable (H Γ) in
/-- The `K`-finite vectors of the representation on the smooth automorphic forms, as a subspace of
its carrier, are the automorphic forms. Here `K` may be any subgroup of `G`. -/
theorem gFiniteSubmodule_smoothAutomorphicFormsSubrepresentation [CompleteSpace E]
    (K : Subgroup G) :
    Representation.gFiniteSubmodule
      ((smoothAutomorphicFormsSubrepresentation I H Γ).toRepresentation.comp
        ((MonoidHom.inl G D).comp K.subtype)) =
      (automorphicForms I Γ K H.one_le).comap
        (smoothAutomorphicFormsSubrepresentation I H Γ).toSubmodule.subtype := by
  ext f
  -- the representation on the restricted subrepresentation is the restricted representation, by
  -- `Subrepresentation.toRepresentation_res`
  have hK : Representation.IsGFinite ((smoothAutomorphicFormsSubrepresentation I H Γ)
      |>.toRepresentation.comp ((MonoidHom.inl G D).comp K.subtype)) f ↔ _ :=
    ((smoothAutomorphicFormsSubrepresentation I H Γ).res
      ((MonoidHom.inl G D).comp K.subtype)).isGFinite_toRepresentation_iff f
  have hf := mem_smoothAutomorphicFormsSubrepresentation.1 f.property
  rw [Representation.mem_gFiniteSubmodule, hK, Submodule.mem_comap, mem_automorphicForms,
    Submodule.subtype_apply, isAutomorphicForm_iff_isGFinite hf]

variable [FiniteDimensional ℝ E] (C : Lie.ReductiveCartanDatum I G)

section Growth

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The growth estimate of a function finite under `K` and the centre holds for all its
derivatives**, with the same exponent. Here `N` is any real number, and `f` need not be invariant
under a discrete subgroup. -/
theorem mem_uniformGrowth_of_isBigO {N : ℝ}
    (hfK : Representation.IsGFinite ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) f)
    (hfZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f)
    (hf : f.val =O[⊤] fun x ↦ H x ^ N) : f ∈ uniformGrowth I H N := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := Manifold.locallyCompact_of_finiteDimensional (M := G) I
  borelize G
  refine (mem_uniformGrowth_iff_exists_norm_le H.nonneg).2 fun u ↦ ?_
  obtain ⟨β, hβ⟩ := exists_lieTestFunction_forall_representation_eq_integral_of_isCenterFinite C
    Measure.haar hfK hfZ u
  obtain ⟨A, hA, hfA⟩ := hf.exists_nonneg
  replace hfA x : ‖f.val x‖ ≤ A * H x ^ N := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (H.nonneg x) N)] using
      isBigOWith_top.1 hfA x
  obtain ⟨B, m, -, hmul⟩ := H.exists_mul_rpow_le N
  have hint : Integrable (fun y ↦ ‖β y‖ * H (y, 1) ^ m) (Measure.haar (G := G)) :=
    (by fun_prop : Continuous fun y ↦ ‖β y‖ * H (y, 1) ^ m).integrable_of_hasCompactSupport
      β.hasCompactSupport.norm.mul_right
  refine ⟨A * B * ∫ y, ‖β y‖ * H (y, 1) ^ m ∂Measure.haar, fun ⟨x, t⟩ ↦ ?_⟩
  rw [hβ, mul_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul _) (.of_forall fun y ↦ ?_)
  calc ‖β y * f.val (x * y, t)‖ ≤ ‖β y‖ * (A * (B * (H (x, t) ^ N * H (y, 1) ^ m))) := by
        rw [norm_mul]
        gcongr
        exact (hfA _).trans (mul_le_mul_of_nonneg_left (by simpa using hmul (x, t) (y, 1)) hA)
    _ = A * B * H (x, t) ^ N * (‖β y‖ * H (y, 1) ^ m) := by ring

/-- **The automorphic forms are the `K`-finite smooth automorphic forms.** In particular all
derivatives of an automorphic form are bounded by multiples of one power of the height. -/
theorem isAutomorphicForm_iff_mem_smoothAutomorphicForms_and_isGFinite :
    IsAutomorphicForm Γ C.fixedSubgroup H f ↔ f ∈ smoothAutomorphicForms I H Γ ∧
      Representation.IsGFinite ((rightTranslate I G D).comp
        ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) f := by
  refine ⟨fun hf ↦ ⟨mem_smoothAutomorphicForms.2 ⟨?_, hf.centerFinite⟩, hf.compactFinite⟩,
    fun ⟨hf, hfK⟩ ↦ (isAutomorphicForm_iff_isGFinite hf).2 hfK⟩
  obtain ⟨N, -, hN⟩ := hf.growth.isBigO
  exact (mem_uniformModerateGrowth H.one_le).2
    ⟨hf.left, N, mem_uniformGrowth_of_isBigO C hf.compactFinite hf.centerFinite hN⟩

/-- Every automorphic form is a smooth automorphic form. -/
theorem automorphicForms_le_smoothAutomorphicForms :
    automorphicForms I Γ C.fixedSubgroup H.one_le ≤ smoothAutomorphicForms I H Γ :=
  fun _ hf ↦ ((isAutomorphicForm_iff_mem_smoothAutomorphicForms_and_isGFinite C).1
    (mem_automorphicForms.1 hf)).1

/-- If the maximal compact subgroup is finite, every smooth automorphic form is an automorphic
form. This is the case for `GL₁` over `ℚ`, where it is `{±1}`. -/
theorem automorphicForms_eq_smoothAutomorphicForms [Finite C.fixedSubgroup] :
    automorphicForms I Γ C.fixedSubgroup H.one_le = smoothAutomorphicForms I H Γ :=
  (automorphicForms_le_smoothAutomorphicForms C).antisymm fun _ hf ↦ mem_automorphicForms.2 <|
    (isAutomorphicForm_iff_mem_smoothAutomorphicForms_and_isGFinite C).2
      ⟨hf, (Representation.isGFinite_iff _ _).2 (.span_of_finite ℂ (Set.finite_range _))⟩

end Growth

section Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The Lie algebra preserves automorphic forms.** The moderate growth of the derivatives, which
is not part of the definition of an automorphic form, is Harish-Chandra's theorem. -/
theorem IsAutomorphicForm.lie (hf : IsAutomorphicForm Γ C.fixedSubgroup H f)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) : IsAutomorphicForm Γ C.fixedSubgroup H ⁅X, f⁆ := by
  rw [isAutomorphicForm_iff_mem_smoothAutomorphicForms_and_isGFinite C] at hf ⊢
  refine ⟨mem_smoothAutomorphicFormsLieSubmodule.1 (LieSubmodule.lie_mem _
    (mem_smoothAutomorphicFormsLieSubmodule.2 hf.1)), ?_⟩
  have h := (kFiniteFunctions I D C.fixedSubgroup.subtype).lie_mem (x := X)
    (mem_kFiniteFunctions.2 hf.2)
  exact mem_kFiniteFunctions.1 h

section EnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The enveloping algebra preserves automorphic forms** on a real reductive group. -/
theorem IsAutomorphicForm.representation (hf : IsAutomorphicForm Γ C.fixedSubgroup H f)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    IsAutomorphicForm Γ C.fixedSubgroup H
      (UniversalEnvelopingAlgebra.representation ℂ _ (adelicSmoothFunctions I G D) u f) := by
  rw [isAutomorphicForm_iff_mem_smoothAutomorphicForms_and_isGFinite C] at hf ⊢
  refine ⟨representation_mem_smoothAutomorphicForms hf.1 u, ?_⟩
  rw [← mem_kFiniteFunctions] at hf ⊢
  have h := map_representation ℂ _ _ _ (kFiniteFunctions I D C.fixedSubgroup.subtype).incl u
    ⟨f, hf.2⟩
  rw [LieSubmodule.incl_apply, LieSubmodule.incl_apply] at h
  exact h ▸ Subtype.property _

end EnvelopingAlgebra

omit [ContinuousConstSMul (ConjAct D) D] in
/-- **The Lie algebra preserves cusp forms.** -/
theorem lie_mem_cuspForms [IsTopologicalGroup G] [IsTopologicalGroup D]
    {ι : Type*} {N : ι → Subgroup (G × D)}
    [∀ i, LocallyCompactSpace (N i)] [∀ i, SecondCountableTopology (N i)] [∀ i, T2Space (N i)]
    [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]
    (hf : f ∈ cuspForms I Γ C.fixedSubgroup N H.one_le) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    ⁅X, f⁆ ∈ cuspForms I Γ C.fixedSubgroup N H.one_le := by
  have hfa := (mem_cuspForms.1 hf).1
  have hX := hfa.lie C X
  rw [lie_eq_derivedAction] at hX ⊢
  exact (coe_mem_cuspForms_iff (f := ⟨_, derivedAction_mem_leftInvariant hfa.left X⟩)).2
    ⟨hX, derivedAction_mem_cuspidalFunctions
      ((coe_mem_cuspForms_iff (f := ⟨f, hfa.left⟩)).1 hf).2 X⟩

end Lie

variable (H Γ) in
/-- **The automorphic forms are the `K`-finite vectors of the smooth automorphic forms**, for the
action of `K` by right translation. The equivalence does not change the underlying function on
`G × D` (`coe_kFiniteEquiv`). -/
def kFiniteEquiv :
    Representation.gFiniteSubmodule
      ((smoothAutomorphicFormsSubrepresentation I H Γ).toRepresentation.comp
        ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) ≃ₗ[ℂ]
      automorphicForms I Γ C.fixedSubgroup H.one_le :=
  (LinearEquiv.ofEq _ _
    (gFiniteSubmodule_smoothAutomorphicFormsSubrepresentation H Γ C.fixedSubgroup)).trans
    (Submodule.comapSubtypeEquivOfLe <| (automorphicForms_le_smoothAutomorphicForms C).trans_eq
      (smoothAutomorphicFormsSubrepresentation_toSubmodule H).symm)

@[simp]
theorem coe_kFiniteEquiv (f) :
    (kFiniteEquiv H Γ C f : adelicSmoothFunctions I G D) = f.val.val :=
  (rfl)

@[simp]
theorem coe_kFiniteEquiv_symm (f : automorphicForms I Γ C.fixedSubgroup H.one_le) :
    (((kFiniteEquiv H Γ C).symm f).val.val : adelicSmoothFunctions I G D) = f :=
  (rfl)

end TauCeti.adelicSmoothFunctions
