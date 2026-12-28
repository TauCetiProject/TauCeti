/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.AlternatingForm
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Signature
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler

/-!
# Hermitian two-form decomposition on oriented four-manifolds

For a Riemannian metric and a compatible almost complex structure, the self-dual two-forms
split orthogonally into the fundamental form and the forms that are anti-invariant under
pullback by the almost complex structure. Its invariant two-forms split into the fundamental
form and the anti-self-dual forms. The latter are the primitive real forms of type `(1,1)`.

## References

* T. Drăghici, T.-J. Li and W. Zhang, *Symplectic forms and cohomology decomposition of
  almost complex 4-manifolds*, arXiv:0812.3680v1, §2, equations (6)–(10) and Lemma 2.5.
-/

public section

noncomputable section

open scoped Manifold RealInnerProductSpace
open Bundle Module exteriorPower

namespace TauCeti.SmoothAlmostComplexStructure

section TwoVector

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fact (Module.finrank ℝ V = 4)]
  {j : AlmostComplexStructure V} {o : Orientation ℝ V (Fin 4)}
  {e : OrthonormalBasis (Fin 4) ℝ V}
  (h₀ : j (e 0) = e 1) (h₂ : j (e 2) = e 3) (he : e.toBasis.orientation = o)
  (hkl : 2 + 2 = Module.finrank ℝ V)

include h₀ h₂ he in
private theorem lieMap_sq_eq_selfDual_formula (η : ⋀[ℝ]^2 V) :
    lieMap 2 j.toLinearMap (lieMap 2 j.toLinearMap η) =
      (2 * ⟪j.kahlerForm, η⟫) • j.kahlerForm - (2 : ℝ) • (η + o.hodgeStar hkl η) := by
  let p := (2⁻¹ : ℝ) • (η + o.hodgeStar hkl η)
  let m := (2⁻¹ : ℝ) • (η - o.hodgeStar hkl η)
  have hp : o.hodgeStar hkl p = p := o.hodgeStar_smul_add_hodgeStar even_two hkl η
  have hm : o.hodgeStar hkl m = -m := o.hodgeStar_smul_sub_hodgeStar even_two hkl η
  have hpm : η = p + m := by dsimp only [p, m]; module
  have hDm := AlmostComplexStructure.lieMap_of_hodgeStar_eq_neg h₀ h₂ hkl he hm
  have hωm := AlmostComplexStructure.inner_kahlerForm_eq_zero_of_hodgeStar_eq_neg h₀ h₂ hkl he hm
  have hω : ⟪j.kahlerForm, η⟫ = ⟪j.kahlerForm, p⟫ := by
    rw [hpm, inner_add_right, hωm, add_zero]
  rw [hω, (congrArg (fun z ↦ lieMap 2 j.toLinearMap (lieMap 2 j.toLinearMap z)) hpm),
    map_add, hDm, add_zero,
    AlmostComplexStructure.lieMap_lieMap_of_hodgeStar_eq_self h₀ h₂ hkl he hp]
  rw [show (4 : ℝ) • p = (2 : ℝ) • (η + o.hodgeStar hkl η) by
    dsimp only [p]
    rw [smul_smul]
    norm_num]

omit [Fact (Module.finrank ℝ V = 4)] in
include h₀ h₂ in
private theorem antiInvariant_iff_lieMap_sq (η : ⋀[ℝ]^2 V) :
    (∀ u v, ⟪η, ιMulti ℝ 2 ![j u, j v]⟫ = -⟪η, ιMulti ℝ 2 ![u, v]⟫) ↔
      lieMap 2 j.toLinearMap (lieMap 2 j.toLinearMap η) = -(4 : ℝ) • η := by
  have hj := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
  constructor
  · intro h
    refine ext_inner_ιMulti_two fun u v ↦ ?_
    rw [AlmostComplexStructure.inner_lieMap_lieMap_ιMulti hj, real_inner_smul_left, h u v]
    ring
  · intro h u v
    have h' := AlmostComplexStructure.inner_lieMap_lieMap_ιMulti hj η u v
    rw [h, real_inner_smul_left] at h'
    linarith

include h₀ h₂ he in
private theorem antiInvariant_iff_star_eq_self_and_perp (η : ⋀[ℝ]^2 V) :
    (∀ u v, ⟪η, ιMulti ℝ 2 ![j u, j v]⟫ = -⟪η, ιMulti ℝ 2 ![u, v]⟫) ↔
      o.hodgeStar hkl η = η ∧ ⟪j.kahlerForm, η⟫ = 0 := by
  constructor
  · intro h
    have hcoord := AlmostComplexStructure.inner_ιMulti_of_antiinvariant h₀ h₂ h
    have hω : ⟪j.kahlerForm, η⟫ = 0 := by
      rw [real_inner_comm, AlmostComplexStructure.kahlerForm_eq_ιMulti_add_ιMulti h₀ h₂,
        inner_add_right, hcoord.1, hcoord.2.1, add_zero]
    have hD := (antiInvariant_iff_lieMap_sq h₀ h₂ η).1 h
    rw [lieMap_sq_eq_selfDual_formula h₀ h₂ he hkl, hω, mul_zero, zero_smul, zero_sub] at hD
    exact ⟨by linear_combination (norm := module) (-1 / 2 : ℝ) • hD, hω⟩
  · rintro ⟨hstar, hω⟩
    apply (antiInvariant_iff_lieMap_sq h₀ h₂ η).2
    rw [lieMap_sq_eq_selfDual_formula h₀ h₂ he hkl, hstar, hω]
    module

end TwoVector


open scoped ContDiff

section Fibre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {J : SmoothAlmostComplexStructure I M}

/-- The real-linear involution on two-forms given by applying the almost complex structure
in both slots. -/
def twoFormInvolution (J : SmoothAlmostComplexStructure I M) (x : M) :
    Module.End ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) where
  toFun α := α.compContinuousLinearMap (J.toEndomorphism x)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Evaluation of the two-form involution on a pair of tangent vectors. -/
@[simp]
theorem twoFormInvolution_apply_two (J : SmoothAlmostComplexStructure I M) (x : M)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (u v : TangentSpace I x) :
    J.twoFormInvolution x α ![u, v] = α ![J x u, J x v] :=
  _root_.ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two _ _ _ _

/-- The invariant two-forms are the positive eigenspace of the pullback involution. -/
def invariantTwoFormsAt (J : SmoothAlmostComplexStructure I M) (x : M) :
    Submodule ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  Module.End.eigenspace (J.twoFormInvolution x) 1

/-- The anti-invariant two-forms are the negative eigenspace of the pullback involution. -/
def antiInvariantTwoFormsAt (J : SmoothAlmostComplexStructure I M) (x : M) :
    Submodule ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  Module.End.eigenspace (J.twoFormInvolution x) (-1)

private theorem twoForm_ext {V : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    {α β : V [⋀^Fin 2]→L[ℝ] ℝ} (h : ∀ u v, α ![u, v] = β ![u, v]) : α = β := by
  refine _root_.ContinuousAlternatingMap.ext fun w ↦ ?_
  have hw : w = ![w 0, w 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hw, h]

/-- Applying the almost complex structure twice in both slots fixes a real two-form. -/
theorem twoFormInvolution_involutive (J : SmoothAlmostComplexStructure I M) (x : M) :
    Function.Involutive (J.twoFormInvolution x) := by
  intro α
  apply twoForm_ext
  intro u v
  rw [twoFormInvolution_apply_two, twoFormInvolution_apply_two, J.apply_apply, J.apply_apply]
  have h := α.toAlternatingMap.map_smul_univ (fun _ : Fin 2 ↦ (-1 : ℝ)) ![u, v]
  have hv : (fun i : Fin 2 ↦ (-1 : ℝ) • ![u, v] i) = ![-u, -v] :=
    funext fun i ↦ by fin_cases i <;> simp
  rw [hv, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  simpa using h

/-- An invariant two-form is unchanged by applying the almost complex structure in both slots. -/
theorem mem_invariantTwoFormsAt_iff {x : M} {α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} :
    α ∈ J.invariantTwoFormsAt x ↔ ∀ u v, α ![J x u, J x v] = α ![u, v] := by
  rw [invariantTwoFormsAt, Module.End.mem_eigenspace_iff, one_smul]
  exact ⟨fun h u v ↦ by rw [← twoFormInvolution_apply_two, h],
    fun h ↦ twoForm_ext fun u v ↦ (J.twoFormInvolution_apply_two x α u v).trans (h u v)⟩

/-- An anti-invariant two-form changes sign under the pullback. -/
theorem mem_antiInvariantTwoFormsAt_iff {x : M} {α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} :
    α ∈ J.antiInvariantTwoFormsAt x ↔ ∀ u v, α ![J x u, J x v] = -α ![u, v] := by
  rw [antiInvariantTwoFormsAt, Module.End.mem_eigenspace_iff, neg_one_smul]
  exact ⟨fun h u v ↦ by rw [← twoFormInvolution_apply_two, h]; rfl,
    fun h ↦ twoForm_ext fun u v ↦ (J.twoFormInvolution_apply_two x α u v).trans (h u v)⟩

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {o : Manifold.Orientation I M (Fin 4)}

namespace IsCompatibleOrientation

variable (hJo : J.IsCompatibleOrientation o)

local notation "fundamentalForm" => J.kahlerTwoForm hJo.inner_apply_apply

/-- The fundamental two-form has pointwise squared norm two. -/
theorem alternatingFormInner_kahlerTwoForm_self (x : M) :
    alternatingFormInner (TangentSpace I x) 2
      ((fundamentalForm).val x) ((fundamentalForm).val x) = 2 := by
  let _ := o.fact_finrank_tangentSpace x
  rw [alternatingFormInner_apply, J.alternatingFormEquiv_symm_kahlerTwoForm,
    AlmostComplexStructure.inner_kahlerForm_self
      (inner_almostComplexStructureAt_almostComplexStructureAt hJo.inner_apply_apply x),
    (o.fact_finrank_tangentSpace x).out]
  norm_num

/-- The fibrewise fundamental form belongs to the self-dual subspace. -/
theorem kahlerTwoForm_mem_selfDualSubspace (x : M) :
    (fundamentalForm).val x ∈ selfDualSubspace (k := 2) o x := by
  let _ := o.fact_finrank_tangentSpace x
  obtain ⟨_, he, h₀, h₂⟩ := hJo.exists_frame x
  rw [mem_selfDualSubspace_iff, formHodgeStarCLM_apply, J.kahlerTwoForm_apply,
    Orientation.formHodgeStar_alternatingFormEquiv,
    AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂ _ he]

/-- The fibrewise fundamental form is invariant under the almost complex structure. -/
theorem kahlerTwoForm_mem_invariantTwoFormsAt (x : M) :
    (fundamentalForm).val x ∈ J.invariantTwoFormsAt x := by
  apply mem_invariantTwoFormsAt_iff.mpr
  intro u v
  rw [J.kahlerTwoForm_apply_two, J.kahlerTwoForm_apply_two]
  exact hJo.inner_apply_apply x (J x u) v

/-- The anti-invariant two-forms are exactly the self-dual forms orthogonal to the fundamental
form. -/
theorem mem_antiInvariantTwoFormsAt_iff_selfDual_and_perp (x : M)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    α ∈ J.antiInvariantTwoFormsAt x ↔
      α ∈ selfDualSubspace (k := 2) o x ∧
        alternatingFormInner (TangentSpace I x) 2 ((fundamentalForm).val x) α = 0 := by
  let _ := o.fact_finrank_tangentSpace x
  obtain ⟨_, he, h₀, h₂⟩ := hJo.exists_frame x
  let η := (alternatingFormEquiv (TangentSpace I x) 2).symm α
  have hstar : α ∈ selfDualSubspace (k := 2) o x ↔
      (o.orientationAt x).hodgeStar (o.fact_finrank_tangentSpace x).out.symm η = η := by
    rw [mem_selfDualSubspace_iff, formHodgeStarCLM_apply]
    let b := alternatingFormEquiv (TangentSpace I x) 2
    have hw : b η = α := b.apply_symm_apply α
    have htransport := (o.orientationAt x).formHodgeStar_alternatingFormEquiv (l := 2)
      (o.fact_finrank_tangentSpace x).out.symm η
    change (o.orientationAt x).formHodgeStar _ (b η) = b _ at htransport
    rw [hw] at htransport
    rw [htransport]
    have h : b ((o.orientationAt x).hodgeStar (o.fact_finrank_tangentSpace x).out.symm η) =
        b η ↔ _ := b.injective.eq_iff
    simpa only [b, η, LinearEquiv.apply_symm_apply] using h
  rw [mem_antiInvariantTwoFormsAt_iff, hstar, alternatingFormInner_apply,
    J.alternatingFormEquiv_symm_kahlerTwoForm]
  simpa only [η, inner_alternatingFormEquiv_symm_ιMulti, almostComplexStructureAt_apply] using
    antiInvariant_iff_star_eq_self_and_perp h₀ h₂ he
      (o.fact_finrank_tangentSpace x).out.symm η

/-- The anti-self-dual two-forms are exactly the invariant forms orthogonal to the fundamental
form. -/
theorem mem_antiSelfDualSubspace_iff_invariant_and_perp (x : M)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    α ∈ antiSelfDualSubspace (k := 2) o x ↔
      α ∈ J.invariantTwoFormsAt x ∧
        alternatingFormInner (TangentSpace I x) 2 ((fundamentalForm).val x) α = 0 := by
  let _ := o.fact_finrank_tangentSpace x
  obtain ⟨_, he, h₀, h₂⟩ := hJo.exists_frame x
  let hkl : 2 + 2 = Module.finrank ℝ (TangentSpace I x) :=
    (o.fact_finrank_tangentSpace x).out.symm
  let η := (alternatingFormEquiv (TangentSpace I x) 2).symm α
  have hstar : α ∈ antiSelfDualSubspace (k := 2) o x ↔
      (o.orientationAt x).hodgeStar hkl η = -η := by
    rw [mem_antiSelfDualSubspace_iff, formHodgeStarCLM_apply]
    let b := alternatingFormEquiv (TangentSpace I x) 2
    have hw : b η = α := b.apply_symm_apply α
    have htransport := (o.orientationAt x).formHodgeStar_alternatingFormEquiv (l := 2)
      (o.fact_finrank_tangentSpace x).out.symm η
    change (o.orientationAt x).formHodgeStar _ (b η) = b _ at htransport
    rw [hw] at htransport
    rw [htransport]
    have h : b ((o.orientationAt x).hodgeStar hkl η) = b (-η) ↔ _ :=
      b.injective.eq_iff
    simpa only [map_neg, b, η, LinearEquiv.apply_symm_apply] using h
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
  have hinv : α ∈ J.invariantTwoFormsAt x ↔
      lieMap 2 (J.almostComplexStructureAt x).toLinearMap η = 0 := by
    rw [mem_invariantTwoFormsAt_iff,
      AlmostComplexStructure.lieMap_eq_zero_iff_forall_inner_ιMulti_apply hJ]
    simp only [η, inner_alternatingFormEquiv_symm_ιMulti, almostComplexStructureAt_apply]
  rw [hstar, hinv, alternatingFormInner_apply, J.alternatingFormEquiv_symm_kahlerTwoForm]
  constructor
  · intro h
    exact ⟨AlmostComplexStructure.lieMap_of_hodgeStar_eq_neg h₀ h₂ hkl he h,
      AlmostComplexStructure.inner_kahlerForm_eq_zero_of_hodgeStar_eq_neg h₀ h₂ hkl he h⟩
  · rintro ⟨h, hω⟩
    have heq := AlmostComplexStructure.eq_smul_kahlerForm_add_of_lieMap_eq_zero h₀ h₂ hkl he h
    rw [hω, zero_div, zero_smul, zero_add] at heq
    linear_combination (norm := module) (2 : ℝ) • heq

/-- Primitivity of a real two-form agrees with orthogonality to the fundamental form. -/
theorem mem_formPrimitive_two_iff_perp (x : M)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    α ∈ (J.almostComplexStructureAt x).formPrimitive 2 ↔
      alternatingFormInner (TangentSpace I x) 2 ((fundamentalForm).val x) α = 0 := by
  have hJ : ∀ u v : TangentSpace I x,
      ⟪J.almostComplexStructureAt x u, J.almostComplexStructureAt x v⟫ = ⟪u, v⟫ :=
    inner_almostComplexStructureAt_almostComplexStructureAt hJo.inner_apply_apply x
  rw [AlmostComplexStructure.mem_formPrimitive_add_two_iff (k := 0) hJ]
  constructor
  · intro h
    have h₀ := congrArg (fun β : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ ↦ β 0) h
    change (J.almostComplexStructureAt x).formDualLefschetz 0 α 0 = 0 at h₀
    rw [AlmostComplexStructure.formDualLefschetz_zero_apply,
      ← J.kahlerTwoForm_apply hJo.inner_apply_apply x] at h₀
    exact h₀
  · intro h
    ext u
    rw [AlmostComplexStructure.formDualLefschetz_zero_apply,
      ← J.kahlerTwoForm_apply hJo.inner_apply_apply x, h]
    rfl

include hJo in
/-- A real two-form is anti-self-dual exactly when its complexification has type `(1,1)`
and it lies in the primitive subspace. -/
theorem mem_antiSelfDualSubspace_iff_isOfType_one_one_and_mem_formPrimitive (x : M)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    α ∈ antiSelfDualSubspace (k := 2) o x ↔
      (Complex.ofRealCLM.compContinuousAlternatingMap α).IsOfType (J.toEndomorphism x) 1 1 ∧
        α ∈ (J.almostComplexStructureAt x).formPrimitive 2 := by
  rw [hJo.mem_antiSelfDualSubspace_iff_invariant_and_perp,
    hJo.mem_formPrimitive_two_iff_perp, mem_invariantTwoFormsAt_iff,
    _root_.ContinuousAlternatingMap.isOfType_one_one_iff (J.apply_apply x)]
  simp [ContinuousLinearMap.compContinuousAlternatingMap_coe]

/-- The orthogonal projection onto the fundamental form, expressed as a scalar. -/
def kahlerCoefficientAt (x : M) (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : ℝ :=
  alternatingFormInner (TangentSpace I x) 2 ((fundamentalForm).val x) α / 2

private theorem span_sup_eq_of_mem_iff (x : M)
    (P Q : Submodule ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))
    (hω : (fundamentalForm).val x ∈ P)
    (hQ : ∀ α, α ∈ Q ↔
      α ∈ P ∧ alternatingFormInner (TangentSpace I x) 2 ((fundamentalForm).val x) α = 0) :
    P = ℝ ∙ (fundamentalForm).val x ⊔ Q ∧ Disjoint (ℝ ∙ (fundamentalForm).val x) Q := by
  constructor
  · apply le_antisymm
    · intro α hα
      let c := hJo.kahlerCoefficientAt x α
      have hc : c • (fundamentalForm).val x ∈ P := P.smul_mem c hω
      have horth : alternatingFormInner (TangentSpace I x) 2 ((fundamentalForm).val x)
          (α - c • (fundamentalForm).val x) = 0 := by
        rw [map_sub, map_smul, hJo.alternatingFormInner_kahlerTwoForm_self, smul_eq_mul]
        dsimp [c, kahlerCoefficientAt]
        ring
      exact Submodule.mem_sup.mpr ⟨c • (fundamentalForm).val x,
        Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
        α - c • (fundamentalForm).val x, (hQ _).mpr ⟨P.sub_mem hα hc, horth⟩, by abel⟩
    · exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hω))
        (fun α hα ↦ ((hQ α).mp hα).1)
  · refine Submodule.disjoint_def.mpr fun α hα hαQ ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hα
    have hc := ((hQ _).mp hαQ).2
    rw [map_smul, hJo.alternatingFormInner_kahlerTwoForm_self, smul_eq_mul] at hc
    rw [show c = 0 by linarith, zero_smul]

/-- The self-dual space is the orthogonal direct sum of the fundamental form line and the
anti-invariant subspace. Orthogonality is expressed by
`mem_antiInvariantTwoFormsAt_iff_selfDual_and_perp`. -/
theorem selfDualSubspace_eq_span_sup_antiInvariant (x : M) :
    selfDualSubspace (k := 2) o x = ℝ ∙ (fundamentalForm).val x ⊔ J.antiInvariantTwoFormsAt x ∧
      Disjoint (ℝ ∙ (fundamentalForm).val x) (J.antiInvariantTwoFormsAt x) :=
  hJo.span_sup_eq_of_mem_iff x _ _ (hJo.kahlerTwoForm_mem_selfDualSubspace x)
    (hJo.mem_antiInvariantTwoFormsAt_iff_selfDual_and_perp x)

/-- The invariant space is the orthogonal direct sum of the fundamental form line and the
anti-self-dual subspace. Orthogonality is expressed by
`mem_antiSelfDualSubspace_iff_invariant_and_perp`. -/
theorem invariantTwoFormsAt_eq_span_sup_antiSelfDual (x : M) :
    J.invariantTwoFormsAt x = ℝ ∙ (fundamentalForm).val x ⊔ antiSelfDualSubspace (k := 2) o x ∧
      Disjoint (ℝ ∙ (fundamentalForm).val x) (antiSelfDualSubspace (k := 2) o x) :=
  hJo.span_sup_eq_of_mem_iff x _ _ (hJo.kahlerTwoForm_mem_invariantTwoFormsAt x)
    (hJo.mem_antiSelfDualSubspace_iff_invariant_and_perp x)


end IsCompatibleOrientation

/-- The smooth real two-forms which are anti-invariant under the almost complex structure. -/
def antiInvariantTwoForms (J : SmoothAlmostComplexStructure I M) :
    Submodule ℝ (SmoothForm I M ℝ 2) where
  carrier := {α | ∀ x, α.val x ∈ J.antiInvariantTwoFormsAt x}
  zero_mem' x := (J.antiInvariantTwoFormsAt x).zero_mem
  add_mem' ha hb x := (J.antiInvariantTwoFormsAt x).add_mem (ha x) (hb x)
  smul_mem' c _ ha x := (J.antiInvariantTwoFormsAt x).smul_mem c (ha x)

namespace IsCompatibleOrientation

variable (hJo : J.IsCompatibleOrientation o)

local notation "fundamentalForm" => J.kahlerTwoForm hJo.inner_apply_apply

/-- The smooth anti-invariant forms are self-dual and pointwise perpendicular to the
fundamental form, and conversely. -/
theorem mem_antiInvariantTwoForms_iff {α : SmoothForm I M ℝ 2} :
    α ∈ J.antiInvariantTwoForms ↔ α ∈ SmoothForm.selfDualForms (k := 2) o ∧
      ∀ x, alternatingFormInner (TangentSpace I x) 2 ((fundamentalForm).val x) (α.val x) = 0 := by
  change (∀ x, α.val x ∈ J.antiInvariantTwoFormsAt x) ↔ _
  simp only [hJo.mem_antiInvariantTwoFormsAt_iff_selfDual_and_perp, forall_and]
  rw [← RoughForm.mem_selfDualForms_iff_forall_mem_selfDualSubspace,
    SmoothForm.coe_mem_selfDualForms_iff]

/-- The anti-self-dual smooth two-forms are precisely the primitive real `(1,1)` forms.
Primitivity in degree two is pointwise orthogonality to the fundamental form. -/
theorem mem_antiSelfDualForms_iff_isOfType_one_one_and_primitive {α : SmoothForm I M ℝ 2} :
    α ∈ SmoothForm.antiSelfDualForms (k := 2) o ↔
      (α.mapCoeff Complex.ofRealCLM).IsOfType J 1 1 ∧
      ∀ x, alternatingFormInner (TangentSpace I x) 2 ((fundamentalForm).val x) (α.val x) = 0 := by
  rw [← SmoothForm.coe_mem_antiSelfDualForms_iff,
    RoughForm.mem_antiSelfDualForms_iff_forall_mem_antiSelfDualSubspace,
    SmoothForm.isOfType_mapCoeff_ofRealCLM_one_one_iff]
  simp only [hJo.mem_antiSelfDualSubspace_iff_invariant_and_perp, forall_and,
    mem_invariantTwoFormsAt_iff]

include hJo in
/-- The anti-self-dual smooth forms have complexified type `(1,1)` and belong pointwise to
the native primitive subspace. -/
theorem mem_antiSelfDualForms_iff_isOfType_one_one_and_mem_formPrimitive
    {α : SmoothForm I M ℝ 2} :
    α ∈ SmoothForm.antiSelfDualForms (k := 2) o ↔
      (α.mapCoeff Complex.ofRealCLM).IsOfType J 1 1 ∧
      ∀ x, α.val x ∈ (J.almostComplexStructureAt x).formPrimitive 2 := by
  simp only [hJo.mem_formPrimitive_two_iff_perp,
    hJo.mem_antiSelfDualForms_iff_isOfType_one_one_and_primitive]

/-- The pointwise coefficient of the fundamental form is a smooth function. -/
def kahlerCoefficient (α : SmoothForm I M ℝ 2) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ ((2⁻¹ : ℝ) • SmoothForm.innerZeroForm (l := 2) o fundamentalForm α).val x 0,
    SmoothForm.contMDiff_apply_zero _⟩

/-- The smooth fundamental form coefficient is the pointwise pairing divided by two. -/
@[simp]
theorem kahlerCoefficient_apply (α : SmoothForm I M ℝ 2) (x : M) :
    hJo.kahlerCoefficient α x = hJo.kahlerCoefficientAt x (α.val x) := by
  change (2⁻¹ : ℝ) * (SmoothForm.innerZeroForm (l := 2) o fundamentalForm α).val x 0 = _
  rw [SmoothForm.innerZeroForm_apply, kahlerCoefficientAt]
  ring

/-- Subtracting the fundamental form component from the self-dual projection gives the
anti-invariant summand. -/
theorem selfDualPart_sub_kahlerProjection_mem_antiInvariant (α : SmoothForm I M ℝ 2) :
    SmoothForm.selfDualPart o α - SmoothForm.funSMulₗ (hJo.kahlerCoefficient α) fundamentalForm ∈
      J.antiInvariantTwoForms := by
  have hω : (fundamentalForm : RoughForm I M ℝ 2) ∈ RoughForm.selfDualForms (k := 2) o :=
    SmoothForm.coe_mem_selfDualForms_iff.2
      (SmoothForm.mem_selfDualForms.2 hJo.hodgeStar_kahlerTwoForm)
  have hp := RoughForm.mem_selfDualForms_iff_forall_mem_selfDualSubspace.mp
    (SmoothForm.coe_mem_selfDualForms_iff.mpr
      (SmoothForm.selfDualPart_mem_selfDualForms (k := 2) o even_two α))
  change ∀ x, (SmoothForm.selfDualPart o α -
    SmoothForm.funSMulₗ (hJo.kahlerCoefficient α) fundamentalForm).val x ∈
      J.antiInvariantTwoFormsAt x
  intro x
  rw [Submodule.coe_sub, Pi.sub_apply, SmoothForm.coe_funSMulₗ]
  apply (hJo.mem_antiInvariantTwoFormsAt_iff_selfDual_and_perp x _).mpr
  refine ⟨Submodule.sub_mem _ (hp x) (Submodule.smul_mem _ _
    (hJo.kahlerTwoForm_mem_selfDualSubspace x)), ?_⟩
  rw [map_sub, map_smul, hJo.alternatingFormInner_kahlerTwoForm_self, smul_eq_mul,
    hJo.kahlerCoefficient_apply, kahlerCoefficientAt]
  rw [alternatingFormInner_comm ((fundamentalForm).val x) ((SmoothForm.selfDualPart o α).val x)]
  rw [SmoothForm.coe_selfDualPart]
  rw [RoughForm.alternatingFormInner_selfDualPart_of_mem_selfDualForms (k := 2) o _ hω,
    alternatingFormInner_comm]
  ring

/-- The smooth decomposition into the fundamental form, anti-invariant forms and
anti-self-dual forms, written with the two Hodge projections. -/
theorem eq_kahlerProjection_add_antiInvariant_add_antiSelfDual (α : SmoothForm I M ℝ 2) :
    let p := SmoothForm.funSMulₗ (hJo.kahlerCoefficient α) fundamentalForm
    α = p + (SmoothForm.selfDualPart o α - p) + SmoothForm.antiSelfDualPart o α := by
  dsimp only
  calc
    α = SmoothForm.selfDualPart o α + SmoothForm.antiSelfDualPart o α :=
      (SmoothForm.selfDualPart_add_antiSelfDualPart o α).symm
    _ = _ := by abel

/-- A self-dual smooth form is its fundamental form projection plus an anti-invariant form. -/
theorem eq_kahlerProjection_add_antiInvariant_of_mem_selfDualForms {α : SmoothForm I M ℝ 2}
    (hα : α ∈ SmoothForm.selfDualForms (k := 2) o) :
    let p := SmoothForm.funSMulₗ (hJo.kahlerCoefficient α) fundamentalForm
    α = p + (α - p) ∧ α - p ∈ J.antiInvariantTwoForms := by
  dsimp only
  refine ⟨by abel, ?_⟩
  simpa only [SmoothForm.selfDualPart_eq_self_of_mem_selfDualForms (k := 2) o hα] using
    hJo.selfDualPart_sub_kahlerProjection_mem_antiInvariant α

/-- On invariant smooth forms the self-dual summand is just the fundamental form projection. -/
theorem eq_kahlerProjection_add_antiSelfDual_of_isOfType_one_one {α : SmoothForm I M ℝ 2}
    (hα : (α.mapCoeff Complex.ofRealCLM).IsOfType J 1 1) :
    α = SmoothForm.funSMulₗ (hJo.kahlerCoefficient α) fundamentalForm +
      SmoothForm.antiSelfDualPart o α := by
  let p := SmoothForm.funSMulₗ (hJo.kahlerCoefficient α) fundamentalForm
  have hp : α - p ∈ SmoothForm.antiSelfDualForms (k := 2) o := by
    rw [← SmoothForm.coe_mem_antiSelfDualForms_iff,
      RoughForm.mem_antiSelfDualForms_iff_forall_mem_antiSelfDualSubspace]
    intro x
    change (α - SmoothForm.funSMulₗ (hJo.kahlerCoefficient α) fundamentalForm).val x ∈
      antiSelfDualSubspace (k := 2) o x
    rw [Submodule.coe_sub, Pi.sub_apply, SmoothForm.coe_funSMulₗ]
    apply (hJo.mem_antiSelfDualSubspace_iff_invariant_and_perp x _).mpr
    refine ⟨Submodule.sub_mem _
      (mem_invariantTwoFormsAt_iff.mpr
        (SmoothForm.isOfType_mapCoeff_ofRealCLM_one_one_iff.mp hα x))
      (Submodule.smul_mem _ _ (hJo.kahlerTwoForm_mem_invariantTwoFormsAt x)), ?_⟩
    rw [map_sub, map_smul, hJo.alternatingFormInner_kahlerTwoForm_self, smul_eq_mul,
      hJo.kahlerCoefficient_apply, kahlerCoefficientAt]
    ring
  have hsd : p ∈ SmoothForm.selfDualForms (k := 2) o := by
    rw [← SmoothForm.coe_mem_selfDualForms_iff,
      RoughForm.mem_selfDualForms_iff_forall_mem_selfDualSubspace]
    intro x
    change (SmoothForm.funSMulₗ (hJo.kahlerCoefficient α) fundamentalForm).val x ∈
      selfDualSubspace (k := 2) o x
    rw [SmoothForm.coe_funSMulₗ]
    exact Submodule.smul_mem _ _ (hJo.kahlerTwoForm_mem_selfDualSubspace x)
  have h := SmoothForm.antiSelfDualPart_eq_self_of_mem_antiSelfDualForms (k := 2) o hp
  rw [map_sub,
    SmoothForm.antiSelfDualPart_eq_zero_of_mem_selfDualForms (k := 2) o hsd, sub_zero] at h
  change α = p + SmoothForm.antiSelfDualPart o α
  rw [h]
  abel

section Compact

variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- Closed anti-invariant two-forms are exactly the self-dual harmonic two-forms pointwise
orthogonal to the fundamental form. -/
theorem mem_closed_antiInvariantTwoForms_iff {α : SmoothForm I M ℝ 2} :
    α ∈ closedForms I M 2 ⊓ J.antiInvariantTwoForms ↔
      α ∈ harmonicForms o (k := 2) (l := 2) rfl ∧ α ∈ SmoothForm.selfDualForms (k := 2) o ∧
        ∀ x, alternatingFormInner (TangentSpace I x) 2 ((fundamentalForm).val x) (α.val x) = 0 := by
  rw [Submodule.mem_inf, hJo.mem_antiInvariantTwoForms_iff,
    mem_closedForms_iff_mextDerivₗ_eq_zero]
  constructor
  · rintro ⟨hc, hsd, hp⟩
    exact ⟨(mem_harmonicForms_iff_mextDeriv_eq_zero_of_mem_selfDualForms (k := 1) o hsd).2 hc,
      hsd, hp⟩
  · rintro ⟨hh, hsd, hp⟩
    exact ⟨(mem_harmonicForms_iff_mextDeriv_eq_zero_of_mem_selfDualForms (k := 1) o hsd).1 hh,
      hsd, hp⟩

/-- The natural de Rham class of a closed anti-invariant two-form. -/
def _root_.TauCeti.SmoothAlmostComplexStructure.antiInvariantClass
    (J : SmoothAlmostComplexStructure I M) :
    (closedForms I M 2 ⊓ J.antiInvariantTwoForms : Submodule ℝ (SmoothForm I M ℝ 2)) →ₗ[ℝ]
      deRhamCohomology I M 2 :=
  deRhamCohomology.mk I 2 ∘ₗ Submodule.inclusion inf_le_left

include hJo in
/-- The de Rham class map on closed anti-invariant forms is injective. -/
theorem antiInvariantClass_injective : Function.Injective J.antiInvariantClass := by
  let incl : (closedForms I M 2 ⊓ J.antiInvariantTwoForms :
      Submodule ℝ (SmoothForm I M ℝ 2)) →ₗ[ℝ] harmonicForms o (k := 2) (l := 2) rfl :=
    Submodule.inclusion fun _ h ↦ (hJo.mem_closed_antiInvariantTwoForms_iff.mp h).1
  intro a b hab
  have h : harmonicForms.toDeRhamCohomology o _ (incl a) =
      harmonicForms.toDeRhamCohomology o _ (incl b) := by
    rw [harmonicForms.toDeRhamCohomology_apply, harmonicForms.toDeRhamCohomology_apply]
    exact hab
  apply Subtype.ext
  have he := harmonicForms.toDeRhamCohomology_injective o (k := 2) (l := 2) rfl h
  exact congrArg (fun β : harmonicForms o (k := 2) (l := 2) rfl ↦ β.val) he

include hJo in
/-- The range of the anti-invariant class map lies in the native self-dual cohomology subspace. -/
theorem range_antiInvariantClass_le_selfDualClasses :
    LinearMap.range J.antiInvariantClass ≤ deRhamCohomology.selfDualClasses o := by
  rintro _ ⟨α, rfl⟩
  exact deRhamCohomology.mem_selfDualClasses.mpr
    ⟨⟨α.val, (Submodule.mem_inf.mp α.property).1⟩,
      (hJo.mem_closed_antiInvariantTwoForms_iff.mp α.property).2.1, rfl⟩

/-- A closed fundamental form is harmonic. -/
theorem kahlerTwoForm_mem_harmonicForms (hω : fundamentalForm ∈ closedForms I M 2) :
    fundamentalForm ∈ harmonicForms o (k := 2) (l := 2) rfl :=
  (mem_harmonicForms_iff_mextDeriv_eq_zero_of_mem_selfDualForms (k := 1) o
    (SmoothForm.mem_selfDualForms.2 hJo.hodgeStar_kahlerTwoForm)).2
    ((mem_closedForms_iff_mextDerivₗ_eq_zero I fundamentalForm).mp hω)

/-- On a nonempty manifold the closed fundamental form makes a nonzero de Rham class. -/
theorem kahlerTwoForm_class_ne_zero [Nonempty M] (hω : fundamentalForm ∈ closedForms I M 2) :
    deRhamCohomology.mk I 2 ⟨fundamentalForm, hω⟩ ≠ 0 := by
  intro h
  let ωh : harmonicForms o (k := 2) (l := 2) rfl :=
    ⟨fundamentalForm, hJo.kahlerTwoForm_mem_harmonicForms hω⟩
  have h₀ : harmonicForms.toDeRhamCohomology o (k := 2) (l := 2) rfl ωh = 0 := by
    rw [harmonicForms.toDeRhamCohomology_apply]
    exact h
  rw [← map_zero (harmonicForms.toDeRhamCohomology o (k := 2) (l := 2) rfl)] at h₀
  have hform : fundamentalForm = 0 := congrArg Subtype.val
    (harmonicForms.toDeRhamCohomology_injective o (k := 2) (l := 2) rfl h₀)
  let x : M := Classical.choice inferInstance
  have hx := hJo.alternatingFormInner_kahlerTwoForm_self x
  rw [hform] at hx
  simp at hx

/-- The cohomology class of the closed fundamental form pairs trivially with all closed
anti-invariant classes for the de Rham intersection form. -/
theorem intersectionForm_antiInvariantClass_kahlerTwoForm (hω : fundamentalForm ∈ closedForms I M 2)
    (α : (closedForms I M 2 ⊓ J.antiInvariantTwoForms :
      Submodule ℝ (SmoothForm I M ℝ 2))) :
    deRhamCohomology.intersectionForm o (J.antiInvariantClass α)
      (deRhamCohomology.mk I 2 ⟨fundamentalForm, hω⟩) = 0 := by
  have ⟨_, hsd, hp⟩ := hJo.mem_closed_antiInvariantTwoForms_iff.mp α.property
  change deRhamCohomology.intersectionForm o
    (deRhamCohomology.mk I 2 ⟨α.val, (Submodule.mem_inf.mp α.property).1⟩)
    (deRhamCohomology.mk I 2 ⟨fundamentalForm, hω⟩) = 0
  rw [deRhamCohomology.intersectionForm_mk_eq_integralTopForm_inner_selfDualPart (k := 2) o
    ⟨α.val, (Submodule.mem_inf.mp α.property).1⟩ (γ := ⟨fundamentalForm, hω⟩)
    (SmoothForm.mem_selfDualForms.2 hJo.hodgeStar_kahlerTwoForm),
    SmoothForm.selfDualPart_eq_self_of_mem_selfDualForms (k := 2) o hsd]
  have hzero : (fun x ↦
      alternatingFormInner (TangentSpace I x) 2 (α.val.val x) ((fundamentalForm).val x) •
      riemannianVolumeForm o x) = 0 := by
    funext x
    rw [alternatingFormInner_comm, hp x, zero_smul]
    rfl
  rw [hzero, integralTopForm_zero]

end Compact

end IsCompatibleOrientation

end Fibre

section PositiveIndex

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M}
  {o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 4)}
  (hJo : J.IsCompatibleOrientation o)

local notation "fundamentalForm" => J.kahlerTwoForm hJo.inner_apply_apply

/-- Adding the line of a closed fundamental form to the closed anti-invariant classes raises
their dimension by one inside the positive cohomology subspace. -/
theorem IsCompatibleOrientation.finrank_closed_antiInvariantTwoForms_add_one_le_sigPos
    (hω : fundamentalForm ∈ closedForms 𝓘(ℝ, CoordinateSpace n) M 2) :
    Module.finrank ℝ (closedForms 𝓘(ℝ, CoordinateSpace n) M 2 ⊓ J.antiInvariantTwoForms :
      Submodule ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 2)) + 1 ≤
        sigPos (deRhamCohomology.intersectionForm (k := 2) o).toQuadraticMap := by
  let c := deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) 2 ⟨fundamentalForm, hω⟩
  let U := LinearMap.range J.antiInvariantClass
  have hU : U ≤ deRhamCohomology.selfDualClasses o :=
    hJo.range_antiInvariantClass_le_selfDualClasses
  have hc : c ∈ deRhamCohomology.selfDualClasses o :=
    deRhamCohomology.mem_selfDualClasses.mpr
      ⟨⟨fundamentalForm, hω⟩, SmoothForm.mem_selfDualForms.2 hJo.hodgeStar_kahlerTwoForm, rfl⟩
  have hcn : c ∉ U := by
    rintro ⟨α, hα⟩
    have hpos : 0 < deRhamCohomology.intersectionForm o c c :=
      deRhamCohomology.intersectionForm_self_pos_of_mem_selfDualClasses o hc
        (hJo.kahlerTwoForm_class_ne_zero hω)
    have hz := hJo.intersectionForm_antiInvariantClass_kahlerTwoForm hω α
    change deRhamCohomology.intersectionForm o (J.antiInvariantClass α) c = 0 at hz
    rw [hα] at hz
    exact hpos.ne' hz
  let := finiteDimensional_deRhamCohomology o (k := 2) (l := 2) rfl
  have hle : U ⊔ ℝ ∙ c ≤ deRhamCohomology.selfDualClasses o :=
    sup_le hU (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc))
  have hl := Submodule.finrank_mono hle
  rw [Submodule.finrank_sup_span_singleton hcn] at hl
  change Module.finrank ℝ (LinearMap.range J.antiInvariantClass) + 1 ≤ _ at hl
  rw [LinearMap.finrank_range_of_inj hJo.antiInvariantClass_injective] at hl
  rw [deRhamCohomology.sigPos_intersectionForm (k := 1) o even_two,
    ← deRhamCohomology.finrank_selfDualClasses (k := 1) o]
  exact hl

end PositiveIndex

end TauCeti.SmoothAlmostComplexStructure
