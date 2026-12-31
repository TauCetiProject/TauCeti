/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import TauCeti.Geometry.Symplectic.AlmostComplex.StructureVariation
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism.Basic
import TauCeti.Geometry.Symplectic.Cayley.Tangent

/-!
# Smooth families of almost complex structures with prescribed variations

Let `J` be a smooth almost complex structure on `M` and `Y₁, …, Yₖ` smooth fields of tangent
endomorphisms. The formula
`J_t = exp(½ J Y_t) J exp(-½ J Y_t)`, `Y_t = ∑ᵢ tᵢ Yᵢ`,
defines a family of almost complex structures with parameter `t ∈ ℝᵏ`, smooth in `(t, x)`
(`TauCeti.SmoothAlmostComplexStructure.expVariationFamily`). It passes through `J` at `t = 0`, it
agrees with `J` wherever all `Yᵢ` vanish, and if every `Yᵢ` anticommutes with `J` its derivative at
`t = 0` in the direction `t` is `Y_t`. So finitely many tangent vectors to the space of almost
complex structures at `J` are the partial derivatives of a smooth finite-dimensional family through
`J`. In each tangent space the construction is the tangent path of
`TauCeti.AlmostComplexStructure.tangentPath`.

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.expVariationFamily`: the family `J_t`.

## Main results

* `TauCeti.ContMDiffAlmostComplexStructureFamily.mem_tangentSpace_of_hasDerivAt`: the velocities of
  any smooth family of almost complex structures anticommute with the structure.
* `TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_freezeSmooth_expVariationFamily`:
  the formula for `J_t`.
* `TauCeti.SmoothAlmostComplexStructure.freezeSmooth_expVariationFamily_zero`: `J_0 = J`.
* `TauCeti.SmoothAlmostComplexStructure.freezeSmooth_expVariationFamily_apply_of_sum_eq_zero`:
  `J_t = J` at the points where `Y_t` vanishes.
* `TauCeti.SmoothAlmostComplexStructure.hasDerivAt_expVariationFamily`: the velocity of the family
  at `t = 0`.
* `TauCeti.SmoothTwoForm.Compatible.freezeSmooth_expVariationFamily`: if `J` is compatible with a
  two-form and the `Yᵢ` are compatible variations, every `J_t` is compatible with it.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Section 3.2.
-/

public section

noncomputable section

open Bundle NormedSpace
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The operation `(j, Y) ↦ exp(½ j Y) j exp(-½ j Y)` on the endomorphisms of a normed space. -/
private def expVariation (q : (E →L[ℝ] E) × (E →L[ℝ] E)) : E →L[ℝ] E :=
  exp ((2⁻¹ : ℝ) • (q.1 * q.2)) * q.1 * exp (-((2⁻¹ : ℝ) • (q.1 * q.2)))

private theorem contDiff_expVariation [CompleteSpace E] {n : ℕ∞ω} :
    ContDiff ℝ n (expVariation (E := E)) := by
  have hB : ContDiff ℝ n fun q : (E →L[ℝ] E) × (E →L[ℝ] E) ↦ (2⁻¹ : ℝ) • (q.1 * q.2) := by
    fun_prop
  exact (((contDiff_exp ℝ).comp hB).mul contDiff_fst).mul ((contDiff_exp ℝ).comp hB.neg)

private theorem conj_expVariation [CompleteSpace E] (L : E ≃L[ℝ] E) (a b : E →L[ℝ] E) :
    L.conjContinuousAlgEquiv (expVariation (a, b)) =
      expVariation (L.conjContinuousAlgEquiv a, L.conjContinuousAlgEquiv b) := by
  have h := map_exp L.conjContinuousAlgEquiv L.conjContinuousAlgEquiv.continuous
  simp only [expVariation, map_mul, h, map_neg, map_smul]

/-- At a complex structure `J` of `E` and an endomorphism `Y`, the operation is the time-one value
of the tangent path of `J` in the direction `Y`. -/
private theorem expVariation_eq_tangentPath [FiniteDimensional ℝ E] (J : AlmostComplexStructure E)
    (Y : E →L[ℝ] E) (s : ℝ) :
    expVariation (LinearMap.toContinuousLinearMap J.toLinearMap, s • Y) =
      LinearMap.toContinuousLinearMap (J.tangentPath Y s).toLinearMap := by
  rw [AlmostComplexStructure.toContinuousLinearMap_tangentPath, expVariation, mul_smul_comm,
    smul_comm s]

private theorem hasDerivAt_tangentPath_sum_apply [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {J : AlmostComplexStructure E} {Z : ι → E →L[ℝ] E}
    (hZ : ∀ i, (Z i : Module.End ℝ E) ∈ J.tangentSpace) (t : ι → ℝ) (v : E) :
    HasDerivAt (fun s : ℝ ↦
      LinearMap.toContinuousLinearMap (J.tangentPath (∑ i, t i • Z i) s).toLinearMap v)
      ((∑ i, t i • Z i) v) 0 := by
  have hmem : ((∑ i, t i • Z i : E →L[ℝ] E) : Module.End ℝ E) ∈ J.tangentSpace := by
    rw [ContinuousLinearMap.toLinearMap_sum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (t i) (hZ i)
  exact (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (AlmostComplexStructure.hasDerivAt_tangentPath hmem)

private theorem compatible_tangentPath_sum [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {σ₀ : SymplecticForm E} {J : AlmostComplexStructure E} (hJ : σ₀.Compatible J)
    {Z : ι → E →L[ℝ] E} (hZ : ∀ i, (Z i : Module.End ℝ E) ∈ σ₀.compatibleTangentSpace J)
    (t : ι → ℝ) : σ₀.Compatible (J.tangentPath (∑ i, t i • Z i) 1) := by
  refine hJ.tangentPath ?_ 1
  rw [ContinuousLinearMap.toLinearMap_sum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (t i) (hZ i)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **Velocities of a family of almost complex structures.** Along a curve of parameters `c`, the
derivative `Y` at `s₀` of the endomorphisms `J_{c s}` of a tangent space anticommutes with
`J_{c s₀}`. -/
theorem ContMDiffAlmostComplexStructureFamily.mem_tangentSpace_of_hasDerivAt
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    {J : ContMDiffAlmostComplexStructureFamily I M IP P ⊤} {c : ℝ → P} {s₀ : ℝ} {x : M}
    {Y : TangentSpace I x →L[ℝ] TangentSpace I x}
    (hY : ∀ v : TangentSpace I x,
      HasDerivAt (F := E) (fun s ↦ J.tangentEndomorphism (c s, x) v) (Y v) s₀) :
    (Y : Module.End ℝ (TangentSpace I x)) ∈
      ((J.freezeSmooth (c s₀)).almostComplexStructureAt x).tangentSpace := by
  -- The tangent space `TangentSpace I x` is the model space `E` by definition, so the structures
  -- `J_{c s}` at `x` form a curve of complex structures on `E`.
  let K (s : ℝ) : AlmostComplexStructure E := (J.freezeSmooth (c s)).almostComplexStructureAt x
  have hK (s : ℝ) (v : E) : K s v = J.tangentEndomorphism (c s, x) v := by
    refine ((J.freezeSmooth (c s)).almostComplexStructureAt_apply x v).trans ?_
    rw [J.freezeSmooth_toEndomorphism]
    exact J.freeze_apply (c s) x v
  have hd : HasDerivAt (fun s ↦ LinearMap.toContinuousLinearMap (K s).toLinearMap)
      (Y : E →L[ℝ] E) s₀ :=
    hasDerivAt_clm_apply.2 fun v ↦ (hY v).congr_of_eventuallyEq (.of_forall fun s ↦ hK s v)
  exact AlmostComplexStructure.mem_tangentSpace_of_hasDerivAt hd

variable {ι : Type*} [Fintype ι]

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M)
  (Y : ι → Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)

/-- The value at `(t, x)` of the exponential family, an endomorphism of the model space `E`. -/
private def expVariationFamilyAux (q : (ι → ℝ) × M) :
    TangentSpace I q.2 →L[ℝ] TangentSpace I q.2 :=
  expVariation (E := E) (J.toEndomorphism q.2, ∑ i, q.1 i • Y i q.2)

private theorem expVariationFamilyAux_smul (t : ι → ℝ) (s : ℝ) (x : M) :
    J.expVariationFamilyAux Y (s • t, x) = LinearMap.toContinuousLinearMap
      ((J.almostComplexStructureAt x).tangentPath (V := E) (∑ i, t i • Y i x) s).toLinearMap := by
  refine (congrArg expVariation (Prod.ext ?_ ?_)).trans (expVariation_eq_tangentPath _ _ s)
  · exact (J.toContinuousLinearMap_almostComplexStructureAt x).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
  exact Finset.smul_sum.symm

/-- The value at `(t, x)` of the exponential family is the time-one value of the tangent path of
the structure at `x` in the direction `∑ᵢ tᵢ Yᵢ x`, as an endomorphism of the model space `E`. -/
private theorem expVariationFamilyAux_eq_tangentPath (q : (ι → ℝ) × M) :
    J.expVariationFamilyAux Y q = LinearMap.toContinuousLinearMap
      ((J.almostComplexStructureAt q.2).tangentPath (V := E)
        (∑ i, q.1 i • Y i q.2) 1).toLinearMap := by
  rw [← J.expVariationFamilyAux_smul Y q.1 1 q.2, one_smul]

omit [FiniteDimensional ℝ E] in
private theorem contMDiffAt_sum_smul (q₀ : (ι → ℝ) × M) :
    ContMDiffAt (𝓘(ℝ, ι → ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : (ι → ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        (∑ i, q.1 i • Y i q.2)) q₀ := by
  have ht (i : ι) : ContMDiffAt (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : (ι → ℝ) × M ↦ q.1 i) q₀ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contMDiff.contMDiffAt).comp q₀
      contMDiffAt_fst
  exact ContMDiffAt.sum_sectionAlong Finset.univ
    (V := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
    (fun i (q : (ι → ℝ) × M) ↦ q.1 i • Y i q.2)
    contMDiffAt_snd fun i _ ↦ (ht i).smul_totalSpace
      ((Y i).contMDiff.contMDiffAt.comp q₀ contMDiffAt_snd)

private theorem contMDiff_expVariationFamilyAux :
    ContMDiff (𝓘(ℝ, ι → ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : (ι → ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        (J.expVariationFamilyAux Y q)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro q
  exact ContMDiffAt.comp₂_hom_bundle (g := expVariation (E := E))
    (A := fun q : (ι → ℝ) × M ↦ J.toEndomorphism q.2)
    (B := fun q : (ι → ℝ) × M ↦ ∑ i, q.1 i • Y i q.2)
    (fun _ ↦ contDiff_expVariation.contDiffAt) (fun _ L a b ↦ conj_expVariation (E := E) L a b)
    contMDiffAt_snd (J.toEndomorphism.contMDiff.contMDiffAt.comp q contMDiffAt_snd)
    (contMDiffAt_sum_smul Y q)

private theorem expVariationFamilyAux_apply_apply (q : (ι → ℝ) × M) (v : TangentSpace I q.2) :
    J.expVariationFamilyAux Y q (J.expVariationFamilyAux Y q v) = -v := by
  rw [expVariationFamilyAux_eq_tangentPath]
  exact AlmostComplexStructure.apply_apply _ _

/-- **The exponential family of almost complex structures** through `J` in the directions
`Yᵢ`: the family with parameter `t ∈ ℝ^ι` given by
`J_t = exp(½ J Y_t) J exp(-½ J Y_t)`, `Y_t = ∑ᵢ tᵢ Yᵢ`. It is smooth in `(t, x)`. When every `Yᵢ`
anticommutes with `J`, its derivative at `t = 0` in the direction `t` is `Y_t`
(`TauCeti.SmoothAlmostComplexStructure.hasDerivAt_expVariationFamily`). -/
def expVariationFamily :
    ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ι → ℝ) (ι → ℝ) ⊤ :=
  .ofContMDiff (J.expVariationFamilyAux Y) (J.contMDiff_expVariationFamilyAux Y)
    (J.expVariationFamilyAux_apply_apply Y)

private theorem tangentEndomorphism_expVariationFamily (q : (ι → ℝ) × M) :
    (J.expVariationFamily Y).tangentEndomorphism q = J.expVariationFamilyAux Y q := by
  ext v
  rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply]
  exact DFunLike.congr_fun
    (ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply _ _ _ q) v

private theorem freezeSmooth_expVariationFamily_apply (t : ι → ℝ) (x : M) (v : TangentSpace I x) :
    ((J.expVariationFamily Y).freezeSmooth t).toEndomorphism x v =
      J.expVariationFamilyAux Y (t, x) v := by
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  exact ((J.expVariationFamily Y).freeze_apply t x v).trans
    (by rw [tangentEndomorphism_expVariationFamily])

/-- **The formula for the exponential family.** At every point `x`, the structure `J_t` is
`exp(½ J Y_t) J exp(-½ J Y_t)` with `Y_t = ∑ᵢ tᵢ Yᵢ`, the time-one value of the tangent path of `J`
in the direction `Y_t` (`TauCeti.AlmostComplexStructure.toContinuousLinearMap_tangentPath`). -/
theorem almostComplexStructureAt_freezeSmooth_expVariationFamily (t : ι → ℝ) (x : M) :
    ((J.expVariationFamily Y).freezeSmooth t).almostComplexStructureAt x =
      AlmostComplexStructure.tangentPath (V := E) (J.almostComplexStructureAt x)
        (∑ i, t i • Y i x) 1 := by
  refine AlmostComplexStructure.toLinearMap_injective (LinearMap.ext fun v ↦ ?_)
  exact (almostComplexStructureAt_apply _ x v).trans
    ((J.freezeSmooth_expVariationFamily_apply Y t x v).trans
      (DFunLike.congr_fun (J.expVariationFamilyAux_eq_tangentPath Y (t, x)) v))

variable {Y} in
/-- At a point where the variation `∑ᵢ tᵢ Yᵢ` vanishes, the structure `J_t` agrees with `J`. In
particular `J_t = J` off the supports of the `Yᵢ`. -/
theorem freezeSmooth_expVariationFamily_apply_of_sum_eq_zero {t : ι → ℝ} {x : M}
    (h : ∑ i, t i • Y i x = 0) (v : TangentSpace I x) :
    ((J.expVariationFamily Y).freezeSmooth t).toEndomorphism x v = J.toEndomorphism x v := by
  -- `h` is an equation in `TangentSpace I x →L[ℝ] TangentSpace I x`, which is `E →L[ℝ] E` by
  -- definition; we read it in the model space.
  have h' : (∑ i, t i • Y i x : E →L[ℝ] E) = 0 := h
  rw [freezeSmooth_expVariationFamily_apply, expVariationFamilyAux_eq_tangentPath, h']
  exact (congrArg (fun K : AlmostComplexStructure E ↦ K.toLinearMap.toContinuousLinearMap v)
    (AlmostComplexStructure.tangentPath_zero_left _ 1)).trans
      (DFunLike.congr_fun (J.toContinuousLinearMap_almostComplexStructureAt x) v)

/-- The exponential family passes through `J` at `t = 0`. -/
@[simp]
theorem freezeSmooth_expVariationFamily_zero : (J.expVariationFamily Y).freezeSmooth 0 = J :=
  SmoothAlmostComplexStructure.ext fun x v ↦
    J.freezeSmooth_expVariationFamily_apply_of_sum_eq_zero (by simp) v

variable {J Y} in
/-- **The velocity of the exponential family.** When every `Yᵢ` anticommutes with `J`, the
derivative at `s = 0` of `s ↦ J_{s t}` is `∑ᵢ tᵢ Yᵢ`. -/
theorem hasDerivAt_expVariationFamily (hY : ∀ i x, (Y i x : Module.End ℝ (TangentSpace I x)) ∈
      (J.almostComplexStructureAt x).tangentSpace) (t : ι → ℝ) (x : M) (v : TangentSpace I x) :
    HasDerivAt (F := E) (fun s : ℝ ↦
      ((J.expVariationFamily Y).tangentEndomorphism (s • t, x) v : E))
        ((∑ i, t i • Y i x) v) 0 := by
  simp only [tangentEndomorphism_expVariationFamily, expVariationFamilyAux_smul]
  -- The tangent space at `x` is the model space `E` by definition, so this is the derivative of
  -- the tangent path in `E` at `x`.
  exact hasDerivAt_tangentPath_sum_apply (E := E) (J := J.almostComplexStructureAt x)
    (Z := fun i ↦ Y i x) (fun i ↦ hY i x) t v

end SmoothAlmostComplexStructure

variable {J : SmoothAlmostComplexStructure I M}
  {Y : ι → Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}

/-- **The exponential family of compatible variations is compatible.** If `J` is compatible with the
two-form `σ` and every `Yᵢ` takes values in the compatible tangent spaces of `J`, then all the
structures `J_t` are compatible with `σ`. -/
theorem SmoothTwoForm.Compatible.freezeSmooth_expVariationFamily {σ : SmoothTwoForm I M}
    (hσ : σ.Compatible J) (hY : ∀ i x, (Y i x : Module.End ℝ (TangentSpace I x)) ∈
      (hσ.isNondegenerate.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x))
    (t : ι → ℝ) : σ.Compatible ((J.expVariationFamily Y).freezeSmooth t) := by
  refine hσ.isNondegenerate.compatible_iff.2 fun x ↦ ?_
  rw [J.almostComplexStructureAt_freezeSmooth_expVariationFamily Y t x]
  -- The tangent space at `x` is the model space `E` by definition.
  exact compatible_tangentPath_sum (E := E) (σ₀ := hσ.isNondegenerate.symplecticFormAt x)
    (hσ.isNondegenerate.compatible_iff.1 hσ x) (Z := fun i ↦ Y i x) (fun i ↦ hY i x) t

end TauCeti
