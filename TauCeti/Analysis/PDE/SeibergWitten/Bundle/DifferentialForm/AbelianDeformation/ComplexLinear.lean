/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation.Comparison
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Rescaled
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Section
public import TauCeti.Geometry.Symplectic.Transport

/-!
# The complex-linear abelian deformation operator of a `Spinᶜ` structure

Let `M` be an almost Hermitian four-manifold with almost complex structure `j`, with the orientation
of `j`, and let `s` be a smooth `Spinᶜ` structure on `M` inducing this orientation. The abelian
deformation operator `T θ = (2 div θ♯, d⁺θ)` of `s` takes values in the sections of `ℝ ⊕ Λ⁺_s`
(`TauCeti.SpinCStructure.abelianDeformationSection`). Taubes's homotopy
`T_t`, `0 ≤ t ≤ 1` (`TauCeti.SeibergWitten.abelianDeformationHomotopy`), joins the operator `T` of
the oriented manifold, with values in pairs of forms, to an operator commuting with the complex
structures `J₁` of one-forms and `J_S` of `ℝ ⊕ Λ⁺`. This file reads the homotopy and `J_S` on the
sections of `ℝ ⊕ Λ⁺_s`, where the quadratic map of the Seiberg–Witten equations takes its values:

* the sections of `Λ⁰ T*M ⊕ Λ⁺` are those of `ℝ ⊕ Λ⁺_s`, linearly over the smooth functions
  (`TauCeti.SpinCStructure.deformationTargetEquiv`);
* `T_t : Γ(Λ¹ T*M) → Γ(ℝ ⊕ Λ⁺_s)` (`TauCeti.SpinCStructure.abelianDeformationHomotopySection`)
  starts at `T`, and `T_t - T` is `t` times an operator of order zero;
* `J_S` is a bundle map of `ℝ ⊕ Λ⁺_s`
  (`TauCeti.SpinCStructure.abelianDeformationTargetComplexStructure`), and `T₁` intertwines `J₁` and
  `J_S` (`TauCeti.SpinCStructure.isComplexLinearMap_abelianDeformationHomotopySection_one`).

## Main definitions

* `TauCeti.SpinCStructure.deformationTargetEquiv`: the identification
  `Γ(Λ⁰ T*M ⊕ Λ⁺) ≃ Γ(ℝ ⊕ Λ⁺_s)`.
* `TauCeti.SpinCStructure.abelianDeformationHomotopySection`: the homotopy `T_t` on sections.
* `TauCeti.SpinCStructure.abelianDeformationTargetComplexStructure`: the complex structure `J_S` on
  `Γ(ℝ ⊕ Λ⁺_s)`.

## Main results

* `TauCeti.SpinCStructure.abelianDeformationHomotopySection_eq_add_smul_sub`: `T_t` is affine in
  `t`.
* `TauCeti.SpinCStructure.abelianDeformationHomotopySection_sub_mem_differentialOperators_zero`:
  `T_t - T` has order zero.
* `TauCeti.SpinCStructure.isComplexLinearMap_abelianDeformationHomotopySection_one`: `T₁` is complex
  linear.
* `TauCeti.SpinCStructure.abelianDeformationHomotopySection_eq_arrowCongr`,
  `TauCeti.SpinCStructure.abelianDeformationHomotopySection_one`: `T_t` is the homotopy of the
  oriented manifold read through `TauCeti.SpinCStructure.deformationTargetEquivSection`, and `T₁` is
  the rescaled complex deformation operator of `j`.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup exteriorPower
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open TauCeti.SeibergWitten (DeformationTargetSection deformationTargetFiberEval
  deformationTargetSectionEquiv deformationTargetRescaleSection deformationHomotopySection
  deformationTargetSectionComplexStructure abelianDeformationHomotopy deformationTargetEval
  rescaledDeformationComplexStructure deformationFiberRescale)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

namespace SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_abelianDeformationComplexLinearModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

open TwoFormModel

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM)]
  (s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4)
  (hs : ContMDiff (I.prod IC) (I.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {oM : Manifold.Orientation I M (Fin (2 + 2))}

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceAbelianDeformationComplexLinear (x : M) :
    Fact (finrank ℝ (TangentSpace I x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM).symm.trans
      finrank_euclideanSpace_fin)⟩

local notation "Λ⁺" => selfDual o hQ b

/-- The smooth one-forms, as sections of `Λ¹ T*M`. -/
local notation "Γ¹" => Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ,
  fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯

/-- The smooth sections of `ℝ ⊕ Λ⁺_s`. -/
local notation "Γ(ℝ⊕Λ⁺)" => Cₛ^∞⟮I; ℝ × Λ⁺, Trivial M ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯

/-- The orientation of `T_x M` induced by `s`. -/
local notation "o[" s ", " x "]" => OrthonormalFrameLift.fiberOrientation
  (s : SpinCStructure _ _ 4) (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

/-! ### The two models of the target bundle -/

variable (o hQ b oM) in
/-- The map `(f, η) ↦ (f, η⁺)` from the sections of `Λ⁰ T*M ⊕ Λ⁺` to those of `ℝ ⊕ Λ⁺_s`. -/
private def deformationTargetToSection :
    DeformationTargetSection oM →ₗ[C^∞⟮I, M; ℝ⟯] Γ(ℝ⊕Λ⁺) where
  toFun q := (ContMDiffSection.prodLinearEquiv ℝ I ℝ Λ⁺ ∞ (Trivial M ℝ)
    (s.selfDualTwoFormBundle o hQ b)).symm
      (SmoothBundleForm.degreeZeroEquiv ((deformationTargetSectionEquiv oM).symm q).1,
        s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection
          (((deformationTargetSectionEquiv oM).symm q).2 : SmoothForm I M ℝ 2)))
  map_add' p q := by ext x : 1; simp
  map_smul' f q := by ext x : 1; simp

private theorem deformationTargetToSection_apply (q : DeformationTargetSection oM) (x : M) :
    s.deformationTargetToSection o hQ b hs oM q x =
      ((q x).1 0, s.selfDualPartForm o hQ b x (q x).2) := by
  simp [deformationTargetToSection]

variable [T2Space M] [ContMDiffFiberBundle ∞ SpinC s.P I IC]

/-- The map `(f, η) ↦ (f, η⁺)` is bijective when `s` induces the orientation of `M`: at every point
it is the identification `TauCeti.SpinCStructure.selfDualFormEquiv` of the two models of the
self-dual two-forms, and the two-form of a smooth section of `Λ⁺_s` is smooth. -/
private theorem bijective_deformationTargetToSection
    (hso : ∀ x, o[s, x] = oM.orientationAt x) :
    Function.Bijective (s.deformationTargetToSection o hQ b hs oM) := by
  refine ⟨fun p q h ↦ ContMDiffSection.ext fun x ↦ ?_, fun w ↦ ?_⟩
  · have hx := congrArg (fun σ ↦ σ x) h
    simp only [deformationTargetToSection_apply, Prod.mk.injEq] at hx
    refine Prod.ext (ContinuousAlternatingMap.ext fun v ↦ ?_)
      ((selfDualFormEquiv (hQ := hQ) (hso x)).injective ?_)
    · rw [Subsingleton.elim v 0]
      exact hx.1
    · simpa only [selfDualFormEquiv_apply] using hx.2
  · obtain ⟨β, hβ⟩ := s.exists_smoothForm_eq_selfDualTwoVector hs
      (ContMDiffSection.sndLinearMap ℝ I ℝ Λ⁺ ∞ (Trivial M ℝ) (s.selfDualTwoFormBundle o hQ b) w)
    -- At every point `β` is the self-dual two-form of the vector of `Λ⁺_s`.
    have hβ' (x : M) : β.val x = (selfDualFormEquiv (hso x)).symm (w x).2 :=
      (alternatingFormEquiv _ 2).symm.injective <| by
        rw [hβ, ContMDiffSection.sndLinearMap_apply,
          alternatingFormEquiv_symm_selfDualFormEquiv_symm]
    have hmem : β ∈ SmoothForm.selfDualForms (I := I) (M := M) oM :=
      SmoothForm.coe_mem_selfDualForms_iff.1 <|
        RoughForm.mem_selfDualForms_iff_forall_mem_selfDualSubspace.2 fun x ↦ by
          rw [hβ']
          exact Subtype.property _
    refine ⟨deformationTargetSectionEquiv oM (SmoothBundleForm.degreeZeroEquiv.symm
      (ContMDiffSection.fstLinearMap ℝ I ℝ Λ⁺ ∞ (Trivial M ℝ) (s.selfDualTwoFormBundle o hQ b) w),
        ⟨β, hmem⟩), ContMDiffSection.ext fun x ↦ ?_⟩
    rw [deformationTargetToSection_apply, SeibergWitten.deformationTargetSectionEquiv_apply]
    refine Prod.ext (by simp) ?_
    dsimp only
    rw [hβ', ← selfDualFormEquiv_apply (hso x), LinearEquiv.apply_symm_apply]

variable (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
  (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oM.orientationAt x)

variable (o hQ b) in
/-- **The two models of the target bundle of the abelian deformation operator**: when `s` induces
the orientation of `M`, the map `(f, η) ↦ (f, η⁺)` identifies the smooth sections of `Λ⁰ T*M ⊕ Λ⁺`
with those of `ℝ ⊕ Λ⁺_s`, linearly over the smooth functions. -/
def deformationTargetEquiv : DeformationTargetSection oM ≃ₗ[C^∞⟮I, M; ℝ⟯] Γ(ℝ⊕Λ⁺) :=
  .ofBijective _ (s.bijective_deformationTargetToSection hs hso)

@[simp]
theorem deformationTargetEquiv_apply (q : DeformationTargetSection oM) (x : M) :
    s.deformationTargetEquiv o hQ b hs hso q x =
      ((q x).1 0, s.selfDualPartForm o hQ b x (q x).2) :=
  s.deformationTargetToSection_apply hs q x

/-- Read in `ℝ × ⋀² T_x M`, the identification of the two models of the target bundle is the
identity. -/
theorem deformationTargetEquiv_apply_eq_deformationTargetFiberEval (q : DeformationTargetSection oM)
    (x : M) :
    ((s.deformationTargetEquiv o hQ b hs hso q x).1,
      s.selfDualTwoVector o hQ b x (s.deformationTargetEquiv o hQ b hs hso q x).2) =
      deformationTargetFiberEval oM x (q x) := by
  rw [deformationTargetEquiv_apply, ← selfDualFormEquiv_apply (hso x),
    ← alternatingFormEquiv_symm_selfDualFormEquiv_symm (hso x), LinearEquiv.symm_apply_apply,
    SeibergWitten.deformationTargetFiberEval_apply]

omit [FiniteDimensional ℝ EM] [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)] [T2Space M]
  [ContMDiffFiberBundle ∞ SpinC s.P I IC] in
/-- The value at `x` of a section of `ℝ ⊕ Λ⁺_s`, read in `ℝ × ⋀² T_x M`. -/
private def twoVectorEval (x : M) : Γ(ℝ⊕Λ⁺) →ₗ[ℝ] ℝ × ⋀[ℝ]^2 (TangentSpace I x) where
  toFun w := ((w x).1, s.selfDualTwoVector o hQ b x (w x).2)
  map_add' w w' := by simp
  map_smul' c w := by simp

omit [FiniteDimensional ℝ EM] [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)] [T2Space M]
  [ContMDiffFiberBundle ∞ SpinC s.P I IC] in
private theorem twoVectorEval_apply (x : M) (w : Γ(ℝ⊕Λ⁺)) :
    s.twoVectorEval x w = ((w x).1, s.selfDualTwoVector o hQ b x (w x).2) :=
  rfl

omit [FiniteDimensional ℝ EM] [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)] [T2Space M]
  [ContMDiffFiberBundle ∞ SpinC s.P I IC] in
/-- The evaluation commutes with multiplication by smooth functions. -/
private theorem twoVectorEval_smul (x : M) (f : C^∞⟮I, M; ℝ⟯) (w : Γ(ℝ⊕Λ⁺)) :
    s.twoVectorEval x (f • w) = f x • s.twoVectorEval x w := by
  simp [twoVectorEval_apply, ContMDiffSection.smul_apply]

omit [FiniteDimensional ℝ EM] [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)] [T2Space M]
  [ContMDiffFiberBundle ∞ SpinC s.P I IC] in
/-- Two sections of `ℝ ⊕ Λ⁺_s` are equal when their values agree in `ℝ × ⋀² T_x M`. -/
private theorem ext_of_twoVectorEval {w w' : Γ(ℝ⊕Λ⁺)}
    (h : ∀ x, s.twoVectorEval x w = s.twoVectorEval x w') : w = w' :=
  ContMDiffSection.ext fun x ↦ Prod.ext (Prod.mk.inj (h x)).1
    ((s.selfDualTwoVector o hQ b x).injective (Prod.mk.inj (h x)).2)

/-! ### The homotopy on sections -/

variable {j : SmoothAlmostComplexStructure I M} (hjo : j.IsCompatibleOrientation oM)

variable (o hQ b) in
/-- **Taubes's homotopy `T_t` on the sections of `ℝ ⊕ Λ⁺_s`**, from the abelian deformation operator
`T θ = (2 div θ♯, d⁺θ)` of `s` (`t = 0`) to an operator which is complex linear for the complex
structures of an almost complex structure `j` (`t = 1`): the homotopy
`TauCeti.SeibergWitten.abelianDeformationHomotopy` read through
`TauCeti.SpinCStructure.deformationTargetEquiv`. -/
def abelianDeformationHomotopySection (t : ℝ) : Γ¹ →ₗ[ℝ] Γ(ℝ⊕Λ⁺) :=
  (s.deformationTargetEquiv o hQ b hs hso).toLinearMap.restrictScalars ℝ ∘ₗ
    (deformationTargetRescaleSection oM).toLinearMap ∘ₗ deformationHomotopySection oM j hjo t

/-- The value of `T_t θ` at `x`, read in `ℝ × ⋀² T_x M`, is that of the homotopy
`TauCeti.SeibergWitten.abelianDeformationHomotopy` of the oriented manifold. -/
theorem abelianDeformationHomotopySection_apply_eq_deformationTargetEval (t : ℝ) (θ : Γ¹) (x : M) :
    ((s.abelianDeformationHomotopySection o hQ b hs hso hjo t θ x).1,
      s.selfDualTwoVector o hQ b x
        (s.abelianDeformationHomotopySection o hQ b hs hso hjo t θ x).2) =
      deformationTargetEval oM x
        (abelianDeformationHomotopy oM j hjo t (SmoothBundleForm.ofContMDiffSection θ)) := by
  refine (s.deformationTargetEquiv_apply_eq_deformationTargetFiberEval hs hso _ x).trans ?_
  rw [SeibergWitten.abelianDeformationHomotopy_apply,
    SeibergWitten.deformationTargetEval_deformationTargetRescale]
  simp

/-- **The homotopy on sections starts at the abelian deformation operator of `s`.** -/
@[simp]
theorem abelianDeformationHomotopySection_zero :
    s.abelianDeformationHomotopySection o hQ b hs hso hjo 0 =
      s.abelianDeformationSection o hQ b hs := by
  refine LinearMap.ext fun θ ↦ s.ext_of_twoVectorEval fun x ↦ ?_
  rw [twoVectorEval_apply, abelianDeformationHomotopySection_apply_eq_deformationTargetEval,
    SeibergWitten.abelianDeformationHomotopy_zero,
    SeibergWitten.deformationTargetEval_abelianDeformationOperator, ← hso x,
    SmoothBundleForm.coe_ofContMDiffSection, twoVectorEval_apply, abelianDeformationSection_apply,
    selfDualDerivSection_apply, selfDualPartSection_apply, selfDualTwoVector_selfDualPartForm,
    ← ofContMDiffSection_mextDerivSection, SmoothBundleForm.coe_ofContMDiffSection]

/-- **The homotopy is affine in `t`**: `T_t = T + t (T₁ - T)`. -/
theorem abelianDeformationHomotopySection_eq_add_smul_sub (t : ℝ) :
    s.abelianDeformationHomotopySection o hQ b hs hso hjo t =
      s.abelianDeformationSection o hQ b hs +
        t • (s.abelianDeformationHomotopySection o hQ b hs hso hjo 1 -
          s.abelianDeformationSection o hQ b hs) := by
  -- Read in `ℝ × ⋀² T_x M`, this is the affine formula for the homotopy of the oriented manifold.
  have hT : abelianDeformationHomotopy oM j hjo t = abelianDeformationHomotopy oM j hjo 0 +
      t • (abelianDeformationHomotopy oM j hjo 1 - abelianDeformationHomotopy oM j hjo 0) := by
    refine LinearMap.ext fun a ↦ ?_
    simp only [SeibergWitten.abelianDeformationHomotopy_eq_add_smul_sub oM j hjo t,
      SeibergWitten.abelianDeformationHomotopy_eq_add_smul_sub oM j hjo 1,
      SeibergWitten.abelianDeformationHomotopy_zero, one_smul, LinearMap.add_apply,
      LinearMap.smul_apply, add_sub_cancel_left]
  rw [← s.abelianDeformationHomotopySection_zero hs hso hjo]
  refine LinearMap.ext fun θ ↦ s.ext_of_twoVectorEval fun x ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, map_add,
    _root_.map_smul, map_sub, twoVectorEval_apply,
    abelianDeformationHomotopySection_apply_eq_deformationTargetEval, hT]

/-- **`T_t - T` has order zero**: it is the action of a bundle map. -/
theorem abelianDeformationHomotopySection_sub_mem_differentialOperators_zero (t : ℝ) :
    s.abelianDeformationHomotopySection o hQ b hs hso hjo t -
        s.abelianDeformationSection o hQ b hs ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Γ¹ Γ(ℝ⊕Λ⁺) 0 := by
  have h := comp_mem_differentialOperators (m := 0) (k := 0)
    ((s.deformationTargetEquiv o hQ b hs hso
      ).toLinearMap.restrictScalars_mem_differentialOperators_zero)
    (comp_mem_differentialOperators (m := 0) (k := 0)
      (SeibergWitten.deformationTargetRescaleSection_mem_differentialOperators_zero oM)
      (SeibergWitten.deformationHomotopySection_sub_mem_differentialOperators_zero oM j hjo t))
  rw [← s.abelianDeformationHomotopySection_zero hs hso hjo]
  simpa only [abelianDeformationHomotopySection, LinearMap.comp_sub,
    SeibergWitten.deformationHomotopySection_zero] using h

/-- `T_t` has order one. -/
theorem abelianDeformationHomotopySection_mem_differentialOperators_one (t : ℝ) :
    s.abelianDeformationHomotopySection o hQ b hs hso hjo t ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Γ¹ Γ(ℝ⊕Λ⁺) 1 :=
  sub_add_cancel (s.abelianDeformationHomotopySection o hQ b hs hso hjo t) _ ▸
    add_mem (differentialOperators_mono zero_le_one
      (s.abelianDeformationHomotopySection_sub_mem_differentialOperators_zero hs hso hjo t))
      (s.abelianDeformationSection_mem_differentialOperators_one hs)

/-! ### The complex structure of the target -/

variable (o hQ b) in
/-- **The complex structure `J_S` on the sections of `ℝ ⊕ Λ⁺_s`** of a compatible almost complex
structure `j`: at every point it is `TauCeti.SeibergWitten.rescaledDeformationComplexStructure`
(`abelianDeformationTargetComplexStructure_apply_eq_rescaledDeformationComplexStructure`), so
`J_S(f, η) = (-2 ⟨ω, η⟩, (f / 4) ω + D_j η / 2)` for the Kähler form `ω` of `j`. -/
def abelianDeformationTargetComplexStructure : AlmostComplexStructure Γ(ℝ⊕Λ⁺) :=
  (deformationTargetSectionComplexStructure oM j hjo).transport
    ((deformationTargetRescaleSection oM).trans
      ((s.deformationTargetEquiv o hQ b hs hso).restrictScalars ℝ))

/-- The value of `J_S` at a point, read in `ℝ × ⋀² T_x M`. -/
theorem abelianDeformationTargetComplexStructure_apply_eq_rescaledDeformationComplexStructure
    (w : Γ(ℝ⊕Λ⁺)) (x : M) :
    ((s.abelianDeformationTargetComplexStructure o hQ b hs hso hjo w x).1,
      s.selfDualTwoVector o hQ b x
        (s.abelianDeformationTargetComplexStructure o hQ b hs hso hjo w x).2) =
      rescaledDeformationComplexStructure (j.almostComplexStructureAt x)
        ((w x).1, s.selfDualTwoVector o hQ b x (w x).2) := by
  have hR (q : DeformationTargetSection oM) :
      deformationTargetFiberEval oM x (deformationTargetRescaleSection oM q x) =
        deformationFiberRescale (TangentSpace I x) (deformationTargetFiberEval oM x (q x)) := by
    refine Prod.ext ?_ ?_ <;> simp
  obtain ⟨q, rfl⟩ := ((deformationTargetRescaleSection oM).trans
    ((s.deformationTargetEquiv o hQ b hs hso).restrictScalars ℝ)).surjective w
  rw [abelianDeformationTargetComplexStructure, AlmostComplexStructure.transport_apply,
    LinearEquiv.symm_apply_apply]
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
  rw [deformationTargetEquiv_apply_eq_deformationTargetFiberEval,
    deformationTargetEquiv_apply_eq_deformationTargetFiberEval, hR, hR,
    SeibergWitten.rescaledDeformationComplexStructure_deformationFiberRescale]
  exact congrArg _
    (SeibergWitten.deformationTargetFiberEval_deformationTargetSectionComplexStructure_apply oM j
      hjo q x)

/-- **`J_S` has order zero**: it is the action of a bundle map of `ℝ ⊕ Λ⁺_s`. -/
theorem abelianDeformationTargetComplexStructure_mem_differentialOperators_zero :
    (s.abelianDeformationTargetComplexStructure o hQ b hs hso hjo).toLinearMap ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Γ(ℝ⊕Λ⁺) Γ(ℝ⊕Λ⁺) 0 := by
  refine mem_differentialOperators_zero_iff.2 fun f w ↦ s.ext_of_twoVectorEval fun x ↦ ?_
  have hJ (w : Γ(ℝ⊕Λ⁺)) :
      s.twoVectorEval x (s.abelianDeformationTargetComplexStructure o hQ b hs hso hjo w) =
        rescaledDeformationComplexStructure (j.almostComplexStructureAt x) (s.twoVectorEval x w) :=
    s.abelianDeformationTargetComplexStructure_apply_eq_rescaledDeformationComplexStructure hs hso
      hjo w x
  rw [twoVectorEval_smul, hJ, hJ, twoVectorEval_smul, _root_.map_smul]

/-- **The endpoint of the homotopy is complex linear**: `T₁ (J₁ θ) = J_S (T₁ θ)`. -/
theorem isComplexLinearMap_abelianDeformationHomotopySection_one :
    IsComplexLinearMap j.covectorSectionComplexStructure
      (s.abelianDeformationTargetComplexStructure o hQ b hs hso hjo)
      (s.abelianDeformationHomotopySection o hQ b hs hso hjo 1) := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 fun θ ↦ ?_
  refine s.ext_of_twoVectorEval fun x ↦ ?_
  rw [twoVectorEval_apply, abelianDeformationHomotopySection_apply_eq_deformationTargetEval,
    j.ofContMDiffSection_covectorSectionComplexStructure,
    SeibergWitten.deformationTargetEval_abelianDeformationHomotopy_one_covectorComplexStructure,
    twoVectorEval_apply,
    abelianDeformationTargetComplexStructure_apply_eq_rescaledDeformationComplexStructure,
    abelianDeformationHomotopySection_apply_eq_deformationTargetEval]

/-! ### Comparison with the operators on pairs of forms -/

/-- **The section of a pair of forms has the values of the forms**, when the vectors of `Λ⁺_s` are
read as two-vectors. -/
theorem deformationTargetTwoVector_deformationTargetEquivSection
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) oM) (x : M) :
    s.deformationTargetTwoVector o hQ b x (s.deformationTargetEquivSection o hQ b hs hso p x) =
      deformationTargetEval oM x p := by
  rw [deformationTargetEquivSection_apply, deformationTargetTwoVector_apply,
    selfDualFormsEquivSection_apply, ← selfDualFormEquiv_apply (hso x) ⟨_,
      RoughForm.mem_selfDualForms_iff_forall_mem_selfDualSubspace.1
        (SmoothForm.coe_mem_selfDualForms_iff.2 p.2.property) x⟩,
    ← alternatingFormEquiv_symm_selfDualFormEquiv_symm (hso x), LinearEquiv.symm_apply_apply,
    SeibergWitten.deformationTargetEval_apply]

/-- **The homotopy `T_t` on sections is that of the oriented manifold**, transported along the
identifications of one-forms with sections of `Λ¹ T*M` and of pairs of forms with sections of
`ℝ ⊕ Λ⁺_s`. -/
theorem abelianDeformationHomotopySection_eq_arrowCongr (t : ℝ) :
    s.abelianDeformationHomotopySection o hQ b hs hso hjo t =
      (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1).arrowCongr
        (s.deformationTargetEquivSection o hQ b hs hso)
        (abelianDeformationHomotopy oM j hjo t) := by
  refine LinearMap.ext fun θ ↦ ContMDiffSection.ext fun x ↦
    s.deformationTargetTwoVector_injective x ?_
  rw [LinearEquiv.arrowCongr_apply, deformationTargetTwoVector_deformationTargetEquivSection,
    SmoothBundleForm.toContMDiffSectionEquiv_symm_apply, deformationTargetTwoVector_apply]
  exact s.abelianDeformationHomotopySection_apply_eq_deformationTargetEval hs hso hjo t θ x

/-- **The homotopy ends at the rescaled complex deformation operator**: `T₁ = S ∘ δ_ω` for the
operator `δ_ω` of `j` (`TauCeti.SeibergWitten.complexDeformationOperator`) and the rescaling `S` of
the target (`TauCeti.SeibergWitten.deformationTargetRescale`), read on sections. -/
theorem abelianDeformationHomotopySection_one :
    s.abelianDeformationHomotopySection o hQ b hs hso hjo 1 =
      (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1).arrowCongr
        ((SeibergWitten.deformationTargetRescale oM).trans
          (s.deformationTargetEquivSection o hQ b hs hso))
        (SeibergWitten.complexDeformationOperator oM j hjo) := by
  rw [abelianDeformationHomotopySection_eq_arrowCongr, SeibergWitten.abelianDeformationHomotopy_one]
  refine LinearMap.ext fun θ ↦ ?_
  rw [LinearEquiv.arrowCongr_apply, LinearEquiv.arrowCongr_apply, LinearEquiv.trans_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

/-- **`J_S` is `J′` read through the rescaling and the identification**:
`J_S (e (S p)) = e (S (J′ p))` for the identification `e` of pairs of forms with sections of
`ℝ ⊕ Λ⁺_s`, the rescaling `S` of the target
(`TauCeti.SeibergWitten.deformationTargetRescale`) and the almost complex structure `J′`
(`TauCeti.SeibergWitten.deformationTargetComplexStructure`). -/
theorem abelianDeformationTargetComplexStructure_deformationTargetEquivSection_rescale
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) oM) :
    s.abelianDeformationTargetComplexStructure o hQ b hs hso hjo
        (s.deformationTargetEquivSection o hQ b hs hso
          (SeibergWitten.deformationTargetRescale oM p)) =
      s.deformationTargetEquivSection o hQ b hs hso (SeibergWitten.deformationTargetRescale oM
        (SeibergWitten.deformationTargetComplexStructure oM j hjo p)) := by
  refine ContMDiffSection.ext fun x ↦ s.deformationTargetTwoVector_injective x ?_
  have h := s.abelianDeformationTargetComplexStructure_apply_eq_rescaledDeformationComplexStructure
    hs hso hjo (s.deformationTargetEquivSection o hQ b hs hso
      (SeibergWitten.deformationTargetRescale oM p)) x
  rw [← deformationTargetTwoVector_apply, ← deformationTargetTwoVector_apply] at h
  rw [h, deformationTargetTwoVector_deformationTargetEquivSection,
    deformationTargetTwoVector_deformationTargetEquivSection,
    SeibergWitten.deformationTargetEval_deformationTargetRescale,
    SeibergWitten.deformationTargetEval_deformationTargetRescale,
    SeibergWitten.rescaledDeformationComplexStructure_deformationFiberRescale]
  refine congrArg _ ?_
  simp only [SeibergWitten.deformationTargetEval_apply]
  exact (SeibergWitten.deformationTargetComplexStructure_apply_eq oM j hjo p x).symm

end SpinCStructure

end TauCeti
