/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The Dolbeault operator of a holomorphic vector bundle

In a holomorphic trivialization the Dolbeault operator differentiates the coefficient
function by `SmoothAlmostComplexStructure.dbarFunction`. Holomorphic transitions
intertwine these derivatives, giving an operator with values in the native bundle
of fibre-valued forms. It satisfies the real Cauchy–Riemann axioms and is complex linear.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Section 2.2.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, Appendix C.1.
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### The frame operator of a complex bundle in a trivialization -/

section FrameDbar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {j : SmoothAlmostComplexStructure I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℂ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)]

local instance instVectorBundleRealFrameDbar : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle 1 F V I] {ι : Type*} [Fintype ι]
  {e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)} [MemTrivializationAtlas e]
  {x : M} {σ : Π x : M, V x}

/-- At a point of the base set where the section is differentiable, the flat frame operator of a
complex bundle is the Cauchy–Riemann derivative of the section's coefficient function in the
trivialization, returned to the fibre. -/
theorem Manifold.frameCauchyRiemannOperator_eq_symmL_comp_dbarFunction (b : Module.Basis ι ℝ F)
    (hx : x ∈ e.baseSet) (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) x) :
    Manifold.frameCauchyRiemannOperator j b e σ x =
      (e.symmL ℝ x).comp (j.dbarFunction (fun y ↦ (e ⟨y, σ y⟩).2) x) := by
  let f : M → F := fun y ↦ (e ⟨y, σ y⟩).2
  have hf : MDifferentiableAt I 𝓘(ℝ, F) f x := (e.mdifferentiableAt_section_iff I σ hx).1 hσ
  have hcoeff (i : ι) : (fun y ↦ e.localFrameCoeff I b i y (σ y)) =ᶠ[𝓝 x]
      fun y ↦ b.coord i (f y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [e.localFrameCoeff_eq_coeff hy, Module.Basis.coord_apply]
  rw [Manifold.frameCauchyRiemannOperator_apply,
    Manifold.frameCovariantDerivative_eq_symmL_comp b hf.hasMFDerivAt hcoeff hx]
  ext v
  let d : TangentSpace I x →L[ℝ] F := mfderiv I 𝓘(ℝ, F) f x
  have hd (w : TangentSpace I x) : mvfderiv I f x w = d w :=
    mvfderiv_apply_eq_mfderiv_apply f x w
  calc
    _ = (2⁻¹ : ℝ) • (e.symmL ℝ x (d v) + Complex.I • e.symmL ℝ x (d (j x v))) :=
      j.zeroOnePart_apply ((e.symmL ℝ x).comp d) v
    _ = e.symmL ℝ x (j.dbarFunction f x v) := by
      rw [j.dbarFunction_apply f x v, hd, hd, map_smul, map_add,
        e.symmL_smul_of_tower ℝ ℂ]
    _ = _ := ContinuousLinearMap.comp_apply _ _ _ |>.symm

end FrameDbar

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

open SmoothAlmostComplexStructure

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℂ F V]

local instance instVectorBundleRealHolomorphicDolbeault : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

/-- The Dolbeault operator of a holomorphic bundle, defined by its preferred holomorphic
trivialization at each point. On differentiable sections the value agrees with the coordinatewise
Dolbeault derivative in every holomorphic bundle chart at that point. -/
def bundleDolbeault (σ : Π x : M, V x) (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x :=
  let e := trivializationAt F V x
  (e.symmL ℝ x).comp
    ((ofComplexManifold E M).dbarFunction (fun y ↦ (e ⟨y, σ y⟩).2) x)

/-- Read the native Dolbeault derivative in the preferred trivialization at the point. -/
theorem bundleDolbeault_def (σ : Π x : M, V x) (x : M) :
    bundleDolbeault (E := E) (F := F) σ x = ((trivializationAt F V x).symmL ℝ x).comp
      ((ofComplexManifold E M).dbarFunction (fun y ↦ (trivializationAt F V x ⟨y, σ y⟩).2) x) := by
  rw [bundleDolbeault]

omit [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℂ F V] in
/-- On the trivial holomorphic bundle, the native Dolbeault operator is `dbarFunction`. -/
@[simp]
theorem bundleDolbeault_trivial (f : M → F) (x : M) :
    bundleDolbeault (E := E) (F := F) (V := Bundle.Trivial M F) f x =
      (ofComplexManifold E M).dbarFunction f x := by
  have hframe := Bundle.Trivial.eq_trivialization M F (trivializationAt F (Trivial M F) x)
  have hread : (fun y ↦ (trivializationAt F (Trivial M F) x ⟨y, f y⟩).2) = f := by
    rw [hframe]
    simp only [Bundle.Trivial.trivialization_apply]
  have hinv : (trivializationAt F (Trivial M F) x).symmL ℝ x = ContinuousLinearMap.id ℝ F :=
    Bundle.Trivial.symmL_trivialization ℝ M F x
  rw [bundleDolbeault_def, hinv, hread, ContinuousLinearMap.id_comp]

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

local instance : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) :=
  ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
    (inferInstance : ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E))

private theorem dbarFunction_trivialization_eq {e e' : Trivialization F (π F V)}
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    {x : M} (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) {σ : Π x, V x}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (ofComplexManifold E M).dbarFunction (fun y ↦ (e' ⟨y, σ y⟩).2) x v =
      e.coordChangeL ℂ e' x
        ((ofComplexManifold E M).dbarFunction (fun y ↦ (e ⟨y, σ y⟩).2) x v) := by
  have hA : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F)
      (fun y ↦ (e.coordChangeL ℂ e' y : F →L[ℂ] F)) x :=
    (contMDiffAt_coordChangeL (IB := 𝓘(ℂ, E)) (n := ∞) hx hx').mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (fun y ↦ (e ⟨y, σ y⟩).2) x :=
    (e.mdifferentiableAt_section_iff 𝓘(ℝ, E) σ hx).1 hσ
  have hread : (fun y ↦ (e' ⟨y, σ y⟩).2) =ᶠ[𝓝 x]
      fun y ↦ e.coordChangeL ℂ e' y (e ⟨y, σ y⟩).2 := by
    filter_upwards [e.open_baseSet.mem_nhds hx, e'.open_baseSet.mem_nhds hx'] with y hy hy'
    exact (e.coordChangeL_apply_snd ℂ e' hy hy').symm
  rw [dbarFunction_apply, hread.mvfderiv_eq (I := 𝓘(ℝ, E)), ← dbarFunction_apply]
  exact dbarFunction_clm_apply_of_holomorphic hA hf v

/-- In every holomorphic bundle chart, the native Dolbeault operator is the coefficientwise
Cauchy–Riemann derivative carried back by the inverse fibre trivialization. -/
theorem bundleDolbeault_eq_symmL_comp_dbarFunction {e : Trivialization F (π F V)}
    [MemTrivializationAtlas e] {x : M} (hx : x ∈ e.baseSet) {σ : Π x, V x}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    bundleDolbeault (E := E) (F := F) σ x = (e.symmL ℝ x).comp
      ((ofComplexManifold E M).dbarFunction (fun y ↦ (e ⟨y, σ y⟩).2) x) := by
  let e₀ := trivializationAt F V x
  have hx₀ : x ∈ e₀.baseSet := mem_baseSet_trivializationAt F V x
  rw [bundleDolbeault_def]
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  rw [dbarFunction_trivialization_eq hx hx₀ hσ v]
  rw [← e₀.restrictScalars_symmL ℝ ℂ, ← e.restrictScalars_symmL ℝ ℂ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  exact e₀.symmL_coordChangeL ℂ e ⟨hx, hx₀⟩ _

/-- Reading the native Dolbeault operator in a holomorphic bundle chart gives the
Cauchy–Riemann derivative of the section's coefficient function. -/
theorem continuousLinearMapAt_comp_bundleDolbeault {e : Trivialization F (π F V)}
    [MemTrivializationAtlas e] {x : M} (hx : x ∈ e.baseSet) {σ : Π x, V x}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    (e.continuousLinearMapAt ℝ x).comp (bundleDolbeault (F := F) (E := E) σ x) =
      (ofComplexManifold E M).dbarFunction (fun y ↦ (e ⟨y, σ y⟩).2) x := by
  rw [bundleDolbeault_eq_symmL_comp_dbarFunction hx hσ]
  ext v
  exact e.continuousLinearMapAt_symmL hx _

/-- A real differentiable section is holomorphic at a point exactly when its Dolbeault
derivative vanishes there. -/
theorem bundleDolbeault_eq_zero_iff {σ : Π x, V x} {x : M}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    bundleDolbeault (E := E) (F := F) σ x = 0 ↔
      MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) (T% σ) x := by
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have hf := (e.mdifferentiableAt_section_iff 𝓘(ℝ, E) σ hx).1 hσ
  rw [e.mdifferentiableAt_section_iff 𝓘(ℂ, E) σ hx,
    ← dbarFunction_ofComplexManifold_eq_zero_iff hf]
  constructor
  · intro h
    rw [← continuousLinearMapAt_comp_bundleDolbeault hx hσ, h, ContinuousLinearMap.comp_zero]
  · intro h
    rw [bundleDolbeault_eq_symmL_comp_dbarFunction hx hσ, h, ContinuousLinearMap.comp_zero]

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)]

section LocalFrame

variable {ι : Type*} [Fintype ι] {e : Trivialization F (π F V)} [MemTrivializationAtlas e]
  {x : M} {σ : Π x, V x}

/-- At a point of the trivialization domain where the section is real differentiable, the native
Dolbeault operator agrees with the real Cauchy–Riemann operator of the frame. -/
theorem bundleDolbeault_eq_frameCauchyRiemannOperator
    (b : Module.Basis ι ℝ F) (hx : x ∈ e.baseSet)
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    bundleDolbeault (E := E) (F := F) σ x =
      Manifold.frameCauchyRiemannOperator (ofComplexManifold E M) b e σ x :=
  (bundleDolbeault_eq_symmL_comp_dbarFunction hx hσ).trans
    (Manifold.frameCauchyRiemannOperator_eq_symmL_comp_dbarFunction b hx hσ).symm

end LocalFrame

variable [FiniteDimensional ℝ F]

/-- The native Dolbeault operator satisfies the real Cauchy–Riemann axioms. -/
theorem isRealCauchyRiemannOperator_bundleDolbeault :
    IsRealCauchyRiemannOperator F (ofComplexManifold E M) (bundleDolbeault (F := F) (V := V)) where
  isZeroOneForm σ x := by
    rw [isZeroOneForm_iff]
    intro v
    simp only [bundleDolbeault_def, ContinuousLinearMap.comp_apply,
      dbarFunction_apply_almostComplex, map_neg]
    exact congrArg Neg.neg ((trivializationAt F V x).symmL_smul_of_tower ℝ ℂ x _ _)
  add {σ τ x} hσ hτ := by
    let b := Module.Basis.ofVectorSpace ℝ F
    let e := trivializationAt F V x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
    rw [bundleDolbeault_eq_frameCauchyRiemannOperator b hx (mdifferentiableAt_add_section hσ hτ),
      bundleDolbeault_eq_frameCauchyRiemannOperator b hx hσ,
      bundleDolbeault_eq_frameCauchyRiemannOperator b hx hτ]
    exact Manifold.frameCauchyRiemannOperator_add b hx hσ hτ
  leibniz {σ g x} hσ hg := by
    let b := Module.Basis.ofVectorSpace ℝ F
    let e := trivializationAt F V x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
    rw [bundleDolbeault_eq_frameCauchyRiemannOperator b hx (hg.smul_section hσ),
      bundleDolbeault_eq_frameCauchyRiemannOperator b hx hσ]
    exact Manifold.frameCauchyRiemannOperator_leibniz b hx hσ hg

/-- The native Dolbeault operator is complex linear on differentiable sections. -/
theorem isComplexLinearOperator_bundleDolbeault :
    IsComplexLinearOperator F (I := 𝓘(ℝ, E)) (bundleDolbeault (F := F) (V := V)) := by
  refine isRealCauchyRiemannOperator_bundleDolbeault.isComplexLinearOperator ?_
  intro σ x _
  have hx : x ∈ (trivializationAt F V x).baseSet := mem_baseSet_trivializationAt F V x
  have hread : (fun y ↦ (trivializationAt F V x ⟨y, (Complex.I • σ) y⟩).2) =ᶠ[𝓝 x]
      Complex.I • fun y ↦ (trivializationAt F V x ⟨y, σ y⟩).2 := by
    filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds hx] with y hy
    simp only [Pi.smul_apply,
      ← (trivializationAt F V x).continuousLinearMapAt_apply_of_mem (R := ℂ) hy, map_smul]
  have hd : (ofComplexManifold E M).dbarFunction
      (fun y ↦ (trivializationAt F V x ⟨y, (Complex.I • σ) y⟩).2) x =
      Complex.I • (ofComplexManifold E M).dbarFunction
        (fun y ↦ (trivializationAt F V x ⟨y, σ y⟩).2) x := by
    rw [← dbarFunction_const_smul]
    simp only [dbarFunction_eq_zeroOnePart, hread.mvfderiv_eq (I := 𝓘(ℝ, E))]
  rw [bundleDolbeault_def, bundleDolbeault_def, hd]
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    (trivializationAt F V x).symmL_smul_of_tower ℝ ℂ]

/-- The native Dolbeault operator sends `C^(n + 1)` sections to `C^n` bundle-valued
one-forms. -/
theorem contMDiffCovariantDerivativeOn_bundleDolbeault [FiniteDimensional ℝ E] {n : ℕ∞ω}
    (hn : n + 1 ≤ ∞) :
    ContMDiffCovariantDerivativeOn F n (bundleDolbeault (F := F) (V := V) (E := E)) univ where
  contMDiff {σ} hσ := by
    rw [contMDiffOn_univ] at hσ ⊢
    refine contMDiff_of_locally_contMDiffOn fun x ↦ ?_
    let e := trivializationAt F V x
    let b := Module.Basis.ofVectorSpace ℝ F
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
    refine ⟨e.baseSet, e.open_baseSet, hx, ?_⟩
    have hflat := Manifold.contMDiffCovariantDerivativeOn_frameCovariantDerivative
      (I := 𝓘(ℝ, E)) (b := b) (e := e) hn hn
    refine ((hflat.zeroOnePart (ofComplexManifold E M) (le_self_add.trans hn)).contMDiff
      hσ.contMDiffOn).congr fun y hy ↦ ?_
    have hσy := (hσ y).mdifferentiableAt (by positivity)
    exact congrArg (TotalSpace.mk' (E →L[ℝ] F) y)
      ((bundleDolbeault_eq_frameCauchyRiemannOperator b hy hσy).trans
        (Manifold.frameCauchyRiemannOperator_apply b))

end TauCeti
