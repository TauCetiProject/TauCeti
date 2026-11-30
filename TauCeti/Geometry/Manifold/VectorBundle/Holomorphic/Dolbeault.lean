/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.LocalFrame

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

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

open SmoothAlmostComplexStructure

/-- The Dolbeault derivative of a holomorphic family of operators applied to a differentiable
function is that family applied to the Dolbeault derivative of the function. -/
private theorem dbarFunction_clm_apply_of_holomorphic {A : M → F →L[ℂ] F}
    {f : M → F} {x : M} (hA : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) A x)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (ofComplexManifold E M).dbarFunction (fun y ↦ A y (f y)) x v =
      A x ((ofComplexManifold E M).dbarFunction f x v) := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ
  let B : M → F →L[ℝ] F := R ∘ A
  have hAr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℂ] F) A x := by
    simpa only [modelWithCornersSelf_restrictScalars] using hA.restrictScalars ℝ
  have hB : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] F) B x :=
    R.mdifferentiableAt.comp x hAr
  have hAc : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) (fun y ↦ A y (f x)) x :=
    hA.clm_apply mdifferentiableAt_const
  have hBc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (fun y ↦ B y (f x)) x :=
    hB.clm_apply mdifferentiableAt_const
  have hzero := (dbarFunction_ofComplexManifold_eq_zero_iff hBc).2 hAc
  have hsplit (w : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ A y (f y)) x w =
        mvfderiv 𝓘(ℝ, E) (fun y ↦ B y (f x)) x w + A x (mvfderiv 𝓘(ℝ, E) f x w) := by
    change mvfderiv 𝓘(ℝ, E) (fun y ↦ B y (f y)) x w = _
    rw [mvfderiv_clm_apply hB hf, mvfderiv_clm_apply_const hB]
    rfl
  calc
    _ = (ofComplexManifold E M).dbarFunction (fun y ↦ B y (f x)) x v +
          A x ((ofComplexManifold E M).dbarFunction f x v) := by
      have hR (a : ℝ) (u : F) : A x (a • u) = a • A x u := (B x).map_smul a u
      have hC (a : ℂ) (u : F) : A x (a • u) = a • A x u := (A x).map_smul a u
      simp only [dbarFunction_apply, hsplit, smul_add, map_add, hR, hC]
      abel
    _ = _ := by rw [hzero, zero_apply, zero_add]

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

omit [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℂ F V] in
/-- On the trivial holomorphic bundle, the native Dolbeault operator is `dbarFunction`. -/
@[simp]
theorem bundleDolbeault_trivial (f : M → F) (x : M) :
    bundleDolbeault (E := E) (F := F) (V := Bundle.Trivial M F) f x =
      (ofComplexManifold E M).dbarFunction f x := by
  change ((Bundle.Trivial.trivialization M F).symmL ℝ x).comp
      ((ofComplexManifold E M).dbarFunction f x) = _
  rw [Bundle.Trivial.symmL_trivialization, ContinuousLinearMap.id_comp]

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
  let A : M → F →L[ℂ] F := fun y ↦ e.coordChangeL ℂ e' y
  let f : M → F := fun y ↦ (e ⟨y, σ y⟩).2
  let f' : M → F := fun y ↦ (e' ⟨y, σ y⟩).2
  have hA : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) A x :=
    (contMDiffAt_coordChangeL (IB := 𝓘(ℂ, E)) (n := ∞) hx hx').mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x :=
    (e.mdifferentiableAt_section_iff 𝓘(ℝ, E) σ hx).1 hσ
  have hread : f' =ᶠ[𝓝 x] fun y ↦ A y (f y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx, e'.open_baseSet.mem_nhds hx'] with y hy hy'
    exact (e.coordChangeL_apply_snd ℂ e' hy hy').symm
  change (ofComplexManifold E M).dbarFunction f' x v = A x
    ((ofComplexManifold E M).dbarFunction f x v)
  rw [show (ofComplexManifold E M).dbarFunction f' x v =
      (ofComplexManifold E M).dbarFunction (fun y ↦ A y (f y)) x v by
    simp only [dbarFunction_apply, hread.mvfderiv_eq (I := 𝓘(ℝ, E))]]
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
  ext v
  change e₀.symmL ℝ x ((ofComplexManifold E M).dbarFunction (fun y ↦ (e₀ ⟨y, σ y⟩).2) x v) =
    e.symmL ℝ x ((ofComplexManifold E M).dbarFunction (fun y ↦ (e ⟨y, σ y⟩).2) x v)
  rw [dbarFunction_trivialization_eq hx hx₀ hσ v, e.coordChangeL_apply (R := ℂ) e₀ ⟨hx, hx₀⟩,
    e₀.symmL_apply hx₀, e₀.symm_apply_apply_mk hx₀, e.symmL_apply hx]


/-- Reading the native Dolbeault operator in a holomorphic bundle chart gives the
Cauchy–Riemann derivative of the section's coefficient function. -/
theorem continuousLinearMapAt_bundleDolbeault {e : Trivialization F (π F V)}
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
    rw [← continuousLinearMapAt_bundleDolbeault hx hσ, h, ContinuousLinearMap.comp_zero]
  · intro h
    rw [bundleDolbeault_eq_symmL_comp_dbarFunction hx hσ, h, ContinuousLinearMap.comp_zero]

private theorem symmL_real_complex_smul (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] {x : M} (hx : x ∈ e.baseSet) (a : ℂ) (v : F) :
    e.symmL ℝ x (a • v) = a • e.symmL ℝ x v := by
  simp only [e.symmL_apply (R := ℝ) hx, ← e.symmL_apply (R := ℂ) hx, map_smul]

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)]

section LocalFrame

variable {ι : Type*} [Fintype ι] {e : Trivialization F (π F V)} [MemTrivializationAtlas e]
  {x : M} {σ : Π x, V x}

private theorem frameCauchyRiemannOperator_eq_symmL_comp_dbarFunction
    (b : Module.Basis ι ℝ F) (hx : x ∈ e.baseSet)
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    Manifold.frameCauchyRiemannOperator (ofComplexManifold E M) b e σ x =
      (e.symmL ℝ x).comp
        ((ofComplexManifold E M).dbarFunction (fun y ↦ (e ⟨y, σ y⟩).2) x) := by
  let f : M → F := fun y ↦ (e ⟨y, σ y⟩).2
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x :=
    (e.mdifferentiableAt_section_iff 𝓘(ℝ, E) σ hx).1 hσ
  have hcoeff (i : ι) : (fun y ↦ e.localFrameCoeff 𝓘(ℝ, E) b i y (σ y)) =ᶠ[𝓝 x]
      fun y ↦ b.coord i (f y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [e.localFrameCoeff_eq_coeff hy, Module.Basis.coord_apply]
  rw [Manifold.frameCauchyRiemannOperator_apply,
    Manifold.frameCovariantDerivative_eq_symmL_comp b hf.hasMFDerivAt hcoeff hx]
  ext v
  simp only [zeroOnePart_apply, ContinuousLinearMap.comp_apply, dbarFunction_apply,
    map_smul, map_add, symmL_real_complex_smul e hx]
  simp only [mvfderiv_apply_eq_mfderiv_apply, f]
  rfl

private theorem bundleDolbeault_eq_frameCauchyRiemannOperator
    (b : Module.Basis ι ℝ F) (hx : x ∈ e.baseSet)
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    bundleDolbeault (E := E) (F := F) σ x =
      Manifold.frameCauchyRiemannOperator (ofComplexManifold E M) b e σ x :=
  (bundleDolbeault_eq_symmL_comp_dbarFunction hx hσ).trans
    (frameCauchyRiemannOperator_eq_symmL_comp_dbarFunction b hx hσ).symm

end LocalFrame

variable [FiniteDimensional ℝ F]

/-- The native Dolbeault operator satisfies the real Cauchy–Riemann axioms. -/
theorem isRealCauchyRiemannOperator_bundleDolbeault :
    IsRealCauchyRiemannOperator F (ofComplexManifold E M) (bundleDolbeault (F := F) (V := V)) where
  isZeroOneForm σ x := by
    let e := trivializationAt F V x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
    rw [isZeroOneForm_iff]
    intro v
    simp only [bundleDolbeault, ContinuousLinearMap.comp_apply, dbarFunction_apply_almostComplex,
      map_neg]
    exact congrArg Neg.neg (symmL_real_complex_smul (trivializationAt F V x) hx _ _)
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
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  let f : M → F := fun y ↦ (e ⟨y, σ y⟩).2
  let g : M → F := fun y ↦ (e ⟨y, (Complex.I • σ) y⟩).2
  have hread : g =ᶠ[𝓝 x] Complex.I • f := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    change (e ⟨y, Complex.I • σ y⟩).2 = Complex.I • (e ⟨y, σ y⟩).2
    simp only [← e.continuousLinearMapAt_apply_of_mem (R := ℂ) hy, map_smul]
  have hd : (ofComplexManifold E M).dbarFunction g x =
      (ofComplexManifold E M).dbarFunction (Complex.I • f) x := by
    simp only [dbarFunction_eq_zeroOnePart, hread.mvfderiv_eq (I := 𝓘(ℝ, E))]
  ext v
  change e.symmL ℝ x ((ofComplexManifold E M).dbarFunction g x v) =
    Complex.I • e.symmL ℝ x ((ofComplexManifold E M).dbarFunction f x v)
  rw [hd, dbarFunction_const_smul, smul_apply, symmL_real_complex_smul e hx]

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
