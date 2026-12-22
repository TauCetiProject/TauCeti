/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Genus
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Regularity
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Kernel
import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Trivial.Duality

/-!
# Index of the Cauchy–Riemann operator on complex functions

On a closed connected Riemann surface, the kernel of `∂bar` on complex functions has the real
dimension `2` of the constants, and its cokernel has the real dimension of the antiholomorphic
`(0,1)`-forms. The analytic genus equals the topological genus, so the real index is `2 - 2g = χ`.
-/

public noncomputable section

open Bundle MeasureTheory Module
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold

namespace TauCeti.RiemannSurface

open SmoothAlmostComplexStructure

section Kernel

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  [T2Space X] [ConnectedSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  (A : FiniteBundleAtlas ℂ X F (Trivial X F))

/-- The kernel of the Sobolev realization of `∂bar` on `F`-valued functions on a closed connected
Riemann surface has real dimension `finrank ℝ F`. -/
theorem finrank_ker_sobolevL_dbarFunction (hp : 1 < p) :
    finrank ℝ (((ofComplexManifold ℂ X).isRealCauchyRiemannOperator_dbarFunction.sobolevL A
      ((ofComplexManifold ℂ X).contMDiffCovariantDerivativeOn_dbarFunction le_rfl) volume p).ker) =
      finrank ℝ F := by
  let := A.compactSpace
  let j := ofComplexManifold ℂ X
  have hD := j.isRealCauchyRiemannOperator_dbarFunction (F := F)
  have hDs := j.contMDiffCovariantDerivativeOn_dbarFunction (F := F) le_rfl
  let K := (hD.sobolevL A hDs volume p).ker.comap (SobolevSection.ofContMDiffSection A volume p 1)
  let c := ContMDiffSection.trivialConst (F := F) 𝓘(ℝ, ℂ) X 1
  have hc (z : F) : c z ∈ K := by
    apply (hD.ofContMDiffSection_mem_ker_sobolevL_iff A hDs hp _).2
    intro x
    -- The scalar realization uses the operator `j.dbarFunction` on the underlying function.
    change j.dbarFunction (fun y ↦ c z y) x = 0
    simpa only [c, ContMDiffSection.trivialConst_apply] using j.dbarFunction_const z x
  let cK := c.codRestrict K hc
  have hcK : Function.Bijective cK := by
    refine ⟨fun _ _ h ↦ ContMDiffSection.trivialConst_injective
      (I := 𝓘(ℝ, ℂ)) (M := X) (n := 1) (F := F) (congrArg Subtype.val h), fun s ↦ ?_⟩
    have hs0 : ∀ x, j.dbarFunction (ContMDiffSection.trivialEquiv s.val) x = 0 := by
      simpa only [ContMDiffSection.coe_trivialEquiv] using
        (hD.ofContMDiffSection_mem_ker_sobolevL_iff A hDs hp _).1 s.property
    have hs := (ContMDiffSection.trivialEquiv s.val).contMDiff.mdifferentiable (by simp)
    obtain ⟨z, hz⟩ := exists_eq_const_of_dbarFunction_eq_zero hs hs0
    refine ⟨z, Subtype.ext (ContMDiffSection.ext fun x ↦ ?_)⟩
    -- The codomain restriction changes only the membership proof stored with `c z`.
    change c z x = s.val x
    simpa only [c, ContMDiffSection.trivialConst_apply, Function.const_apply,
      ContMDiffSection.coe_trivialEquiv] using (congrFun hz x).symm
  calc
    finrank ℝ (hD.sobolevL A hDs volume p).ker = finrank ℝ K :=
      (hD.kerSobolevLEquivComap A hDs hp).finrank_eq.symm
    _ = finrank ℝ F := (LinearEquiv.ofBijective cK hcK).finrank_eq.symm

end Kernel

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  [T2Space X] [ConnectedSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (A : FiniteBundleAtlas ℂ X ℂ (Trivial X ℂ))

/-- On a closed connected Riemann surface, the index of the realization of `∂bar` on complex
functions, from `W^{1,p}` to the `L^p`-space of `(0,1)`-forms for `1 < p < ∞`, equals the Euler
characteristic. -/
theorem index_sobolevL_dbarFunction_eq_eulerChar (hp : 1 < p) (hp_top : p ≠ ⊤) :
    letI := A.compactSpace
    ((ofComplexManifold ℂ X).isRealCauchyRiemannOperator_dbarFunction.sobolevL A
      ((ofComplexManifold ℂ X).contMDiffCovariantDerivativeOn_dbarFunction le_rfl) volume p).index =
      eulerChar X := by
  let := A.compactSpace
  have hEuler : eulerChar X = 2 - (finrank ℝ (antiholomorphicZeroOneForms X) : ℤ) := by
    rw [finrank_antiholomorphicZeroOneForms, finrank_holomorphicOneForms_eq_genus,
      eulerChar_eq_two_sub_two_mul_genus]
    norm_cast
  rw [ContinuousLinearMap.index_eq_finrank_sub, finrank_ker_sobolevL_dbarFunction A hp,
    finrank_quotient_range_sobolevL_dbarFunction A hp hp_top, hEuler,
    Complex.finrank_real_complex]
  push_cast
  ring

end TauCeti.RiemannSurface
