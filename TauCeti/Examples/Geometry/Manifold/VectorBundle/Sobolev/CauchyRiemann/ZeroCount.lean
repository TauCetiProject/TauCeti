/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.ZeroCount

/-!
# Closed Cauchy–Riemann kernel multiplicities on the complex sphere

For the complex sphere and its trivial complex line, the constant section belongs to the `W^{1,3}`
kernel of the scalar Cauchy–Riemann operator. As an illustration of the weighted zero count, its
empty zero set recovers `c₁(Line)[Sphere] = 0`, which also follows from
`complexEulerClass_trivial`. For an arbitrary `L³` perturbation, every nonzero kernel element is
nowhere zero, an instance of the general nonpositive-degree statement.
-/

public noncomputable section

open Bundle CategoryTheory MeasureTheory Module Set TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff ENNReal Manifold NNReal TauCeti.ComplexManifold

namespace TauCeti.Examples.WeightedZeroCountSphere

/-- The complex sphere as the one-point compactification of the complex plane. -/
abbrev Sphere := OnePoint ℂ
/-- The trivial complex line over the sphere. -/
abbrev Line := Trivial Sphere ℂ
/-- The standard almost complex structure of the complex sphere. -/
abbrev j := ofComplexManifold ℂ Sphere

/-- Addition in the sphere's tangent-Hom fibre uses the model complex line operators. -/
theorem continuousAdd_sphere_tangentHom (x : Sphere) :
    ContinuousAdd (TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Line x) :=
  inferInstanceAs (ContinuousAdd (ℂ →L[ℝ] ℂ))

attribute [local instance] continuousAdd_sphere_tangentHom

local instance : Fact (1 ≤ ((3 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private def oneSection : Cₛ^((1 : ℕ) : ℕ∞ω)⟮𝓘(ℝ, ℂ); ℂ, Line⟯ :=
  ContMDiffSection.trivialConst 𝓘(ℝ, ℂ) Sphere ((1 : ℕ) : ℕ∞ω) (1 : ℂ)

/-- The Sobolev realization of the section constantly equal to `1`. -/
def oneSobolev (A : FiniteBundleAtlas ℂ Sphere ℂ Line) :
    SobolevSection A volume ((3 : ℝ≥0) : ℝ≥0∞) 1 :=
  SobolevSection.ofContMDiffSection A volume ((3 : ℝ≥0) : ℝ≥0∞) 1 oneSection

private theorem oneSobolev_toSection (A : FiniteBundleAtlas ℂ Sphere ℂ Line) (x : Sphere) :
    (oneSobolev A).toSection x = 1 := by
  rw [oneSobolev, SobolevSection.toSection_ofContMDiffSection]
  exact ContMDiffSection.trivialConst_apply ..

private theorem oneSobolev_ne_zero (A : FiniteBundleAtlas ℂ Sphere ℂ Line) : oneSobolev A ≠ 0 := by
  intro h
  have hrep : SobolevSection.HasContinuousRepresentatives A volume ((3 : ℝ≥0) : ℝ≥0∞) 1 :=
    .of_two_lt_mul (by norm_num)
  have hpoint := oneSobolev_toSection A (OnePoint.infty : Sphere)
  rw [h, SobolevSection.toSection_zero hrep] at hpoint
  exact zero_ne_one hpoint

/-- The scalar Cauchy–Riemann operator of the sphere is a real Cauchy–Riemann operator. -/
theorem isRealCauchyRiemannOperator_dbarFunction_sphere :
    IsRealCauchyRiemannOperator ℂ j (j.dbarFunction (F := ℂ)) :=
  j.isRealCauchyRiemannOperator_dbarFunction

/-- The scalar Cauchy–Riemann operator of the sphere is smooth. -/
theorem contMDiffCovariantDerivativeOn_dbarFunction_sphere :
    ContMDiffCovariantDerivativeOn ℂ ∞ (j.dbarFunction (F := ℂ)) univ :=
  j.contMDiffCovariantDerivativeOn_dbarFunction le_rfl

private theorem oneSobolev_mem_kernel (A : FiniteBundleAtlas ℂ Sphere ℂ Line) :
    isRealCauchyRiemannOperator_dbarFunction_sphere.perturbedSobolevL A
      contMDiffCovariantDerivativeOn_dbarFunction_sphere volume (p := (3 : ℝ≥0))
      (q := (3 : ℝ≥0)) (by norm_num) le_rfl 0 (oneSobolev A) = 0 := by
  have hconst : (⇑oneSection : Sphere → ℂ) = fun _ ↦ 1 := by
    funext x
    exact ContMDiffSection.trivialConst_apply ..
  have hbase : isRealCauchyRiemannOperator_dbarFunction_sphere.sobolevL A
      contMDiffCovariantDerivativeOn_dbarFunction_sphere volume ((3 : ℝ≥0) : ℝ≥0∞)
      (oneSobolev A) = 0 :=
    isRealCauchyRiemannOperator_dbarFunction_sphere.sobolevL_ofContMDiffSection_eq_zero A
      contMDiffCovariantDerivativeOn_dbarFunction_sphere (s := oneSection) (fun x ↦ by
        -- The goal coerces `oneSection` as a section of smoothness `1`, while `hconst` is
        -- stated for its declared smoothness `((1 : ℕ) : ℕ∞ω)`; restate it at that type.
        change j.dbarFunction (⇑oneSection : Sphere → ℂ) x = 0
        rw [hconst]
        exact j.dbarFunction_const (1 : ℂ) x)
  -- `simp` and `rw [map_zero]` do not find the `(0,1)`-projection of `0` in the goal by
  -- unification, so the final step applies `map_zero` to the projection by name.
  rw [IsRealCauchyRiemannOperator.perturbedSobolevL_apply, hbase, zero_add,
    IsRealCauchyRiemannOperator.perturbationL_apply, map_zero, zero_apply]
  exact map_zero (zeroOnePartSobolevL A volume ((3 : ℝ≥0) : ℝ≥0∞) 0)

/-- The constant section has no zeros. -/
theorem setOf_toSection_oneSobolev_eq_zero_eq_empty (A : FiniteBundleAtlas ℂ Sphere ℂ Line) :
    {x | (oneSobolev A).toSection x = 0} = ∅ :=
  eq_empty_iff_forall_notMem.2 fun x hx ↦
    one_ne_zero ((oneSobolev_toSection A x).symm.trans hx)

/-- An illustration of the weighted zero count: the constant kernel section has no zeros, so the
first Chern number of the trivial line on the sphere is zero. This is a special case of
`complexEulerClass_trivial`. -/
theorem evalFundamentalClass_lineFirstChernClass_eq_zero :
    ((complexHomologicalOrientation Sphere).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id Sphere)
      (lineFirstChernClass ℂ Line (finrank_self ℂ))).down = 0 := by
  let A : FiniteBundleAtlas ℂ Sphere ℂ Line := Classical.choice FiniteBundleAtlas.nonempty
  have hD := isRealCauchyRiemannOperator_dbarFunction_sphere
  obtain ⟨hfinite, m, _, hsum⟩ :=
    hD.exists_sum_analyticOrderNatAt_eq_evalFundamentalClass_lineFirstChernClass A
      contMDiffCovariantDerivativeOn_dbarFunction_sphere (p := (3 : ℝ≥0)) (q := (3 : ℝ≥0))
      (by norm_num) (by norm_num) le_rfl 0 (oneSobolev_mem_kernel A) (oneSobolev_ne_zero A)
  have hfinset : hfinite.toFinset = ∅ := by
    rw [Finite.toFinset_eq_empty]
    exact setOf_toSection_oneSobolev_eq_zero_eq_empty A
  rw [hfinset, Finset.sum_empty] at hsum
  exact hsum.symm

/-- For an arbitrary `L³` perturbation of the scalar operator on the trivial line of the sphere,
a nonzero kernel element vanishes nowhere. -/
theorem toSection_ne_zero_of_perturbedSobolevL_eq_zero (A : FiniteBundleAtlas ℂ Sphere ℂ Line)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume
      ((3 : ℝ≥0) : ℝ≥0∞) 0) {ξ : SobolevSection A volume ((3 : ℝ≥0) : ℝ≥0∞) 1}
    (hξ : isRealCauchyRiemannOperator_dbarFunction_sphere.perturbedSobolevL A
      contMDiffCovariantDerivativeOn_dbarFunction_sphere volume (p := (3 : ℝ≥0))
      (q := (3 : ℝ≥0)) (by norm_num) le_rfl α ξ = 0) (hne : ξ ≠ 0) (x : Sphere) :
    ξ.toSection x ≠ 0 := by
  have hD := isRealCauchyRiemannOperator_dbarFunction_sphere
  exact hD.toSection_ne_zero_of_evalFundamentalClass_complexEulerClass_nonpos A
    contMDiffCovariantDerivativeOn_dbarFunction_sphere (by norm_num) (by norm_num) le_rfl α
    (by rw [complexEulerClass_trivial, map_zero]; rfl) hξ hne x

end TauCeti.Examples.WeightedZeroCountSphere
