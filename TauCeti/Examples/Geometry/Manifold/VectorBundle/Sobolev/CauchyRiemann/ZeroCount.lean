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

For the actual complex sphere and its trivial complex line, the constant section belongs to
the `W^{1,3}` kernel of the scalar Cauchy–Riemann operator. Its empty zero count evaluates
the first Chern class of the trivial line to zero. For an arbitrary `L³` perturbation,
positivity of the zero orders then makes every nonzero kernel element nowhere zero.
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

/-- A finite bundle atlas on the actual trivial sphere line. -/
def nativeAtlas : FiniteBundleAtlas ℂ Sphere ℂ Line :=
  Classical.choice FiniteBundleAtlas.nonempty

private def oneSection : Cₛ^((1 : ℕ) : ℕ∞ω)⟮𝓘(ℝ, ℂ); ℂ, Line⟯ :=
  ContMDiffSection.trivialConst 𝓘(ℝ, ℂ) Sphere ((1 : ℕ) : ℕ∞ω) (1 : ℂ)

/-- The native Sobolev realization of the section constantly equal to `1`. -/
def oneSobolev (A : FiniteBundleAtlas ℂ Sphere ℂ Line) :
    SobolevSection A volume ((3 : ℝ≥0) : ℝ≥0∞) 1 :=
  SobolevSection.ofContMDiffSection A volume ((3 : ℝ≥0) : ℝ≥0∞) 1 oneSection

private theorem oneSobolev_toSection (A : FiniteBundleAtlas ℂ Sphere ℂ Line) (x : Sphere) :
    (oneSobolev A).toSection x = 1 := by
  change (SobolevSection.ofContMDiffSection A volume ((3 : ℝ≥0) : ℝ≥0∞) 1
    oneSection).toSection x = _
  rw [SobolevSection.toSection_ofContMDiffSection]
  exact ContMDiffSection.trivialConst_apply ..

private theorem oneSobolev_ne_zero (A : FiniteBundleAtlas ℂ Sphere ℂ Line) : oneSobolev A ≠ 0 := by
  intro h
  have hrep : SobolevSection.HasContinuousRepresentatives A volume ((3 : ℝ≥0) : ℝ≥0∞) 1 :=
    .of_two_lt_mul (by norm_num)
  have hpoint := oneSobolev_toSection A (OnePoint.infty : Sphere)
  rw [h, SobolevSection.toSection_zero hrep] at hpoint
  exact zero_ne_one hpoint

/-- The real Cauchy–Riemann property of the sphere scalar operator. -/
abbrev scalarCR := j.isRealCauchyRiemannOperator_dbarFunction (F := ℂ)
/-- The scalar operator is smooth in the native complex sphere structure. -/
abbrev scalarSmooth := j.contMDiffCovariantDerivativeOn_dbarFunction (F := ℂ) le_rfl

private theorem oneSobolev_in_kernel (A : FiniteBundleAtlas ℂ Sphere ℂ Line) :
    scalarCR.perturbedSobolevL A scalarSmooth volume (p := (3 : ℝ≥0)) (q := (3 : ℝ≥0))
      (by norm_num) le_rfl 0 (oneSobolev A) = 0 := by
  have hconst : (⇑oneSection : Sphere → ℂ) = fun _ ↦ 1 := by
    funext x
    exact ContMDiffSection.trivialConst_apply ..
  have hbase : scalarCR.sobolevL A scalarSmooth volume ((3 : ℝ≥0) : ℝ≥0∞) (oneSobolev A) = 0 :=
    scalarCR.sobolevL_ofContMDiffSection_eq_zero A scalarSmooth (s := oneSection) (fun x ↦ by
      change j.dbarFunction (⇑oneSection : Sphere → ℂ) x = 0
      rw [hconst]
      exact j.dbarFunction_const (1 : ℂ) x)
  rw [IsRealCauchyRiemannOperator.perturbedSobolevL_apply, hbase, zero_add,
    IsRealCauchyRiemannOperator.perturbationL_apply, map_zero, zero_apply]
  exact map_zero (zeroOnePartSobolevL A volume ((3 : ℝ≥0) : ℝ≥0∞) 0)

/-- The actual weak kernel on the sphere contains a section with no zeros, and the weighted formula
therefore gives Chern number zero for the native trivial complex line. -/
theorem sphere_constant_weighted_count (A : FiniteBundleAtlas ℂ Sphere ℂ Line) :
    {x | (oneSobolev A).toSection x = 0} = ∅ ∧
    ((complexHomologicalOrientation Sphere).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id Sphere)
      (lineFirstChernClass ℂ Line (finrank_self ℂ))).down = 0 := by
  have hZ : {x | (oneSobolev A).toSection x = 0} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact one_ne_zero ((oneSobolev_toSection A x).symm.trans hx)
  obtain ⟨hfinite, m, _, hsum⟩ :=
    scalarCR.exists_sum_analyticOrderNatAt_eq_eval_lineFirstChernClass_of_perturbedSobolevL_eq_zero
      A scalarSmooth (p := (3 : ℝ≥0)) (q := (3 : ℝ≥0)) (by norm_num) (by norm_num) le_rfl 0
      (oneSobolev_in_kernel A) (oneSobolev_ne_zero A)
  have hfinset : hfinite.toFinset = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro x hx
    have hmem : x ∈ {x | (oneSobolev A).toSection x = 0} := hfinite.mem_toFinset.1 hx
    rw [hZ] at hmem
    exact hmem
  rw [hfinset, Finset.sum_empty] at hsum
  exact ⟨hZ, hsum.symm⟩

/-- In a chosen native finite atlas, the constant kernel section has empty zero set. -/
theorem sphere_constant_at_nativeAtlas :
    {x | (oneSobolev nativeAtlas).toSection x = 0} = ∅ :=
  (sphere_constant_weighted_count nativeAtlas).1

/-- Applying the weighted identity on the actual sphere excludes any zeros for nonzero weak kernel
sections with an arbitrary `L³` perturbation on the trivial line. -/
theorem sphere_nonzero_weak_kernel_nowhere_zero (A : FiniteBundleAtlas ℂ Sphere ℂ Line)
    (α : SobolevSection (A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet) volume
      ((3 : ℝ≥0) : ℝ≥0∞) 0) {ξ : SobolevSection A volume ((3 : ℝ≥0) : ℝ≥0∞) 1}
    (hξ : scalarCR.perturbedSobolevL A scalarSmooth volume (p := (3 : ℝ≥0)) (q := (3 : ℝ≥0))
      (by norm_num) le_rfl α ξ = 0) (hne : ξ ≠ 0) :
    ∀ x, ξ.toSection x ≠ 0 := by
  obtain ⟨hfinite, m, hm, hsum⟩ :=
    scalarCR.exists_sum_analyticOrderNatAt_eq_eval_lineFirstChernClass_of_perturbedSobolevL_eq_zero
      A scalarSmooth (p := (3 : ℝ≥0)) (q := (3 : ℝ≥0)) (by norm_num) (by norm_num) le_rfl α hξ hne
  intro x hx
  have hpos : 0 < (m x : ℤ) := by exact_mod_cast (hm x hx).1
  have hle : (m x : ℤ) ≤ ∑ z ∈ hfinite.toFinset, (m z : ℤ) :=
    Finset.single_le_sum (fun z _ ↦ Int.natCast_nonneg (m z)) (hfinite.mem_toFinset.2 hx)
  rw [hsum, (sphere_constant_weighted_count A).2] at hle
  exact (not_lt_of_ge hle) hpos

end TauCeti.Examples.WeightedZeroCountSphere
