/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.Analysis.PDE.YangMills.GaugeIdentities
public import TauCeti.Analysis.PDE.YangMills.StructureGroup.Basic
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Topology.Algebra.Lie.Bracket
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear.ExteriorPower
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Operator.Bilinear.Flip
import TauCeti.Analysis.PDE.YangMills.StructureGroup.MatrixInclusion
import TauCeti.Analysis.Sobolev.Local.FirstOrder.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Local.FirstOrder.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Dilation
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Flip
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.MemLpLoc

/-!
# Rough connection potentials and their weak curvature

Let `S` be a compact matrix structure group with Lie algebra `𝔤` (`S.NormedLieAlgebra`), let `E` be
a real inner product space of finite dimension `d`, and let `Ω ⊆ E` be open. A connection on the
trivial bundle over `Ω` is given by its potential, a `𝔤`-valued one-form `A : E → E →L[ℝ] 𝔤`. This
file sets up the potentials of the critical Sobolev class `W^{1,d/2}_loc(Ω; 𝔤 ⊗ E*)` and their
curvature

`F = dA + ½[A ∧ A]`, that is `F_{vw} = ∂ᵥA_w - ∂_wA_v + [A_v, A_w]`,

formed with a weak derivative of `A`.

* `S.IsRoughPotential Ω A` says that `A` is of class `W^{1,d/2}_loc` on `Ω`: the global potentials
  among the rough connections `A^{1,d/2}_loc(Ω)` of Oh and Tataru.
* `S.HasCurvatureOn Ω A F` says that `F` is the curvature of `A` on `Ω` for some weak derivative of
  `A`. Like the weak derivative, the curvature is determined almost everywhere on `Ω`
  (`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.ae_eq`).

A rough potential has a curvature, which is locally `L^{d/2}`
(`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.memLpLoc`): the derivative terms are, by
definition, and the bracket `[A, A]` is because `W^{1,d/2}_loc ⊆ L^d_loc`. For a `C¹` potential the
curvature is the classical one: as a matrix it is `TauCeti.connectionCurvature` of the
matrix-valued one-form underlying `A` (`ContDiffOn.hasCurvatureOn`,
`TauCeti.CompactMatrixStructureGroup.connectionCurvature_eq_coe_curvatureOfFDeriv`).

The dilation `A_c(x) = c A(c x)` has curvature `c² F(c x)`, a translate of `A` has the translated
curvature, and the constant gauge transformation `g` acts by `F[Ad(g) A] = Ad(g) F[A]`.

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.curvatureOfFDeriv`: the curvature as a function of the
  value and the derivative of the potential at a point.
* `TauCeti.CompactMatrixStructureGroup.bracketL`: the bracket term `(b, c) ↦ [b ·, c ·]` of the
  curvature as a continuous bilinear map.
* `TauCeti.CompactMatrixStructureGroup.adBilinL`: the adjoint action on bilinear forms with values
  in the Lie algebra, which gives the covariant derivative of a curvature.
* `TauCeti.CompactMatrixStructureGroup.memLp_curvatureOfFDeriv`,
  `TauCeti.CompactMatrixStructureGroup.eLpNorm_curvatureOfFDeriv_sub_le`: the curvature maps
  `Lᵖ × L^{p/2}` to `L^{p/2}` and is locally Lipschitz there.
* `TauCeti.CompactMatrixStructureGroup.tendsto_eLpNorm_curvatureOfFDeriv_sub`: so it is continuous.
* `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn`: the weak curvature.
* `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.exists_ae_apply_ιMulti`: the curvature read as
  a linear map on bivectors.
* `TauCeti.CompactMatrixStructureGroup.IsRoughPotential`: potentials of class `W^{1,d/2}_loc`.
* `TauCeti.CompactMatrixStructureGroup.IsRoughPotential.exists_hasCurvatureOn`,
  `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.memLpLoc`: the curvature exists, and lies
  in `L^{d/2}_loc`.
* `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.dilate`,
  `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.comp_add_right`,
  `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.Ad`: dilations, translations and constant
  gauge transformations. The potentials without a weak curvature are also preserved
  (`TauCeti.CompactMatrixStructureGroup.exists_hasCurvatureOn_dilate_iff`,
  `TauCeti.CompactMatrixStructureGroup.exists_hasCurvatureOn_comp_add_right_iff`,
  `TauCeti.CompactMatrixStructureGroup.exists_hasCurvatureOn_Ad_iff`).

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
-/

public section

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Matrix.Norms.Operator Topology

namespace TauCeti.CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  [NormedAddCommGroup E]

/-! ### Curvature at a point -/

variable [InnerProductSpace ℝ E]

/-- The **curvature** `F_{vw} = ∂ᵥA_w - ∂_wA_v + [A_v, A_w]` as a function of the value `a` of the
potential and its derivative `D` at a point: `F_{vw} = D v w - D w v + [a v, a w]`. -/
def curvatureOfFDeriv (a : E →L[ℝ] S.NormedLieAlgebra) (D : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) :
    E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra :=
  D - D.flip + (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp a a

variable {a : E →L[ℝ] S.NormedLieAlgebra} {D : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

@[simp]
theorem curvatureOfFDeriv_apply (v w : E) :
    S.curvatureOfFDeriv a D v w = D v w - D w v + ⁅a v, a w⁆ := by
  simp [curvatureOfFDeriv]

theorem curvatureOfFDeriv_apply_self (v : E) : S.curvatureOfFDeriv a D v v = 0 := by simp

/-- The curvature is antisymmetric. -/
theorem curvatureOfFDeriv_apply_swap (v w : E) :
    S.curvatureOfFDeriv a D w v = -S.curvatureOfFDeriv a D v w := by
  rw [curvatureOfFDeriv_apply, curvatureOfFDeriv_apply, ← lie_skew (a v) (a w)]
  abel

/-- The curvature is a continuous function of the potential and its derivative at a point. -/
theorem continuous_curvatureOfFDeriv :
    Continuous fun q : (E →L[ℝ] S.NormedLieAlgebra) × (E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) =>
      S.curvatureOfFDeriv q.1 q.2 := by
  have hflip := (ContinuousLinearMap.flipₗᵢ ℝ E E S.NormedLieAlgebra).continuous.comp
    (continuous_snd (X := E →L[ℝ] S.NormedLieAlgebra))
  have hbracket := ContinuousLinearMap.continuous_bilinearComp.comp
    ((continuous_const (y := lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra)).prodMk
      ((continuous_fst (X := E →L[ℝ] S.NormedLieAlgebra)
        (Y := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra)).prodMk continuous_fst))
  simp only [Function.comp_def, ContinuousLinearMap.coe_flipₗᵢ] at hflip hbracket
  simp only [curvatureOfFDeriv]
  exact (continuous_snd.sub hflip).add hbracket

/-- The bound behind `norm_curvatureOfFDeriv_sub_le`, for an arbitrary bilinear map in place of the
bracket. -/
private theorem norm_sub_flip_add_bilinearComp_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (L : V →L[ℝ] V →L[ℝ] V) (T : E →L[ℝ] E →L[ℝ] V) (a a' b : E →L[ℝ] V) :
    ‖T - T.flip + (L.bilinearComp b a + L.bilinearComp a' b)‖ ≤
      2 * ‖T‖ + ‖L‖ * (‖b‖ * ‖a‖) + ‖L‖ * (‖a'‖ * ‖b‖) := by
  have h := T.norm_sub_flip_le
  have h₁ := L.norm_bilinearComp_le b a
  have h₂ := L.norm_bilinearComp_le a' b
  have h₃ := norm_add_le (L.bilinearComp b a) (L.bilinearComp a' b)
  have h₄ := norm_add_le (T - T.flip) (L.bilinearComp b a + L.bilinearComp a' b)
  linarith

/-- The curvature depends in a locally Lipschitz way on the potential and its derivative. -/
theorem norm_curvatureOfFDeriv_sub_le (a a' : E →L[ℝ] S.NormedLieAlgebra)
    (D D' : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) :
    ‖S.curvatureOfFDeriv a D - S.curvatureOfFDeriv a' D'‖ ≤
      2 * ‖D - D'‖ + ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖ * (‖a - a'‖ * ‖a‖) +
        ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖ * (‖a'‖ * ‖a - a'‖) := by
  have hsplit : S.curvatureOfFDeriv a D - S.curvatureOfFDeriv a' D' =
      (D - D') - (D - D').flip +
        ((lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp (a - a') a +
          (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp a' (a - a')) := by
    ext1 v; ext1 w
    simp only [_root_.sub_apply, _root_.add_apply, curvatureOfFDeriv_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearComp_apply, lieL_apply, sub_lie,
      lie_sub]
    abel
  rw [hsplit]
  exact norm_sub_flip_add_bilinearComp_le _ _ _ _ _

section LpSpaces

/-- The bracket term `(b, c) ↦ [b ·, c ·]` of the curvature as a continuous bilinear map. -/
def bracketL : (E →L[ℝ] S.NormedLieAlgebra) →L[ℝ] (E →L[ℝ] S.NormedLieAlgebra) →L[ℝ]
    E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra :=
  ContinuousLinearMap.precompL E
    (ContinuousLinearMap.precompR E (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra))

/-- The bilinear map `S.bracketL` evaluates to the bracket `(v, w) ↦ [b v, c w]`. -/
@[simp]
theorem bracketL_apply (b c : E →L[ℝ] S.NormedLieAlgebra) :
    S.bracketL b c = (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp b c := by
  ext1 v; ext1 w
  simp [bracketL, ContinuousLinearMap.precompR]

/-- The adjoint action `(X, G) ↦ [X, G ·, ·]` of the Lie algebra on bilinear forms with values in
it. With it, the covariant derivative of a curvature for the potential `A` is
`D_v F = ∂_v F + [A v, F]`. -/
def adBilinL : S.NormedLieAlgebra →L[ℝ]
    (E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) →L[ℝ] E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra :=
  ContinuousLinearMap.precompR E
    (ContinuousLinearMap.precompR E (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra))

@[simp]
theorem adBilinL_apply (X : S.NormedLieAlgebra) (G : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra)
    (w z : E) : S.adBilinL X G w z = ⁅X, G w z⁆ := by
  simp [adBilinL, ContinuousLinearMap.precompR]

/-- The difference of two curvatures is the antisymmetrization of the difference of the derivatives
plus the difference of the bracket terms. -/
private theorem curvatureOfFDeriv_sub (a a' : E →L[ℝ] S.NormedLieAlgebra)
    (D D' : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) :
    S.curvatureOfFDeriv a D - S.curvatureOfFDeriv a' D' =
      ((D - D') - (D - D').flip) + (S.bracketL a a - S.bracketL a' a') := by
  ext1 v; ext1 w
  simp only [_root_.sub_apply, _root_.add_apply, curvatureOfFDeriv_apply, bracketL_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearComp_apply, lieL_apply]
  abel

variable {S} {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The curvature of a measurable potential with a measurable derivative is measurable. -/
theorem aestronglyMeasurable_curvatureOfFDeriv {a : α → E →L[ℝ] S.NormedLieAlgebra}
    {D : α → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (ha : AEStronglyMeasurable a μ)
    (hD : AEStronglyMeasurable D μ) :
    AEStronglyMeasurable (fun x => S.curvatureOfFDeriv (a x) (D x)) μ := by
  have h := S.continuous_curvatureOfFDeriv.comp_aestronglyMeasurable (ha.prodMk hD)
  exact h

variable {p r : ℝ≥0∞} [ENNReal.HolderTriple p p r]

/-- **The curvature of a potential in `Lᵖ` with derivative in `L^{p/2}` lies in `L^{p/2}`**: if
`a ∈ Lᵖ` and `D ∈ Lʳ` with `1/r = 1/p + 1/p`, that is `r = p/2`, then the curvature lies in `Lʳ`. -/
theorem memLp_curvatureOfFDeriv {a : α → E →L[ℝ] S.NormedLieAlgebra}
    {D : α → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (ha : MemLp a p μ) (hD : MemLp D r μ) :
    MemLp (fun x => S.curvatureOfFDeriv (a x) (D x)) r μ := by
  -- The type arguments are explicit because unifying them through the norms on spaces of
  -- continuous linear maps is slow.
  have hDf := ContinuousLinearMap.comp_memLp' (E := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra)
    (F := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) (𝕜 := ℝ) (𝕜' := ℝ) (σ := RingHom.id ℝ)
    ((ContinuousLinearMap.flipₗᵢ ℝ E E S.NormedLieAlgebra).toContinuousLinearEquiv
      |>.toContinuousLinearMap) hD
  have haa := ContinuousLinearMap.memLp_of_bilin (𝕜 := ℝ) (E := E →L[ℝ] S.NormedLieAlgebra)
    (F := E →L[ℝ] S.NormedLieAlgebra) (G := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra)
    r S.bracketL ha ha
  simp only [bracketL_apply, ContinuousLinearMap.coe_flipₗᵢ, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_def] at hDf haa
  simp only [curvatureOfFDeriv]
  exact (hD.sub hDf).add haa

/-- **The curvature is locally Lipschitz from `Lᵖ × L^{p/2}` to `L^{p/2}`**, where the exponent
`r = p/2` is given by `1/r = 1/p + 1/p`. -/
theorem eLpNorm_curvatureOfFDeriv_sub_le (hr : 1 ≤ r) {a a' : α → E →L[ℝ] S.NormedLieAlgebra}
    {D D' : α → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (ha : AEStronglyMeasurable a μ)
    (ha' : AEStronglyMeasurable a' μ) (hD : AEStronglyMeasurable D μ)
    (hD' : AEStronglyMeasurable D' μ) :
    eLpNorm (fun x => S.curvatureOfFDeriv (a x) (D x) - S.curvatureOfFDeriv (a' x) (D' x)) r μ ≤
      2 * eLpNorm (D - D') r μ +
        ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖₊ *
          (eLpNorm (a - a') p μ * eLpNorm a p μ) +
        ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖₊ *
          (eLpNorm a' p μ * eLpNorm (a - a') p μ) := by
  set C := ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖₊
  have hmul {f g : α → E →L[ℝ] S.NormedLieAlgebra} (hf : AEStronglyMeasurable f μ)
      (hg : AEStronglyMeasurable g μ) :
      eLpNorm (fun x => (C : ℝ) * (‖f x‖ * ‖g x‖)) r μ ≤ C * (eLpNorm f p μ * eLpNorm g p μ) := by
    refine (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := p) (q := p) (r := r)
      (fun y z : E →L[ℝ] S.NormedLieAlgebra => (C : ℝ) * (‖y‖ * ‖z‖)) C
      (by simp only [Function.uncurry_def]; fun_prop) hf hg
      (.of_forall fun x => ?_)).trans_eq (mul_assoc _ _ _)
    exact ((Real.norm_of_nonneg (by positivity)).trans (mul_assoc _ _ _).symm).le
  have hDD' : AEStronglyMeasurable (D - D') μ := hD.sub hD'
  have hd : AEStronglyMeasurable (fun x => ‖(D - D') x‖) μ :=
    AEStronglyMeasurable.norm (E := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) hDD'
  have h₁ : eLpNorm (fun x => 2 * ‖(D - D') x‖) r μ ≤ 2 * eLpNorm (D - D') r μ := by
    simpa using eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 2) (g := D - D') (hd.const_mul 2)
      (.of_forall fun x => (Real.norm_of_nonneg (by positivity)).le) r
  have h₂ := hmul (ha.sub ha') ha
  have h₃ := hmul ha' (ha.sub ha')
  have hF : AEStronglyMeasurable
      (fun x => S.curvatureOfFDeriv (a x) (D x) - S.curvatureOfFDeriv (a' x) (D' x)) μ :=
    (aestronglyMeasurable_curvatureOfFDeriv ha hD).sub
      (aestronglyMeasurable_curvatureOfFDeriv ha' hD')
  refine (eLpNorm_mono_real (F := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra)
    (g := (fun x => 2 * ‖(D - D') x‖) + (fun x => (C : ℝ) * (‖(a - a') x‖ * ‖a x‖)) +
      fun x => (C : ℝ) * (‖a' x‖ * ‖(a - a') x‖))
    hF fun x => S.norm_curvatureOfFDeriv_sub_le (a x) (a' x) (D x) (D' x)).trans ?_
  exact (eLpNorm_add_le hr).trans
    (add_le_add ((eLpNorm_add_le hr).trans (add_le_add h₁ h₂)) h₃)

/-- **The curvature is continuous from `Lᵖ × L^{p/2}` to `L^{p/2}`**: if `bᵢ → a` in `Lᵖ` and
`Gᵢ → D` in `Lʳ`, where `1/r = 1/p + 1/p`, then the curvatures converge in `Lʳ`. -/
theorem tendsto_eLpNorm_curvatureOfFDeriv_sub {ι : Type*} {l : Filter ι}
    {a : α → E →L[ℝ] S.NormedLieAlgebra} {D : α → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
    {b : ι → α → E →L[ℝ] S.NormedLieAlgebra} {G : ι → α → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
    (ha : MemLp a p μ) (hba : Tendsto (fun i => eLpNorm (b i - a) p μ) l (𝓝 0))
    (hGD : Tendsto (fun i => eLpNorm (G i - D) r μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x =>
      S.curvatureOfFDeriv (b i x) (G i x) - S.curvatureOfFDeriv (a x) (D x)) r μ) l (𝓝 0) := by
  -- The bracket term converges as a Hölder product. The type arguments are explicit because
  -- unifying them through the norms on spaces of continuous linear maps is slow.
  have hbracket := ContinuousLinearMap.tendsto_eLpNorm_bilin_sub (𝕜 := ℝ)
    (E := E →L[ℝ] S.NormedLieAlgebra) (F := E →L[ℝ] S.NormedLieAlgebra)
    (G := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) (r := r) S.bracketL ha ha hba hba
  have hlinear : Tendsto (fun i => eLpNorm (fun x => (G i - D) x - ((G i - D) x).flip) r μ) l
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
      fun i => ContinuousLinearMap.eLpNorm_sub_flip_le (G i - D) r
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hGD (.inr ENNReal.ofNat_ne_top)
  simp only [curvatureOfFDeriv_sub]
  exact tendsto_eLpNorm_add_of_tendsto (E := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) hlinear hbracket

end LpSpaces

section Matrix

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- **Agreement with the classical curvature.** At a point where the potential `A` is
differentiable, the curvature of `A`, read in the matrices, is `TauCeti.connectionCurvature` of the
matrix-valued one-form `A'` underlying `A`. -/
theorem connectionCurvature_eq_coe_curvatureOfFDeriv {A : E → E →L[ℝ] S.NormedLieAlgebra}
    {A' : E → E →L[ℝ] Matrix n n ℂ} (hAA' : ∀ y v, A' y v = (A y v : Matrix n n ℂ)) {x : E}
    (hA : DifferentiableAt ℝ A x) (v w : E) :
    connectionCurvature ℝ A' x v w =
      (S.curvatureOfFDeriv (A x) (fderiv ℝ A x) v w : Matrix n n ℂ) := by
  let T : S.NormedLieAlgebra →L[ℝ] Matrix n n ℂ := S.toMatrixCLM
  have hT (X : S.NormedLieAlgebra) : T X = (X : Matrix n n ℂ) := S.toMatrixCLM_apply X
  let L := ContinuousLinearMap.compL ℝ E S.NormedLieAlgebra (Matrix n n ℂ) T
  have hA' : A' = fun y => L (A y) := funext fun y => ContinuousLinearMap.ext fun v =>
    (hAA' y v).trans (hT _).symm
  have hd : fderiv ℝ A' x = L ∘L fderiv ℝ A x := by
    rw [hA']
    exact (L.hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  rw [connectionCurvature_apply, hd, hAA', hAA', curvatureOfFDeriv_apply]
  simp [L, hT]

end Matrix

/-- `Ad(g)` acts on the curvature: the constant gauge transformation `g` sends a potential with
value `a` and derivative `D` to one with curvature `Ad(g) F`. -/
theorem curvatureOfFDeriv_Ad (g : S.group) :
    S.curvatureOfFDeriv ((S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L a)
        ((ContinuousLinearMap.compL ℝ E _ _
          (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap) ∘L D) =
      (ContinuousLinearMap.compL ℝ E _ _
        (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap) ∘L S.curvatureOfFDeriv a D := by
  ext1 v; ext1 w
  simp

/-- Scaling the value by `c` and the derivative by `c²` scales the curvature by `c²`. -/
theorem curvatureOfFDeriv_smul (c : ℝ) :
    S.curvatureOfFDeriv (c • a) (c ^ 2 • D) = c ^ 2 • S.curvatureOfFDeriv a D := by
  ext1 v; ext1 w
  simp [smul_sub, smul_smul, sq]

/-! ### The weak curvature -/

variable [MeasurableSpace E]

/-- `S.HasCurvatureOn Ω A F μ` says that `F` is the **weak curvature** `dA + ½[A ∧ A]` on `Ω` of
the potential `A`: for a weak derivative `D` of `A` on `Ω`,
`F_{vw} = D v w - D w v + [A v, A w]` almost everywhere on `Ω`. -/
def HasCurvatureOn (Ω : Opens E) (A : E → E →L[ℝ] S.NormedLieAlgebra)
    (F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) (μ : Measure E := by volume_tac) : Prop :=
  ∃ D : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra, HasWeakFDerivOn μ Ω A D ∧
    F =ᵐ[μ.restrict Ω] fun x => S.curvatureOfFDeriv (A x) (D x)

variable {S} {μ : Measure E} {Ω Ω' : Opens E} {A A' : E → E →L[ℝ] S.NormedLieAlgebra}
  {F F' : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

/-- The constructor-and-eliminator form of `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn`. -/
theorem hasCurvatureOn_iff : S.HasCurvatureOn Ω A F μ ↔
    ∃ D : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra, HasWeakFDerivOn μ Ω A D ∧
      F =ᵐ[μ.restrict Ω] fun x => S.curvatureOfFDeriv (A x) (D x) :=
  Iff.rfl

/-- A weak derivative determines a weak curvature. -/
theorem _root_.TauCeti.HasWeakFDerivOn.hasCurvatureOn
    {D : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (hD : HasWeakFDerivOn μ Ω A D) :
    S.HasCurvatureOn Ω A (fun x => S.curvatureOfFDeriv (A x) (D x)) μ :=
  ⟨D, hD, .rfl⟩

/-- The zero potential has zero curvature. For a finite structure group it is the only potential, by
`TauCeti.CompactMatrixStructureGroup.subsingleton_normedLieAlgebra_of_countable`. -/
@[simp]
theorem hasCurvatureOn_zero : S.HasCurvatureOn Ω 0 0 μ :=
  ⟨0, hasWeakFDerivOn_zero, .of_forall fun x => by ext v w; simp⟩

namespace HasCurvatureOn

/-- The curvature may be changed on a null set. -/
theorem congr_ae_curvature (h : S.HasCurvatureOn Ω A F μ) (hF : F =ᵐ[μ.restrict Ω] F') :
    S.HasCurvatureOn Ω A F' μ :=
  let ⟨D, hD, hFD⟩ := h
  ⟨D, hD, hF.symm.trans hFD⟩

/-- The potential may be changed on a null set. -/
theorem congr_ae (h : S.HasCurvatureOn Ω A F μ) (hA : A =ᵐ[μ.restrict Ω] A') :
    S.HasCurvatureOn Ω A' F μ :=
  let ⟨D, hD, hFD⟩ := h
  ⟨D, hD.congr_ae hA, by filter_upwards [hFD, hA] with x hx hAx; rw [hx, hAx]⟩

/-- The curvature restricts to smaller open sets. -/
theorem mono (h : S.HasCurvatureOn Ω A F μ) (hΩ : Ω' ≤ Ω) : S.HasCurvatureOn Ω' A F μ :=
  let ⟨D, hD, hFD⟩ := h
  ⟨D, hD.mono hΩ, ae_restrict_of_ae_restrict_of_subset hΩ hFD⟩

/-- The weak curvature is antisymmetric. -/
theorem ae_apply_swap (h : S.HasCurvatureOn Ω A F μ) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v w, F x w v = -F x v w :=
  let ⟨_, _, hFD⟩ := h
  hFD.mono fun x hx v w => by rw [hx, curvatureOfFDeriv_apply_swap]

open TauCeti.ContinuousAlternatingMap in
/-- **The curvature as a linear map on bivectors**: there is a family `F'` of linear maps on `⋀² E`
with `F' x (v ∧ w) = F x v w` for all `v` and `w`, for almost every `x ∈ Ω`. It supplies the
curvature in the form used by the statements about self-dual parts. -/
theorem exists_ae_apply_ιMulti (h : S.HasCurvatureOn Ω A F μ) :
    ∃ F' : E → ⋀[ℝ]^2 E →ₗ[ℝ] S.NormedLieAlgebra,
      ∀ᵐ x ∂μ.restrict Ω, ∀ v w, F' x (exteriorPower.ιMulti ℝ 2 ![v, w]) = F x v w :=
  ⟨_, h.ae_apply_swap.mono fun _ hx =>
    alternatingMapLinearEquiv_inv_two_smul_alternatizeBilinCLM_apply_ιMulti_of_skew hx⟩

/-- The curvature of `Ad(g) A` is `Ad(g) F`, for a constant gauge transformation `g`. -/
theorem Ad [OpensMeasurableSpace E] (h : S.HasCurvatureOn Ω A F μ) (g : S.group) :
    S.HasCurvatureOn Ω
      (fun x => (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x)
      (fun x => (ContinuousLinearMap.compL ℝ E _ _
        (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap) ∘L F x) μ :=
  let ⟨_, hD, hFD⟩ := h
  ⟨_, hD.clm_comp (ContinuousLinearMap.compL ℝ E _ _
      (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap),
    hFD.mono fun x hx => by dsimp only; rw [hx, curvatureOfFDeriv_Ad]⟩

section FiniteDimensional

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- **The weak curvature is unique** almost everywhere. -/
theorem ae_eq (h : S.HasCurvatureOn Ω A F μ)
    (h' : S.HasCurvatureOn Ω A F' μ) : F =ᵐ[μ.restrict Ω] F' := by
  obtain ⟨D, hD, hFD⟩ := h
  obtain ⟨D', hD', hFD'⟩ := h'
  filter_upwards [hFD, hFD', hD.ae_eq hD'] with x hx hx' hDx
  rw [hx, hx', hDx]

omit [BorelSpace E] in
/-- In dimension at most one every curvature vanishes. -/
theorem ae_eq_zero_of_finrank_le_one (h : S.HasCurvatureOn Ω A F μ)
    (hd : finrank ℝ E ≤ 1) : F =ᵐ[μ.restrict Ω] 0 := by
  obtain ⟨u, hu⟩ := finrank_le_one_iff.1 hd
  filter_upwards [h.ae_apply_swap] with x hx
  have hF : F x u u = 0 := by
    have h2 := hx u u
    rwa [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h2
  ext1 v; ext1 w
  obtain ⟨a, rfl⟩ := hu v
  obtain ⟨b, rfl⟩ := hu w
  simp [hF]

variable [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
/-- **Translations.** The translate `x ↦ A (x + b)` has curvature `x ↦ F (x + b)`. -/
theorem comp_add_right {b : E} (h : S.HasCurvatureOn Ω A F μ)
    (hΩ : MapsTo (· + b) (Ω' : Set E) Ω) :
    S.HasCurvatureOn Ω' (fun x => A (x + b)) (fun x => F (x + b)) μ := by
  obtain ⟨D, hD, hFD⟩ := h
  exact ⟨_, hD.comp_add_right hΩ, hFD.comp_add_right_restrict_of_mapsTo hΩ⟩

/-- **Dilations.** The dilate `A_c(x) = c A(c x)` has curvature `c² F(c x)`. -/
theorem dilate {c : ℝ} (h : S.HasCurvatureOn Ω A F μ)
    (hΩ : MapsTo (c • ·) (Ω' : Set E) Ω) :
    S.HasCurvatureOn Ω' (fun x => c • A (c • x)) (fun x => c ^ 2 • F (c • x)) μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine (hasCurvatureOn_zero.congr_ae (.of_forall fun x => ?_)).congr_ae_curvature
      (.of_forall fun x => ?_)
    · ext1 v; simp
    · ext1 v; ext1 w; simp
  obtain ⟨D, hD, hFD⟩ := h
  refine ⟨fun x => c ^ 2 • D (c • x), by
    simpa only [Pi.smul_def, smul_smul, sq] using (hD.comp_smul hc hΩ).const_smul c, ?_⟩
  have hq : QuasiMeasurePreserving (c • · : E → E) (μ.restrict Ω') (μ.restrict Ω) :=
    (Measure.quasiMeasurePreserving_smul μ hc).restrict hΩ
  filter_upwards [hq.ae_eq_comp hFD] with x hx
  simp only [Function.comp_apply] at hx
  rw [curvatureOfFDeriv_smul, hx]

end FiniteDimensional

end HasCurvatureOn

/-- `Ad(g) A` has a weak curvature exactly when `A` does, for a constant gauge transformation
`g`. -/
theorem exists_hasCurvatureOn_Ad_iff [OpensMeasurableSpace E] (g : S.group) :
    (∃ F, S.HasCurvatureOn Ω
      (fun x => (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) F μ) ↔
      ∃ F, S.HasCurvatureOn Ω A F μ := by
  refine ⟨fun ⟨F, hF⟩ => ⟨_, (hF.Ad g⁻¹).congr_ae (.of_forall fun x => ?_)⟩,
    fun ⟨F, hF⟩ => ⟨_, hF.Ad g⟩⟩
  -- `Ad(g⁻¹) Ad(g) = Ad(g⁻¹ g) = 1`.
  have hg (y : S.NormedLieAlgebra) : S.Ad g⁻¹ (S.Ad g y) = y := by simp [map_inv]
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, hg]

/-- The translate `x ↦ A (x + b)` has a weak curvature on `Ω - b` exactly when `A` has one on
`Ω`. -/
theorem exists_hasCurvatureOn_comp_add_right_iff [BorelSpace E] [μ.IsAddHaarMeasure] {b : E}
    (hΩ : (Ω' : Set E) = (· + b) ⁻¹' Ω) :
    (∃ F, S.HasCurvatureOn Ω' (fun x => A (x + b)) F μ) ↔ ∃ F, S.HasCurvatureOn Ω A F μ := by
  refine ⟨fun ⟨F, hF⟩ => ⟨_, (hF.comp_add_right (Ω' := Ω) (b := -b) fun x hx => ?_).congr_ae
    (.of_forall fun x => ?_)⟩, fun ⟨F, hF⟩ => ⟨_, hF.comp_add_right fun x hx => by rwa [hΩ] at hx⟩⟩
  · simpa [hΩ] using hx
  · simp

/-- For `c ≠ 0`, the dilate `A_c(x) = c A(c x)` has a weak curvature on `c⁻¹ Ω` exactly when `A`
has one on `Ω`. -/
theorem exists_hasCurvatureOn_dilate_iff [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] {c : ℝ} (hc : c ≠ 0) (hΩ : (Ω' : Set E) = (c • ·) ⁻¹' Ω) :
    (∃ F, S.HasCurvatureOn Ω' (fun x => c • A (c • x)) F μ) ↔ ∃ F, S.HasCurvatureOn Ω A F μ := by
  refine ⟨fun ⟨F, hF⟩ => ⟨_, (hF.dilate (Ω' := Ω) (c := c⁻¹) fun x hx => ?_).congr_ae
    (.of_forall fun x => ?_)⟩, fun ⟨F, hF⟩ => ⟨_, hF.dilate fun x hx => by rwa [hΩ] at hx⟩⟩
  · simpa [hΩ, smul_smul, hc] using hx
  · simp [smul_smul, hc]

/-- **Smooth potentials.** The weak curvature of a potential that is `C¹` on `Ω` is its classical
curvature, which is `TauCeti.connectionCurvature` read in the matrices
(`TauCeti.CompactMatrixStructureGroup.connectionCurvature_eq_coe_curvatureOfFDeriv`). -/
theorem _root_.ContDiffOn.hasCurvatureOn [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] (hA : ContDiffOn ℝ 1 A Ω) :
    S.HasCurvatureOn Ω A (fun x => S.curvatureOfFDeriv (A x) (fderiv ℝ A x)) μ :=
  hA.hasWeakFDerivOn_fderiv.hasCurvatureOn

/-! ### Potentials of class `W^{1,d/2}_loc` -/

variable (S) in
/-- `S.IsRoughPotential Ω A μ` says that the one-form `A` with values in the Lie algebra of `S` is
the potential on `Ω` of a **rough connection** on the trivial bundle: `A` is of the critical class
`W^{1,d/2}_loc(Ω)`, where `d` is the dimension of `E`. -/
def IsRoughPotential (Ω : Opens E) (A : E → E →L[ℝ] S.NormedLieAlgebra)
    (μ : Measure E := by volume_tac) : Prop :=
  MemW1pLoc (finrank ℝ E / 2) Ω A μ

theorem isRoughPotential_iff :
    S.IsRoughPotential Ω A μ ↔ MemW1pLoc (finrank ℝ E / 2) Ω A μ :=
  Iff.rfl

/-- The zero potential is a rough potential. -/
@[simp]
theorem isRoughPotential_zero : S.IsRoughPotential Ω 0 μ :=
  isRoughPotential_iff.2 memW1pLoc_zero

namespace IsRoughPotential

/-- A rough potential has a weak curvature. -/
theorem exists_hasCurvatureOn (hA : S.IsRoughPotential Ω A μ) :
    ∃ F, S.HasCurvatureOn Ω A F μ :=
  let ⟨_, hD, _⟩ := hA.exists_hasWeakFDerivOn
  ⟨_, hD.hasCurvatureOn⟩

/-- Rough potentials restrict to smaller open sets. -/
theorem mono (hA : S.IsRoughPotential Ω A μ) (hΩ : Ω' ≤ Ω) : S.IsRoughPotential Ω' A μ :=
  MemW1pLoc.mono hA hΩ

/-- A rough potential may be changed on a null set. -/
theorem congr_ae (hA : S.IsRoughPotential Ω A μ) (h : A =ᵐ[μ.restrict Ω] A') :
    S.IsRoughPotential Ω A' μ :=
  MemW1pLoc.congr_ae hA h

/-- A constant gauge transformation preserves rough potentials. -/
theorem Ad [OpensMeasurableSpace E] (hA : S.IsRoughPotential Ω A μ) (g : S.group) :
    S.IsRoughPotential Ω
      (fun x => (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) μ :=
  MemW1pLoc.clm_comp hA (ContinuousLinearMap.compL ℝ E _ _
    (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap)

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- In dimension `d`, a rough potential is locally `L^d`. -/
theorem memLpLoc_finrank (hA : S.IsRoughPotential Ω A μ) : MemLpLoc (finrank ℝ E) Ω A μ :=
  MemW1pLoc.memLpLoc_finrank hA

/-- A rough potential is locally square integrable in dimension `d ≥ 2`. -/
theorem memLpLoc_two (hA : S.IsRoughPotential Ω A μ) (hd : 2 ≤ finrank ℝ E) :
    MemLpLoc 2 Ω A μ :=
  hA.memLpLoc_finrank.mono_exponent (by exact_mod_cast hd)

/-- The translate `x ↦ A (x + b)` of a rough potential is a rough potential. -/
theorem comp_add_right {b : E} (hA : S.IsRoughPotential Ω A μ)
    (hΩ : MapsTo (· + b) (Ω' : Set E) Ω) : S.IsRoughPotential Ω' (fun x => A (x + b)) μ :=
  MemW1pLoc.comp_add_right hA hΩ

/-- The dilate `A_c(x) = c A(c x)` of a rough potential is a rough potential. -/
theorem dilate {c : ℝ} (hA : S.IsRoughPotential Ω A μ)
    (hΩ : MapsTo (c • ·) (Ω' : Set E) Ω) :
    S.IsRoughPotential Ω' (fun x => c • A (c • x)) μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul]
    exact isRoughPotential_zero
  rw [isRoughPotential_iff]
  simpa only [Pi.smul_def] using (MemW1pLoc.comp_smul hA hc hΩ).const_smul c

end IsRoughPotential

/-- Potentials that are `C¹` on `Ω` are rough potentials. -/
theorem _root_.ContDiffOn.isRoughPotential [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] (hA : ContDiffOn ℝ 1 A Ω) : S.IsRoughPotential Ω A μ :=
  hA.memW1pLoc

/-- The weak curvature is almost everywhere strongly measurable. -/
theorem HasCurvatureOn.aestronglyMeasurable [FiniteDimensional ℝ E]
    (h : S.HasCurvatureOn Ω A F μ) : AEStronglyMeasurable F (μ.restrict Ω) := by
  obtain ⟨D, hD, hFD⟩ := h
  have hD' := hD.locallyIntegrableOn_deriv.aestronglyMeasurable
  have ha := hD.locallyIntegrableOn.aestronglyMeasurable
  exact (aestronglyMeasurable_curvatureOfFDeriv ha hD').congr hFD.symm

/-- **The curvature of a rough potential lies in `L^{d/2}_loc`**, in dimension `d`. The bracket
`[A, A]` is locally `L^{d/2}` because `W^{1,d/2}_loc ⊆ L^d_loc`. -/
theorem HasCurvatureOn.memLpLoc [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    (h : S.HasCurvatureOn Ω A F μ) (hA : S.IsRoughPotential Ω A μ) :
    MemLpLoc (finrank ℝ E / 2) Ω F μ := by
  obtain ⟨D, hD, hFD⟩ := h
  have := ENNReal.HolderTriple.div_two (finrank ℝ E)
  have hDp := memLpLoc_iff.1 (MemW1pLoc.memLpLoc_of_hasWeakFDerivOn hA hD)
  have hAd := memLpLoc_iff.1 hA.memLpLoc_finrank
  exact MemLpLoc.congr_ae (memLpLoc_iff.2 fun K hKΩ hK =>
    memLp_curvatureOfFDeriv (hAd K hKΩ hK) (hDp K hKΩ hK)) hFD.symm

/-- The curvature of a rough potential is locally square integrable in dimension `d ≥ 4`. -/
theorem HasCurvatureOn.memLpLoc_two [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    (h : S.HasCurvatureOn Ω A F μ) (hA : S.IsRoughPotential Ω A μ)
    (hd : 4 ≤ finrank ℝ E) : MemLpLoc 2 Ω F μ :=
  (h.memLpLoc hA).mono_exponent (ENNReal.two_le_natCast_div_two_iff.2 hd)

end TauCeti.CompactMatrixStructureGroup
