/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Evaluation
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.LineReduction
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Surjective
import TauCeti.Geometry.Manifold.Complex.EulerClass
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Existence
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ModelFiber
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Divisor.Degree
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.ModelFiber
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Trivial.Index
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive

/-!
# The Riemann–Roch index formula on a Riemann surface of Euler characteristic two

Let `M` be a compact connected Riemann surface with `χ(M) = 2`, that is a Riemann sphere, and let
`D` be a smooth real Cauchy–Riemann operator on a smooth complex vector bundle `E → M` of complex
rank `n`, realized as `D : W^{1,p}(M, E) → Lᵖ(M, Λ^{0,1} ⊗ E)`, `1 < p < ∞`
(`TauCeti.IsRealCauchyRiemannOperator.sobolevL`). This file proves the Riemann–Roch formula
(McDuff–Salamon, Theorem C.1.10 (ii))

`ind D = n χ(M) + 2 c₁(E)[M] = 2 n + 2 c₁(E)[M]`,

on line bundles, `ind D = 2 (d + 1)` for `d = c₁(L)[M]`
(`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_two_mul_succ_of_eulerChar_eq_two`),
and on bundles of every rank
(`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_two_mul_finrank_add_of_eulerChar_eq_two`).
On the holomorphic tangent bundle, `c₁(TM)[M] = χ(M)`
(`TauCeti.evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar`), so every operator has
index `χ(M) + 2 χ(M) = 6`
(`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_tangentSpace_eq_six_of_eulerChar_eq_two`), is
onto (`TauCeti.IsRealCauchyRiemannOperator.sobolevL_tangentSpace_surjective_of_eulerChar_pos`) and
has a kernel of real dimension `6`.

The proof does not twist the operator at points. It combines the two bounds on line bundles that
come from counting zeros with the additivity of the index:

* **Degree `-1`.** On a line bundle of degree `d`, the index is at most `2 max(d + 1, 0)`
  (`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_le`), and `D` is onto as soon as
  `d + χ(M) > 0`, by the zero count for the formal adjoint
  (`TauCeti.IsRealCauchyRiemannOperator.`
  `sobolevL_surjective_of_evalFundamentalClass_add_eulerChar_pos`). For `d = -1` and `χ(M) = 2`
  both bounds say that the index is `0`.
* **Shifting the degree.** For line bundles `L` and `O`, the direct sum `L ⊕ O` has index
  `ind L + ind O` (`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_prod_of_atlas`) and first
  Chern class `c₁(L) + c₁(O)` (`TauCeti.firstChernClass_prod_eq_add`). It splits off a trivial line,
  `L ⊕ O ≅ ℂ ⊕ L'` with `c₁(L') = c₁(L) + c₁(O)`, and its index is `ind ∂bar + ind L'`
  (`TauCeti.IsRealCauchyRiemannOperator.exists_lineSubbundle_index_sobolevL`), where
  `ind ∂bar = χ(M) = 2` (`TauCeti.RiemannSurface.index_sobolevL_dbarFunction_eq_eulerChar`).
  So `ind L + ind O = 2 + ind L'`.
* **Induction.** Every Riemann surface carries the line bundles `𝒪(∓y)` of degree `∓1`
  (`TauCeti.divisorCore`, `TauCeti.evalFundamentalClass_complexEulerClass_divisorCore`). Taking
  `O = 𝒪(-y)`, of index `0`, gives `ind L = 2 + ind L'` with `deg L' = deg L - 1`, which proves
  the formula for all degrees `≥ -1` by induction from `-1`. Taking `O = 𝒪(y)`, of index `4` by
  the case just proved, gives `ind L + 4 = 2 + ind L'` with `deg L' = deg L + 1`, which proves it
  for all degrees `≤ -1` by induction downwards. Since the index is invariant under changes of the
  operator and of the atlas, the induction runs over all smooth line bundles of a given degree at
  once.

The line `L'` of the splitting has model fibre `Fin 1 → ℂ`. Reading it with model fibre `ℂ`
changes neither its Euler class (`TauCeti.complexEulerClass_eq_of_fiberwise`) nor the index of its
operators (`TauCeti.IsRealCauchyRiemannOperator.`
`index_sobolevL_eq_of_continuousLinearMapAt_trivializationAt`).

The formula on the sphere is what embedded spheres in four-manifolds need: for the normal bundle
of degree `d ≥ -1` it supplies the hypothesis `2 (d + 1) ≤ ind D` of the automatic regularity
results of `TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Evaluation` and of the
incidence sign (`TauCeti.IsRealCauchyRiemannOperator.`
`incidenceSign_of_isComplexLinearOperator_of_le_index`). On a surface of positive genus no line
bundle has its index pinned down by these two bounds, since `d + χ(M) > 0` and `d ≤ -1` are
incompatible; the general formula needs the point-twist comparison `ind D_{L(x)} = ind D_L + 2`
between an operator on `L` and one on its twist `L(x)` at a point `x`.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_two_mul_succ_of_eulerChar_eq_two`:
  `ind D = 2 (c₁(L)[M] + 1)` on a line bundle `L` over a Riemann surface with `χ(M) = 2`.
* `TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_two_mul_finrank_add_of_eulerChar_eq_two`:
  `ind D = 2 rank E + 2 c₁(E)[M]` on a bundle `E` of any rank.
* `TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_tangentSpace_eq_six_of_eulerChar_eq_two`,
  `TauCeti.IsRealCauchyRiemannOperator.sobolevL_tangentSpace_surjective_of_eulerChar_pos` and
  `TauCeti.IsRealCauchyRiemannOperator.`
  `finrank_ker_sobolevL_tangentSpace_eq_six_of_eulerChar_eq_two`:
  on the tangent bundle, `ind D = 6`, the cokernel vanishes and the kernel has dimension `6`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Theorem C.1.10 and its proof.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set Topology
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold RealInnerProductSpace

namespace TauCeti

open SmoothAlmostComplexStructure

namespace IsRealCauchyRiemannOperator

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The index formula and the reduction to a line -/

variable (M) in
/-- The index formula `ind D = 2 (d + 1)` for every smooth real Cauchy–Riemann operator on every
smooth complex line bundle of degree `d` over `M`, for every atlas and every `1 < p < ∞`. -/
private def IndexFormula (d : ℤ) : Prop :=
  ∀ (L : M → Type) [TopologicalSpace (TotalSpace ℂ L)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, Module ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [∀ x, IsTopologicalAddGroup (L x)] [∀ x, ContinuousSMul ℝ (L x)]
    [∀ x, ContinuousSMul ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L]
    [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M ℂ L)
    (D : (Π x : M, L x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x)
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    1 < p → p ≠ ⊤ →
    ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down = d →
    (hD.sobolevL A hDs volume p).index = 2 * (d + 1)

/-- **Degree `-1`.** On a Riemann surface with `χ(M) = 2`, every operator on a line bundle of
degree `-1` has index `0`: its kernel is zero by the zero count, and it is onto by the vanishing
theorem. -/
private theorem indexFormula_neg_one (hχ : eulerChar M = 2) : IndexFormula M (-1) := by
  intro L _ _ _ _ _ _ _ _ _ _ _ _ _ A D hD hDs p _ hp hp_top hd
  have hle := index_sobolevL_le A hD hDs hd hp
  have hsurj :=
    sobolevL_surjective_of_evalFundamentalClass_add_eulerChar_pos A hD hDs hp hp_top (by omega)
  have := (isFredholm_sobolevL A hD hDs hp hp_top).finite_ker
  rw [ContinuousLinearMap.index_eq_finrank_sub,
    LinearMap.finrank_quotient_range_eq_zero_of_surjective hsurj] at hle ⊢
  omega

omit [ConnectedSpace M] in
/-- A line bundle with model fibre `Fin 1 → ℂ`, such as a line subbundle, satisfies the index
formula of its degree: read with model fibre `ℂ`, it has the same Euler class, and its operators
have the same indices. -/
private theorem index_sobolevL_eq_of_indexFormula {W : M → Type}
    [TopologicalSpace (TotalSpace (Fin 1 → ℂ) W)] [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
    [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    [∀ x, ContinuousSMul ℂ (W x)] [FiberBundle (Fin 1 → ℂ) W] [VectorBundle ℂ (Fin 1 → ℂ) W]
    [VectorBundle ℝ (Fin 1 → ℂ) W] [ContMDiffVectorBundle ∞ (Fin 1 → ℂ) W 𝓘(ℝ, ℂ)]
    (C : FiniteBundleAtlas ℂ M (Fin 1 → ℂ) W)
    {DW : (Π x : M, W x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] W x}
    (hDW : IsRealCauchyRiemannOperator (Fin 1 → ℂ) (ofComplexManifold ℂ M) DW)
    (hDWs : ContMDiffCovariantDerivativeOn (Fin 1 → ℂ) ∞ DW univ) {d : ℤ}
    (hIH : IndexFormula M d) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hd : ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      (lineFirstChernClass (Fin 1 → ℂ) W (Module.finrank_fin_fun ℂ))).down = d) :
    (hDW.sobolevL C hDWs volume p).index = 2 * (d + 1) := by
  let e := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ
  let : TopologicalSpace (TotalSpace ℂ W) := totalSpaceModelFiberInduced (Fin 1 → ℂ) ℂ W
  have hi := isInducing_totalSpaceModelFiberInduced (Fin 1 → ℂ) ℂ W
  let : FiberBundle ℂ W := FiberBundle.ofModelFiberHomeomorph (Fin 1 → ℂ) e.toHomeomorph hi
  have : VectorBundle ℝ ℂ W := VectorBundle.ofModelFiberContinuousLinearEquiv (Fin 1 → ℂ) e hi
  have : VectorBundle ℂ ℂ W := VectorBundle.ofModelFiberContinuousLinearEquiv
    (Fin 1 → ℂ) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ) hi
  have : ContMDiffVectorBundle ∞ ℂ W 𝓘(ℝ, ℂ) :=
    ContMDiffVectorBundle.ofModelFiberContinuousLinearEquiv e hi
  have hDW' := hDW.ofModelFiberContinuousLinearEquiv e hi
  have hDWs' := hDWs.ofModelFiberContinuousLinearEquiv e hi DW
  obtain ⟨A'⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := ℂ) (V := W)
  rw [← index_sobolevL_eq_of_continuousLinearMapAt_trivializationAt hDW hDWs hDW' hDWs' volume
    (e : (Fin 1 → ℂ) →L[ℝ] ℂ)
    (fun x₀ x _ ↦
      FiberBundle.trivializationAt_ofModelFiberContinuousLinearEquiv_continuousLinearMapAt
        (Fin 1 → ℂ) e hi x₀ x) C A' hp_top]
  refine hIH W A' DW hDW' hDWs' p hp hp_top ?_
  rwa [complexEulerClass_eq_of_fiberwise (Module.finrank_fin_fun ℂ (n := 1)) (finrank_self ℂ)
    (φ := fun b ↦ ContinuousLinearEquiv.refl ℂ (W b))
    ((totalSpaceModelFiberHomeomorph (Fin 1 → ℂ) W hi).continuous.congr fun v ↦ by simp),
    ← lineFirstChernClass_def]

/-- **Splitting off a line.** If the index formula holds in degree `d`, then every operator on a
complex bundle `E` of rank `n + 1` with `c₁(E)[M] = d` has index `n χ(M) + 2 (d + 1)`: the bundle
splits as `ℂⁿ ⊕ L'` with `L'` a line of degree `d`
(`TauCeti.IsRealCauchyRiemannOperator.exists_lineSubbundle_index_sobolevL`), and `∂bar` on
functions has index `χ(M)`. -/
private theorem index_sobolevL_eq_of_finrank_eq_succ_of_indexFormula {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℝ F] [FiniteDimensional ℂ F]
    {V : M → Type} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
    {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ) {n : ℕ} (hn : finrank ℂ F = n + 1) {d : ℤ}
    (hIH : IndexFormula M d) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hd : ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M) (firstChernClass F V)).down = d) :
    (hD.sobolevL A hDs volume p).index = n * eulerChar M + 2 * (d + 1) := by
  obtain ⟨L', hL', hc, D', hD', hD's, hind⟩ :=
    exists_lineSubbundle_index_sobolevL hn A hD hDs hp hp_top
  let := subbundleTopology F (F' := Fin 1 → ℂ) L'
  let := hL'.fiberBundle
  let := hL'.vectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) fun x ↦ L' x
  let := hL'.contMDiffVectorBundle
  let := VectorBundle.continuousSMul ℝ (Fin 1 → ℂ) fun x ↦ L' x
  let := VectorBundle.continuousSMul ℂ (Fin 1 → ℂ) fun x ↦ L' x
  obtain ⟨B₀⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := ℂ) (V := Trivial M ℂ)
  obtain ⟨C⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := Fin 1 → ℂ) (V := fun x ↦ L' x)
  rw [hind B₀ C, RiemannSurface.index_sobolevL_dbarFunction_eq_eulerChar B₀ hp hp_top,
    index_sobolevL_eq_of_indexFormula C hD' hD's hIH hp hp_top (by rw [hc, hd])]

/-! ### Line bundles -/

section Line

variable {L : M → Type} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, Module ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [∀ x, IsTopologicalAddGroup (L x)] [∀ x, ContinuousSMul ℝ (L x)]
  [∀ x, ContinuousSMul ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

local instance instVectorBundleRealSphereIndexLine : VectorBundle ℝ ℂ L :=
  VectorBundle.restrictScalars ℝ ℂ ℂ L

variable [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M ℂ L)
  {D : (Π x : M, L x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}
  (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)

variable {O : M → Type} [TopologicalSpace (TotalSpace ℂ O)] [∀ x, AddCommGroup (O x)]
  [∀ x, Module ℝ (O x)] [∀ x, Module ℂ (O x)] [∀ x, IsScalarTower ℝ ℂ (O x)]
  [∀ x, TopologicalSpace (O x)] [∀ x, IsTopologicalAddGroup (O x)] [∀ x, ContinuousSMul ℝ (O x)]
  [FiberBundle ℂ O] [VectorBundle ℂ ℂ O]

local instance instVectorBundleRealSphereIndexSummand : VectorBundle ℝ ℂ O :=
  VectorBundle.restrictScalars ℝ ℂ ℂ O

variable [ContMDiffVectorBundle ∞ ℂ O 𝓘(ℝ, ℂ)] (AO : FiniteBundleAtlas ℂ M ℂ O)
  {DO : (Π x : M, O x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] O x}
  (hDO : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) DO)
  (hDOs : ContMDiffCovariantDerivativeOn ℂ ∞ DO univ)

omit [∀ x, ContinuousSMul ℂ (L x)] in
include hD hDs hDO hDOs in
/-- **Shifting the degree.** For line bundles `L` and `O` of degrees `d` and `e`, if the index
formula holds in degree `d + e`, then `ind L + ind O = χ(M) + 2 (d + e + 1)`: the direct sum
`L ⊕ O` has index `ind L + ind O`, and splits as `ℂ ⊕ L'` with `L'` of degree `d + e`. -/
private theorem index_add_index_eq {d e : ℤ} (hIH : IndexFormula M (d + e)) (hp : 1 < p)
    (hp_top : p ≠ ⊤)
    (hd : ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down = d)
    (he : ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      (complexEulerClass ℂ O (r := 0) (finrank_self ℂ))).down = e) :
    (hD.sobolevL A hDs volume p).index + (hDO.sobolevL AO hDOs volume p).index =
      eulerChar M + 2 * (d + e + 1) := by
  obtain ⟨B⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := ℂ × ℂ) (V := L ×ᵇ O)
  rw [← index_sobolevL_prod_of_atlas hD hDO hDs hDOs p A AO B hp hp_top,
    index_sobolevL_eq_of_finrank_eq_succ_of_indexFormula B (hD.prod hDO) (hDs.sectionProdMap hDOs)
      (n := 1) (by simp) hIH hp hp_top ?_, Nat.cast_one, one_mul]
  -- The degree of `L ⊕ O` is `c₁(L)[M] + c₁(O)[M] = d + e`.
  simp [firstChernClass_prod_eq_add, firstChernClass_eq_lineFirstChernClass (finrank_self ℂ),
    lineFirstChernClass_def, hd, he]

/-- **The induction step.** If the index formula holds in degree `k`, it holds in degree `k - s`
for the degree `s = ±1` of the line bundle `𝒪(±y)` of a signed point, provided it holds for
`𝒪(±y)` itself. -/
private theorem indexFormula_sub_divisorDegree (hχ : eulerChar M = 2) (y : M) (b : Bool)
    {k : ℤ} (hk : IndexFormula M k) (hb : IndexFormula M (divisorDegree [(y, b)])) :
    IndexFormula M (k - divisorDegree [(y, b)]) := by
  intro L _ _ _ _ _ _ _ _ _ _ _ _ _ A D hD hDs p _ hp hp_top hd
  have : VectorBundle ℝ ℂ (divisorCore [(y, b)]).Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ _
  obtain ⟨AO⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := ℂ)
    (V := (divisorCore [(y, b)]).Fiber)
  obtain ⟨DO, hDO, hDOs⟩ := exists_isRealCauchyRiemannOperator_contMDiffCovariantDerivativeOn
    (ofComplexManifold ℂ M) (F := ℂ) (V := (divisorCore [(y, b)]).Fiber) (n := ⊤) (k := ∞)
    (by simp)
  have he := evalFundamentalClass_complexEulerClass_divisorCore [(y, b)]
  have hsum := index_add_index_eq A hD hDs AO hDO hDOs (by rwa [sub_add_cancel]) hp hp_top hd he
  rw [hb _ AO DO hDO hDOs p hp hp_top he, hχ] at hsum
  linarith

/-- **The index formula in every degree** on a Riemann surface with `χ(M) = 2`, by induction from
degree `-1` in both directions. -/
private theorem indexFormula (hχ : eulerChar M = 2) (d : ℤ) : IndexFormula M d := by
  obtain ⟨y⟩ : Nonempty M := inferInstance
  -- `𝒪(-y)` lowers the degree by one, `𝒪(y)` raises it.
  have hneg : divisorDegree [(y, false)] = -1 := by simp
  have hpos : divisorDegree [(y, true)] = 1 := by simp
  have hsucc {k : ℤ} (hk : IndexFormula M k) : IndexFormula M (k + 1) := by
    simpa [hneg] using indexFormula_sub_divisorDegree hχ y false hk (hneg ▸ indexFormula_neg_one hχ)
  have hone : IndexFormula M 1 := by simpa using hsucc (hsucc (indexFormula_neg_one hχ))
  refine Int.inductionOn' d (-1) (indexFormula_neg_one hχ) (fun k _ ↦ hsucc) fun k _ hk ↦ ?_
  simpa [hpos] using indexFormula_sub_divisorDegree hχ y true hk (hpos ▸ hone)

include hD hDs in
/-- **The Riemann–Roch formula for line bundles over the sphere** (McDuff–Salamon, Theorem
C.1.10 (ii), in genus zero). On a compact connected Riemann surface `M` with `χ(M) = 2`, the
realization `D : W^{1,p}(M, L) → Lᵖ(M, Λ^{0,1} ⊗ L)`, `1 < p < ∞`, of a smooth real Cauchy–Riemann
operator on a complex line bundle `L` of degree `d = c₁(L)[M]` has index `2 (d + 1)`. -/
theorem index_sobolevL_eq_two_mul_succ_of_eulerChar_eq_two (hχ : eulerChar M = 2)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {d : ℤ}
    (hd : ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down = d) :
    (hD.sobolevL A hDs volume p).index = 2 * (d + 1) :=
  indexFormula hχ d L A D hD hDs p hp hp_top hd

end Line

/-! ### Bundles of any rank -/

section Rank

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealSphereIndexRank : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

local instance instFiniteDimensionalComplexSphereIndexRank : FiniteDimensional ℂ F :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ F

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)

include hD hDs in
/-- **The Riemann–Roch formula over the sphere** (McDuff–Salamon, Theorem C.1.10 (ii), in genus
zero). On a compact connected Riemann surface `M` with `χ(M) = 2`, the realization
`D : W^{1,p}(M, E) → Lᵖ(M, Λ^{0,1} ⊗ E)`, `1 < p < ∞`, of a smooth real Cauchy–Riemann operator on
a complex vector bundle `E` of complex rank `n` has index `n χ(M) + 2 c₁(E)[M] = 2 n + 2 c₁(E)[M]`.
-/
theorem index_sobolevL_eq_two_mul_finrank_add_of_eulerChar_eq_two (hχ : eulerChar M = 2)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD.sobolevL A hDs volume p).index = 2 * finrank ℂ F +
      2 * ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M) (firstChernClass F V)).down := by
  by_cases h0 : finrank ℂ F = 0
  · rw [index_sobolevL_eq_zero_of_finrank_eq_zero A hD hDs volume p h0,
      firstChernClass_eq_zero_of_finrank_eq_zero h0, h0]
    simp
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [index_sobolevL_eq_of_finrank_eq_succ_of_indexFormula A hD hDs hn (indexFormula hχ _) hp
    hp_top rfl, hχ, hn]
  push_cast
  ring

end Rank

/-! ### The tangent bundle -/

section Tangent

local instance instVectorBundleRealSphereIndexTangent :
    VectorBundle ℝ ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type) :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

local instance instContMDiffVectorBundleRealSphereIndexTangent :
    ContMDiffVectorBundle ∞ ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type) 𝓘(ℝ, ℂ) :=
  ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
    (inferInstance : ContMDiffVectorBundle ∞ ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type) 𝓘(ℂ, ℂ))

variable (A : FiniteBundleAtlas ℂ M ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type))
  {D : (Π x : M, TangentSpace 𝓘(ℂ, ℂ) x) →
    Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℂ, ℂ) x}
  (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)

include hD hDs in
/-- **The index on the tangent bundle of the sphere.** On a compact connected Riemann surface `M`
with `χ(M) = 2`, the realization `D : W^{1,p}(M, TM) → Lᵖ(M, Λ^{0,1} ⊗ TM)`, `1 < p < ∞`, of a
smooth real Cauchy–Riemann operator on the holomorphic tangent bundle has index
`χ(M) + 2 c₁(TM)[M] = 2 + 2 · 2 = 6`, since `c₁(TM)[M] = χ(M)`. -/
theorem index_sobolevL_tangentSpace_eq_six_of_eulerChar_eq_two (hχ : eulerChar M = 2)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD.sobolevL A hDs volume p).index = 6 := by
  rw [index_sobolevL_eq_two_mul_succ_of_eulerChar_eq_two A hD hDs hχ hp hp_top
    (evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar.trans hχ)]
  norm_num

include hD hDs in
/-- **The cokernel on the tangent bundle vanishes.** On a compact connected Riemann surface `M`
with `χ(M) > 0`, the realization `D : W^{1,p}(M, TM) → Lᵖ(M, Λ^{0,1} ⊗ TM)`, `1 < p < ∞`, of a
smooth real Cauchy–Riemann operator on the holomorphic tangent bundle is onto, since
`c₁(TM)[M] + χ(M) = 2 χ(M) > 0`. -/
theorem sobolevL_tangentSpace_surjective_of_eulerChar_pos (hχ : 0 < eulerChar M) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    Function.Surjective (hD.sobolevL A hDs volume p) :=
  sobolevL_surjective_of_evalFundamentalClass_add_eulerChar_pos A hD hDs hp hp_top
    (by rw [evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar]; omega)

include hD hDs in
/-- **The kernel on the tangent bundle of the sphere.** On a compact connected Riemann surface `M`
with `χ(M) = 2`, the kernel of the realization `D : W^{1,p}(M, TM) → Lᵖ(M, Λ^{0,1} ⊗ TM)`,
`1 < p < ∞`, of a smooth real Cauchy–Riemann operator on the holomorphic tangent bundle has real
dimension `6`: its index is `6` and its cokernel vanishes. -/
theorem finrank_ker_sobolevL_tangentSpace_eq_six_of_eulerChar_eq_two (hχ : eulerChar M = 2)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    finrank ℝ (hD.sobolevL A hDs volume p).ker = 6 := by
  have h := index_sobolevL_tangentSpace_eq_six_of_eulerChar_eq_two A hD hDs hχ hp hp_top
  have hsurj := sobolevL_tangentSpace_surjective_of_eulerChar_pos A hD hDs (by omega) hp hp_top
  rw [ContinuousLinearMap.index_eq_finrank_sub,
    LinearMap.finrank_quotient_range_eq_zero_of_surjective hsurj] at h
  omega

end Tangent

end IsRealCauchyRiemannOperator

end TauCeti
