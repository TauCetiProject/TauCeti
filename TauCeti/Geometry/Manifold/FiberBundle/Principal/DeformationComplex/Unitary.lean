/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.Center
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Pushforward
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Center
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Betti
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective

/-!
# The deformation complex of a unitary bundle and its determinant

Let `P → B` be a smooth principal `U(n)`-bundle, `n ≠ 0`, of any degree, and let `A` be a connection
form on `P`. The Lie algebra splits as `𝔲(n) = iℝ · 1 ⊕ 𝔰𝔲(n)` into scalar and trace-free matrices,
and `U(n)` is connected, so its adjoint action fixes the scalars. This file specialises the
splitting of `TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Center` to
`U(n)`, with any structure of a finite-dimensional real Lie group on the topological group `U(n)`.

* **The first cohomology keeps a central part.** When `H¹_A(B; ad P)` is finite-dimensional,
  `dim H¹_A(B; ad P) = dim H¹_dR(B) + dim H¹_A(𝔰𝔲(n), P)`
  (`TauCeti.PrincipalBundle.finrank_adCohomologyOne_unitaryGroup`), so over a closed connected
  oriented surface of genus `g` the central part contributes `2g`
  (`TauCeti.PrincipalBundle.finrank_adCohomologyOne_unitaryGroup_eq_two_mul_genus_add`).
* **Fixing the determinant removes it.** Let `f : P → Q` be a smooth map to a principal
  `U(1)`-bundle, equivariant along `det`, such as the determinant bundle. Two connection forms `A`
  and `A'` have the same determinant connection on `Q` exactly when `A - A'` is trace-free,
  `p_𝔷 (A - A') = 0` (`pushforwardForm_detCircle_eq_iff_adCenterProjection_sub_eq_zero`, in the
  namespace `TauCeti.PrincipalBundle`). So the
  connection forms with the determinant connection of `A` form the affine space
  `A + Ω¹(B; P ×_Ad 𝔰𝔲(n))`, whose closed directions have classes in the second summand
  `H¹_A(𝔰𝔲(n), P)` (`TauCeti.PrincipalBundle.mem_adDerivedCohomologyOne_iff`).
* **The central obstruction does not vanish.** Over a closed connected oriented surface the
  linearised curvature `d_A : Ω¹(B; ad P) → Ω²(B; ad P)` is not surjective for any connection form
  (`TauCeti.PrincipalBundle.range_adCovariantExtDeriv_ne_top_unitaryGroup`), because its central
  part is exact. This is the reason for using the affine space of two-forms with central part in
  `F^𝔷_A + d Ω¹(B; 𝔷_P)` (`TauCeti.PrincipalBundle.adCenterCurvatureLevel`) as the codomain of the
  curvature near a connection with constant central curvature.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 and §9 (bundles of nonzero degree and fixed
  determinants).
-/

public section

noncomputable section

open Bundle Function Manifold Module
open Matrix.UnitaryGroup (detCircle detCircleSmoothHom)
open MulOpposite (op)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold Matrix.Norms.L2Operator

namespace TauCeti.PrincipalBundle

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

section General

variable {n : Type*} [Fintype n] [DecidableEq n]
  {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU] [FiniteDimensional ℝ EU]
  {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU} [IU.Boundaryless]
  [ChartedSpace HU (Matrix.unitaryGroup n ℂ)] [LieGroup IU ∞ (Matrix.unitaryGroup n ℂ)]
  {B : Type*} {P : B → Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [TopologicalSpace (TotalSpace (Matrix.unitaryGroup n ℂ) P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle (Matrix.unitaryGroup n ℂ) P] [∀ b, MulAction (Matrix.unitaryGroup n ℂ)ᵐᵒᵖ (P b)]
  [PrincipalBundle (Matrix.unitaryGroup n ℂ) P]
  [ContMDiffFiberBundle ∞ (Matrix.unitaryGroup n ℂ) P IB IU]
  {β : EU →L[ℝ] EU →L[ℝ] EU}
  (hβ : ∀ a b : GroupLieAlgebra IU (Matrix.unitaryGroup n ℂ), β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IU)
    (ManifoldTotalSpace (Matrix.unitaryGroup n ℂ) P) EU 1}
  (hA : IsConnectionForm A)

/-- **The first cohomology of a unitary bundle keeps the central part `H¹_dR(B)`**:
`dim H¹_A(B; ad P) = dim H¹_dR(B) + dim H¹_A(𝔰𝔲(n), P)` for a connection form `A` on a principal
`U(n)`-bundle, `n ≠ 0`, when `H¹_A(B; ad P)` is finite-dimensional. -/
theorem finrank_adCohomologyOne_unitaryGroup [Nonempty n]
    [FiniteDimensional ℝ (adCohomologyOne hβ hA)] :
    finrank ℝ (adCohomologyOne hβ hA) =
      finrank ℝ (deRhamCohomology IB B 1) + finrank ℝ (adDerivedCohomologyOne hβ hA) := by
  rw [finrank_adCohomologyOne_eq_mul_add hβ hA fun g _ hX ↦
    Lie.adjointContinuousLinearMap_apply_eq_self_of_mem_center g hX,
    finrank_centerSubmodule_unitaryGroup, one_mul]

/-- **The linearised curvature of a unitary bundle over a closed oriented surface is not
surjective**, for any connection form `A`: the closed central two-forms with nonzero integral are
not covariant derivatives `d_A b`. -/
theorem range_adCovariantExtDeriv_ne_top_unitaryGroup [Nonempty n] [FiniteDimensional ℝ EB]
    [T2Space B] [CompactSpace B] [ConnectedSpace B] (o : Manifold.Orientation IB B (Fin 2)) :
    LinearMap.range (adCovariantExtDeriv hβ hA) ≠ ⊤ :=
  have : Nontrivial (Lie.centerSubmodule IU (Matrix.unitaryGroup n ℂ)) :=
    Module.nontrivial_of_finrank_eq_succ finrank_centerSubmodule_unitaryGroup
  have : Nontrivial (deRhamCohomology IB B 2) :=
    Module.nontrivial_of_finrank_eq_succ (finrank_deRhamCohomology_top o)
  range_adCovariantExtDeriv_ne_top_of_forall_adjoint hβ hA fun g _ hX ↦
    Lie.adjointContinuousLinearMap_apply_eq_self_of_mem_center g hX

variable {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)]
  [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] {f : ∀ b, P b → Q b}
  {hf : ContMDiff (IB.prod IU) (IB.prod (𝓡 1)) ∞
    (fiberwiseMap (F := Matrix.unitaryGroup n ℂ) (F' := Circle) f)}

omit [IB.Boundaryless] [IU.Boundaryless] in
include hA in
/-- **Fixing the determinant connection is fixing the central part.** Let `f : P → Q` be a smooth
map from a principal `U(n)`-bundle to a principal `U(1)`-bundle which is equivariant along the
determinant. Two connection forms `A` and `A'` on `P` have the same pushforward along `f`, their
determinant connection, exactly when the tensorial one-form `A - A'` has values in `𝔰𝔲(n)`. -/
theorem pushforwardForm_detCircle_eq_iff_adCenterProjection_sub_eq_zero
    (hfφ : ∀ b (p : P b) (g : Matrix.unitaryGroup n ℂ), f b (op g • p) = op (detCircle g) • f b p)
    {A' : SmoothForm (IB.prod IU)
      (ManifoldTotalSpace (Matrix.unitaryGroup n ℂ) P) EU 1}
    (hA' : IsConnectionForm A') :
    pushforwardForm IU (𝓡 1) f hf detCircle A = pushforwardForm IU (𝓡 1) f hf detCircle A' ↔
      adCenterProjection (Matrix.unitaryGroup n ℂ) P IB IU 1
        ⟨_, mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA')⟩ = 0 :=
  pushforwardForm_eq_iff_adCenterProjection_sub_eq_zero hA
    Matrix.UnitaryGroup.contMDiff_detCircle hfφ
    (fun _ ↦ centerProjection_unitaryGroup_eq_zero_iff_groupLieAlgebraMap.symm) hA'

omit [IB.Boundaryless] [IU.Boundaryless] in
include hA in
/-- For a one-form `c` with central values, `A + η` has the determinant connection of `A + c`
exactly when the central part of `η` is `c`. -/
theorem pushforwardForm_detCircle_add_eq_iff_adCenterProjection_eq
    (hfφ : ∀ b (p : P b) (g : Matrix.unitaryGroup n ℂ), f b (op g • p) = op (detCircle g) • f b p)
    {c : adTensorialForms (Matrix.unitaryGroup n ℂ) P IB IU 1}
    (hc : adCenterProjection (Matrix.unitaryGroup n ℂ) P IB IU 1 c = c)
    (η : adTensorialForms (Matrix.unitaryGroup n ℂ) P IB IU 1) :
    pushforwardForm IU (𝓡 1) f hf detCircle (A + (η : SmoothForm _ _ EU 1)) =
        pushforwardForm IU (𝓡 1) f hf detCircle (A + (c : SmoothForm _ _ EU 1)) ↔
      adCenterProjection (Matrix.unitaryGroup n ℂ) P IB IU 1 η = c :=
  pushforwardForm_add_eq_iff_adCenterProjection_eq hA
    Matrix.UnitaryGroup.contMDiff_detCircle hfφ
    (fun _ ↦ centerProjection_unitaryGroup_eq_zero_iff_groupLieAlgebraMap.symm) hc η

omit [IB.Boundaryless] [IU.Boundaryless] in
include hA in
/-- `A + η` has the determinant connection of `A` exactly when `η` is trace-free, that is when its
central part vanishes. -/
theorem pushforwardForm_detCircle_add_eq_self_iff_adCenterProjection_eq_zero
    (hfφ : ∀ b (p : P b) (g : Matrix.unitaryGroup n ℂ), f b (op g • p) = op (detCircle g) • f b p)
    (η : adTensorialForms (Matrix.unitaryGroup n ℂ) P IB IU 1) :
    pushforwardForm IU (𝓡 1) f hf detCircle (A + (η : SmoothForm _ _ EU 1)) =
        pushforwardForm IU (𝓡 1) f hf detCircle A ↔
      adCenterProjection (Matrix.unitaryGroup n ℂ) P IB IU 1 η = 0 := by
  have h := pushforwardForm_detCircle_add_eq_iff_adCenterProjection_eq (hf := hf) hA hfφ
    (c := 0) (map_zero _) η
  rwa [ZeroMemClass.coe_zero, add_zero] at h

end General

/-! ### Surfaces -/

section Surface

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU] [FiniteDimensional ℝ EU]
  {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU} [IU.Boundaryless]
  [ChartedSpace HU (Matrix.unitaryGroup n ℂ)] [LieGroup IU ∞ (Matrix.unitaryGroup n ℂ)]
  {B : Type} {P : B → Type*}
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B] [T2Space B] [CompactSpace B]
  [ConnectedSpace B]
  [TopologicalSpace (TotalSpace (Matrix.unitaryGroup n ℂ) P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle (Matrix.unitaryGroup n ℂ) P] [∀ b, MulAction (Matrix.unitaryGroup n ℂ)ᵐᵒᵖ (P b)]
  [PrincipalBundle (Matrix.unitaryGroup n ℂ) P]
  [ContMDiffFiberBundle ∞ (Matrix.unitaryGroup n ℂ) P 𝓘(ℝ, EB) IU]
  {β : EU →L[ℝ] EU →L[ℝ] EU}
  (hβ : ∀ a b : GroupLieAlgebra IU (Matrix.unitaryGroup n ℂ), β a b = ⁅a, b⁆)
  {A : SmoothForm (𝓘(ℝ, EB).prod IU)
    (ManifoldTotalSpace (Matrix.unitaryGroup n ℂ) P) EU 1}

/-- **The first cohomology of a unitary bundle over a closed surface of genus `g`** keeps a central
part of dimension `2g`, in every degree of the bundle: when `H¹_A(B; ad P)` is finite-dimensional,
`dim H¹_A(B; ad P) = 2g + dim H¹_A(𝔰𝔲(n), P)`. The second summand consists of the classes which fix
the determinant connection to first order. -/
theorem finrank_adCohomologyOne_unitaryGroup_eq_two_mul_genus_add
    (o : Manifold.Orientation 𝓘(ℝ, EB) B (Fin 2))
    (hA : IsConnectionForm A) [FiniteDimensional ℝ (adCohomologyOne hβ hA)] :
    haveI := FiniteCWType.of_isManifold B 𝓘(ℝ, EB)
    finrank ℝ (adCohomologyOne hβ hA) =
      2 * RiemannSurface.genus B + finrank ℝ (adDerivedCohomologyOne hβ hA) := by
  rw [finrank_adCohomologyOne_unitaryGroup hβ hA,
    o.finrank_deRhamCohomology_one_eq_two_mul_genus (o.card_eq.symm.trans (Fintype.card_fin 2))]

end Surface

end TauCeti.PrincipalBundle
