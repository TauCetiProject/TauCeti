/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.GradientFlow
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Nonabelian

import TauCeti.Analysis.Calculus.Lojasiewicz.GroupAction
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Geometry.Lie.Adjoint.Derivation
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Torus.Conjugacy
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
import TauCeti.LinearAlgebra.Dual.PosDef

/-!
# Łojasiewicz's inequality for the norm square of a nonabelian moment map

Let a compact Lie group `G`, not necessarily commutative or connected, act smoothly on a
finite-dimensional symplectic manifold `(M, σ)` without boundary, preserving `σ`, with a
coadjoint-equivariant moment map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).
Let `K : 𝔤* → 𝔤` be symmetric, positive definite and `Ad`-equivariant, such as the inverse of an
`Ad`-invariant inner product on `𝔤`, and let `f = ‖μ‖² = ⟨μ, K μ⟩` (`TauCeti.momentNormSq`).
This file proves that `f` satisfies Łojasiewicz's gradient inequality with exponent `3 / 4` near
every point `x₀`:

`c |f x - f x₀| ^ (3 / 4) ≤ ‖grad f x‖` for `x` near `x₀`, for some `c > 0`,

for every continuous Riemannian metric on `M` (`exists_mul_abs_sub_rpow_le_norm_mgradient`), and
in the preferred chart at `x₀`
(`exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm`). As for a torus, it follows that
on a compact `M` the negative gradient flow of `f` converges to a single critical point
(`exists_tendsto_maximalIntegralCurve_neg_mgradient`), that `f` is constant on the connected
components of its critical set (`momentNormSq_eq_of_isPreconnected`), and that the stable stratum
of a compact set of critical points on which `f` is constant strong deformation retracts onto it
(`exists_strong_deformation_retraction_negGradientStableSet`). These declarations are in the
namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`. The statements for an arbitrary metric
assume `M` σ-compact, as compact manifolds are, so that `M` carries a smooth metric preserved by
`G`.

## The reduction to a maximal torus

The inequality for the moment map of a torus is
`TauCeti.SmoothTwoForm.IsMomentMap.exists_mul_abs_sub_rpow_le_norm_mgradient`. Fix a maximal torus
`T` of `G`, with inclusion `ι` and Lie algebra `𝔱`, and the symmetric positive definite
`L : 𝔱* → 𝔱` with `L (ν ∘ dι) = η` whenever `K ν = dι η`
(`LinearMap.exists_symm_posDef_apply_comp_eq`), so that `fT = ⟨μ_T, L μ_T⟩` is the norm square of
the moment map `μ_T = μ ∘ dι` of `T`. Let `S` be the set of points `y` with `K (μ y) ∈ dι 𝔱`.

* **`S` is closed** and **meets every orbit**: every adjoint orbit meets `𝔱`
  (`TauCeti.Lie.IsMaximalTorus.exists_Ad_mem_lieSubalgebraOfSubgroup`), and
  `K (μ (g • x)) = Ad_g (K (μ x))`.
* **On `S`, `f` and `fT` agree to first order.** If `K (μ y) = dι η`, then
  `fT y = μ y (dι η) = f y`, and both differentials at `y` are twice the differential of the
  component of `μ` along `K (μ y) = dι η` (`mvfderiv_momentNormSq_comp_subtype`).
* **Transfer.** For a `G`-invariant metric, `f` and the length of its gradient are `G`-invariant,
  and the inequality for `fT` along `S` gives the inequality for `f` near every point
  (`TauCeti.exists_mul_abs_sub_rpow_le_of_forall_exists_smul_mem`). A compact group acting
  smoothly preserves some smooth metric (`TauCeti.of_forall_riemannianBundle_inner_mfderiv`),
  and the inequality is read in the preferred chart, whose differentials are comparable with
  gradients for every continuous metric.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `mvfderiv_momentNormSq_comp_subtype`: where `K (μ y)` lies in the Lie algebra of a subgroup,
  `‖μ‖²` has the differential of the norm square of the restricted moment map.
* `exists_mul_abs_sub_rpow_le_norm_mgradient_of_inner_mfderiv`: Łojasiewicz's inequality with
  exponent `3 / 4` for the gradient of `‖μ‖²` for a `G`-invariant metric.
* `exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm`: the same inequality in the
  preferred chart.
* `exists_mul_abs_sub_rpow_le_norm_mgradient`: the same inequality for every continuous metric.
* `exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet`: one constant near a compact set on which
  `‖μ‖²` is constant.
* `momentNormSq_eq_of_isPreconnected`: `‖μ‖²` is constant on each connected component of its
  critical set.
* `exists_tendsto_maximalIntegralCurve_neg_mgradient`: on a compact manifold, every negative
  gradient trajectory of `‖μ‖²` converges to a critical point.
* `exists_strong_deformation_retraction_negGradientStableSet`: the stable stratum of a compact set
  of critical points on which `‖μ‖²` is constant strong deformation retracts onto it.

## References

* F. C. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical
  Notes 31, Princeton University Press, 1984, Sections 3 and 4 (the reduction to a maximal torus).
* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (convergence of the gradient flow through Łojasiewicz's inequality,
  and the retraction of the stable strata, Theorem 1.1).
-/

public section

noncomputable section

open Bundle Filter Function Set Module Topology TauCeti.Manifold
open scoped Manifold ContDiff IsMulCommutative

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

open Lie

/-- The set of points `y` at which `K (μ y)` lies in a given subspace `W` of `𝔤` is closed when
the components of `μ` are continuous: it is cut out by the components `μ (K ν)` of `μ` for the
covectors `ν` annihilating `W`. -/
private theorem isClosed_setOf_apply_mem {M 𝔤 : Type*} [TopologicalSpace M] [AddCommGroup 𝔤]
    [Module ℝ 𝔤] {μ : M → Dual ℝ 𝔤} (hμ : ∀ ξ, Continuous fun y ↦ μ y ξ) {K : Dual ℝ 𝔤 →ₗ[ℝ] 𝔤}
    (hK : ∀ ν ν' : Dual ℝ 𝔤, ν (K ν') = ν' (K ν)) (W : Submodule ℝ 𝔤) :
    IsClosed {y | K (μ y) ∈ W} := by
  have hSeq : {y | K (μ y) ∈ W} = ⋂ ν ∈ W.dualAnnihilator, {y | μ y (K ν) = 0} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter]
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    exact forall₂_congr fun ν _ ↦ by rw [hK]
  rw [hSeq]
  exact isClosed_biInter fun ν _ ↦ isClosed_eq (hμ (K ν)) continuous_const

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-! ### Comparison with the norm square of a subgroup -/

/-- **The norm square of a moment map agrees to first order with that of a subgroup.** Let `μ` be
an equivariant moment map and `K : 𝔤* → 𝔤` symmetric. Let a subgroup `T` of `G` carry a Lie group
structure whose inclusion `ι` is differentiable at `1`, and let `L : 𝔱* → 𝔱` be symmetric. At a
point `y` with `K (μ y) = dι η` and `L (μ y ∘ dι) = η`, the norm square `⟨μ_T, L μ_T⟩` of the
restricted moment map `μ_T = μ ∘ dι` has the same differential as `‖μ‖² = ⟨μ, K μ⟩`: both are
twice the differential of the component of `μ` along `K (μ y) = dι η`. -/
theorem mvfderiv_momentNormSq_comp_subtype (h : σ.IsEquivariantMomentMap μ)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    {F HF : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace HF]
    {J : ModelWithCorners ℝ F HF} {T : Subgroup G} [ChartedSpace HF T] [LieGroup J ∞ T]
    [ContMDiffSMul J I' ∞ T M] (hι : MDifferentiableAt J I (Subtype.val : T → G) 1)
    {L : Dual ℝ (GroupLieAlgebra J T) →ₗ[ℝ] GroupLieAlgebra J T}
    (hL : ∀ l l' : Dual ℝ (GroupLieAlgebra J T), l (L l') = l' (L l)) {y : M}
    {η : GroupLieAlgebra J T} (hη : T.subtype.groupLieAlgebraMap J I η = K (μ y))
    (hLη : L ((μ y) ∘ₗ (T.subtype.groupLieAlgebraMap J I).toLinearMap) = η) :
    mvfderiv I' (momentNormSq (fun x ↦ (μ x) ∘ₗ (T.subtype.groupLieAlgebraMap J I).toLinearMap) L)
      y = mvfderiv I' (momentNormSq μ K) y := by
  rw [(h.comp_subtype hι).toIsMomentMap.mvfderiv_momentNormSq hL,
    h.toIsMomentMap.mvfderiv_momentNormSq hK, hLη, ← hη]
  simp

/-- For a Riemannian metric preserved by `G`, the length of the gradient of the invariant function
`‖μ‖²` is invariant. -/
private theorem norm_mgradient_momentNormSq_smul
    [RiemannianBundle (fun x : M ↦ TangentSpace I' x)] (h : σ.IsEquivariantMomentMap μ)
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
    (hinv : ∀ (g : G) (x : M) (v w : TangentSpace I' x),
      inner ℝ (mfderiv I' I' (g • ·) x v) (mfderiv I' I' (g • ·) x w) = inner ℝ v w)
    (g : G) (x : M) :
    ‖mgradient I' (momentNormSq μ K) (g • x)‖ = ‖mgradient I' (momentNormSq μ K) x‖ := by
  have : ContMDiffConstSMul I' ∞ G M := ContMDiffSMul.contMDiffConstSMul I
  have hiso := (RiemannianIsometry.constSMul g (hinv g)).isLocalRiemannianIsometry
  rw [RiemannianIsometry.coe_constSMul] at hiso
  rw [← hiso.norm_mgradient_comp
    ((h.toIsMomentMap.contMDiff_momentNormSq (K := K)).mdifferentiableAt (by simp))]
  exact congrArg (fun f ↦ ‖mgradient I' f x‖) (funext fun y ↦ h.momentNormSq_smul hKG g y)

/-- **Conjugation into a maximal torus.** For an equivariant moment map `μ` and an `Ad`-equivariant
`K : 𝔤* → 𝔤`, every orbit of `G` contains a point `y` at which `K (μ y)` lies in the Lie algebra
`dι 𝔱` of a given maximal torus `T`: every adjoint orbit meets `𝔱`, and
`K (μ (g • x)) = Ad_g (K (μ x))`. -/
private theorem exists_smul_apply_mem_range [CompactSpace G] [T2Space G]
    (h : σ.IsEquivariantMomentMap μ)
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
    {T : Subgroup G} (hT : IsMaximalTorus T)
    (d : EmbeddedLieSubgroupData I T (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (x : M) :
    let _ := d.chartedSpace
    ∃ g : G, K (μ (g • x)) ∈ LinearMap.range (T.subtype.groupLieAlgebraMap
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I).toLinearMap := by
  intro _
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  obtain ⟨g, hg⟩ := hT.exists_Ad_mem_lieSubalgebraOfSubgroup (I := I) (e.symm (K (μ x)))
  have hKy : K (μ (g • x)) = e (Ad (I := I) g (e.symm (K (μ x)))) := by
    rw [h.apply_smul, hKG, leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
      LieEquiv.apply_symm_apply, adjointRepresentation_apply, tangentAd_apply]
  have hr := d.range_groupLieAlgebraMap_subtype
  dsimp only at hr
  refine ⟨g, ?_⟩
  rw [hKy, hr, LieSubalgebra.mem_toSubmodule]
  -- `e` and the evaluation map in `hr` differ only in the proof that `1` is an interior point.
  exact ⟨_, hg, rfl⟩

variable [I'.Boundaryless] [T2Space M] [CompactSpace G]

variable (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
  (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
  (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
  (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
  (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
    K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))

/-! ### Łojasiewicz's inequality -/

include h hσ hG hK hKpos hKG in
/-- **The reduction to a maximal torus.** For a continuous Riemannian metric, there is a closed
set `S` meeting every orbit of `G` such that `f = ‖μ‖²` satisfies Łojasiewicz's inequality with
exponent `3 / 4` near every point `y₀ ∈ S`, for the points of `S`: the set of points `y` at which
`K (μ y)` lies in the Lie algebra of a maximal torus `T`, where `f` agrees to first order with the
norm square of the moment map of `T`. -/
private theorem exists_isClosed_forall_exists_smul_mem_and_lojasiewicz
    [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
    [IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x)] :
    ∃ S : Set M, IsClosed S ∧ (∀ x, ∃ g : G, g • x ∈ S) ∧ ∀ y₀ ∈ S, ∃ c > 0, ∀ᶠ y in 𝓝 y₀,
      y ∈ S → c * |momentNormSq μ K y - momentNormSq μ K y₀| ^ (3 / 4 : ℝ) ≤
        ‖mgradient I' (momentNormSq μ K) y‖ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨T, hT⟩ := exists_isMaximalTorus (I := I) (G := G)
  -- Give `T` its closed-subgroup Lie group structure, with model its Lie algebra, and introduce
  -- the charts, the Lie group structure and the instances supplied by `IsTorus.elim`.
  refine hT.isTorus.elim (I := I) fun d ↦ ?_
  intro _ _ _ _ _ _ _
  let Φ := T.subtype.groupLieAlgebraMap 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I
  obtain ⟨L, hLs, hLpos, hL⟩ := K.exists_symm_posDef_apply_comp_eq hK hKpos (Φ := Φ.toLinearMap)
    d.injective_groupLieAlgebraMap_subtype
  -- `T` acts on `M` through its inclusion, with moment map `μ_T = μ ∘ dι`; `g • x` for `g : T`
  -- is `(g : G) • x` by the definition of the action of a subgroup.
  let _ : ContMDiffSMul 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I' ∞ T M :=
    MulAction.contMDiffSMul_compHom (f := T.subtype) d.contMDiff_subtypeVal
  have hι : MDifferentiableAt 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I
      (Subtype.val : T → G) 1 :=
    d.contMDiff_subtypeVal.mdifferentiableAt (by simp)
  -- The norm square `l ↦ l (L l)` on `𝔱*` is a Euclidean norm square `‖φ l‖ ^ 2`.
  obtain ⟨φ, hφL⟩ := exists_linearEquiv_norm_sq_eq_apply_of_posDef
    (E := EuclideanSpace ℝ (Fin (finrank ℝ (Dual ℝ (GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) T))))) (by simp) hLs hLpos
  refine ⟨{y | K (μ y) ∈ LinearMap.range Φ.toLinearMap},
    isClosed_setOf_apply_mem (fun ξ ↦ (h.contMDiff ξ).continuous) hK _, fun x ↦ ?_,
    fun y hy ↦ ?_⟩
  · exact exists_smul_apply_mem_range h hKG hT d x
  -- On `S`, `f` and the norm square `‖φ ∘ μ_T‖²` of the moment map of `T` agree to first order,
  -- so the inequality for `T` at `y` gives that for `f` along `S`.
  have hfT : (fun x ↦ ‖φ ((μ x) ∘ₗ Φ.toLinearMap)‖ ^ 2) =
      momentNormSq (fun x ↦ (μ x) ∘ₗ Φ.toLinearMap) L :=
    funext fun x ↦ by rw [momentNormSq_apply, hφL]
  have hval (z : M) (hz : K (μ z) ∈ LinearMap.range Φ.toLinearMap) :
      ‖φ ((μ z) ∘ₗ Φ.toLinearMap)‖ ^ 2 = momentNormSq μ K z ∧
        mvfderiv I' (fun x ↦ ‖φ ((μ x) ∘ₗ Φ.toLinearMap)‖ ^ 2) z =
          mvfderiv I' (momentNormSq μ K) z := by
    obtain ⟨η, hη⟩ := hz
    refine ⟨by simp [hφL, hL _ η hη.symm, ← hη], ?_⟩
    rw [hfT]
    exact h.mvfderiv_momentNormSq_comp_subtype hK hι hLs hη (hL _ η hη.symm)
  obtain ⟨c, hc, hloj⟩ :=
    (h.comp_subtype hι).toIsMomentMap.exists_mul_abs_sub_rpow_le_norm_mgradient hσ
      (fun g ↦ hG g) φ.toLinearMap y
  refine ⟨c, hc, hloj.mono fun z hz hzS ↦ ?_⟩
  simp only [LinearEquiv.coe_toLinearMap] at hz
  rwa [(hval z hzS).1, (hval y hy).1, norm_mgradient_eq_norm_mvfderiv, (hval z hzS).2,
    ← norm_mgradient_eq_norm_mvfderiv] at hz

include h hσ hG hK hKpos hKG

/-- **Łojasiewicz's gradient inequality for the norm square of a nonabelian moment map, for an
invariant metric.** Let a compact Lie group `G` act smoothly on a finite-dimensional symplectic
manifold without boundary, preserving the symplectic form, with coadjoint-equivariant moment map
`μ`, and let `K : 𝔤* → 𝔤` be symmetric, positive definite and `Ad`-equivariant. For a continuous
Riemannian metric preserved by `G`, near every point `x₀` the function `f = ‖μ‖² = ⟨μ, K μ⟩`
satisfies `c |f x - f x₀| ^ (3 / 4) ≤ ‖grad f x‖` for some `c > 0`. -/
theorem exists_mul_abs_sub_rpow_le_norm_mgradient_of_inner_mfderiv
    [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
    [IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x)]
    (hinv : ∀ (g : G) (x : M) (v w : TangentSpace I' x),
      inner ℝ (mfderiv I' I' (g • ·) x v) (mfderiv I' I' (g • ·) x w) = inner ℝ v w)
    (x₀ : M) :
    ∃ c > 0, ∀ᶠ x in 𝓝 x₀, c * |momentNormSq μ K x - momentNormSq μ K x₀| ^ (3 / 4 : ℝ) ≤
      ‖mgradient I' (momentNormSq μ K) x‖ := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  obtain ⟨S, hS, hSG, hloc⟩ :=
    exists_isClosed_forall_exists_smul_mem_and_lojasiewicz h hσ hG hK hKpos hKG
  exact exists_mul_abs_sub_rpow_le_of_forall_exists_smul_mem hS hSG (h.momentNormSq_smul hKG)
    (fun g x ↦ (norm_mgradient_momentNormSq_smul h hKG hinv g x).le) hloc x₀

/-- **Łojasiewicz's gradient inequality for the norm square of a nonabelian moment map, in a
chart.** Let a compact Lie group `G` act smoothly on a finite-dimensional σ-compact symplectic
manifold without boundary, preserving the symplectic form, with coadjoint-equivariant moment map
`μ`, and let `K : 𝔤* → 𝔤` be symmetric, positive definite and `Ad`-equivariant. Near every point
`x₀`, the function `f = ‖μ‖² = ⟨μ, K μ⟩` satisfies the gradient inequality with exponent `3 / 4`,
read in the preferred chart `φ` at `x₀`:

`c |f x - f x₀| ^ (3 / 4) ≤ ‖D(f ∘ φ⁻¹)(φ x)‖` for `x` near `x₀`, for some `c > 0`. -/
theorem exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm [SigmaCompactSpace M]
    (x₀ : M) :
    ∃ c > 0, ∀ᶠ x in 𝓝 x₀, c * |momentNormSq μ K x - momentNormSq μ K x₀| ^ (3 / 4 : ℝ) ≤
      ‖fderiv ℝ (momentNormSq μ K ∘ (extChartAt I' x₀).symm) (extChartAt I' x₀ x)‖ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- Read the inequality for a smooth metric preserved by `G` in the chart.
  refine of_forall_riemannianBundle_inner_mfderiv (I := I') (M := M) I G fun hinv ↦ ?_
  have : IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := ∞)
  obtain ⟨c, hc, hloj⟩ :=
    h.exists_mul_abs_sub_rpow_le_norm_mgradient_of_inner_mfderiv hσ hG hK hKpos hKG hinv x₀
  obtain ⟨C, hC, hbd⟩ :=
    exists_eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm (I := I') x₀
  refine ⟨c / C, by positivity, ?_⟩
  filter_upwards [hloj, hbd, extChartAt_source_mem_nhds (I := I') x₀] with x hx hxC hxs
  -- The coordinate expression of the smooth function `‖μ‖²` is differentiable on the open
  -- chart target.
  have hd : DifferentiableAt ℝ (momentNormSq μ K ∘ (extChartAt I' x₀).symm)
      (extChartAt I' x₀ x) :=
    ((contMDiffOn_iff_contDiffOn.1 ((h.toIsMomentMap.contMDiff_momentNormSq
      (K := K)).comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))).differentiableOn
      (by simp)).differentiableAt
      ((isOpen_extChartAt_target x₀).mem_nhds ((extChartAt I' x₀).map_source hxs))
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm _ C]
  exact hx.trans (hxC _ hd)

/-- **Łojasiewicz's gradient inequality for the norm square of a nonabelian moment map.** Let a
compact Lie group `G` act smoothly on a finite-dimensional σ-compact symplectic manifold without
boundary, preserving the symplectic form, with coadjoint-equivariant moment map `μ`, let
`K : 𝔤* → 𝔤` be symmetric, positive definite and `Ad`-equivariant, and equip the manifold with a
continuous Riemannian metric, not necessarily preserved by `G`. Near every point `x₀`, the function
`f = ‖μ‖² = ⟨μ, K μ⟩` satisfies `c |f x - f x₀| ^ (3 / 4) ≤ ‖grad f x‖` for some `c > 0`. -/
theorem exists_mul_abs_sub_rpow_le_norm_mgradient [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
    [IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x)] (x₀ : M) :
    ∃ c > 0, ∀ᶠ x in 𝓝 x₀, c * |momentNormSq μ K x - momentNormSq μ K x₀| ^ (3 / 4 : ℝ) ≤
      ‖mgradient I' (momentNormSq μ K) x‖ :=
  exists_mul_abs_sub_rpow_le_norm_mgradient_of_fderiv_comp_extChartAt_symm
    (h.exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm hσ hG hK hKpos hKG x₀)

/-- **Łojasiewicz's gradient inequality for the norm square of a nonabelian moment map near a
compact set.** In the setting of `exists_mul_abs_sub_rpow_le_norm_mgradient`, let `C` be a compact
set on which `f = ‖μ‖²` takes the single value `b`, such as a compact connected component of the
critical set of `f`. Then one constant `c > 0` gives `c |f x - b| ^ (3 / 4) ≤ ‖grad f x‖` on a
whole neighbourhood of `C`. -/
theorem exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
    [IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x)] {C : Set M}
    (hC : IsCompact C) {b : ℝ} (hb : ∀ x ∈ C, momentNormSq μ K x = b) :
    ∃ c > 0, ∀ᶠ x in 𝓝ˢ C, c * |momentNormSq μ K x - b| ^ (3 / 4 : ℝ) ≤
      ‖mgradient I' (momentNormSq μ K) x‖ := by
  -- Compactness of `C` patches the constants at its points into one constant.
  refine hC.exists_pos_eventually_nhdsSet_mul_le (.of_forall fun _ ↦ by positivity) fun x hx ↦ ?_
  exact hb x hx ▸ h.exists_mul_abs_sub_rpow_le_norm_mgradient hσ hG hK hKpos hKG x

/-- **The norm square of a nonabelian moment map is constant on its critical components.** In the
setting of `exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm`, the function
`f = ‖μ‖²` takes the same value at all points of a preconnected set of its critical points, such as
a connected component of its critical set. -/
theorem momentNormSq_eq_of_isPreconnected [SigmaCompactSpace M] {C : Set M}
    (hC : IsPreconnected C) (hCc : C ⊆ criticalPoints I' (momentNormSq μ K)) {x y : M}
    (hx : x ∈ C) (hy : y ∈ C) : momentNormSq μ K x = momentNormSq μ K y := by
  -- Any continuous metric gives the inequality near every critical point.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I') (n := ⊤) (F := E')
    (E := fun x : M ↦ TangentSpace I' x)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I' x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I' ∞ E' (fun x : M ↦ TangentSpace I' x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := ∞)
  exact hC.constant_of_subset_criticalPoints hCc (fun p _ ↦
    let ⟨c, hc, hp⟩ := h.exists_mul_abs_sub_rpow_le_norm_mgradient hσ hG hK hKpos hKG p
    ⟨c, hc, 3 / 4, hp⟩) hx hy

/-! ### Convergence of the negative gradient flow and the stable strata -/

section Flow

variable [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' 1 E' (fun x : M ↦ TangentSpace I' x)]

/-- **The negative gradient flow of the norm square of a nonabelian moment map converges.** Let a
compact Lie group `G` act smoothly on a compact symplectic manifold without boundary, preserving
the symplectic form, with coadjoint-equivariant moment map `μ`, let `K : 𝔤* → 𝔤` be symmetric,
positive definite and `Ad`-equivariant, and equip the manifold with a `C¹` Riemannian metric. Then
the maximal integral curve of `-grad f` through any point, for `f = ‖μ‖² = ⟨μ, K μ⟩`, converges to a
critical point of `f`. The critical points of `f` need not be isolated. -/
theorem exists_tendsto_maximalIntegralCurve_neg_mgradient (x : M) :
    ∃ p ∈ criticalPoints I' (momentNormSq μ K),
      Tendsto (maximalIntegralCurve (-mgradient I' (momentNormSq μ K)) x) atTop (𝓝 p) := by
  have : IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := 1)
  obtain ⟨p, hp, hconv⟩ := exists_tendsto_maximalIntegralCurve_neg_mgradient_of_lojasiewicz
    ((h.toIsMomentMap.contMDiff_momentNormSq (K := K)).of_le (by simp)) isCompact_univ
    (mapsTo_univ _ _)
    fun y _ ↦ ⟨3 / 4, by norm_num, h.exists_mul_abs_sub_rpow_le_norm_mgradient hσ hG hK hKpos hKG y⟩
  exact ⟨p, hp.1, hconv⟩

/-- **A stable stratum of the norm square of a nonabelian moment map deformation retracts onto its
critical set.** In the setting of `exists_tendsto_maximalIntegralCurve_neg_mgradient`, let `C` be
a compact set of critical points of `f = ‖μ‖²` on which `f` takes a single value, such as a compact
connected component of the critical set. Then the stable stratum of `C`, the set of points whose
trajectory of `-grad f` converges into `C`, strong deformation retracts onto `C`. -/
theorem exists_strong_deformation_retraction_negGradientStableSet {C : Set M} (hC : IsCompact C)
    {b : ℝ} (hCb : ∀ p ∈ C, momentNormSq μ K p = b)
    (hCcrit : C ⊆ criticalPoints I' (momentNormSq μ K)) :
    ∃ r : C(negGradientStableSet I' (momentNormSq μ K) C, C),
      (∀ p, r (ContinuousMap.inclusion (subset_negGradientStableSet
        ((h.toIsMomentMap.contMDiff_momentNormSq (K := K)).of_le (by simp)) hCcrit) p) = p) ∧
      (ContinuousMap.id _).HomotopicRel
        ((ContinuousMap.inclusion (subset_negGradientStableSet
          ((h.toIsMomentMap.contMDiff_momentNormSq (K := K)).of_le (by simp)) hCcrit)).comp r)
        {x | (x : M) ∈ C} := by
  have : IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := 1)
  have hf : ContMDiff I' 𝓘(ℝ) 2 (momentNormSq μ K) :=
    (h.toIsMomentMap.contMDiff_momentNormSq (K := K)).of_le (by simp)
  obtain ⟨c, hc, hloj⟩ :=
    h.exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet hσ hG hK hKpos hKG hC hCb
  -- The one-sided form of the inequality, where `f ≥ b`, taken by the retraction theorem.
  have hloj' : ∀ᶠ y in 𝓝ˢ C, b ≤ momentNormSq μ K y →
      c * (momentNormSq μ K y - b) ^ (3 / 4 : ℝ) ≤ ‖mgradient I' (momentNormSq μ K) y‖ :=
    hloj.mono fun y hy hby ↦ by rwa [abs_of_nonneg (sub_nonneg.2 hby)] at hy
  exact exists_strong_deformation_retraction_negGradientStableSet_of_lojasiewicz hf
    (isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf)) hC hCb hc
    (by norm_num) hloj' hCcrit

end Flow

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
