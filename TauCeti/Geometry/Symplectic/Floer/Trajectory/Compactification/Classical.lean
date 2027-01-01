/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Basic
public import TauCeti.AlgebraicTopology.LocalCoefficient.PullbackFiber
public import TauCeti.AlgebraicTopology.LocalCoefficient.TwistedComplex
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification.DGComplex
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification.DegreeZero
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.PathClass
import TauCeti.Algebra.Homology.DG.Twisted.DegreeZero
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.FirstVariation
import TauCeti.Topology.Path.Extend.Homotopic

/-!
# The DG Floer complex with coefficients in a classical local system

Let `(M, ω)` be a closed weakly exact symplectic manifold, `H` a one-periodic Hamiltonian with
nondegenerate contractible one-periodic orbits, and `J` a one-periodic family of `ω`-tame almost
complex structures. Let `S` be a twisting chain system on the compactified moduli spaces of Floer
trajectories, and `θ : 𝓛M → Y` a map of the free loop space `𝓛M = C(AddCircle 1, M)` sending all
the orbits to `y₀`. The DG Floer complex `TauCeti.SmoothTwoForm.dgFloerComplex` of `S` takes
coefficients in a DG local system on `(Y, y₀)`. A classical local system `L` on `Y` is a DG local
system concentrated in degree zero (`TauCeti.classicalDGLocalSystem`). This file proves that the DG
Floer complex with these coefficients is the Floer complex with coefficients in the local system
`θ^* L` on `𝓛M`: the complex `TauCeti.LocalCoefficientSystem.twistedComplex` of the orbits at
their points of `𝓛M`, in which a trajectory acts by the transport along the path it traces in `𝓛M`
(`TauCeti.SmoothTwoForm.FloerModuliSpace.pathClass`).

* **Loops of records are the images of the trajectories.** The cocycle evaluates an unbroken
  trajectory into the Moore path of its loops, parametrized by the drop of the action. This path is
  homotopic to the path `s ↦ u(s, ·)` (`homotopic_toPath_floerLevelPath`).
* **Weights.** The index is assumed to drop along the trajectories, as for regular data. Between
  consecutive indices no trajectory then breaks, and the weight `ε(q)` of a trajectory `q` is its
  coefficient in the `0`-chain of `S`. For a chain system representing the fundamental classes the
  weights are units, that is signs over `ℤ`
  (`TauCeti.SmoothTwoForm.isFundamentalClassRel_floerBrokenTrajectorySpace_iff`). Modulo two they
  are `1`
  (`eq_zeroEquiv_chain_floerModuliSpaceRecord_of_isRepresenting`).
* **`∂² = 0`.** The twisting equation of `S` implies that the Floer boundary with coefficients in
  `θ^* L` and these weights squares to zero
  (`twistedBoundary_twistedBoundary_pullback`).
* **Classical recovery.** The identifications `L(y₀) ≃ (θ^* L)(x)` at the orbits `x` give an
  isomorphism from the DG Floer complex to the Floer complex with local coefficients
  (`dgFloerComplexClassicalIso`), natural in `L`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `homotopic_toPath_floerLevelPath`: the level path of an unbroken trajectory is homotopic to the
  path of loops of the trajectory.
* `mk_toPath_floerLoopEvaluation_floerModuliSpaceRecord`: the loop at `y₀` of a trajectory has as
  class the image under `θ` of its path class.
* `pullbackFiberEquiv_classicalAction_floerBarraudCorneaCocycle_m`: the entries of the
  Barraud–Cornea cocycle act on `L` as the components of the Floer boundary.
* `dgFloerComplexClassicalIso`: the DG Floer complex with coefficients in a classical local system
  is the Floer complex with local coefficients.
* `dgFloerComplexClassicalIso_hom_naturality`: the isomorphism is natural in the local system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 and §3.3.
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722.
-/

public section

open CategoryTheory Filter Function MulOpposite Set Topology
open scoped Manifold

universe u v w

namespace TauCeti.SmoothTwoForm

variable {E G : Type*} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {ι : Type*} {c : ι → ℝ}
  (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
  (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
  (hc : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    ∀ i, c i ≠ contractibleLoopAction ω.val H x)
  (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))

/-! ### The loops of unbroken trajectories -/

section LevelPath

variable {x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}

/-- **The level path of an unbroken trajectory traces the trajectory.** If the record `w` consists
of translates of one Floer trajectory `u` from `x` to `y`, its level path, read on the unit
interval, is homotopic to the path of loops of `u`. The two differ by the parametrization, by the
drop of the action for the level path and by `s` for the path of loops. -/
theorem homotopic_toPath_floerLevelPath
    (hdense : Ioo (contractibleLoopAction ω.val H y) (contractibleLoopAction ω.val H x) ⊆
      closure (range c)) (w : floerBrokenTrajectorySpace ω H J c x y) {u : C(ℝ × ℝ, M)}
    (hu : IsFloerTrajectory ω H J x y u)
    (hw : ∀ i, ∃ s, translationFlow ((1, 0) : ℝ × ℝ) s u = w.val i) :
    ((floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w).toPath.cast
      (source_floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w).symm
      (target_floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w).symm).Homotopic
        hu.isFreeLoopFloerTrajectory_orbitCircleLoop.loopPath := by
  have hne : x.val ≠ y.val := (mem_floerBrokenTrajectorySpace.1 w.property).1
  have hlt := hu.contractibleLoopAction_lt hω hωe hH hHper hJ hJper hJt hJ₀ hne
  have hL := sub_pos.2 hlt
  -- The action drops along `u`.
  have hdrop (s : ℝ) :
      0 ≤ contractibleLoopAction ω.val H x - contractibleLoopAction ω.val H fun t ↦ u (s, t) :=
    sub_nonneg.2 ((hu.range_contractibleLoopAction hω hωe hH hHper hJ hJper hJt hJ₀ hne).subset
      ⟨s, rfl⟩).2.le
  -- The drop of the action along `u`, as a fraction of the total drop.
  let δ : ℝ → ℝ := fun s ↦ (contractibleLoopAction ω.val H x -
    contractibleLoopAction ω.val H fun t ↦ u (s, t)) /
      (contractibleLoopAction ω.val H x - contractibleLoopAction ω.val H y)
  have hδ (s : ℝ) : δ s ∈ Icc (0 : ℝ) 1 := by
    have hs := (hu.range_contractibleLoopAction hω hωe hH hHper hJ hJper hJt hJ₀ hne).subset
      ⟨s, rfl⟩
    exact ⟨div_nonneg (hdrop s) hL.le,
      (div_le_one hL).2 (sub_le_sub_left hs.1.le _)⟩
  have hcont : Continuous δ := (continuous_const.sub
    (hω.differentiable_contractibleLoopAction hωe (hH.of_le (by norm_num))
      ((hu.contMDiff hω hH hJ).of_le (by simp)) (fun z ↦ hu.apply_add_one z.1 z.2)
      hu.exists_isCap).continuous).div_const _
  have h₀ : Tendsto δ atBot (𝓝 0) := by
    simpa using ((hu.tendsto_contractibleLoopAction_atBot hω hωe hH hHper hJ hJper hJt
      hJ₀).const_sub (contractibleLoopAction ω.val H x)).div_const
        (contractibleLoopAction ω.val H x - contractibleLoopAction ω.val H y)
  have h₁ : Tendsto δ atTop (𝓝 1) := by
    simpa [div_self hL.ne'] using ((hu.tendsto_contractibleLoopAction_atTop hω hωe hH hHper hJ hJper
      hJt hJ₀).const_sub (contractibleLoopAction ω.val H x)).div_const
        (contractibleLoopAction ω.val H x - contractibleLoopAction ω.val H y)
  rw [IsFreeLoopFloerTrajectory.loopPath_def]
  refine Path.homotopic_ofTendstoAtBotAtTop _ (φ := fun s ↦ ⟨δ s, hδ s⟩) (hcont.subtype_mk _)
    (tendsto_subtype_rng.2 h₀) (tendsto_subtype_rng.2 h₁) _ _ _ fun s ↦ ?_
  rw [← floerLevelPath_apply_sub hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w hu hw s]
  simp only [Path.cast_coe, MoorePath.toPath_apply, length_floerLevelPath]
  -- The fraction `δ s` of the length is the drop of the action.
  refine congrArg _ (NNReal.coe_injective ?_)
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hL.le, unitInterval.coe_toNNReal,
    Real.coe_toNNReal _ (hdrop s)]
  exact (mul_div_cancel₀ _ hL.ne').symm

end LevelPath

/-! ### The action of the cocycle on a classical local system -/

section Action

variable
  (hdense : ∀ x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    Ioo (contractibleLoopAction ω.val H y) (contractibleLoopAction ω.val H x) ⊆
      closure (range c))

/-- **The loop of an unbroken trajectory is the image of its path of loops.** For a map `θ` of the
free loop space sending the orbits to `y₀`, the Moore loop at `y₀` of the record of a point `q` of
the moduli space has as homotopy class the image under `θ` of the path class of `q`. -/
theorem mk_toPath_floerLoopEvaluation_floerModuliSpaceRecord {Y : Type*} [TopologicalSpace Y]
    {θ : C(C(AddCircle (1 : ℝ), M), Y)} {y₀ : Y}
    (hθ : ∀ x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      θ (orbitCircleLoop x) = y₀)
    {x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}
    (hne : x.val ≠ y.val) (q : FloerModuliSpace ω H J x y) :
    Path.Homotopic.Quotient.mk (floerLoopEvaluation hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense
        hθ x y (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne q)).toPath =
      (q.pathClass.map θ).cast (hθ x).symm (hθ y).symm := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep q
  set w := floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne (Quotient.mk _ u)
  have hw (i) : ∃ s, translationFlow ((1, 0) : ℝ × ℝ) s u.val = w.val i :=
    ⟨_, by rw [coe_floerModuliSpaceRecord_apply, coe_floerModuliSpaceHomeomorph_mk]⟩
  have hloop :
      (floerLoopEvaluation hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ x y w).toPath =
      (((floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd (hdense x y) w).toPath.cast
        (source_floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd (hdense x y) w).symm
        (target_floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd (hdense x y) w).symm).map
          θ.continuous).cast (hθ x).symm (hθ y).symm := by
    ext s
    simp [MooreLoopSpace.toPath_apply]
  rw [hloop, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.eq.2 (homotopic_toPath_floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀
      hc hnd (hdense x y) w (mem_floerTrajectorySpace.1 u.property) hw),
    FloerModuliSpace.pathClass_mk]

variable {Y : TopCat.{u}} {θ : C(C(AddCircle (1 : ℝ), M), Y)} {y₀ : Y}
  (hθ : ∀ x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    θ (orbitCircleLoop x) = y₀)
  {R : Type u} [CommRing R]
  [Fintype (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]
  {ind : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 → ℤ}
  (hind : ∀ ⦃x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1⦄,
    x ≠ y → (floerTrajectorySpace ω H J x y).Nonempty → ind y < ind x)
  (S : TwistingChainSystem ind
    (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) R)
  {ε : ∀ x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    FloerModuliSpace ω H J x y →₀ R}
  (hε : ∀ (x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hne : x.val ≠ y.val), ind x = ind y + 1 → ∀ q : FloerModuliSpace ω H J x y,
      ε x y q = NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0)
        (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne q))
  (L : LocalCoefficientSystem.{u, u, w} R Y)

include hind hε

/-- **Classical recovery, entry by entry.** Let the index drop along every Floer trajectory between
different orbits, and let `ε` give each trajectory between consecutive indices its coefficient in
the `0`-chain of `S`. Then the entry at `(x, y)` of the Barraud–Cornea cocycle of `S` acts on the
fibre `L(y₀)` of a local system `L` on `Y` as the component from `x` to `y` of the Floer boundary
with coefficients in `θ^* L` and weights `ε`, read through the identifications
`L(y₀) ≃ (θ^* L)(x)` and `L(y₀) ≃ (θ^* L)(y)`. Between other indices the entry has nonzero degree,
and both sides vanish. -/
theorem pullbackFiberEquiv_classicalAction_floerBarraudCorneaCocycle_m
    (x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (v : L.obj (FundamentalGroupoid.mk y₀)) :
    LocalCoefficientSystem.pullbackFiberEquiv (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ (hθ y) L
        (classicalAction L (op ((floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd
          hdense hθ S).m x y)) v) =
      LocalCoefficientSystem.twistedBoundaryMap
        ((LocalCoefficientSystem.pullback (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ).obj L) ind
        (fun _ _ ↦ FloerModuliSpace.pathClass) ε x y
        (LocalCoefficientSystem.pullbackFiberEquiv (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ (hθ x)
          L v) := by
  by_cases hxy : ind x = ind y + 1
  · have hne : x.val ≠ y.val := fun h ↦ by rw [Subtype.ext h] at hxy; omega
    rw [classicalAction_op_apply, loopChainToGroupAlgebra_floerBarraudCorneaCocycle_m_eq_finsum hω
      hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S hind hne hxy.le,
      LocalCoefficientSystem.twistedBoundaryMap_apply_of_eq_add_one _ _ _ hxy, Finsupp.sum,
      finsum_eq_sum_of_support_subset (s := (ε x y).support) _ fun q hq ↦ Finsupp.mem_support_iff.2
        fun h0 ↦ hq (by rw [← hε x y hne hxy, h0, MonoidAlgebra.single_zero])]
    simp only [map_sum, Finset.unop_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    -- A loop class acts on the fibre by the transport along the inverse class.
    rw [MonoidAlgebra.lift_single, unop_smul, LocalCoefficientSystem.fiberRightAction_apply,
      unop_op, MooreLoopSpace.fundamentalGroupHom_apply, inv_inv, LinearMap.smul_apply, map_smul,
      LocalCoefficientSystem.monodromyRepresentation_apply, ← hε x y hne hxy,
      mk_toPath_floerLoopEvaluation_floerModuliSpaceRecord]
    have key := LocalCoefficientSystem.pullbackFiberEquiv_transport_cast
      (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ (hθ x) (hθ y) L q.pathClass v
    rw [LocalCoefficientSystem.transport_apply] at key
    rw [Path.Homotopic.Quotient.asHom_fromPath]
    -- `FundamentalGroupoid.fromPath` reads a path class as a morphism of the fundamental groupoid,
    -- which is the same term, so the goal is `key` multiplied by the weight.
    exact congrArg _ key
  · rw [LocalCoefficientSystem.twistedBoundaryMap_of_ne_add_one _ _ _ hxy, LinearMap.zero_apply,
      classicalAction_eq_zero L (loopChainToGroupAlgebra_eq_zero_of_mem (i := ind y - ind x + 1)
        (by omega) ((floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
          S).mem_graded x y)), LinearMap.zero_apply, map_zero]

/-- **The cocycle acts on a classical local system as the Floer boundary.** The identifications
`L(y₀) ≃ (θ^* L)(x)` at the orbits `x` carry the twisted differential of the Barraud–Cornea cocycle
of `S`, with coefficients in `L(y₀)` concentrated in degree zero, to the Floer boundary with
coefficients in `θ^* L`, the boundary `TauCeti.LocalCoefficientSystem.twistedBoundary` along the
path classes of the trajectories. -/
theorem piCongrRight_pullbackFiberEquiv_twistedDifferential_eq_twistedBoundary
    (g : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
      L.obj (FundamentalGroupoid.mk y₀)) :
    LinearEquiv.piCongrRight (fun x ↦ LocalCoefficientSystem.pullbackFiberEquiv
        (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ (hθ x) L)
        (twistedDifferential (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd
          hdense hθ S).m (trivialGrading R (L.obj (FundamentalGroupoid.mk y₀))) 0 g) =
      LocalCoefficientSystem.twistedBoundary
        ((LocalCoefficientSystem.pullback (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ).obj L) ind
        (fun _ _ ↦ FloerModuliSpace.pathClass) ε
        (LinearEquiv.piCongrRight (fun x ↦ LocalCoefficientSystem.pullbackFiberEquiv
          (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ (hθ x) L) g) := by
  funext y
  rw [LocalCoefficientSystem.twistedBoundary_apply, LinearEquiv.piCongrRight_apply,
    twistedDifferential_trivialGrading_apply, LinearMap.zero_apply, zero_add, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [op_smul_eq_classicalAction, LinearEquiv.piCongrRight_apply]
  exact pullbackFiberEquiv_classicalAction_floerBarraudCorneaCocycle_m hω hωe hH hHper hJ hJper hJt
    hJ₀ hc hnd hdense hθ hind S hε L x y (g x)

include hnd hdense hθ in
/-- **The Floer boundary with local coefficients squares to zero**, for the coefficients `θ^* L` and
the weights `ε` of the trajectories in a twisting chain system `S`. It is the twisting equation of
`S` in degree zero, acting on `L(y₀)`. -/
theorem twistedBoundary_twistedBoundary_pullback
    (a : (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) →
      ((LocalCoefficientSystem.pullback (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ).obj L).obj
        (FundamentalGroupoid.mk (orbitCircleLoop x))) :
    LocalCoefficientSystem.twistedBoundary
        ((LocalCoefficientSystem.pullback (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ).obj L) ind
        (fun _ _ ↦ FloerModuliSpace.pathClass) ε
        (LocalCoefficientSystem.twistedBoundary
          ((LocalCoefficientSystem.pullback (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ).obj L) ind
          (fun _ _ ↦ FloerModuliSpace.pathClass) ε a) =
      0 :=
  TwistingCocycle.apply_apply_eq_zero_of_piCongrRight_twistedDifferential _
    (isDGRightModule_fiber L)
    (piCongrRight_pullbackFiberEquiv_twistedDifferential_eq_twistedBoundary hω hωe hH hHper hJ
      hJper hJt hJ₀ hc hnd hdense hθ hind S hε L) a

/-- **The DG Floer complex with coefficients in a classical local system is the Floer complex with
local coefficients.** Let the index drop along every Floer trajectory between different orbits, and
let `ε` give each trajectory between consecutive indices its coefficient in the `0`-chain of `S`.
For a local system `L` on `Y`, read at `y₀` as a DG local system concentrated in degree zero, the DG
Floer complex of `S` with coefficients in `L` is isomorphic to the Floer complex with coefficients
in the local system `θ^* L` on the free loop space and weights `ε`, the complex
`TauCeti.LocalCoefficientSystem.twistedComplex` along the path classes of the trajectories. So DG
Floer homology with coefficients concentrated in degree zero is Floer homology with local
coefficients. -/
noncomputable def dgFloerComplexClassicalIso :
    dgFloerComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S
        (classicalDGLocalSystem y₀ L) ≅
      LocalCoefficientSystem.twistedComplex
        ((LocalCoefficientSystem.pullback (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ).obj L) ind
        (fun _ _ ↦ FloerModuliSpace.pathClass) ε
        (twistedBoundary_twistedBoundary_pullback hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
          hind S hε L) :=
  TwistingCocycle.twistedCochainComplexIsoOfPiCongrRight _ (isDGRightModule_fiber L)
    (piCongrRight_pullbackFiberEquiv_twistedDifferential_eq_twistedBoundary hω hωe hH hHper hJ
      hJper hJt hJ₀ hc hnd hdense hθ hind S hε L)
    (map_piCongrRight_twistedTotalGrading_trivialGrading _)

/-- **The comparison is the identification of the fibres.** On the chains of degree `n`, the
isomorphism `TauCeti.SmoothTwoForm.dgFloerComplexClassicalIso` is at each orbit `x` the
identification of the fibres `L(y₀) ≃ (θ^* L)(x)`. -/
@[simp]
theorem twistedComplexXEquiv_dgFloerComplexClassicalIso_hom_f (n : ℤ)
    (g : (dgFloerComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S
      (classicalDGLocalSystem y₀ L)).X n)
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    (LocalCoefficientSystem.twistedComplexXEquiv (twistedBoundary_twistedBoundary_pullback hω hωe hH
        hHper hJ hJper hJt hJ₀ hc hnd hdense hθ hind S hε L) n
      (((dgFloerComplexClassicalIso hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ hind S hε
        L).hom.f n).hom g)).val x =
      LocalCoefficientSystem.pullbackFiberEquiv (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ (hθ x) L
        ((twistedCochainComplexXEquiv
          (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).mem_graded
          (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).twisting
          (isDGRightModule_fiber L) n g).val x) :=
  congrFun (TwistingCocycle.gradedCochainComplexXEquiv_twistedCochainComplexIsoOfPiCongrRight_hom_f
    _ (isDGRightModule_fiber L)
    (piCongrRight_pullbackFiberEquiv_twistedDifferential_eq_twistedBoundary hω hωe hH hHper hJ
      hJper hJt hJ₀ hc hnd hdense hθ hind S hε L)
    (map_piCongrRight_twistedTotalGrading_trivialGrading _) n g) x

/-- On the chains of degree `n`, the inverse of the isomorphism
`TauCeti.SmoothTwoForm.dgFloerComplexClassicalIso` is at each orbit `x` the inverse of the
identification of the fibres `L(y₀) ≃ (θ^* L)(x)`. -/
@[simp]
theorem twistedCochainComplexXEquiv_dgFloerComplexClassicalIso_inv_f (n : ℤ)
    (b : (LocalCoefficientSystem.twistedComplex
      ((LocalCoefficientSystem.pullback (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ).obj L) ind
      (fun _ _ ↦ FloerModuliSpace.pathClass) ε
      (twistedBoundary_twistedBoundary_pullback hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        hind S hε L)).X n)
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    (twistedCochainComplexXEquiv
        (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).mem_graded
        (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).twisting
        (isDGRightModule_fiber L) n
        (((dgFloerComplexClassicalIso hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ hind S hε
          L).inv.f n).hom b)).val x =
      (LocalCoefficientSystem.pullbackFiberEquiv (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ (hθ x)
        L).symm ((LocalCoefficientSystem.twistedComplexXEquiv _ n b).val x) :=
  congrFun (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfPiCongrRight_inv_f
    _ (isDGRightModule_fiber L)
    (piCongrRight_pullbackFiberEquiv_twistedDifferential_eq_twistedBoundary hω hωe hH hHper hJ
      hJper hJt hJ₀ hc hnd hdense hθ hind S hε L)
    (map_piCongrRight_twistedTotalGrading_trivialGrading _) n b) x

/-- **The comparison is natural in the local system.** For a morphism `η : L ⟶ L'` of local systems
on `Y`, the isomorphisms `TauCeti.SmoothTwoForm.dgFloerComplexClassicalIso` carry the map of DG
Floer complexes induced by `η`, which acts on the fibre at `y₀`, to the map of Floer complexes
induced by `θ^* η`, which acts on the fibres at the orbits. -/
@[reassoc]
theorem dgFloerComplexClassicalIso_hom_naturality {L' : LocalCoefficientSystem.{u, u, w} R Y}
    (η : L ⟶ L') :
    (dgFloerComplexFunctor hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).map
        ((classicalDGLocalSystemFunctor R y₀).map η) ≫
      (dgFloerComplexClassicalIso hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ hind S hε
        L').hom =
    (dgFloerComplexClassicalIso hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ hind S hε L).hom ≫
      LocalCoefficientSystem.twistedComplexMap _ _
        ((LocalCoefficientSystem.pullback (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ).map η) :=
  LocalCoefficientSystem.twistedComplex_hom_ext fun n g ↦ funext fun x ↦ by
    -- The source of the functor's map is the DG Floer complex of `L` only up to unfolding the two
    -- functors, so the equation is assembled from the component formulas by `Eq.trans`. On the
    -- left, the functor's map applies `classicalDGLocalSystemMap η` to the coefficients.
    refine (twistedComplexXEquiv_dgFloerComplexClassicalIso_hom_f hω hωe hH hHper hJ hJper hJt
      hJ₀ hc hnd hdense hθ hind S hε L' n ((((dgFloerComplexFunctor hω hωe hH hHper hJ hJper hJt hJ₀
        hc hnd hdense hθ S).map ((classicalDGLocalSystemFunctor R y₀).map η)).f n).hom g)
          x).trans <|
      (congrArg (fun g' : contractiblePeriodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (H t)) 1 → L'.obj (FundamentalGroupoid.mk y₀) ↦
          LocalCoefficientSystem.pullbackFiberEquiv (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ
            (hθ x) L' (g' x))
        (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply
          (m := floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S)
          (isDGRightModule_fiber L) (isDGRightModule_fiber L') (classicalDGLocalSystemMap η) n
          g)).trans ?_
    -- On the right, the map of Floer complexes applies `θ^* η` after the identification for `L`.
    refine Eq.trans ?_
      (LocalCoefficientSystem.twistedComplexXEquiv_twistedComplexMap_f _ _ _ n _ x).symm
    exact (congrArg _ (classicalDGLocalSystemMap_apply η _)).trans <|
      (LocalCoefficientSystem.pullbackFiberEquiv_naturality
        (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ (hθ x) η _).symm.trans <|
      congrArg (((LocalCoefficientSystem.pullback (X := TopCat.of C(AddCircle (1 : ℝ), M)) θ).map
          η).app (FundamentalGroupoid.mk (orbitCircleLoop x)))
        (twistedComplexXEquiv_dgFloerComplexClassicalIso_hom_f hω hωe hH hHper hJ hJper hJt hJ₀
          hc hnd hdense hθ hind S hε L n g x).symm

end Action

/-! ### The unsigned count -/

section Representing

/-- **Representing chain systems modulo two give the unsigned count.** Let the index drop along
every Floer trajectory between different orbits, and let the moduli spaces between consecutive
indices be discrete, as for regular data. Let `S` represent fundamental classes of these
compactified moduli spaces relative to their boundaries, with coefficients in a commutative ring
`k` whose only unit is `1`, such as `ZMod 2`. Then the weights `ε = 1`, for which
`TauCeti.LocalCoefficientSystem.twistedBoundary` is the sum of the transports along all the
trajectories,
are the coefficients of the trajectories in `S`, as
`TauCeti.SmoothTwoForm.dgFloerComplexClassicalIso` asks. -/
theorem eq_zeroEquiv_chain_floerModuliSpaceRecord_of_isRepresenting
    {M : Type u} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
    [CompactSpace M] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {ι : Type v} {c : ι → ℝ}
    {hω : ω.IsNondegenerate} {hωe : IsWeaklyExact ω.val}
    {hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)} {hHper : Periodic H 1}
    {hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target)}
    {hJper : Periodic J 1} {hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)}
    {hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v}
    {hc : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ i, c i ≠ contractibleLoopAction ω.val H x}
    [Fintype (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]
    {ind : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 → ℤ}
    (hind : ∀ ⦃x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1⦄,
      x ≠ y → (floerTrajectorySpace ω H J x y).Nonempty → ind y < ind x)
    {k : Type (max u v)} [CommRing k] [Subsingleton kˣ]
    {μ : ∀ x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ((TopPair.ofSubset (X := TopCat.of (floerBrokenTrajectorySpace ω H J c x y))
        (floerBrokenTrajectorySpaceBoundary ω H J c x y)).cubicalChainComplex k).homology
        (ind x - ind y - 1).toNat}
    {S : TwistingChainSystem
      (M := fun x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ↦
        TopCat.of (floerBrokenTrajectorySpace ω H J c x y)) ind
      (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) k}
    (hS : S.IsRepresenting
      (M := fun x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ↦
        TopCat.of (floerBrokenTrajectorySpace ω H J c x y))
      (ι := floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc)
      (fun x y ↦ floerBrokenTrajectorySpaceBoundary ω H J c x y) μ)
    (hμ : ∀ x y, ind x = ind y + 1 → IsFundamentalClassRel (μ x y))
    (hdisc : ∀ x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ind x = ind y + 1 → DiscreteTopology (FloerModuliSpace ω H J x y))
    {ε : ∀ x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      FloerModuliSpace ω H J x y →₀ k} (hε : ∀ x y, ind x = ind y + 1 → ∀ q, ε x y q = 1)
    (x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hne : x.val ≠ y.val) (hxy : ind x = ind y + 1) (q : FloerModuliSpace ω H J x y) :
    ε x y q = NormalizedCubicalChain.zeroEquiv _ k (S.chain x y 0)
      (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne q) :=
  have := hdisc x y hxy
  (hε x y hxy q).trans (zeroEquiv_chain_apply_eq_one_of_isRepresenting_floerBrokenTrajectorySpace
    hind k hS hxy.le (hμ x y hxy) _).symm

end Representing

end TauCeti.SmoothTwoForm
