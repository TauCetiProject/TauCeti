/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.BarraudCornea
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Representing
public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.ClosedManifold.BrokenTrajectorySpace
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification.BarraudCornea
import TauCeti.Geometry.Manifold.Morse.DG.Pullback

/-!
# The Barraud–Cornea cocycle of a small autonomous Hamiltonian is the Morse cocycle

Let `(M, ω)` be a closed weakly exact symplectic manifold, `J₀` a smooth almost complex structure
tamed by `ω`, and `H : M → ℝ` a smooth function such that all Floer trajectories of the autonomous
Hamiltonian `H` for `J₀` are time-independent, as for a small multiple of a fixed function. Let
`X` be a pseudo-gradient adapted to the function `-H` with `J₀ X_H = ε X`, `ε > 0`. The
compactified Floer moduli spaces are then the spaces of broken trajectories of `X`
(`TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories.brokenTrajectorySpaceHomeomorph`). This
file compares the chain-level data which enter Floer theory with differential graded coefficients
with those of Morse theory.

The chain systems are compared under these assumptions, for levels that avoid the critical values of
`-H`.

* A twisting chain system on the Morse trajectory spaces of `-H` is carried to one on the Floer
  moduli spaces of `H` (`floerChainSystem`). If it is graded by the Morse index and represents the
  fundamental classes of the Morse trajectory spaces relative to their boundaries, its image
  represents classes of the Floer moduli spaces relative to their boundaries, which for the pairs of
  orbits `x`, `y` with `ind y < ind x` are fundamental classes
  (`exists_isFundamentalClassRel_and_isRepresenting_floerChainSystem`).

The level paths and the cocycles are compared under three additional assumptions: `-H` is a Morse
function, the contractible one-periodic orbits of `H` are nondegenerate, and the levels are dense
between the critical values of `-H`.

* The Moore path in the free loop space swept by a Floer trajectory, parametrized by the action, is
  the Moore path of the Morse trajectory, parametrized by `-H`, read as a path of constant loops
  (`autonomousLevelPath_brokenTrajectorySpaceHomeomorph`).
* Hence the Floer cocycle of Barraud and Cornea, evaluated through a map `θ` of the free loop space
  which collapses the constant loops at the critical points to a point, has the entries of the Morse
  cocycle evaluated through the restriction of `θ` to the constant loops
  (`autonomousBarraudCorneaCocycle_floerChainSystem_m`). If this restriction factors as
  `ψ ∘ θ₀`, these are the images of the entries of the Morse cocycle for `θ₀` under the morphism
  `C_*(Ωψ)` of chain algebras
  (`autonomousBarraudCorneaCocycle_floerChainSystem_m_eq_loopChainMap`). For the inclusion
  `i : M → 𝓛M` of the constant loops in the free loop space, and maps `θ₀` of `M` and `θ` of `𝓛M`
  with `θ ∘ i = i ∘ θ₀` which collapse the critical points and the orbits to a point, the Floer
  cocycle is the image of the Morse cocycle under `(Ωi)_* : C_*(ΩM) → C_*(Ω𝓛M)`.

These statements are in the namespace `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories`.

The orbits are graded by any function `ind` that agrees with the grading of the critical points of
`-H` up to a constant `d`, as the grading `ind_Morse(-H) - n` of Floer theory does, where `2n` is
the dimension of `M`. No transversality is assumed. The hypotheses on `H`, `X` and the orbits hold
for `ε H` and all small `ε > 0`, if `H` is Morse and `J₀ X_H` is a pseudo-gradient adapted to `-H`,
by `Tames.exists_pos_forall_hasTimeIndependentFloerTrajectories_smul_and_isAdaptedPseudoGradient` in
`TauCeti.Geometry.Symplectic.Floer.TimeIndependent.ClosedManifold.AdaptedPseudoGradient`.
The field `J₀ X_{ε H} = ε J₀ X_H` is not itself adapted to `-ε H` for `ε ≠ 1`, since the linear part
of an adapted field at a critical point has the eigenvalues `±1`; this is why the field `X` and the
speed `ε` are kept apart.

That `J₀ X_H` is a positive multiple of an adapted field is a condition on `H`, and not only on `J₀`
and `ε`. By the same normalization of the linear part, `J₀ X_H = ε X` forces the Hessian of `H` at
every critical point to have determinant `±ε²ⁿ` in a symplectic basis. A generic Morse function does
not satisfy this, and neither do its multiples, so the comparison for an arbitrary small Morse
Hamiltonian is not covered here.

## Main definitions

* `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories.floerChainSystem`: the twisting chain
  system on the Floer moduli spaces given by one on the Morse trajectory spaces.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3.
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360, Section 7.
-/

public section

noncomputable section

open Function Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M] {ω : SmoothTwoForm 𝓘(ℝ, E) M} {H : M → ℝ}
  {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {ι : Type*} {c : ι → ℝ}

namespace HasTimeIndependentFloerTrajectories

variable (hti : ω.HasTimeIndependentFloerTrajectories H J₀) (hJ : ω.Tames J₀)
  (hωe : IsWeaklyExact ω.val) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) H)
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ε : ℝ} (hε : 0 < ε)
  (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
  (hX : IsAdaptedPseudoGradient (-H) X)
  (hf : IsMorse 𝓘(ℝ, E) (-H))
  (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
    IsNondegenerateFixedPt 𝓘(ℝ, E)
      (timeDependentFlowOf (fun _ ↦ ω.hamiltonianVectorField H) 0 1) (x 0))

/-- **The level path of a Floer trajectory is the level path of the Morse trajectory.** Let `-H` be
Morse, let the contractible one-periodic orbits of `H` be nondegenerate, and let the levels avoid
the actions of the orbits and be dense between the values of `-H` at `p` and `q`. The Moore path in
the free loop space of the image of a broken trajectory `w` of `X`, parametrized by the action, is
the Moore path of `w` in `M`, parametrized by `-H`, read as a path of constant loops. -/
theorem autonomousLevelPath_brokenTrajectorySpaceHomeomorph
    (hc : ∀ x ∈ contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
      ∀ i, c i ≠ contractibleLoopAction ω.val (fun _ ↦ H) x)
    {p q : M} {x₀ x₁ : ℝ → M} (hp : (fun _ ↦ p) = x₀) (hq : (fun _ ↦ q) = x₁)
    (hdense : Ioo ((-H) q) ((-H) p) ⊆ closure (range c))
    (w : hX.morseBrokenTrajectorySpace c p q) :
    hJ.autonomousLevelPath hωe (isMorse_neg_iff.1 hf).contMDiff hc hnd
        ((hωe.Ioo_contractibleLoopAction_eq_of_const_eq hp hq).trans_subset hdense)
        (hti.brokenTrajectorySpaceHomeomorph c hJ hωe
          ((isMorse_neg_iff.1 hf).contMDiff.of_le (by simp)) hε hXH hX hp hq w) =
      (hX.morseLevelPath hf (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
        (inclusion (IsAdaptedPseudoGradient.morseBrokenTrajectorySpace_subset _ _) w)).map
          ContinuousMap.const' := by
  have hp' : contractibleLoopAction ω.val (fun _ ↦ H) x₀ = (-H) p := by
    rw [← hp]; exact hωe.contractibleLoopAction_const_autonomous p
  have hq' : contractibleLoopAction ω.val (fun _ ↦ H) x₁ = (-H) q := by
    rw [← hq]; exact hωe.contractibleLoopAction_const_autonomous q
  refine (eq_floerLevelPath _ _ _ _ _ _ _ _ _ _ _ _ ?_ fun i t ↦ ?_).symm
  · rw [MoorePath.length_map, IsAdaptedPseudoGradient.length_morseLevelPath, hp', hq']
  · have hi : c i ∈ Ioo ((-H) q) ((-H) p) := by rw [← hp', ← hq']; exact i.property
    have hlev : (-H) p - ((contractibleLoopAction ω.val (fun _ ↦ H) x₀ - c i).toNNReal : ℝ) =
        c i := by
      rw [hp', Real.coe_toNNReal _ (sub_nonneg.2 hi.2.le), sub_sub_cancel]
    rw [MoorePath.map_apply, IsAdaptedPseudoGradient.morseLevelPath_apply, hlev,
      hti.brokenTrajectorySpaceHomeomorph_apply, mul_zero, Flow.map_zero_apply,
      ContinuousMap.coe_const', ContinuousMap.const_apply]
    exact hX.morseLevelPoint_apply_level hf
      (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
      (IsAdaptedPseudoGradient.morseBrokenTrajectorySpace_subset _ _ w.property) ⟨i, hi⟩

variable (hc : ∀ i (p : criticalPoints 𝓘(ℝ, E) (-H)), c i ≠ (-H) p)
  (hdense : ∀ p q : criticalPoints 𝓘(ℝ, E) (-H), Ioo ((-H) q) ((-H) p) ⊆ closure (range c))
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) (-H))]
  [Fintype (contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1)]
  {indM : criticalPoints 𝓘(ℝ, E) (-H) → ℤ}
  {ind : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1 → ℤ}
  {d : ℤ} (hind : ∀ x, ind x = indM (hti.orbitEquivCriticalPoints hJ.isNondegenerate hH x) + d)

/-- **The Floer chain system of a Morse chain system.** A twisting chain system on the spaces of
broken trajectories of `X` between the critical points of `-H`, reindexed along the bijection with
the contractible one-periodic orbits of `H` and pushed forward along the homeomorphisms
`brokenTrajectorySpaceHomeomorph`, is a twisting chain system on the compactified Floer moduli
spaces. The grading of the orbits may differ from that of the critical points by a constant `d`. -/
def floerChainSystem
    (S : TwistingChainSystem indM (hX.morseBrokenTrajectorySpaceComp hc) R) :
    TwistingChainSystem ind (hJ.autonomousBrokenTrajectorySpaceComp hωe hH
      (hti.ne_contractibleLoopAction hJ.isNondegenerate hH hωe hc)) R :=
  ((S.reindex (hti.orbitEquivCriticalPoints hJ.isNondegenerate hH) fun _ ↦ rfl).regrade d hind).map
    (fun x y ↦ ContinuousMap.ofClass (hti.brokenTrajectorySpaceHomeomorph c hJ hωe
      (hH.of_le (by simp)) hε hXH hX
      (hti.const_orbitEquivCriticalPoints hJ.isNondegenerate hH x)
      (hti.const_orbitEquivCriticalPoints hJ.isNondegenerate hH y)))
    fun _ _ _ u v ↦ hti.brokenTrajectorySpaceHomeomorph_morseBrokenTrajectorySpaceComp hJ hωe
      hε hXH hX hH hc _ _ _ u v

/-- The chains of the Floer chain system are the push-forwards of the Morse chains along the
homeomorphisms of trajectory spaces. -/
@[simp]
theorem floerChainSystem_chain
    (S : TwistingChainSystem indM (hX.morseBrokenTrajectorySpaceComp hc) R)
    (x y : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1) :
    (hti.floerChainSystem hJ hωe hH hε hXH hX hc hind S).chain x y =
      cubicalChainSumMap R (ContinuousMap.ofClass
        (hti.brokenTrajectorySpaceHomeomorph c hJ hωe (hH.of_le (by simp)) hε hXH hX
          (hti.const_orbitEquivCriticalPoints hJ.isNondegenerate hH x)
          (hti.const_orbitEquivCriticalPoints hJ.isNondegenerate hH y)))
        (S.chain (hti.orbitEquivCriticalPoints hJ.isNondegenerate hH x)
          (hti.orbitEquivCriticalPoints hJ.isNondegenerate hH y)) := by
  rw [floerChainSystem]
  exact (TwistingChainSystem.map_chain _ _ _ _).trans
    (congrArg _ ((congrFun₂ (TwistingChainSystem.regrade_chain _ _ _) x y).trans
      (TwistingChainSystem.reindex_chain _ _ _ x y)))

section Representing

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [CompactSpace M] [T2Space M] {ω : SmoothTwoForm 𝓘(ℝ, E) M} {H : M → ℝ}
  {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {ι : Type} {c : ι → ℝ}

/-- **Representing chain systems.** If a twisting chain system on the spaces of broken trajectories
of `X`, graded by the Morse index of `-H`, represents the fundamental classes of these spaces
relative to their boundaries, then its image on the compactified Floer moduli spaces of `H`, with
the orbits graded by the Morse index up to a constant `d`, represents classes `μ x y` of these
spaces relative to their boundaries, and for `ind y < ind x` the class `μ x y` generates the local
homology at every unbroken Floer trajectory from `x` to `y`. For the other pairs of orbits nothing
is claimed. -/
theorem exists_isFundamentalClassRel_and_isRepresenting_floerChainSystem
    (hti : ω.HasTimeIndependentFloerTrajectories H J₀) (hJ : ω.Tames J₀)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) H)
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ε : ℝ} (hε : 0 < ε)
    (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
    (hX : IsAdaptedPseudoGradient (-H) X)
    (hc : ∀ i (p : criticalPoints 𝓘(ℝ, E) (-H)), c i ≠ (-H) p)
    [Fintype (criticalPoints 𝓘(ℝ, E) (-H))]
    [Fintype (contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1)]
    {ind : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1 → ℤ}
    {d : ℤ} (hind : ∀ x, ind x = (manifoldMorseIndex 𝓘(ℝ, E) (-H)
      (hti.orbitEquivCriticalPoints hJ.isNondegenerate hH x) : ℤ) + d)
    {k : Type} [CommRing k]
    {S : TwistingChainSystem
      (M := fun p q : criticalPoints 𝓘(ℝ, E) (-H) ↦ TopCat.of (hX.morseBrokenTrajectorySpace c p q))
      (fun p : criticalPoints 𝓘(ℝ, E) (-H) ↦ (manifoldMorseIndex 𝓘(ℝ, E) (-H) p : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : hX.RepresentsFundamentalClasses hc S) :
    ∃ μ : ∀ x y : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
        ((TopPair.ofSubset (X := TopCat.of (floerBrokenTrajectorySpace ω (fun _ ↦ H)
          (fun _ ↦ J₀.almostComplexStructureAt) c x y))
          (floerBrokenTrajectorySpaceBoundary ω (fun _ ↦ H)
            (fun _ ↦ J₀.almostComplexStructureAt) c x y)).cubicalChainComplex k).homology
          (ind x - ind y - 1).toNat,
      (∀ x y, ind y < ind x → IsFundamentalClassRel (μ x y)) ∧
      TwistingChainSystem.IsRepresenting
        (M := fun x y : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1 ↦
          TopCat.of (floerBrokenTrajectorySpace ω (fun _ ↦ H)
            (fun _ ↦ J₀.almostComplexStructureAt) c x y))
        (ι := hJ.autonomousBrokenTrajectorySpaceComp hωe hH
          (hti.ne_contractibleLoopAction hJ.isNondegenerate hH hωe hc))
        (fun x y ↦ floerBrokenTrajectorySpaceBoundary ω (fun _ ↦ H)
          (fun _ ↦ J₀.almostComplexStructureAt) c x y)
        (hti.floerChainSystem hJ hωe hH hε hXH hX hc hind S) μ := by
  obtain ⟨μ, hμ, hS⟩ := (hX.representsFundamentalClasses_iff hc).1 hS
  let e := hti.orbitEquivCriticalPoints hJ.isNondegenerate hH
  let g (x y) := hti.brokenTrajectorySpaceHomeomorph c hJ hωe (hH.of_le (by simp)) hε hXH hX
    (hti.const_orbitEquivCriticalPoints hJ.isNondegenerate hH x)
    (hti.const_orbitEquivCriticalPoints hJ.isNondegenerate hH y)
  have hg (x y w) : w ∈ hX.morseBrokenTrajectorySpaceBoundary c _ _ ↔ g x y w ∈ _ :=
    (hti.brokenTrajectorySpaceHomeomorph_mem_floerBrokenTrajectorySpaceBoundary_iff hJ hωe
      (hH.of_le (by simp)) hε hXH hX _ _).symm
  -- The shift `d` of the grading cancels in the degrees of the classes.
  have hdeg (x y) : ind x - ind y - 1 = (manifoldMorseIndex 𝓘(ℝ, E) (-H) (e x) : ℤ) -
      manifoldMorseIndex 𝓘(ℝ, E) (-H) (e y) - 1 := by
    rw [hind, hind, add_sub_add_right_eq_sub]
  have key (x y : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1) :
      ∃ μ : ((TopPair.ofSubset (X := TopCat.of (floerBrokenTrajectorySpace ω (fun _ ↦ H)
        (fun _ ↦ J₀.almostComplexStructureAt) c x y))
        (floerBrokenTrajectorySpaceBoundary ω (fun _ ↦ H)
          (fun _ ↦ J₀.almostComplexStructureAt) c x y)).cubicalChainComplex k).homology
          (ind x - ind y - 1).toNat, ind y < ind x → IsFundamentalClassRel μ ∧
        IsRepresentingChain ((hti.floerChainSystem hJ hωe hH hε hXH hX hc hind S).chain x y) μ := by
    rw [hdeg, hind x, hind y, add_lt_add_iff_right, Int.ofNat_lt, floerChainSystem_chain]
    exact ⟨_, fun hyx ↦ ⟨(hμ _ _ hyx).map_homeomorph (g x y) (hg x y),
      ((TwistingChainSystem.isRepresenting_iff _ _).1 hS _ _ (Int.ofNat_lt.2 hyx)).map
        (TopCat.ofHom (g x y).toContinuousMap) fun w ↦ (hg x y w).1⟩⟩
  choose μ h using key
  exact ⟨μ, fun x y hyx ↦ (h x y hyx).1,
    (TwistingChainSystem.isRepresenting_iff _ _).2 fun x y hyx ↦ (h x y hyx).2⟩

end Representing

section Cocycle

variable {Y : Type*} [TopologicalSpace Y] {θ : C(C(AddCircle (1 : ℝ), M), Y)} {y₀ : Y}
  (hθ : ∀ p : criticalPoints 𝓘(ℝ, E) (-H), θ.comp ContinuousMap.const' (p : M) = y₀)

/-- **The Floer cocycle is the Morse cocycle on the constant loops.** Let `-H` be Morse, let the
contractible one-periodic orbits of `H` be nondegenerate, and let the levels avoid the critical
values of `-H` and be dense between them. The Barraud–Cornea cocycle of the Floer moduli spaces of
`H`, for the image of a Morse chain system `S` and evaluated through a map `θ` of the free loop
space which collapses the constant loops at the critical points, has at the orbits `x` and `y` the
entry of the Barraud–Cornea cocycle of `S`, evaluated through `θ` on the constant loops, at the
critical points of `x` and `y`. -/
theorem autonomousBarraudCorneaCocycle_floerChainSystem_m
    (hind : ∀ x, ind x = indM (hti.orbitEquivCriticalPoints hJ.isNondegenerate
      (isMorse_neg_iff.1 hf).contMDiff x) + d)
    (S : TwistingChainSystem indM (hX.morseBrokenTrajectorySpaceComp hc) R)
    (x y : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1) :
    (hJ.autonomousBarraudCorneaCocycle hωe (isMorse_neg_iff.1 hf).contMDiff
        (hti.ne_contractibleLoopAction hJ.isNondegenerate (isMorse_neg_iff.1 hf).contMDiff hωe hc)
        hnd
        (hti.Ioo_contractibleLoopAction_subset hJ.isNondegenerate (isMorse_neg_iff.1 hf).contMDiff
          hωe hdense)
        (hti.apply_orbitCircleLoop_eq hJ.isNondegenerate (isMorse_neg_iff.1 hf).contMDiff hθ)
        (hti.floerChainSystem hJ hωe (isMorse_neg_iff.1 hf).contMDiff hε hXH hX hc hind S)).m x y =
      (hX.barraudCorneaCocycle hf hdense hθ hc S).m
        (hti.orbitEquivCriticalPoints hJ.isNondegenerate (isMorse_neg_iff.1 hf).contMDiff x)
        (hti.orbitEquivCriticalPoints hJ.isNondegenerate (isMorse_neg_iff.1 hf).contMDiff y) := by
  rw [IsAdaptedPseudoGradient.barraudCorneaCocycle_m]
  refine (floerBarraudCorneaCocycle_m ..).trans ?_
  rw [floerChainSystem_chain, ← LinearMap.comp_apply, ← cubicalChainSumMap_comp]
  -- The loop of the image of a broken Morse trajectory is the loop of the trajectory.
  refine congrArg (cubicalChainSumMap R · _) (ContinuousMap.ext fun w ↦ MooreLoopSpace.ext ?_)
  refine (toMoorePath_floerLoopEvaluation ..).trans <| (congrArg (MoorePath.map θ)
    (hti.autonomousLevelPath_brokenTrajectorySpaceHomeomorph hJ hωe hε hXH hX hf hnd _ _ _
      (hdense _ _) w)).trans ?_
  rw [MoorePath.map_map]
  exact (IsAdaptedPseudoGradient.toMoorePath_morseLoopEvaluation ..).symm

/-- **The Floer cocycle is the image of the Morse cocycle**, under the hypotheses of
`autonomousBarraudCorneaCocycle_floerChainSystem_m`. If `θ` on the constant loops is
`ψ ∘ θ₀`, for a map `θ₀` of `M` which sends the critical points to `z₀`, then the entries of the
Floer cocycle evaluated through `θ` are the images under `C_*(Ωψ)` of the entries of the Morse
cocycle evaluated through `θ₀`. For the inclusion `ψ = i` of the constant loops in the free loop
space, this is the map `(Ωi)_*`. -/
theorem autonomousBarraudCorneaCocycle_floerChainSystem_m_eq_loopChainMap
    {Z : Type*} [TopologicalSpace Z] {θ₀ : C(M, Z)} {z₀ : Z}
    (hθ₀ : ∀ p : criticalPoints 𝓘(ℝ, E) (-H), θ₀ p = z₀) {ψ : C(Z, Y)} (hψ : ψ z₀ = y₀)
    (hcomp : θ.comp ContinuousMap.const' = ψ.comp θ₀)
    (hind : ∀ x, ind x = indM (hti.orbitEquivCriticalPoints hJ.isNondegenerate
      (isMorse_neg_iff.1 hf).contMDiff x) + d)
    (S : TwistingChainSystem indM (hX.morseBrokenTrajectorySpaceComp hc) R)
    (x y : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1) :
    (hJ.autonomousBarraudCorneaCocycle hωe (isMorse_neg_iff.1 hf).contMDiff
        (hti.ne_contractibleLoopAction hJ.isNondegenerate (isMorse_neg_iff.1 hf).contMDiff hωe hc)
        hnd
        (hti.Ioo_contractibleLoopAction_subset hJ.isNondegenerate (isMorse_neg_iff.1 hf).contMDiff
          hωe hdense)
        (hti.apply_orbitCircleLoop_eq hJ.isNondegenerate (isMorse_neg_iff.1 hf).contMDiff
          (θ := θ) fun p ↦
          (DFunLike.congr_fun hcomp (p : M)).trans ((congrArg ψ (hθ₀ p)).trans hψ))
        (hti.floerChainSystem hJ hωe (isMorse_neg_iff.1 hf).contMDiff hε hXH hX hc hind S)).m x y =
      loopChainMap R ψ hψ ((hX.barraudCorneaCocycle hf hdense hθ₀ hc S).m
        (hti.orbitEquivCriticalPoints hJ.isNondegenerate (isMorse_neg_iff.1 hf).contMDiff x)
        (hti.orbitEquivCriticalPoints hJ.isNondegenerate (isMorse_neg_iff.1 hf).contMDiff y)) := by
  have hθ (p : criticalPoints 𝓘(ℝ, E) (-H)) : θ.comp ContinuousMap.const' (p : M) = y₀ :=
    (DFunLike.congr_fun hcomp (p : M)).trans ((congrArg ψ (hθ₀ p)).trans hψ)
  rw [hti.autonomousBarraudCorneaCocycle_floerChainSystem_m hJ hωe hε hXH hX hf hnd hc hdense
    hθ hind, ← TwistingCocycle.map_m,
    hX.map_loopChainMap_barraudCorneaCocycle hf hdense hθ₀ ψ hψ hc]
  simp only [hcomp]

end Cocycle

end HasTimeIndependentFloerTrajectories

end TauCeti.SmoothTwoForm
