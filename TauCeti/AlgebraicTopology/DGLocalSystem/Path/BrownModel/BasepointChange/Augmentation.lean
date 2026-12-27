/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Homotopy
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.BasepointChange
import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Lifting
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.DerivedTensor
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Pairing.Augmentation

/-!
# Continuation cocycles through path chains are detected by augmentations

Let `mP` and `mQ` be finite twisting cocycles over the chains on the Moore loops at two points `a`
and `b` of a space `B`. A continuation cocycle from `mP` to `mQ` through the chain bimodule
`C_*(P_{a→b} B)` of Moore paths (`TauCeti.BimoduleContinuationCocycle`,
`TauCeti.pathChainBimodule`) compares the twisted complexes of a DG local system at `a` and of its
change of basepoint to `b`. This file shows that, up to homotopy, such a cocycle `ν` is determined
by finitely many elements of the ground ring as soon as `mQ` is the cocycle of a Brown model `𝓜` at
`b` (`TauCeti.BrownModel`), with comparison map `g`: the numbers

`Σ_y ε(ν x y) ε(g y)`,   for the generators `x` of index `0`,

where `ε` is the augmentation of cubical chains. Two continuation cocycles with the same numbers are
joined by a parametrized cocycle
(`TauCeti.BrownModel.nonempty_bimoduleParametrizedCocycle_of_augmentation_eq`), so they induce the
same map in homology for every DG local system
(`TauCeti.BrownModel.homologyMap_continuationHom_eq_of_augmentation_eq`). In particular it suffices
that the entries of the two cocycles between generators of index `0` have the same augmentations.

This is the version with moving basepoints of
`TauCeti.BrownModel.nonempty_rowFiniteParametrizedCocycle_of_augmentation_eq`, which concerns
continuation cocycles over the loops at a single point. The change of basepoint of the Brown model
from `b` to `a`, the twisted complex of `mQ` with coefficients in `C_*(P_{a→b} B)`, is
quasi-isomorphic to the chains on the contractible space of paths from `a`
(`TauCeti.BrownModel.exists_coefficientDifferential_eq_and_basepointChangeComparison_add_eq`), hence
to the ground ring through the augmentation. The free module on the generators of `mP` is semi-free,
so chain maps from it into this complex are determined up to homotopy by their augmentations, which
vanish off index `0` by degree.

## Main results

* `TauCeti.BrownModel.nonempty_bimoduleParametrizedCocycle_of_augmentation_eq`: continuation
  cocycles through the path chains with the same augmentations are joined by a parametrized cocycle.
* `TauCeti.BrownModel.nonempty_bimoduleParametrizedCocycle_of_forall_augmentation_eq`: the same when
  the entries between generators of index `0` have the same augmentations.
* `TauCeti.BrownModel.homologyMap_continuationHom_eq_of_augmentation_eq`: their continuation maps
  agree in homology.
* `TauCeti.BrownModel.homologyMap_continuationHom_eq_of_forall_augmentation_eq`: so do they when
  the entries between generators of index `0` have the same augmentations.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 2 and 6 and §7.1.
-/

public section

noncomputable section

universe u v uP

namespace TauCeti

namespace BrownModel

variable {B : Type u} [TopologicalSpace B] {a b : B} {H : Type*} {R : Type u} [CommRing R]
  {P Q : Type uP} [Fintype P] [Fintype Q] {ind : P → ℤ} {indQ : Q → ℤ}

/-- The augmentation of the basepoint-change comparison of a coefficient vector on finitely many
generators. -/
private theorem cubicalChainModuleAugmentation_basepointChangeComparison
    (𝓜 : BrownModel B b H R Q indQ)
    (f : Q → cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    cubicalChainModuleAugmentation (MoorePathFrom B a) H R
        (𝓜.basepointChangeComparison a (Finsupp.equivFunOnFinite.symm f)) =
      ∑ y, cubicalChainModuleAugmentation _ _ R (f y) *
        cubicalChainModuleAugmentation _ H R (𝓜.comparison y) := by
  rw [basepointChangeComparison_def, cubicalChainModuleAugmentation_coefficientPairing,
    Finsupp.sum_fintype _ _ (by simp)]
  simp

/-- The comparison of the change of basepoint from `b` to `a` of a Brown model on finitely many
generators, read on functions on the generators, as a map of left modules over the loop chains
at `a`. -/
private def finiteComparison (𝓜 : BrownModel B b H R Q indQ) (a : B) :
    (Q → cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R)
      →ₗ[loopChainAlgebra B a R] cubicalChainModule (MoorePathFrom B a) H R where
  toFun f := 𝓜.basepointChangeComparison a (Finsupp.equivFunOnFinite.symm f)
  map_add' f f' := by
    rw [← map_add]
    exact congrArg _ (Finsupp.ext fun _ ↦ by simp)
  map_smul' c f := by
    rw [RingHom.id_apply, ← basepointChangeComparison_smul]
    exact congrArg _ (Finsupp.ext fun _ ↦ by simp)

/-- Unfold `finiteComparison`. -/
private theorem finiteComparison_apply (𝓜 : BrownModel B b H R Q indQ)
    (f : Q → cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
    𝓜.finiteComparison a f = 𝓜.basepointChangeComparison a (Finsupp.equivFunOnFinite.symm f) :=
  rfl

/-- The comparison preserves degrees, for the total degree of the twisted complex. -/
private theorem finiteComparison_mem (𝓜 : BrownModel B b H R Q indQ) {n : ℤ}
    {f : Q → cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R}
    (hf : f ∈ twistedTotalGrading
      (cubicalChainModuleGrading (MoorePathBetween B a b) (MooreLoopSpace B b) R) indQ n) :
    𝓜.finiteComparison a f ∈ cubicalChainModuleGrading (MoorePathFrom B a) H R n := by
  rw [finiteComparison_apply, basepointChangeComparison_def]
  simpa only [add_zero] using coefficientPairing_mem_cubicalChainModuleGrading (j := 0)
    (fun y ↦ by simpa only [add_zero] using 𝓜.comparison_mem y) _
    ((mem_rowFiniteTotalGrading_iff _ _).2 fun y ↦ by
      simpa only [Finsupp.equivFunOnFinite_symm_apply_apply] using
        mem_twistedTotalGrading_iff.1 hf y)

variable {mP : TwistingCocycle (R := R) (A := loopChainAlgebra B a R)
    (cubicalChainGrading (MooreLoopSpace B a) R) (cubicalChainDifferential (MooreLoopSpace B a) R)
    P ind}
  {mQ : TwistingCocycle (R := R) (A := loopChainAlgebra B b R)
    (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
    Q indQ}

/-- **The change of basepoint of a Brown model is quasi-isomorphic to the ground ring**, through the
comparison followed by the augmentation, on finitely many generators. -/
private theorem exists_twistedDifferential_eq_and_add_eq (𝓜 : BrownModel B b H R Q indQ)
    (hm : 𝓜.cocycle = mQ.toRowFinite) (hab : Nonempty (MoorePathBetween B a b))
    (c : Q → cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R)
    (w : Bimodule (loopChainAugmentation B a R).toGradedAlgHom.toAlgHom)
    (hc : twistedDifferential mQ.m
      (cubicalChainModuleGrading (MoorePathBetween B a b) (MooreLoopSpace B b) R)
      (cubicalChainModuleDifferential (MoorePathBetween B a b) (MooreLoopSpace B b) R) c = 0)
    (hw : pathFromChainAugmentationHom B a H R (𝓜.finiteComparison a c) =
      (loopChainAugmentation B a R).bimoduleDifferential w) :
    ∃ u v, twistedDifferential mQ.m
        (cubicalChainModuleGrading (MoorePathBetween B a b) (MooreLoopSpace B b) R)
        (cubicalChainModuleDifferential (MoorePathBetween B a b) (MooreLoopSpace B b) R) u = c ∧
      pathFromChainAugmentationHom B a H R (𝓜.finiteComparison a u) +
        (loopChainAugmentation B a R).bimoduleDifferential v = w := by
  -- On finitely supported vectors, both the comparison and the augmentation are
  -- quasi-isomorphisms.
  have hd (f : Q → cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) :
      𝓜.cocycle.coefficientDifferential
          (cubicalChainModule_isDGRightModule (MoorePathBetween B a b) (MooreLoopSpace B b) R)
          (Finsupp.equivFunOnFinite.symm f) =
        Finsupp.equivFunOnFinite.symm (twistedDifferential mQ.m
          (cubicalChainModuleGrading (MoorePathBetween B a b) (MooreLoopSpace B b) R)
          (cubicalChainModuleDifferential (MoorePathBetween B a b) (MooreLoopSpace B b) R) f) := by
    refine Finsupp.equivFunOnFinite.injective ?_
    have h := 𝓜.cocycle.linearEquivFunOnFinite_coefficientDifferential
      (cubicalChainModule_isDGRightModule (MoorePathBetween B a b) (MooreLoopSpace B b) R)
      (Finsupp.equivFunOnFinite.symm f)
    have hm' : (fun x y ↦ 𝓜.cocycle.m x y) = mQ.m := by
      funext x y
      rw [hm, TwistingCocycle.toRowFinite_m]
    rw [hm'] at h
    ext1 y
    simpa using congrFun h y
  obtain ⟨u, v, hu, hv⟩ := exists_differential_eq_and_comp_add_eq
    (g := 𝓜.basepointChangeComparison a)
    (f := (pathFromChainAugmentationHom B a H R).restrictScalars R)
    (𝓜.basepointChangeComparison_coefficientDifferential a)
    pathFromChainAugmentationHom_differential
    (𝓜.exists_coefficientDifferential_eq_and_basepointChangeComparison_add_eq hab)
    exists_differential_eq_and_pathFromChainAugmentationHom_add_eq
    (Finsupp.equivFunOnFinite.symm c) w (by rw [hd, hc]; ext; simp) hw
  refine ⟨Finsupp.equivFunOnFinite u, v, ?_, ?_⟩
  · refine Finsupp.equivFunOnFinite.symm.injective ?_
    rw [← hd, Equiv.symm_apply_apply, hu]
  · rw [finiteComparison_apply, Equiv.symm_apply_apply]
    exact hv

/-- **Continuation cocycles through the path chains are detected by augmentations.** Let `𝓜` be a
Brown model at `b`, with cocycle the finite twisting cocycle `mQ`, and `mP` a finite twisting
cocycle over the loop chains at a point `a`. Two continuation cocycles `ν₀` and `ν₁` from `mP` to
`mQ` through `C_*(P_{a→b} B)` such that the sums `Σ_y ε(νᵢ x y) ε(g y)`, for
the comparison `g` of `𝓜`, agree at every generator `x` of index `0` are joined by a parametrized
cocycle. -/
theorem nonempty_bimoduleParametrizedCocycle_of_augmentation_eq (𝓜 : BrownModel B b H R Q indQ)
    (hm : 𝓜.cocycle = mQ.toRowFinite)
    (ν₀ ν₁ : BimoduleContinuationCocycle mP mQ (pathChainBimodule B a b R))
    (hε : ∀ x, ind x = 0 →
      ∑ y, cubicalChainModuleAugmentation (MoorePathBetween B a b) (MooreLoopSpace B b) R
          (ν₀.ν x y) * cubicalChainModuleAugmentation (MoorePathFrom B b) H R (𝓜.comparison y) =
        ∑ y, cubicalChainModuleAugmentation (MoorePathBetween B a b) (MooreLoopSpace B b) R
          (ν₁.ν x y) * cubicalChainModuleAugmentation (MoorePathFrom B b) H R (𝓜.comparison y)) :
    Nonempty (BimoduleParametrizedCocycle ν₀ ν₁) := by
  -- Without paths from `a` to `b` there are no path chains, and the two cocycles are equal.
  rcases isEmpty_or_nonempty (MoorePathBetween B a b) with _ | hab
  · exact ⟨.ofEq (BimoduleContinuationCocycle.ext fun _ _ ↦ Subsingleton.elim
      (α := cubicalChainModule (MoorePathBetween B a b) (MooreLoopSpace B b) R) _ _)⟩
  -- The left action of the loop chains on `{}_ε R` respects degrees; the instance has to be
  -- supplied, since the grading of the loop chains is stated with the direct-sum module structure.
  have := DGAlgHom.bimoduleGradedSMulLeft (loopChainAugmentation B a R)
  -- The rows of the two cocycles have the same image in the ground ring: by hypothesis in index
  -- `0`, and by degree otherwise.
  have hrow (x : P) : pathFromChainAugmentationHom B a H R (𝓜.finiteComparison a (ν₁.ν x)) =
      pathFromChainAugmentationHom B a H R (𝓜.finiteComparison a (ν₀.ν x)) :=
    pathFromChainAugmentationHom_eq_of_augmentation_eq
      (𝓜.finiteComparison_mem (ν₁.ν_mem_twistedTotalGrading x))
      (𝓜.finiteComparison_mem (ν₀.ν_mem_twistedTotalGrading x)) fun hx ↦ by
        rw [finiteComparison_apply, finiteComparison_apply,
          cubicalChainModuleAugmentation_basepointChangeComparison,
          cubicalChainModuleAugmentation_basepointChangeComparison]
        exact (hε x (neg_eq_zero.1 hx)).symm
  exact BimoduleContinuationCocycle.nonempty_bimoduleParametrizedCocycle_of_homotopy
    (loopChainAugmentation B a R).isDGBimodule.toIsDGLeftModule
    (φ := pathFromChainAugmentationHom B a H R ∘ₗ 𝓜.finiteComparison a)
    (LinearMap.isHomogeneous_def.2 fun _ _ hf ↦ by
      simpa using pathFromChainAugmentationHom_mem (𝓜.finiteComparison_mem hf))
    (𝓜.exists_twistedDifferential_eq_and_add_eq hm hab) ν₀ ν₁ (k := 0) (fun _ ↦ zero_mem _)
    fun x ↦ by simp [hrow x]

/-- **The continuation map through the path chains is determined in homology by augmentations.**
For two continuation cocycles `ν₀` and `ν₁` through `C_*(P_{a→b} B)` into the cocycle `mQ` of a
Brown model `𝓜` at `b`, such that the sums `Σ_y ε(νᵢ x y) ε(g y)`, for the comparison `g` of `𝓜`,
agree at every generator `x` of index `0`, the continuation maps into the twisted complex of the
change of basepoint agree in homology, for every DG local system `𝓕` at `a`. -/
theorem homologyMap_continuationHom_eq_of_augmentation_eq (𝓜 : BrownModel B b H R Q indQ)
    (hm : 𝓜.cocycle = mQ.toRowFinite)
    (ν₀ ν₁ : BimoduleContinuationCocycle mP mQ (pathChainBimodule B a b R))
    (hε : ∀ x, ind x = 0 →
      ∑ y, cubicalChainModuleAugmentation (MoorePathBetween B a b) (MooreLoopSpace B b) R
          (ν₀.ν x y) * cubicalChainModuleAugmentation (MoorePathFrom B b) H R (𝓜.comparison y) =
        ∑ y, cubicalChainModuleAugmentation (MoorePathBetween B a b) (MooreLoopSpace B b) R
          (ν₁.ν x y) * cubicalChainModuleAugmentation (MoorePathFrom B b) H R (𝓜.comparison y))
    (𝓕 : DGLocalSystem.{max u v} B a R) (n : ℤ) :
    HomologicalComplex.homologyMap (ν₀.continuationHom 𝓕) n =
      HomologicalComplex.homologyMap (ν₁.continuationHom 𝓕) n :=
  have ⟨η⟩ := 𝓜.nonempty_bimoduleParametrizedCocycle_of_augmentation_eq hm ν₀ ν₁ hε
  η.homologyMap_continuationHom_eq 𝓕 n

/-- **Continuation cocycles through the path chains are detected by the augmentations of their
entries in index `0`**: two continuation cocycles through `C_*(P_{a→b} B)` into the cocycle of a
Brown model at `b` whose entries between generators of index `0` have the same augmentations are
joined by a parametrized cocycle. The other entries out of a generator of index `0` have
augmentation zero, by degree. -/
theorem nonempty_bimoduleParametrizedCocycle_of_forall_augmentation_eq
    (𝓜 : BrownModel B b H R Q indQ) (hm : 𝓜.cocycle = mQ.toRowFinite)
    (ν₀ ν₁ : BimoduleContinuationCocycle mP mQ (pathChainBimodule B a b R))
    (hε : ∀ x y, ind x = 0 → indQ y = 0 →
      cubicalChainModuleAugmentation (MoorePathBetween B a b) (MooreLoopSpace B b) R (ν₀.ν x y) =
        cubicalChainModuleAugmentation (MoorePathBetween B a b) (MooreLoopSpace B b) R
          (ν₁.ν x y)) :
    Nonempty (BimoduleParametrizedCocycle ν₀ ν₁) := by
  refine 𝓜.nonempty_bimoduleParametrizedCocycle_of_augmentation_eq hm ν₀ ν₁ fun x hx ↦ ?_
  refine Finset.sum_congr rfl fun y _ ↦ congrArg (· * _) ?_
  by_cases hy : indQ y = 0
  · exact hε x y hx hy
  · rw [cubicalChainModuleAugmentation_eq_zero_of_mem (by omega) (ν₀.mem_graded x y),
      cubicalChainModuleAugmentation_eq_zero_of_mem (by omega) (ν₁.mem_graded x y)]

/-- Continuation cocycles through the path chains whose entries between generators of index `0`
have the same augmentations induce the same map in homology. -/
theorem homologyMap_continuationHom_eq_of_forall_augmentation_eq (𝓜 : BrownModel B b H R Q indQ)
    (hm : 𝓜.cocycle = mQ.toRowFinite)
    (ν₀ ν₁ : BimoduleContinuationCocycle mP mQ (pathChainBimodule B a b R))
    (hε : ∀ x y, ind x = 0 → indQ y = 0 →
      cubicalChainModuleAugmentation (MoorePathBetween B a b) (MooreLoopSpace B b) R (ν₀.ν x y) =
        cubicalChainModuleAugmentation (MoorePathBetween B a b) (MooreLoopSpace B b) R (ν₁.ν x y))
    (𝓕 : DGLocalSystem.{max u v} B a R) (n : ℤ) :
    HomologicalComplex.homologyMap (ν₀.continuationHom 𝓕) n =
      HomologicalComplex.homologyMap (ν₁.continuationHom 𝓕) n :=
  have ⟨η⟩ := 𝓜.nonempty_bimoduleParametrizedCocycle_of_forall_augmentation_eq hm ν₀ ν₁ hε
  η.homologyMap_continuationHom_eq 𝓕 n

end BrownModel

end TauCeti
