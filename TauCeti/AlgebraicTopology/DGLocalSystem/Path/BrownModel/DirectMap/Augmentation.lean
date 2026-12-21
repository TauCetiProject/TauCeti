/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectMap.Functoriality
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.DerivedTensor
public import TauCeti.Algebra.Homology.Linear

/-!
# Continuation cocycles out of Brown models are detected by augmentations

Let `M` and `N` be Brown models at `b ∈ B` and `b' ∈ B'` (`TauCeti.BrownModel`), with comparisons
`g_M : K_{m_M} → C_*(P_b B)` and `g_N : K_{m_N} → C_*(P_{b'} B')`, and `φ : B → B'` a map with
`φ b = b'`. The direct maps of homology with DG coefficients and their identification with maps
of total spaces (`TauCeti.BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom`) are
stated for a continuation cocycle `ν` from `C_*(Ωφ) ∘ m_M` to `m_N` together with a homotopy `k`,
of degree `-1` and given on the generators, from `g_N ∘ ν` to the push-forward `φ_* g_M`. This
file shows that such a homotopy exists as soon as `ν` preserves the augmentations of the generators
of index zero, `ε(g_M(x)) = ε(g_N(ν x))`
(`TauCeti.BrownModel.exists_homotopy_of_augmentation_eq`), and that the condition is necessary
when no generator has index `-1` (`TauCeti.BrownModel.exists_homotopy_iff_augmentation_eq`). So a
continuation cocycle lifts `φ` as soon as its degree-zero part does. Direct maps along such
cocycles are functorial in homology: they do not depend on the cocycle, the identity goes to the
identity, and composites go to composites
(`TauCeti.BrownModel.homologyMap_directMap_eq_of_augmentation_eq`,
`TauCeti.BrownModel.homologyMap_directMap_id_of_augmentation_eq`,
`TauCeti.BrownModel.homologyMap_directMap_comp_of_augmentation_eq`). They also correspond to the
maps of total spaces under Brown's theorem
(`BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq`, in the
namespace `TauCeti`). The file also compares two arbitrary continuation cocycles from
`C_*(Ωφ) ∘ m_M` to `m_N`, neither of which needs to lift `φ`, by their augmentations, and treats
the continuation cocycles multiplying the augmentations by a scalar `r`.

The reason is that the based path space is contractible: its augmentation
`TauCeti.pathFromChainAugmentationHom` is a quasi-isomorphism of left modules over the loop chains
onto the ground ring `R`, on which the loop chains act through their augmentation. Since `K_{m_M}`
is semi-free, two chain maps out of it into `C_*(P_{b'} B')` are homotopic as soon as their
composites with this quasi-isomorphism are
(`TauCeti.RowFiniteTwistingCocycle.exists_homotopy_of_homotopy_comp`). The two composites land in
`R`, concentrated in degree zero with zero differential, so they are homotopic exactly when they
are equal, and they can only differ on the generators of index zero.

The same argument compares two continuation cocycles `ν₀` and `ν₁` from `C_*(Ωφ) ∘ m_M` to `m_N`
directly, neither of which needs to lift `φ`: if `g_N(ν₀ x)` and `g_N(ν₁ x)` have the same
augmentation on every generator `x` of index zero, then `ν₀` and `ν₁` are joined by a parametrized
cocycle (`TauCeti.BrownModel.nonempty_rowFiniteParametrizedCocycle_of_augmentation_eq`), so their
direct maps are chain homotopic for every DG local system
(`TauCeti.BrownModel.nonempty_homotopy_directMap_of_augmentation_eq`). Comparing `ν` with `r`
times a lift (`TauCeti.RowFiniteContinuationCocycle.directMap_smul`) shows that a continuation
cocycle multiplying the augmentations of the generators of index zero by a scalar `r`,
`ε(g_N(ν x)) = r ε(g_M(x))`, has `r` times the direct map `φ_*` as its direct map in homology
(`TauCeti.BrownModel.homologyMap_directMap_eq_smul_of_augmentation_eq`). Along the identity it is
multiplication by `r` (`TauCeti.BrownModel.homologyMap_directMap_id_eq_smul_of_augmentation_eq`),
and the cocycle is joined to `r` times the identity cocycle
(`TauCeti.BrownModel.exists_rowFiniteParametrizedCocycle_smul_refl_of_augmentation_eq`), a form
that survives transposition to cochains. So an endomorphism of homology with DG coefficients
computed by a continuation cocycle of a Brown model is determined by the augmentations of its
cocycle on the generators of index zero. This is the shape of the relation `f_* f_! = deg f · Id`
of Barraud, Damian, Humilière and Oancea (Proposition 10.6.1) for a map `f` between closed
manifolds of the same dimension, in which the augmentations count the preimages of a point.

For the Barraud–Cornea cocycles of two Morse functions with their evaluated Latour cells
(`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`), the generators are the critical points. When
the Latour cell of each minimum carries a chain of augmentation one, the condition at a minimum `x`
reads `∑_y ε(ν_{x,y}) = 1`, the sum over the minima `y`: the degree-zero part of `ν`, the
classical continuation map in degree zero, preserves the augmentation. This is the form in which
the part of Theorem 7.2.1 of Barraud, Damian, Humilière and Oancea concerning direct maps needs
no homotopy as input.

## Main results

* `TauCeti.BrownModel.exists_homotopy_of_augmentation_eq`: a continuation cocycle preserving the
  augmentations of the generators of index zero lifts `φ_* g_M` along `g_N` up to homotopy.
* `TauCeti.BrownModel.exists_homotopy_iff_augmentation_eq`: when no generator has index `-1`, this
  condition is also necessary.
* `TauCeti.BrownModel.exists_rowFiniteParametrizedCocycle_refl_of_augmentation_eq`,
  `TauCeti.BrownModel.exists_rowFiniteParametrizedCocycle_comp_of_augmentation_eq`: under this
  condition, a lift of the identity is joined by a parametrized cocycle to the identity cocycle,
  and a lift of a composite to the composite of lifts. Unlike the statements in homology, these
  can be transposed, for the dual constructions on cochains.
* `TauCeti.BrownModel.homologyMap_directMap_eq_of_augmentation_eq`,
  `TauCeti.BrownModel.homologyMap_directMap_id_of_augmentation_eq`,
  `TauCeti.BrownModel.homologyMap_directMap_comp_of_augmentation_eq`: under this condition, direct
  maps in homology are independent of the cocycle and functorial.
* `TauCeti.BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq`:
  under this condition, the direct map of a commutative square is the map of total spaces under
  the isomorphisms of Brown's theorem.
* `TauCeti.BrownModel.nonempty_rowFiniteParametrizedCocycle_of_augmentation_eq`,
  `TauCeti.BrownModel.nonempty_homotopy_directMap_of_augmentation_eq`: continuation cocycles with
  the same augmentations are joined by a parametrized cocycle, and have homotopic direct maps.
* `TauCeti.BrownModel.homologyMap_directMap_eq_smul_of_augmentation_eq`,
  `TauCeti.BrownModel.homologyMap_directMap_id_eq_smul_of_augmentation_eq`,
  `TauCeti.BrownModel.exists_rowFiniteParametrizedCocycle_smul_refl_of_augmentation_eq`: a
  continuation cocycle multiplying augmentations by `r` has `r` times the direct map in homology.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1) and
  Proposition 10.6.1.
-/

public section

noncomputable section

open Finsupp CategoryTheory HomologicalComplex

namespace TauCeti

namespace BrownModel

section Lift

universe u uM

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {b : B} {b' : B'} {H : Type*}
  {R : Type u} [CommRing R] {P Q : Type*} {ind : P → ℤ} {indQ : Q → ℤ} {φ : C(B, B')}
  {hb : φ b = b'}

/-- The image `g_N(ν x)` of a generator under a continuation cocycle followed by the comparison of
`N` has the degree of the generator. -/
private theorem linearCombination_comparison_ν_mem (N : BrownModel B' b' H R Q indQ)
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B' b' R)
      (cubicalChainGrading (MooreLoopSpace B' b') R)
      (cubicalChainDifferential (MooreLoopSpace B' b') R) P ind}
    (ν : RowFiniteContinuationCocycle m N.cocycle) (x : P) :
    linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x) ∈
      cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x) :=
  linearCombination_mem_of_mem_rowFiniteTotalGrading N.comparison_mem
    (ν.ν_mem_rowFiniteTotalGrading x)

/-- Two chains on the based path space of the degree `-ind x` of a generator `x` have the same
image under the augmentation `pathFromChainAugmentationHom` as soon as they have the same
augmentation when `x` has index zero: in every other degree both images vanish. -/
private theorem pathFromChainAugmentationHom_eq_of_augmentation_eq {x : P}
    {c₀ c₁ : cubicalChainModule (MoorePathFrom B' b') H R}
    (hc₀ : c₀ ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x))
    (hc₁ : c₁ ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x))
    (hε : ind x = 0 → cubicalChainModuleAugmentation (MoorePathFrom B' b') H R c₀ =
      cubicalChainModuleAugmentation (MoorePathFrom B' b') H R c₁) :
    pathFromChainAugmentationHom B' b' H R c₀ = pathFromChainAugmentationHom B' b' H R c₁ := by
  refine (Bimodule.of _).symm.injective ?_
  rw [bimoduleOf_symm_pathFromChainAugmentationHom, bimoduleOf_symm_pathFromChainAugmentationHom]
  by_cases hx : ind x = 0
  · exact hε hx
  · have hx' : -ind x ≠ 0 := neg_ne_zero.2 hx
    rw [cubicalChainModuleAugmentation_eq_zero_of_mem hx' hc₀,
      cubicalChainModuleAugmentation_eq_zero_of_mem hx' hc₁]

/-- The images `g_N(ν x)` of the generators under a continuation cocycle followed by the
comparison of `N` form a chain map, by the continuation equation of `ν`. -/
private theorem linearCombination_comparison_ν_m (N : BrownModel B' b' H R Q indQ)
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B' b' R)
      (cubicalChainGrading (MooreLoopSpace B' b') R)
      (cubicalChainDifferential (MooreLoopSpace B' b') R) P ind}
    (ν : RowFiniteContinuationCocycle m N.cocycle) (x : P) :
    linearCombination (loopChainAlgebra B' b' R)
        (fun y ↦ linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν y)) (m.m x) =
      cubicalChainModuleDifferential (MoorePathFrom B' b') H R
        (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x)) := by
  rw [← linearCombination_linearCombination, ← ν.continuation x, N.linearCombination_differential]

/-- Two chain maps `g₀` and `g₁` out of the semi-free `K_{C_*(Ωφ) ∘ m_M}` into the chains on the
Moore paths from `b'`, given on the generators, which agree after the augmentation
`TauCeti.pathFromChainAugmentationHom` on every generator, are homotopic by a homotopy of degree
`-1` given on the generators: `K_{C_*(Ωφ) ∘ m_M}` lifts homotopies along the quasi-isomorphism
`ε`, here through the zero homotopy. -/
private theorem exists_homotopy_of_pathFromChainAugmentationHom_eq (M : BrownModel B b H R P ind)
    {g₀ g₁ : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hg₀ : ∀ x, g₀ x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x))
    (hg₁ : ∀ x, g₁ x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x))
    (hg₀d : ∀ x, linearCombination (loopChainAlgebra B' b' R) g₀
        ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleDifferential (MoorePathFrom B' b') H R (g₀ x))
    (hg₁d : ∀ x, linearCombination (loopChainAlgebra B' b' R) g₁
        ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleDifferential (MoorePathFrom B' b') H R (g₁ x))
    (hε : ∀ x, pathFromChainAugmentationHom B' b' H R (g₀ x) =
      pathFromChainAugmentationHom B' b' H R (g₁ x)) :
    ∃ k : P → cubicalChainModule (MoorePathFrom B' b') H R,
      (∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1)) ∧
      ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
          rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
            ((M.cocycle.map (loopChainMap R φ hb)).m x) =
        g₁ x - g₀ x := by
  -- The left action of the loop chains on `{}_ε R` respects degrees; the instance has to be
  -- supplied, since the grading of the loop chains is stated with the direct-sum module structure.
  have := DGAlgHom.bimoduleGradedSMulLeft (loopChainAugmentation B' b' R)
  exact (M.cocycle.map (loopChainMap R φ hb)).exists_homotopy_of_homotopy_comp
    (Subrelation.wf (fun h ↦ M.cocycle.support_map_m_subset _ _ h) M.wellFounded)
    (pathFromChain_isDGLeftModule B' b' H R)
    (loopChainAugmentation B' b' R).isDGBimodule.toIsDGLeftModule
    (φ := pathFromChainAugmentationHom B' b' H R)
    (LinearMap.isHomogeneous_def.2 fun _ _ hc ↦ by
      simpa using pathFromChainAugmentationHom_mem hc)
    exists_differential_eq_and_pathFromChainAugmentationHom_add_eq hg₀ hg₁ hg₀d hg₁d (k := 0)
    (fun _ ↦ zero_mem _) fun x ↦ by simp [rowFiniteSignedMap_apply, hε x]

/-- **A continuation cocycle preserving augmentations lifts the based map.** Let `M` and `N` be
Brown models at `b` and `b'`, `φ : B → B'` a map with `φ b = b'`, and `ν` a continuation cocycle
from `C_*(Ωφ) ∘ m_M` to `m_N`. Suppose that on every generator `x` of index zero, the comparison
`g_M(x)` of `M` and the image `g_N(ν x)` of `x` under `ν` and the comparison of `N` have the same
augmentation. Then `ν` lifts the push-forward `φ_* g_M` along `g_N` up to homotopy: there is a
family `k` of chains on the Moore paths from `b'`, of degree `-1` and given on the generators, with
`∂ k_x + ∑_y (-1)^{|m_{x,y}|} φ_*(m_{x,y}) · k_y = φ_* g_M(x) - g_N(ν x)`. These are the
hypotheses of `TauCeti.BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom` and of
the functoriality of direct maps. -/
theorem exists_homotopy_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ)
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x))) :
    ∃ k : P → cubicalChainModule (MoorePathFrom B' b') H R,
      (∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1)) ∧
      ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
          rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
            ((M.cocycle.map (loopChainMap R φ hb)).m x) =
        cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
          linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x) :=
  -- The two maps out of `K_{C_*(Ωφ) ∘ m_M}` agree after the augmentation, on every generator.
  M.exists_homotopy_of_pathFromChainAugmentationHom_eq (linearCombination_comparison_ν_mem N ν)
    (fun x ↦ cubicalChainModuleLinearMap_mem _ (M.comparison_mem x))
    (linearCombination_comparison_ν_m N ν) (M.linearCombination_map_m φ hb) fun x ↦
      pathFromChainAugmentationHom_eq_of_augmentation_eq (linearCombination_comparison_ν_mem N ν x)
        (cubicalChainModuleLinearMap_mem _ (M.comparison_mem x)) fun hx ↦ by
          rw [cubicalChainModuleAugmentation_linearMap]
          exact (hε x hx).symm

/-- **A lift of a based map preserves augmentations.** Let `M` and `N` be Brown models at `b` and
`b'`, where no generator of `M` has index `-1`, as when the indices are nonnegative, for the cells
of a CW complex or the critical points of a Morse function, and `φ : B → B'` a map with
`φ b = b'`. A continuation cocycle `ν` from `C_*(Ωφ) ∘ m_M` to `m_N` lifts the push-forward
`φ_* g_M` along `g_N` up to a homotopy `k`, of degree `-1` and given on the generators, exactly
when it preserves the augmentations of the generators of index zero: `ε(g_M(x)) = ε(g_N(ν x))`
whenever `x` has index zero. -/
theorem exists_homotopy_iff_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) (hind : ∀ x, ind x ≠ -1)
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle) :
    (∃ k : P → cubicalChainModule (MoorePathFrom B' b') H R,
      (∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1)) ∧
      ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
          rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
            ((M.cocycle.map (loopChainMap R φ hb)).m x) =
        cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
          linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x)) ↔
      ∀ x, ind x = 0 →
        cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
          cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
            (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x)) := by
  refine ⟨fun ⟨k, hk_mem, hk⟩ x _ ↦ ?_, M.exists_homotopy_of_augmentation_eq N ν⟩
  -- Apply the augmentation to the homotopy equation at `x`: the boundary `∂ k_x` has augmentation
  -- zero, and so has every `k_y`, whose degree `-ind y - 1` is not zero.
  have hk0 (y : P) : cubicalChainModuleAugmentation (MoorePathFrom B' b') H R (k y) = 0 :=
    cubicalChainModuleAugmentation_eq_zero_of_mem (by have := hind y; omega) (hk_mem y)
  have hsigned (f : P →₀ loopChainAlgebra B' b' R) :
      cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
        (rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k f) = 0 := by
    rw [rowFiniteSignedMap_apply, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [cubicalChainModuleAugmentation_smul, hk0, mul_zero]
  have h := congrArg (cubicalChainModuleAugmentation (MoorePathFrom B' b') H R) (hk x)
  simp only [map_add, map_sub, cubicalChainModuleAugmentation_differential, hsigned, add_zero,
    cubicalChainModuleAugmentation_linearMap] at h
  exact sub_eq_zero.1 h.symm

end Lift

section Scalar

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {b : B} {b' : B'} {H : Type*}
  {R : Type u} [CommRing R] {P Q : Type u} {ind : P → ℤ} {indQ : Q → ℤ}

/-- **Continuation cocycles out of a Brown model are detected by augmentations.** Let `M` and `N` be
Brown models at `b` and `b'`, and `φ : B → B'` a map with `φ b = b'`. Two continuation cocycles
`ν₀` and `ν₁` from `C_*(Ωφ) ∘ m_M` to `m_N` such that `g_N(ν₀ x)` and `g_N(ν₁ x)` have the same
augmentation for every generator `x` of index zero are joined by a parametrized cocycle. Neither
needs to lift `φ`: for instance `ν₁` can be a scalar multiple of a lift. -/
theorem nonempty_rowFiniteParametrizedCocycle_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) {φ : C(B, B')} {hb : φ b = b'}
    (ν₀ ν₁ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν₀.ν x)) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν₁.ν x))) :
    Nonempty (RowFiniteParametrizedCocycle ν₀ ν₁) := by
  -- The two maps `g_N ∘ νᵢ` out of `K_{C_*(Ωφ) ∘ m_M}` agree after the augmentation, on every
  -- generator: off index zero both sides vanish by degree. So they are homotopic.
  obtain ⟨k, hk_mem, hk⟩ := M.exists_homotopy_of_pathFromChainAugmentationHom_eq
    (linearCombination_comparison_ν_mem N ν₀) (linearCombination_comparison_ν_mem N ν₁)
    (linearCombination_comparison_ν_m N ν₀) (linearCombination_comparison_ν_m N ν₁) fun x ↦
      pathFromChainAugmentationHom_eq_of_augmentation_eq
        (linearCombination_comparison_ν_mem N ν₀ x) (linearCombination_comparison_ν_mem N ν₁ x)
        (hε x)
  -- The homotopy from `g_N ∘ ν₀` to `g_N ∘ ν₁` joins the two cocycles, `g_N` being a
  -- quasi-isomorphism out of the semi-free `K_{m_N}`.
  exact RowFiniteContinuationCocycle.nonempty_rowFiniteParametrizedCocycle_of_homotopy
    (Subrelation.wf (fun h ↦ M.cocycle.support_map_m_subset _ _ h) M.wellFounded)
    (pathFromChain_isDGLeftModule B' b' H R) N.comparison_mem
    N.exists_differential_eq_and_linearCombination_add_eq ν₀ ν₁ hk_mem hk

/-- **Direct maps along cocycles with the same augmentations are homotopic.** For two continuation
cocycles `ν₀` and `ν₁` from `C_*(Ωφ) ∘ m_M` to `m_N` such that `g_N(ν₀ x)` and `g_N(ν₁ x)` have the
same augmentation on every generator `x` of index zero, the direct maps along `ν₀` and `ν₁` are
chain homotopic, for every DG local system `𝓕` on `(B', b')`. -/
theorem nonempty_homotopy_directMap_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) {φ : C(B, B')} {hb : φ b = b'}
    (ν₀ ν₁ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν₀.ν x)) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν₁.ν x)))
    (𝓕 : DGLocalSystem.{uM} B' b' R) :
    Nonempty (Homotopy (ν₀.directMap 𝓕) (ν₁.directMap 𝓕)) := by
  obtain ⟨η⟩ := M.nonempty_rowFiniteParametrizedCocycle_of_augmentation_eq N ν₀ ν₁ hε
  exact η.nonempty_homotopy_directMap 𝓕

/-- The augmentation of `g_N(r • ν x)` is `r` times that of `g_N(ν x)`. -/
private theorem augmentation_linearCombination_smul_ν (N : BrownModel B' b' H R Q indQ)
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B' b' R)
      (cubicalChainGrading (MooreLoopSpace B' b') R)
      (cubicalChainDifferential (MooreLoopSpace B' b') R) P ind}
    (r : R) (ν : RowFiniteContinuationCocycle m N.cocycle) (x : P) :
    cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
        (linearCombination (loopChainAlgebra B' b' R) N.comparison ((r • ν).ν x)) =
      r * cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
        (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x)) := by
  rw [RowFiniteContinuationCocycle.smul_ν, Pi.smul_apply, LinearMap.map_smul_of_tower, map_smul,
    smul_eq_mul]

/-- **Direct maps multiplying augmentations by a scalar.** Let `M` and `N` be Brown models at `b`
and `b'`, `φ : B → B'` a map with `φ b = b'`, and `ν'` a continuation cocycle from `C_*(Ωφ) ∘ m_M`
to `m_N` preserving the augmentations of the generators of index zero, which computes the direct
map `φ_*`. If another continuation cocycle `ν` multiplies them by `r`, that is
`ε(g_N(ν x)) = r ε(g_M(x))` on every generator `x` of index zero, then the direct map along `ν` is
chain homotopic to `r` times `φ_*`, for every DG local system `𝓕` on `(B', b')`. -/
theorem nonempty_homotopy_directMap_smul_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) {φ : C(B, B')} {hb : φ b = b'}
    (ν ν' : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle) (r : R)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x)) =
        r * cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x))
    (hε' : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν'.ν x)))
    (𝓕 : DGLocalSystem.{uM} B' b' R) :
    Nonempty (Homotopy (ν.directMap 𝓕) (r • ν'.directMap 𝓕)) := by
  rw [← RowFiniteContinuationCocycle.directMap_smul]
  exact M.nonempty_homotopy_directMap_of_augmentation_eq N ν (r • ν') (fun x hx ↦ by
    rw [hε x hx, hε' x hx, augmentation_linearCombination_smul_ν]) 𝓕

/-- **Direct maps multiplying augmentations by a scalar, in homology.** If a continuation cocycle
`ν` from `C_*(Ωφ) ∘ m_M` to `m_N` multiplies the augmentations of the generators of index zero by
`r`, then in every degree the direct map along `ν` is `r` times the direct map `φ_*` along any
continuation cocycle `ν'` preserving them. -/
theorem homologyMap_directMap_eq_smul_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) {φ : C(B, B')} {hb : φ b = b'}
    (ν ν' : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle) (r : R)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x)) =
        r * cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x))
    (hε' : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν'.ν x)))
    (𝓕 : DGLocalSystem.{uM} B' b' R) (n : ℤ) :
    homologyMap (ν.directMap 𝓕) n = r • homologyMap (ν'.directMap 𝓕) n := by
  obtain ⟨h⟩ := M.nonempty_homotopy_directMap_smul_of_augmentation_eq N ν ν' r hε hε' 𝓕
  rw [h.homologyMap_eq n, homologyMap_smul]

/-- The identity continuation cocycle of a Brown model preserves the augmentations of the
generators. -/
private theorem augmentation_comparison_eq_of_ν_eq_refl (M : BrownModel B b H R P ind)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))) M.cocycle)
    (hν : ν.ν = (RowFiniteContinuationCocycle.refl M.cocycle (loopChain_isDGAlgebra B b R)).ν)
    (x : P) :
    cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R
        (linearCombination (loopChainAlgebra B b R) M.comparison (ν.ν x)) := by
  rw [hν, RowFiniteContinuationCocycle.refl_ν, linearCombination_single, one_smul]

/-- **A continuation cocycle of the identity multiplying augmentations by a scalar is joined to the
scalar multiple of the identity cocycle.** For a Brown model `M` at `b` and a continuation cocycle
`ν` from the image of `m_M` along the identity to `m_M` which multiplies the augmentations of the
generators of index zero by `r`, `ε(g_M(ν x)) = r ε(g_M(x))`, there is a parametrized cocycle from
`ν` to a continuation cocycle whose rows are `r` times those of the identity continuation cocycle
of `m_M`. For `r = 1` this is
`TauCeti.BrownModel.exists_rowFiniteParametrizedCocycle_refl_of_augmentation_eq`. Unlike an
equality in homology, a parametrized cocycle can be transposed, which gives the corresponding
statement for the dual constructions on cochains. -/
theorem exists_rowFiniteParametrizedCocycle_smul_refl_of_augmentation_eq
    (M : BrownModel B b H R P ind)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))) M.cocycle) (r : R)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R
          (linearCombination (loopChainAlgebra B b R) M.comparison (ν.ν x)) =
        r * cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x)) :
    ∃ ν' : RowFiniteContinuationCocycle
        (M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))) M.cocycle,
      ν'.ν = r • (RowFiniteContinuationCocycle.refl M.cocycle (loopChain_isDGAlgebra B b R)).ν ∧
        Nonempty (RowFiniteParametrizedCocycle ν ν') := by
  -- The direct-map clause of the lift is not used; its universe of coefficients is fixed to `0`.
  obtain ⟨ν', -, -, -, hν', -⟩ := exists_rowFiniteContinuationCocycle_map_homotopy_id.{_, 0} M
  refine ⟨r • ν', by rw [RowFiniteContinuationCocycle.smul_ν, hν'],
    M.nonempty_rowFiniteParametrizedCocycle_of_augmentation_eq M ν (r • ν') fun x hx ↦ ?_⟩
  rw [hε x hx, augmentation_linearCombination_smul_ν,
    augmentation_comparison_eq_of_ν_eq_refl M ν' hν' x]

/-- **A direct map of the identity multiplying augmentations by a scalar is that scalar in
homology.** For a Brown model `M` at `b` and a continuation cocycle `ν` from the image of `m_M`
along the identity to `m_M` which multiplies the augmentations of the generators of index zero by
`r`, the direct map along `ν`, read on `𝓕` through `TauCeti.DGLocalSystem.pullbackId`, is
multiplication by `r` in every degree, for every DG local system `𝓕` on `(B, b)`. For `r = 1` this
is `TauCeti.BrownModel.homologyMap_directMap_id_of_augmentation_eq`. -/
theorem homologyMap_directMap_id_eq_smul_of_augmentation_eq (M : BrownModel B b H R P ind)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))) M.cocycle) (r : R)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R
          (linearCombination (loopChainAlgebra B b R) M.comparison (ν.ν x)) =
        r * cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x))
    (𝓕 : DGLocalSystem.{uM} B b R) (n : ℤ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackId R).inv.app 𝓕)) n ≫ homologyMap (ν.directMap 𝓕) n = r • 𝟙 _ := by
  obtain ⟨ν', -, -, -, hν', hdirect⟩ := M.exists_rowFiniteContinuationCocycle_map_homotopy_id
  rw [M.homologyMap_directMap_eq_smul_of_augmentation_eq M ν ν' r hε
      (fun x _ ↦ augmentation_comparison_eq_of_ν_eq_refl M ν' hν' x) 𝓕 n,
    Linear.comp_smul, ← homologyMap_comp, hdirect 𝓕, homologyMap_id]

end Scalar

section Functoriality

variable {B B' B'' : Type u} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  {b : B} {b' : B'} {b'' : B''} {H : Type*} {R : Type u} [CommRing R] {P Q S : Type u}
  {ind : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ}

/-- **Direct maps preserving augmentations agree in homology.** Let `M` and `N` be Brown models at
`b` and `b'`, and `φ : B → B'` a map with `φ b = b'`. Two continuation cocycles `ν₀` and `ν₁` from
`C_*(Ωφ) ∘ m_M` to `m_N` which preserve the augmentations of the generators of index zero have the
same direct map `φ_* : H(B; φ^* 𝓕) → H(B'; 𝓕)` in every degree, for every DG local system `𝓕` on
`(B', b')`. -/
theorem homologyMap_directMap_eq_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) {φ : C(B, B')} {hb : φ b = b'}
    (ν₀ ν₁ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (hε₀ : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν₀.ν x)))
    (hε₁ : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν₁.ν x)))
    (𝓕 : DGLocalSystem.{uM} B' b' R) (n : ℤ) :
    homologyMap (ν₀.directMap 𝓕) n = homologyMap (ν₁.directMap 𝓕) n := by
  obtain ⟨h⟩ := M.nonempty_homotopy_directMap_of_augmentation_eq N ν₀ ν₁
    (fun x hx ↦ (hε₀ x hx).symm.trans (hε₁ x hx)) 𝓕
  exact h.homologyMap_eq n

/-- **A direct map of the identity preserving augmentations is the identity in homology.** For a
Brown model `M` at `b` and a continuation cocycle `ν` from the image of `m_M` along the identity to
`m_M` which preserves the augmentations of the generators of index zero, the direct map along `ν`,
read on `𝓕` through `TauCeti.DGLocalSystem.pullbackId`, is the identity in every degree. -/
theorem homologyMap_directMap_id_of_augmentation_eq (M : BrownModel B b H R P ind)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))) M.cocycle)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B b) H R
          (linearCombination (loopChainAlgebra B b R) M.comparison (ν.ν x)))
    (𝓕 : DGLocalSystem.{uM} B b R) (n : ℤ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackId R).inv.app 𝓕)) n ≫ homologyMap (ν.directMap 𝓕) n = 𝟙 _ := by
  rw [M.homologyMap_directMap_id_eq_smul_of_augmentation_eq ν 1
    (fun x hx ↦ by rw [one_mul, hε x hx]) 𝓕 n, one_smul]

/-- **A lift of the identity preserving augmentations is joined to the identity cocycle.** For a
Brown model `M` at `b` and a continuation cocycle `ν` from the image of `m_M` along the identity to
`m_M` which preserves the augmentations of the generators of index zero, there is a parametrized
cocycle from `ν` to a continuation cocycle with the rows of the identity continuation cocycle of
`m_M`. Unlike the equality of direct maps in homology, a parametrized cocycle can be transposed,
which gives the identity law of the dual constructions on cochains. -/
theorem exists_rowFiniteParametrizedCocycle_refl_of_augmentation_eq (M : BrownModel B b H R P ind)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))) M.cocycle)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B b) H R
          (linearCombination (loopChainAlgebra B b R) M.comparison (ν.ν x))) :
    ∃ ν' : RowFiniteContinuationCocycle
        (M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))) M.cocycle,
      ν'.ν = (RowFiniteContinuationCocycle.refl M.cocycle (loopChain_isDGAlgebra B b R)).ν ∧
        Nonempty (RowFiniteParametrizedCocycle ν ν') := by
  obtain ⟨ν', hν', h⟩ := M.exists_rowFiniteParametrizedCocycle_smul_refl_of_augmentation_eq ν 1
    fun x hx ↦ by rw [one_mul, hε x hx]
  exact ⟨ν', by ext x y; simp [hν'], h⟩

/-- **A lift of a composite preserving augmentations is joined to the composite lift.** For Brown
models `M`, `N`, `O` at `b`, `b'`, `b''`, maps `φ : B → B'` and `ψ : B' → B''` with `φ b = b'` and
`ψ b' = b''`, and continuation cocycles `νφ`, `νψ` and `ν` along `φ`, `ψ` and `ψ ∘ φ` which
preserve the augmentations of the generators of index zero, there is a parametrized cocycle from
`ν` to a continuation cocycle with the rows of the composite of the image of `νφ` under `C_*(Ωψ)`
and `νψ`. Unlike the equality of direct maps in homology, a parametrized cocycle can be transposed,
which gives the composition law of the dual constructions on cochains. -/
theorem exists_rowFiniteParametrizedCocycle_comp_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) (O : BrownModel B'' b'' H R S indS) {φ : C(B, B')}
    {hb : φ b = b'} {ψ : C(B', B'')} {hb' : ψ b' = b''}
    (νφ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (νψ : RowFiniteContinuationCocycle (N.cocycle.map (loopChainMap R ψ hb')) O.cocycle)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
      O.cocycle)
    (hεφ : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (νφ.ν x)))
    (hεψ : ∀ y, indQ y = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B' b') H R (N.comparison y) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (νψ.ν y)))
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (ν.ν x))) :
    ∃ ν' : RowFiniteContinuationCocycle
        (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
        O.cocycle,
      ν'.ν = ((νφ.map (loopChainMap R ψ hb')).comp νψ (loopChain_isDGAlgebra B'' b'' R)).ν ∧
        Nonempty (RowFiniteParametrizedCocycle ν ν') := by
  obtain ⟨kφ, hkφ_mem, hkφ⟩ := M.exists_homotopy_of_augmentation_eq N νφ hεφ
  obtain ⟨kψ, hkψ_mem, hkψ⟩ := N.exists_homotopy_of_augmentation_eq O νψ hεψ
  obtain ⟨k, hk_mem, hk⟩ := M.exists_homotopy_of_augmentation_eq O ν hε
  -- The direct-map clause of the composite lift is not used; its universe of coefficients is
  -- fixed to `0`.
  obtain ⟨ν', k', hk'_mem, hk', hν', -⟩ :=
    exists_rowFiniteContinuationCocycle_map_homotopy_comp.{_, 0} M N O νφ hkφ_mem hkφ νψ hkψ_mem
      hkψ
  exact ⟨ν', hν', M.nonempty_rowFiniteParametrizedCocycle_of_map_homotopy O ν ν' hk_mem hk hk'_mem
    hk'⟩

/-- **A lift of a composite preserving augmentations is joined to the composite lift.** For Brown
models `M`, `N`, `O` at `b`, `b'`, `b''`, maps `φ : B → B'` and `ψ : B' → B''` with `φ b = b'` and
`ψ b' = b''`, and continuation cocycles `νφ`, `νψ` and `ν` along `φ`, `ψ` and `ψ ∘ φ` which
preserve the augmentations of the generators of index zero, there is a parametrized cocycle from
`ν` to a continuation cocycle with the rows of the composite of the image of `νφ` under `C_*(Ωψ)`
and `νψ`. Unlike the equality of direct maps in homology, a parametrized cocycle can be transposed,
which gives the composition law of the dual constructions on cochains. -/
theorem exists_rowFiniteParametrizedCocycle_comp_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) (O : BrownModel B'' b'' H R S indS) {φ : C(B, B')}
    {hb : φ b = b'} {ψ : C(B', B'')} {hb' : ψ b' = b''}
    (νφ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (νψ : RowFiniteContinuationCocycle (N.cocycle.map (loopChainMap R ψ hb')) O.cocycle)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
      O.cocycle)
    (hεφ : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (νφ.ν x)))
    (hεψ : ∀ y, indQ y = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B' b') H R (N.comparison y) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (νψ.ν y)))
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (ν.ν x))) :
    ∃ ν' : RowFiniteContinuationCocycle
        (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
        O.cocycle,
      ν'.ν = ((νφ.map (loopChainMap R ψ hb')).comp νψ (loopChain_isDGAlgebra B'' b'' R)).ν ∧
        Nonempty (RowFiniteParametrizedCocycle ν ν') := by
  obtain ⟨kφ, hkφ_mem, hkφ⟩ := M.exists_homotopy_of_augmentation_eq N νφ hεφ
  obtain ⟨kψ, hkψ_mem, hkψ⟩ := N.exists_homotopy_of_augmentation_eq O νψ hεψ
  obtain ⟨k, hk_mem, hk⟩ := M.exists_homotopy_of_augmentation_eq O ν hε
  -- The direct-map clause of the composite lift is not used; its universe of coefficients is
  -- fixed to `0`.
  obtain ⟨ν', k', hk'_mem, hk', hν', -⟩ :=
    exists_rowFiniteContinuationCocycle_map_homotopy_comp.{_, 0} M N O νφ hkφ_mem hkφ νψ hkψ_mem
      hkψ
  exact ⟨ν', hν', M.nonempty_rowFiniteParametrizedCocycle_of_map_homotopy O ν ν' hk_mem hk hk'_mem
    hk'⟩

/-- **A lift of a composite preserving augmentations is joined to the composite lift.** For Brown
models `M`, `N`, `O` at `b`, `b'`, `b''`, maps `φ : B → B'` and `ψ : B' → B''` with `φ b = b'` and
`ψ b' = b''`, and continuation cocycles `νφ`, `νψ` and `ν` along `φ`, `ψ` and `ψ ∘ φ` which
preserve the augmentations of the generators of index zero, there is a parametrized cocycle from
`ν` to a continuation cocycle with the rows of the composite of the image of `νφ` under `C_*(Ωψ)`
and `νψ`. Unlike the equality of direct maps in homology, a parametrized cocycle can be transposed,
which gives the composition law of the dual constructions on cochains. -/
theorem exists_rowFiniteParametrizedCocycle_comp_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) (O : BrownModel B'' b'' H R S indS) {φ : C(B, B')}
    {hb : φ b = b'} {ψ : C(B', B'')} {hb' : ψ b' = b''}
    (νφ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (νψ : RowFiniteContinuationCocycle (N.cocycle.map (loopChainMap R ψ hb')) O.cocycle)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
      O.cocycle)
    (hεφ : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (νφ.ν x)))
    (hεψ : ∀ y, indQ y = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B' b') H R (N.comparison y) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (νψ.ν y)))
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (ν.ν x))) :
    ∃ ν' : RowFiniteContinuationCocycle
        (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
        O.cocycle,
      ν'.ν = ((νφ.map (loopChainMap R ψ hb')).comp νψ (loopChain_isDGAlgebra B'' b'' R)).ν ∧
        Nonempty (RowFiniteParametrizedCocycle ν ν') := by
  obtain ⟨kφ, hkφ_mem, hkφ⟩ := M.exists_homotopy_of_augmentation_eq N νφ hεφ
  obtain ⟨kψ, hkψ_mem, hkψ⟩ := N.exists_homotopy_of_augmentation_eq O νψ hεψ
  obtain ⟨k, hk_mem, hk⟩ := M.exists_homotopy_of_augmentation_eq O ν hε
  -- The direct-map clause of the composite lift is not used; its universe of coefficients is
  -- fixed to `0`.
  obtain ⟨ν', k', hk'_mem, hk', hν', -⟩ :=
    exists_rowFiniteContinuationCocycle_map_homotopy_comp.{_, 0} M N O νφ hkφ_mem hkφ νψ hkψ_mem
      hkψ
  exact ⟨ν', hν', M.nonempty_rowFiniteParametrizedCocycle_of_map_homotopy O ν ν' hk_mem hk hk'_mem
    hk'⟩

/-- **A lift of a composite preserving augmentations is joined to the composite lift.** For Brown
models `M`, `N`, `O` at `b`, `b'`, `b''`, maps `φ : B → B'` and `ψ : B' → B''` with `φ b = b'` and
`ψ b' = b''`, and continuation cocycles `νφ`, `νψ` and `ν` along `φ`, `ψ` and `ψ ∘ φ` which
preserve the augmentations of the generators of index zero, there is a parametrized cocycle from
`ν` to a continuation cocycle with the rows of the composite of the image of `νφ` under `C_*(Ωψ)`
and `νψ`. Unlike the equality of direct maps in homology, a parametrized cocycle can be transposed,
which gives the composition law of the dual constructions on cochains. -/
theorem exists_rowFiniteParametrizedCocycle_comp_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) (O : BrownModel B'' b'' H R S indS) {φ : C(B, B')}
    {hb : φ b = b'} {ψ : C(B', B'')} {hb' : ψ b' = b''}
    (νφ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (νψ : RowFiniteContinuationCocycle (N.cocycle.map (loopChainMap R ψ hb')) O.cocycle)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
      O.cocycle)
    (hεφ : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (νφ.ν x)))
    (hεψ : ∀ y, indQ y = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B' b') H R (N.comparison y) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (νψ.ν y)))
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (ν.ν x))) :
    ∃ ν' : RowFiniteContinuationCocycle
        (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
        O.cocycle,
      ν'.ν = ((νφ.map (loopChainMap R ψ hb')).comp νψ (loopChain_isDGAlgebra B'' b'' R)).ν ∧
        Nonempty (RowFiniteParametrizedCocycle ν ν') := by
  obtain ⟨kφ, hkφ_mem, hkφ⟩ := M.exists_homotopy_of_augmentation_eq N νφ hεφ
  obtain ⟨kψ, hkψ_mem, hkψ⟩ := N.exists_homotopy_of_augmentation_eq O νψ hεψ
  obtain ⟨k, hk_mem, hk⟩ := M.exists_homotopy_of_augmentation_eq O ν hε
  -- The direct-map clause of the composite lift is not used; its universe of coefficients is
  -- fixed to `0`.
  obtain ⟨ν', k', hk'_mem, hk', hν', -⟩ :=
    exists_rowFiniteContinuationCocycle_map_homotopy_comp.{_, 0} M N O νφ hkφ_mem hkφ νψ hkψ_mem
      hkψ
  exact ⟨ν', hν', M.nonempty_rowFiniteParametrizedCocycle_of_map_homotopy O ν ν' hk_mem hk hk'_mem
    hk'⟩

/-- **A lift of a composite preserving augmentations is joined to the composite lift.** For Brown
models `M`, `N`, `O` at `b`, `b'`, `b''`, maps `φ : B → B'` and `ψ : B' → B''` with `φ b = b'` and
`ψ b' = b''`, and continuation cocycles `νφ`, `νψ` and `ν` along `φ`, `ψ` and `ψ ∘ φ` which
preserve the augmentations of the generators of index zero, there is a parametrized cocycle from
`ν` to a continuation cocycle with the rows of the composite of the image of `νφ` under `C_*(Ωψ)`
and `νψ`. Unlike the equality of direct maps in homology, a parametrized cocycle can be transposed,
which gives the composition law of the dual constructions on cochains. -/
theorem exists_rowFiniteParametrizedCocycle_comp_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) (O : BrownModel B'' b'' H R S indS) {φ : C(B, B')}
    {hb : φ b = b'} {ψ : C(B', B'')} {hb' : ψ b' = b''}
    (νφ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (νψ : RowFiniteContinuationCocycle (N.cocycle.map (loopChainMap R ψ hb')) O.cocycle)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
      O.cocycle)
    (hεφ : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (νφ.ν x)))
    (hεψ : ∀ y, indQ y = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B' b') H R (N.comparison y) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (νψ.ν y)))
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (ν.ν x))) :
    ∃ ν' : RowFiniteContinuationCocycle
        (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
        O.cocycle,
      ν'.ν = ((νφ.map (loopChainMap R ψ hb')).comp νψ (loopChain_isDGAlgebra B'' b'' R)).ν ∧
        Nonempty (RowFiniteParametrizedCocycle ν ν') := by
  obtain ⟨kφ, hkφ_mem, hkφ⟩ := M.exists_homotopy_of_augmentation_eq N νφ hεφ
  obtain ⟨kψ, hkψ_mem, hkψ⟩ := N.exists_homotopy_of_augmentation_eq O νψ hεψ
  obtain ⟨k, hk_mem, hk⟩ := M.exists_homotopy_of_augmentation_eq O ν hε
  -- The direct-map clause of the composite lift is not used; its universe of coefficients is
  -- fixed to `0`.
  obtain ⟨ν', k', hk'_mem, hk', hν', -⟩ :=
    exists_rowFiniteContinuationCocycle_map_homotopy_comp.{_, 0} M N O νφ hkφ_mem hkφ νψ hkψ_mem
      hkψ
  exact ⟨ν', hν', M.nonempty_rowFiniteParametrizedCocycle_of_map_homotopy O ν ν' hk_mem hk hk'_mem
    hk'⟩

/-- **A lift of a composite preserving augmentations is joined to the composite lift.** For Brown
models `M`, `N`, `O` at `b`, `b'`, `b''`, maps `φ : B → B'` and `ψ : B' → B''` with `φ b = b'` and
`ψ b' = b''`, and continuation cocycles `νφ`, `νψ` and `ν` along `φ`, `ψ` and `ψ ∘ φ` which
preserve the augmentations of the generators of index zero, there is a parametrized cocycle from
`ν` to a continuation cocycle with the rows of the composite of the image of `νφ` under `C_*(Ωψ)`
and `νψ`. Unlike the equality of direct maps in homology, a parametrized cocycle can be transposed,
which gives the composition law of the dual constructions on cochains. -/
theorem exists_rowFiniteParametrizedCocycle_comp_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) (O : BrownModel B'' b'' H R S indS) {φ : C(B, B')}
    {hb : φ b = b'} {ψ : C(B', B'')} {hb' : ψ b' = b''}
    (νφ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (νψ : RowFiniteContinuationCocycle (N.cocycle.map (loopChainMap R ψ hb')) O.cocycle)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
      O.cocycle)
    (hεφ : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (νφ.ν x)))
    (hεψ : ∀ y, indQ y = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B' b') H R (N.comparison y) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (νψ.ν y)))
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (ν.ν x))) :
    ∃ ν' : RowFiniteContinuationCocycle
        (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
        O.cocycle,
      ν'.ν = ((νφ.map (loopChainMap R ψ hb')).comp νψ (loopChain_isDGAlgebra B'' b'' R)).ν ∧
        Nonempty (RowFiniteParametrizedCocycle ν ν') := by
  obtain ⟨kφ, hkφ_mem, hkφ⟩ := M.exists_homotopy_of_augmentation_eq N νφ hεφ
  obtain ⟨kψ, hkψ_mem, hkψ⟩ := N.exists_homotopy_of_augmentation_eq O νψ hεψ
  obtain ⟨k, hk_mem, hk⟩ := M.exists_homotopy_of_augmentation_eq O ν hε
  -- The direct-map clause of the composite lift is not used; its universe of coefficients is
  -- fixed to `0`.
  obtain ⟨ν', k', hk'_mem, hk', hν', -⟩ :=
    exists_rowFiniteContinuationCocycle_map_homotopy_comp.{_, 0} M N O νφ hkφ_mem hkφ νψ hkψ_mem
      hkψ
  exact ⟨ν', hν', M.nonempty_rowFiniteParametrizedCocycle_of_map_homotopy O ν ν' hk_mem hk hk'_mem
    hk'⟩

/-- **Direct maps preserving augmentations compose in homology.** For Brown models `M`, `N`, `O` at
`b`, `b'`, `b''`, maps `φ : B → B'` and `ψ : B' → B''` with `φ b = b'` and `ψ b' = b''`, and
continuation cocycles `νφ`, `νψ` and `ν` along `φ`, `ψ` and `ψ ∘ φ` which preserve the
augmentations of the generators of index zero, the direct map `(ψ ∘ φ)_*` along `ν`, read on
`φ^* ψ^* 𝓕` through `TauCeti.DGLocalSystem.pullbackComp`, is `ψ_* ∘ φ_*` in every degree. -/
theorem homologyMap_directMap_comp_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) (O : BrownModel B'' b'' H R S indS) {φ : C(B, B')}
    {hb : φ b = b'} {ψ : C(B', B'')} {hb' : ψ b' = b''}
    (νφ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (νψ : RowFiniteContinuationCocycle (N.cocycle.map (loopChainMap R ψ hb')) O.cocycle)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
      O.cocycle)
    (hεφ : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (νφ.ν x)))
    (hεψ : ∀ y, indQ y = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B' b') H R (N.comparison y) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (νψ.ν y)))
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (ν.ν x)))
    (𝓕 : DGLocalSystem.{uM} B'' b'' R) (n : ℤ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackComp R ψ φ hb' hb).inv.app 𝓕)) n ≫
          homologyMap (ν.directMap 𝓕) n =
      homologyMap (νφ.directMap ((DGLocalSystem.pullback R ψ hb').obj 𝓕)) n ≫
        homologyMap (νψ.directMap 𝓕) n := by
  obtain ⟨kφ, hkφ_mem, hkφ⟩ := M.exists_homotopy_of_augmentation_eq N νφ hεφ
  obtain ⟨kψ, hkψ_mem, hkψ⟩ := N.exists_homotopy_of_augmentation_eq O νψ hεψ
  obtain ⟨k, hk_mem, hk⟩ := M.exists_homotopy_of_augmentation_eq O ν hε
  exact M.homologyMap_directMap_comp N O νφ hkφ_mem hkφ νψ hkψ_mem hkψ ν hk_mem hk 𝓕 n

end Functoriality

section TotalSpace

variable {E E' B B' : Type} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  [TopologicalSpace B'] {b : B} {b' : B'} {H : Type*} {R : Type} [CommRing R] {P Q : Type}
  {ind : P → ℤ} {indQ : Q → ℤ} {φ : C(B, B')} {hb : φ b = b'} {p : C(E, B)} {p' : C(E', B')}

/-- **Direct maps preserving augmentations correspond to maps of total spaces.** Let `M` and `N`
be Brown models at `b` and `b'`, and `p' ∘ h = φ ∘ p` a commutative square with `φ b = b'` whose
fibration comparisons to the chains on the total spaces are quasi-isomorphisms, for instance over
CW bases (`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap`). For a continuation
cocycle `ν` from `C_*(Ωφ) ∘ m_M` to `m_N` preserving the augmentations of the generators of index
zero, the direct map of the square, from the homology of `B` with coefficients in `C_*(F'_p)` to
the homology of `B'` with coefficients in `C_*(F'_{p'})`, is the map `h_* : H_n(E) → H_n(E')`
under the isomorphisms of Brown's theorem `TauCeti.BrownModel.fibrationHomologyIso`. -/
@[reassoc]
theorem homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq
    (M : BrownModel B b H R P ind) (N : BrownModel B' b' H R Q indQ)
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x)))
    (h : C(E, E')) (hsq : p'.comp h = φ.comp p)
    [QuasiIso (M.projFibrationComparisonCochainMap p)]
    [QuasiIso (N.projFibrationComparisonCochainMap p')] (n : ℕ) :
    homologyMap (ν.fibrationDirectMap h hsq) (-n) ≫ (N.fibrationHomologyIso p' n).hom =
      (M.fibrationHomologyIso p n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom h)) n := by
  obtain ⟨k, hk_mem, hk⟩ := M.exists_homotopy_of_augmentation_eq N ν hε
  exact M.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom N ν hk_mem hk h hsq n

end TotalSpace

end BrownModel

end TauCeti
