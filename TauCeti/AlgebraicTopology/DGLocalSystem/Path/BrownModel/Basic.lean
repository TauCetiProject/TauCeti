/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Lifting
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.From

/-!
# Brown models of the chains on the based path space

Let `R` be a commutative ring and `B` a space with a point `b`. The normalized cubical chains
`C_*(P_b B; R)` on the Moore paths starting at `b` form a differential graded left module over the
chain algebra `C_*(Ω_b B; R)` of the Moore loops at `b`, which act by concatenation in front
(`TauCeti.pathFromChain_isDGLeftModule`). Brown's twisted tensor products model this module by a
semi-free one. A **Brown model** (`TauCeti.BrownModel`) packages such a model:

* a row-finite twisting cocycle `m` over `C_*(Ω_b B; R)` on a graded set of generators `P`, whose
  row relation is well-founded, so that its free module `K_m = P →₀ C_*(Ω_b B; R)` is semi-free;
* the images in `C_*(P_b B; R)` of the generators, a generator of index `n` going to a chain of
  dimension `n`, such that the induced map `K_m → C_*(P_b B; R)`, linear over the loop chains,
  commutes with the differentials (`TauCeti.BrownModel.linearCombination_differential`);
* the statement that this map is a quasi-isomorphism, written on elements: every relative cycle is
  a relative boundary.

For a CW complex, Brown's construction gives a model with one generator for each cell
(`TauCeti.brownModel`), and for the circle the two-cell resolution `TauCeti.loopCellCocycle` is one
(`TauCeti.loopCellBrownModel`). This file shows that a Brown model does not depend on the choices
made to build it: any two Brown models of the same space at the same point, for instance those of
two CW structures or of two choices of paths to the cells, are homologous
(`TauCeti.BrownModel.exists_rowFiniteHomologous_homotopy`), even when their generators live in
different universes. When the generators share a universe (after relabelling both models along
`Equiv.ulift.symm` into the larger of the two universes with
`TauCeti.RowFiniteHomologous.reindex` if needed), their twisted complexes with
coefficients in every DG right module are therefore homotopy equivalent. The homology is
compatible with the comparisons with `C_*(P_b B; R)`, up to a specified homotopy, and conversely
every continuation cocycle compatible with the comparisons up to homotopy is part of a homology
(`TauCeti.BrownModel.exists_rowFiniteHomologous_ν_eq_of_homotopy`). A Brown model
can be moved to any other phantom parameter `H` of the chains on the path space
(`TauCeti.BrownModel.changePhantom`), so the models built with two phantom parameters are
homologous too. Every Brown model computes the
derived tensor product with the ground ring
(`TauCeti.BrownModel.nonempty_localizedFunctor_iso_derivedTensor`, in
`TauCeti.AlgebraicTopology.DGLocalSystem.Path.DerivedTensor`).

The **base chain** of a generator `x` (`TauCeti.BrownModel.baseChain`) is the push-forward `e_x`
to `B` of its image, along the end point map `P_b B → B`. The end point does not see a loop
concatenated in front, so this push-forward is linear over the augmentation `ε` of the loop chains
(`TauCeti.cubicalChainModuleLinearMap_endpoint_smul`), and the equation `g(m_x) = ∂ (g x)` of the
model gives `∂ e_x = ∑_y ε(m_{x,y}) e_y`
(`TauCeti.BrownModel.cubicalChainModuleDifferential_baseChain`). So `x ↦ e_x` is a chain map to
`C_*(B; R)` from the twisted complex `R ⊗_{C_*(Ω_b B; R)} K_m` of the ground ring.

## Main definitions

* `TauCeti.BrownModel B b H R P ind`: a semi-free model of `C_*(P_b B; R)` over `C_*(Ω_b B; R)` on
  the generators `P` with indices `ind`.
* `TauCeti.BrownModel.changePhantom H M`: the Brown model `M` moved to the phantom parameter `H`.
* `TauCeti.BrownModel.baseChain M x`: the base chain of the generator `x` of `M`.

## Main results

* `TauCeti.BrownModel.linearCombination_differential`: the comparison of a Brown model commutes with
  the differentials.
* `TauCeti.BrownModel.cocycle_m_eq_zero_of_le`: the cocycle of a Brown model is one-sided.
* `TauCeti.BrownModel.exists_rowFiniteHomologous_homotopy`: two Brown models are homologous,
  compatibly with their comparisons.
* `TauCeti.BrownModel.exists_rowFiniteHomologous_ν_eq_of_homotopy`: a continuation cocycle
  compatible with the comparisons of two Brown models is part of a homology.
* `TauCeti.BrownModel.cubicalChainModuleDifferential_baseChain`: `∂ e_x = ∑_y ε(m_{x,y}) e_y` for
  the base chains `e_x`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3--4.
-/

public section

noncomputable section

open Finsupp

universe uB uH uH' uR uP uQ

namespace TauCeti

variable (B : Type uB) [TopologicalSpace B] (b : B) (H : Type uH) (R : Type uR) [CommRing R]
  (P : Type uP) (ind : P → ℤ)

/-- A **Brown model** of the chains `C_*(P_b B; R)` on the Moore paths starting at `b`, over the
chains `C_*(Ω_b B; R)` on the Moore loops at `b`: a semi-free row-finite twisting cocycle `m` on
the generators `P`, and a quasi-isomorphism from its free module `K_m` to `C_*(P_b B; R)`, linear
over the loop chains and given by the images of the generators. The quasi-isomorphism is stated on
elements: every relative cycle `(u, w)`, with `D u = 0` and `g(u) = d w`, is a relative boundary
`(D u', g(u') + d w')`. -/
@[ext]
structure BrownModel where
  /-- The twisting cocycle, whose free module models the chains on the based path space. -/
  cocycle : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
    (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
    P ind
  /-- The row relation of the cocycle is well-founded: the model is semi-free. -/
  wellFounded : WellFounded fun y x ↦ y ∈ (cocycle.m x).support
  /-- The images of the generators in the chains on the based path space. -/
  comparison : P → cubicalChainModule (MoorePathFrom B b) H R
  /-- A generator of index `n` goes to a chain of dimension `n`. -/
  comparison_mem : ∀ x, comparison x ∈ cubicalChainModuleGrading (MoorePathFrom B b) H R (-ind x)
  /-- The comparison sends the row of a generator to the boundary of its image. -/
  linearCombination_comparison_m : ∀ x,
    linearCombination (loopChainAlgebra B b R) comparison (cocycle.m x) =
      cubicalChainModuleDifferential (MoorePathFrom B b) H R (comparison x)
  /-- The comparison is a quasi-isomorphism: every relative cycle is a relative boundary. -/
  exists_differential_eq_and_linearCombination_add_eq : ∀ u w,
    rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
      (d := cubicalChainDifferential (MooreLoopSpace B b) R) cocycle.m u = 0 →
    linearCombination (loopChainAlgebra B b R) comparison u =
      cubicalChainModuleDifferential (MoorePathFrom B b) H R w →
    ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
        (d := cubicalChainDifferential (MooreLoopSpace B b) R) cocycle.m u' = u ∧
      linearCombination (loopChainAlgebra B b R) comparison u' +
        cubicalChainModuleDifferential (MoorePathFrom B b) H R w' = w

namespace BrownModel

variable {B b H R P ind}

/-- **The comparison of a Brown model commutes with the differentials**: it sends the twisted
differential `D f` of every element `f` of the free module to the boundary of the image of `f`. -/
theorem linearCombination_differential (M : BrownModel B b H R P ind)
    (f : P →₀ loopChainAlgebra B b R) :
    linearCombination (loopChainAlgebra B b R) M.comparison
        (rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
          (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m f) =
      cubicalChainModuleDifferential (MoorePathFrom B b) H R
        (linearCombination (loopChainAlgebra B b R) M.comparison f) :=
  linearCombination_rowFiniteTwistedDifferential (pathFromChain_isDGLeftModule B b H R)
    M.cocycle.m M.linearCombination_comparison_m f

/-- **The cocycle of a Brown model is one-sided**: its entry `m x y` vanishes when
`ind x ≤ ind y`, since it has cohomological degree `ind y - ind x + 1 > 0` and the loop chains
have no elements of positive degree. -/
theorem cocycle_m_eq_zero_of_le (M : BrownModel B b H R P ind) {x y : P} (h : ind x ≤ ind y) :
    M.cocycle.m x y = 0 :=
  TwistingCocycle.one_sided_of_nonpos _ M.cocycle.mem_graded
    (fun _ hi ↦ cubicalChainGrading_eq_bot (MooreLoopSpace B b) R hi) x y h

variable (H) in
/-- **Changing the phantom parameter of a Brown model.** The same cocycle, with the comparison
composed with the change of phantom monoid `TauCeti.cubicalChainModuleLeftPhantomEquiv` of the
chains on the based path space, is a Brown model for the phantom parameter `H`. -/
def changePhantom {H' : Type uH'} (M : BrownModel B b H' R P ind) : BrownModel B b H R P ind where
  cocycle := M.cocycle
  wellFounded := M.wellFounded
  comparison :=
    cubicalChainModuleLeftPhantomEquiv (MooreLoopSpace B b) (MoorePathFrom B b) H' H R ∘
      M.comparison
  comparison_mem x := cubicalChainModuleLeftPhantomEquiv_mem (M.comparison_mem x)
  linearCombination_comparison_m x := by
    let L := cubicalChainModuleLeftPhantomEquiv (MooreLoopSpace B b) (MoorePathFrom B b) H' H R
    have hL : L (linearCombination (loopChainAlgebra B b R) M.comparison (M.cocycle.m x)) =
        linearCombination (loopChainAlgebra B b R) (L ∘ M.comparison) (M.cocycle.m x) :=
      apply_linearCombination _ L.toLinearMap _ _
    rw [← hL, M.linearCombination_comparison_m, Function.comp_apply,
      cubicalChainModuleDifferential_leftPhantomEquiv]
  exists_differential_eq_and_linearCombination_add_eq u w hDu huw := by
    let L := cubicalChainModuleLeftPhantomEquiv (MooreLoopSpace B b) (MoorePathFrom B b) H' H R
    have hL (u) : L (linearCombination (loopChainAlgebra B b R) M.comparison u) =
        linearCombination (loopChainAlgebra B b R) (L ∘ M.comparison) u :=
      apply_linearCombination _ L.toLinearMap _ u
    obtain ⟨u', w', hu', hw'⟩ := M.exists_differential_eq_and_linearCombination_add_eq u
      (L.symm w) hDu <| L.injective <| by
        rw [hL, huw, ← cubicalChainModuleDifferential_leftPhantomEquiv, L.apply_symm_apply]
    refine ⟨u', L w', hu', ?_⟩
    rw [← hL, cubicalChainModuleDifferential_leftPhantomEquiv, ← map_add, hw', L.apply_symm_apply]

/-- Changing the phantom parameter keeps the cocycle. -/
@[simp]
theorem changePhantom_cocycle {H' : Type uH'} (M : BrownModel B b H' R P ind) :
    (M.changePhantom H).cocycle = M.cocycle :=
  (rfl)

/-- Changing the phantom parameter composes the comparison with the change of phantom monoid. -/
theorem changePhantom_comparison {H' : Type uH'} (M : BrownModel B b H' R P ind) (x : P) :
    (M.changePhantom H).comparison x =
      cubicalChainModuleLeftPhantomEquiv (MooreLoopSpace B b) (MoorePathFrom B b) H' H R
        (M.comparison x) :=
  (rfl)

/-- **Brown models are unique up to homotopy.** Two Brown models `M` and `M'` of the chains on the
based path space, with generators in any two universes, are homologous: there are continuation
cocycles in both directions whose composites are homotopic to the identities. When the generators
share a universe (otherwise first relabel both models along `Equiv.ulift.symm` into
`Type (max uP uQ)` with `TauCeti.RowFiniteHomologous.reindex`),
the twisted complexes of `M` and `M'` with coefficients in every DG right module are therefore
homotopy equivalent (`TauCeti.RowFiniteHomologous.homotopyEquiv`). The continuation cocycle `ν`
from `M` to `M'` is compatible with the comparisons: a homotopy `k`, of degree `-1` and given on
the generators, joins the comparison of `M` to the comparison of `M'` composed with `ν`. This
applies to the models of two CW structures on the same space, or of two choices of paths to the
cells. -/
theorem exists_rowFiniteHomologous_homotopy {Q : Type uQ} {indQ : Q → ℤ}
    (M : BrownModel B b H R P ind) (M' : BrownModel B b H R Q indQ) :
    ∃ (E : RowFiniteHomologous (loopChain_isDGAlgebra B b R) M.cocycle M'.cocycle)
      (k : P → cubicalChainModule (MoorePathFrom B b) H R),
      (∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B b) H R (-ind x - 1)) ∧
      ∀ x, cubicalChainModuleDifferential (MoorePathFrom B b) H R (k x) +
          rowFiniteSignedMap (R := R) (A := loopChainAlgebra B b R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R) k (M.cocycle.m x) =
        M.comparison x - linearCombination (loopChainAlgebra B b R) M'.comparison (E.ν.ν x) :=
  TauCeti.exists_rowFiniteHomologous_homotopy M.wellFounded M'.wellFounded
    (pathFromChain_isDGLeftModule B b H R) M.comparison_mem M'.comparison_mem
    M.linearCombination_comparison_m M'.linearCombination_comparison_m
    M.exists_differential_eq_and_linearCombination_add_eq
    M'.exists_differential_eq_and_linearCombination_add_eq

/-- **A continuation cocycle compatible with the comparisons of two Brown models is a homotopy
equivalence.** For Brown models `M` and `M'` at `b` and a continuation cocycle `ν` from the cocycle
of `M` to that of `M'` such that a homotopy `k`, of degree `-1` and given on the generators, joins
the comparison of `M` to the comparison of `M'` composed with `ν`, the cocycles are homologous
through `ν`: there is a continuation cocycle back with both composites homotopic to the
identities. So when the generators share a universe, the coefficient maps of `ν` are homotopy
equivalences of twisted complexes with coefficients in every DG right module
(`TauCeti.RowFiniteHomologous.homotopyEquiv`). -/
theorem exists_rowFiniteHomologous_ν_eq_of_homotopy {Q : Type uQ} {indQ : Q → ℤ}
    (M : BrownModel B b H R P ind) (M' : BrownModel B b H R Q indQ)
    (ν : RowFiniteContinuationCocycle M.cocycle M'.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B b) H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B b) H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B b) H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B b R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R) k (M.cocycle.m x) =
      M.comparison x - linearCombination (loopChainAlgebra B b R) M'.comparison (ν.ν x)) :
    ∃ E : RowFiniteHomologous (loopChain_isDGAlgebra B b R) M.cocycle M'.cocycle, E.ν = ν :=
  ν.exists_rowFiniteHomologous_ν_eq_of_homotopy M.wellFounded M'.wellFounded
    (pathFromChain_isDGLeftModule B b H R) M.comparison_mem M'.comparison_mem
    M'.linearCombination_comparison_m M.exists_differential_eq_and_linearCombination_add_eq
    M'.exists_differential_eq_and_linearCombination_add_eq hk_mem hk

/-- The **base chain** of a generator `x` of a Brown model: the push-forward to `B`, along the end
point map `P_b B → B`, of the image of `x` in the chains on the based path space. -/
def baseChain (M : BrownModel B b H R P ind) (x : P) : cubicalChainModule B H R :=
  cubicalChainModuleLinearMap R (MoorePathFrom.endpoint B b) (M.comparison x)

theorem baseChain_def (M : BrownModel B b H R P ind) (x : P) :
    M.baseChain x = cubicalChainModuleLinearMap R (MoorePathFrom.endpoint B b) (M.comparison x) :=
  (rfl)

/-- The base chain of a generator of index `n` has dimension `n`. -/
theorem baseChain_mem_cubicalChainModuleGrading (M : BrownModel B b H R P ind) (x : P) :
    M.baseChain x ∈ cubicalChainModuleGrading B H R (-ind x) :=
  cubicalChainModuleLinearMap_mem _ (M.comparison_mem x)

/-- **The augmented rows of a Brown model are the boundary coefficients of its base chains**:
`∂ e_x = ∑_y ε(m_{x,y}) e_y`, where `e_x` is the base chain of `x` and `ε` the augmentation of the
loop chains. -/
theorem cubicalChainModuleDifferential_baseChain (M : BrownModel B b H R P ind) (x : P) :
    cubicalChainModuleDifferential B H R (M.baseChain x) =
      (M.cocycle.m x).sum fun y a ↦ loopChainAugmentation B b R a • M.baseChain y := by
  rw [baseChain, cubicalChainModuleDifferential_linearMap, ← M.linearCombination_comparison_m,
    linearCombination_apply, map_finsuppSum]
  simp only [cubicalChainModuleLinearMap_endpoint_smul, baseChain]

end BrownModel

end TauCeti
