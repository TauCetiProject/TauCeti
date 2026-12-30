/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Augmentation
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.TwistingChainSystem

/-!
# Cell chain systems and solutions of the cocycle equation

Let `P` be a finite set graded by `ind : P → ℤ`, and `M x y` spaces with composition maps
`ι x y z : M x y × M y z → M x z`, carrying a twisting chain system `S`
(`TauCeti.TwistingChainSystem`): chains `s x y` of `M x y` of dimension `ind x - ind y - 1` with
`∂ s x y = Σ_z (-1) ^ (ind x - ind z) • ι_* (s x z × s z y)`. Let moreover `U x` be spaces, one for
each `x ∈ P`, with composition maps `κ x y : M x y × U y → U x`. In Morse theory `M x y` is the
compactified space of trajectories from the critical point `x` to `y`, `U x` is the compactified
unstable manifold of `x`, the space of broken half-trajectories leaving `x` (a *Latour cell*), and
`κ x y` puts a broken trajectory from `x` to `y` in front of a half-trajectory leaving `y`.

A **cell chain system** over `S` (`TauCeti.CellChainSystem`) is a family of chains `σ x` of `U x`,
of dimension `ind x` (cohomological degree `-ind x`), satisfying

`∂ σ x = Σ_y κ_* (s x y × σ y)`.

For the compactified unstable manifolds, chains representing their fundamental classes relative to
the boundary form such a system, as the representing chain systems of the trajectory spaces form a
twisting chain system.

* The right-hand side, the **cell sum** `TauCeti.cellChainSum`, is a cycle as soon as the
  composition maps are associative and the equation holds at every `y` of smaller index
  (`TauCeti.cubicalChainDifferential_cellChainSum`). This is the condition for the inductive step
  of the construction of a cell chain system, as `TauCeti.cubicalChainDifferential_twistingChainSum`
  is for twisting chain systems. It only involves the cells `y` with `0 ≤ ind y < ind x`
  (`TauCeti.cellChainSum_eq_sum_subtype`, `TauCeti.cellChainSum_congr`). A bounding chain
  representing a prescribed class relative to the boundary is chosen by the induction of
  `TauCeti.CellChainSystem.exists_isRepresenting`, under a gluing condition on the boundary of
  each cell; for fundamental classes with coefficients in which `1` is the only unit, such as
  `ZMod 2`, the condition holds face by face
  (`TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units`).
* Evaluate the trajectories into a topological monoid `G` by maps `q x y : M x y → G`,
  multiplicative along `ι`, so that `S` gives the twisting cocycle `m x y = q_* (s x y)` over the
  chains `C_*(G; R)` (`TauCeti.TwistingChainSystem.twistingCocycle`), and evaluate the cells into a
  space `Y` with a left action of `G` by maps `e x : U x → Y` with
  `e x (κ x y (u, v)) = q x y u • e y v`. Then the push-forwards `c x = e_* (σ x)`
  (`TauCeti.CellChainSystem.evaluatedChain`) solve the cocycle equation
  `Σ_y m x y · c y = ∂ c x` of that cocycle
  (`TauCeti.CellChainSystem.linearCombination_evaluatedChain`).
* So pairing the twisted complex of `m`, with coefficients in the chains of a space `X` with a
  right action of `G`, with the evaluated chains along a map `f : X × Y → Z` balanced over `G` is a
  chain map to the chains of `Z`
  (`TauCeti.CellChainSystem.coefficientPairing_coefficientDifferential`).

For a Morse function on a manifold `B`, the cells are evaluated into the Moore paths of `B`
starting at the base point, `G` is the Moore loops acting by concatenation in front, and `m` is the
Barraud–Cornea cocycle. With `X` the fibre of the Moore-path replacement of a map `p : E → B` and
`f` the transport of a point of the fibre along a path, this pairing is the comparison between the
DG Morse complex with coefficients in the chains on the fibre and the chains on the total space,
which the fibration theorem of Barraud, Damian, Humilière and Oancea shows to be a
quasi-isomorphism. It is the Morse counterpart of the comparison of a Brown model with the total
space (`TauCeti.BrownModel.fibrationComparison`), whose images of the generators solve the same
cocycle equation.

## Main definitions

* `TauCeti.cellChainSum`: the cell sum `Σ_y κ_* (s x y × σ y)`.
* `TauCeti.CellChainSystem`: chains of the cells satisfying `∂ σ x = Σ_y κ_* (s x y × σ y)`.
* `TauCeti.CellChainSystem.map`: the push-forward of a cell chain system along maps of the cells.
* `TauCeti.CellChainSystem.evaluatedChain`: the push-forwards of the chains of a cell chain system
  to a space with a left action, as elements of its chain module.

## Main results

* `TauCeti.cellChainSum_eq_sum_subtype`, `TauCeti.cellChainSum_congr`: only the cells of index
  between `0` and `ind x` contribute to the cell sum of `x`.
* `TauCeti.cubicalChainDifferential_cubicalChainSumPairing_cell`: the boundary of a term of the cell
  sum.
* `TauCeti.cubicalChainDifferential_cellChainSum`: the cell sum is a cycle.
* `TauCeti.cubicalChainSumMap_cellChainSum`: push-forward of the cell sum along evaluation maps.
* `TauCeti.CellChainSystem.cubicalChainDifferential_cubicalChainSumMap`: the boundary of the
  push-forward of a cell chain is the cell sum of the push-forwards, with the twisting cocycle.
* `TauCeti.CellChainSystem.linearCombination_evaluatedChain`: the evaluated chains solve the
  cocycle equation of the twisting cocycle.
* `TauCeti.CellChainSystem.cubicalChainModuleLinearMap_evaluatedChain`,
  `TauCeti.CellChainSystem.evaluatedChain_map`,
  `TauCeti.CellChainSystem.evaluatedChain_mem_cubicalChainModuleSupportedIn`: the push-forwards and
  the support of the evaluated chains.
* `TauCeti.CellChainSystem.coefficientPairing_coefficientDifferential`: pairing with them is a
  chain map from the twisted complex.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, Section 2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7 (the Latour cells
  and the fibration theorem).
-/

public section

noncomputable section

namespace TauCeti

open NormalizedCubicalChain

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)} {U : P → Type*}
  [∀ x, TopologicalSpace (U x)] (κ : ∀ x y, C(M x y × U y, U x)) {R : Type*} [CommRing R]

variable (R) in
/-- The **cell sum** of chains `s x y` of the spaces `M x y` and `σ y` of the cells `U y`:
`Σ_y κ_* (s x y × σ y)`, the right-hand side of the equation of a cell chain system. -/
def cellChainSum (s : ∀ x y, normalizedCubicalChainAlgebra (M x y) R)
    (σ : ∀ x, normalizedCubicalChainAlgebra (U x) R) (x : P) :
    normalizedCubicalChainAlgebra (U x) R :=
  ∑ y, cubicalChainSumPairing R (κ x y) (s x y) (σ y)

/-- The cell sum, unfolded. -/
theorem cellChainSum_def (s : ∀ x y, normalizedCubicalChainAlgebra (M x y) R)
    (σ : ∀ x, normalizedCubicalChainAlgebra (U x) R) (x : P) :
    cellChainSum κ R s σ x = ∑ y, cubicalChainSumPairing R (κ x y) (s x y) (σ y) :=
  (rfl)

/-- A **cell chain system** over the twisting chain system `S`, for the composition maps
`κ x y : M x y × U y → U x`: chains `σ x` of the cells `U x`, of cohomological degree `-ind x`,
satisfying `∂ σ x = Σ_y κ_* (s x y × σ y)`. For the compactified unstable manifolds of a Morse
function, chains representing their fundamental classes relative to the boundary form one. -/
structure CellChainSystem (S : TwistingChainSystem ind ι R) where
  /-- The chain of the cell `U x`. -/
  chain : ∀ x, normalizedCubicalChainAlgebra (U x) R
  /-- Each chain is homogeneous, of cohomological degree `-ind x`. -/
  mem_graded : ∀ x, chain x ∈ cubicalChainGrading (U x) R (-ind x)
  /-- The boundary of each chain is its cell sum. -/
  differential_chain : ∀ x,
    cubicalChainDifferential (U x) R (chain x) = cellChainSum κ R S.chain chain x

variable {κ}

/-- Two cell chain systems with the same chains are equal. -/
@[ext]
theorem CellChainSystem.ext {S : TwistingChainSystem ind ι R} {C₁ C₂ : CellChainSystem κ S}
    (h : ∀ x, C₁.chain x = C₂.chain x) : C₁ = C₂ := by
  cases C₁; cases C₂
  congr
  exact funext h

/-! ### Graded cell sums -/

section Graded

variable {s : ∀ x y, normalizedCubicalChainAlgebra (M x y) R}
  {σ : ∀ x, normalizedCubicalChainAlgebra (U x) R}

/-- The cell sum of families of chains of cohomological degrees `ind y - ind x + 1` and `-ind x`
vanishes when `ind x ≤ 0`: every term has cohomological degree `1 - ind x`, which is positive. -/
theorem cellChainSum_eq_zero_of_nonpos
    (hs : ∀ x y, s x y ∈ cubicalChainGrading (M x y) R (ind y - ind x + 1))
    (hσ : ∀ x, σ x ∈ cubicalChainGrading (U x) R (-ind x)) {x : P} (hx : ind x ≤ 0) :
    cellChainSum κ R s σ x = 0 :=
  Finset.sum_eq_zero fun y _ ↦ eq_zero_of_mem_cubicalChainGrading_of_pos _ _ (by omega)
    (cubicalChainSumPairing_mem _ (hs x y) (hσ y))

/-- Only the cells `y` with `0 ≤ ind y < ind x` contribute to the cell sum of `x` of families of
chains of cohomological degrees `ind y - ind x + 1` and `-ind y`. -/
theorem cellChainSum_eq_sum_subtype
    (hs : ∀ x y, s x y ∈ cubicalChainGrading (M x y) R (ind y - ind x + 1))
    (hσ : ∀ x, σ x ∈ cubicalChainGrading (U x) R (-ind x)) (x : P) :
    cellChainSum κ R s σ x = ∑ y : {y // 0 ≤ ind y ∧ ind y < ind x},
      cubicalChainSumPairing R (κ x y.val) (s x y.val) (σ y.val) := by
  rw [cellChainSum_def, ← Finset.sum_filter_of_ne (p := fun y ↦ 0 ≤ ind y ∧ ind y < ind x)
    fun y _ hy ↦ ?_, Finset.sum_subtype (p := fun y ↦ 0 ≤ ind y ∧ ind y < ind x) _ (by simp)]
  -- Outside that range one of the two factors has positive cohomological degree, so vanishes.
  by_contra hy'
  rcases le_or_gt (ind x) (ind y) with hxy | hyx
  · rw [eq_zero_of_mem_cubicalChainGrading_of_pos _ _ (by omega) (hs x y), map_zero,
      LinearMap.zero_apply] at hy
    exact hy rfl
  · rw [eq_zero_of_mem_cubicalChainGrading_of_pos _ _ (by omega) (hσ y), map_zero] at hy
    exact hy rfl

/-- The cell sum of `x` only depends on the chains of the cells of smaller index: two families of
chains of the cells which agree there have the same cell sum, for chains `s x y` of cohomological
degrees `ind y - ind x + 1`. -/
theorem cellChainSum_congr {σ' : ∀ x, normalizedCubicalChainAlgebra (U x) R}
    (hs : ∀ x y, s x y ∈ cubicalChainGrading (M x y) R (ind y - ind x + 1)) {x : P}
    (h : ∀ y, ind y < ind x → σ y = σ' y) :
    cellChainSum κ R s σ x = cellChainSum κ R s σ' x := by
  rw [cellChainSum_def, cellChainSum_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  -- Outside the range, the chain `s x y` of the other factor vanishes.
  by_cases hyx : ind y < ind x
  · rw [h y hyx]
  · rw [eq_zero_of_mem_cubicalChainGrading_of_pos _ _ (by omega) (hs x y), map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply]

end Graded

/-! ### The cell sum is a cycle -/

section Cycle

/-- **The boundary of a term of the cell sum** of a twisting chain system. Let the composition maps
be associative at `x`, and let `σ` be chains of the cells with boundaries `∂ σ y = τ y` at every `y`
of smaller index than `x`. Then by the twisting equation the boundary of `κ_* (s x y × σ y)` is the
sum over `z` of `(-1) ^ (ind x - ind z) • κ_* (s x z × κ_* (s z y × σ y))`, minus
`(-1) ^ (ind x - ind y) • κ_* (s x y × τ y)`. The hypothesis at `y` is only needed when
`ind y < ind x`, since otherwise the chain of `(x, y)` vanishes. -/
theorem cubicalChainDifferential_cubicalChainSumPairing_cell (S : TwistingChainSystem ind ι R)
    {σ τ : ∀ x, normalizedCubicalChainAlgebra (U x) R} {x : P}
    (hκ : ∀ y z (a : M x y) (b : M y z) (c : U z),
      κ x z (ι x y z (a, b), c) = κ x y (a, κ y z (b, c)))
    (h : ∀ y, ind y < ind x → cubicalChainDifferential (U y) R (σ y) = τ y) (y : P) :
    cubicalChainDifferential (U x) R (cubicalChainSumPairing R (κ x y) (S.chain x y) (σ y)) =
      ∑ z, (ind x - ind z).negOnePow • cubicalChainSumPairing R (κ x z) (S.chain x z)
          (cubicalChainSumPairing R (κ z y) (S.chain z y) (σ y)) -
        (ind x - ind y).negOnePow • cubicalChainSumPairing R (κ x y) (S.chain x y) (τ y) := by
  -- The boundary of the right factor is `τ y`, whenever the left factor is nonzero.
  have hσ : cubicalChainSumPairing R (κ x y) (S.chain x y)
      (cubicalChainDifferential (U y) R (σ y)) =
        cubicalChainSumPairing R (κ x y) (S.chain x y) (τ y) := by
    rcases lt_or_ge (ind y) (ind x) with hyx | hxy
    · rw [h y hyx]
    · rw [S.chain_eq_zero_of_le hxy, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  have hsign : (ind y - ind x + 1).negOnePow = -(ind x - ind y).negOnePow := by
    rw [Int.negOnePow_succ, ← Int.negOnePow_neg, neg_sub]
  rw [cubicalChainDifferential_cubicalChainSumPairing _ (S.mem_graded x y), hσ, S.twisting,
    twistingChainSum_def, map_sum, LinearMap.sum_apply, hsign, Units.neg_smul, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [map_zsmul_unit, LinearMap.smul_apply, cubicalChainSumPairing_assoc (hκ z y)]

/-- **The cell sum is a cycle.** Let the composition maps be associative,
`κ x z (ι x y z (a, b), c) = κ x y (a, κ y z (b, c))`, and let `σ` be chains of the cells
satisfying the equation `∂ σ y = Σ_z κ_* (s y z × σ z)` at every `y` of smaller index than `x`.
Then the cell sum of `x` is a cycle: this is the condition for choosing the chain of `x` in the
inductive construction of a cell chain system. -/
theorem cubicalChainDifferential_cellChainSum (S : TwistingChainSystem ind ι R)
    {σ : ∀ x, normalizedCubicalChainAlgebra (U x) R} {x : P}
    (hκ : ∀ y z (a : M x y) (b : M y z) (c : U z),
      κ x z (ι x y z (a, b), c) = κ x y (a, κ y z (b, c)))
    (h : ∀ y, ind y < ind x →
      cubicalChainDifferential (U y) R (σ y) = cellChainSum κ R S.chain σ y) :
    cubicalChainDifferential (U x) R (cellChainSum κ R S.chain σ x) = 0 := by
  rw [cellChainSum_def, map_sum,
    Finset.sum_congr rfl fun y _ ↦ cubicalChainDifferential_cubicalChainSumPairing_cell S hκ h y,
    Finset.sum_sub_distrib, sub_eq_zero]
  simp only [cellChainSum_def, map_sum, Finset.smul_sum]
  -- Both sides are the same double sum, with the two summation variables exchanged.
  exact Finset.sum_comm

end Cycle

/-! ### Push-forward of a cell chain system -/

namespace CellChainSystem

variable {V : P → Type*} [∀ x, TopologicalSpace (V x)] {l : ∀ x y, C(M x y × V y, V x)}
  {S : TwistingChainSystem ind ι R}

/-- **The push-forward of a cell chain system** along maps `j x : U x → V x` of the cells
compatible with the composition maps, `j x (κ x y (u, v)) = l x y (u, j y v)`. -/
def map (C : CellChainSystem κ S) (j : ∀ x, C(U x, V x))
    (hj : ∀ x y (u : M x y) (v : U y), j x (κ x y (u, v)) = l x y (u, j y v)) :
    CellChainSystem l S where
  chain x := cubicalChainSumMap R (j x) (C.chain x)
  mem_graded x := cubicalChainSumMap_mem _ (C.mem_graded x)
  differential_chain x := by
    rw [TauCeti.cubicalChainDifferential_cubicalChainSumMap, C.differential_chain,
      cellChainSum_def, cellChainSum_def, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simpa using cubicalChainSumMap_cubicalChainSumPairing_of_comp (h := .id (M x y)) (h' := j y)
      (g := j x) (f := κ x y) (f' := l x y) (hj x y) (S.chain x y) (C.chain y)

/-- The chains of the push-forward are the push-forwards of the chains. -/
@[simp]
theorem map_chain (C : CellChainSystem κ S) (j : ∀ x, C(U x, V x))
    (hj : ∀ x y (u : M x y) (v : U y), j x (κ x y (u, v)) = l x y (u, j y v)) (x : P) :
    (C.map j hj).chain x = cubicalChainSumMap R (j x) (C.chain x) :=
  (rfl)

/-- Pushing a cell chain system forward preserves the augmentations of its chains. -/
theorem augment_map_chain (C : CellChainSystem κ S) (j : ∀ x, C(U x, V x))
    (hj : ∀ x y (u : M x y) (v : U y), j x (κ x y (u, v)) = l x y (u, j y v)) (x : P) :
    augment (V x) R ((C.map j hj).chain x 0) = augment (U x) R (C.chain x 0) := by
  rw [map_chain, cubicalChainSumMap_apply, ← LinearMap.comp_apply, augment_map]

end CellChainSystem

/-! ### Evaluation -/

section Evaluation

variable {G Y : Type*} [TopologicalSpace G] [TopologicalSpace Y] {q : ∀ x y, C(M x y, G)}
  {e : ∀ x, C(U x, Y)} {a : C(G × Y, Y)}

/-- **Push-forward of the cell sum along evaluation maps**: if
`e x (κ x y (u, v)) = a (q x y u, e y v)`, the push-forward of the cell sum along `e x` is the sum
of the pairings by `a` of the push-forwards along `q` and `e`. -/
theorem cubicalChainSumMap_cellChainSum {x : P}
    (he : ∀ y (u : M x y) (v : U y), e x (κ x y (u, v)) = a (q x y u, e y v))
    (s : ∀ x y, normalizedCubicalChainAlgebra (M x y) R)
    (σ : ∀ x, normalizedCubicalChainAlgebra (U x) R) :
    cubicalChainSumMap R (e x) (cellChainSum κ R s σ x) =
      ∑ y, cubicalChainSumPairing R a (cubicalChainSumMap R (q x y) (s x y))
        (cubicalChainSumMap R (e y) (σ y)) := by
  rw [cellChainSum_def, map_sum]
  exact Finset.sum_congr rfl fun y _ ↦ cubicalChainSumMap_cubicalChainSumPairing_of_comp (he y) _ _

namespace CellChainSystem

variable [Monoid G] [ContinuousMul G] {S : TwistingChainSystem ind ι R}

/-- **The boundary of an evaluated cell chain.** Let `q x y : M x y → G` be multiplicative along
`ι`, so that the push-forwards `m x y = q_* (s x y)` form the twisting cocycle of `S`, and let
`e x (κ x y (u, v)) = a (q x y u, e y v)`. Then `∂ e_* (σ x) = Σ_y a_* (m x y × e_* (σ y))`. -/
theorem cubicalChainDifferential_cubicalChainSumMap (C : CellChainSystem κ S)
    (hq : ∀ x z y (u : M x z) (v : M z y), q x y (ι x z y (u, v)) = q x z u * q z y v)
    (he : ∀ x y (u : M x y) (v : U y), e x (κ x y (u, v)) = a (q x y u, e y v)) (x : P) :
    cubicalChainDifferential Y R (cubicalChainSumMap R (e x) (C.chain x)) =
      ∑ y, cubicalChainSumPairing R a ((S.twistingCocycle q hq).m x y)
        (cubicalChainSumMap R (e y) (C.chain y)) := by
  simp only [TwistingChainSystem.twistingCocycle_m]
  rw [TauCeti.cubicalChainDifferential_cubicalChainSumMap, C.differential_chain,
    cubicalChainSumMap_cellChainSum (he x)]

variable [MulAction G Y] [ContinuousSMul G Y]

variable (e) (K : Type*) in
/-- The **evaluated chain** of a cell: the push-forward `e_* (σ x)` of the chain of the cell
`U x` along `e x : U x → Y`, as an element of the module of chains of the space `Y`, on which the
chains of `G` act on the left through the action of `G` on `Y`. -/
def evaluatedChain (C : CellChainSystem κ S) (x : P) : cubicalChainModule Y K R :=
  (cubicalChainModuleEquiv Y K R).symm (cubicalChainSumMap R (e x) (C.chain x))

/-- The evaluated chain is the push-forward of the chain of the cell, read in the direct sum. -/
@[simp]
theorem cubicalChainModuleEquiv_evaluatedChain {K : Type*} (C : CellChainSystem κ S) (x : P) :
    cubicalChainModuleEquiv Y K R (C.evaluatedChain e K x) =
      cubicalChainSumMap R (e x) (C.chain x) :=
  LinearEquiv.apply_symm_apply _ _

/-- The augmentation of the evaluated chain of `x` is the augmentation of the component of
dimension `0` of the chain of the cell: pushing chains forward preserves their augmentation. -/
@[simp]
theorem cubicalChainModuleAugmentation_evaluatedChain {K : Type*} (C : CellChainSystem κ S)
    (x : P) :
    cubicalChainModuleAugmentation Y K R (C.evaluatedChain e K x) =
      NormalizedCubicalChain.augment (U x) R (C.chain x 0) := by
  rw [← (cubicalChainModuleEquiv Y K R).symm_apply_apply (C.evaluatedChain e K x),
    cubicalChainModuleEquiv_evaluatedChain,
    cubicalChainModuleAugmentation_symm_cubicalChainModuleEquiv_eq_augment,
    cubicalChainSumMap_apply, ← LinearMap.comp_apply, NormalizedCubicalChain.augment_map]

/-- The evaluated chain of `x` has cohomological degree `-ind x`. -/
theorem evaluatedChain_mem {K : Type*} (C : CellChainSystem κ S) (x : P) :
    C.evaluatedChain e K x ∈ cubicalChainModuleGrading Y K R (-ind x) :=
  mem_cubicalChainModuleGrading.2 (by
    rw [cubicalChainModuleEquiv_evaluatedChain]
    exact cubicalChainSumMap_mem _ (C.mem_graded x))

/-- Pushing the evaluated chains forward along a map `φ : Y → Y'` gives the chains evaluated
along `φ ∘ e`. -/
@[simp]
theorem cubicalChainModuleLinearMap_evaluatedChain {Y Y' : Type*} [TopologicalSpace Y]
    [TopologicalSpace Y'] {e : ∀ x, C(U x, Y)} {K K' : Type*} (C : CellChainSystem κ S)
    (φ : C(Y, Y')) (x : P) :
    cubicalChainModuleLinearMap (G' := K') R φ (C.evaluatedChain e K x) =
      C.evaluatedChain (fun x ↦ φ.comp (e x)) K' x :=
  (cubicalChainModuleEquiv Y' K' R).injective (by
    rw [cubicalChainModuleEquiv_linearMap, cubicalChainModuleEquiv_evaluatedChain,
      cubicalChainModuleEquiv_evaluatedChain, cubicalChainSumMap_comp, LinearMap.comp_apply])

/-- **The push-forward of a cell chain system evaluates through the composite maps.** -/
@[simp]
theorem evaluatedChain_map {V : P → Type*} [∀ x, TopologicalSpace (V x)]
    {l : ∀ x y, C(M x y × V y, V x)} {e : ∀ x, C(V x, Y)} {K : Type*} (C : CellChainSystem κ S)
    (j : ∀ x, C(U x, V x))
    (hj : ∀ x y (u : M x y) (v : U y), j x (κ x y (u, v)) = l x y (u, j y v)) (x : P) :
    (C.map j hj).evaluatedChain e K x = C.evaluatedChain (fun x ↦ (e x).comp (j x)) K x :=
  (cubicalChainModuleEquiv Y K R).injective (by
    rw [cubicalChainModuleEquiv_evaluatedChain, cubicalChainModuleEquiv_evaluatedChain, map_chain,
      cubicalChainSumMap_comp, LinearMap.comp_apply])

/-- If the evaluation map of the cell `U x` takes its values in `T`, the evaluated chain of `x` is
supported in `T`. -/
theorem evaluatedChain_mem_cubicalChainModuleSupportedIn {Y : Type*} [TopologicalSpace Y]
    {e : ∀ x, C(U x, Y)} {K : Type*} (C : CellChainSystem κ S) {x : P} {T : Set Y}
    (hT : ∀ v, e x v ∈ T) :
    C.evaluatedChain e K x ∈ cubicalChainModuleSupportedIn K R T := by
  let e' : C(U x, T) := ⟨fun v ↦ ⟨e x v, hT v⟩, (e x).continuous.subtype_mk hT⟩
  refine mem_cubicalChainModuleSupportedIn_iff.2
    ⟨(cubicalChainModuleEquiv T K R).symm (cubicalChainSumMap R e' (C.chain x)),
      (cubicalChainModuleEquiv Y K R).injective ?_⟩
  rw [cubicalChainModuleEquiv_linearMap, LinearEquiv.apply_symm_apply,
    cubicalChainModuleEquiv_evaluatedChain, ← LinearMap.comp_apply, ← cubicalChainSumMap_comp]
  -- `e x` is by definition `e'` followed by the inclusion of `T`
  rfl

/-- **The evaluated cell chains solve the cocycle equation.** Let `q x y : M x y → G` be
multiplicative along `ι`, with twisting cocycle `m x y = q_* (s x y)`, and let the evaluation of
the cells be equivariant, `e x (κ x y (u, v)) = q x y u • e y v`. Then the evaluated chains
`c x = e_* (σ x)` satisfy `Σ_y m x y · c y = ∂ c x`, the hypothesis of
`TauCeti.coefficientPairing_coefficientDifferential`. -/
theorem linearCombination_evaluatedChain {K : Type*} (C : CellChainSystem κ S)
    (hq : ∀ x z y (u : M x z) (v : M z y), q x y (ι x z y (u, v)) = q x z u * q z y v)
    (he : ∀ x y (u : M x y) (v : U y), e x (κ x y (u, v)) = q x y u • e y v) (x : P) :
    Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) (C.evaluatedChain e K)
        ((S.twistingCocycle q hq).toRowFinite.m x) =
      cubicalChainModuleDifferential Y K R (C.evaluatedChain e K x) := by
  refine (cubicalChainModuleEquiv Y K R).injective ?_
  rw [cubicalChainModuleEquiv_differential, cubicalChainModuleEquiv_evaluatedChain,
    C.cubicalChainDifferential_cubicalChainSumMap hq (a := leftActMap G Y)
      fun x y u v ↦ by rw [he, leftActMap_apply],
    Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [cubicalChainModuleEquiv_smul, cubicalChainModuleEquiv_evaluatedChain,
    TwistingCocycle.toRowFinite_m]

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [MulAction Gᵐᵒᵖ X]
  [ContinuousSMul Gᵐᵒᵖ X]

open MulOpposite in
/-- **Pairing with the evaluated cell chains is a chain map.** With `q` and `e` as in
`TauCeti.CellChainSystem.linearCombination_evaluatedChain`, a space `X` with a right action of `G`
and a map `f : X × Y → Z` balanced over `G`, the map from the twisted complex of the twisting
cocycle of `S`, with coefficients in the chains of `X`, to the chains of `Z` that sends a
coefficient `γ` at the generator `x` to `f_* (γ × c x)`, where `c x = e_* (σ x)` is the evaluated
chain of the cell, commutes with the differentials. -/
theorem coefficientPairing_coefficientDifferential {K : Type*} (C : CellChainSystem κ S)
    (hq : ∀ x z y (u : M x z) (v : M z y), q x y (ι x z y (u, v)) = q x z u * q z y v)
    (he : ∀ x y (u : M x y) (v : U y), e x (κ x y (u, v)) = q x y u • e y v) {f : C(X × Y, Z)}
    (hf : ∀ (g : G) (x : X) (y : Y), f (op g • x, y) = f (x, g • y))
    (u : P →₀ cubicalChainModule X G R) :
    coefficientPairing (C.evaluatedChain e K) f
        ((S.twistingCocycle q hq).toRowFinite.coefficientDifferential
          (cubicalChainModule_isDGRightModule X G R) u) =
      cubicalChainModuleDifferential Z K R (coefficientPairing (C.evaluatedChain e K) f u) :=
  TauCeti.coefficientPairing_coefficientDifferential _
    (C.linearCombination_evaluatedChain hq he) hf u

end CellChainSystem

end Evaluation

end TauCeti
