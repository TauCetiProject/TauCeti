/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CellChainSystem
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ContinuationChainSystem
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Pairing.Augmentation

/-!
# Cell chain systems on contractible cells

Let `S` be a twisting chain system on spaces `M x y` and let `U x` be cells with composition maps
`κ x y : M x y × U y → U x`. A cell chain system over `S` (`TauCeti.CellChainSystem`) is a family of
chains `σ x` of `U x` of dimension `ind x` with `∂ σ x = Σ_y κ_* (s x y × σ y)`. This file shows
that when the cells are contractible such a system is determined, up to homotopy, by the
augmentations of its chains at the generators of index zero
(`TauCeti.CellChainSystem.exists_homotopy`): two systems `σ` and `σ'` with the same augmentations
there are joined by chains `h x` of `U x` of dimension `ind x + 1` with

`∂ h x = σ x - σ' x + Σ_y (-1) ^ (ind x - ind y) • κ_* (s x y × h y)`.

This is the method of acyclic models: the right-hand side is a cycle once the equation holds at the
generators of smaller index, and a cycle of augmentation zero of a contractible space is a boundary.

Two constructions produce cell chain systems to compare.

* The push-forward along maps of the cells compatible with the composition maps
  (`TauCeti.CellChainSystem.map`).
* The composite of a continuation chain system `T` from `S` to `S'`, on spaces `N x r`, with a cell
  chain system `σ'` over `S'` on cells `U' r`, along maps `μ x r : N x r × U' r → V x`: its chains
  are `Σ_r μ_* (T x r × σ' r)` (`TauCeti.ContinuationChainSystem.compCell`).

Evaluate the cells in a space `Y` with a left action of a topological monoid `G`, compatibly with
an evaluation of `S` in `G`. The evaluated chains of two cell chain systems on contractible cells
with the same augmentations in index zero are then homotopic solutions of the cocycle equation
(`TauCeti.CellChainSystem.exists_homotopy_evaluatedChain`). For the composite of `T` and `σ'`, with
an evaluation of `T` giving the continuation cocycle `ν`, they are the combinations
`Σ_r ν x r · c' r` of the evaluated chains `c'` of `σ'`
(`TauCeti.ContinuationChainSystem.evaluatedChain_compCell`). In Morse theory `U x` and `U' r` are
the compactified unstable manifolds of two Morse functions and `N x r` the spaces of continuation
trajectories, and the homotopy compares the image of an unstable manifold of the first function
with the unstable manifolds of the second.

## Main definitions

* `TauCeti.CellChainSystem.map`: the push-forward of a cell chain system.
* `TauCeti.ContinuationChainSystem.compCell`: the cell chain system of a continuation chain system
  followed by a cell chain system.

## Main results

* `TauCeti.ContinuationChainSystem.augment_compCell_chain`: the augmentations of the composite.
* `TauCeti.ContinuationChainSystem.evaluatedChain_compCell`: the evaluated chains of the composite
  are the combinations of those of the cell chain system with the continuation cocycle.
* `TauCeti.CellChainSystem.exists_homotopy`: two cell chain systems on contractible cells with the
  same augmentations in index zero are homotopic.
* `TauCeti.CellChainSystem.exists_homotopy_evaluatedChain`: their evaluated chains are homotopic
  solutions of the cocycle equation.

## References

* S. Eilenberg, S. Mac Lane, *Acyclic models*, Amer. J. Math. 75 (1953), 189–199.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 7.
-/

public section

noncomputable section

namespace TauCeti

open NormalizedCubicalChain

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)} {U V : P → Type*}
  [∀ x, TopologicalSpace (U x)] [∀ x, TopologicalSpace (V x)] {κ : ∀ x y, C(M x y × U y, U x)}
  {l : ∀ x y, C(M x y × V y, V x)} {R : Type*} [CommRing R] {S : TwistingChainSystem ind ι R}

/-! ### Push-forward of a cell chain system -/

namespace CellChainSystem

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

/-! ### A continuation chain system followed by a cell chain system -/

section CompCell

variable {Q : Type*} [Fintype Q] {indQ : Q → ℤ} {M' : Q → Q → Type*}
  [∀ x y, TopologicalSpace (M' x y)] {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)}
  {S' : TwistingChainSystem indQ ι' R} {N : P → Q → Type*} [∀ x y, TopologicalSpace (N x y)]
  {ν : ∀ x y z, C(M x y × N y z, N x z)} {ν' : ∀ x y z, C(N x y × M' y z, N x z)}
  {U' : Q → Type*} [∀ x, TopologicalSpace (U' x)] {κ' : ∀ x y, C(M' x y × U' y, U' x)}
  (μ : ∀ x r, C(N x r × U' r, V x))

namespace ContinuationChainSystem

/-- The boundary of a term of the composite of a continuation chain system and a cell chain system:
the two sums of the continuation equation, and the cell sum of the second factor. -/
private theorem cubicalChainDifferential_compCell_term (T : ContinuationChainSystem ν ν' S S')
    (C : CellChainSystem κ' S')
    (hμ : ∀ x y r (a : M x y) (w : N y r) (v : U' r),
      μ x r (ν x y r (a, w), v) = l x y (a, μ y r (w, v)))
    (hμ' : ∀ x r t (w : N x r) (b : M' r t) (v : U' t),
      μ x t (ν' x r t (w, b), v) = μ x r (w, κ' r t (b, v))) (x : P) (r : Q) :
    cubicalChainDifferential (V x) R (cubicalChainSumPairing R (μ x r) (T.chain x r) (C.chain r)) =
      ∑ y, cubicalChainSumPairing R (l x y) (S.chain x y)
          (cubicalChainSumPairing R (μ y r) (T.chain y r) (C.chain r)) -
        ∑ t, (indQ t - ind x).negOnePow • cubicalChainSumPairing R (μ x t) (T.chain x t)
          (cubicalChainSumPairing R (κ' t r) (S'.chain t r) (C.chain r)) +
        ∑ t, (indQ r - ind x).negOnePow • cubicalChainSumPairing R (μ x r) (T.chain x r)
          (cubicalChainSumPairing R (κ' r t) (S'.chain r t) (C.chain t)) := by
  have hsign (t : Q) : (ind x - indQ t - 1).negOnePow = -(indQ t - ind x).negOnePow := by
    rw [← Int.negOnePow_succ, ← Int.negOnePow_neg]
    congr 1
    ring
  rw [cubicalChainDifferential_cubicalChainSumPairing _ (T.mem_graded x r), T.continuation,
    C.differential_chain, continuationChainSum_def, cellChainSum_def]
  simp only [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, map_zsmul_unit,
    LinearMap.smul_apply, hsign, Units.neg_smul, Finset.sum_neg_distrib, Finset.smul_sum,
    ← sub_eq_add_neg, cubicalChainSumPairing_assoc (hμ x _ r),
    cubicalChainSumPairing_assoc (hμ' x _ r)]

/-- **A continuation chain system followed by a cell chain system.** Let `T` be a continuation
chain system from `S` to `S'` on spaces `N x r`, and `C` a cell chain system over `S'` on cells
`U' r`. Along maps `μ x r : N x r × U' r → V x` compatible with the composition maps, the chains
`Σ_r μ_* (T x r × C r)` form a cell chain system over `S` on the cells `V x`. -/
def compCell (T : ContinuationChainSystem ν ν' S S') (C : CellChainSystem κ' S')
    (hμ : ∀ x y r (a : M x y) (w : N y r) (v : U' r),
      μ x r (ν x y r (a, w), v) = l x y (a, μ y r (w, v)))
    (hμ' : ∀ x r t (w : N x r) (b : M' r t) (v : U' t),
      μ x t (ν' x r t (w, b), v) = μ x r (w, κ' r t (b, v))) :
    CellChainSystem l S where
  chain x := ∑ r, cubicalChainSumPairing R (μ x r) (T.chain x r) (C.chain r)
  mem_graded x := Submodule.sum_mem _ fun r _ ↦ by
    have hdeg : indQ r - ind x + -indQ r = -ind x := by ring
    exact hdeg ▸ cubicalChainSumPairing_mem _ (T.mem_graded x r) (C.mem_graded r)
  differential_chain x := by
    -- The terms through `N x r × M' r t × U' t` cancel after exchanging `r` and `t`.
    rw [map_sum, Finset.sum_congr rfl fun r _ ↦
      T.cubicalChainDifferential_compCell_term μ C hμ hμ' x r, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, cellChainSum_def,
      Finset.sum_comm (f := fun r t ↦ (indQ t - ind x).negOnePow • _), sub_add_cancel,
      Finset.sum_comm]
    simp only [map_sum]

/-- The chains of a continuation chain system followed by a cell chain system. -/
@[simp]
theorem compCell_chain (T : ContinuationChainSystem ν ν' S S') (C : CellChainSystem κ' S')
    (hμ : ∀ x y r (a : M x y) (w : N y r) (v : U' r),
      μ x r (ν x y r (a, w), v) = l x y (a, μ y r (w, v)))
    (hμ' : ∀ x r t (w : N x r) (b : M' r t) (v : U' t),
      μ x t (ν' x r t (w, b), v) = μ x r (w, κ' r t (b, v))) (x : P) :
    (T.compCell μ C hμ hμ').chain x =
      ∑ r, cubicalChainSumPairing R (μ x r) (T.chain x r) (C.chain r) :=
  (rfl)

/-- The augmentation of the composite at `x` is the sum of the products of the augmentations of the
chains of `T` leaving `x` and of the chains of the cells. -/
theorem augment_compCell_chain (T : ContinuationChainSystem ν ν' S S') (C : CellChainSystem κ' S')
    (hμ : ∀ x y r (a : M x y) (w : N y r) (v : U' r),
      μ x r (ν x y r (a, w), v) = l x y (a, μ y r (w, v)))
    (hμ' : ∀ x r t (w : N x r) (b : M' r t) (v : U' t),
      μ x t (ν' x r t (w, b), v) = μ x r (w, κ' r t (b, v))) (x : P) :
    augment (V x) R ((T.compCell μ C hμ hμ').chain x 0) =
      ∑ r, augment (N x r) R (T.chain x r 0) * augment (U' r) R (C.chain r 0) := by
  rw [compCell_chain]
  -- The component of dimension zero is additive.
  refine (congrArg _ (DFinsupp.finsetSum_apply _ _ _)).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ augment_cubicalChainSumPairing_apply_zero _ _ _

/-- **Evaluating a continuation chain system followed by a cell chain system.** Let `N x r` be
evaluated in the topological monoid `G` by `ρ x r`, multiplicatively, with continuation cocycle `ν`,
and let the evaluations of the cells satisfy `e x (μ x r (w, v)) = ρ x r w • e' r v`. Then the
evaluated chain of the composite at `x` is `Σ_r ν x r · c' r`, where `c'` are the evaluated chains
of the second cell chain system. -/
theorem evaluatedChain_compCell {G Y : Type*} [TopologicalSpace G] [TopologicalSpace Y] [Monoid G]
    [ContinuousMul G] [MulAction G Y] [ContinuousSMul G Y] {K : Type*} {q : ∀ x y, C(M x y, G)}
    {q' : ∀ x y, C(M' x y, G)} {ρ : ∀ x r, C(N x r, G)} {e : ∀ x, C(V x, Y)}
    {e' : ∀ r, C(U' r, Y)} (T : ContinuationChainSystem ν ν' S S') (C : CellChainSystem κ' S')
    (hμ : ∀ x y r (a : M x y) (w : N y r) (v : U' r),
      μ x r (ν x y r (a, w), v) = l x y (a, μ y r (w, v)))
    (hμ' : ∀ x r t (w : N x r) (b : M' r t) (v : U' t),
      μ x t (ν' x r t (w, b), v) = μ x r (w, κ' r t (b, v)))
    (hq : ∀ x z y (u : M x z) (v : M z y), q x y (ι x z y (u, v)) = q x z u * q z y v)
    (hq' : ∀ x z y (u : M' x z) (v : M' z y), q' x y (ι' x z y (u, v)) = q' x z u * q' z y v)
    (hν : ∀ x z y (u : M x z) (v : N z y), ρ x y (ν x z y (u, v)) = q x z u * ρ z y v)
    (hν' : ∀ x z y (u : N x z) (v : M' z y), ρ x y (ν' x z y (u, v)) = ρ x z u * q' z y v)
    (he : ∀ x r (w : N x r) (v : U' r), e x (μ x r (w, v)) = ρ x r w • e' r v) (x : P) :
    (T.compCell μ C hμ hμ').evaluatedChain e K x =
      Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) (C.evaluatedChain e' K)
        ((T.continuationCocycle ρ hq hq' hν hν').toRowFinite.ν x) := by
  refine (cubicalChainModuleEquiv Y K R).injective ?_
  rw [CellChainSystem.cubicalChainModuleEquiv_evaluatedChain, compCell_chain, map_sum,
    Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [cubicalChainModuleEquiv_smul, CellChainSystem.cubicalChainModuleEquiv_evaluatedChain,
    ContinuationCocycle.toRowFinite_ν, continuationCocycle_ν]
  exact cubicalChainSumMap_cubicalChainSumPairing_of_comp
    (fun w v ↦ by rw [he, leftActMap_apply]) _ _

end ContinuationChainSystem

end CompCell

/-! ### Homotopies on contractible cells -/

namespace CellChainSystem

/-- The right-hand side of the homotopy equation at `x` is a cycle once the equation holds at the
generators of smaller index. -/
private theorem cubicalChainDifferential_homotopySum
    (hl : ∀ x y z (a : M x y) (b : M y z) (c : V z), l x z (ι x y z (a, b), c) =
      l x y (a, l y z (b, c)))
    (C C' : CellChainSystem l S) {h : ∀ x, normalizedCubicalChainAlgebra (V x) R} {x : P}
    (hh : ∀ y, ind y < ind x → cubicalChainDifferential (V y) R (h y) =
      C.chain y - C'.chain y + ∑ z, (ind y - ind z).negOnePow •
        cubicalChainSumPairing R (l y z) (S.chain y z) (h z)) :
    cubicalChainDifferential (V x) R (C.chain x - C'.chain x + ∑ y, (ind x - ind y).negOnePow •
      cubicalChainSumPairing R (l x y) (S.chain x y) (h y)) = 0 := by
  -- The boundary of the term of `y`: by the twisting equation and the equation at `y`.
  have hterm (y : P) : cubicalChainDifferential (V x) R ((ind x - ind y).negOnePow •
      cubicalChainSumPairing R (l x y) (S.chain x y) (h y)) =
        ∑ z, (ind z - ind y).negOnePow • cubicalChainSumPairing R (l x z) (S.chain x z)
          (cubicalChainSumPairing R (l z y) (S.chain z y) (h y)) -
        (cubicalChainSumPairing R (l x y) (S.chain x y) (C.chain y) -
          cubicalChainSumPairing R (l x y) (S.chain x y) (C'.chain y)) -
        ∑ z, (ind y - ind z).negOnePow • cubicalChainSumPairing R (l x y) (S.chain x y)
          (cubicalChainSumPairing R (l y z) (S.chain y z) (h z)) := by
    have hhy : cubicalChainSumPairing R (l x y) (S.chain x y)
        (cubicalChainDifferential (V y) R (h y)) =
          cubicalChainSumPairing R (l x y) (S.chain x y) (C.chain y - C'.chain y +
            ∑ z, (ind y - ind z).negOnePow •
              cubicalChainSumPairing R (l y z) (S.chain y z) (h z)) := by
      rcases lt_or_ge (ind y) (ind x) with hyx | hxy
      · rw [hh y hyx]
      · rw [S.chain_eq_zero_of_le hxy, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    have hsign : (ind x - ind y).negOnePow * (ind y - ind x + 1).negOnePow = -1 := by
      rw [← Int.negOnePow_add, show ind x - ind y + (ind y - ind x + 1) = 1 by ring,
        Int.negOnePow_one]
    have hsign' (z : P) : (ind x - ind y).negOnePow * (ind x - ind z).negOnePow =
        (ind z - ind y).negOnePow := by
      rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
      exact ⟨ind x - ind z, by ring⟩
    rw [map_zsmul_unit, cubicalChainDifferential_cubicalChainSumPairing _ (S.mem_graded x y), hhy,
      S.twisting, twistingChainSum_def, smul_add, smul_smul, hsign]
    simp only [map_add, map_sub, map_sum, LinearMap.sum_apply, map_zsmul_unit,
      LinearMap.smul_apply, Finset.smul_sum, smul_smul, hsign', Units.neg_smul, one_smul,
      cubicalChainSumPairing_assoc (hl x _ y)]
    abel
  rw [map_add, map_sub, C.differential_chain, C'.differential_chain, map_sum,
    Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, cellChainSum_def, cellChainSum_def,
    Finset.sum_comm (f := fun y z ↦ (ind z - ind y).negOnePow • _)]
  abel

/-- One step of the construction of a homotopy: a chain solving the equation at `x`, once it holds
at the generators of smaller index. -/
private theorem exists_homotopy_step [∀ x, ContractibleSpace (V x)] (hind : ∀ x, 0 ≤ ind x)
    (hl : ∀ x y z (a : M x y) (b : M y z) (c : V z), l x z (ι x y z (a, b), c) =
      l x y (a, l y z (b, c)))
    (C C' : CellChainSystem l S)
    (haug : ∀ x, ind x = 0 → augment (V x) R (C.chain x 0) = augment (V x) R (C'.chain x 0))
    {h : ∀ x, normalizedCubicalChainAlgebra (V x) R}
    (hh : ∀ x, h x ∈ cubicalChainGrading (V x) R (-ind x - 1)) {x : P}
    (hd : ∀ y, ind y < ind x → cubicalChainDifferential (V y) R (h y) =
      C.chain y - C'.chain y + ∑ z, (ind y - ind z).negOnePow •
        cubicalChainSumPairing R (l y z) (S.chain y z) (h z)) :
    ∃ c ∈ cubicalChainGrading (V x) R (-ind x - 1), cubicalChainDifferential (V x) R c =
      C.chain x - C'.chain x + ∑ y, (ind x - ind y).negOnePow •
        cubicalChainSumPairing R (l x y) (S.chain x y) (h y) := by
  refine exists_mem_cubicalChainGrading_cubicalChainDifferential_eq
    (add_mem (sub_mem (C.mem_graded x) (C'.mem_graded x)) (Submodule.sum_mem _ fun y _ ↦ ?_))
    (cubicalChainDifferential_homotopySum hl C C' hd) fun hx ↦ ?_
  · have hdeg : ind y - ind x + 1 + (-ind y - 1) = -ind x := by ring
    rw [Units.smul_def]
    exact zsmul_mem (hdeg ▸ cubicalChainSumPairing_mem _ (S.mem_graded x y) (hh y)) _
  · -- In index zero the sum is empty, since the generators have nonnegative index.
    rw [Finset.sum_eq_zero fun y _ ↦ by
      rw [S.chain_eq_zero_of_le (show ind x ≤ ind y by have := hind y; omega), map_zero,
        LinearMap.zero_apply, smul_zero], add_zero]
    exact (congrArg _ (DirectSum.sub_apply _ _ _)).trans
      (by rw [map_sub, haug x (by omega), sub_self])

/-- **Cell chain systems on contractible cells are determined up to homotopy by their augmentations
in index zero.** Let the cells `V x` be contractible, with associative composition maps, and let the
generators have nonnegative index. If two cell chain systems over `S` have chains of the same
augmentation at every generator of index zero, there are chains `h x` of `V x`, of dimension
`ind x + 1`, with `∂ h x = C x - C' x + Σ_y (-1) ^ (ind x - ind y) • l_* (s x y × h y)`. -/
theorem exists_homotopy [∀ x, ContractibleSpace (V x)] (hind : ∀ x, 0 ≤ ind x)
    (hl : ∀ x y z (a : M x y) (b : M y z) (c : V z), l x z (ι x y z (a, b), c) =
      l x y (a, l y z (b, c)))
    (C C' : CellChainSystem l S)
    (haug : ∀ x, ind x = 0 → augment (V x) R (C.chain x 0) = augment (V x) R (C'.chain x 0)) :
    ∃ h : ∀ x, normalizedCubicalChainAlgebra (V x) R,
      (∀ x, h x ∈ cubicalChainGrading (V x) R (-ind x - 1)) ∧
      ∀ x, cubicalChainDifferential (V x) R (h x) =
        C.chain x - C'.chain x + ∑ y, (ind x - ind y).negOnePow •
          cubicalChainSumPairing R (l x y) (S.chain x y) (h y) := by
  obtain ⟨h, hh, hd⟩ := exists_forall_mem_cubicalChainGrading_of_forall_exists
    (N := fun x (_ : Unit) ↦ V x) (k := R) (deg := fun x _ ↦ -ind x - 1)
    (fun h x _ c ↦ cubicalChainDifferential (V x) R c =
      C.chain x - C'.chain x + ∑ y, (ind x - ind y).negOnePow •
        cubicalChainSumPairing R (l x y) (S.chain x y) (h y ()))
    (fun h h' x _ c _ _ hs hc ↦ hc.trans <| congrArg _ <| Finset.sum_congr rfl fun y _ ↦ by
      by_cases hyx : ind y < ind x
      · rw [hs y () (by omega)]
      · rw [S.chain_eq_zero_of_le (not_lt.1 hyx), map_zero, LinearMap.zero_apply,
          LinearMap.zero_apply])
    (fun h x _ hh hd ↦ exists_homotopy_step hind hl C C' haug (h := fun y ↦ h y ())
      (fun y ↦ hh y ()) fun y hy ↦ hd y () (by omega))
  exact ⟨fun x ↦ h x (), fun x ↦ hh x (), fun x ↦ hd x ()⟩

/-! ### The homotopy between evaluated chains -/

variable {G Y : Type*} [TopologicalSpace G] [TopologicalSpace Y] [Monoid G] [ContinuousMul G]
  [MulAction G Y] [ContinuousSMul G Y] {q : ∀ x y, C(M x y, G)} {e : ∀ x, C(V x, Y)}

/-- **The push-forward of a cell chain system evaluates through the composite maps.** -/
@[simp]
theorem evaluatedChain_map {K : Type*} (C : CellChainSystem κ S) (j : ∀ x, C(U x, V x))
    (hj : ∀ x y (u : M x y) (v : U y), j x (κ x y (u, v)) = l x y (u, j y v)) (x : P) :
    (C.map j hj).evaluatedChain e K x = C.evaluatedChain (fun x ↦ (e x).comp (j x)) K x :=
  (cubicalChainModuleEquiv Y K R).injective (by
    rw [cubicalChainModuleEquiv_evaluatedChain, cubicalChainModuleEquiv_evaluatedChain, map_chain,
      cubicalChainSumMap_comp, LinearMap.comp_apply])

/-- **Homotopic evaluated chains.** Let two cell chain systems on contractible cells have chains of
the same augmentation at the generators of index zero, let `q x y : M x y → G` be multiplicative
along `ι`, and let the evaluation of the cells in a space `Y` with a left action of `G` be
equivariant. Then the evaluated chains of the two systems, two solutions of the cocycle equation of
the twisting cocycle `m x y = q_* (s x y)`, are homotopic: there are chains `k x` of `Y` of
dimension `ind x + 1` with `∂ k x + Σ_y (-1) ^ |m x y| • m x y · k y = c x - c' x`, the hypothesis
of `TauCeti.coefficientPairing_sub_coefficientPairing`. -/
theorem exists_homotopy_evaluatedChain [∀ x, ContractibleSpace (V x)] {K : Type*}
    (hind : ∀ x, 0 ≤ ind x)
    (hl : ∀ x y z (a : M x y) (b : M y z) (c : V z), l x z (ι x y z (a, b), c) =
      l x y (a, l y z (b, c)))
    (C C' : CellChainSystem l S)
    (haug : ∀ x, ind x = 0 → augment (V x) R (C.chain x 0) = augment (V x) R (C'.chain x 0))
    (hq : ∀ x z y (u : M x z) (v : M z y), q x y (ι x z y (u, v)) = q x z u * q z y v)
    (he : ∀ x y (u : M x y) (v : V y), e x (l x y (u, v)) = q x y u • e y v) :
    ∃ k : P → cubicalChainModule Y K R,
      (∀ x, k x ∈ cubicalChainModuleGrading Y K R (-ind x - 1)) ∧
      ∀ x, cubicalChainModuleDifferential Y K R (k x) +
          rowFiniteSignedMap (R := R) (A := normalizedCubicalChainAlgebra G R)
            (𝒜 := cubicalChainGrading G R) k ((S.twistingCocycle q hq).toRowFinite.m x) =
        C.evaluatedChain e K x - C'.evaluatedChain e K x := by
  obtain ⟨h, hh, hd⟩ := exists_homotopy hind hl C C' haug
  refine ⟨fun x ↦ (cubicalChainModuleEquiv Y K R).symm (cubicalChainSumMap R (e x) (h x)),
    fun x ↦ mem_cubicalChainModuleGrading.2 (by
      rw [LinearEquiv.apply_symm_apply]; exact cubicalChainSumMap_mem _ (hh x)), fun x ↦ ?_⟩
  -- The Koszul sign of the entry `m x y` is opposite to the sign in the homotopy equation.
  have hsign (y : P) : (ind y - ind x + 1).negOnePow = -(ind x - ind y).negOnePow := by
    rw [Int.negOnePow_succ, ← Int.negOnePow_neg, neg_sub]
  have hpush (y : P) : cubicalChainSumMap R (e x)
      (cubicalChainSumPairing R (l x y) (S.chain x y) (h y)) =
        cubicalChainSumPairing R (leftActMap G Y) (cubicalChainSumMap R (q x y) (S.chain x y))
          (cubicalChainSumMap R (e y) (h y)) :=
    cubicalChainSumMap_cubicalChainSumPairing_of_comp
      (fun u v ↦ by rw [he, leftActMap_apply]) _ _
  refine (cubicalChainModuleEquiv Y K R).injective ?_
  rw [TwistingCocycle.rowFiniteSignedMap_toRowFinite_m, map_add, map_sub, map_sum,
    cubicalChainModuleEquiv_differential, LinearEquiv.apply_symm_apply,
    TauCeti.cubicalChainDifferential_cubicalChainSumMap, hd, map_add, map_sub, map_sum]
  simp only [cubicalChainModuleEquiv_evaluatedChain, hsign, Units.neg_smul, map_neg, map_zsmul_unit,
    cubicalChainModuleEquiv_smul, LinearEquiv.apply_symm_apply, hpush,
    TwistingChainSystem.twistingCocycle_m, Finset.sum_neg_distrib, add_neg_cancel_right]

end CellChainSystem

end TauCeti
