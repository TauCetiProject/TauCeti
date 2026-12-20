/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ContinuationChainSystem

/-!
# Push-forward, reindexing and regrading of continuation chain systems

A twisting chain system (`TauCeti.TwistingChainSystem`) can be pushed forward along maps of its
spaces compatible with the composition maps (`TauCeti.TwistingChainSystem.map`), and reindexed along
a bijection of its generators preserving the grading (`TauCeti.TwistingChainSystem.reindex`). This
file does the same for a continuation chain system `T` (`TauCeti.ContinuationChainSystem`) from `S`
to `S'` on spaces `N x y`:

* along maps `φ`, `φ'` and `ψ` of the spaces of `S`, of `S'` and of `T`, compatible with all the
  composition maps, the push-forwards of the chains of `T` form a continuation chain system from
  the push-forward of `S` along `φ` to that of `S'` along `φ'`
  (`TauCeti.ContinuationChainSystem.map`);
* along bijections `e : P₀ ≃ P` and `e' : Q₀ ≃ Q` of the generators preserving the gradings, the
  chains `ν (e x) (e' y)` form a continuation chain system from the reindexed `S` to the reindexed
  `S'` (`TauCeti.ContinuationChainSystem.reindex`);
* moving both gradings by the same constant `c`, the chains of `T` form a continuation chain system
  between the regraded twisting chain systems (`TauCeti.ContinuationChainSystem.regrade`, after
  `TauCeti.TwistingChainSystem.regrade`);
* a copy of `T` with new chains equal to its chains, between twisting chain systems equal to `S` and
  `S'` (`TauCeti.ContinuationChainSystem.copy`), fixes definitional equalities after these
  operations.

In Morse theory, the first carries a continuation chain system along homeomorphisms of the spaces
of continuation trajectories, such as the backward reading of the continuation trajectories of a
pair `(f₀, f₁)` as those of `(-f₁, -f₀)`; the second identifies the critical points of `-f` with
those of `f`; the third moves the grading `-ind` of the backward reading to the Morse index
`n - ind` of `-f`, on a manifold of dimension `n`.
-/

public section

noncomputable section

namespace TauCeti

open NormalizedCubicalChain

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {Q : Type*} [Fintype Q] {indQ : Q → ℤ}
  {M' : Q → Q → Type*} [∀ x y, TopologicalSpace (M' x y)] {N : P → Q → Type*}
  [∀ x y, TopologicalSpace (N x y)] {κ : ∀ x y z, C(M x y × N y z, N x z)}
  {κ' : ∀ x y z, C(N x y × M' y z, N x z)} {R : Type*} [CommRing R]
  {ι : ∀ x y z, C(M x y × M y z, M x z)} {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)}
  {S : TwistingChainSystem ind ι R} {S' : TwistingChainSystem indQ ι' R}

/-! ### Push-forward along maps of the spaces -/

section Map

variable {M₂ : P → P → Type*} [∀ x y, TopologicalSpace (M₂ x y)] {M₂' : Q → Q → Type*}
  [∀ x y, TopologicalSpace (M₂' x y)] {N₂ : P → Q → Type*} [∀ x y, TopologicalSpace (N₂ x y)]
  {ι₂ : ∀ x y z, C(M₂ x y × M₂ y z, M₂ x z)} {ι₂' : ∀ x y z, C(M₂' x y × M₂' y z, M₂' x z)}
  {κ₂ : ∀ x y z, C(M₂ x y × N₂ y z, N₂ x z)} {κ₂' : ∀ x y z, C(N₂ x y × M₂' y z, N₂ x z)}
  {φ : ∀ x y, C(M x y, M₂ x y)} {φ' : ∀ x y, C(M' x y, M₂' x y)} {ψ : ∀ x y, C(N x y, N₂ x y)}

namespace ContinuationChainSystem

variable (φ φ' ψ) in
/-- **The push-forward of a continuation chain system** along maps `φ`, `φ'` and `ψ` of the spaces
of `S`, of `S'` and of `T` that carry the composition maps `ι`, `ι'`, `κ` and `κ'` to `ι₂`, `ι₂'`,
`κ₂` and `κ₂'`: its chains are the push-forwards `ψ_* (ν x y)`, and it runs from the push-forward
of `S` along `φ` to the push-forward of `S'` along `φ'`. -/
def map (T : ContinuationChainSystem κ κ' S S')
    (hφ : ∀ x z y (u : M x z) (v : M z y), φ x y (ι x z y (u, v)) = ι₂ x z y (φ x z u, φ z y v))
    (hφ' : ∀ x z y (u : M' x z) (v : M' z y),
      φ' x y (ι' x z y (u, v)) = ι₂' x z y (φ' x z u, φ' z y v))
    (hκ : ∀ x z y (u : M x z) (v : N z y), ψ x y (κ x z y (u, v)) = κ₂ x z y (φ x z u, ψ z y v))
    (hκ' : ∀ x z y (u : N x z) (v : M' z y),
      ψ x y (κ' x z y (u, v)) = κ₂' x z y (ψ x z u, φ' z y v)) :
    ContinuationChainSystem κ₂ κ₂' (S.map φ hφ) (S'.map φ' hφ') where
  chain x y := cubicalChainSumMap R (ψ x y) (T.chain x y)
  mem_graded x y := cubicalChainSumMap_mem _ (T.mem_graded x y)
  continuation x y := by
    -- Push the continuation sum forward summand by summand.
    rw [cubicalChainDifferential_cubicalChainSumMap, T.continuation, continuationChainSum_def,
      continuationChainSum_def]
    simp only [map_add, map_sum, map_zsmul_unit, TwistingChainSystem.map_chain,
      fun z ↦ cubicalChainSumMap_cubicalChainSumPairing_of_comp (R := R) (hκ x z y),
      fun z ↦ cubicalChainSumMap_cubicalChainSumPairing_of_comp (R := R) (hκ' x z y)]

variable
  (hφ : ∀ x z y (u : M x z) (v : M z y), φ x y (ι x z y (u, v)) = ι₂ x z y (φ x z u, φ z y v))
  (hφ' : ∀ x z y (u : M' x z) (v : M' z y),
    φ' x y (ι' x z y (u, v)) = ι₂' x z y (φ' x z u, φ' z y v))
  (hκ : ∀ x z y (u : M x z) (v : N z y), ψ x y (κ x z y (u, v)) = κ₂ x z y (φ x z u, ψ z y v))
  (hκ' : ∀ x z y (u : N x z) (v : M' z y),
    ψ x y (κ' x z y (u, v)) = κ₂' x z y (ψ x z u, φ' z y v))

/-- The chains of the push-forward of a continuation chain system are the push-forwards of its
chains. -/
@[simp]
theorem map_chain (T : ContinuationChainSystem κ κ' S S') (x : P) (y : Q) :
    (T.map φ φ' ψ hφ hφ' hκ hκ').chain x y = cubicalChainSumMap R (ψ x y) (T.chain x y) :=
  (rfl)

end ContinuationChainSystem

end Map

/-! ### Reindexing along bijections of the generators -/

section Reindex

variable {P₀ : Type*} [Fintype P₀] {ind₀ : P₀ → ℤ} {Q₀ : Type*} [Fintype Q₀] {indQ₀ : Q₀ → ℤ}

namespace ContinuationChainSystem

/-- **Reindexing a continuation chain system** along bijections `e : P₀ ≃ P` and `e' : Q₀ ≃ Q` of
the generators that preserve the gradings: the chains `ν (e x) (e' y)` of the spaces
`N (e x) (e' y)`, with the composition maps at the images of the generators, form a continuation
chain system from the reindexed `S` to the reindexed `S'`. -/
def reindex (T : ContinuationChainSystem κ κ' S S') (e : P₀ ≃ P) (e' : Q₀ ≃ Q)
    (hind : ∀ x, ind (e x) = ind₀ x) (hind' : ∀ y, indQ (e' y) = indQ₀ y) :
    ContinuationChainSystem (N := fun x y ↦ N (e x) (e' y)) (fun x z y ↦ κ (e x) (e z) (e' y))
      (fun x z y ↦ κ' (e x) (e' z) (e' y)) (S.reindex e hind) (S'.reindex e' hind') where
  chain x y := T.chain (e x) (e' y)
  mem_graded x y := by simpa only [hind, hind'] using T.mem_graded (e x) (e' y)
  continuation x y := by
    rw [T.continuation, continuationChainSum_def, continuationChainSum_def, ← e.sum_comp,
      ← e'.sum_comp]
    simp only [hind, hind', TwistingChainSystem.reindex_chain]

/-- The chains of a reindexed continuation chain system are the chains of the system at the images
of the generators. -/
@[simp]
theorem reindex_chain (T : ContinuationChainSystem κ κ' S S') (e : P₀ ≃ P) (e' : Q₀ ≃ Q)
    (hind : ∀ x, ind (e x) = ind₀ x) (hind' : ∀ y, indQ (e' y) = indQ₀ y) (x : P₀) (y : Q₀) :
    (T.reindex e e' hind hind').chain x y = T.chain (e x) (e' y) :=
  (rfl)

end ContinuationChainSystem

end Reindex

/-! ### Regrading -/

section Regrade

variable {ind' : P → ℤ} {indQ' : Q → ℤ}

namespace ContinuationChainSystem

/-- **Regrading a continuation chain system** by a constant: the degrees of the chains and the
signs of the continuation equation involve the gradings `ind` and `indQ` only through differences
`indQ y - ind x` and `ind x - indQ z`, so the chains of a continuation chain system from `S` to
`S'` form a continuation chain system between the regraded twisting chain systems
(`TauCeti.TwistingChainSystem.regrade`) for all gradings `ind' = ind + c` and `indQ' = indQ + c`
moved by the same constant `c`. -/
def regrade (T : ContinuationChainSystem κ κ' S S') (c : ℤ) (hc : ∀ x, ind' x = ind x + c)
    (hc' : ∀ y, indQ' y = indQ y + c) :
    ContinuationChainSystem κ κ' (S.regrade c hc) (S'.regrade c hc') where
  chain := T.chain
  mem_graded x y := by simpa only [hc, hc', add_sub_add_right_eq_sub] using T.mem_graded x y
  continuation x y := by
    rw [T.continuation, continuationChainSum_def, continuationChainSum_def]
    simp only [hc, hc', add_sub_add_right_eq_sub, TwistingChainSystem.regrade_chain]

/-- The chains of a regraded continuation chain system are the chains of the system. -/
@[simp]
theorem regrade_chain (T : ContinuationChainSystem κ κ' S S') (c : ℤ)
    (hc : ∀ x, ind' x = ind x + c) (hc' : ∀ y, indQ' y = indQ y + c) :
    (T.regrade c hc hc').chain = T.chain :=
  (rfl)

end ContinuationChainSystem

end Regrade

/-! ### Copies -/

namespace ContinuationChainSystem

/-- **A copy of a continuation chain system** with new chains `ν` equal to its chains, between
twisting chain systems `S₂` and `S₂'` equal to `S` and `S'`. Useful to fix definitional equalities,
for instance to state a push-forward or a reindexing of `T` between twisting chain systems
characterized by their chains. -/
protected def copy (T : ContinuationChainSystem κ κ' S S') {S₂ : TwistingChainSystem ind ι R}
    {S₂' : TwistingChainSystem indQ ι' R} (hS : S₂ = S) (hS' : S₂' = S')
    (ν : ∀ x y, normalizedCubicalChainAlgebra (N x y) R) (hν : ν = T.chain) :
    ContinuationChainSystem κ κ' S₂ S₂' where
  chain := ν
  mem_graded := hν ▸ T.mem_graded
  continuation := by
    subst hS hS' hν
    exact T.continuation

/-- The chains of a copy of a continuation chain system are the new chains. -/
@[simp]
theorem copy_chain (T : ContinuationChainSystem κ κ' S S') {S₂ : TwistingChainSystem ind ι R}
    {S₂' : TwistingChainSystem indQ ι' R} (hS : S₂ = S) (hS' : S₂' = S')
    (ν : ∀ x y, normalizedCubicalChainAlgebra (N x y) R) (hν : ν = T.chain) :
    (T.copy hS hS' ν hν).chain = ν :=
  (rfl)

end ContinuationChainSystem

end TauCeti
