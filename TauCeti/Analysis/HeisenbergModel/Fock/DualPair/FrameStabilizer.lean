/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.NegativeRotations
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import TauCeti.Analysis.HeisenbergModel.Fock.CompactAction
import TauCeti.Analysis.HeisenbergModel.Fock.Fischer
import TauCeti.RepresentationTheory.Compact.InvariantFunctional
import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact.FrameStabilizer

/-!
# Invariant functionals under compact frame stabilizers in matrix Fock space

On the Fock space of `R × C` matrices with the signs `ε i * ε' j`, a subgroup `G` of `U(ε)` acts
through the left factor of the determinant-twisted pair action `TauCeti.Fock.pairWeil`. If `G`
contains, for every matrix, the rotations of a negative line that fix its negative columns, and the
twist weight is less than the number of positive columns, then every bounded functional invariant
under `G` is zero (`TauCeti.Fock.eq_zero_of_forall_pairWeil_left_apply_eq`).

This applies to the compact stabilizer of a frame `X` whose Gram matrix for the form `diag ε` is
not negative semidefinite, once `X` is moved by a suitable element of `U(ε)`, provided `ε` has at
least as many negative signs as the columns of `X` and the negative columns of the matrices
together (`TauCeti.Fock.exists_forall_pairWeil_left_apply_eq_imp_eq_zero`). The element of
`U(ε)` and the rotations in the stabilizer come from
`TauCeti.Fock.exists_forall_exists_maxCompact_rotation`.

## Main results

* `TauCeti.Fock.eq_zero_of_forall_pairWeil_left_apply_eq`: a subgroup of `U(ε)` with enough
  negative-line rotations has no nonzero invariant functional.
* `TauCeti.Fock.exists_forall_pairWeil_left_apply_eq_imp_eq_zero`: the compact stabilizer of a
  moved frame has no nonzero invariant functional.

## Attribution

Adapted from `New.Exchange.exists_isometry_fock_functional_eq_zero` in
`src/New/Determinant/Exchange/NegativeIndices.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The source works with the Fock space of all
infinite places of a CM field and a group element placed at one of them; here the statement is for
the Fock space of one place and any signs `ε`. The source asks `ε` to have exactly `card b` more
negative signs than the columns; here an inequality suffices. The source chooses `u` by Witt's
theorem; here it comes from `TauCeti.Fock.exists_forall_exists_maxCompact_rotation`.
-/

public section

open Matrix MvPolynomial
open scoped ComplexOrder

namespace TauCeti.Fock

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ}

/-- An element of `U(ε)` whose matrix is `1 + c • D`, for a matrix `D` supported on the negative
block, lies in the maximal compact subgroup. -/
private theorem mem_maxCompact_of_val_eq_one_add_smul {g : GL R ℂ} (hg : g ∈ unitaryGroup ε)
    {D : Matrix R R ℂ} (hD : ∀ i j, ε i ≠ -1 ∨ ε j ≠ -1 → D i j = 0) {c : ℂ}
    (hval : (g : Matrix R R ℂ) = 1 + c • D) : g ∈ maxCompact ε := by
  refine (mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε hg).2
    (mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 fun i j hij ↦ ?_)
  have hDij : D i j = 0 := hD i j (by by_contra! h; exact hij (h.1.trans h.2.symm))
  simp [hval, one_apply_ne (ne_of_apply_ne ε hij), hDij]

/-- Let `G` be a subgroup of `U(ε)`. Suppose that for every matrix `x` there is a matrix `D`,
supported on the negative block and killing the negative columns of `x`, such that `G` contains
`1 + (η - 1) • D` with determinant `η` for every `η` on the unit circle. If the row twist weight
`γ` is less than the number of positive columns, a bounded functional on matrix Fock space
invariant under the left action of `G` is zero. -/
theorem eq_zero_of_forall_pairWeil_left_apply_eq (γ γ' : ℤ)
    (hγ : γ < (Fintype.card {j // ε' j = 1} : ℤ)) {G : Subgroup (unitaryGroup ε)}
    (hrot : ∀ x : Matrix R C ℂ, ∃ D : Matrix R R ℂ,
      (∀ i j, ε i ≠ -1 ∨ ε j ≠ -1 → D i j = 0) ∧
      (∀ i j, ε' j = -1 → (D * x) i j = 0) ∧
      ∀ η : Circle, ∃ g ∈ G, g.val.val = 1 + ((η : ℂ) - 1) • D ∧ g.val.val.det = (η : ℂ))
    {l : FockSpace (pairSigns ε ε') →L[ℂ] ℂ}
    (hl : ∀ g ∈ G, ∀ v, l (pairWeil ε ε' γ γ' (g, 1) v) = l v) : l = 0 := by
  -- The rotations are block diagonal, so they lie in the part `K` of `G` in the maximal compact
  -- subgroup.
  set K := G ⊓ (maxCompact ε).comap (unitaryGroup ε).subtype
  replace hrot (x : Matrix R C ℂ) : ∃ D : Matrix R R ℂ,
      (∀ i j, ε i ≠ -1 ∨ ε j ≠ -1 → D i j = 0) ∧ (∀ i j, ε' j = -1 → (D * x) i j = 0) ∧
      ∀ η : Circle, ∃ g ∈ K, g.val.val = 1 + ((η : ℂ) - 1) • D ∧ g.val.val.det = (η : ℂ) := by
    exact (hrot x).imp fun D ⟨hD, hDx, h⟩ ↦ ⟨hD, hDx, fun η ↦ (h η).imp fun g ⟨hg, hval, hdet⟩ ↦
      ⟨⟨hg, mem_maxCompact_of_val_eq_one_add_smul g.prop hD hval⟩, hval, hdet⟩⟩
  -- Replace `K` by its closure `G'`, which lies in the maximal compact subgroup and is compact.
  set G' := K.topologicalClosure
  have hK' : (G' : Set (unitaryGroup ε)) ⊆ (↑) ⁻¹' (maxCompact ε : Set (GL R ℂ)) := by
    rw [Subgroup.topologicalClosure_coe]
    exact closure_minimal (fun g (hg : g ∈ K) ↦ hg.2)
      ((isCompact_maxCompact ε).isClosed.preimage continuous_subtypeVal)
  have hl' (g : unitaryGroup ε) (hg : g ∈ G') (v : FockSpace (pairSigns ε ε')) :
      l (pairWeil ε ε' γ γ' (g, 1) v) = l v := by
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at hg
    exact Set.EqOn.closure (fun g (hg : g ∈ K) ↦ hl g hg.1 v) (l.continuous.comp
      ((continuous_pairWeil ε ε' γ γ').comp
        ((continuous_id.prodMk continuous_const).prodMk continuous_const))) continuous_const hg
  have hGc : IsCompact (G' : Set (unitaryGroup ε)) := by
    rw [Subgroup.topologicalClosure_coe]
    exact ((isClosed_unitaryGroupOf _).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_maxCompact ε)).closure_of_subset fun g (hg : g ∈ K) ↦ hg.2
  have : CompactSpace G' := isCompact_iff_compactSpace.1 hGc
  borelize ↥G'
  let π : ContRepresentation ℂ G' (FockSpace (pairSigns ε ε')) :=
    .ofMonoidHom ((pairWeil ε ε' γ γ').comp ((MonoidHom.inl _ _).comp G'.subtype))
  -- On a vector of fixed homogeneous degree, the mean over `G'` is a fixed vector of that degree.
  have hhom (d : ℕ) (P : MvPolynomial (R × C) ℂ) (hP : P.IsHomogeneous d) :
      l (polyVector (pairSigns ε ε') P) = 0 := by
    have hW (g : G') (w : FockSpace (pairSigns ε ε'))
        (hw : w ∈ homogeneousPolyVectors (pairSigns ε ε') d) :
        π g w ∈ homogeneousPolyVectors (pairSigns ε ε') d := by
      refine pairWeil_mem_homogeneousPolyVectors_of_signBlocks γ γ' _ _ (fun i j hij ↦ ?_)
        (fun i j hij ↦ ?_) hw
      · exact mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1
          ((mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε g.val.prop).1 (hK' g.prop)) i j hij
      · simp [Matrix.one_apply_ne (ne_of_apply_ne ε' hij)]
    have hfixed : homogeneousPolyVectors (pairSigns ε ε') d ⊓ π.invariants = ⊥ := by
      refine eq_bot_iff.2 fun w ⟨hw, hinv⟩ ↦ ?_
      obtain ⟨Q, -, rfl⟩ := mem_homogeneousPolyVectors_iff.1 hw
      rw [Submodule.mem_bot, eq_zero_of_pairWeil_left_fixed γ γ' hγ hrot
        (fun g hg ↦ hinv ⟨g, K.le_topologicalClosure hg⟩), map_zero]
    have hcont : Continuous fun g : G' ↦ π g (polyVector (pairSigns ε ε') P) :=
      (continuous_pairWeil ε ε' γ γ').comp
        ((continuous_subtypeVal.prodMk continuous_const).prodMk continuous_const)
    exact π.apply_eq_zero_of_forall_fixed_eq_zero hW hfixed
      (v := ⟨_, (polyVector_mem_homogeneousPolyVectors_iff P d).2 hP⟩) hcont l
      fun g ↦ hl' g g.prop _
  -- Polynomial vectors are dense, and every polynomial is a sum of homogeneous components.
  refine DFunLike.coe_injective (denseRange_polyVector.equalizer l.continuous continuous_const
    (funext fun P ↦ ?_))
  rw [Function.comp_apply, ← P.sum_homogeneousComponent, map_sum, map_sum]
  exact Finset.sum_eq_zero fun d _ ↦ hhom d _ (homogeneousComponent_isHomogeneous d P)

/-! ### Compact frame stabilizers -/

/-- Let `X` be a frame whose Gram matrix `Xᴴ diag(ε) X` is not negative semidefinite, and let the
negative signs of `ε` be at least as many as the columns of `X` and the negative columns
`ε' j = -1` together. Let the row twist weight `γ` be less than the number of positive columns.
Then there is `u ∈ U(ε)` such that a bounded functional on matrix Fock space is zero as soon as it
is invariant under the left action of every element of the maximal compact subgroup that fixes
`u X`. -/
theorem exists_forall_pairWeil_left_apply_eq_imp_eq_zero {b : Type*} [Fintype b] (γ γ' : ℤ)
    (hγ : γ < (Fintype.card {j // ε' j = 1} : ℤ)) (X : Matrix R b ℂ)
    (hX : ¬ (-(Xᴴ * signMatrix ε * X)).PosSemidef)
    (hcard : Fintype.card b + Fintype.card {j // ε' j = -1} ≤ Fintype.card {i // ε i = -1}) :
    ∃ u : unitaryGroup ε, ∀ l : FockSpace (pairSigns ε ε') →L[ℂ] ℂ,
      (∀ g : unitaryGroup ε, (g : GL R ℂ) ∈ maxCompact ε →
        ((g : GL R ℂ) : Matrix R R ℂ) * (((u : GL R ℂ) : Matrix R R ℂ) * X) =
          ((u : GL R ℂ) : Matrix R R ℂ) * X →
        ∀ v, l (pairWeil ε ε' γ γ' (g, 1) v) = l v) → l = 0 := by
  obtain ⟨u, hu⟩ := exists_forall_exists_maxCompact_rotation X hX hcard
  refine ⟨u, fun l hl ↦ ?_⟩
  set Y : Matrix R b ℂ := ((u : GL R ℂ) : Matrix R R ℂ) * X
  -- The compact stabilizer of `u X`.
  refine eq_zero_of_forall_pairWeil_left_apply_eq γ γ' hγ
    (G := (maxCompact ε ⊓ MulAction.stabilizer (GL R ℂ) Y).subgroupOf (unitaryGroup ε))
    (fun x ↦ ?_) fun g hg ↦ hl g hg.1 hg.2
  -- The test matrix is the block of negative columns of `x`.
  obtain ⟨D, hsupp, hD, hrot⟩ := hu (x.submatrix id (Subtype.val : {j // ε' j = -1} → C))
  refine ⟨D, hsupp, fun i j hj ↦ ?_, fun η ↦ ?_⟩
  · simpa [Matrix.mul_apply] using congrFun (congrFun hD i) ⟨j, hj⟩
  · obtain ⟨g, hK, hval, hdet, hfix⟩ := hrot η
    exact ⟨g, ⟨hK, hfix⟩, hval, hdet⟩

end TauCeti.Fock
