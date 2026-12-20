/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.NegativeRotations
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.HeisenbergModel.Fock.CompactAction
import TauCeti.Analysis.HeisenbergModel.Fock.Fischer
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Frame.Stabilizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.RepresentationTheory.Compact.InvariantFunctional

/-!
# Invariant functionals under compact frame stabilizers in matrix Fock space

On the Fock space of `R × C` matrices with the signs `ε i * ε' j`, a subgroup `G` of the
maximal compact subgroup of `U(ε)` acts through the left factor of the determinant-twisted pair
action `TauCeti.Fock.pairWeil`. If `G` contains, for every matrix, the rotations of a negative
line that fix its negative columns, and the twist weight is less than the number of positive
columns, then every bounded functional invariant under `G` is zero
(`TauCeti.Fock.eq_zero_of_forall_pairWeil_left_apply_eq`).

This applies to the compact stabilizer of a frame `X` whose Gram matrix for the form `diag ε` is
not negative semidefinite, once `X` is moved by a suitable element of `U(ε)`, provided `ε` has at
least as many negative signs as the columns of `X` and the negative columns of the matrices
together (`TauCeti.Fock.exists_forall_pairWeil_left_apply_eq_imp_eq_zero`).

## Main results

* `TauCeti.Fock.eq_zero_of_forall_pairWeil_left_apply_eq`: a subgroup of the maximal
  compact subgroup with enough negative-line rotations has no nonzero invariant functional.
* `TauCeti.Fock.exists_forall_exists_maxCompact_rotation`: the compact stabilizer of a moved frame
  contains the negative-line rotations that fix any given test matrix of the right size.
* `TauCeti.Fock.exists_forall_pairWeil_left_apply_eq_imp_eq_zero`: the compact stabilizer of a
  moved frame has no nonzero invariant functional.

## Main definitions

* `TauCeti.Fock.ofIndefiniteUnitaryGroup`: the embedding `U(p, q) → U(ε)` given by sorting the
  indices of `ε` into positive ones `p` and the others `q`.

## Attribution

Adapted from `New.Exchange.exists_isometry_fock_functional_eq_zero` in
`src/New/Determinant/Exchange/NegativeIndices.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The source works with the Fock space of all
infinite places of a CM field and a group element placed at one of them; here the statement is for
the Fock space of one place and any signs `ε`. The source asks `ε` to have exactly `card b` more
negative signs than the columns; here an inequality suffices. The source chooses `u` by Witt's
theorem; here it comes from
`Matrix.exists_indefiniteUnitaryGroup_forall_exists_negativeLineRotation_mul_eq_self`, after sorting
the indices of `ε` into positive and negative ones.
-/

public section

open Matrix MvPolynomial LieAlgebra.Orthogonal
open TauCeti.Matrix (indefiniteUnitaryGroup)
open TauCeti.Matrix.indefiniteUnitaryGroup
open scoped ComplexOrder

namespace TauCeti.Fock

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ}

/-- Let `G` be a subgroup of `U(ε)` inside the maximal compact subgroup. Suppose that for every
matrix `x` there is a matrix `D`, supported on the negative block and killing the negative columns
of `x`, such that `G` contains `1 + (η - 1) • D` with determinant `η` for every `η` on the unit
circle. If the row twist weight `γ` is less than the number of positive columns, a bounded
functional on matrix Fock space invariant under the left action of `G` is zero. -/
theorem eq_zero_of_forall_pairWeil_left_apply_eq (γ γ' : ℤ)
    (hγ : γ < (Fintype.card {j // ε' j = 1} : ℤ)) {G : Subgroup (unitaryGroup ε)}
    (hK : ∀ g ∈ G, (g : GL R ℂ) ∈ maxCompact ε)
    (hrot : ∀ x : Matrix R C ℂ, ∃ D : Matrix R R ℂ,
      (∀ i j, ε i ≠ -1 ∨ ε j ≠ -1 → D i j = 0) ∧
      (∀ i j, ε' j = -1 → (D * x) i j = 0) ∧
      ∀ η : Circle, ∃ g ∈ G, g.val.val = 1 + ((η : ℂ) - 1) • D ∧ g.val.val.det = (η : ℂ))
    {l : FockSpace (pairSigns ε ε') →L[ℂ] ℂ}
    (hl : ∀ g ∈ G, ∀ v, l (pairWeil ε ε' γ γ' (g, 1) v) = l v) : l = 0 := by
  -- Replace `G` by its closure `G'`, which lies in the maximal compact subgroup and is compact.
  set G' := G.topologicalClosure
  have hK' (g : unitaryGroup ε) (hg : g ∈ G') : (g : GL R ℂ) ∈ maxCompact ε := by
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at hg
    exact closure_minimal (t := {g : unitaryGroup ε | (g : GL R ℂ) ∈ maxCompact ε}) hK
      ((isCompact_maxCompact ε).isClosed.preimage continuous_subtypeVal) hg
  have hl' (g : unitaryGroup ε) (hg : g ∈ G') (v : FockSpace (pairSigns ε ε')) :
      l (pairWeil ε ε' γ γ' (g, 1) v) = l v := by
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at hg
    have hclosed : IsClosed (⋂ v, {g : unitaryGroup ε | l (pairWeil ε ε' γ γ' (g, 1) v) = l v}) :=
      isClosed_iInter fun v ↦ isClosed_eq (l.continuous.comp ((continuous_pairWeil ε ε' γ γ').comp
        ((continuous_id.prodMk continuous_const).prodMk continuous_const))) continuous_const
    exact Set.mem_iInter.1
      (closure_minimal (fun g hg ↦ Set.mem_iInter.2 (hl g hg)) hclosed hg) v
  have hGc : IsCompact (G' : Set (unitaryGroup ε)) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    refine (isCompact_maxCompact ε).of_isClosed_subset ?_ (by rintro _ ⟨g, hg, rfl⟩; exact hK' g hg)
    exact (isClosed_unitaryGroupOf _).isClosedEmbedding_subtypeVal.isClosedMap _
      G.isClosed_topologicalClosure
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
          ((mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε g.val.prop).1 (hK' _ g.prop)) i j hij
      · simp [Matrix.one_apply_ne (ne_of_apply_ne ε' hij)]
    have hfixed : homogeneousPolyVectors (pairSigns ε ε') d ⊓ π.invariants = ⊥ := by
      refine eq_bot_iff.2 fun w ⟨hw, hinv⟩ ↦ ?_
      obtain ⟨Q, -, rfl⟩ := mem_homogeneousPolyVectors_iff.1 hw
      rw [Submodule.mem_bot, eq_zero_of_pairWeil_left_fixed γ γ' hγ hrot
        (fun g hg ↦ hinv ⟨g, G.le_topologicalClosure hg⟩), map_zero]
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

/-! ### Sorting the signs -/

omit [Fintype R] in
variable (ε) in
/-- Sorting the indices of `ε` into the positive ones and the others turns `diag ε` into the
form `diag(1, -1)` of `U(p, q)`. -/
theorem signMatrix_eq_submatrix_indefiniteDiagonal :
    signMatrix ε = (indefiniteDiagonal {i // ε i = 1} {i // ¬ε i = 1} ℂ).submatrix
      (Equiv.sumCompl fun i ↦ ε i = 1).symm (Equiv.sumCompl fun i ↦ ε i = 1).symm := by
  rw [indefiniteDiagonal, submatrix_diagonal_equiv, signMatrix_eq_diagonal]
  congr 1
  funext i
  rcases Int.units_eq_one_or (ε i) with hi | hi
  · simp [Equiv.sumCompl_symm_apply_of_pos (p := fun i ↦ ε i = 1) hi, hi]
  · have hi' : ¬ε i = 1 := by simp [hi]
    simp [Equiv.sumCompl_symm_apply_of_neg (p := fun i ↦ ε i = 1) hi', hi]

variable (ε) in
/-- The embedding of `U(p, q)`, the unitary group of `diag(1, -1)` for the positive indices `p`
of `ε` and the others `q`, into `U(ε)` that renumbers rows and columns by sorting the indices of
`ε`. -/
noncomputable def ofIndefiniteUnitaryGroup :
    indefiniteUnitaryGroup {i // ε i = 1} {i // ¬ε i = 1} ℂ →* unitaryGroup ε :=
  ((Units.map (reindexAlgEquiv ℂ ℂ (Equiv.sumCompl fun i ↦ ε i = 1)).toMonoidHom).comp
    (indefiniteUnitaryGroup _ _ ℂ).subtype).codRestrict _ fun g ↦ by
    have hg := g.prop
    rw [mem_unitaryGroupOf_iff] at hg
    -- `reindex` is `submatrix` by definition.
    have h : (((Units.map (reindexAlgEquiv ℂ ℂ (Equiv.sumCompl fun i ↦ ε i = 1)).toMonoidHom).comp
        (indefiniteUnitaryGroup _ _ ℂ).subtype g : GL R ℂ) : Matrix R R ℂ) =
        g.val.val.submatrix (Equiv.sumCompl fun i ↦ ε i = 1).symm
          (Equiv.sumCompl fun i ↦ ε i = 1).symm := (rfl)
    rw [mem_unitaryGroupOf_iff, signMatrix_eq_submatrix_indefiniteDiagonal, h,
      star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      ← star_eq_conjTranspose, hg]

/-- The matrix of the image of `g` is the matrix of `g` with rows and columns renumbered. -/
@[simp]
theorem coe_ofIndefiniteUnitaryGroup (g : indefiniteUnitaryGroup {i // ε i = 1} {i // ¬ε i = 1} ℂ) :
    ((ofIndefiniteUnitaryGroup ε g : GL R ℂ) : Matrix R R ℂ) =
      g.val.val.submatrix (Equiv.sumCompl fun i ↦ ε i = 1).symm
        (Equiv.sumCompl fun i ↦ ε i = 1).symm :=
  -- `reindex` is `submatrix` by definition.
  (rfl)

/-- An element of `U(p, q)` that is also unitary for the definite form goes into the maximal
compact subgroup of `U(ε)`. -/
theorem ofIndefiniteUnitaryGroup_mem_maxCompact
    {g : indefiniteUnitaryGroup {i // ε i = 1} {i // ¬ε i = 1} ℂ}
    (hg : g.val.val ∈ _root_.Matrix.unitaryGroup _ ℂ) :
    (ofIndefiniteUnitaryGroup ε g : GL R ℂ) ∈ maxCompact ε := by
  refine (mem_maxCompact_iff ε).2 ⟨(ofIndefiniteUnitaryGroup ε g).prop,
    mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 ?_⟩
  rw [coe_ofIndefiniteUnitaryGroup, _root_.Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose,
    conjTranspose_submatrix, submatrix_mul_equiv, ← star_eq_conjTranspose,
    _root_.Matrix.mem_unitaryGroup_iff.1 hg, submatrix_one_equiv]

/-! ### Compact frame stabilizers -/

/-- Let `X` be a frame whose Gram matrix `Xᴴ diag(ε) X` is not negative semidefinite, and let the
negative signs of `ε` be at least as many as the columns of `X` and of a test matrix together.
Then there is `u ∈ U(ε)` such that for every test matrix `Y` some matrix `D`, supported on the
negative block, kills `Y`, and for every `η` on the unit circle the maximal compact subgroup
contains `1 + (η - 1) • D`, of determinant `η`, fixing `u X`. -/
theorem exists_forall_exists_maxCompact_rotation {a b : Type*} [Fintype a] [Fintype b]
    (X : Matrix R b ℂ) (hX : ¬ (-(Xᴴ * signMatrix ε * X)).PosSemidef)
    (hcard : Fintype.card b + Fintype.card a ≤ Fintype.card {i // ε i = -1}) :
    ∃ u : unitaryGroup ε, ∀ Y : Matrix R a ℂ, ∃ D : Matrix R R ℂ,
      (∀ i j, ε i ≠ -1 ∨ ε j ≠ -1 → D i j = 0) ∧ D * Y = 0 ∧
      ∀ η : Circle, ∃ g : unitaryGroup ε, (g : GL R ℂ) ∈ maxCompact ε ∧
        ((g : GL R ℂ) : Matrix R R ℂ) = 1 + ((η : ℂ) - 1) • D ∧
        ((g : GL R ℂ) : Matrix R R ℂ).det = η ∧
        ((g : GL R ℂ) : Matrix R R ℂ) * (((u : GL R ℂ) : Matrix R R ℂ) * X) =
          ((u : GL R ℂ) : Matrix R R ℂ) * X := by
  -- Sort the indices into positive and negative ones, so that `diag ε` becomes `diag(1, -1)`,
  -- and transport the negative-line rotations of `U(p, q)` along the sorting `e`.
  set e : R ≃ {i // ε i = 1} ⊕ {i // ¬ε i = 1} := (Equiv.sumCompl fun i ↦ ε i = 1).symm
  have he_pos {i : R} (hi : ε i ≠ -1) :
      e i = Sum.inl ⟨i, (Int.units_eq_one_or _).resolve_right hi⟩ :=
    Equiv.sumCompl_symm_apply_of_pos _
  let X' : Matrix ({i // ε i = 1} ⊕ {i // ¬ε i = 1}) b ℂ := X.submatrix e.symm id
  have hX' : ¬ (-(X'ᴴ * indefiniteDiagonal {i // ε i = 1} {i // ¬ε i = 1} ℂ * X') :
      Matrix b b ℂ).PosSemidef := by
    rw [signMatrix_eq_submatrix_indefiniteDiagonal, indefiniteDiagonal, submatrix_diagonal_equiv,
      ← reindex_refl_refl (_ * _ * X), ← conjTranspose_reindex_mul_diagonal_mul_reindex] at hX
    simpa [X', e, indefiniteDiagonal] using hX
  have hcard' : Fintype.card b + Fintype.card a ≤ Fintype.card {i // ¬ε i = 1} := by
    simpa [Int.units_ne_iff_eq_neg] using hcard
  obtain ⟨u', hu'⟩ :=
    exists_indefiniteUnitaryGroup_forall_exists_negativeLineRotation_mul_eq_self X' hX' hcard'
  refine ⟨ofIndefiniteUnitaryGroup ε u', fun Y ↦ ?_⟩
  obtain ⟨r, hr, hrot⟩ := hu' (Y.submatrix e.symm id)
  let D' : Matrix ({i // ε i = 1} ⊕ {i // ¬ε i = 1}) ({i // ε i = 1} ⊕ {i // ¬ε i = 1}) ℂ :=
    fromBlocks 0 0 0 (vecMulVec (star r) r)
  have hval (z : unitary ℂ) :
      ((negativeLineRotation (p := {i // ε i = 1}) r hr z).val : Matrix _ _ ℂ) =
        1 + ((z : ℂ) - 1) • D' := by
    rw [val_negativeLineRotation, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    simp
  -- The rotation by `-1` fixes the test matrix, so `D'` kills it.
  have hD' : D' * Y.submatrix e.symm id = 0 := by
    have h := (hrot ⟨-1, by simp [Unitary.mem_iff]⟩).2.2.2
    rw [hval, Matrix.add_mul, Matrix.one_mul, add_eq_left, Matrix.smul_mul, smul_eq_zero] at h
    exact h.resolve_left (by norm_num)
  -- Products with the transported matrices are computed in the sorted coordinates.
  have hsubX (M : Matrix ({i // ε i = 1} ⊕ {i // ¬ε i = 1}) ({i // ε i = 1} ⊕ {i // ¬ε i = 1}) ℂ) :
      M.submatrix e e * X = (M * X').submatrix e id := by
    conv_lhs => rw [show X = X'.submatrix e id by simp [X']]
    exact submatrix_mul_equiv _ _ _ _ _
  refine ⟨D'.submatrix e e, fun i j hij ↦ ?_, ?_, fun η ↦ ?_⟩
  · rcases hij with hi | hj
    · rw [submatrix_apply, he_pos hi]
      rcases e j with _ | _ <;> simp [D']
    · rw [submatrix_apply, he_pos hj]
      rcases e i with _ | _ <;> simp [D']
  · conv_lhs => rw [show Y = (Y.submatrix e.symm id).submatrix e id by simp]
    rw [submatrix_mul_equiv, hD']
    simp
  · let z : unitary ℂ := ⟨η, Circle.coe_mem_unitary η⟩
    obtain ⟨hu, hdet, hfix, -⟩ := hrot z
    let ρ := negativeLineRotation (p := {i // ε i = 1}) r hr z
    refine ⟨ofIndefiniteUnitaryGroup ε ρ, ofIndefiniteUnitaryGroup_mem_maxCompact hu, ?_, ?_, ?_⟩
    · rw [coe_ofIndefiniteUnitaryGroup, hval]
      simp [z, e, submatrix_add, submatrix_smul, submatrix_one_equiv]
    · rw [coe_ofIndefiniteUnitaryGroup, det_submatrix_equiv_self, hdet]
    · rw [coe_ofIndefiniteUnitaryGroup, coe_ofIndefiniteUnitaryGroup, ← Matrix.mul_assoc,
        submatrix_mul_equiv, hsubX, hsubX, Matrix.mul_assoc, hfix]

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
  let G : Subgroup (unitaryGroup ε) :=
    { carrier := {g | (g : GL R ℂ) ∈ maxCompact ε ∧ ((g : GL R ℂ) : Matrix R R ℂ) * Y = Y}
      mul_mem' := fun {g h} hg hh ↦ ⟨(maxCompact ε).mul_mem hg.1 hh.1, by
        simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, hh.2, hg.2]⟩
      one_mem' := ⟨(maxCompact ε).one_mem, by simp⟩
      inv_mem' := fun {g} hg ↦ ⟨(maxCompact ε).inv_mem hg.1, by
        conv_lhs => rw [← hg.2]
        simp only [InvMemClass.coe_inv, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]⟩ }
  refine eq_zero_of_forall_pairWeil_left_apply_eq γ γ' hγ (G := G) (fun g hg ↦ hg.1)
    (fun x ↦ ?_) fun g hg ↦ hl g hg.1 hg.2
  -- The test matrix is the block of negative columns of `x`.
  obtain ⟨D, hsupp, hD, hrot⟩ := hu (x.submatrix id (Subtype.val : {j // ε' j = -1} → C))
  refine ⟨D, hsupp, fun i j hj ↦ ?_, fun η ↦ ?_⟩
  · simpa [Matrix.mul_apply] using congrFun (congrFun hD i) ⟨j, hj⟩
  · obtain ⟨g, hK, hval, hdet, hfix⟩ := hrot η
    exact ⟨g, ⟨hK, hfix⟩, hval, hdet⟩

end TauCeti.Fock
