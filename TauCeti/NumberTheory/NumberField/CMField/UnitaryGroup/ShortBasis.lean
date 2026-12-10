/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SuccessiveMinima

/-!
# Short field bases of definite Hermitian lattices

A full lattice `L` in a definite Hermitian space over a CM field `E` of Hermitian rank `k`
contains a basis of the ambient space over `E` whose vectors have squared trace length at most
`[E : ℚ] * k² * (|disc E|² * [Lᵛ : L ∩ Lᵛ]) ^ (1 / [E : ℚ])`. The bound depends only on the
field, the rank, and the dual index, not on the lattice itself. This lets an argument replace
`L` by finitely many lattice vectors of bounded length: for instance, counting classes of
Hermitian lattices of fixed rank and dual index reduces to counting bounded Gram matrices of
such bases.

The lattice `Λ_V` of a space of signs `(1, …, 1)` contains its Hermitian dual, so the dual index is
`1` and the bound depends only on the field and the rank
(`TauCeti.FramedHermitianSpace.exists_basis_mem_lattice_norm_traceCoords_sq_le`).

For a space of any signs, the vectors of `Λ_V` of bounded length have integral pairings bounded at
every infinite place, so bases of bounded length have finitely many Gram matrices
(`TauCeti.FramedHermitianSpace.exists_finite_forall_gram_mem`).

## Proof outline

Euclidean transference bounds vectors spanning the trace-coordinate space. Their rational
preimages contain a basis over the CM field, with no additional length loss.

The short-basis argument is used in `New.Space.exists_short_basis_stdSpace` in
`grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
-/

public section

open Matrix Module NumberField

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- A full lattice `L` in a Hermitian space with a frame of any signs contains a basis over the CM
field with each squared trace length at most `B`, for any bound `B` on the squares of all
successive minima of the trace-coordinate lattice of `L`. The vectors need not form a basis over
the ring of integers. -/
theorem exists_basis_traceCoords_sq_le_of_minima {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) (L : Submodule (𝓞 E) (ι → E))
    [(L.restrictScalars ℤ).IsFullLattice ℚ] {B : ℝ}
    (hB : ∀ i, ZLattice.successiveMin ((L.restrictScalars ℤ).map (V.traceCoords.restrictScalars ℤ))
      (ConvexBody.closedUnitBall _) i ^ 2 ≤ B) :
    ∃ b : Basis ι E (ι → E), ∀ i, b i ∈ L ∧ ‖V.traceCoords (b i)‖ ^ 2 ≤ B := by
  classical
  let A := (L.restrictScalars ℤ).map (V.traceCoords.restrictScalars ℤ)
  obtain ⟨a, ha, hag, -, -⟩ := ZLattice.exists_basis_gauge_eq_successiveMin A
    (ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall)
  choose x hx hxa using fun i ↦ Submodule.mem_map.mp (ha i)
  have heq : V.traceCoords ∘ x = ⇑a := funext hxa
  have hli : LinearIndependent ℚ x := LinearIndependent.of_comp V.traceCoords
    (heq ▸ a.linearIndependent.restrict_scalars' ℚ)
  have hQ : Submodule.span ℚ (Set.range x) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by
      simp [V.finrank_euclideanSpace_eq_finrank_mul_card, Module.finrank_pi_fintype, mul_comm])
  have hE : Submodule.span E (Set.range x) = ⊤ :=
    Submodule.span_eq_top_of_span_eq_top ℚ E _ hQ
  let b := Basis.ofSpan hE.ge
  let e := b.indexEquiv (Pi.basisFun E ι)
  refine ⟨b.reindex e, fun i ↦ ?_⟩
  obtain ⟨j, hj⟩ := Basis.ofSpan_subset hE.ge (Set.mem_range_self (e.symm i))
  rw [Basis.reindex_apply, ← hj]
  refine ⟨hx j, ?_⟩
  rw [← Function.comp_apply (f := V.traceCoords) (g := x), heq]
  have hj' := hag j
  rw [ConvexBody.coe_closedUnitBall, gauge_closedBall zero_le_one, div_one] at hj'
  exact hj' ▸ hB j

/-- A full lattice in a definite Hermitian space contains a basis over the CM field with each
squared trace length at most `[E : ℚ] * k² * (|disc E|² * q) ^ (1 / [E : ℚ])`, where `k` is the
Hermitian rank and `q = [Lᵛ : L ∩ Lᵛ]`. The vectors need not form a basis over the ring of integers.
-/
theorem exists_basis_traceCoords_sq_le_discr_relIndex
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (L : Submodule (𝓞 E) (ι → E))
    [(L.restrictScalars ℤ).IsFullLattice ℚ] :
    ∃ b : Basis ι E (ι → E), ∀ i, b i ∈ L ∧ ‖V.traceCoords (b i)‖ ^ 2 ≤
      (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 *
        ((discr E).natAbs ^ 2 * L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup : ℝ) ^
          ((finrank ℚ E : ℝ)⁻¹) :=
  V.exists_basis_traceCoords_sq_le_of_minima L (V.successiveMin_traceCoords_sq_le_discr_relIndex L)

/-- **Short bases of definite lattices.** For a space of signs `(1, …, 1)`, `Λ_V` contains a basis
of `E^n` whose vectors have squared trace length at most `[E : ℚ] · k² · (|disc E|²)^(1/[E : ℚ])`,
`k` the rank. -/
theorem exists_basis_mem_lattice_norm_traceCoords_sq_le
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    ∃ b : Basis ι E (ι → E), ∀ i, b i ∈ V.lattice ∧ ‖V.traceCoords (b i)‖ ^ 2 ≤
      (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 *
        (((discr E).natAbs : ℝ) ^ 2) ^ ((finrank ℚ E : ℝ)⁻¹) := by
  -- `Λ_V` contains its hermitian dual, so the dual index is `1`.
  have h := V.exists_basis_traceCoords_sq_le_discr_relIndex V.lattice
  rwa [AddSubgroup.relIndex_eq_one.mpr (Submodule.toAddSubgroup_mono V.gramDual_lattice_le),
    Nat.cast_one, mul_one] at h

/-- The explicit short-basis bound of `exists_basis_traceCoords_sq_le_discr_relIndex`,
named for reference: `[E : ℚ] * k² * (|disc E|² * [Lᵛ : L ∩ Lᵛ]) ^ (1 / [E : ℚ])`. -/
noncomputable def shortBound (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (L : Submodule (𝓞 E) (ι → E)) : ℝ :=
  (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 *
    ((discr E).natAbs ^ 2 * L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup : ℝ) ^
      ((finrank ℚ E : ℝ)⁻¹)

/-- The defining equation of `shortBound`. -/
theorem shortBound_def (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (L : Submodule (𝓞 E) (ι → E)) :
    V.shortBound L = (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 *
      ((discr E).natAbs ^ 2 * L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup : ℝ) ^
        ((finrank ℚ E : ℝ)⁻¹) := by
  simp only [shortBound]

theorem shortBound_nonneg (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (L : Submodule (𝓞 E) (ι → E)) : 0 ≤ V.shortBound L := by
  have hq : (0 : ℝ) ≤ (discr E).natAbs ^ 2 *
      L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    (Real.rpow_nonneg hq _)

theorem shortBound_pos_of_nonempty (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (L : Submodule (𝓞 E) (ι → E)) [Nonempty ι]
    [(L.restrictScalars ℤ).IsFullLattice ℚ] : 0 < V.shortBound L := by
  have hq : (0 : ℝ) < (discr E).natAbs ^ 2 *
      L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup :=
    V.discr_sq_mul_relIndex_gramDual_pos L
  have hd : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.mpr finrank_pos
  have hk : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  exact mul_pos (mul_pos hd hk) (Real.rpow_pos_of_pos hq _)

/-- **Short lattice vectors have finitely many Gram matrices.** For every `r` there is a finite set
`S` of matrices over `E` that contains `Y* J Y` whenever the columns of `Y` lie in the lattice `Λ_W`
of a space `W` of signs `s` and have length at most `r`, `J` being the matrix of `W`. -/
theorem exists_finite_forall_gram_mem {s : ι → ℤˣ} (r : ℝ) :
    ∃ S : Set (Matrix ι ι E), S.Finite ∧ ∀ (W : FramedHermitianSpace E s) (Y : Matrix ι ι E),
      (∀ j, Y.col j ∈ W.lattice ∧ W.vectorLength (Y.col j) ≤ r) → Yᴴ * W.gram * Y ∈ S := by
  refine ⟨Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦
      {x : E | IsIntegral ℤ x ∧ ∀ φ : E →+* ℂ, ‖φ x‖ ≤ r * r},
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Embeddings.finite_of_norm_le E ℂ (r * r),
    fun W Y hY i _ j _ ↦ ⟨?_, fun φ ↦ ?_⟩⟩
  · rw [conjTranspose_mul_mul_apply]
    exact W.isIntegral_star_dotProduct_gram_mulVec (hY j).1 (hY i).1
  · rw [conjTranspose_mul_mul_apply, ← InfinitePlace.apply]
    calc _ ≤ ‖W.archCoordsAt _ (Y.col i)‖ * ‖W.archCoordsAt _ (Y.col j)‖ :=
          W.infinitePlace_gram_le _ _ _
      _ ≤ W.vectorLength (Y.col i) * W.vectorLength (Y.col j) :=
        mul_le_mul (W.norm_archCoordsAt_le_vectorLength _ _)
          (W.norm_archCoordsAt_le_vectorLength _ _) (norm_nonneg _) (W.vectorLength_nonneg _)
      _ ≤ r * r := mul_le_mul (hY i).2 (hY j).2 (W.vectorLength_nonneg _)
        ((W.vectorLength_nonneg _).trans (hY i).2)

end TauCeti.FramedHermitianSpace
