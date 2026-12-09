/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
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

When `L` contains its Hermitian dual the index is `1` and the bound is `[E : ℚ] * k² * rd(E)²`.
This applies to the frame lattice `Λ_V`
(`TauCeti.FramedHermitianSpace.exists_basis_mem_lattice_norm_traceCoords_sq_le`) and to the
Hermitian dual `Lᵛ` of an integral full lattice `L`, which is itself a full lattice containing
its own dual (`TauCeti.FramedHermitianSpace.exists_basis_mem_gramDual_traceCoords_sq_le_rootDiscr`).

## Proof outline

Euclidean transference bounds vectors spanning the trace-coordinate space. Their rational
preimages contain a basis over the CM field, with no additional length loss. In degree two
and Hermitian rank one, only a single nonzero vector is needed; Minkowski's first theorem
on the lattice and its Euclidean dual supplies the bound in this case.

The short-basis argument is used in `New.Space.exists_short_basis_stdSpace` in
`grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
-/

public section

open MeasureTheory Module NumberField NumberField.IsCMField

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- A full lattice `L` in a definite Hermitian space contains a basis over the CM field with each
squared trace length at most `B`, for any bound `B` on the squares of all successive minima of the
trace-coordinate lattice of `L`. The vectors need not form a basis over the ring of integers. -/
theorem exists_basis_traceCoords_sq_le_of_minima
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (L : Submodule (𝓞 E) (ι → E))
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

private theorem exists_basis_traceCoords_sq_le_of_degree_rank_one
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (L : Submodule (𝓞 E) (ι → E))
    [(L.restrictScalars ℤ).IsFullLattice ℚ] (hd : finrank ℚ E = 2) (hk : Fintype.card ι = 1) :
    ∃ b : Basis ι E (ι → E), ∀ i, b i ∈ L ∧ ‖V.traceCoords (b i)‖ ^ 2 ≤
      2 * ((discr E).natAbs ^ 2 * L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup : ℝ) ^
        ((finrank ℚ E : ℝ)⁻¹) := by
  classical
  let W := EuclideanSpace ℂ (ι × InfinitePlace E)
  let A := (L.restrictScalars ℤ).map (V.traceCoords.restrictScalars ℤ)
  let K := ConvexBody.closedUnitBall W
  have hn : finrank ℝ W = 2 := by rw [V.finrank_euclideanSpace_eq_finrank_mul_card, hd, hk, mul_one]
  let i : Fin (finrank ℝ W) := ⟨0, by omega⟩
  let q : ℝ := (discr E).natAbs ^ 2 * L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup
  have hq : 0 < q := V.discr_sq_mul_relIndex_gramDual_pos L
  let r := q ^ ((finrank ℚ E : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hq _
  -- Every nonzero vector of the Euclidean dual of `A` has squared length at least `2 / r`.
  have hdual : √(2 * r⁻¹) ≤ ZLattice.successiveMin (ZLattice.dual A) K i :=
    ZLattice.le_firstMinimum_of_forall_le_norm _ i.isLt fun u hu hu₀ ↦
      (Real.sqrt_le_left (norm_nonneg u)).mpr (by
        have h := V.finrank_mul_discr_sq_mul_relIndex_rpow_neg_inv_le_norm_sq_of_mem_dual L
          (Submodule.IsFullLattice.span_eq_top (M := L.restrictScalars ℤ)) hu₀ hu
        simpa only [r, ← Real.rpow_neg hq.le, q, hd, Nat.cast_ofNat] using h)
  -- Minkowski's first theorem for the dual lattice, of covolume `(covolume A)⁻¹`, turns this
  -- lower bound into `covolume A ≤ r`.
  have h := (pow_le_pow_left₀ (Real.sqrt_nonneg _) hdual 2).trans
    (ZLattice.successiveMin_sq_le_two_mul_covolume_of_finrank_eq_two (ZLattice.dual A) hn)
  rw [Real.sq_sqrt (by positivity), ZLattice.covolume_dual] at h
  have hc := (inv_le_inv₀ hr (ZLattice.covolume_pos A volume)).mp
    (le_of_mul_le_mul_left h (by norm_num))
  -- A vector `x ∈ L` realizing the first minimum of `A` is nonzero and has squared trace length
  -- at most `2 * covolume A ≤ 2 * r`; it spans `ι → E` since `ι` has one element.
  obtain ⟨a, ha, hag, -, -⟩ := ZLattice.exists_basis_gauge_eq_successiveMin A
    (ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall)
  obtain ⟨x, hx, hxa⟩ := Submodule.mem_map.mp (ha i)
  have hxa' : V.traceCoords x = a i := hxa
  have hnorm : ‖V.traceCoords x‖ = ZLattice.successiveMin A K i := by
    simpa only [← hxa', ConvexBody.coe_closedUnitBall, gauge_closedBall zero_le_one, div_one]
      using hag i
  have hx₀ : x ≠ 0 := fun h ↦ a.ne_zero i (by rw [← hxa', h, map_zero])
  let : Unique ι := (Fintype.equivFinOfCardEq hk : ι ≃ Fin 1).unique
  refine ⟨FiniteDimensional.basisSingleton ι ((Module.finrank_fintype_fun_eq_card E).trans hk)
    x hx₀, fun j ↦ ?_⟩
  rw [FiniteDimensional.basisSingleton_apply]
  exact ⟨hx, hnorm.symm ▸
    (ZLattice.successiveMin_sq_le_two_mul_covolume_of_finrank_eq_two A hn).trans (by gcongr)⟩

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
          ((finrank ℚ E : ℝ)⁻¹) := by
  by_cases h : 3 ≤ finrank ℚ E * Fintype.card ι
  · exact V.exists_basis_traceCoords_sq_le_of_minima L
      (V.successiveMin_traceCoords_sq_le_discr_relIndex L h)
  have hd : 2 ≤ finrank ℚ E := by
    have hp : 0 < finrank ℚ E := finrank_pos
    rw [IsTotallyComplex.finrank E] at hp ⊢
    omega
  by_cases hk : Fintype.card ι = 0
  · have := Fintype.card_eq_zero_iff.mp hk
    exact ⟨Pi.basisFun E ι, isEmptyElim⟩
  have hk' : Fintype.card ι = 1 := by
    have := Nat.mul_le_mul_right (Fintype.card ι) hd
    omega
  have hd' : finrank ℚ E = 2 := by rw [hk', mul_one] at h; omega
  simpa only [hd', hk', Nat.cast_ofNat, Nat.cast_one, one_pow, mul_one] using
    V.exists_basis_traceCoords_sq_le_of_degree_rank_one L hd' hk'

/-- If the Hermitian dual `Lᵛ` of a full lattice `L` in a definite Hermitian space lies in `L`, then
`L` contains a basis over the CM field with each squared trace length at most
`[E : ℚ] * k² * rd(E)²`, where `k` is the Hermitian rank: the dual index `[Lᵛ : L ∩ Lᵛ]` is `1`. -/
theorem exists_basis_traceCoords_sq_le_rootDiscr_of_gramDual_le
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (L : Submodule (𝓞 E) (ι → E))
    [(L.restrictScalars ℤ).IsFullLattice ℚ] (hdual : V.gramDual L ≤ L) :
    ∃ b : Basis ι E (ι → E), ∀ i, b i ∈ L ∧ ‖V.traceCoords (b i)‖ ^ 2 ≤
      (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 * rootDiscr E ^ 2 := by
  simpa only [V.discr_sq_mul_relIndex_gramDual_rpow_eq_rootDiscr_sq L hdual] using
    V.exists_basis_traceCoords_sq_le_discr_relIndex L

/-- **Short vectors of the dual of an integral lattice.** In a Hermitian space over a CM field
`E` with a definite adelic frame, let `L` be a full lattice with `L ⊆ Lᵛ`. Its Hermitian dual
`Lᵛ` contains a basis over `E` with each squared trace length at most `[E : ℚ] * k² * rd(E)²`,
where `k` is the Hermitian rank. The dual `Lᵛ` is a full lattice containing `Lᵛᵛ`. -/
theorem exists_basis_mem_gramDual_traceCoords_sq_le_rootDiscr
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (L : Submodule (𝓞 E) (ι → E))
    [(L.restrictScalars ℤ).IsFullLattice ℚ] (hint : L ≤ V.gramDual L) :
    ∃ b : Basis ι E (ι → E), ∀ i, b i ∈ V.gramDual L ∧ ‖V.traceCoords (b i)‖ ^ 2 ≤
      (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 * rootDiscr E ^ 2 := by
  have := V.isFullLattice_gramDual L
  apply V.exists_basis_traceCoords_sq_le_rootDiscr_of_gramDual_le
  simpa only [gramDual_def] using V.gramForm.dualSubmodule_anti complexConj_algebraMap_mem_one hint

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

end TauCeti.FramedHermitianSpace
