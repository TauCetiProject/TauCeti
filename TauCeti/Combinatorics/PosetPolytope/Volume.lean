/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Combinatorics.PosetPolytope.Transfer
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.Data.Fintype.Sort
import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sorting cells and the volumes of the order and chain polytopes

For a finite type `ι` with `n` elements, a bijection `e : ι ≃ Fin n` lists `ι` as the word
`e.symm 0, …, e.symm (n - 1)`. Its *sorting cell* `TauCeti.sortingCell e` is the set of
`f : ι → ℝ` with `0 ≤ f (e.symm 0) ≤ ⋯ ≤ f (e.symm (n - 1)) ≤ 1`.

* The `n!` sorting cells cover the unit cube (`TauCeti.iUnion_sortingCell`): every function is
  monotone along some listing of `ι`.
* Two distinct cells meet only where two coordinates agree, a null set
  (`TauCeti.aedisjoint_sortingCell`).
* Relabelling coordinates permutes the cells (`TauCeti.comp_mem_sortingCell_trans_iff`), so they all
  have the same volume, and finite additivity gives `vol (sortingCell e) = 1 / n!`
  (`TauCeti.volume_sortingCell`).

For a finite partial order `P`, the monotone functions `P → ℝ` with values in `[0, 1]` form
Stanley's order polytope. It is the union of the sorting cells of the linear extensions of `P`, the
monotone bijections `P ≃ Fin (card P)` (`TauCeti.iUnion_sortingCell_subtype_monotone`), so its
volume is the number `e(P)` of linear extensions divided by `(card P)!`
(`TauCeti.volume_Icc_inter_setOf_monotone`).

On the sorting cell of any listing `e` of a finite partial order, Stanley's transfer map
(`TauCeti.transfer`) agrees with a linear map of determinant one
(`TauCeti.exists_det_eq_one_eqOn_transfer_sortingCell`); the proof uses the map that subtracts, at
each `x`, the value at the last element below `x` in the listing `e`. So transfer is piecewise
linear and unimodular on the cells covering the unit cube, in particular on those covering the
order polytope. Since transfer is injective and maps the order polytope onto the chain polytope,
the images of the cells overlap only in null sets and the chain polytope has the same volume as
the order polytope (`TauCeti.volume_chainPolytope`).

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, Theorem 3.2 and
  Corollary 4.2.
-/

public section

open MeasureTheory Set
open scoped ENNReal Nat

namespace TauCeti

variable {ι : Type*} {n : ℕ}

/-- The *sorting cell* of a listing `e : ι ≃ Fin n` of `ι`: the functions `f : ι → ℝ` with
`0 ≤ f (e.symm 0) ≤ ⋯ ≤ f (e.symm (n - 1)) ≤ 1`, that is, with values in `[0, 1]` and
monotone along the word `e.symm`. -/
def sortingCell (e : ι ≃ Fin n) : Set (ι → ℝ) :=
  Icc 0 1 ∩ {f | Monotone (f ∘ e.symm)}

@[simp]
theorem mem_sortingCell {e : ι ≃ Fin n} {f : ι → ℝ} :
    f ∈ sortingCell e ↔ f ∈ Icc 0 1 ∧ Monotone (f ∘ e.symm) :=
  Iff.rfl

theorem sortingCell_subset_Icc (e : ι ≃ Fin n) : sortingCell e ⊆ Icc 0 1 :=
  inter_subset_left

/-- On a sorting cell, the last element of a nonempty set in the listing attains the
supremum of zero and the values on that set. -/
theorem sSup_insert_zero_image_eq_of_mem_sortingCell {e : ι ≃ Fin n} {f : ι → ℝ}
    (hf : f ∈ sortingCell e) {s : Set ι} {y : ι} (hy : y ∈ s) (hmax : ∀ z ∈ s, e z ≤ e y) :
    sSup (insert 0 (f '' s)) = f y := by
  refine IsGreatest.csSup_eq ⟨mem_insert_of_mem _ ⟨y, hy, rfl⟩, ?_⟩
  rintro _ (rfl | ⟨z, hz, rfl⟩)
  · exact hf.1.1 y
  · simpa using hf.2 (hmax z hz)

/-- Relabelling the coordinates along `σ : κ ≃ ι` carries the sorting cell of `e` to the sorting
cell of `σ.trans e`. -/
theorem comp_mem_sortingCell_trans_iff {κ : Type*} (σ : κ ≃ ι) (e : ι ≃ Fin n) {f : ι → ℝ} :
    f ∘ σ ∈ sortingCell (σ.trans e) ↔ f ∈ sortingCell e := by
  have hcomp : f ∘ σ ∘ (σ.trans e).symm = f ∘ e.symm := by
    ext i
    simp
  simp only [mem_sortingCell, mem_Icc, Pi.le_def, Function.comp_assoc, hcomp, Pi.zero_apply,
    Pi.one_apply, Function.comp_apply, σ.forall_congr_left, Equiv.apply_symm_apply]

/-- A sorting cell is compact: it is a closed subset of the unit cube. -/
theorem isCompact_sortingCell (e : ι ≃ Fin n) : IsCompact (sortingCell e) :=
  isCompact_Icc.inter_right
    (isClosed_monotone.preimage (f := fun f : ι → ℝ ↦ f ∘ e.symm) (by fun_prop))

theorem measurableSet_sortingCell (e : ι ≃ Fin n) :
    MeasurableSet (sortingCell e) := by
  have : Finite ι := .of_equiv _ e.symm
  exact (isCompact_sortingCell e).isClosed.measurableSet

/-- **The sorting cells cover the unit cube**: every function on `ι` with values in `[0, 1]` is
monotone along some listing of `ι`. -/
theorem iUnion_sortingCell [Fintype ι] :
    ⋃ e : ι ≃ Fin (Fintype.card ι), sortingCell e = Icc 0 1 := by
  refine Subset.antisymm (iUnion_subset sortingCell_subset_Icc) fun f hf ↦ ?_
  obtain ⟨e, he⟩ := Fintype.exists_equiv_fin_monotone_comp_symm f
  exact mem_iUnion.2 ⟨e, hf, he⟩

/-- **Distinct sorting cells overlap in a null set**: a function in two distinct sorting cells
takes some value twice, and the coordinate-equality hyperplanes are null. -/
theorem aedisjoint_sortingCell [Fintype ι] {e e' : ι ≃ Fin n} (h : e ≠ e') :
    AEDisjoint volume (sortingCell e) (sortingCell e') := by
  have hae : ∀ᵐ f : ι → ℝ, Function.Injective f := by
    rw [volume_pi]
    exact Probability.ae_injective_pi fun _ ↦ volume
  refine measure_mono_null ?_ (ae_iff.1 hae)
  intro f hf hinj
  apply h
  -- An injective function in both cells is strictly monotone along both listings, so the two
  -- listings are both the sorting permutation of `f ∘ e.symm`.
  have hg : Function.Injective (f ∘ e.symm) := hinj.comp e.symm.injective
  have h1 : Tuple.sort (f ∘ e.symm) = 1 :=
    (Tuple.strictMono_comp_perm_iff_sort_eq hg 1).1 <| by
      rw [Equiv.Perm.coe_one, Function.comp_id]
      exact hf.1.2.strictMono_of_injective hg
  have h2 : Tuple.sort (f ∘ e.symm) = e'.symm.trans e := by
    refine (Tuple.strictMono_comp_perm_iff_sort_eq hg _).1 ?_
    simpa [Function.comp_def] using
      hf.2.2.strictMono_of_injective (hinj.comp e'.symm.injective)
  refine Equiv.ext fun x ↦ ?_
  simpa using (congrArg (· (e' x)) (h1.symm.trans h2)).symm

/-- All sorting cells of `ι` have the same volume, since relabelling the coordinates preserves
volume. -/
private theorem volume_sortingCell_eq [Fintype ι] (e e' : ι ≃ Fin n) :
    volume (sortingCell e) = volume (sortingCell e') := by
  set σ : ι ≃ ι := e.trans e'.symm
  have hσ : MeasurePreserving (fun f : ι → ℝ ↦ f ∘ σ) volume volume := by
    rw [← MeasurableEquiv.coe_arrowCongr'_symm_refl σ]
    exact volume_preserving_arrowCongr' σ.symm (.refl ℝ) (.id volume)
  have hσe : σ.trans e' = e := by
    ext x
    simp [σ]
  have hpre : (fun f : ι → ℝ ↦ f ∘ σ) ⁻¹' sortingCell e = sortingCell e' := by
    ext f
    simpa [hσe] using comp_mem_sortingCell_trans_iff σ e' (f := f)
  rw [← hpre, hσ.measure_preimage (measurableSet_sortingCell e).nullMeasurableSet]

/-- Finitely many distinct sorting cells overlap only in null sets and have equal volumes, so the
volume of their union is their number times the volume of any one sorting cell. -/
private theorem volume_iUnion_sortingCell_eq_card_mul [Fintype ι] {S : Type*} [Fintype S]
    {e : S → ι ≃ Fin n} (he : Function.Injective e) (e₀ : ι ≃ Fin n) :
    volume (⋃ s, sortingCell (e s)) = Fintype.card S * volume (sortingCell e₀) := by
  rw [measure_iUnion₀ (fun _ _ h ↦ aedisjoint_sortingCell (he.ne h))
    (fun s ↦ (measurableSet_sortingCell _).nullMeasurableSet), tsum_fintype]
  simp [volume_sortingCell_eq _ e₀]

/-- **The volume of a sorting cell is `1 / n!`**: the `n!` cells of the listings of `ι` have equal
volumes, overlap in null sets and cover the unit cube of volume one. -/
theorem volume_sortingCell [Fintype ι] (e : ι ≃ Fin n) :
    volume (sortingCell e) = (n ! : ℝ≥0∞)⁻¹ := by
  classical
  obtain rfl : Fintype.card ι = n := by simpa using Fintype.card_congr e
  have hcube : volume (Icc (0 : ι → ℝ) 1) = 1 := by simp [Real.volume_Icc_pi]
  rw [← iUnion_sortingCell,
    volume_iUnion_sortingCell_eq_card_mul (e := fun e' ↦ e') (fun _ _ ↦ id) e,
    Fintype.card_equiv (Fintype.equivFin ι)] at hcube
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

/-- **Transfer is linear and unimodular on a sorting cell.** On the sorting cell of any listing
`e` of a finite partial order `P`, Stanley's transfer map agrees with a linear map of determinant
one. -/
theorem exists_det_eq_one_eqOn_transfer_sortingCell {P : Type*} [PartialOrder P] (e : P ≃ Fin n) :
    ∃ L : (P → ℝ) →ₗ[ℝ] P → ℝ, LinearMap.det L = 1 ∧ EqOn transfer L (sortingCell e) := by
  classical
  -- The map subtracts, at each `x`, the value at the last element below `x` in the listing `e`,
  -- and nothing at a minimal element; its matrix is unitriangular in the order of any linear
  -- extension of `P`.
  let : Fintype P := .ofEquiv _ e.symm
  -- A linear extension `e₀` of `P`, in whose order the matrix will be triangular.
  obtain ⟨e₀, he₀, -⟩ :=
    (monotone_const (c := (0 : ℕ)) (α := P)).exists_monotone_equiv_fin_monotone_comp_symm
  have hse : StrictMono e₀ := he₀.strictMono_of_injective e₀.injective
  -- `q x` is the last element below `x` in the listing `e`, if there is one.
  have hq (x : P) : ∃ q : Option P, (∀ y ∈ q, y < x ∧ ∀ z < x, e z ≤ e y) ∧
      (q = none → ∀ z, ¬z < x) := by
    by_cases h : ∃ z, z < x
    · obtain ⟨y, hy, hmax⟩ := (Finset.univ.filter (· < x)).exists_max_image e
        (by simpa [Finset.Nonempty] using h)
      refine ⟨some y, ?_, by simp⟩
      simp only [Option.mem_def, Option.some.injEq, forall_eq']
      exact ⟨(Finset.mem_filter.1 hy).2, fun z hz ↦ hmax z (by simpa using hz)⟩
    · exact ⟨none, by simp, fun _ ↦ by simpa using h⟩
  choose q hq hq_none using hq
  let N : Matrix P P ℝ := .of fun x y ↦ if q x = some y then 1 else 0
  refine ⟨(1 - N).mulVecLin, ?_, fun f hf ↦ funext fun x ↦ ?_⟩
  · -- Listed in the order of `e₀`, the matrix `1 - N` is lower unitriangular.
    rw [Matrix.det_mulVecLin]
    refine (Matrix.blockUnitriangular_iff_forall_le (b := OrderDual.toDual ∘ e₀)).2
      (fun i j hij ↦ ?_) |>.det_eq_one
    have : q i ≠ some j := fun h ↦ (hse (hq _ _ h).1).not_ge (by simpa using hij)
    simp [N, Matrix.sub_apply, this]
  · rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, transfer_apply,
      Matrix.mulVec, dotProduct]
    congr 1
    rcases hqx : q x with _ | y
    · simp [N, hqx, hq_none x hqx]
    -- On the cell, `f` is monotone along `e`, so its largest value below `x` is at `q x`.
    obtain ⟨hyx, hmax⟩ := hq x y hqx
    have hsum : ∑ z, N x z * f z = f y := by simp [N, hqx]
    rw [hsum]
    exact sSup_insert_zero_image_eq_of_mem_sortingCell hf hyx hmax

section PartialOrder

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- **The order polytope is the union of the sorting cells of the linear extensions.** A function
`f : P → ℝ` with values in `[0, 1]` is monotone exactly when it lies in the sorting cell of some
monotone bijection `e : P ≃ Fin (card P)`. -/
theorem iUnion_sortingCell_subtype_monotone :
    ⋃ e : {e : P ≃ Fin (Fintype.card P) // Monotone e},
        sortingCell (e : P ≃ Fin (Fintype.card P)) = Icc 0 1 ∩ {f | Monotone f} := by
  refine Subset.antisymm (iUnion_subset fun e f hf ↦ ⟨hf.1, fun x y hxy ↦ ?_⟩) fun f hf ↦ ?_
  · simpa using hf.2 (e.property hxy)
  · obtain ⟨e, he, hfe⟩ := hf.2.exists_monotone_equiv_fin_monotone_comp_symm
    exact mem_iUnion.2 ⟨⟨e, he⟩, hf.1, hfe⟩

/-- The transfer images of the sorting cells of the linear extensions cover the chain polytope. -/
theorem iUnion_image_transfer_sortingCell_subtype_monotone :
    ⋃ e : {e : P ≃ Fin (Fintype.card P) // Monotone e}, transfer '' sortingCell e.val =
      chainPolytope P := by
  rw [← image_iUnion, iUnion_sortingCell_subtype_monotone,
    ← orderPolytope_eq_Icc_inter_setOf_monotone, image_transfer_orderPolytope]

/-- **The volume of the order polytope**: the monotone functions `P → ℝ` with values in `[0, 1]`
have volume `e(P) / n!`, where `e(P)` is the number of linear extensions of `P`, the monotone
bijections `P ≃ Fin n`, and `n` is the cardinality of `P`. -/
theorem volume_Icc_inter_setOf_monotone :
    volume (Icc (0 : P → ℝ) 1 ∩ {f | Monotone f}) =
      ENNReal.ofReal ((Nat.card {e : P ≃ Fin (Fintype.card P) // Monotone e} : ℝ) /
        (Fintype.card P)!) := by
  classical
  rw [← iUnion_sortingCell_subtype_monotone,
    volume_iUnion_sortingCell_eq_card_mul Subtype.coe_injective (Fintype.equivFin P),
    volume_sortingCell, ENNReal.ofReal_div_of_pos (by positivity)]
  simp [div_eq_mul_inv, Nat.card_eq_fintype_card]

/-- **The volume of the chain polytope** equals the volume `e(P) / n!` of the order polytope
(`TauCeti.volume_Icc_inter_setOf_monotone`). -/
theorem volume_chainPolytope : volume (chainPolytope P) = volume (orderPolytope P) := by
  classical
  choose L hdet hL using fun e : {e : P ≃ Fin (Fintype.card P) // Monotone e} ↦
    exists_det_eq_one_eqOn_transfer_sortingCell e.val
  have hvol (e) (s : Set (P → ℝ)) : volume (L e '' s) = volume s := by
    rw [Measure.addHaar_image_linearMap, hdet, abs_one, ENNReal.ofReal_one, one_mul]
  -- Transfer maps the cell of each linear extension `e` linearly onto a piece of the chain
  -- polytope; the pieces overlap only in the images of the null overlaps of the cells.
  have hunion : chainPolytope P = ⋃ e, L e '' sortingCell e.val := by
    rw [← iUnion_image_transfer_sortingCell_subtype_monotone]
    exact iUnion_congr fun e ↦ image_congr (hL e)
  have hdisj : Pairwise fun e e' : {e : P ≃ Fin (Fintype.card P) // Monotone e} ↦
      AEDisjoint volume (sortingCell e.val) (sortingCell e'.val) :=
    fun _ _ h ↦ aedisjoint_sortingCell (Subtype.coe_injective.ne h)
  rw [hunion, orderPolytope_eq_Icc_inter_setOf_monotone, ← iUnion_sortingCell_subtype_monotone,
    measure_iUnion₀ _ fun e ↦ ((isCompact_sortingCell _).image
      (L e).continuous_of_finiteDimensional).isClosed.measurableSet.nullMeasurableSet,
    measure_iUnion₀ hdisj fun e ↦ (measurableSet_sortingCell _).nullMeasurableSet]
  · simp_rw [hvol]
  · intro e e' h
    refine measure_mono_null (t := L e '' (sortingCell e.val ∩ sortingCell e'.val)) ?_
      ((hvol e _).trans (hdisj h))
    rintro _ ⟨⟨f, hf, rfl⟩, f', hf', hff'⟩
    obtain rfl : f' = f := transfer_injective (by rw [hL e' hf', hL e hf, hff'])
    exact ⟨f', ⟨hf, hf'⟩, rfl⟩

end PartialOrder

end TauCeti
