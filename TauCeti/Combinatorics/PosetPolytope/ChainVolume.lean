/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.PosetPolytope.Transfer
public import TauCeti.Combinatorics.PosetPolytope.Volume
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Topology.Order.Lattice
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.Shear

/-!
# The volume of the chain polytope

Stanley's transfer map `TauCeti.transfer` subtracts from the value `f x` a function of the values
of `f` strictly below `x`. For finite `P` it is therefore a triangular shear of `ℝ^P`:

* it is continuous (`TauCeti.continuous_transfer`), and so is its inverse for a finite partial
  order (`TauCeti.continuous_inverseTransfer`);
* on the nonnegative functions that are monotone along a fixed listing of `P`, in particular on
  each sorting cell of the unit cube, it is multiplication by an integer matrix of determinant one
  (`TauCeti.exists_det_eq_one_forall_transfer_eq_mulVec`);
* it preserves Lebesgue measure on all of `ℝ^P` (`TauCeti.measurePreserving_transfer`).

The transfer map takes the order polytope onto the chain polytope, so the two polytopes have the
same volume (`TauCeti.volume_chainPolytope`), which `TauCeti.volume_orderPolytope` evaluates as
`e(P) / n!`, with `n` the cardinality of `P` and `e(P)` its number of linear extensions.

The chain polytope depends only on which pairs of elements are comparable
(`TauCeti.comp_mem_chainPolytope_iff`). Hence so does the number of linear extensions: it agrees
for two finite partial orders with the same comparability graph
(`TauCeti.card_linearExtension_eq_of_symmGen_iff`).

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, Theorem 3.2 and
  Section 4.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace TauCeti

variable {P : Type*}

/-! ### Continuity of the transfer map and its inverse -/

/-- The maximum of `0` and finitely many continuous real functions is continuous. -/
private theorem continuous_sSup_insert_zero_image {X : Type*} [TopologicalSpace X]
    {F : X → P → ℝ} {s : Set P} (hs : s.Finite) (hF : ∀ y ∈ s, Continuous fun a ↦ F a y) :
    Continuous fun a ↦ sSup (insert 0 (F a '' s)) := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using continuous_const
  | @insert y s _ hs ih =>
  have h (a : X) : sSup (insert 0 (F a '' insert y s)) = F a y ⊔ sSup (insert 0 (F a '' s)) := by
    rw [image_insert_eq, insert_comm,
      csSup_insert ((hs.image _).insert 0).bddAbove (insert_nonempty 0 _)]
  simp_rw [h]
  exact (hF y (mem_insert y s)).sup (ih fun z hz ↦ hF z (mem_insert_of_mem y hz))

/-- The transfer map of a finite type is continuous. -/
@[fun_prop]
theorem continuous_transfer [Finite P] [LT P] : Continuous (transfer : (P → ℝ) → P → ℝ) :=
  continuous_pi fun x ↦ by
    simp_rw [transfer_apply]
    exact (continuous_apply x).sub
      (continuous_sSup_insert_zero_image (toFinite _) fun y _ ↦ continuous_apply y)

/-- The inverse transfer map of a finite partial order is continuous. -/
@[fun_prop]
theorem continuous_inverseTransfer [Finite P] [PartialOrder P] :
    Continuous (inverseTransfer : (P → ℝ) → P → ℝ) :=
  continuous_pi fun x ↦ by
    induction x using WellFoundedLT.induction with
    | _ x ih =>
    simp_rw [inverseTransfer_eq_add _ x]
    exact (continuous_apply x).add (continuous_sSup_insert_zero_image (toFinite _) ih)

/-! ### Linearity on cells and invariance of volume -/

/-- **The transfer map is unimodular on cells.** For every listing `e : P ≃ Fin n` there is an
integer matrix of determinant one that computes the transfer map at every nonnegative function
that is monotone along the listing, and so on the whole sorting cell `TauCeti.sortingCell e`. The
listing need not be a linear extension of `P`. -/
theorem exists_det_eq_one_forall_transfer_eq_mulVec [Fintype P] [DecidableEq P] [LT P]
    [WellFoundedLT P] {n : ℕ} (e : P ≃ Fin n) :
    ∃ A : Matrix P P ℤ, A.det = 1 ∧ ∀ f : P → ℝ, 0 ≤ f → Monotone (f ∘ e.symm) →
      transfer f = A.map (Int.cast : ℤ → ℝ) *ᵥ f := by
  -- If there is an element below `x`, let `p x` be the one listed last; otherwise `p x` is `x`.
  have hp (x : P) : ∃ y, (∃ z, z < x) → y < x ∧ ∀ z < x, e z ≤ e y := by
    by_cases hx : ∃ z, z < x
    · obtain ⟨y, hy, hmax⟩ := (toFinite {z | z < x}).exists_maximalFor e _ hx
      exact ⟨y, fun _ ↦ ⟨hy, fun z hz ↦ (le_total (e z) (e y)).elim id (hmax hz)⟩⟩
    · exact ⟨x, fun h ↦ (hx h).elim⟩
  choose p hp using hp
  classical
  refine ⟨.of fun x y ↦ (if x = y then 1 else 0) - if y = p x ∧ ∃ z, z < x then 1 else 0,
    Matrix.det_eq_one_of_apply_eq_ite_of_le (WellFounded.rank (α := P) (· < ·))
      fun x y hxy ↦ ?_, fun f hf hfe ↦ funext fun x ↦ ?_⟩
  · -- The matrix is the identity up to entries at `(x, y)` with `y < x`.
    rw [Matrix.of_apply, sub_eq_self, ite_eq_right_iff]
    rintro ⟨rfl, hx⟩
    exact absurd (WellFounded.rank_lt_of_rel (hp x hx).1) hxy.not_gt
  · have hsum : (Matrix.map (.of fun x y ↦ (if x = y then 1 else 0) -
        if y = p x ∧ ∃ z, z < x then 1 else 0) (Int.cast : ℤ → ℝ) *ᵥ f) x =
        f x - if ∃ z, z < x then f (p x) else 0 := by
      by_cases hx : ∃ z, z < x <;>
        simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, hx]
    rw [hsum, transfer_apply]
    congr 1
    split_ifs with hx
    · refine IsGreatest.csSup_eq ⟨mem_insert_of_mem 0 ⟨_, (hp x hx).1, rfl⟩, ?_⟩
      rintro _ (rfl | ⟨z, hz, rfl⟩)
      · exact hf _
      · simpa using hfe ((hp x hx).2 z hz)
    · simp [show {z | z < x} = ∅ from eq_empty_of_forall_notMem fun z hz ↦ hx ⟨z, hz⟩]

/-- **The transfer map preserves Lebesgue measure** on `ℝ^P`, for a finite type with a
well-founded `<`: it changes the coordinate `f x` by a function of the coordinates below `x`. -/
theorem measurePreserving_transfer [Fintype P] [LT P] [WellFoundedLT P] :
    MeasurePreserving (transfer : (P → ℝ) → P → ℝ) volume volume := by
  have h := measurePreserving_pi_add_of_dependsOn (fun _ : P ↦ (volume : Measure ℝ))
    (h := fun x f ↦ -sSup (insert 0 (f '' {y | y < x})))
    (fun x ↦ (continuous_sSup_insert_zero_image (toFinite _)
      fun y _ ↦ continuous_apply y).neg.measurable)
    (fun x f g hfg ↦ congrArg (fun s ↦ -sSup (insert 0 s)) (image_congr hfg))
  simpa only [volume_pi, ← sub_eq_add_neg, ← transfer_apply] using! h

/-! ### The volume of the chain polytope -/

/-- The order polytope is closed. -/
theorem isClosed_orderPolytope [Preorder P] : IsClosed (orderPolytope P) := by
  rw [orderPolytope_eq_Icc_inter]
  exact isClosed_Icc.inter isClosed_monotone

/-- The chain polytope is closed. -/
theorem isClosed_chainPolytope [LE P] : IsClosed (chainPolytope P) := by
  have h : chainPolytope P = Ici 0 ∩
      ⋂ (s : Finset P) (_ : IsChain (· ≤ ·) (s : Set P)), {g | ∑ x ∈ s, g x ≤ 1} := by
    ext g
    simp [mem_chainPolytope, Pi.le_def]
  rw [h]
  exact isClosed_Ici.inter (isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
    isClosed_le (by fun_prop) continuous_const)

/-- **The order polytope and the chain polytope have the same volume**, since the transfer map
preserves volume and carries one onto the other. By `TauCeti.volume_orderPolytope` it is the
number of linear extensions of `P` divided by `(card P)!`. -/
theorem volume_chainPolytope [PartialOrder P] [Fintype P] :
    volume (chainPolytope P) = volume (orderPolytope P) := by
  rw [← measurePreserving_transfer.measure_preimage
    isClosed_chainPolytope.measurableSet.nullMeasurableSet]
  exact congrArg volume (Set.ext fun _ ↦ transfer_mem_chainPolytope_iff)

/-! ### Comparability invariance -/

variable {Q : Type*}

/-- **The chain polytope depends only on comparability**: relabelling the coordinates along a
bijection that preserves and reflects comparability identifies the two chain polytopes. -/
theorem comp_mem_chainPolytope_iff [LE P] [LE Q] (σ : P ≃ Q)
    (hσ : ∀ x y, Relation.SymmGen (· ≤ ·) (σ x) (σ y) ↔ Relation.SymmGen (· ≤ ·) x y)
    {g : Q → ℝ} : g ∘ σ ∈ chainPolytope P ↔ g ∈ chainPolytope Q := by
  simp only [mem_chainPolytope, Function.comp_apply, σ.forall_congr_left, σ.apply_symm_apply]
  refine and_congr_right fun _ ↦ (Equiv.finsetCongr σ).forall_congr fun {s} ↦ imp_congr ?_ ?_
  · rw [Equiv.finsetCongr_apply, Finset.coe_map]
    exact (σ.injective.injOn.pairwise_image.trans <| forall₂_congr fun x _ ↦
      forall₂_congr fun y _ ↦ forall_congr' fun _ ↦ hσ x y).symm
  · simp

/-- **The number of linear extensions is a comparability invariant**: two finite partial orders
with the same comparability graph, up to a bijection of their elements, have equally many linear
extensions. -/
theorem card_linearExtension_eq_of_symmGen_iff [PartialOrder P] [Fintype P] [PartialOrder Q]
    [Fintype Q] (σ : P ≃ Q)
    (hσ : ∀ x y, Relation.SymmGen (· ≤ ·) (σ x) (σ y) ↔ Relation.SymmGen (· ≤ ·) x y) :
    Nat.card {e : P ≃ Fin (Fintype.card P) // Monotone e} =
      Nat.card {e : Q ≃ Fin (Fintype.card Q) // Monotone e} := by
  have hvol : volume (orderPolytope P) = volume (orderPolytope Q) := by
    have hmp : MeasurePreserving (fun (g : Q → ℝ) x ↦ g (σ x)) volume volume :=
      measurePreserving_pi_comp_equiv (fun _ : Q ↦ (volume : Measure ℝ)) σ
    rw [← volume_chainPolytope, ← volume_chainPolytope,
      ← hmp.measure_preimage isClosed_chainPolytope.measurableSet.nullMeasurableSet]
    exact congrArg volume (Set.ext fun g ↦ comp_mem_chainPolytope_iff σ hσ)
  have hcard := Fintype.card_congr σ
  rw [volume_orderPolytope, volume_orderPolytope,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity), hcard,
    div_left_inj₀ (by positivity)] at hvol
  rw [hcard]
  exact_mod_cast hvol

end TauCeti
