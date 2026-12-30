/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Real
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage
public import TauCeti.ModelTheory.OMinimal.FirstOrder
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.OMinimal
import TauCeti.ModelTheory.OMinimal.OneVariable
import TauCeti.ModelTheory.OMinimal.Semialgebraic
import TauCeti.Topology.Order.Frontier

/-!
# O-minimal expansions of the real field

A first-order structure on `ℝ` in a language `L` is an *o-minimal expansion of the real field*
(`TauCeti.IsOMinimalExpansion L`) when the strict order, addition, and multiplication are definable
with real parameters and every definable subset of `ℝ` has finite topological frontier.

Over `ℝ`, having finite frontier is equivalent to being a finite union of points and open intervals
with endpoints in `ℝ ∪ {-∞}` and `ℝ ∪ {+∞}` (`TauCeti.finite_frontier_iff_exists_finset_Ioo`).
Consequently `IsOMinimalExpansion` agrees with the interval formulation
(`TauCeti.isOMinimalExpansion_iff_exists_finset_Ioo`), produces an `OMinimalStructure ℝ` with the
same definable sets (`TauCeti.IsOMinimalExpansion.toOMinimalStructure`), and forces every
semialgebraic set (equivalently, every set definable in the ordered field `ℝ`) to be `L`-definable
(`TauCeti.IsOMinimalExpansion.definable_of_isSemialgebraic`,
`TauCeti.IsOMinimalExpansion.definable_of_definable_orderedRing`).

The predicate is preserved by passing to a reduct in which `<`, `+`, and `*` remain definable
(`TauCeti.IsOMinimalExpansion.reduct`), and is unchanged by adjoining constant symbols interpreted
in `ℝ` (`TauCeti.isOMinimalExpansion_withConstants_iff`). Concrete witnesses are the field `ℝ` and
the ordered field `ℝ`; any expansion defining `ℤ` or `ℚ` fails o-minimality, and the empty language
fails because it does not define the order.

## Main definitions

* `TauCeti.IsOMinimalExpansion`: predicate stating that an `L`-structure on `ℝ` is an o-minimal
  expansion of the real field.
* `TauCeti.IsOMinimalExpansion.toOMinimalStructure`: the associated `OMinimalStructure ℝ`.

## Main results

* `TauCeti.isOMinimalExpansion_iff_exists_finset_Ioo`: equivalence with the finite union of points
  and open intervals formulation.
* `TauCeti.IsOMinimalExpansion.definable_of_isSemialgebraic`,
  `TauCeti.IsOMinimalExpansion.definable_of_definable_orderedRing`: every semialgebraic set is
  definable in every o-minimal expansion of `ℝ`.
* `TauCeti.IsOMinimalExpansion.reduct`: preservation under reducts defining `<`, `+`, and `*`.
* `TauCeti.isOMinimalExpansion_withConstants_iff`: invariance under adding real constants.
* `TauCeti.isOMinimalExpansion_ring`, `TauCeti.isOMinimalExpansion_ring_sum_order`: the real field
  and ordered real field are o-minimal expansions.
* `TauCeti.not_isOMinimalExpansion_of_definable_int`,
  `TauCeti.not_isOMinimalExpansion_of_definable_rat`,
  `TauCeti.not_isOMinimalExpansion_empty`: non-examples.

## References

L. van den Dries and C. Miller, *Geometric categories and o-minimal structures*, Duke Math. J. 84
(1996), 497–540, §2.
-/

public section

open FirstOrder FirstOrder.Language Set
open scoped Topology

namespace TauCeti

/-- An expansion of the real ordered field up to definability: order, addition and multiplication
are definable, and every definable unary set has finite topological boundary (Mathlib `frontier`,
closure minus interior). All real parameters are allowed. -/
def IsOMinimalExpansion (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  (Set.univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1} ∧
  (Set.univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 + x 1 = x 2} ∧
  (Set.univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 * x 1 = x 2} ∧
  ∀ s : Set (Fin 1 → ℝ), (Set.univ : Set ℝ).Definable L s →
    (frontier {x : ℝ | (fun _ : Fin 1 => x) ∈ s}).Finite

namespace IsOMinimalExpansion

variable {L : FirstOrder.Language} [L.Structure ℝ]

/-- The strict order is definable in an o-minimal expansion of `ℝ`. -/
theorem definable_lt (hL : IsOMinimalExpansion L) :
    (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1} := hL.1

/-- The graph of addition is definable in an o-minimal expansion of `ℝ`. -/
theorem definable_add (hL : IsOMinimalExpansion L) :
    (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 + x 1 = x 2} := hL.2.1

/-- The graph of multiplication is definable in an o-minimal expansion of `ℝ`. -/
theorem definable_mul (hL : IsOMinimalExpansion L) :
    (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 * x 1 = x 2} := hL.2.2.1

/-- Every definable unary subset of `ℝ` has finite frontier. -/
theorem finite_frontier (hL : IsOMinimalExpansion L) {s : Set (Fin 1 → ℝ)}
    (hs : (univ : Set ℝ).Definable L s) :
    (frontier {x : ℝ | (fun _ : Fin 1 => x) ∈ s}).Finite := hL.2.2.2 s hs

/-- Every definable subset of `Fin 1 → ℝ` is a finite union of points and open intervals with
endpoints in `ℝ ∪ {-∞}` and `ℝ ∪ {+∞}`. -/
theorem exists_finset_Ioo_of_definable (hL : IsOMinimalExpansion L) {s : Set (Fin 1 → ℝ)}
    (hs : (univ : Set ℝ).Definable L s) :
    ∃ (F : Finset ℝ) (J : Finset (WithBot ℝ × WithTop ℝ)),
      s = {x | x 0 ∈ F ∨ ∃ p ∈ J, p.1 < (x 0 : WithBot ℝ) ∧ (x 0 : WithTop ℝ) < p.2} := by
  obtain ⟨F, J, hFJ⟩ := finite_frontier_iff_exists_finset_Ioo.1 (hL.finite_frontier hs)
  refine ⟨F, J, ?_⟩
  ext x
  have h := Set.ext_iff.1 hFJ (x 0)
  have hx : (fun _ : Fin 1 => x 0) = x := funext (Fin.forall_fin_one.2 rfl)
  simpa only [mem_ofPred_eq, hx] using h

/-- The `OMinimalStructure ℝ` whose definable sets are the sets definable with real parameters in
the o-minimal expansion `L`. -/
noncomputable def toOMinimalStructure (hL : IsOMinimalExpansion L) : OMinimalStructure ℝ :=
  OMinimalStructure.ofFirstOrder L hL.definable_lt fun _ => hL.exists_finset_Ioo_of_definable

/-- The definable sets of `hL.toOMinimalStructure` are precisely the sets definable in `L` with
real parameters. -/
@[simp]
theorem definable_toOMinimalStructure_iff (hL : IsOMinimalExpansion L) {n : ℕ}
    {s : Set (Fin n → ℝ)} :
    hL.toOMinimalStructure.Definable n s ↔ (univ : Set ℝ).Definable L s :=
  OMinimalStructure.definable_ofFirstOrder_iff

/-- The graph of addition `{x | x 2 = x 0 + x 1}` is definable in `hL.toOMinimalStructure`. -/
theorem definable_add_toOMinimalStructure (hL : IsOMinimalExpansion L) :
    hL.toOMinimalStructure.Definable 3 {x | x 2 = x 0 + x 1} := by
  rw [definable_toOMinimalStructure_iff]
  convert hL.definable_add using 1
  ext x
  exact eq_comm

/-- The graph of multiplication `{x | x 2 = x 0 * x 1}` is definable in
`hL.toOMinimalStructure`. -/
theorem definable_mul_toOMinimalStructure (hL : IsOMinimalExpansion L) :
    hL.toOMinimalStructure.Definable 3 {x | x 2 = x 0 * x 1} := by
  rw [definable_toOMinimalStructure_iff]
  convert hL.definable_mul using 1
  ext x
  exact eq_comm

/-- Every semialgebraic subset of `ℝⁿ` is definable in any o-minimal expansion of `ℝ`. -/
theorem definable_of_isSemialgebraic (hL : IsOMinimalExpansion L) {n : ℕ}
    {s : Set (Fin n → ℝ)} (hs : IsSemialgebraic s) :
    (univ : Set ℝ).Definable L s :=
  hL.definable_toOMinimalStructure_iff.1 <|
    hL.toOMinimalStructure.definable_of_isSemialgebraic
      hL.definable_add_toOMinimalStructure hL.definable_mul_toOMinimalStructure hs

/-- Every subset of `ℝⁿ` definable with real parameters in the ordered field `ℝ` is definable in any
o-minimal expansion of `ℝ`. -/
theorem definable_of_definable_orderedRing (hL : IsOMinimalExpansion L) {n : ℕ}
    {s : Set (Fin n → ℝ)}
    (hs : letI := FirstOrder.Ring.compatibleRingOfRing ℝ
      letI := Language.orderStructure ℝ
      (univ : Set ℝ).Definable (Language.ring.sum Language.order) s) :
    (univ : Set ℝ).Definable L s :=
  hL.definable_of_isSemialgebraic (isSemialgebraic_iff_definable_real.2 hs)

/-- A reduct of an o-minimal expansion of `ℝ` in which `<`, `+`, and `*` remain definable with
real parameters is again an o-minimal expansion of `ℝ`. -/
theorem reduct (hL : IsOMinimalExpansion L) {L' : FirstOrder.Language} [L'.Structure ℝ]
    (φ : L' →ᴸ L) [φ.IsExpansionOn ℝ]
    (hlt : (univ : Set ℝ).Definable L' {x : Fin 2 → ℝ | x 0 < x 1})
    (hadd : (univ : Set ℝ).Definable L' {x : Fin 3 → ℝ | x 0 + x 1 = x 2})
    (hmul : (univ : Set ℝ).Definable L' {x : Fin 3 → ℝ | x 0 * x 1 = x 2}) :
    IsOMinimalExpansion L' :=
  ⟨hlt, hadd, hmul, fun _ hs => hL.finite_frontier (hs.map_expansion φ)⟩

end IsOMinimalExpansion

/-- A first-order structure on `ℝ` is an o-minimal expansion of the real field if and only if `<`,
`+`, and `*` are definable with real parameters and every definable subset of `Fin 1 → ℝ` is a
finite union of points and open intervals with endpoints in `ℝ ∪ {-∞}` and `ℝ ∪ {+∞}`. -/
theorem isOMinimalExpansion_iff_exists_finset_Ioo (L : FirstOrder.Language) [L.Structure ℝ] :
    IsOMinimalExpansion L ↔
      (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1} ∧
      (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 + x 1 = x 2} ∧
      (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 * x 1 = x 2} ∧
      ∀ s : Set (Fin 1 → ℝ), (univ : Set ℝ).Definable L s →
        ∃ (F : Finset ℝ) (J : Finset (WithBot ℝ × WithTop ℝ)),
          s = {x | x 0 ∈ F ∨ ∃ p ∈ J, p.1 < (x 0 : WithBot ℝ) ∧ (x 0 : WithTop ℝ) < p.2} := by
  refine ⟨fun hL => ⟨hL.1, hL.2.1, hL.2.2.1, fun _ => hL.exists_finset_Ioo_of_definable⟩, ?_⟩
  rintro ⟨hlt, hadd, hmul, hone⟩
  refine ⟨hlt, hadd, hmul, fun s hs => ?_⟩
  obtain ⟨F, J, hFJ⟩ := hone s hs
  have heq : {x : ℝ | (fun _ : Fin 1 => x) ∈ s} =
      {x : ℝ | x ∈ F ∨ ∃ p ∈ J, p.1 < (x : WithBot ℝ) ∧ (x : WithTop ℝ) < p.2} := by
    ext x
    simpa using Set.ext_iff.1 hFJ (fun _ : Fin 1 => x)
  rw [heq]
  exact finite_frontier_setOf_mem_or_exists_lt_lt F J

/-- Adding constant symbols interpreted in `ℝ` preserves `IsOMinimalExpansion`. -/
@[simp]
theorem isOMinimalExpansion_withConstants_iff (L : FirstOrder.Language) [L.Structure ℝ]
    {γ : Type*} [L[[γ]].Structure ℝ] [(L.lhomWithConstants γ).IsExpansionOn ℝ] :
    IsOMinimalExpansion L[[γ]] ↔ IsOMinimalExpansion L := by
  simp only [IsOMinimalExpansion, definable_withConstants_univ_iff]

/-- The real field `(ℝ, +, -, *, 0, 1)` is an o-minimal expansion of itself. -/
theorem isOMinimalExpansion_ring :
    letI := FirstOrder.Ring.compatibleRingOfRing ℝ
    IsOMinimalExpansion Language.ring :=
  letI := FirstOrder.Ring.compatibleRingOfRing ℝ
  ⟨by convert (isSemialgebraic_eval_lt (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ)
        (MvPolynomial.X 1)).definable_ring using 1; ext x; simp,
   by convert (isSemialgebraic_eval_eq (MvPolynomial.X 0 + MvPolynomial.X 1 :
        MvPolynomial (Fin 3) ℝ) (MvPolynomial.X 2)).definable_ring using 1; ext x; simp,
   by convert (isSemialgebraic_eval_eq (MvPolynomial.X 0 * MvPolynomial.X 1 :
        MvPolynomial (Fin 3) ℝ) (MvPolynomial.X 2)).definable_ring using 1; ext x; simp,
   fun s hs => by
    have hsemi : (OMinimalStructure.semialgebraic ℝ).Definable 1
        {x : Fin 1 → ℝ | x 0 ∈ {y : ℝ | (fun _ : Fin 1 => y) ∈ s}} := by
      rw [OMinimalStructure.definable_semialgebraic_iff]
      convert isSemialgebraic_iff_definable_ring.2 hs using 1
      ext x
      have hx : (fun _ : Fin 1 => x 0) = x := funext (Fin.forall_fin_one.2 rfl)
      simp [hx]
    exact hsemi.finite_frontier⟩

/-- The real ordered field `(ℝ, +, -, *, 0, 1, ≤)` is an o-minimal expansion of itself. -/
theorem isOMinimalExpansion_ring_sum_order :
    letI := FirstOrder.Ring.compatibleRingOfRing ℝ
    letI := Language.orderStructure ℝ
    IsOMinimalExpansion (Language.ring.sum Language.order) :=
  letI := FirstOrder.Ring.compatibleRingOfRing ℝ
  letI := Language.orderStructure ℝ
  ⟨by convert (isSemialgebraic_eval_lt (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ)
        (MvPolynomial.X 1)).definable using 1; ext x; simp,
   by convert (isSemialgebraic_eval_eq (MvPolynomial.X 0 + MvPolynomial.X 1 :
        MvPolynomial (Fin 3) ℝ) (MvPolynomial.X 2)).definable using 1; ext x; simp,
   by convert (isSemialgebraic_eval_eq (MvPolynomial.X 0 * MvPolynomial.X 1 :
        MvPolynomial (Fin 3) ℝ) (MvPolynomial.X 2)).definable using 1; ext x; simp,
   fun s hs => by
    have hsemi : (OMinimalStructure.semialgebraic ℝ).Definable 1
        {x : Fin 1 → ℝ | x 0 ∈ {y : ℝ | (fun _ : Fin 1 => y) ∈ s}} := by
      rw [OMinimalStructure.definable_semialgebraic_iff]
      convert isSemialgebraic_iff_definable.2 hs using 1
      ext x
      have hx : (fun _ : Fin 1 => x 0) = x := funext (Fin.forall_fin_one.2 rfl)
      simp [hx]
    exact hsemi.finite_frontier⟩

/-- No o-minimal expansion of `ℝ` defines the set of integers `ℤ ⊆ ℝ`. -/
theorem not_isOMinimalExpansion_of_definable_int {L : FirstOrder.Language} [L.Structure ℝ]
    (hZ : (univ : Set ℝ).Definable L {x : Fin 1 → ℝ | x 0 ∈ range ((↑) : ℤ → ℝ)}) :
    ¬ IsOMinimalExpansion L := by
  intro hL
  have hfin := hL.finite_frontier hZ
  have hsub : range ((↑) : ℤ → ℝ) ⊆ frontier (range ((↑) : ℤ → ℝ)) := by
    rintro _ ⟨n, rfl⟩
    refine ⟨subset_closure ⟨n, rfl⟩, fun hint => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδlt : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hmem : (n : ℝ) + δ ∈ Metric.ball (n : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδpos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    obtain ⟨m, hm⟩ := hball hmem
    have h0 : (n : ℝ) < m := by linarith
    have h1 : (m : ℝ) < (n + 1 : ℤ) := by push_cast; linarith
    have h0' : n < m := by exact_mod_cast h0
    have h1' : m < n + 1 := by exact_mod_cast h1
    omega
  exact (infinite_range_of_injective Int.cast_injective) (hfin.subset hsub)

/-- No o-minimal expansion of `ℝ` defines the set of rationals `ℚ ⊆ ℝ`. -/
theorem not_isOMinimalExpansion_of_definable_rat {L : FirstOrder.Language} [L.Structure ℝ]
    (hQ : (univ : Set ℝ).Definable L {x : Fin 1 → ℝ | x 0 ∈ range ((↑) : ℚ → ℝ)}) :
    ¬ IsOMinimalExpansion L := by
  intro hL
  have hfin := hL.finite_frontier hQ
  have hsub : range ((↑) : ℚ → ℝ) ⊆ frontier (range ((↑) : ℚ → ℝ)) := by
    rintro _ ⟨q, rfl⟩
    refine ⟨subset_closure ⟨q, rfl⟩, fun hint => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    obtain ⟨N, hN⟩ := exists_nat_gt (√2 / ε)
    have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have hδpos : 0 < √2 / (N + 1 : ℕ) := div_pos (Real.sqrt_pos.2 two_pos) hNpos
    have hδlt : √2 / (N + 1 : ℕ) < ε := by
      have h1 : √2 / ε < (N + 1 : ℕ) := hN.trans (by push_cast; linarith)
      rw [div_lt_iff₀ hNpos]
      have h2 := (div_lt_iff₀ hε).1 h1
      linarith
    have hmem : (q : ℝ) + √2 / (N + 1 : ℕ) ∈ Metric.ball (q : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδpos]
      exact hδlt
    obtain ⟨r, hr⟩ := hball hmem
    have hirr : Irrational ((q : ℝ) + √2 / (N + 1 : ℕ)) :=
      (irrational_sqrt_two.div_natCast (by omega)).ratCast_add q
    exact hirr ⟨r, hr⟩
  exact (infinite_range_of_injective Rat.cast_injective) (hfin.subset hsub)

/-- In the empty language, the strict order of a nonempty linear order with no greatest element is
not definable with parameters. -/
private theorem not_definable_lt_empty {M : Type*} [LinearOrder M] [NoMaxOrder M] [Nonempty M]
    [Language.empty.Structure M] :
    ¬ (univ : Set M).Definable Language.empty {x : Fin 2 → M | x 0 < x 1} := by
  intro hlt
  obtain ⟨A₀, -, hdef⟩ := Set.definable_iff_finitely_definable.1 hlt
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hdef
  obtain ⟨a, b, hab, haA, hbA⟩ : ∃ a b : M, a < b ∧ a ∉ A₀ ∧ b ∉ A₀ := by
    rcases A₀.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨a⟩ := ‹Nonempty M›
      obtain ⟨b, hab⟩ := exists_gt a
      exact ⟨a, b, hab, by simp, by simp⟩
    · obtain ⟨a, ha⟩ := exists_gt (A₀.max' hne)
      obtain ⟨b, hab⟩ := exists_gt a
      exact ⟨a, b, hab, fun h => (ha.trans_le (A₀.le_max' a h)).false,
        fun h => ((ha.trans hab).trans_le (A₀.le_max' b h)).false⟩
  let e : M ≃[Language.empty] M :=
    { toEquiv := Equiv.swap a b
      map_fun' := fun f => f.elim
      map_rel' := fun r => r.elim }
  have he (x : M) : e x = Equiv.swap a b x := rfl
  have hcomp : (e ∘ Sum.elim (Subtype.val : A₀ → M) ![a, b]) =
      Sum.elim (Subtype.val : A₀ → M) ![b, a] := by
    ext (⟨c, hc⟩ | i)
    · have hca : c ≠ a := fun h => haA (h ▸ hc)
      have hcb : c ≠ b := fun h => hbA (h ▸ hc)
      simpa [he] using Equiv.swap_apply_of_ne_of_ne hca hcb
    · fin_cases i <;> simp [he]
  have h1 : φ.Realize (Sum.elim (Subtype.val : A₀ → M) ![a, b]) :=
    (Set.ext_iff.1 hφ ![a, b]).1 hab
  have h2 : φ.Realize (Sum.elim (Subtype.val : A₀ → M) ![b, a]) := by
    rw [← hcomp]
    exact (StrongHomClass.realize_formula e φ).2 h1
  exact hab.asymm ((Set.ext_iff.1 hφ ![b, a]).2 h2)

/-- The empty language on `ℝ` is not an o-minimal expansion of the real field, because the strict
order is not definable with parameters. -/
theorem not_isOMinimalExpansion_empty (s : Language.empty.Structure ℝ) :
    ¬ @IsOMinimalExpansion Language.empty s :=
  fun hL => @not_definable_lt_empty ℝ _ _ _ s hL.definable_lt

end TauCeti
