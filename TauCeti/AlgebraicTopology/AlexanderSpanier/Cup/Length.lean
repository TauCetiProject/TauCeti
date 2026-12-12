/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.UniformSpace.Defs
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Basic
import TauCeti.AlgebraicTopology.AlexanderSpanier.Continuity
import TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Relative

/-!
# Cup length in Alexander–Spanier cohomology

Let `Λ` be an algebra over a commutative ring `R`. The **cup length**
`TauCeti.AlexanderSpanier.cupLength R X Λ : ℕ∞` of a space `X` is the supremum of the lengths `n`
of the nonzero cup products `a₁ ⌣ ⋯ ⌣ aₙ` of classes `aᵢ` of positive degree in the
Alexander–Spanier cohomology `H*(X; Λ)` (`TauCeti.AlexanderSpanier.IsPositiveDegreeCupProduct`),
the supremum of the empty collection being `0`.

The cup-length estimates rest on the following vanishing statement: a product `a₁ ⌣ ⋯ ⌣ aₙ` of
positive-degree classes restricts to zero on `U₁ ∪ ⋯ ∪ Uₙ` whenever each `Uᵢ` is open and `aᵢ`
restricts to zero on it (`TauCeti.AlexanderSpanier.IsPositiveDegreeCupProduct.exists_factors`). It
follows by induction from the vanishing of cup products on unions of open sets,
`TauCeti.AlexanderSpanier.cohomologyMap_subtypeVal_union_cohomologyCup_eq_zero`.

Together with the vanishing of positive-degree classes near points of any space
(`TauCeti.AlexanderSpanier.exists_mem_nhds_cohomologyMap_subtypeVal_apply_eq_zero`), this is the
input of the cup-length bound for flows with a Lyapunov function on compact spaces,
`Flow.cupLength_add_one_le_encard`. Neither local contractibility nor any other local property of
`X` enters.

The same vanishing statement bounds the cup length from above by covers. If `X` is the union of
`n ≠ 0` open sets on each of which every class of positive degree restricts to zero, a product of
`n` classes of positive degree vanishes on all of `X`, so `cl(X) + 1 ≤ n`
(`TauCeti.AlexanderSpanier.cupLength_add_one_le_of_isOpen`). This is an analogue of the bound of the
cup length by the Lusternik–Schnirelmann category; the vanishing of the restrictions is assumed
here, not derived from contractibility of the pieces in `X`. On a uniform space, compact pieces
will do, since a class vanishing on a compact set vanishes on a neighbourhood of it
(`TauCeti.AlexanderSpanier.cupLength_add_one_le_of_isCompact`), and so do compact contractible
pieces (`TauCeti.AlexanderSpanier.cupLength_add_one_le_of_contractibleSpace`). For the circle, the
union of two compact arcs, this gives cup length at most one
(`TauCeti.AlexanderSpanier.cupLength_addCircle_le_one`).

## Main definitions

* `TauCeti.AlexanderSpanier.IsPositiveDegreeCupProduct R X Λ n x`: the class `x` of `H*(X; Λ)` is a
  cup product `a₁ ⌣ (a₂ ⌣ ⋯ ⌣ aₙ)` of `n ≥ 1` classes of positive degree.
* `TauCeti.AlexanderSpanier.cupLength R X Λ`: the cup length of `X` with coefficients in `Λ`.

## Main results

* `TauCeti.AlexanderSpanier.IsPositiveDegreeCupProduct.exists_factors`: a product of
  positive-degree classes vanishes on a union of open sets on which its factors vanish.
* `TauCeti.AlexanderSpanier.le_cupLength`, `TauCeti.AlexanderSpanier.cupLength_le_iff`,
  `TauCeti.AlexanderSpanier.cupLength_add_le_iff`: the defining bounds of the cup length.
* `TauCeti.AlexanderSpanier.one_le_cupLength_of_ne_zero`: a nonzero class of positive degree
  gives cup length at least one.
* `TauCeti.AlexanderSpanier.cupLength_le_cupLength_of_injective`: a continuous map `Y → X` whose
  pullback is injective in every positive degree gives `cl(X) ≤ cl(Y)`; in particular
  homeomorphic spaces have the same cup length (`Homeomorph.cupLength_eq`).
* `TauCeti.AlexanderSpanier.cupLength_add_one_le_of_isOpen`,
  `TauCeti.AlexanderSpanier.cupLength_add_one_le_of_isCompact`,
  `TauCeti.AlexanderSpanier.cupLength_add_one_le_of_contractibleSpace`: a cover by `n ≠ 0` open, or
  compact, sets on which every positive-degree class of `X` restricts to zero (for instance compact
  contractible sets) gives `cl(X) + 1 ≤ n`.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6, Sections 6.4 to 6.6.
* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open CategoryTheory Filter HomologicalComplex Set Topology

universe w u v

namespace TauCeti.AlexanderSpanier

/-! ### Cup length -/

section CupLength

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X] (Λ : Type v) [Ring Λ]
  [Algebra R Λ]

/-- `IsPositiveDegreeCupProduct R X Λ n x`: the class `x ∈ Hᵈ(X; Λ)` of Alexander–Spanier
cohomology is a cup product `a₁ ⌣ (a₂ ⌣ ⋯ ⌣ aₙ)` of `n` classes `aᵢ ∈ H^{pᵢ}(X; Λ)` of positive
degree `pᵢ ≠ 0`, nested to the right, so that `n ≥ 1` and `d = p₁ + ⋯ + pₙ`. -/
inductive IsPositiveDegreeCupProduct : (n : ℕ) → {d : ℕ} → cohomology R X Λ d → Prop
  /-- A single class of positive degree is a product of length one. -/
  | single {p : ℕ} (hp : p ≠ 0) (a : cohomology R X Λ p) : IsPositiveDegreeCupProduct 1 a
  /-- A class of positive degree cupped with a product of length `n` is a product of length
  `n + 1`. -/
  | cup {n p q d : ℕ} (hp : p ≠ 0) (h : p + q = d) (a : cohomology R X Λ p)
      {y : cohomology R X Λ q} (hy : IsPositiveDegreeCupProduct n y) :
      IsPositiveDegreeCupProduct (n + 1) (cohomologyCup R X Λ p q d h a y)

/-- The **cup length** of a space `X` in Alexander–Spanier cohomology with coefficients in `Λ`: the
supremum of the lengths `n` of the nonzero cup products `a₁ ⌣ ⋯ ⌣ aₙ` of classes of positive
degree in `H*(X; Λ)` (`TauCeti.AlexanderSpanier.IsPositiveDegreeCupProduct`). It is `0` when
every class of positive degree vanishes, and `⊤` when there are nonzero such products of every
length. -/
def cupLength : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ (d : ℕ) (x : cohomology R X Λ d), IsPositiveDegreeCupProduct R X Λ n x ∧
    x ≠ 0), (n : ℕ∞)

variable {R X Λ}

/-- The defining property of the cup length: it bounds the length of every nonzero product of
positive-degree classes. -/
theorem le_cupLength {n d : ℕ} {x : cohomology R X Λ d}
    (hx : IsPositiveDegreeCupProduct R X Λ n x) (hx0 : x ≠ 0) : (n : ℕ∞) ≤ cupLength R X Λ :=
  le_iSup₂_of_le (f := fun (n : ℕ) _ ↦ (n : ℕ∞)) n ⟨d, x, hx, hx0⟩ le_rfl

/-- A space with a nonzero cohomology class of positive degree has cup length at least one. -/
theorem one_le_cupLength_of_ne_zero {d : ℕ} (hd : d ≠ 0) {x : cohomology R X Λ d} (hx : x ≠ 0) :
    1 ≤ cupLength R X Λ := by
  exact_mod_cast le_cupLength (.single hd x) hx

/-- The cup length is at most `m` exactly when every nonzero product of positive-degree classes has
length at most `m`. -/
theorem cupLength_le_iff {m : ℕ∞} :
    cupLength R X Λ ≤ m ↔ ∀ (n d : ℕ) (x : cohomology R X Λ d),
      IsPositiveDegreeCupProduct R X Λ n x → x ≠ 0 → (n : ℕ∞) ≤ m := by
  simp only [cupLength, iSup₂_le_iff, forall_exists_index, and_imp]

/-- The cup length plus `k` is at most `m` exactly when `k ≤ m` and every nonzero product of
positive-degree classes has length `n` with `n + k ≤ m`. -/
theorem cupLength_add_le_iff {k m : ℕ∞} :
    cupLength R X Λ + k ≤ m ↔ k ≤ m ∧ ∀ (n d : ℕ) (x : cohomology R X Λ d),
      IsPositiveDegreeCupProduct R X Λ n x → x ≠ 0 → (n : ℕ∞) + k ≤ m := by
  refine ⟨fun h ↦ ⟨le_add_self.trans h, fun n d x hx hx0 ↦ ?_⟩, fun ⟨hk, h⟩ ↦ ?_⟩
  · grw [le_cupLength hx hx0]
    exact h
  by_cases hne : ∃ (n d : ℕ) (x : cohomology R X Λ d), IsPositiveDegreeCupProduct R X Λ n x ∧ x ≠ 0
  · rw [cupLength, ENat.biSup_add' hne]
    exact iSup₂_le fun n ⟨d, x, hx, hx0⟩ ↦ h n d x hx hx0
  · rwa [nonpos_iff_eq_zero.1 (cupLength_le_iff.2 fun n d x hx hx0 ↦
      (hne ⟨n, d, x, hx, hx0⟩).elim), zero_add]

/-- **A product vanishes on a union of open sets on which its factors vanish.** A product
`a₁ ⌣ ⋯ ⌣ aₙ` of positive-degree classes restricts to zero on `U₁ ∪ ⋯ ∪ Uₙ` whenever each `Uᵢ` is
open and the factor `aᵢ` restricts to zero on `Uᵢ`. The factors are recorded with their degrees as
`a : Fin n → Σ p, Hᵖ(X; Λ)`. -/
theorem IsPositiveDegreeCupProduct.exists_factors {n d : ℕ} {x : cohomology R X Λ d}
    (hx : IsPositiveDegreeCupProduct R X Λ n x) :
    ∃ a : Fin n → Σ p, cohomology R X Λ p, (∀ i, (a i).1 ≠ 0) ∧
      ∀ U : Fin n → Set X, (∀ i, IsOpen (U i)) →
        (∀ i, (cohomologyMap R Λ (ContinuousMap.subtypeVal (U i)) (a i).1).hom (a i).2 = 0) →
          (cohomologyMap R Λ (ContinuousMap.subtypeVal (⋃ i, U i)) d).hom x = 0 := by
  induction hx with
  | @single p hp a =>
    refine ⟨fun _ ↦ ⟨p, a⟩, fun _ ↦ hp, fun U _ hU ↦ ?_⟩
    exact cohomologyMap_subtypeVal_apply_eq_zero_of_subset R Λ
      (iUnion_subset fun i ↦ by rw [Subsingleton.elim i 0]) (hU 0)
  | @cup n p q d hp h a y _ ih =>
    obtain ⟨b, hb, hby⟩ := ih
    refine ⟨Fin.cons ⟨p, a⟩ b, fun i ↦ ?_, fun U hUo hU ↦ ?_⟩
    · cases i using Fin.cases with
      | zero => exact hp
      | succ j => exact hb j
    have ha : (cohomologyMap R Λ (ContinuousMap.subtypeVal (U 0)) p).hom a = 0 := hU 0
    have hy0 : (cohomologyMap R Λ (ContinuousMap.subtypeVal (⋃ i : Fin n, U i.succ)) q).hom y =
        0 := by
      refine hby (fun i ↦ U i.succ) (fun i ↦ hUo i.succ) fun i ↦ ?_
      have hi := hU i.succ
      rw [Fin.cons_succ] at hi
      exact hi
    refine cohomologyMap_subtypeVal_apply_eq_zero_of_subset R Λ ?_
      (cohomologyMap_subtypeVal_union_cohomologyCup_eq_zero (U := U 0) (V := ⋃ i : Fin n, U i.succ)
        (hUo 0) (isOpen_iUnion fun i ↦ hUo i.succ) h ha hy0)
    refine iUnion_subset fun i ↦ ?_
    cases i using Fin.cases with
    | zero => exact subset_union_left
    | succ j => exact (subset_iUnion (fun k ↦ U k.succ) j).trans subset_union_right

/-- A product of positive-degree classes has positive degree. -/
theorem IsPositiveDegreeCupProduct.degree_ne_zero {n d : ℕ} {x : cohomology R X Λ d}
    (hx : IsPositiveDegreeCupProduct R X Λ n x) : d ≠ 0 := by
  cases hx with
  | single hp a => exact hp
  | cup hp h a _ => omega

/-- The pullback of a product of `n` positive-degree classes along a continuous map is a product
of `n` positive-degree classes, the pullbacks of the factors. -/
theorem IsPositiveDegreeCupProduct.cohomologyMap {Y : Type u} [TopologicalSpace Y] (f : C(Y, X))
    {n d : ℕ} {x : cohomology R X Λ d} (hx : IsPositiveDegreeCupProduct R X Λ n x) :
    IsPositiveDegreeCupProduct R Y Λ n ((AlexanderSpanier.cohomologyMap R Λ f d).hom x) := by
  induction hx with
  | single hp a => exact .single hp _
  | cup hp h a _ ih =>
    rw [cohomologyMap_cohomologyCup]
    exact .cup hp h _ ih

/-- **Monotonicity of the cup length.** If pulling back along a continuous map `f : Y → X` is
injective on the cohomology of `X` in every positive degree, then the cup length of `X` is at most
that of `Y`: the pullback of a nonzero product of positive-degree classes is a nonzero product of
the same length. -/
theorem cupLength_le_cupLength_of_injective {Y : Type u} [TopologicalSpace Y] (f : C(Y, X))
    (hf : ∀ d, d ≠ 0 → Function.Injective (AlexanderSpanier.cohomologyMap R Λ f d).hom) :
    cupLength R X Λ ≤ cupLength R Y Λ :=
  cupLength_le_iff.2 fun _ d _ hx hx0 ↦
    le_cupLength (hx.cohomologyMap f) ((map_ne_zero_iff _ (hf d hx.degree_ne_zero)).2 hx0)

variable (R Λ) in
/-- **Homeomorphic spaces have the same cup length.** -/
theorem _root_.Homeomorph.cupLength_eq {Y : Type u} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    cupLength R X Λ = cupLength R Y Λ :=
  le_antisymm
    (cupLength_le_cupLength_of_injective e.symm.toContinuousMap fun d _ ↦
      injective_cohomologyMap_of_comp_eq_id e.symm_comp_toContinuousMap d)
    (cupLength_le_cupLength_of_injective e.toContinuousMap fun d _ ↦
      injective_cohomologyMap_of_comp_eq_id e.toContinuousMap_comp_symm d)

end CupLength

/-! ### Upper bounds from covers -/

section Cover

variable {R : Type w} [CommRing R] {X : Type u} {Λ : Type v} [Ring Λ] [Algebra R Λ]

/-- If `X` is covered by `n ≠ 0` sets, each of which every class of positive degree vanishes on
some open neighbourhood of, then `cl(X) + 1 ≤ n`. A product of `m ≥ n` positive-degree classes
vanishes: give its `i`-th factor the neighbourhood of the piece of index `i mod n`, and these `m`
open sets cover `X`. -/
private theorem cupLength_add_one_le_of_forall_exists_isOpen [TopologicalSpace X] {n : ℕ}
    (hn : n ≠ 0) {K : Fin n → Set X} (hKX : ⋃ i, K i = univ)
    (h : ∀ i p, p ≠ 0 → ∀ a : cohomology R X Λ p, ∃ U, IsOpen U ∧ K i ⊆ U ∧
      (cohomologyMap R Λ (ContinuousMap.subtypeVal U) p).hom a = 0) :
    cupLength R X Λ + 1 ≤ n := by
  refine cupLength_add_le_iff.2 ⟨mod_cast Nat.one_le_iff_ne_zero.2 hn, fun m d x hx hx0 ↦ ?_⟩
  rcases Nat.lt_or_ge m n with hmn | hnm
  · exact mod_cast Nat.succ_le_of_lt hmn
  obtain ⟨a, ha, hax⟩ := hx.exists_factors
  let σ : Fin m → Fin n := fun i ↦ ⟨i % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩
  choose U hUo hKU hU using fun i : Fin m ↦ h (σ i) (a i).1 (ha i) (a i).2
  have hcover : univ ⊆ ⋃ i, U i := by
    refine hKX ▸ iUnion_subset fun j ↦ ?_
    have hσ : σ ⟨j, j.isLt.trans_le hnm⟩ = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    exact (hσ ▸ hKU ⟨j, j.isLt.trans_le hnm⟩).trans (subset_iUnion U _)
  exact (hx0 ((cohomologyMap_subtypeVal_univ_apply_eq_zero_iff R Λ).1
    (cohomologyMap_subtypeVal_apply_eq_zero_of_subset R Λ hcover (hax U hUo hU)))).elim

/-- **Open covers bound the cup length.** If `X` is covered by `n ≠ 0` open sets on each of which
every class of positive degree restricts to zero, then every product of `n` classes of positive
degree vanishes, so `cl(X) + 1 ≤ n`. This is an analogue of the Lusternik–Schnirelmann bound; the
vanishing of the restrictions is a hypothesis, not derived from contractibility in `X`. -/
theorem cupLength_add_one_le_of_isOpen [TopologicalSpace X] {n : ℕ} (hn : n ≠ 0)
    {U : Fin n → Set X} (hU : ∀ i, IsOpen (U i)) (hUX : ⋃ i, U i = univ)
    (h : ∀ i p, p ≠ 0 → ∀ a : cohomology R X Λ p,
      (cohomologyMap R Λ (ContinuousMap.subtypeVal (U i)) p).hom a = 0) :
    cupLength R X Λ + 1 ≤ n :=
  cupLength_add_one_le_of_forall_exists_isOpen hn hUX fun i p hp a ↦
    ⟨U i, hU i, subset_rfl, h i p hp a⟩

/-- **Compact covers bound the cup length.** If a uniform space `X`, for instance a metric space,
is covered by `n ≠ 0` compact sets on each of which every class of positive degree restricts to
zero, then `cl(X) + 1 ≤ n`. By continuity, each class vanishes on an open neighbourhood of each
piece (`TauCeti.AlexanderSpanier.exists_mem_nhdsSet_cohomologyMap_subtypeVal_apply_eq_zero`). -/
theorem cupLength_add_one_le_of_isCompact [UniformSpace X] {n : ℕ} (hn : n ≠ 0)
    {K : Fin n → Set X} (hK : ∀ i, IsCompact (K i)) (hKX : ⋃ i, K i = univ)
    (h : ∀ i p, p ≠ 0 → ∀ a : cohomology R X Λ p,
      (cohomologyMap R Λ (ContinuousMap.subtypeVal (K i)) p).hom a = 0) :
    cupLength R X Λ + 1 ≤ n := by
  refine cupLength_add_one_le_of_forall_exists_isOpen hn hKX fun i p hp a ↦ ?_
  obtain ⟨V, hV, ha⟩ :=
    exists_mem_nhdsSet_cohomologyMap_subtypeVal_apply_eq_zero R Λ (hK i) a (h i p hp a)
  obtain ⟨U, hU, hKU, hUV⟩ := mem_nhdsSet_iff_exists.1 hV
  exact ⟨U, hU, hKU, cohomologyMap_subtypeVal_apply_eq_zero_of_subset R Λ hUV ha⟩

/-- **Covers by compact contractible sets bound the cup length.** If a uniform space `X` is
covered by `n ≠ 0` compact sets, each contractible, then `cl(X) + 1 ≤ n`. For instance the circle,
the union of two closed half-circles, has cup length at most one. -/
theorem cupLength_add_one_le_of_contractibleSpace [UniformSpace X] {n : ℕ} (hn : n ≠ 0)
    {K : Fin n → Set X} (hK : ∀ i, IsCompact (K i)) (hc : ∀ i, ContractibleSpace (K i))
    (hKX : ⋃ i, K i = univ) : cupLength R X Λ + 1 ≤ n := by
  refine cupLength_add_one_le_of_isCompact hn hK hKX fun i p hp a ↦ ?_
  have := isCompact_iff_compactSpace.1 (hK i)
  have := subsingleton_cohomology_of_contractibleSpace R Λ (X := K i) hp
  exact Subsingleton.elim _ _

end Cover

end TauCeti.AlexanderSpanier
