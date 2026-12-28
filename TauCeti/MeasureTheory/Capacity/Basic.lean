/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.MeasurableSpace.PavingAnalytic.Basic

import TauCeti.Order.CountableSupClosed
import TauCeti.Order.SetDissipate
import TauCeti.Order.SupClosed
import TauCeti.Topology.Compactness.CompactSystem

/-!
# Choquet capacities for a paving and the capacitability theorem

A capacity for a paving `p` of `𝓧` is a monotone set function `m : Set 𝓧 → ℝ≥0∞` which is continuous
along increasing sequences of sets, and along decreasing sequences of sets of `p`. In this file,
finite and countable unions and intersections of sets of a paving are always those of nonempty
families. A set `s` is capacitable if `m s` is the supremum of `m t` over the sets `t ⊆ s` which are
countable intersections of sets of `p`.

Choquet's capacitability theorem states that, if `p` contains `∅` and is closed under binary unions
and intersections, every analytic set for `p` is capacitable. For its proof, write the analytic set
as the projection of a set `t` which is a countable intersection of countable unions of products
`A ×ˢ K`, with `K` in a compact system. The set function `s ↦ m (Prod.fst '' s)` is a capacity for
the finite unions of such products, `t` is capacitable for it, and the countable intersections of
finite unions of products project onto countable intersections of sets of `p`.

## Main definitions

* `TauCeti.Capacity p`: the capacities for the paving `p`.
* `TauCeti.Capacity.compFst`: the composition of a capacity with the projection `Prod.fst`.
* `TauCeti.IsCapacitable m s`: the set `s` is capacitable for the capacity `m`.

## Main statements

* `TauCeti.isCapacitable_of_mem_countableInfClosure_countableSupClosure`: if `p` is closed under
  binary unions and intersections, the nonempty countable intersections of nonempty countable unions
  of sets of `p` are capacitable.
* `TauCeti.IsCapacitable.fst`: if `p` contains `∅` and is closed under binary unions, and `q` is a
  compact system, the projection of a set which is capacitable for `TauCeti.Capacity.compFst m` is
  capacitable for `m`.
* `TauCeti.IsPavingAnalytic.isCapacitable`: **Choquet's capacitability theorem**. If `p` contains
  `∅` and is closed under binary unions and intersections, the analytic sets for `p` are
  capacitable.

## References

* S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*, CRC Press, 1992,
  Theorems 1.34 and 1.35.
* K. Bichteler, *Stochastic integration with jumps*, Cambridge University Press, 2002,
  Theorem A.5.8.
* PlanetMath, entries by user gel: *Choquet's capacitability theorem* and its proof,
  https://planetmath.org/choquetscapacitabilitytheorem and
  https://planetmath.org/proofofchoquetscapacitabilitytheorem
  (`TauCeti.isCapacitable_of_mem_countableInfClosure_countableSupClosure`,
  `TauCeti.IsPavingAnalyticFor.isCapacitable`, `TauCeti.IsPavingAnalytic.isCapacitable`);
  *extending a capacity to a Cartesian product* and its proof,
  https://planetmath.org/extendingacapacitytoacartesianproduct and
  https://planetmath.org/proofofextendingacapacitytoacartesianproduct
  (`TauCeti.Capacity.compFst`, `TauCeti.IsCapacitable.fst`).

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Choquet/Capacity.lean` by Rémy Degenne, with code by Yongxi Lin (from `Capacity` to
`IsPavingAnalytic.isCapacitable`).
-/

public section

open Set
open scoped ENNReal

namespace TauCeti

variable {𝓧 𝓚 : Type*} {p : Set (Set 𝓧)} {q : Set (Set 𝓚)} {s : Set 𝓧}

/-! ### Capacities -/

/-- A capacity for a paving `p` is a monotone set function which is continuous along increasing
sequences of sets, and along decreasing sequences of sets of `p`. -/
structure Capacity (p : Set (Set 𝓧)) where
  /-- The set function associated with a capacity. -/
  capacityOf : Set 𝓧 → ℝ≥0∞
  /-- A capacity is monotone. Use `TauCeti.Capacity.mono` instead. -/
  mono' (s t : Set 𝓧) (hst : s ⊆ t) : capacityOf s ≤ capacityOf t
  /-- A capacity is continuous along increasing sequences. Use `TauCeti.Capacity.map_iUnion`
  instead. -/
  capacityOf_iUnion (f : ℕ → Set 𝓧) (hf : Monotone f) :
    capacityOf (⋃ n, f n) = ⨆ n, capacityOf (f n)
  /-- A capacity is continuous along decreasing sequences of sets of the paving. Use
  `TauCeti.Capacity.map_iInter` instead. -/
  capacityOf_iInter (f : ℕ → Set 𝓧) (hf : Antitone f) (hfp : ∀ n, f n ∈ p) :
    capacityOf (⋂ n, f n) = ⨅ n, capacityOf (f n)

namespace Capacity

instance : FunLike (Capacity p) (Set 𝓧) ℝ≥0∞ where
  coe := capacityOf
  coe_injective m m' h := by cases m; cases m'; congr

/-- The coercion to a function of a capacity given by its fields is the set function. -/
@[simp]
theorem coe_mk (f : Set 𝓧 → ℝ≥0∞) (h_mono h_iUnion h_iInter) :
    ⇑(⟨f, h_mono, h_iUnion, h_iInter⟩ : Capacity p) = f := (rfl)

/-- The coercion of a capacity to a function is its underlying set function. -/
@[simp]
theorem capacityOf_eq_coe (m : Capacity p) : m.capacityOf = m := (rfl)

/-- Two capacities which agree on every set are equal. -/
@[ext]
theorem ext {m m' : Capacity p} (h : ∀ s, m s = m' s) : m = m' := DFunLike.ext _ _ h

/-- A capacity is monotone. -/
theorem mono (m : Capacity p) : Monotone m := m.mono'

/-- A capacity is continuous along increasing sequences of sets. -/
theorem map_iUnion (m : Capacity p) {f : ℕ → Set 𝓧} (hf : Monotone f) :
    m (⋃ n, f n) = ⨆ n, m (f n) :=
  m.capacityOf_iUnion f hf

/-- A capacity for `p` is continuous along decreasing sequences of sets of `p`. -/
theorem map_iInter (m : Capacity p) {f : ℕ → Set 𝓧} (hf : Antitone f) (hfp : ∀ n, f n ∈ p) :
    m (⋂ n, f n) = ⨅ n, m (f n) :=
  m.capacityOf_iInter f hf hfp

end Capacity

/-! ### Capacitable sets -/

/-- A set `s` is capacitable for a capacity `m` for the paving `p` if `m s` is the supremum of `m t`
over the sets `t ⊆ s` which are intersections of a nonempty countable family of sets of `p`. This is
stated as an approximation property; see `TauCeti.isCapacitable_iff_eq_iSup` for the supremum. -/
def IsCapacitable (m : Capacity p) (s : Set 𝓧) : Prop :=
  ∀ a < m s, ∃ t ∈ countableInfClosure p, t ⊆ s ∧ a ≤ m t

/-- The definition of capacitable sets. -/
theorem isCapacitable_iff {m : Capacity p} :
    IsCapacitable m s ↔ ∀ a < m s, ∃ t ∈ countableInfClosure p, t ⊆ s ∧ a ≤ m t := Iff.rfl

/-- A set `s` is capacitable for `m` if and only if `m s` is the supremum of `m t` over the sets
`t ⊆ s` which are intersections of a nonempty countable family of sets of the paving. -/
theorem isCapacitable_iff_eq_iSup {m : Capacity p} :
    IsCapacitable m s ↔ m s = ⨆ t ∈ countableInfClosure p, ⨆ _ : t ⊆ s, m t := by
  refine ⟨fun hs ↦ le_antisymm (le_of_forall_lt fun a ha ↦ ?_)
    (iSup₂_le fun t _ ↦ iSup_le fun hts ↦ m.mono hts), fun hs a ha ↦ ?_⟩
  · obtain ⟨b, hab, hb⟩ := exists_between ha
    obtain ⟨t, ht, hts, hbt⟩ := hs b hb
    exact hab.trans_le (hbt.trans (le_iSup₂_of_le t ht (le_iSup_of_le hts le_rfl)))
  · rw [hs] at ha
    simp only [lt_iSup_iff] at ha
    obtain ⟨t, ht, hts, hat⟩ := ha
    exact ⟨t, ht, hts, hat.le⟩

/-- The intersection of a nonempty countable family of sets of the paving is capacitable. -/
theorem isCapacitable_of_mem_countableInfClosure {m : Capacity p}
    (hs : s ∈ countableInfClosure p) : IsCapacitable m s :=
  fun _ ha ↦ ⟨s, hs, subset_rfl, ha.le⟩

/-- If `p` is closed under binary unions and intersections, then the intersection of a nonempty
countable family of sets, each the union of a nonempty countable family of sets of `p`, is
capacitable. -/
theorem isCapacitable_of_mem_countableInfClosure_countableSupClosure {m : Capacity p}
    (hp_inter : InfClosed p) (hp_union : SupClosed p)
    (hs : s ∈ countableInfClosure (countableSupClosure p)) : IsCapacitable m s := by
  intro a ha
  obtain ⟨B, hB, rfl⟩ := mem_countableInfClosure_iff_iInf.mp hs
  choose A hA hA_mono hAB using fun n ↦ hp_union.mem_countableSupClosure_iff_monotone.mp (hB n)
  obtain ⟨k, hk⟩ := exists_seq_lt_map_inter_dissipate (fun _ ↦ m.map_iUnion) hA_mono
    (fun n ↦ (iInf_le B n).trans (hAB n).ge) ha
  have hk_mem n : dissipate (fun i ↦ A i (k i)) n ∈ p := by
    induction n with
    | zero => simpa using hA 0 (k 0)
    | succ n ih => exact dissipate_succ (s := fun i ↦ A i (k i)) n ▸ hp_inter ih (hA _ _)
  refine ⟨⋂ n, A n (k n), iInf_mem_countableInfClosure fun n ↦ hA n (k n),
    iInf_mono fun n ↦ (le_iSup (A n) (k n)).trans (hAB n).le, ?_⟩
  rw [← iInter_dissipate, m.map_iInter antitone_dissipate hk_mem]
  exact le_iInf fun n ↦ (hk n).le.trans (m.mono inter_subset_right)

/-! ### Projections and Choquet's theorem -/

/-- The capacity `s ↦ m (Prod.fst '' s)` obtained from a capacity `m` for `p`, for the paving of
unions of nonempty finite families of products `A ×ˢ K` with `A ∈ p` and `K` in a compact system
`q`. The paving `p` is closed under binary unions, but it need not contain `∅`. -/
def Capacity.compFst (m : Capacity p) (hp_union : SupClosed p) (hq : IsCompactSystem q) :
    Capacity (supClosure (image2 (· ×ˢ ·) p q)) where
  capacityOf s := m (Prod.fst '' s)
  mono' _ _ hst := m.mono (image_mono hst)
  capacityOf_iUnion f hf := by
    rw [image_iUnion]
    exact m.map_iUnion fun _ _ hij ↦ image_mono (hf hij)
  capacityOf_iInter f hf hfp := by
    by_cases h : ∃ n, f n = ∅
    · -- the sequence is eventually empty
      obtain ⟨n, hn⟩ := h
      refine le_antisymm (le_iInf fun i ↦ m.mono (image_mono (iInter_subset f i))) ?_
      exact iInf_le_of_le n (m.mono (by simp [hn]))
    · rw [hq.fst_image_iInter hf hfp]
      refine m.map_iInter (fun _ _ hij ↦ image_mono (hf hij)) fun n ↦ ?_
      exact (hp_union.fst_image_mem_insert_empty_of_mem_supClosure_image2_prod
        (hfp n)).resolve_left fun hn ↦ h ⟨n, image_eq_empty.mp hn⟩

/-- The capacity `m.compFst` of a set is the capacity of its projection. -/
@[simp]
theorem Capacity.compFst_apply (m : Capacity p) (hp_union : SupClosed p)
    (hq : IsCompactSystem q) (t : Set (𝓧 × 𝓚)) :
    m.compFst hp_union hq t = m (Prod.fst '' t) := (rfl)

/-- If `p` contains `∅` and is closed under binary unions, and `q` is a compact system, the
projection of a set which is capacitable for `m.compFst` is capacitable for `m`. -/
theorem IsCapacitable.fst {m : Capacity p} (hp_empty : ∅ ∈ p) {hp_union : SupClosed p}
    {hq : IsCompactSystem q} {t : Set (𝓧 × 𝓚)} (ht : IsCapacitable (m.compFst hp_union hq) t) :
    IsCapacitable m (Prod.fst '' t) := by
  simp only [isCapacitable_iff, Capacity.compFst_apply] at ht ⊢
  intro a ha
  obtain ⟨u, hu, hut, hau⟩ := ht a ha
  exact ⟨Prod.fst '' u, fst_image_mem_countableInfClosure hp_empty hp_union hq hu,
    image_mono hut, hau⟩

/-- **Choquet's capacitability theorem**, for a set which is analytic with auxiliary space `𝓚`. -/
theorem IsPavingAnalyticFor.isCapacitable {m : Capacity p} (hp_empty : ∅ ∈ p)
    (hp_inter : InfClosed p) (hp_union : SupClosed p) (hs : IsPavingAnalyticFor p 𝓚 s) :
    IsCapacitable m s := by
  obtain ⟨q, hq, t, ht, rfl⟩ := isPavingAnalyticFor_iff.mp hs
  -- replace `q` by `infClosure q`, so that the products form a paving closed under intersections
  refine IsCapacitable.fst hp_empty (hp_union := hp_union) (hq := hq.infClosure) ?_
  refine isCapacitable_of_mem_countableInfClosure_countableSupClosure
    (hp_inter.image2_prod infClosed_infClosure).supClosure supClosed_supClosure ?_
  rw [prodSigmaDelta_def] at ht
  exact countableInfClosure_mono (countableSupClosure_mono
    ((image2_subset_left subset_infClosure).trans subset_supClosure)) ht

/-- **Choquet's capacitability theorem**. If the paving `p` contains `∅` and is closed under binary
unions and intersections, then every analytic set for `p` is capacitable for every capacity for
`p`. -/
theorem IsPavingAnalytic.isCapacitable {m : Capacity p} (hp_empty : ∅ ∈ p)
    (hp_inter : InfClosed p) (hp_union : SupClosed p) (hs : IsPavingAnalytic p s) :
    IsCapacitable m s :=
  (isPavingAnalytic_iff.mp hs).isCapacitable hp_empty hp_inter hp_union

end TauCeti
