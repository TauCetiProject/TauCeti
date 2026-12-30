/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.ModelTheory.OMinimal.Cell.Basic
public import TauCeti.ModelTheory.OMinimal.RealExpansion
import Mathlib.Analysis.Convex.Basic
import TauCeti.ModelTheory.OMinimal.Cell.Chart
import TauCeti.ModelTheory.OMinimal.Cell.Decomposition.Existence
import TauCeti.ModelTheory.OMinimal.Connected
import TauCeti.ModelTheory.OMinimal.CurveSelection
import TauCeti.Topology.Connected.OverlapChain
import TauCeti.Topology.Order.ExtendIoo

/-!
# Definable path connectedness and real o-minimal exports

Let `S` be an o-minimal structure on a conditionally complete densely ordered field `R` equipped
with the order topology in which addition and multiplication are definable. Then every cell is
definably path connected (`TauCeti.OMinimalStructure.IsCell.exists_definableMapOn_Icc`), and by
combining this with curve selection every connected definable set is definably path connected
(`TauCeti.OMinimalStructure.Definable.exists_definableMapOn_Icc_of_isPreconnected`).

Over `ℝ`, these results together with the connected-component and uniform fibre-bound theorems from
`TauCeti/ModelTheory/OMinimal/Connected.lean` are exported directly in the namespace
`FirstOrder.Language.IsOMinimalExpansion` for any first-order o-minimal expansion of the real field.

## Main results

* `TauCeti.OMinimalStructure.IsCell.exists_definableMapOn_Icc`: cells are definably path
  connected.
* `TauCeti.OMinimalStructure.Definable.exists_definableMapOn_Icc_of_isPreconnected`: connected
  definable sets are definably path connected.
* `FirstOrder.Language.IsOMinimalExpansion.definable_connectedComponentIn`,
  `FirstOrder.Language.IsOMinimalExpansion.finite_image_connectedComponentIn`,
  `FirstOrder.Language.IsOMinimalExpansion.finite_connectedComponents`,
  `FirstOrder.Language.IsOMinimalExpansion.exists_ncard_image_connectedComponentIn_fiber_le`,
  `FirstOrder.Language.IsOMinimalExpansion.exists_natCard_connectedComponents_fiber_le`:
  connected components and uniform fibre bounds for o-minimal expansions of `ℝ`.
* `FirstOrder.Language.IsOMinimalExpansion.exists_definableMap_Icc_of_isPreconnected`,
  `FirstOrder.Language.IsOMinimalExpansion.isPathConnected_of_isConnected`: definable path
  connectedness and path connectedness for o-minimal expansions of `ℝ`.

## References

* L. van den Dries and C. Miller, *Geometric categories and o-minimal structures*, Duke Math. J. 84
  (1996), 497–540, §§4.3, 4.4, 4.6.
* L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
  Note Series 248, Cambridge University Press, 1998, Chapter 3 and Chapter 6.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.OMinimalStructure

/-! ### Definable paths -/

section Paths

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [TopologicalSpace R] [OrderTopology R] {S : OMinimalStructure R} {n d : ℕ}

/-- A definable continuous path on `[0, 1]`. -/
private abbrev IsDefinablePath (S : OMinimalStructure R) (C : Set (Fin n → R))
    (a b : Fin n → R) (γ : R → Fin n → R) : Prop :=
  S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Icc 0 1} ∧
    ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) C ∧ γ 0 = a ∧ γ 1 = b

private theorem definablePath_symm (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    (hmul : S.Definable 3 {x | x 2 = x 0 * x 1}) {C : Set (Fin n → R)} {a b : Fin n → R}
    {γ : R → Fin n → R} (hγ : IsDefinablePath S C a b γ) :
    IsDefinablePath S C b a (fun t => γ (1 + (-1) * t)) := by
  have hmap : MapsTo (fun t : R => 1 + (-1) * t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have haff : S.DefinableMapOn (fun t : Fin 1 → R => fun _ : Fin 1 => 1 + (-1) * t 0)
      {t | t 0 ∈ Icc 0 1} :=
    definableFunOn_def.mp
      (definableFunOn_affine hadd hmul (S.definable_setOf_mem_Icc 0 0 1) 0 1 (-1))
  refine ⟨hγ.1.comp haff (fun _ ht => hmap ht),
    hγ.2.1.comp (by fun_prop) hmap, hγ.2.2.1.comp hmap, ?_, ?_⟩
  · simpa using hγ.2.2.2.2
  · simpa using hγ.2.2.2.1

private theorem definablePath_trans (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    (hmul : S.Definable 3 {x | x 2 = x 0 * x 1}) {C : Set (Fin n → R)} {a b c : Fin n → R}
    {γ₁ γ₂ : R → Fin n → R} (h₁ : IsDefinablePath S C a b γ₁) (h₂ : IsDefinablePath S C b c γ₂) :
    IsDefinablePath S C a c (fun t => if t ≤ (2 : R)⁻¹ then γ₁ (2 * t) else γ₂ (2 * t + (-1))) := by
  let γ : R → Fin n → R := fun t => if t ≤ (2 : R)⁻¹ then γ₁ (2 * t) else γ₂ (2 * t + (-1))
  have hhalf_pos : (0 : R) ≤ (2 : R)⁻¹ := by norm_num
  have hhalf_le : (2 : R)⁻¹ ≤ 1 := by norm_num
  have hm₁ : MapsTo (fun t : R => 2 * t) (Icc 0 (2 : R)⁻¹) (Icc 0 1) := fun _ ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hm₂ : MapsTo (fun t : R => 2 * t + (-1)) (Icc (2 : R)⁻¹ 1) (Icc 0 1) := fun _ ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdef₁ : S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Icc 0 (2 : R)⁻¹} :=
    (h₁.1.comp (definableFunOn_def.mp
      (definableFunOn_affine hadd hmul (S.definable_setOf_mem_Icc 0 0 (2 : R)⁻¹) 0 0 2))
      (fun _ ht => by simpa using hm₁ ht)).congr fun _ ht => by simp [γ, ht.2]
  have hdef₂ : S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Ioc (2 : R)⁻¹ 1} :=
    (h₂.1.comp (definableFunOn_def.mp
      (definableFunOn_affine hadd hmul (S.definable_setOf_mem_Ioc 0 (2 : R)⁻¹ 1) 0 (-1) 2))
      (fun _ ht => by simpa [add_comm] using hm₂ ⟨ht.1.le, ht.2⟩)).congr fun _ ht => by
        simp [γ, not_le_of_gt ht.1, add_comm]
  have hcont₂ : ContinuousOn γ (Icc (2 : R)⁻¹ 1) :=
    (h₂.2.1.comp (by fun_prop) hm₂).congr fun t ht => by
      by_cases hle : t ≤ (2 : R)⁻¹
      · have heq : t = (2 : R)⁻¹ := hle.antisymm ht.1
        subst heq; norm_num [γ, h₁.2.2.2.2, h₂.2.2.2.1]
      · simp [γ, hle]
  have hIcc_eq : {t : Fin 1 → R | t 0 ∈ Icc 0 1} =
      {t | t 0 ∈ Icc 0 (2 : R)⁻¹} ∪ {t | t 0 ∈ Ioc (2 : R)⁻¹ 1} := by
    change (fun t : Fin 1 → R => t 0) ⁻¹' Icc 0 1 =
      (fun t : Fin 1 → R => t 0) ⁻¹' Icc 0 (2 : R)⁻¹ ∪
        (fun t : Fin 1 → R => t 0) ⁻¹' Ioc (2 : R)⁻¹ 1
    rw [← preimage_union, Icc_union_Ioc_eq_Icc hhalf_pos hhalf_le]
  have hU : Icc (0 : R) 1 = Icc 0 (2 : R)⁻¹ ∪ Icc (2 : R)⁻¹ 1 :=
    (Icc_union_Icc_eq_Icc hhalf_pos hhalf_le).symm
  refine ⟨hIcc_eq ▸ hdef₁.union hdef₂,
    hU ▸ ((h₁.2.1.comp (by fun_prop) hm₁).congr fun _ ht => by simp [ht.2]).union_of_isClosed
      hcont₂ isClosed_Icc isClosed_Icc,
    fun t ht => by
      by_cases hle : t ≤ (2 : R)⁻¹
      · simp only [hle, ↓reduceIte]; exact h₁.2.2.1 (hm₁ ⟨ht.1, hle⟩)
      · simp only [hle, ↓reduceIte]; exact h₂.2.2.1 (hm₂ ⟨le_of_not_ge hle, ht.2⟩),
    by norm_num [γ, h₁.2.2.2.1], by norm_num [γ, h₂.2.2.2.2]⟩

omit [IsStrictOrderedRing R] [OrderTopology R] in
private theorem definablePath_const (S : OMinimalStructure R) {C : Set (Fin n → R)}
    {a : Fin n → R} (ha : a ∈ C) : IsDefinablePath S C a a (fun _ => a) :=
  ⟨definableMapOn_const (S.definable_setOf_mem_Icc 0 0 1) a, continuousOn_const,
    fun _ _ => ha, rfl, rfl⟩

private theorem definablePath_vertical (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    (hmul : S.Definable 3 {x | x 2 = x 0 * x 1}) {C : Set (Fin (n + 1) → R)}
    {y : Fin n → R} (hord : {t : R | Fin.cons t y ∈ C}.OrdConnected)
    {u v : R} (hu : Fin.cons u y ∈ C) (hv : Fin.cons v y ∈ C) :
    IsDefinablePath S C (Fin.cons u y) (Fin.cons v y)
      (fun t => Fin.cons (u + (v + (-1) * u) * t) y) := by
  have hIcc := S.definable_setOf_mem_Icc (n := 1) 0 0 1
  have hhead : S.DefinableFunOn (fun t : Fin 1 → R => u + (v + (-1) * u) * t 0)
      {t | t 0 ∈ Icc 0 1} := definableFunOn_affine hadd hmul hIcc 0 u (v + (-1) * u)
  have htail : S.DefinableMapOn (fun _ : Fin 1 → R => y) {t | t 0 ∈ Icc 0 1} :=
    definableMapOn_const hIcc y
  refine ⟨hhead.definableMapOn_finCons htail, by fun_prop, fun t ht => ?_, by simp, by simp⟩
  have hmem := (hord.convex (𝕜 := R)).add_smul_sub_mem hu hv ht
  simpa only [mem_ofPred_eq, show u + t • (v - u) = u + (v + (-1) * u) * t by
    rw [smul_eq_mul]; ring] using hmem

private theorem IsCell.exists_definablePath_of_open
    (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) (hmul : S.Definable 3 {x | x 2 = x 0 * x 1})
    {C : Set (Fin d → R)} (h : S.IsCell d d C) {a b : Fin d → R} (ha : a ∈ C) (hb : b ∈ C) :
    ∃ γ : R → Fin d → R, IsDefinablePath S C a b γ := by
  induction d with
  | zero =>
    have heq : a = b := Subsingleton.elim a b
    subst heq
    exact ⟨fun _ => a, definablePath_const S ha⟩
  | succ d ih =>
    cases h with
    | graph _ hD _ _ => exfalso; have := hD.dim_le; omega
    | @band _ _ D l u hD hl hu hlu =>
      obtain ⟨s, hs, hsc, hsband⟩ := exists_band_section hadd hmul hD.definable hl hu hlu
      obtain ⟨δ, hδ⟩ := ih hD ha.1 hb.1
      let C : Set (Fin (d + 1) → R) := {x | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧
        ∀ g ∈ u, x 0 < g (Fin.tail x)}
      have hcell : S.IsCell (d + 1) (d + 1) C := IsCell.band l u hD hl hu hlu
      have hs_mem {y : Fin d → R} (hy : y ∈ D) : Fin.cons (s y) y ∈ C :=
        ⟨by simpa using hy, by simpa using (hsband y hy).1, by simpa using (hsband y hy).2⟩
      have hγ₁ := definablePath_vertical hadd hmul
        (hcell.ordConnected_setOf_cons_mem (Fin.tail a))
        (by rw [Fin.cons_self_tail]; exact ha) (hs_mem ha.1)
      rw [Fin.cons_self_tail] at hγ₁
      have hγ₂ : IsDefinablePath S C (Fin.cons (s (Fin.tail a)) (Fin.tail a))
          (Fin.cons (s (Fin.tail b)) (Fin.tail b)) (fun t => Fin.cons (s (δ t)) (δ t)) := by
        refine ⟨(hs.comp hδ.1 (fun _ ht => hδ.2.2.1 ht)).definableMapOn_finCons hδ.1,
          (hsc.comp hδ.2.1 hδ.2.2.1).finCons (π := fun _ => R) hδ.2.1,
          fun t ht => hs_mem (hδ.2.2.1 ht), by simp [hδ.2.2.2.1], by simp [hδ.2.2.2.2]⟩
      have hγ₃ := definablePath_vertical hadd hmul
        (hcell.ordConnected_setOf_cons_mem (Fin.tail b))
        (hs_mem hb.1) (by rw [Fin.cons_self_tail]; exact hb)
      rw [Fin.cons_self_tail] at hγ₃
      exact ⟨_, definablePath_trans hadd hmul (definablePath_trans hadd hmul hγ₁ hγ₂) hγ₃⟩

/-- **Cells are definably path connected.** Over an ordered field carrying an o-minimal structure
in which addition and multiplication are definable, any two points of a cell are joined by a
continuous definable path `γ : [0, 1] → C`. -/
theorem IsCell.exists_definableMapOn_Icc (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    (hmul : S.Definable 3 {x | x 2 = x 0 * x 1}) {C : Set (Fin n → R)} (h : S.IsCell n d C)
    {a b : Fin n → R} (ha : a ∈ C) (hb : b ∈ C) :
    ∃ γ : R → Fin n → R,
      S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Icc 0 1} ∧
        ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) C ∧ γ 0 = a ∧ γ 1 = b := by
  obtain ⟨ι, -, hopen, -, g, hg, hgc, hgC⟩ := h.exists_isOpen_image_comp
  obtain ⟨δ, hδ⟩ := hopen.exists_definablePath_of_open hadd hmul
    (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  have hmaps : MapsTo g ((fun x => x ∘ ι) '' C) C := LeftInvOn.mapsTo hgC (surjOn_image _ _)
  exact ⟨fun t => g (δ t), hg.comp hδ.1 (fun _ ht => hδ.2.2.1 ht), hgc.comp hδ.2.1 hδ.2.2.1,
    hmaps.comp hδ.2.2.1, by simp [hδ.2.2.2.1, hgC a ha], by simp [hδ.2.2.2.2, hgC b hb]⟩

private theorem exists_definablePath_of_mem_closure (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    {D : Set (Fin n → R)} (hD : S.Definable n D) {p : Fin n → R} (hp : p ∈ closure D) :
    ∃ q ∈ D, ∃ γ : R → Fin n → R, IsDefinablePath S (insert p D) p q γ := by
  obtain ⟨ε, hε, η, hηdef, hηcont, hηmaps, hηtend⟩ := exists_tendsto_of_mem_closure hadd hD hp
  let c : R := min ((2 : R)⁻¹ * ε) 1
  have hcpos : 0 < c := lt_min (mul_pos (by norm_num) hε) zero_lt_one
  have hcε : c < ε := (min_le_left _ _).trans_lt (by linarith)
  have hcle : c ≤ 1 := min_le_right _ _
  let γ : R → Fin n → R := extendIoo 0 c p (η c) η
  have h0def : S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 = 0} :=
    (definableMapOn_const (S.definable_setOf_eq_const 0 0) p).congr fun t ht =>
      (extendIoo_apply_of_le_left (show t 0 ≤ 0 from ht.le)).symm
  have h1def : S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Ioc 0 c} :=
    (hηdef.mono (S.definable_setOf_mem_Ioc 0 0 c) fun _ ht => ⟨ht.1, ht.2.trans_lt hcε⟩).congr
      fun t ht => by
        rcases ht.2.eq_or_lt with htc | htc
        · simp only [γ, htc, extendIoo_apply_of_left_lt_of_right_le hcpos le_rfl]
        · exact (extendIoo_apply_of_mem_Ioo ⟨ht.1, htc⟩).symm
  have h2def : S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Ioc c 1} :=
    (definableMapOn_const (S.definable_setOf_mem_Ioc 0 c 1) (η c)).congr fun t ht =>
      (extendIoo_apply_of_left_lt_of_right_le (hcpos.trans ht.1) ht.1.le).symm
  have hIcc_eq : {t : Fin 1 → R | t 0 ∈ Icc 0 1} =
      ({t | t 0 = 0} ∪ {t | t 0 ∈ Ioc 0 c}) ∪ {t | t 0 ∈ Ioc c 1} := by
    change (fun t : Fin 1 → R => t 0) ⁻¹' Icc 0 1 =
      ((fun t : Fin 1 → R => t 0) ⁻¹' {0} ∪ (fun t : Fin 1 → R => t 0) ⁻¹' Ioc 0 c) ∪
        (fun t : Fin 1 → R => t 0) ⁻¹' Ioc c 1
    rw [← preimage_union, ← preimage_union, union_comm {0}, Ioc_union_left hcpos.le,
      Icc_union_Ioc_eq_Icc hcpos.le hcle]
  have hleft : ContinuousOn γ (Icc 0 c) :=
    continuousOn_Icc_extendIoo (hηcont.mono (Ioo_subset_Ioo_right hcε.le)) hηtend
      ((hηcont.continuousAt (Ioo_mem_nhds hcpos hcε)).tendsto.mono_left nhdsWithin_le_nhds)
  have hright : ContinuousOn γ (Icc c 1) :=
    continuousOn_const.congr fun _ ht =>
      extendIoo_apply_of_left_lt_of_right_le (hcpos.trans_le ht.1) ht.1
  have hU : Icc (0 : R) 1 = Icc 0 c ∪ Icc c 1 := (Icc_union_Icc_eq_Icc hcpos.le hcle).symm
  refine ⟨η c, hηmaps ⟨hcpos, hcε⟩, γ, hIcc_eq ▸ (h0def.union h1def).union h2def,
    hU ▸ hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc, fun t _ => ?_,
    extendIoo_apply_of_le_left le_rfl,
    extendIoo_apply_of_left_lt_of_right_le (hcpos.trans_le hcle) hcle⟩
  by_cases h0 : t ≤ 0
  · simp only [γ, extendIoo_apply_of_le_left h0, mem_insert_iff, true_or]
  · by_cases hc : c ≤ t
    · simp only [γ, extendIoo_apply_of_left_lt_of_right_le (lt_of_not_ge h0) hc]
      exact .inr (hηmaps ⟨hcpos, hcε⟩)
    · simp only [γ, extendIoo_apply_of_mem_Ioo ⟨lt_of_not_ge h0, lt_of_not_ge hc⟩]
      exact .inr (hηmaps ⟨lt_of_not_ge h0, (lt_of_not_ge hc).trans hcε⟩)

private theorem exists_definablePath_of_closure_adj
    (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) (hmul : S.Definable 3 {x | x 2 = x 0 * x 1})
    {A B X : Set (Fin n → R)} (hA : S.Definable n A) (hB : S.Definable n B)
    (hAX : A ⊆ X) (hBX : B ⊆ X) (hadj : (A ∩ closure B).Nonempty ∨ (B ∩ closure A).Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ γ : R → Fin n → R, IsDefinablePath S X x y γ := by
  rcases hadj with ⟨p, hpA, hpB⟩ | ⟨p, hpB, hpA⟩
  · obtain ⟨q, hqB, γ, hγ⟩ := exists_definablePath_of_mem_closure hadd hB hpB
    exact ⟨p, hpA, q, hqB, γ, hγ.1, hγ.2.1,
      hγ.2.2.1.mono_right (insert_subset (hAX hpA) hBX), hγ.2.2.2⟩
  · obtain ⟨q, hqA, γ, hγ⟩ := exists_definablePath_of_mem_closure hadd hA hpA
    have hsym := definablePath_symm hadd hmul hγ
    exact ⟨q, hqA, p, hpB, _, hsym.1, hsym.2.1,
      hsym.2.2.1.mono_right (insert_subset (hBX hpB) hAX), hsym.2.2.2⟩

/-- **Connected definable sets are definably path connected.** Over an ordered field carrying an
o-minimal structure in which addition and multiplication are definable, any two points of a
connected definable set `X` are joined by a continuous definable path `γ : [0, 1] → X`. -/
theorem Definable.exists_definableMapOn_Icc_of_isPreconnected
    (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) (hmul : S.Definable 3 {x | x 2 = x 0 * x 1})
    {X : Set (Fin n → R)} (hX : S.Definable n X) (hXc : IsPreconnected X)
    {a b : Fin n → R} (ha : a ∈ X) (hb : b ∈ X) :
    ∃ γ : R → Fin n → R,
      S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Icc 0 1} ∧
        ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) X ∧ γ 0 = a ∧ γ 1 = b := by
  obtain ⟨𝒟, h𝒟, hsub⟩ := S.exists_isCellDecomposition fun _ : Unit => hX
  let 𝒟₀ : Set (Set (Fin n → R)) := {C ∈ 𝒟 | C ⊆ X}
  have hcover : ⋃₀ 𝒟₀ = X := h𝒟.sUnion_sep_subset fun C hC => hsub C hC ()
  obtain ⟨Ca, hCa, haCa⟩ := mem_sUnion.1 (hcover.symm ▸ ha)
  obtain ⟨Cb, hCb, hbCb⟩ := mem_sUnion.1 (hcover.symm ▸ hb)
  have hchain :=
    (h𝒟.finite.subset (sep_subset _ _)).reflTransGen_closure_inter_of_isPreconnected_sUnion
      (hcover.symm ▸ hXc) hCa hCb ⟨a, haCa⟩ ⟨b, hbCb⟩
  have hjoinCell {A : Set (Fin n → R)} (hA : A ∈ 𝒟₀) {x y : Fin n → R} (hx : x ∈ A) (hy : y ∈ A) :
      ∃ γ : R → Fin n → R, IsDefinablePath S X x y γ := by
    obtain ⟨_, hd⟩ := h𝒟.exists_isCell hA.1
    obtain ⟨γ, hγ1, hγ2, hγ3, hγ4, hγ5⟩ := hd.exists_definableMapOn_Icc hadd hmul hx hy
    exact ⟨γ, hγ1, hγ2, hγ3.mono_right hA.2, hγ4, hγ5⟩
  have hwalk : ∀ {C : Set (Fin n → R)},
      Relation.ReflTransGen (fun A B => A ∈ 𝒟₀ ∧ B ∈ 𝒟₀ ∧
        ((A ∩ closure B).Nonempty ∨ (B ∩ closure A).Nonempty)) Ca C →
      ∀ y ∈ C, ∃ γ : R → Fin n → R, IsDefinablePath S X a y γ := by
    intro C hC
    induction hC with
    | refl => exact fun _ hy => hjoinCell hCa haCa hy
    | @tail B C _ hBC ih =>
      intro y hyC
      obtain ⟨x, hxB, z, hzC, γ₁, hγ₁⟩ := exists_definablePath_of_closure_adj hadd hmul
        (h𝒟.definable hBC.1.1) (h𝒟.definable hBC.2.1.1) hBC.1.2 hBC.2.1.2 hBC.2.2
      obtain ⟨γ₀, hγ₀⟩ := ih x hxB
      obtain ⟨γ₂, hγ₂⟩ := hjoinCell hBC.2.1 hzC hyC
      exact ⟨_, definablePath_trans hadd hmul (definablePath_trans hadd hmul hγ₀ hγ₁) hγ₂⟩
  exact hwalk hchain b hbCb

end Paths

end TauCeti.OMinimalStructure

/-! ### Exports for first-order o-minimal expansions of `ℝ` -/

namespace FirstOrder.Language.IsOMinimalExpansion

open FirstOrder FirstOrder.Language TauCeti

variable {L : Language} [L.Structure ℝ] {m n : ℕ}

/-- Every connected component of a definable subset of `ℝⁿ` is definable. -/
theorem definable_connectedComponentIn (hL : L.IsOMinimalExpansion) {A : Set (Fin n → ℝ)}
    (hA : (univ : Set ℝ).Definable L A) (x : Fin n → ℝ) :
    (univ : Set ℝ).Definable L (connectedComponentIn A x) :=
  hL.definable_toOMinimalStructure_iff.1 <|
    (hL.definable_toOMinimalStructure_iff.2 hA).connectedComponentIn x

/-- A definable subset of `ℝⁿ` has only finitely many distinct connected components. -/
theorem finite_image_connectedComponentIn (hL : L.IsOMinimalExpansion) {A : Set (Fin n → ℝ)}
    (hA : (univ : Set ℝ).Definable L A) : (connectedComponentIn A '' A).Finite :=
  (hL.definable_toOMinimalStructure_iff.2 hA).finite_image_connectedComponentIn

/-- A definable subset of `ℝⁿ` has finitely many connected components. -/
theorem finite_connectedComponents (hL : L.IsOMinimalExpansion) {A : Set (Fin n → ℝ)}
    (hA : (univ : Set ℝ).Definable L A) : Finite (ConnectedComponents A) :=
  (hL.definable_toOMinimalStructure_iff.2 hA).finite_connectedComponents

/-- **Uniform component bound for fibres** in an o-minimal expansion of `ℝ`. -/
theorem exists_ncard_image_connectedComponentIn_fiber_le (hL : L.IsOMinimalExpansion)
    {A : Set (Fin (m + n) → ℝ)} (hA : (univ : Set ℝ).Definable L A) :
    ∃ N : ℕ, ∀ x : Fin m → ℝ,
      (connectedComponentIn {y : Fin n → ℝ | Fin.append x y ∈ A} ''
        {y : Fin n → ℝ | Fin.append x y ∈ A}).ncard ≤ N :=
  (hL.definable_toOMinimalStructure_iff.2 hA).exists_ncard_image_connectedComponentIn_fiber_le

/-- **Uniform component bound for fibres** in an o-minimal expansion of `ℝ`, stated with
`Nat.card (ConnectedComponents _)`. -/
theorem exists_natCard_connectedComponents_fiber_le (hL : L.IsOMinimalExpansion)
    {A : Set (Fin (m + n) → ℝ)} (hA : (univ : Set ℝ).Definable L A) :
    ∃ N : ℕ, ∀ x : Fin m → ℝ,
      Nat.card (ConnectedComponents {y : Fin n → ℝ | Fin.append x y ∈ A}) ≤ N :=
  (hL.definable_toOMinimalStructure_iff.2 hA).exists_natCard_connectedComponents_fiber_le

/-- **Connected definable sets are definably path connected** in any o-minimal expansion of `ℝ`:
any two points of a connected definable set `X ⊆ ℝⁿ` are joined by a continuous path `[0, 1] → X`
extending to a map definable with real parameters in `L`. -/
theorem exists_definableMap_Icc_of_isPreconnected (hL : L.IsOMinimalExpansion)
    {X : Set (Fin n → ℝ)} (hX : (univ : Set ℝ).Definable L X) (hXc : IsPreconnected X)
    {a b : Fin n → ℝ} (ha : a ∈ X) (hb : b ∈ X) :
    ∃ γ : ℝ → Fin n → ℝ,
      (univ : Set ℝ).DefinableMap L (fun t : Fin 1 → ℝ => γ (t 0)) ∧
        ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) X ∧ γ 0 = a ∧ γ 1 = b := by
  let S := hL.toOMinimalStructure
  obtain ⟨γ, hγdef, hγcont, hγmaps, hγ0, hγ1⟩ :=
    OMinimalStructure.Definable.exists_definableMapOn_Icc_of_isPreconnected
      hL.definable_add_toOMinimalStructure hL.definable_mul_toOMinimalStructure
      (hL.definable_toOMinimalStructure_iff.2 hX) hXc ha hb
  have hex : ∀ i : Fin n, ∃ g : ℝ → ℝ, S.DefinableFunOn (fun t : Fin 1 → ℝ => g (t 0)) univ ∧
      EqOn g (fun t => γ t i) (Icc 0 1) := fun i =>
    (hγdef.definableFunOn_apply i).exists_eqOn_univ_one
  choose g hgdef hgeq using hex
  refine ⟨fun t i => g i t, fun i => hL.definableFunOn_univ_toOMinimalStructure_iff.mp (hgdef i),
    ?_, ?_, ?_, ?_⟩
  · exact hγcont.congr fun t ht => funext fun i => hgeq i ht
  · intro t ht
    have h : (fun i => g i t) = γ t := funext fun i => hgeq i ht
    simpa [h] using hγmaps ht
  · exact funext fun i => (hgeq i ⟨le_rfl, zero_le_one⟩).trans (congrFun hγ0 i)
  · exact funext fun i => (hgeq i ⟨zero_le_one, le_rfl⟩).trans (congrFun hγ1 i)

/-- Every connected definable subset of `ℝⁿ` in an o-minimal expansion of `ℝ` is path connected. -/
theorem isPathConnected_of_isConnected (hL : L.IsOMinimalExpansion) {X : Set (Fin n → ℝ)}
    (hX : (univ : Set ℝ).Definable L X) (hXc : IsConnected X) : IsPathConnected X := by
  obtain ⟨a, ha⟩ := hXc.nonempty
  refine ⟨a, ha, fun {b} hb => ?_⟩
  obtain ⟨γ, -, hγcont, hγmaps, hγ0, hγ1⟩ :=
    hL.exists_definableMap_Icc_of_isPreconnected hX hXc.isPreconnected ha hb
  exact JoinedIn.ofLine hγcont hγ0 hγ1 hγmaps.image_subset

end FirstOrder.Language.IsOMinimalExpansion
