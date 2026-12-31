/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import TauCeti.ModelTheory.OMinimal.Cell.Basic
public import TauCeti.ModelTheory.OMinimal.RealExpansion
import TauCeti.ModelTheory.OMinimal.Cell.Chart
import TauCeti.ModelTheory.OMinimal.Cell.Decomposition.Existence
import TauCeti.ModelTheory.OMinimal.CurveSelection
import TauCeti.ModelTheory.OMinimal.OrderedGroup
import TauCeti.Order.Interval.Set.Piecewise
import TauCeti.Topology.Connected.OverlapChain
import TauCeti.Topology.Order.ExtendIoo
import TauCeti.Topology.Order.Interval.Basic

/-!
# Definable path connectedness

Let `S` be an o-minimal structure on a linearly ordered field `R` equipped with the order topology
in which addition and the restriction of every fixed scalar multiplication to `[0, 1]` are
definable. Then every cell is definably path connected
(`TauCeti.OMinimalStructure.IsCell.exists_isDefinablePath`), and by combining this with curve
selection every definably connected definable set is definably path connected
(`TauCeti.OMinimalStructure.Definable.exists_isDefinablePath`).

Over `ℝ`, the connected-definable-set results are exported directly in the namespace
`FirstOrder.Language.IsOMinimalExpansion` for any first-order o-minimal expansion of the real field.

## Main definitions

* `TauCeti.OMinimalStructure.IsDefinablePath`: a continuous definable path `γ : [0, 1] → C` from
  `a` to `b`.

## Main results

* `TauCeti.OMinimalStructure.isDefinablePath_def`: defining equivalence for `IsDefinablePath`.
* `TauCeti.OMinimalStructure.IsDefinablePath.mono`: enlarging the target set preserves definable
  paths.
* `TauCeti.OMinimalStructure.IsDefinablePath.map`: pushing forward a definable path along a
  continuous definable map yields a definable path.
* `TauCeti.OMinimalStructure.isDefinablePath_const`: constant paths are definable paths.
* `TauCeti.OMinimalStructure.IsDefinablePath.symm`: reversing a definable path preserves
  definability when addition is definable.
* `TauCeti.OMinimalStructure.IsDefinablePath.trans`: concatenating two definable paths preserves
  definability when addition is definable.
* `TauCeti.OMinimalStructure.IsCell.exists_isDefinablePath`: cells are definably path connected.
* `TauCeti.OMinimalStructure.Definable.exists_isDefinablePath`: definably connected definable
  sets are definably path connected.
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

section DefinablePath

variable {R : Type*} [LinearOrder R] [Zero R] [One R] [TopologicalSpace R]
  {S : OMinimalStructure R} {n : ℕ}

/-- A definable continuous path `γ : [0, 1] → C` from `a` to `b` in an o-minimal structure `S`. -/
def IsDefinablePath (S : OMinimalStructure R) (C : Set (Fin n → R))
    (a b : Fin n → R) (γ : R → Fin n → R) : Prop :=
  S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Icc 0 1} ∧
    ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) C ∧ γ 0 = a ∧ γ 1 = b

/-- Characterization of `IsDefinablePath` by its defining conditions. -/
theorem isDefinablePath_def {C : Set (Fin n → R)} {a b : Fin n → R} {γ : R → Fin n → R} :
    S.IsDefinablePath C a b γ ↔
      S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Icc 0 1} ∧
        ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) C ∧ γ 0 = a ∧ γ 1 = b :=
  Iff.rfl

/-- A definable path is definable as a map on `{t | t 0 ∈ [0, 1]}`. -/
theorem IsDefinablePath.definableMapOn {C : Set (Fin n → R)} {a b : Fin n → R}
    {γ : R → Fin n → R} (hγ : S.IsDefinablePath C a b γ) :
    S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Icc 0 1} :=
  hγ.1

/-- A definable path is continuous on `[0, 1]`. -/
theorem IsDefinablePath.continuousOn {C : Set (Fin n → R)} {a b : Fin n → R}
    {γ : R → Fin n → R} (hγ : S.IsDefinablePath C a b γ) : ContinuousOn γ (Icc 0 1) :=
  hγ.2.1

/-- A definable path maps `[0, 1]` into its target set. -/
theorem IsDefinablePath.mapsTo {C : Set (Fin n → R)} {a b : Fin n → R}
    {γ : R → Fin n → R} (hγ : S.IsDefinablePath C a b γ) : MapsTo γ (Icc 0 1) C :=
  hγ.2.2.1

/-- A definable path starts at its left endpoint. -/
theorem IsDefinablePath.apply_zero {C : Set (Fin n → R)} {a b : Fin n → R}
    {γ : R → Fin n → R} (hγ : S.IsDefinablePath C a b γ) : γ 0 = a :=
  hγ.2.2.2.1

/-- A definable path ends at its right endpoint. -/
theorem IsDefinablePath.apply_one {C : Set (Fin n → R)} {a b : Fin n → R}
    {γ : R → Fin n → R} (hγ : S.IsDefinablePath C a b γ) : γ 1 = b :=
  hγ.2.2.2.2

/-- Enlarging the target set preserves definable paths. -/
theorem IsDefinablePath.mono {C D : Set (Fin n → R)} {a b : Fin n → R}
    {γ : R → Fin n → R} (hγ : S.IsDefinablePath C a b γ) (hCD : C ⊆ D) :
    S.IsDefinablePath D a b γ :=
  ⟨hγ.1, hγ.2.1, hγ.2.2.1.mono_right hCD, hγ.2.2.2⟩

/-- Pushing forward a definable path along a continuous definable map yields a definable path. -/
theorem IsDefinablePath.map {m : ℕ} {C : Set (Fin n → R)} {D : Set (Fin m → R)}
    {f : (Fin n → R) → Fin m → R} {a b : Fin n → R} {γ : R → Fin n → R}
    (hγ : S.IsDefinablePath C a b γ) (hf : S.DefinableMapOn f C) (hfc : ContinuousOn f C)
    (hmaps : MapsTo f C D) :
    S.IsDefinablePath D (f a) (f b) (f ∘ γ) :=
  ⟨hf.comp hγ.1 (fun _ ht => hγ.2.2.1 ht), hfc.comp hγ.2.1 hγ.2.2.1,
    hmaps.comp hγ.2.2.1, congrArg f hγ.2.2.2.1, congrArg f hγ.2.2.2.2⟩

/-- The constant path at a point of `C` is a definable path in `C`. -/
theorem isDefinablePath_const (S : OMinimalStructure R) {C : Set (Fin n → R)}
    {a : Fin n → R} (ha : a ∈ C) : S.IsDefinablePath C a a (fun _ => a) :=
  ⟨definableMapOn_const (S.definable_setOf_mem_Icc 0 0 1) a, continuousOn_const,
    fun _ _ => ha, rfl, rfl⟩

end DefinablePath

/-- Reversing a definable path by `t ↦ γ (1 - t)` yields a definable path when addition is
definable. -/
theorem IsDefinablePath.symm {R : Type*} [AddGroup R] [One R] [LinearOrder R]
    [AddLeftMono R] [AddRightMono R] [TopologicalSpace R] [ContinuousSub R]
    {S : OMinimalStructure R} {n : ℕ} {C : Set (Fin n → R)} {a b : Fin n → R}
    {γ : R → Fin n → R} (hγ : S.IsDefinablePath C a b γ)
    (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) :
    S.IsDefinablePath C b a (fun t => γ (1 - t)) := by
  have hmap : MapsTo (fun t : R => 1 - t) (Icc 0 1) (Icc 0 1) :=
    fun _ ht => ⟨sub_nonneg.2 ht.2, (sub_le_self_iff _).2 ht.1⟩
  have hrev : S.DefinableFunOn (fun t : Fin 1 → R => 1 - t 0) {t | t 0 ∈ Icc 0 1} := by
    rw [definableFunOn_iff_tail]
    have hIcc : S.Definable 2 {z | Fin.tail z 0 ∈ Icc 0 1} :=
      (S.definable_setOf_mem_Icc (n := 1) 0 0 1).setOf_tail_mem
    have h0 := definableFunOn_apply hIcc 0
    have h1 := definableFunOn_apply hIcc 1
    convert (h0.add hadd h1).definable_inter_setOf_eq (definableFunOn_const hIcc 1) using 1
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
    intro _
    simp only [Fin.tail, Fin.succ_zero_eq_one, eq_sub_iff_add_eq]
  refine ⟨hγ.1.comp (definableFunOn_def.mp hrev) (fun _ ht => hmap ht),
    hγ.2.1.comp (continuous_const.sub continuous_id).continuousOn hmap, hγ.2.2.1.comp hmap,
    ?_, ?_⟩
  · dsimp only
    rw [sub_zero]
    exact hγ.2.2.2.2
  · dsimp only
    rw [sub_self]
    exact hγ.2.2.2.1

/-- Concatenating two definable paths with matching endpoints yields a definable path when addition
is definable. -/
theorem IsDefinablePath.trans {R : Type*} [AddCommGroup R] [One R] [LinearOrder R]
    [IsOrderedAddMonoid R] [ZeroLEOneClass R] [TopologicalSpace R] [OrderClosedTopology R]
    [ContinuousAdd R] {S : OMinimalStructure R} {n : ℕ} {C : Set (Fin n → R)}
    {a b c : Fin n → R} {γ₁ γ₂ : R → Fin n → R} (h₁ : S.IsDefinablePath C a b γ₁)
    (h₂ : S.IsDefinablePath C b c γ₂) (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) :
    S.IsDefinablePath C a c
      (fun t => if t + t ≤ 1 then γ₁ (t + t) else γ₂ (t + t - 1)) := by
  obtain ⟨m, hm⟩ := exists_nsmul_eq_of_definable_add hadd two_ne_zero (1 : R)
  rw [two_nsmul] at hm
  have hle (t : R) : t + t ≤ 1 ↔ t ≤ m :=
    ⟨fun h => le_of_not_gt fun hmt => not_lt_of_ge h (hm ▸ add_lt_add hmt hmt),
      fun h => (add_le_add h h).trans_eq hm⟩
  have hm0 : 0 ≤ m := (hle 0).1 (by simp)
  have hm1 : m ≤ 1 := by simpa [hm] using add_le_add_right hm0 m
  let γ : R → Fin n → R := fun t => if t + t ≤ 1 then γ₁ (t + t) else γ₂ (t + t - 1)
  have hγ_eq : γ = fun t => if t ≤ m then γ₁ (t + t) else γ₂ (t + t - 1) :=
    funext fun t => by simp only [γ, hle]
  have hm₁ : MapsTo (fun t : R => t + t) (Icc 0 m) (Icc 0 1) := fun t ht =>
    ⟨add_nonneg ht.1 ht.1, (hle t).2 ht.2⟩
  have hm₂ : MapsTo (fun t : R => t + t - 1) (Icc m 1) (Icc 0 1) := fun t ht =>
    ⟨sub_nonneg.2 (hm.symm.trans_le (add_le_add ht.1 ht.1)),
      sub_le_iff_le_add.2 (add_le_add ht.2 ht.2)⟩
  have htwo {A : Set (Fin 1 → R)} (hA : S.Definable 1 A) :
      S.DefinableFunOn (fun t : Fin 1 → R => t 0 + t 0) A :=
    (definableFunOn_apply hA 0).add hadd (definableFunOn_apply hA 0)
  have htwo_sub {A : Set (Fin 1 → R)} (hA : S.Definable 1 A) :
      S.DefinableFunOn (fun t : Fin 1 → R => t 0 + t 0 - 1) A := by
    simpa only [sub_eq_add_neg] using (htwo hA).add hadd (definableFunOn_const hA (-1))
  have hdef₁ : S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Icc 0 m} :=
    (h₁.1.comp (definableFunOn_def.mp (htwo (by simp)))
      (fun _ ht => by simpa using hm₁ ht)).congr fun _ ht => by simp [hγ_eq, ht.2]
  have hdef₂ : S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Ioc m 1} :=
    (h₂.1.comp (definableFunOn_def.mp (htwo_sub (by simp)))
      (fun _ ht => by simpa using hm₂ ⟨ht.1.le, ht.2⟩)).congr fun _ ht => by
        simp [hγ_eq, not_le_of_gt ht.1]
  have hc2 : Continuous (fun t : R => t + t) := continuous_id.add continuous_id
  have hc2sub : Continuous (fun t : R => t + t - 1) := by
    simp_rw [sub_eq_add_neg]; exact hc2.add continuous_const
  have hcont : ContinuousOn γ (Icc 0 1) := by
    rw [hγ_eq]
    exact (h₁.2.1.comp hc2.continuousOn hm₁).piecewise_Iic_Icc
      (h₂.2.1.comp hc2sub.continuousOn hm₂) fun _ => by
        dsimp only [Function.comp_apply]; rw [hm, sub_self, h₁.2.2.2.2, h₂.2.2.2.1]
  have hmaps : MapsTo γ (Icc 0 1) C := by
    rw [hγ_eq]; exact (h₁.2.2.1.comp hm₁).ite_le_Icc (h₂.2.2.1.comp hm₂)
  have hIcc_eq : {t : Fin 1 → R | t 0 ∈ Icc 0 1} =
      {t | t 0 ∈ Icc 0 m} ∪ {t | t 0 ∈ Ioc m 1} := by
    simpa only [Set.preimage, mem_union, ofPred_or] using
      congrArg (preimage fun t : Fin 1 → R => t 0) (Icc_union_Ioc_eq_Icc hm0 hm1).symm
  refine ⟨hIcc_eq ▸ hdef₁.union hdef₂, hcont, hmaps,
    by simp only [add_zero, zero_le_one, ↓reduceIte, h₁.2.2.2.1], ?_⟩
  rcases (zero_le_one : (0 : R) ≤ 1).lt_or_eq with h01 | h01
  · have hnot : ¬ (1 : R) + 1 ≤ 1 := not_le_of_gt (lt_add_of_pos_right 1 h01)
    simp only [hnot, ↓reduceIte, add_sub_cancel_right, h₂.2.2.2.2]
  · simp only [← h01, add_zero, le_rfl, ↓reduceIte, h₁.2.2.2.1]
    rw [← h₁.2.2.2.1, h01, h₁.2.2.2.2, ← h₂.2.2.2.1, h01, h₂.2.2.2.2]

section Paths

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [TopologicalSpace R] [OrderTopology R] {S : OMinimalStructure R} {n d : ℕ}

private theorem definablePath_vertical (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    (hsmul : ∀ s : R, S.DefinableFunOn (fun x : Fin 1 → R => s * x 0) {t | t 0 ∈ Icc 0 1})
    {C : Set (Fin (n + 1) → R)} {y : Fin n → R}
    (hord : {t : R | Fin.cons t y ∈ C}.OrdConnected)
    {u v : R} (hu : Fin.cons u y ∈ C) (hv : Fin.cons v y ∈ C) :
    S.IsDefinablePath C (Fin.cons u y) (Fin.cons v y)
      (fun t => Fin.cons (u + (v - u) * t) y) := by
  have hIcc := S.definable_setOf_mem_Icc (n := 1) 0 0 1
  have hhead : S.DefinableFunOn (fun t : Fin 1 → R => u + (v - u) * t 0)
      {t | t 0 ∈ Icc 0 1} := (definableFunOn_const hIcc u).add hadd (hsmul (v - u))
  have htail : S.DefinableMapOn (fun _ : Fin 1 → R => y) {t | t 0 ∈ Icc 0 1} :=
    definableMapOn_const hIcc y
  refine ⟨hhead.definableMapOn_finCons htail, by fun_prop, fun t ht => ?_, by simp, by simp⟩
  have hmem := (hord.convex (𝕜 := R)).add_smul_sub_mem hu hv ht
  simpa only [mem_ofPred_eq, show u + t • (v - u) = u + (v - u) * t by
    rw [smul_eq_mul, mul_comm]] using hmem

private theorem IsCell.exists_definablePath_of_open
    (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    (hsmul : ∀ s : R, S.DefinableFunOn (fun x : Fin 1 → R => s * x 0) {t | t 0 ∈ Icc 0 1})
    {C : Set (Fin d → R)} (h : S.IsCell d d C) {a b : Fin d → R} (ha : a ∈ C) (hb : b ∈ C) :
    ∃ γ : R → Fin d → R, S.IsDefinablePath C a b γ := by
  induction d with
  | zero =>
    have heq : a = b := Subsingleton.elim a b
    subst heq
    exact ⟨fun _ => a, S.isDefinablePath_const ha⟩
  | succ d ih =>
    cases h with
    | graph _ hD _ _ => exfalso; have := hD.dim_le; omega
    | @band _ _ D l u hD hl hu hlu =>
      obtain ⟨s, hs, hsc, hsband⟩ := exists_band_section hadd hD.definable hl hu hlu
      obtain ⟨δ, hδ⟩ := ih hD ha.1 hb.1
      let C : Set (Fin (d + 1) → R) := {x | Fin.tail x ∈ D ∧ (∀ f ∈ l, f (Fin.tail x) < x 0) ∧
        ∀ g ∈ u, x 0 < g (Fin.tail x)}
      have hcell : S.IsCell (d + 1) (d + 1) C := IsCell.band l u hD hl hu hlu
      have hs_mem {y : Fin d → R} (hy : y ∈ D) : Fin.cons (s y) y ∈ C :=
        ⟨by simpa using hy, by simpa using (hsband y hy).1, by simpa using (hsband y hy).2⟩
      have hγ₁ := definablePath_vertical hadd hsmul
        (hcell.ordConnected_setOf_cons_mem (Fin.tail a))
        (by rw [Fin.cons_self_tail]; exact ha) (hs_mem ha.1)
      rw [Fin.cons_self_tail] at hγ₁
      have hγ₂ := hδ.map
        (hs.definableMapOn_finCons (definableMapOn_precomp hD.definable id))
        (hsc.finCons (π := fun _ => R) continuousOn_id)
        (fun _ hy => hs_mem hy)
      have hγ₃ := definablePath_vertical hadd hsmul
        (hcell.ordConnected_setOf_cons_mem (Fin.tail b))
        (hs_mem hb.1) (by rw [Fin.cons_self_tail]; exact hb)
      rw [Fin.cons_self_tail] at hγ₃
      exact ⟨_, (hγ₁.trans hγ₂ hadd).trans hγ₃ hadd⟩

/-- **Cells are definably path connected.** Over an ordered field carrying an o-minimal structure
in which addition and the restriction of every fixed scalar multiplication to `[0, 1]` are
definable, any two points of a cell are joined by a continuous definable path `γ : [0, 1] → C`. -/
theorem IsCell.exists_isDefinablePath (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    (hsmul : ∀ s : R, S.DefinableFunOn (fun x : Fin 1 → R => s * x 0) {t | t 0 ∈ Icc 0 1})
    {C : Set (Fin n → R)} (h : S.IsCell n d C) {a b : Fin n → R} (ha : a ∈ C) (hb : b ∈ C) :
    ∃ γ : R → Fin n → R, S.IsDefinablePath C a b γ := by
  obtain ⟨ι, -, hopen, -, g, hg, hgc, hgC⟩ := h.exists_isOpen_image_comp
  obtain ⟨δ, hδ⟩ := hopen.exists_definablePath_of_open hadd hsmul
    (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  exact ⟨g ∘ δ, by
    simpa only [hgC a ha, hgC b hb] using
      hδ.map hg hgc (LeftInvOn.mapsTo hgC (surjOn_image _ _))⟩

private theorem exists_definablePath_of_mem_closure (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    {D : Set (Fin n → R)} (hD : S.Definable n D) {p : Fin n → R} (hp : p ∈ closure D) :
    ∃ q ∈ D, ∃ γ : R → Fin n → R, S.IsDefinablePath (insert p D) p q γ := by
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
    have h : Icc (0 : R) 1 = ({0} ∪ Ioc 0 c) ∪ Ioc c 1 := by
      rw [union_comm {0}, Ioc_union_left hcpos.le, Icc_union_Ioc_eq_Icc hcpos.le hcle]
    simpa only [Set.preimage, mem_union, mem_singleton_iff, ofPred_or] using
      congrArg (preimage fun t : Fin 1 → R => t 0) h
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
    (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    {A B X : Set (Fin n → R)} (hA : S.Definable n A) (hB : S.Definable n B)
    (hAX : A ⊆ X) (hBX : B ⊆ X) (hadj : (A ∩ closure B).Nonempty ∨ (B ∩ closure A).Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ γ : R → Fin n → R, S.IsDefinablePath X x y γ := by
  rcases hadj with ⟨p, hpA, hpB⟩ | ⟨p, hpB, hpA⟩
  · obtain ⟨q, hqB, γ, hγ⟩ := exists_definablePath_of_mem_closure hadd hB hpB
    exact ⟨p, hpA, q, hqB, γ, hγ.mono (insert_subset (hAX hpA) hBX)⟩
  · obtain ⟨q, hqA, γ, hγ⟩ := exists_definablePath_of_mem_closure hadd hA hpA
    exact ⟨q, hqA, p, hpB, _, (hγ.symm hadd).mono (insert_subset (hBX hpB) hAX)⟩

/-- **Definably connected definable sets are definably path connected.** Over an ordered field
carrying an o-minimal structure in which addition and the restriction of every fixed scalar
multiplication to `[0, 1]` are definable, any two points of a definably connected definable set `X`
are joined by a continuous definable path `γ : [0, 1] → X`. -/
theorem Definable.exists_isDefinablePath
    (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    (hsmul : ∀ s : R, S.DefinableFunOn (fun x : Fin 1 → R => s * x 0) {t | t 0 ∈ Icc 0 1})
    {X : Set (Fin n → R)} (hX : S.Definable n X)
    (hXc : ∀ U, S.Definable n U → IsClopen (Subtype.val ⁻¹' U : Set X) →
      (X ∩ U).Nonempty → X ⊆ U)
    {a b : Fin n → R} (ha : a ∈ X) (hb : b ∈ X) :
    ∃ γ : R → Fin n → R, S.IsDefinablePath X a b γ := by
  obtain ⟨𝒟, h𝒟, hsub⟩ := S.exists_isCellDecomposition fun _ : Unit => hX
  let 𝒟₀ : Set (Set (Fin n → R)) := {C ∈ 𝒟 | C ⊆ X}
  have hcover : ⋃₀ 𝒟₀ = X := h𝒟.sUnion_sep_subset fun C hC => hsub C hC ()
  obtain ⟨Ca, hCa, haCa⟩ := mem_sUnion.1 (hcover.symm ▸ ha)
  let adj : Set (Fin n → R) → Set (Fin n → R) → Prop :=
    fun A B => A ∈ 𝒟₀ ∧ B ∈ 𝒟₀ ∧ ((A ∩ closure B).Nonempty ∨ (B ∩ closure A).Nonempty)
  let 𝒞 : Set (Set (Fin n → R)) := {B ∈ 𝒟₀ | Relation.ReflTransGen adj Ca B}
  have hUdef : S.Definable n (⋃₀ 𝒞) := by
    rw [sUnion_eq_biUnion]
    exact Definable.biUnion (h𝒟.finite.subset ((sep_subset _ _).trans (sep_subset _ _)))
      fun B hB => h𝒟.definable hB.1.1
  have hUclopen : IsClopen (Subtype.val ⁻¹' ⋃₀ 𝒞 : Set X) := by
    let : Finite 𝒟₀ := (h𝒟.finite.subset (sep_subset _ _)).to_subtype
    rw [← hcover]
    exact (locallyFinite_of_finite _).isClopen_preimage_sUnion_reflTransGen_closure_inter Ca
  have hXU : X ⊆ ⋃₀ 𝒞 := hXc (⋃₀ 𝒞) hUdef hUclopen
    ⟨a, ha, mem_sUnion.2 ⟨Ca, ⟨hCa, .refl⟩, haCa⟩⟩
  obtain ⟨Cb, ⟨_, hchain⟩, hbCb⟩ := mem_sUnion.1 (hXU hb)
  have hjoinCell {A : Set (Fin n → R)} (hA : A ∈ 𝒟₀) {x y : Fin n → R} (hx : x ∈ A) (hy : y ∈ A) :
      ∃ γ : R → Fin n → R, S.IsDefinablePath X x y γ := by
    obtain ⟨_, hd⟩ := h𝒟.exists_isCell hA.1
    obtain ⟨γ, hγ⟩ := hd.exists_isDefinablePath hadd hsmul hx hy
    exact ⟨γ, hγ.mono hA.2⟩
  have hwalk : ∀ {C : Set (Fin n → R)}, Relation.ReflTransGen adj Ca C →
      ∀ y ∈ C, ∃ γ : R → Fin n → R, S.IsDefinablePath X a y γ := by
    intro C hC
    induction hC with
    | refl => exact fun _ hy => hjoinCell hCa haCa hy
    | @tail B C _ hBC ih =>
      intro y hyC
      obtain ⟨x, hxB, z, hzC, γ₁, hγ₁⟩ := exists_definablePath_of_closure_adj hadd
        (h𝒟.definable hBC.1.1) (h𝒟.definable hBC.2.1.1) hBC.1.2 hBC.2.1.2 hBC.2.2
      obtain ⟨γ₀, hγ₀⟩ := ih x hxB
      obtain ⟨γ₂, hγ₂⟩ := hjoinCell hBC.2.1 hzC hyC
      exact ⟨_, (hγ₀.trans hγ₁ hadd).trans hγ₂ hadd⟩
  exact hwalk hchain b hbCb

end Paths

end TauCeti.OMinimalStructure

/-! ### Exports for first-order o-minimal expansions of `ℝ` -/

namespace FirstOrder.Language.IsOMinimalExpansion

open FirstOrder FirstOrder.Language TauCeti

variable {L : Language} [L.Structure ℝ] {n : ℕ}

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
  have hsmul (s : ℝ) : S.DefinableFunOn (fun x : Fin 1 → ℝ => s * x 0) {t | t 0 ∈ Icc 0 1} :=
    ((OMinimalStructure.definableFunOn_const (S.definable_univ 1) s).mul
      hL.definable_mul_toOMinimalStructure
      (OMinimalStructure.definableFunOn_apply (S.definable_univ 1) 0)).mono
      (S.definable_setOf_mem_Icc 0 0 1) (subset_univ _)
  have hXdc : ∀ U, S.Definable n U → IsClopen (Subtype.val ⁻¹' U : Set X) →
      (X ∩ U).Nonempty → X ⊆ U := by
    intro U _ hUcl hne
    let : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.1 hXc
    have h := hUcl.eq_univ (Subtype.preimage_coe_nonempty.mpr hne)
    rwa [preimage_eq_univ_iff, Subtype.range_coe] at h
  obtain ⟨γ, hγ⟩ :=
    OMinimalStructure.Definable.exists_isDefinablePath
      hL.definable_add_toOMinimalStructure hsmul
      (hL.definable_toOMinimalStructure_iff.2 hX) hXdc ha hb
  have hex : ∀ i : Fin n, ∃ g : ℝ → ℝ, S.DefinableFunOn (fun t : Fin 1 → ℝ => g (t 0)) univ ∧
      EqOn g (fun t => γ t i) (Icc 0 1) := fun i =>
    (hγ.definableMapOn.definableFunOn_apply i).exists_eqOn_univ_one
  choose g hgdef hgeq using hex
  refine ⟨fun t i => g i t, fun i => hL.definableFunOn_univ_toOMinimalStructure_iff.mp (hgdef i),
    ?_, ?_, ?_, ?_⟩
  · exact hγ.continuousOn.congr fun t ht => funext fun i => hgeq i ht
  · intro t ht
    have h : (fun i => g i t) = γ t := funext fun i => hgeq i ht
    simpa [h] using hγ.mapsTo ht
  · exact funext fun i => (hgeq i ⟨le_rfl, zero_le_one⟩).trans (congrFun hγ.apply_zero i)
  · exact funext fun i => (hgeq i ⟨zero_le_one, le_rfl⟩).trans (congrFun hγ.apply_one i)

/-- Every connected definable subset of `ℝⁿ` in an o-minimal expansion of `ℝ` is path connected. -/
theorem isPathConnected_of_isConnected (hL : L.IsOMinimalExpansion) {X : Set (Fin n → ℝ)}
    (hX : (univ : Set ℝ).Definable L X) (hXc : IsConnected X) : IsPathConnected X := by
  obtain ⟨a, ha⟩ := hXc.nonempty
  refine ⟨a, ha, fun {b} hb => ?_⟩
  obtain ⟨γ, -, hγcont, hγmaps, hγ0, hγ1⟩ :=
    hL.exists_definableMap_Icc_of_isPreconnected hX hXc.isPreconnected ha hb
  exact JoinedIn.ofLine hγcont hγ0 hγ1 hγmaps.image_subset

end FirstOrder.Language.IsOMinimalExpansion
