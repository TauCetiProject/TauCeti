/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.OMinimal.Basic
public import TauCeti.Topology.Order.NeighborhoodBasis
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Topology of definable sets

In the product of the order topology, `OMinimalStructure.Definable.closure`,
`OMinimalStructure.Definable.interior` and `OMinimalStructure.Definable.frontier` show that
definability is preserved by closure, interior and frontier in every finite power. More generally, a
neighbourhood quantifier over a point whose coordinates are among the free variables preserves
definability (`OMinimalStructure.Definable.setOf_frequently_nhds`,
`OMinimalStructure.Definable.setOf_eventually_nhds`). So the fibrewise frontier of a definable set
is definable (`OMinimalStructure.Definable.setOf_mem_frontier_fiber`), and the continuity points of
a definable function form a definable set
(`OMinimalStructure.DefinableFunOn.definable_setOf_continuousAt`), also with parameters
(`OMinimalStructure.DefinableFunOn.definable_setOf_continuousAt_comp`). The proof uses
`mem_closure_iff_forall_box_meets` to quantify over open boxes using only coordinates in the
original order. Such boxes also show that definable neighbourhoods of a point form a basis of its
neighbourhoods (`OMinimalStructure.exists_mem_nhds_definable_subset`).
-/

open Filter Set
open scoped Topology

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R]
variable {S : OMinimalStructure R} {m n : ℕ}

/-- If `P x y` is a definable condition on `x : Rᵐ` and `y : Rⁿ`, then so is the condition that
`P x y` holds for points `y` arbitrarily near the point `x ∘ ι` with coordinates taken from `x`. -/
public theorem Definable.setOf_frequently_nhds {P : (Fin m → R) → (Fin n → R) → Prop}
    (hP : S.Definable (m + n) {z | P (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd m)})
    (ι : Fin n → Fin m) : S.Definable m {x | ∃ᶠ y in 𝓝 (x ∘ ι), P x y} := by
  classical
  let A : Fin n → Fin (m + (n + n)) := Fin.natAdd m ∘ Fin.castAdd n
  let B : Fin n → Fin (m + (n + n)) := Fin.natAdd m ∘ Fin.natAdd n
  let X : Fin m → Fin (m + (n + n)) := Fin.castAdd (n + n)
  let L : Fin (m + (n + n)) → Fin ((m + (n + n)) + n) := Fin.castAdd n
  let Y : Fin n → Fin ((m + (n + n)) + n) := Fin.natAdd (m + (n + n))
  let meets (z : Fin (m + (n + n)) → R) :=
    ∃ y, P (z ∘ X) y ∧ y ∈ orderBox (z ∘ X ∘ ι) (fun i => (z (A i), z (B i)))
  have hrel : S.Definable ((m + (n + n)) + n) {w | P (w ∘ L ∘ X) (w ∘ Y) ∧
      (w ∘ Y) ∈ orderBox (fun i => w (L (X (ι i)))) (fun i => (w (L (A i)), w (L (B i))))} := by
    rw [ofPred_and]
    refine Definable.inter ?_ ?_
    · convert hP.preimage_comp (Fin.append (L ∘ X) Y) using 1
      ext w
      simp [Function.comp_def]
    · simp only [mem_orderBox, ofPred_forall, Function.comp_apply]
      refine Definable.iInter fun i => ?_
      simp only [ofPred_and]
      exact ((S.definable_setOf_lt (L (A i)) (L (X (ι i)))).setOf_imp
        (S.definable_setOf_lt (L (A i)) (Y i))).inter
        ((S.definable_setOf_lt (L (X (ι i))) (L (B i))).setOf_imp
          (S.definable_setOf_lt (Y i) (L (B i))))
  have hmeet : S.Definable (m + (n + n)) {z | meets z} := by
    simpa only [meets, Function.comp_def, L, Y, Fin.append_left, Fin.append_right] using
      hrel.exists_append
  have hnot : S.Definable (m + (n + n)) {z | ¬ meets z} := by
    simpa only [← Set.compl_ofPred] using hmeet.compl
  have hgood : S.Definable m {x | ¬ ∃ v : Fin (n + n) → R, ¬ meets (Fin.append x v)} := by
    simpa only [← Set.compl_ofPred] using
      (Definable.exists_append (p := fun z => ¬ meets z) hnot).compl
  convert hgood using 1
  ext x
  have h : (∃ᶠ y in 𝓝 (x ∘ ι), P x y) ↔ x ∘ ι ∈ _root_.closure {y | P x y} :=
    (mem_closure_iff_frequently (s := {y | P x y})).symm
  rw [mem_ofPred_eq, h, mem_closure_iff_forall_box_meets]
  simp only [not_exists, not_not]
  simp only [meets, X, A, B, Function.comp_def, Fin.append_left,
    Fin.append_right, mem_ofPred_eq]
  exact ⟨fun h v => h _, fun h p => by
    simpa only [Fin.append_left, Fin.append_right] using
      h (Fin.append (fun i => (p i).1) (fun i => (p i).2))⟩

/-- If `P x y` is a definable condition on `x : Rᵐ` and `y : Rⁿ`, then so is the condition that
`P x y` holds for all `y` near the point `x ∘ ι` with coordinates taken from `x`. -/
public theorem Definable.setOf_eventually_nhds {P : (Fin m → R) → (Fin n → R) → Prop}
    (hP : S.Definable (m + n) {z | P (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd m)})
    (ι : Fin n → Fin m) : S.Definable m {x | ∀ᶠ y in 𝓝 (x ∘ ι), P x y} := by
  have h := Definable.setOf_frequently_nhds (P := fun x y => ¬ P x y)
    (by simpa only [← compl_ofPred] using hP.compl) ι
  simpa only [compl_ofPred, not_frequently, not_not] using h.compl

/-- If `P x y` is a definable condition on `x : Rᵐ` and `y : Rⁿ`, then so is the condition that the
point `x ∘ ι` with coordinates taken from `x` lies on the frontier of `{y | P x y}`. -/
public theorem Definable.setOf_mem_frontier {P : (Fin m → R) → (Fin n → R) → Prop}
    (hP : S.Definable (m + n) {z | P (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd m)})
    (ι : Fin n → Fin m) : S.Definable m {x | x ∘ ι ∈ frontier {y | P x y}} := by
  have h := (Definable.setOf_frequently_nhds hP ι).inter
    (Definable.setOf_frequently_nhds (P := fun x y => ¬ P x y)
      (by simpa only [← compl_ofPred] using hP.compl) ι)
  simpa only [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_frequently,
    ofPred_and, mem_ofPred_eq, mem_compl_iff] using h

/-- The fibrewise frontier of a definable set is definable: for a definable `s`, the points `z`
whose coordinate `0` lies on the frontier of the vertical fibre `{t | Fin.cons t (Fin.tail z) ∈ s}`
form a definable set. -/
public theorem Definable.setOf_mem_frontier_fiber {s : Set (Fin (n + 1) → R)}
    (hs : S.Definable (n + 1) s) : S.Definable (n + 1)
      {z | z 0 ∈ frontier {t : R | (Fin.cons t (Fin.tail z) : Fin (n + 1) → R) ∈ s}} := by
  have h := Definable.setOf_mem_frontier
    (P := fun z (y : Fin 1 → R) => (Fin.cons (y 0) (z ∘ Fin.succ) : Fin (n + 1) → R) ∈ s)
    (hs.setOf_cons_comp_mem (Fin.natAdd (n + 1) 0) (Fin.castAdd 1 ∘ Fin.succ)) fun _ => 0
  convert h using 1
  ext z
  have hz := (Homeomorph.funUnique (Fin 1) R).preimage_frontier
    {t : R | (Fin.cons t (Fin.tail z) : Fin (n + 1) → R) ∈ s}
  simp only [preimage_ofPred_eq, Homeomorph.funUnique_apply, Fin.default_eq_zero,
    Fin.tail_def] at hz
  simp [← hz, Fin.tail_def, Function.comp_def]

/-- Every neighbourhood of a point of `Rⁿ` contains a definable neighbourhood. -/
public theorem exists_mem_nhds_definable_subset (S : OMinimalStructure R) {s : Set (Fin n → R)}
    {x : Fin n → R} (hs : s ∈ 𝓝 x) : ∃ t ∈ 𝓝 x, S.Definable n t ∧ t ⊆ s := by
  have hbox {t : Set (Fin n → R)} : t ∈ 𝓝 x ↔ ∃ p, orderBox x p ⊆ t := by
    rw [← compl_compl t, ← mem_interior_iff_mem_nhds, interior_compl, mem_compl_iff,
      mem_closure_iff_forall_box_meets, not_forall]
    simp only [not_exists, not_and', mem_compl_iff, not_not, compl_compl, subset_def]
  obtain ⟨p, hp⟩ := hbox.1 hs
  refine ⟨orderBox x p, hbox.2 ⟨p, subset_rfl⟩, ?_, hp⟩
  have hdef : orderBox x p =
      ⋂ i, {y | (p i).1 < x i → (p i).1 < y i} ∩ {y | x i < (p i).2 → y i < (p i).2} := by
    ext y
    simp
  rw [hdef]
  refine Definable.iInter fun i => Definable.inter ?_ ?_
  · by_cases h : (p i).1 < x i <;> simp [h]
  · by_cases h : x i < (p i).2 <;> simp [h]

/-- The closure of a definable set in a finite power of an order topology is definable. -/
public theorem Definable.closure {s : Set (Fin n → R)} (hs : S.Definable n s) :
    S.Definable n (_root_.closure s) := by
  simpa only [← mem_closure_iff_frequently, Function.comp_id, ofPred_mem_eq] using
    Definable.setOf_frequently_nhds (P := fun _ y => y ∈ s)
      (hs.preimage_comp (Fin.natAdd n)) id

/-- The interior of a definable set in a finite power of an order topology is definable. -/
public theorem Definable.interior {s : Set (Fin n → R)} (hs : S.Definable n s) :
    S.Definable n (interior s) := by
  rw [interior_eq_compl_closure_compl]
  exact hs.compl.closure.compl

/-- The frontier of a definable set in a finite power of an order topology is definable. -/
public protected theorem Definable.frontier {s : Set (Fin n → R)} (hs : S.Definable n s) :
    S.Definable n (frontier s) := by
  rw [frontier_eq_closure_inter_closure]
  exact hs.closure.inter hs.compl.closure

/-- If `f x y` is definable as a function of `x : Rᵐ` and `y : Rⁿ`, then the condition that `f x` is
continuous at the point `x ∘ ι` with coordinates taken from `x` is definable. -/
public theorem DefinableFunOn.definable_setOf_continuousAt_comp {f : (Fin m → R) → (Fin n → R) → R}
    (hf : S.DefinableFunOn (fun z : Fin (m + n) → R => f (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd m))
      univ) (ι : Fin n → Fin m) : S.Definable m {x | ContinuousAt (f x) (x ∘ ι)} := by
  have hcomp {l : ℕ} (α : Fin m → Fin l) (β : Fin n → Fin l) :
      S.DefinableFunOn (fun z : Fin l → R => f (z ∘ α) (z ∘ β)) univ := by
    simpa [Function.comp_def] using hf.comp_reindex (Fin.append α β)
  have hlt {l : ℕ} (i : Fin l) (α : Fin m → Fin l) (β : Fin n → Fin l) :
      S.Definable l {z | z i < f (z ∘ α) (z ∘ β)} := by
    simpa using (definableFunOn_apply (S.definable_univ l) i).definable_inter_setOf_lt (hcomp α β)
  have hgt {l : ℕ} (i : Fin l) (α : Fin m → Fin l) (β : Fin n → Fin l) :
      S.Definable l {z | f (z ∘ α) (z ∘ β) < z i} := by
    simpa using (hcomp α β).definable_inter_setOf_lt (definableFunOn_apply (S.definable_univ l) i)
  have h := (((hlt 0 Fin.succ (Fin.succ ∘ ι)).setOf_imp (Definable.setOf_eventually_nhds
      (P := fun z y => z 0 < f (z ∘ Fin.succ) y)
      (hlt (Fin.castAdd n 0) (Fin.castAdd n ∘ Fin.succ) (Fin.natAdd (m + 1))) (Fin.succ ∘ ι))).inter
    ((hgt 0 Fin.succ (Fin.succ ∘ ι)).setOf_imp (Definable.setOf_eventually_nhds
      (P := fun z y => f (z ∘ Fin.succ) y < z 0)
      (hgt (Fin.castAdd n 0) (Fin.castAdd n ∘ Fin.succ) (Fin.natAdd (m + 1)))
        (Fin.succ ∘ ι)))).forall_cons
  convert h using 1
  ext x
  simp [ContinuousAt, tendsto_order, forall_and, Function.comp_def]

/-- The points at which a definable function is continuous form a definable set. -/
public theorem DefinableFunOn.definable_setOf_continuousAt {f : (Fin n → R) → R}
    (hf : S.DefinableFunOn f univ) : S.Definable n {x | ContinuousAt f x} :=
  DefinableFunOn.definable_setOf_continuousAt_comp (f := fun _ => f)
    (hf.comp_reindex (Fin.natAdd n)) id

end TauCeti.OMinimalStructure
