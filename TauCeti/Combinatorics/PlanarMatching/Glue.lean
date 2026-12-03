/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.Basic
import TauCeti.Order.Interval.Set.Fin

/-!
# Juxtaposing, contracting and gluing planar matchings

Three operations on planar matchings, out of which `TauCeti.TLDiagram.comp` composes
Temperley–Lieb diagrams.

* **Juxtaposition** `TauCeti.PlanarMatching.append x y` places the arcs of `y` after those of `x`.
* **Contraction** `TauCeti.PlanarMatching.contract x a` joins the two consecutive points `a` and
  `a + 1` by a small arc outside the disc and deletes them from the boundary: the partners of `a`
  and of `a + 1` become partners of each other. If `a` and `a + 1` were partners already, the
  small arc and the arc of `x` close up into a circle. The result is again a planar matching,
  because the new arc runs along the two old ones, across the gap between `a` and `a + 1`.
* **Gluing across the middle** `TauCeti.PlanarMatching.glueMiddle m` contracts the `m` nested
  pairs of consecutive points around the middle of a planar matching of `n + m + (m + p)` points,
  innermost first, and `TauCeti.PlanarMatching.glueMiddleCircles m` counts the circles closed on
  the way. Next to a fully nested block, each contraction pulls a strand straight.

## Main definitions

* `TauCeti.PlanarMatching.append`: juxtaposition of planar matchings.
* `TauCeti.PlanarMatching.contract`: joining two consecutive boundary points.
* `TauCeti.PlanarMatching.glueMiddle`, `TauCeti.PlanarMatching.glueMiddleCircles`: contracting `m`
  nested pairs of consecutive points around the middle, and the number of circles this closes.

## Main results

* `TauCeti.PlanarMatching.succAbove_succAbove_contract_val`: the partner of a point after
  contraction.
* `TauCeti.PlanarMatching.glueMiddle_append_nested`,
  `TauCeti.PlanarMatching.glueMiddle_nested_append`: gluing next to a fully nested matching
  changes nothing.
* `TauCeti.PlanarMatching.reflect_append`, `TauCeti.PlanarMatching.reflect_contract`,
  `TauCeti.PlanarMatching.glueMiddle_reflect`, `TauCeti.PlanarMatching.glueMiddleCircles_reflect`:
  compatibility of juxtaposition, contraction, and middle gluing with reflection.

## Implementation notes

The partners of a contraction are computed through the partner numbers of the boundary points,
so that index arithmetic is discharged by `omega`. Planarity of a contraction uses the
characterisation of noncrossing matchings in which no chord separates another chord's ends
(`Equiv.Perm.IsNoncrossingMatching.apply_mem_uIoo_iff`).

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845.
-/

public section

open Equiv

namespace TauCeti

namespace PlanarMatching

variable {k l : ℕ}

/-! ### Juxtaposition -/

/-- The involution underlying the juxtaposition of two planar matchings. -/
private def appendPerm (x : PlanarMatching k) (y : PlanarMatching l) : Perm (Fin (k + l)) :=
  finSumFinEquiv.permCongr (x.val.val.sumCongr y.val.val)

private theorem appendPerm_castAdd (x : PlanarMatching k) (y : PlanarMatching l) (i : Fin k) :
    appendPerm x y (Fin.castAdd l i) = Fin.castAdd l (x.val.val i) := by
  simp [appendPerm]

private theorem appendPerm_natAdd (x : PlanarMatching k) (y : PlanarMatching l) (j : Fin l) :
    appendPerm x y (Fin.natAdd k j) = Fin.natAdd k (y.val.val j) := by
  simp [appendPerm]

private theorem isPerfectMatching_appendPerm (x : PlanarMatching k) (y : PlanarMatching l) :
    IsPerfectMatching (appendPerm x y) := by
  refine isPerfectMatching_iff.mpr ⟨fun i => ?_, fun i => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [appendPerm_castAdd, appendPerm_castAdd, x.val.apply_apply]
    · rw [appendPerm_natAdd, appendPerm_natAdd, y.val.apply_apply]
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [appendPerm_castAdd]
      exact fun h => x.val.apply_ne i (Fin.castAdd_injective _ _ h)
    · rw [appendPerm_natAdd]
      exact fun h => y.val.apply_ne j (Fin.natAdd_injective _ _ h)

private theorem isNoncrossingMatching_appendPerm (x : PlanarMatching k) (y : PlanarMatching l) :
    (appendPerm x y).IsNoncrossingMatching := by
  rw [Equiv.Perm.isNoncrossingMatching_iff]
  intro a b hab hb hlt
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left i' =>
      simp only [appendPerm_castAdd, Fin.lt_def, Fin.val_castAdd] at hab hb hlt
      exact Equiv.Perm.isNoncrossingMatching_iff.mp x.property (Fin.lt_def.mpr hab)
          (Fin.lt_def.mpr hb)
        (Fin.lt_def.mpr hlt)
    | right j' =>
      simp only [appendPerm_castAdd, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hb
      omega
  | right j =>
    induction b using Fin.addCases with
    | left i' =>
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hab
      omega
    | right j' =>
      simp only [appendPerm_natAdd, Fin.natAdd_lt_natAdd_iff] at hab hb hlt
      exact Equiv.Perm.isNoncrossingMatching_iff.mp y.property hab hb hlt

/-- **Juxtaposition** of planar matchings: the arcs of `x` on the first `k` boundary points,
followed by the arcs of `y`, shifted by `k`, on the last `l`. -/
def append (x : PlanarMatching k) (y : PlanarMatching l) : PlanarMatching (k + l) :=
  ⟨⟨appendPerm x y, isPerfectMatching_appendPerm x y⟩, isNoncrossingMatching_appendPerm x y⟩

/-- Juxtaposition keeps the arcs of the left factor. -/
@[simp]
theorem append_val_castAdd (x : PlanarMatching k) (y : PlanarMatching l) (i : Fin k) :
    (append x y).val.val (Fin.castAdd l i) = Fin.castAdd l (x.val.val i) :=
  appendPerm_castAdd x y i

/-- Juxtaposition keeps the arcs of the right factor, shifted by the size of the left one. -/
@[simp]
theorem append_val_natAdd (x : PlanarMatching k) (y : PlanarMatching l) (j : Fin l) :
    (append x y).val.val (Fin.natAdd k j) = Fin.natAdd k (y.val.val j) :=
  appendPerm_natAdd x y j

/-! ### Contraction of two consecutive points -/

section Contract

/-- No boundary point lies strictly between `p` and `q`. -/
private def Adjacent (p q : Fin k) : Prop := ∀ w, w ∉ Set.uIoo p q

private theorem Adjacent.symm {p q : Fin k} (h : Adjacent p q) : Adjacent q p := by
  simpa [Adjacent, Set.uIoo_comm] using h

/-- Two adjacent points lie on the same side of an arc avoiding both. -/
private theorem Adjacent.mem_uIoo_iff {p q c d : Fin k} (h : Adjacent p q) (hcp : c ≠ p)
    (hcq : c ≠ q) (hdp : d ≠ p) (hdq : d ≠ q) : p ∈ Set.uIoo c d ↔ q ∈ Set.uIoo c d := by
  have h₁ : c ∉ Set.uIoo p q := h c
  have h₂ : d ∉ Set.uIoo p q := h d
  rw [Fin.mem_uIoo_iff_val, Fin.mem_uIoo_iff_val]
  rw [Fin.mem_uIoo_iff_val] at h₁ h₂
  rw [ne_eq, Fin.ext_iff] at hcp hcq hdp hdq
  constructor <;> intro <;> omega

/-- A point lies between `x` and `y` exactly when it lies between `x` and `p` or between `q` and
`y`, but not both, when `p` and `q` are adjacent: the interval from `x` to `y` is cut into these
two pieces by the gap between `p` and `q`. -/
private theorem Adjacent.mem_uIoo_iff_xor {p q x y w : Fin k} (h : Adjacent p q) (hwx : w ≠ x)
    (hwy : w ≠ y) (hwp : w ≠ p) (hwq : w ≠ q) :
    w ∈ Set.uIoo x y ↔ ¬(w ∈ Set.uIoo p x ↔ w ∈ Set.uIoo q y) := by
  have h₁ : w ∉ Set.uIoo p q := h w
  rw [Fin.mem_uIoo_iff_val, Fin.mem_uIoo_iff_val, Fin.mem_uIoo_iff_val]
  rw [Fin.mem_uIoo_iff_val] at h₁
  rw [ne_eq, Fin.ext_iff] at hwx hwy hwp hwq
  constructor
  · intro h₂ h₃
    omega
  · intro h₂
    by_contra h₃
    exact h₂ ⟨fun h₄ => by omega, fun h₄ => by omega⟩

variable {σ τ : Perm (Fin k)} {A A' : Fin k}

/-- The hypotheses under which `τ` is obtained from the noncrossing matching `σ` by joining the
two adjacent points `A` and `A'` and reconnecting their partners. -/
private structure IsAdjacentReconnect (σ τ : Perm (Fin k)) (A A' : Fin k) : Prop where
  noncrossing : σ.IsNoncrossingMatching
  involutive : Function.Involutive σ
  apply_ne : ∀ z, σ z ≠ z
  adjacent : Adjacent A A'
  ne : A ≠ A'
  apply_left : τ A = A'
  apply_right : τ A' = A
  apply_of_ne : ∀ z, z ≠ A → z ≠ A' →
    τ z = if σ z = A then σ A' else if σ z = A' then σ A else σ z

private theorem IsAdjacentReconnect.symm (h : IsAdjacentReconnect σ τ A A') :
    IsAdjacentReconnect σ τ A' A where
  noncrossing := h.noncrossing
  involutive := h.involutive
  apply_ne := h.apply_ne
  adjacent := h.adjacent.symm
  ne := h.ne.symm
  apply_left := h.apply_right
  apply_right := h.apply_left
  apply_of_ne z hz hz' := by
    rw [h.apply_of_ne z hz' hz]
    by_cases h₁ : σ z = A
    · rw [ite_eq_left h₁, ite_eq_right (h₁ ▸ h.ne), ite_eq_left h₁]
    · simp only [ite_eq_right h₁]

/-- The new arc `{u, τ u}` joining the partners of `A` and `A'` separates no arc of `τ`. -/
private theorem IsAdjacentReconnect.apply_mem_uIoo_of_apply_eq
    (h : IsAdjacentReconnect σ τ A A') {u z : Fin k} (hu : u ≠ A) (hu' : u ≠ A')
    (hσu : σ u = A) (hz : z ∈ Set.uIoo u (τ u)) : τ z ∈ Set.uIoo u (τ u) := by
  have hinv := h.involutive
  have hu₀ : u = σ A := by rw [← hσu, hinv]
  have hτu : τ u = σ A' := by rw [h.apply_of_ne u hu hu', ite_eq_left hσu]
  have hA'₁ : σ A' ≠ A := fun h' => hu' (by rw [hu₀, ← h', hinv])
  have hA'₂ : σ A' ≠ A' := h.apply_ne A'
  rw [hτu] at hz ⊢
  by_cases hz₁ : z = A
  · rw [hz₁, h.apply_left]
    rw [hz₁] at hz
    exact (h.adjacent.mem_uIoo_iff hu hu' hA'₁ hA'₂).mp hz
  by_cases hz₂ : z = A'
  · rw [hz₂, h.apply_right]
    rw [hz₂] at hz
    exact (h.adjacent.mem_uIoo_iff hu hu' hA'₁ hA'₂).mpr hz
  have hzu : z ≠ u := fun h' => Set.left_notMem_uIoo (h' ▸ hz)
  have hzA' : z ≠ σ A' := fun h' => Set.right_notMem_uIoo (h' ▸ hz)
  have hσz₁ : σ z ≠ A := fun h' => hzu (by rw [hu₀, ← h', hinv])
  have hσz₂ : σ z ≠ A' := fun h' => hzA' (by rw [← h', hinv])
  rw [h.apply_of_ne z hz₁ hz₂, ite_eq_right hσz₁, ite_eq_right hσz₂]
  -- The arc from `u` to `σ A'` runs along the arcs `{A, u}` and `{A', σ A'}` of `σ`, joined
  -- across the gap between the adjacent points `A` and `A'`.
  have h₁ := h.noncrossing.apply_mem_uIoo_iff hinv A z
  have h₂ := h.noncrossing.apply_mem_uIoo_iff hinv A' z
  rw [← hu₀] at h₁
  rw [h.adjacent.mem_uIoo_iff_xor hzu hzA' hz₁ hz₂] at hz
  rw [h.adjacent.mem_uIoo_iff_xor (fun h' => hz₁ (by rw [← hσu, ← h', hinv]))
    (fun h' => hz₂ (σ.injective h')) hσz₁ hσz₂]
  tauto

/-- Joining two adjacent points of a noncrossing matching and reconnecting their partners gives a
noncrossing matching. -/
private theorem IsAdjacentReconnect.isNoncrossingMatching (h : IsAdjacentReconnect σ τ A A') :
    τ.IsNoncrossingMatching := by
  refine Equiv.Perm.isNoncrossingMatching_of_forall_apply_mem_uIoo fun u z hz => ?_
  have hinv := h.involutive
  by_cases hu : u = A
  · rw [hu, h.apply_left] at hz
    exact absurd hz (h.adjacent z)
  by_cases hu' : u = A'
  · rw [hu', h.apply_right] at hz
    exact absurd hz (h.adjacent.symm z)
  by_cases hσu : σ u = A
  · exact h.apply_mem_uIoo_of_apply_eq hu hu' hσu hz
  by_cases hσu' : σ u = A'
  · exact h.symm.apply_mem_uIoo_of_apply_eq hu' hu hσu' hz
  -- The arc `{u, σ u}` of `σ` is kept; it separates neither `A` from `A'` nor any arc of `σ`.
  have F := h.noncrossing.apply_mem_uIoo_iff hinv u
  have hτu : τ u = σ u := by rw [h.apply_of_ne u hu hu', ite_eq_right hσu, ite_eq_right hσu']
  have hσu₁ : σ u ≠ A := hσu
  have hσu₂ : σ u ≠ A' := hσu'
  have hadj := h.adjacent.mem_uIoo_iff hu hu' hσu₁ hσu₂
  rw [hτu] at hz ⊢
  by_cases hz₁ : z = A
  · rw [hz₁, h.apply_left]
    rw [hz₁] at hz
    exact hadj.mp hz
  by_cases hz₂ : z = A'
  · rw [hz₂, h.apply_right]
    rw [hz₂] at hz
    exact hadj.mpr hz
  rw [h.apply_of_ne z hz₁ hz₂]
  split_ifs with h₁ h₂
  · rw [← h₁, F] at hadj
    exact (F A').mpr (hadj.mp hz)
  · rw [← h₂, F] at hadj
    exact (F A).mpr (hadj.mpr hz)
  · exact (F z).mpr hz

/-- The boundary points of `Fin (k + 2)` other than `a` and `a + 1`, in order. -/
private def skip (a : Fin (k + 1)) (i : Fin k) : Fin (k + 2) :=
  a.castSucc.succAbove (a.succAbove i)

private theorem coe_skip (a : Fin (k + 1)) (i : Fin k) :
    (skip a i : ℕ) = if (i : ℕ) < a then (i : ℕ) else (i : ℕ) + 2 := by
  unfold skip
  split_ifs with h
  · have h' : i.castSucc < a := by rw [Fin.lt_def, Fin.val_castSucc]; exact h
    rw [Fin.succAbove_of_castSucc_lt a i h', Fin.succAbove_of_castSucc_lt a.castSucc i.castSucc
      (by simpa only [Fin.lt_def, Fin.val_castSucc] using h)]
    simp
  · have h' : a ≤ i.castSucc := by rw [Fin.le_def, Fin.val_castSucc]; omega
    rw [Fin.succAbove_of_le_castSucc a i h', Fin.succAbove_of_le_castSucc a.castSucc i.succ
      (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)]
    simp

private theorem skip_strictMono (a : Fin (k + 1)) : StrictMono (skip a) :=
  (Fin.strictMono_succAbove a.castSucc).comp (Fin.strictMono_succAbove a)

private theorem skip_ne_castSucc (a : Fin (k + 1)) (i : Fin k) : skip a i ≠ a.castSucc :=
  Fin.succAbove_ne a.castSucc _

private theorem skip_ne_succ (a : Fin (k + 1)) (i : Fin k) : skip a i ≠ a.succ := by
  rw [skip, ← Fin.succAbove_of_le_castSucc a.castSucc a le_rfl]
  exact Fin.succAbove_right_injective.ne (Fin.succAbove_ne a i)

/-- The point of `Fin k` labelling a boundary point of `Fin (k + 2)` other than `a` and
`a + 1`. -/
private def unskip (a : Fin (k + 1)) (y : Fin (k + 2)) (hy : y ≠ a.castSucc ∧ y ≠ a.succ) :
    Fin k :=
  ⟨if (y : ℕ) < a then y else y - 2, by
    have h₁ := Fin.val_ne_iff.mpr hy.1
    have h₂ := Fin.val_ne_iff.mpr hy.2
    rw [Fin.val_castSucc] at h₁
    rw [Fin.val_succ] at h₂
    have := y.isLt
    have := a.isLt
    split_ifs <;> omega⟩

private theorem skip_unskip (a : Fin (k + 1)) (y : Fin (k + 2))
    (hy : y ≠ a.castSucc ∧ y ≠ a.succ) : skip a (unskip a y hy) = y := by
  have h₁ := Fin.val_ne_iff.mpr hy.1
  have h₂ := Fin.val_ne_iff.mpr hy.2
  rw [Fin.val_castSucc] at h₁
  rw [Fin.val_succ] at h₂
  ext
  rw [coe_skip]
  simp only [unskip]
  split_ifs <;> omega

/-- The arcs of `x` after joining `a` to `a + 1`: the partners of `a` and of `a + 1` become
partners of each other. -/
private abbrev reconnectPair (x : PlanarMatching (k + 2)) (a : Fin (k + 1)) :
    PerfectMatching (Fin (k + 2)) :=
  x.val.reconnect a.castSucc a.succ

private theorem succ_ne_castSucc (a : Fin (k + 1)) : a.succ ≠ a.castSucc :=
  Fin.castSucc_lt_succ.ne'

private theorem isAdjacentReconnect (x : PlanarMatching (k + 2)) (a : Fin (k + 1)) :
    IsAdjacentReconnect x.val.val (reconnectPair x a).val a.castSucc a.succ where
  noncrossing := x.property
  involutive := x.val.prop.involutive
  apply_ne := x.val.apply_ne
  adjacent w hw := by
    rw [Fin.mem_uIoo_iff_val, Fin.val_castSucc, Fin.val_succ] at hw
    omega
  ne := (succ_ne_castSucc a).symm
  apply_left := PerfectMatching.reconnect_val_self (succ_ne_castSucc a)
  apply_right := PerfectMatching.reconnect_val_right (succ_ne_castSucc a)
  apply_of_ne z h₁ h₂ := by
    have hne := succ_ne_castSucc a
    split_ifs with h₃ h₄
    · rw [← x.val.apply_eq_of_apply_eq h₃]
      exact PerfectMatching.reconnect_val_val_self hne
    · rw [← x.val.apply_eq_of_apply_eq h₄]
      exact PerfectMatching.reconnect_val_val_right hne
    · refine PerfectMatching.reconnect_val_of_ne h₁ h₂ (fun h => h₃ ?_) (fun h => h₄ ?_)
      · rw [h, x.val.apply_apply]
      · rw [h, x.val.apply_apply]

private theorem reconnectPair_val_skip_ne (x : PlanarMatching (k + 2)) (a : Fin (k + 1))
    (i : Fin k) :
    (reconnectPair x a).val (skip a i) ≠ a.castSucc ∧
      (reconnectPair x a).val (skip a i) ≠ a.succ := by
  have h := isAdjacentReconnect x a
  refine ⟨fun h' => skip_ne_succ a i ?_, fun h' => skip_ne_castSucc a i ?_⟩
  · rw [← (reconnectPair x a).apply_eq_of_apply_eq h', h.apply_left]
  · rw [← (reconnectPair x a).apply_eq_of_apply_eq h', h.apply_right]

/-- The partner of the point `i` after contracting `a` and `a + 1`. -/
private def contractFun (x : PlanarMatching (k + 2)) (a : Fin (k + 1)) (i : Fin k) : Fin k :=
  unskip a ((reconnectPair x a).val (skip a i)) (reconnectPair_val_skip_ne x a i)

private theorem skip_contractFun (x : PlanarMatching (k + 2)) (a : Fin (k + 1)) (i : Fin k) :
    skip a (contractFun x a i) = (reconnectPair x a).val (skip a i) :=
  skip_unskip _ _ _

private theorem contractFun_involutive (x : PlanarMatching (k + 2)) (a : Fin (k + 1)) :
    Function.Involutive (contractFun x a) := fun i =>
  (skip_strictMono a).injective <| by
    rw [skip_contractFun, skip_contractFun, (reconnectPair x a).apply_apply]

private theorem contractFun_ne (x : PlanarMatching (k + 2)) (a : Fin (k + 1)) (i : Fin k) :
    contractFun x a i ≠ i := fun h =>
  (reconnectPair x a).apply_ne (skip a i) (by rw [← skip_contractFun, h])

/-- **Contracting two consecutive boundary points** `a` and `a + 1` of a planar matching: join
them by a small arc outside the disc and delete them from the boundary. The partner of `a` and the
partner of `a + 1` become partners; every other arc is kept, and the remaining points are
renumbered in order. When `a` and `a + 1` are partners already, the small arc closes up a circle
and the remaining arcs are kept unchanged. -/
def contract (x : PlanarMatching (k + 2)) (a : Fin (k + 1)) : PlanarMatching k :=
  ⟨PerfectMatching.ofInvolutive (contractFun_involutive x a) (contractFun_ne x a),
    (isAdjacentReconnect x a).isNoncrossingMatching.of_semiconj (skip_strictMono a) fun i => by
      rw [PerfectMatching.ofInvolutive_apply, skip_contractFun]⟩

/-- The partner of a point after contraction: list the boundary points other than `a` and
`a + 1` in order by `a.castSucc.succAbove ∘ a.succAbove`; a point whose partner in `x` was `a` is
now joined to the partner of `a + 1`, a point whose partner was `a + 1` to the partner of `a`, and
every other point keeps its partner. -/
theorem succAbove_succAbove_contract_val (x : PlanarMatching (k + 2)) (a : Fin (k + 1))
    (i : Fin k) :
    a.castSucc.succAbove (a.succAbove ((x.contract a).val.val i)) =
      if x.val.val (a.castSucc.succAbove (a.succAbove i)) = a.castSucc then x.val.val a.succ
      else if x.val.val (a.castSucc.succAbove (a.succAbove i)) = a.succ then x.val.val a.castSucc
      else x.val.val (a.castSucc.succAbove (a.succAbove i)) := by
  have h := skip_contractFun x a i
  rw [(isAdjacentReconnect x a).apply_of_ne _ (skip_ne_castSucc a i) (skip_ne_succ a i)] at h
  unfold skip at h
  rw [contract, PerfectMatching.ofInvolutive_apply]
  exact h

end Contract

/-! ### Gluing along the middle -/

section Glue

variable {n p : ℕ}

/-- **Gluing across the middle**: in a planar matching of `n + m + (m + p)` points, contract the
`m` nested pairs of consecutive points around the middle, innermost first: the points `n + m - 1`
and `n + m`, then `n + m - 2` and `n + m + 1`, and so on. The remaining points are the first `n`
and the last `p`. -/
def glueMiddle : (m : ℕ) → PlanarMatching (n + m + (m + p)) → PlanarMatching (n + p)
  | 0, x => cast (by omega) x
  | m + 1, x => glueMiddle m ((cast (by omega) x).contract ⟨n + m, by omega⟩)

/-- The number of circles closed by `TauCeti.PlanarMatching.glueMiddle`: the number of times the
pair being contracted is an arc. -/
def glueMiddleCircles : (m : ℕ) → PlanarMatching (n + m + (m + p)) → ℕ
  | 0, _ => 0
  | m + 1, x =>
    glueMiddleCircles m ((cast (by omega) x).contract ⟨n + m, by omega⟩) +
      if (cast (k' := n + m + (m + p) + 2) (by omega) x).val.val ⟨n + m, by omega⟩ =
          ⟨n + m + 1, by omega⟩ then 1 else 0

@[simp]
theorem glueMiddle_zero (x : PlanarMatching (n + 0 + (0 + p))) :
    glueMiddle 0 x = cast (by omega) x := (rfl)

theorem glueMiddle_succ (m : ℕ) (x : PlanarMatching (n + (m + 1) + (m + 1 + p))) :
    glueMiddle (m + 1) x =
      glueMiddle m ((cast (k' := n + m + (m + p) + 2) (by omega) x).contract
        ⟨n + m, by omega⟩) := (rfl)

@[simp]
theorem glueMiddleCircles_zero (x : PlanarMatching (n + 0 + (0 + p))) :
    glueMiddleCircles 0 x = 0 := (rfl)

theorem glueMiddleCircles_succ (m : ℕ) (x : PlanarMatching (n + (m + 1) + (m + 1 + p))) :
    glueMiddleCircles (m + 1) x =
      glueMiddleCircles m ((cast (k' := n + m + (m + p) + 2) (by omega) x).contract
        ⟨n + m, by omega⟩) +
      if (cast (k' := n + m + (m + p) + 2) (by omega) x).val.val ⟨n + m, by omega⟩ =
          ⟨n + m + 1, by omega⟩ then 1 else 0 := (rfl)

end Glue

/-! ### Partners as numbers

To compute composites, the partner of a boundary point is read as a natural number, and the
contraction is described by explicit index arithmetic. -/

section Partner

variable {K K' : ℕ}

/-- The partner of the boundary point numbered `q`, as a number; numbers outside the boundary are
fixed. -/
private def pv (x : PlanarMatching K) (q : ℕ) : ℕ :=
  if h : q < K then x.val.val ⟨q, h⟩ else q

private theorem pv_of_lt (x : PlanarMatching K) {q : ℕ} (h : q < K) :
    pv x q = x.val.val ⟨q, h⟩ := by
  simp [pv, h]

private theorem pv_coe (x : PlanarMatching K) (i : Fin K) : pv x i = x.val.val i :=
  pv_of_lt x i.isLt

private theorem pv_lt (x : PlanarMatching K) {q : ℕ} (h : q < K) : pv x q < K := by
  rw [pv_of_lt x h]
  exact Fin.isLt _

private theorem pv_pv (x : PlanarMatching K) {q : ℕ} (h : q < K) : pv x (pv x q) = q := by
  rw [pv_of_lt x h, pv_coe, x.val.apply_apply]

private theorem pv_ne (x : PlanarMatching K) {q : ℕ} (h : q < K) : pv x q ≠ q := by
  rw [pv_of_lt x h]
  exact fun h' => x.val.apply_ne _ (Fin.ext h')

private theorem ext_pv {x y : PlanarMatching K} (h : ∀ q < K, pv x q = pv y q) : x = y :=
  PlanarMatching.ext fun i => Fin.ext <| by rw [← pv_coe, ← pv_coe, h i i.isLt]

private theorem pv_cast (h : K = K') (x : PlanarMatching K) (q : ℕ) :
    pv (cast h x) q = pv x q := by
  subst h
  simp

private theorem pv_append_left (x : PlanarMatching k) (y : PlanarMatching l) {q : ℕ}
    (h : q < k) : pv (append x y) q = pv x q := by
  rw [pv_of_lt _ (by omega), pv_of_lt x h]
  exact congrArg Fin.val (append_val_castAdd x y ⟨q, h⟩)

private theorem pv_append_right (x : PlanarMatching k) (y : PlanarMatching l) {q : ℕ}
    (h₁ : k ≤ q) (h₂ : q < k + l) : pv (append x y) q = k + pv y (q - k) := by
  rw [pv_of_lt _ h₂, pv_of_lt y (by omega)]
  have h := congrArg Fin.val (append_val_natAdd x y ⟨q - k, by omega⟩)
  simp only [Fin.natAdd_mk, Fin.val_natAdd] at h
  rw [← h]
  congr
  omega

private theorem pv_nested (n : ℕ) {q : ℕ} (h : q < n + n) : pv (nested n) q = n + n - 1 - q := by
  rw [pv_of_lt _ h, nested_val, Fin.revPerm_apply, Fin.val_rev, Fin.val_mk]
  omega

/-- The number of the `q`-th boundary point other than `a` and `a + 1`. -/
private def skipN (a q : ℕ) : ℕ := if q < a then q else q + 2

/-- The new partner of a point whose partner was `v`, once `a` and `a + 1` are joined. -/
private def joinN (x : PlanarMatching K) (a v : ℕ) : ℕ :=
  if v = a then pv x (a + 1) else if v = a + 1 then pv x a else v

/-- The renumbering of the boundary points other than `a` and `a + 1`. -/
private def unskipN (a v : ℕ) : ℕ := if v < a then v else v - 2

/-- The partner of a point after contraction, as a number. -/
private theorem pv_contract (x : PlanarMatching (k + 2)) (a : Fin (k + 1)) {q : ℕ} (hq : q < k) :
    pv (x.contract a) q = unskipN a (joinN x a (pv x (skipN a q))) := by
  set i : Fin k := ⟨q, hq⟩
  have hc : (x.contract a).val.val i = contractFun x a i := PerfectMatching.ofInvolutive_apply _ _ _
  have h₁ := skip_contractFun x a i
  rw [(isAdjacentReconnect x a).apply_of_ne _ (skip_ne_castSucc a i) (skip_ne_succ a i)] at h₁
  have hs : skipN a q = skip a i := by rw [coe_skip, skipN]
  have hA : pv x a = x.val.val a.castSucc := by rw [← Fin.val_castSucc a, pv_coe]
  have hA' : pv x (a + 1) = x.val.val a.succ := by rw [← Fin.val_succ a, pv_coe]
  have h₂ : joinN x a (x.val.val (skip a i)) = skip a (contractFun x a i) := by
    rw [h₁, joinN, hA, hA']
    have e₁ : ((x.val.val (skip a i) : ℕ) = a) ↔ x.val.val (skip a i) = a.castSucc := by
      rw [Fin.ext_iff, Fin.val_castSucc]
    have e₂ : ((x.val.val (skip a i) : ℕ) = a + 1) ↔ x.val.val (skip a i) = a.succ := by
      rw [Fin.ext_iff, Fin.val_succ]
    simp only [e₁, e₂]
    split_ifs <;> rfl
  rw [pv_of_lt _ hq, hc, hs, pv_coe, h₂, coe_skip, unskipN]
  split_ifs <;> omega

/-! ### Contracting next to a nested block -/

/-- The number of the boundary point `q` after `l` points are inserted before position `c`. -/
private def ins (c l q : ℕ) : ℕ := if q < c then q else q + l

/-- `x` is the planar matching `f` with the fully nested matching of `2 * j` points inserted before
position `c`: the inserted points `c, …, c + 2 * j - 1` are joined in nested pairs, and every
other point keeps its partner in `f`. -/
private structure IsNestedInsert {N : ℕ} (x : PlanarMatching K) (f : PlanarMatching N) (c j : ℕ) :
    Prop where
  card_eq : K = N + 2 * j
  le : c ≤ N
  block : ∀ s < j, pv x (c + s) = c + 2 * j - 1 - s
  outside : ∀ q < N, pv x (ins c (2 * j) q) = ins c (2 * j) (pv f q)

private theorem IsNestedInsert.cast {N : ℕ} {x : PlanarMatching K} {f : PlanarMatching N} {c j : ℕ}
    (h : IsNestedInsert x f c j) (hK : K = K') : IsNestedInsert (cast hK x) f c j where
  card_eq := hK ▸ h.card_eq
  le := h.le
  block s hs := by rw [pv_cast, h.block s hs]
  outside q hq := by rw [pv_cast, h.outside q hq]

/-- With no point inserted, `x` is `f`. -/
private theorem IsNestedInsert.eq_cast {N : ℕ} {x : PlanarMatching K} {f : PlanarMatching N} {c : ℕ}
    (h : IsNestedInsert x f c 0) : x = PlanarMatching.cast (by simpa using h.card_eq.symm) f :=
  ext_pv fun q hq => by
    have hK := h.card_eq
    have := h.outside q (by omega)
    simp only [ins, mul_zero, add_zero, ite_self] at this
    rw [pv_cast, this]

/-- **Pulling a strand straight from the left.** Joining the last point `c` before an inserted
nested block to the first point of the block shrinks the block by one arc on each side and moves
it one step to the left; no circle is closed. -/
private theorem IsNestedInsert.contract_left {N : ℕ} {x : PlanarMatching (k + 2)}
    {f : PlanarMatching N}
    {c c' j : ℕ} (h : IsNestedInsert x f c (j + 1)) (a : Fin (k + 1)) (ha : c = a + 1)
    (hc' : c' = a) : IsNestedInsert (x.contract a) f c' j ∧ pv x a ≠ a + 1 := by
  subst ha hc'
  have hK := h.card_eq
  have hle := h.le
  have b₀ := h.block 0 (by omega)
  rw [add_zero] at b₀
  have b₀' : pv x (a + 1 + 2 * j + 1) = a + 1 := by
    rw [show a + 1 + 2 * j + 1 = a + 1 + 2 * (j + 1) - 1 - 0 by omega, ← b₀, pv_pv x (by omega)]
  have hfa := h.outside a (by omega)
  rw [show ins (a + 1) (2 * (j + 1)) a = a by simp only [ins]; split_ifs <;> omega] at hfa
  refine ⟨⟨by omega, by omega, fun s hs => ?_, fun q hq => ?_⟩, ?_⟩
  · rw [pv_contract _ _ (by omega), show skipN a (a + s) = a + 1 + (s + 1) by
      simp only [skipN]; split_ifs <;> omega, h.block (s + 1) (by omega)]
    simp only [joinN, unskipN]
    split_ifs <;> omega
  · have hw := pv_lt f hq
    have hwq := pv_ne f hq
    rw [pv_contract _ _ (by simp only [ins]; split_ifs <;> omega)]
    by_cases hqa : q = a
    · subst hqa
      rw [show skipN a (ins a (2 * j) a) = a + 1 + 2 * j + 1 by
          simp only [skipN, ins]; split_ifs <;> omega, b₀']
      simp only [joinN, ite_eq_right (show (a : ℕ) + 1 ≠ a by omega), hfa, unskipN, ins]
      split_ifs <;> omega
    · rw [show skipN a (ins a (2 * j) q) = ins (a + 1) (2 * (j + 1)) q by
        simp only [skipN, ins]; split_ifs <;> omega, h.outside q hq]
      simp only [joinN, unskipN, ins]
      split_ifs <;> omega
  · rw [hfa]
    simp only [ins]
    split_ifs <;> omega

/-- **Pulling a strand straight from the right.** Joining the last point of an inserted nested
block to the first point after it shrinks the block by one arc on each side and moves it one step
to the right; no circle is closed. -/
private theorem IsNestedInsert.contract_right {N : ℕ} {x : PlanarMatching (k + 2)}
    {f : PlanarMatching N}
    {c c' j : ℕ} (h : IsNestedInsert x f c (j + 1)) (a : Fin (k + 1)) (ha : (a : ℕ) = c + 2 * j + 1)
    (hc' : c' = c + 1) : IsNestedInsert (x.contract a) f c' j ∧ pv x a ≠ a + 1 := by
  subst hc'
  have hK := h.card_eq
  have b₀ := h.block 0 (by omega)
  rw [add_zero] at b₀
  have b₀' : pv x a = c := by
    rw [ha, show c + 2 * j + 1 = c + 2 * (j + 1) - 1 - 0 by omega, ← b₀, pv_pv x (by omega)]
  have hfc := h.outside c (by omega)
  rw [show ins c (2 * (j + 1)) c = a + 1 by simp only [ins]; split_ifs <;> omega] at hfc
  refine ⟨⟨by omega, by omega, fun s hs => ?_, fun q hq => ?_⟩, ?_⟩
  · rw [pv_contract _ _ (by omega), show skipN a (c + 1 + s) = c + (s + 1) by
      simp only [skipN]; split_ifs <;> omega, h.block (s + 1) (by omega)]
    simp only [joinN, unskipN]
    split_ifs <;> omega
  · have hw := pv_lt f hq
    have hwq := pv_ne f hq
    rw [pv_contract _ _ (by simp only [ins]; split_ifs <;> omega)]
    by_cases hqc : q = c
    · rw [hqc, show skipN a (ins (c + 1) (2 * j) c) = c by
          simp only [skipN, ins]; split_ifs <;> omega, b₀]
      rw [hqc] at hw hwq
      simp only [joinN, unskipN, ins] at hfc ⊢
      split_ifs at hfc ⊢ <;> omega
    · rw [show skipN a (ins (c + 1) (2 * j) q) = ins c (2 * (j + 1)) q by
        simp only [skipN, ins]; split_ifs <;> omega, h.outside q hq]
      simp only [joinN, unskipN, ins]
      split_ifs <;> omega
  · rw [b₀']
    omega

/-- No circle is closed by contracting a pair `a`, `a + 1` that is not an arc. -/
private theorem val_ne_of_pv_ne {x : PlanarMatching (k + 2)} {a : Fin (k + 1)} {b : Fin (k + 2)}
    (h : pv x a ≠ a + 1) (ha : (a : ℕ) < k + 2) (hb : (b : ℕ) = a + 1) :
    x.val.val ⟨a, ha⟩ ≠ b := fun h' => h (by rw [pv_of_lt x ha, h', hb])

/-- Gluing across the middle when the right half begins with a nested block: all strands are
pulled straight, so the result is the left half and no circle is closed. -/
private theorem glueMiddle_of_isNestedInsert_left {n p : ℕ} {f : PlanarMatching (n + p)} :
    ∀ (j : ℕ) (x : PlanarMatching (n + j + (j + p))), IsNestedInsert x f (n + j) j →
      glueMiddle j x = f ∧ glueMiddleCircles j x = 0
  | 0, x, h => ⟨by rw [glueMiddle_zero, h.eq_cast, cast_cast, cast_refl, Equiv.refl_apply], rfl⟩
  | j + 1, x, h => by
    obtain ⟨h', hne⟩ := (h.cast (K' := n + j + (j + p) + 2) (by omega)).contract_left
      (c' := n + j) ⟨n + j, by omega⟩ (by simp; omega) (by simp)
    obtain ⟨ih₁, ih₂⟩ := glueMiddle_of_isNestedInsert_left j _ h'
    rw [glueMiddle_succ, glueMiddleCircles_succ, ih₂, zero_add,
      ite_eq_right (val_ne_of_pv_ne hne _ (by simp))]
    exact ⟨ih₁, rfl⟩

/-- Gluing across the middle when the left half ends with a nested block: all strands are pulled
straight, so the result is the right half and no circle is closed. -/
private theorem glueMiddle_of_isNestedInsert_right {n p : ℕ} {f : PlanarMatching (n + p)} :
    ∀ (j : ℕ), j ≤ n → ∀ (x : PlanarMatching (n + j + (j + p))), IsNestedInsert x f (n - j) j →
      glueMiddle j x = f ∧ glueMiddleCircles j x = 0
  | 0, _, x, h => ⟨by rw [glueMiddle_zero, h.eq_cast, cast_cast, cast_refl, Equiv.refl_apply], rfl⟩
  | j + 1, hj, x, h => by
    obtain ⟨h', hne⟩ := (h.cast (K' := n + j + (j + p) + 2) (by omega)).contract_right
      (c' := n - j) ⟨n + j, by omega⟩ (by simp; omega) (by omega)
    obtain ⟨ih₁, ih₂⟩ := glueMiddle_of_isNestedInsert_right j (by omega) _ h'
    rw [glueMiddle_succ, glueMiddleCircles_succ, ih₂, zero_add,
      ite_eq_right (val_ne_of_pv_ne hne _ (by simp))]
    exact ⟨ih₁, rfl⟩

private theorem isNestedInsert_append_nested {n p : ℕ} (x : PlanarMatching (n + p)) :
    IsNestedInsert (x.append (nested p)) x (n + p) p := by
  refine ⟨by omega, by omega, fun s hs => ?_, fun q hq => ?_⟩
  · rw [pv_append_right _ _ (by omega) (by omega), pv_nested _ (by omega)]
    omega
  · have := pv_lt x hq
    rw [show ins (n + p) (2 * p) q = q from ite_eq_left hq, pv_append_left _ _ hq,
      show ins (n + p) (2 * p) (pv x q) = pv x q from ite_eq_left this]

private theorem isNestedInsert_nested_append {n p : ℕ} (x : PlanarMatching (n + p)) :
    IsNestedInsert ((nested n).append x) x (n - n) n := by
  refine ⟨by omega, by omega, fun s hs => ?_, fun q hq => ?_⟩
  · rw [Nat.sub_self, zero_add, pv_append_left _ _ (by omega), pv_nested _ (by omega)]
    omega
  · have := pv_lt x hq
    rw [show ins (n - n) (2 * n) q = n + n + q by simp only [ins]; split_ifs <;> omega,
      pv_append_right _ _ (by omega) (by omega), show n + n + q - (n + n) = q by omega,
      show ins (n - n) (2 * n) (pv x q) = n + n + pv x q by simp only [ins]; split_ifs <;> omega]

/-- Gluing a planar matching to the fully nested matching on its right pulls every strand
straight: the result is the planar matching itself. -/
@[simp]
theorem glueMiddle_append_nested {n p : ℕ} (x : PlanarMatching (n + p)) :
    glueMiddle p (x.append (nested p)) = x :=
  (glueMiddle_of_isNestedInsert_left p _ (isNestedInsert_append_nested x)).1

/-- Gluing a planar matching to the fully nested matching on its right closes no circle. -/
@[simp]
theorem glueMiddleCircles_append_nested {n p : ℕ} (x : PlanarMatching (n + p)) :
    glueMiddleCircles p (x.append (nested p)) = 0 :=
  (glueMiddle_of_isNestedInsert_left p _ (isNestedInsert_append_nested x)).2

/-- Gluing the fully nested matching to a planar matching on its right pulls every strand
straight: the result is the planar matching itself. -/
@[simp]
theorem glueMiddle_nested_append {n p : ℕ} (x : PlanarMatching (n + p)) :
    glueMiddle n ((nested n).append x) = x :=
  (glueMiddle_of_isNestedInsert_right n le_rfl _ (isNestedInsert_nested_append x)).1

/-- Gluing the fully nested matching to a planar matching on its right closes no circle. -/
@[simp]
theorem glueMiddleCircles_nested_append {n p : ℕ} (x : PlanarMatching (n + p)) :
    glueMiddleCircles n ((nested n).append x) = 0 :=
  (glueMiddle_of_isNestedInsert_right n le_rfl _ (isNestedInsert_nested_append x)).2

/-! ### Partner helpers, transport, and reflection -/

private theorem coe_unskip_eq_unskipN (a : Fin (k + 1)) (y : Fin (k + 2))
    (hy : y ≠ a.castSucc ∧ y ≠ a.succ) :
    (unskip a y hy : ℕ) = unskipN a y := rfl

private theorem skipN_lt_and_ne {a q : ℕ} (hq : q < k) :
    skipN a q < k + 2 ∧ skipN a q ≠ a ∧ skipN a q ≠ a + 1 := by
  simp only [skipN]
  exact ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩

private theorem unskipN_skipN (a q : ℕ) : unskipN a (skipN a q) = q := by
  simp only [unskipN, skipN]; split_ifs <;> omega

private theorem skipN_unskipN {a q : ℕ} (h₁ : q ≠ a) (h₂ : q ≠ a + 1) :
    skipN a (unskipN a q) = q := by
  simp only [skipN, unskipN]; split_ifs <;> omega

private theorem unskipN_reflect {k a b q : ℕ} (hab : a + b = k) (hq : q < k + 2)
    (h₁ : q ≠ a) (h₂ : q ≠ a + 1) :
    unskipN b (k + 2 - 1 - q) = k - 1 - unskipN a q := by
  simp only [unskipN]; split_ifs <;> omega

private theorem val_mk_eq_mk_iff (x : PlanarMatching K) {q r : ℕ} (hq : q < K) (hr : r < K) :
    x.val.val ⟨q, hq⟩ = ⟨r, hr⟩ ↔ pv x q = r := by
  rw [pv_of_lt x hq, Fin.ext_iff]

private theorem val_castSucc_eq_succ_iff (x : PlanarMatching (k + 2)) (a : Fin (k + 1)) :
    x.val.val a.castSucc = a.succ ↔ pv x a = (a : ℕ) + 1 := by
  rw [← Fin.val_castSucc a, pv_coe, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]

private theorem joinN_pv_ne (x : PlanarMatching (k + 2)) (a : Fin (k + 1)) {s : ℕ}
    (hsa : s ≠ a) (hsa' : s ≠ (a : ℕ) + 1) :
    joinN x a (pv x s) ≠ a ∧ joinN x a (pv x s) ≠ (a : ℕ) + 1 := by
  have _ := a.isLt
  by_cases hs : s < k + 2
  · have hne_a : pv x a ≠ a := pv_ne x (by omega)
    have hne_a' : pv x ((a : ℕ) + 1) ≠ (a : ℕ) + 1 := pv_ne x (by omega)
    simp only [joinN]
    split_ifs with h₁ h₂
    · exact ⟨fun h => hsa' <| (pv_pv x hs).symm.trans
        ((congrArg (pv x) (h₁.trans h.symm)).trans (pv_pv x (by omega))), hne_a'⟩
    · exact ⟨hne_a, fun h => hsa <| (pv_pv x hs).symm.trans
        ((congrArg (pv x) (h₂.trans h.symm)).trans (pv_pv x (by omega)))⟩
    · exact ⟨h₁, h₂⟩
  · simp only [joinN, pv, hs, dite_false]; split_ifs <;> omega

/-- Juxtaposition commutes with transport of planar matchings. -/
theorem append_cast {k k' l l' : ℕ} (hk : k = k') (hl : l = l')
    (x : PlanarMatching k) (y : PlanarMatching l) :
    (cast hk x).append (cast hl y) = cast (congrArg₂ (· + ·) hk hl) (x.append y) := by
  subst hk hl; simp

/-- Contracting consecutive boundary points commutes with transport. -/
theorem contract_cast {k k' : ℕ} (h : k = k') (x : PlanarMatching (k + 2)) (a : Fin (k + 1)) :
    (cast (congrArg (· + 2) h) x).contract (Fin.cast (congrArg (· + 1) h) a) =
      cast h (x.contract a) := by
  subst h; simp

private theorem pv_reflect (x : PlanarMatching K) {q : ℕ} (hq : q < K) :
    pv (reflect K x) q = K - 1 - pv x (K - 1 - q) := by
  have hrev : (⟨q, hq⟩ : Fin K) = Fin.rev ⟨K - 1 - q, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  rw [pv_of_lt _ hq, pv_of_lt x (by omega), hrev, reflect_apply_val_apply, Fin.val_rev]; omega

/-- Reflecting a juxtaposition reverses the order of the two factors and reflects each. -/
theorem reflect_append {k l : ℕ} (x : PlanarMatching k) (y : PlanarMatching l) :
    reflect (k + l) (x.append y) = cast (Nat.add_comm l k) ((reflect l y).append (reflect k x)) :=
  ext_pv fun q hq => by
    rw [pv_reflect _ hq, pv_cast]
    by_cases hql : q < l
    · have _ := pv_lt y (q := l - 1 - q) (by omega)
      have hidx : k + l - 1 - q - k = l - 1 - q := by omega
      rw [pv_append_right _ _ (by omega) (by omega), pv_append_left _ _ hql, pv_reflect _ hql, hidx]
      omega
    · have _ := pv_lt x (q := k + l - 1 - q) (by omega)
      have hidx : k - 1 - (q - l) = k + l - 1 - q := by omega
      rw [pv_append_left _ _ (by omega), pv_append_right _ _ (by omega) (by omega),
        pv_reflect _ (by omega), hidx]; omega

/-- Reflecting a contraction at `a` is contracting the reflected matching at `Fin.rev a`. -/
theorem reflect_contract {k : ℕ} (x : PlanarMatching (k + 2)) (a : Fin (k + 1)) :
    reflect k (x.contract a) = (reflect (k + 2) x).contract (Fin.rev a) :=
  ext_pv fun q hq => by
    have _ := a.isLt
    have hrev : (Fin.rev a : ℕ) = k - a := by simp [Fin.val_rev]
    have hskip : k + 2 - 1 - skipN (Fin.rev a) q = skipN a (k - 1 - q) := by
      simp only [skipN, hrev]; split_ifs <;> omega
    set s := skipN a (k - 1 - q)
    have hs : s < k + 2 ∧ s ≠ a ∧ s ≠ (a : ℕ) + 1 := skipN_lt_and_ne (by omega)
    have _ := pv_lt x hs.1; have _ := pv_lt x (q := a) (by omega)
    have _ := pv_lt x (q := (a : ℕ) + 1) (by omega)
    have hjoin : joinN (reflect (k + 2) x) (Fin.rev a) (k + 2 - 1 - pv x s) =
        k + 2 - 1 - joinN x a (pv x s) := by
      have hrev₀ : k + 2 - 1 - (k - a + 1) = a := by omega
      have hrev₁ : k + 2 - 1 - (k - a) = (a : ℕ) + 1 := by omega
      simp only [joinN, hrev]
      rw [pv_reflect _ (by omega), pv_reflect _ (by omega), hrev₀, hrev₁]
      split_ifs <;> omega
    obtain ⟨hne₁, hne₂⟩ := joinN_pv_ne x a hs.2.1 hs.2.2
    have hlt_j : joinN x a (pv x s) < k + 2 := by simp only [joinN]; split_ifs <;> omega
    rw [pv_reflect _ hq, pv_contract _ _ (by omega), pv_contract _ _ hq,
      pv_reflect _ (skipN_lt_and_ne hq).1, hskip, hjoin]
    exact (unskipN_reflect (by omega) hlt_j hne₁ hne₂).symm

private theorem reflect_glueMiddle_aux {n p : ℕ} :
    ∀ (m : ℕ) (x : PlanarMatching (n + m + (m + p))),
      glueMiddle m (cast (by omega) (reflect (n + m + (m + p)) x)) =
        cast (Nat.add_comm n p) (reflect (n + p) (glueMiddle m x)) ∧
      glueMiddleCircles (n := p) (p := n) m (cast (by omega) (reflect (n + m + (m + p)) x)) =
        glueMiddleCircles (n := n) (p := p) m x
  | 0, x => ⟨by simp [← cast_reflect], rfl⟩
  | m + 1, x => by
    let y : PlanarMatching (n + m + (m + p) + 2) := cast (by omega) x
    let a : Fin (n + m + (m + p) + 1) := ⟨n + m, by omega⟩
    have hy : cast (k' := p + m + (m + n) + 2) (by omega)
        (cast (k' := p + (m + 1) + (m + 1 + n)) (by omega)
          (reflect (n + (m + 1) + (m + 1 + p)) x)) =
        cast (k' := p + m + (m + n) + 2) (by omega) (reflect (n + m + (m + p) + 2) y) := by
      simp [y, ← cast_reflect]
    have hrev : (⟨p + m, by omega⟩ : Fin (p + m + (m + n) + 1)) =
        Fin.cast (by omega) (Fin.rev a) := by ext; simp only [a, Fin.val_cast, Fin.val_rev]; omega
    have hc : (cast (k' := p + m + (m + n) + 2) (by omega)
        (reflect (n + m + (m + p) + 2) y)).contract ⟨p + m, by omega⟩ =
        cast (k' := p + m + (m + n)) (by omega) (reflect (n + m + (m + p)) (y.contract a)) := by
      rw [hrev, contract_cast (by omega), ← reflect_contract]
    have hind : ((cast (k' := p + m + (m + n) + 2) (by omega)
        (reflect (n + m + (m + p) + 2) y)).val.val ⟨p + m, by omega⟩ = ⟨p + m + 1, by omega⟩) ↔
        y.val.val ⟨n + m, by omega⟩ = ⟨n + m + 1, by omega⟩ := by
      have hidx : n + m + (m + p) + 2 - 1 - (p + m) = n + m + 1 := by omega
      rw [val_mk_eq_mk_iff, val_mk_eq_mk_iff, pv_cast, pv_reflect _ (by omega), hidx]
      have _ := pv_lt y (q := n + m + 1) (by omega)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hp : pv y (n + m + 1) = n + m := by omega
        exact (congrArg (pv y) hp.symm).trans (pv_pv y (by omega))
      · have hp := pv_pv y (q := n + m) (by omega)
        rw [h] at hp; omega
    obtain ⟨ih₁, ih₂⟩ := reflect_glueMiddle_aux m (y.contract a)
    exact ⟨by rw [glueMiddle_succ, glueMiddle_succ, hy, hc, ih₁],
      by rw [glueMiddleCircles_succ (n := p) (p := n), glueMiddleCircles_succ (n := n) (p := p),
           hy, hc, ih₂]; simp only [hind, y, a]⟩

/-- Gluing across the middle commutes with reflection, swapping the two outer boundary sizes. -/
theorem glueMiddle_reflect {n p : ℕ} (m : ℕ) (x : PlanarMatching (n + m + (m + p))) :
    glueMiddle m (cast (by omega) (reflect (n + m + (m + p)) x)) =
      cast (Nat.add_comm n p) (reflect (n + p) (glueMiddle m x)) :=
  (reflect_glueMiddle_aux m x).1

/-- Reflecting a planar matching before gluing across the middle closes the same number of
circles. -/
theorem glueMiddleCircles_reflect {n p : ℕ} (m : ℕ) (x : PlanarMatching (n + m + (m + p))) :
    glueMiddleCircles (n := p) (p := n) m (cast (by omega) (reflect (n + m + (m + p)) x)) =
      glueMiddleCircles (n := n) (p := p) m x :=
  (reflect_glueMiddle_aux m x).2

end Partner

end PlanarMatching

end TauCeti
