/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Basic
public import TauCeti.GroupTheory.Coxeter.NilCoxeter
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Coxeter generators acting on filtered modules

Let `F` be an `ℕ`-indexed family of submodules of a module `V` and let `T i` be endomorphisms,
indexed by the generators of a Coxeter system, raising the index by at most one. Suppose the
nilCoxeter relations hold up to lower index: `T i (T i x)` and the difference of the two braid
words of the pair `i, j` applied to `x ∈ F m` lie one step below the expected index. Then
every non-reduced word lowers the index of its value, and any two reduced expressions of the
same group element agree up to lower index
(`CoxeterSystem.prod_map_apply_mem_of_not_isReduced`,
`CoxeterSystem.prod_map_apply_sub_prod_map_apply_mem_of_isReduced`).

This is the straightening principle for algebras whose relations become those of a nilCoxeter
algebra after passing to an associated graded object, such as quiver Hecke algebras filtered by
the number of crossings. No monotonicity of `F`, finiteness of the Coxeter system or
commutativity of the coefficient ring is needed. For type `A`,
`TauCeti.prod_map_braidWord_coxeterMatrixA_apply_sub_mem` reduces the braid hypothesis to
distant commutation and the length-three braid relation.

The proof applies the word results `CoxeterSystem.prod_map_eq_zero_of_not_isReduced` and
`TauCeti.matsumoto` to the operators induced on the associated graded module of sequences.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
  {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
  {F : ℕ → Submodule k V} {T : B → Module.End k V}

/-! ### The associated graded module of sequences -/

variable (F) in
/-- The stage strictly below index `m`. -/
private def lower : ℕ → Submodule k V
  | 0 => ⊥
  | m + 1 => F m

private theorem lower_succ (m : ℕ) : lower F (m + 1) = F m := (rfl)

private theorem lower_le (m : ℕ) : lower F m ≤ F (m - 1) := by
  cases m with
  | zero => exact bot_le
  | succ m => exact le_rfl

private theorem map_mem_lower (hT : ∀ i m, ∀ x ∈ F m, T i x ∈ F (m + 1)) (i : B) {m : ℕ}
    {x : V} (hx : x ∈ lower F m) : T i x ∈ lower F (m + 1) := by
  cases m with
  | zero =>
    have hx0 : x = 0 := (Submodule.mem_bot k).mp hx
    rw [hx0, map_zero]
    exact zero_mem _
  | succ m => exact hT i m x hx

variable (T) in
/-- Application of `T i`, shifting a sequence by one place. -/
private def shift (i : B) : (ℕ → V) →ₗ[k] (ℕ → V) :=
  LinearMap.pi fun
    | 0 => 0
    | m + 1 => T i ∘ₗ LinearMap.proj m

private theorem shift_zero (i : B) (g : ℕ → V) : shift T i g 0 = 0 := (rfl)

private theorem shift_succ (i : B) (g : ℕ → V) (m : ℕ) : shift T i g (m + 1) = T i (g m) := (rfl)

variable (F) in
private def filtered : Submodule k (ℕ → V) := Submodule.pi Set.univ F

variable (F) in
private def lowerFiltered : Submodule k (ℕ → V) := Submodule.pi Set.univ (lower F)

private theorem mem_filtered {g : ℕ → V} : g ∈ filtered F ↔ ∀ m, g m ∈ F m := by
  simp [filtered, Submodule.mem_pi]

private theorem mem_lowerFiltered {g : ℕ → V} : g ∈ lowerFiltered F ↔ ∀ m, g m ∈ lower F m := by
  simp [lowerFiltered, Submodule.mem_pi]

private theorem shift_mem_filtered (hT : ∀ i m, ∀ x ∈ F m, T i x ∈ F (m + 1)) (i : B)
    {g : ℕ → V} (hg : g ∈ filtered F) : shift T i g ∈ filtered F := by
  rw [mem_filtered] at hg ⊢
  rintro (_ | m)
  · rw [shift_zero]
    exact zero_mem _
  · rw [shift_succ]
    exact hT i m _ (hg m)

private theorem shift_mem_lowerFiltered (hT : ∀ i m, ∀ x ∈ F m, T i x ∈ F (m + 1)) (i : B)
    {g : ℕ → V} (hg : g ∈ lowerFiltered F) : shift T i g ∈ lowerFiltered F := by
  rw [mem_lowerFiltered] at hg ⊢
  rintro (_ | m)
  · rw [shift_zero]
    exact zero_mem _
  · rw [shift_succ]
    exact map_mem_lower hT i (hg m)

variable (F) in
/-- The associated graded module: filtered sequences modulo sequences of lower index. -/
private abbrev Graded := filtered F ⧸ (lowerFiltered F).comap (filtered F).subtype

private theorem graded_mk_eq_zero_iff {g : filtered F} :
    (Submodule.Quotient.mk g : Graded F) = 0 ↔ ∀ m, (g : ℕ → V) m ∈ lower F m := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
    mem_lowerFiltered]

private theorem graded_mk_eq_mk_iff {g g' : filtered F} :
    (Submodule.Quotient.mk g : Graded F) = Submodule.Quotient.mk g' ↔
      ∀ m, (g : ℕ → V) m - (g' : ℕ → V) m ∈ lower F m := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, mem_lowerFiltered]
  simp only [Submodule.coe_sub, Pi.sub_apply]

private theorem gradedEnd_ext {f f' : Module.End k (Graded F)}
    (h : ∀ g : filtered F, f (Submodule.Quotient.mk g) = f' (Submodule.Quotient.mk g)) :
    f = f' :=
  Submodule.linearMap_qext _ (LinearMap.ext h)

private def filteredShift (hT : ∀ i m, ∀ x ∈ F m, T i x ∈ F (m + 1)) (i : B) :
    filtered F →ₗ[k] filtered F :=
  (shift T i).restrict fun _ hg => shift_mem_filtered hT i hg

/-- The operator induced by `T i` on the associated graded module. -/
private def gradedShift (hT : ∀ i m, ∀ x ∈ F m, T i x ∈ F (m + 1)) (i : B) :
    Module.End k (Graded F) :=
  Submodule.mapQ _ _ (filteredShift hT i) fun _ hg => shift_mem_lowerFiltered hT i hg

variable (hT : ∀ i m, ∀ x ∈ F m, T i x ∈ F (m + 1))

private theorem prod_map_gradedShift_mk (ω : List B) (g : filtered F) :
    (ω.map (gradedShift hT)).prod (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk ((ω.map (filteredShift hT)).prod g) := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, gradedShift]
    exact Submodule.mapQ_apply _ _ _ _

private theorem coe_prod_map_filteredShift_apply (ω : List B) (g : filtered F) (m : ℕ) :
    ((ω.map (filteredShift hT)).prod g : ℕ → V) m =
      if ω.length ≤ m then (ω.map T).prod ((g : ℕ → V) (m - ω.length)) else 0 := by
  induction ω generalizing m with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, filteredShift,
      LinearMap.coe_restrict_apply]
    rcases m with _ | m
    · simp [shift_zero]
    · rw [shift_succ, ih m]
      by_cases hm : ω.length ≤ m
      · simp [hm, mul_apply_eq_comp]
      · simp [hm]

private theorem prod_map_gradedShift_eq_zero {ω : List B}
    (h : ∀ m, ∀ z ∈ F m, (ω.map T).prod z ∈ lower F (m + ω.length)) :
    (ω.map (gradedShift hT)).prod = 0 := by
  refine gradedEnd_ext fun g => ?_
  rw [prod_map_gradedShift_mk, LinearMap.zero_apply, graded_mk_eq_zero_iff]
  intro m
  rw [coe_prod_map_filteredShift_apply]
  split_ifs with hm
  · simpa [Nat.sub_add_cancel hm] using h _ _ (mem_filtered.mp g.property (m - ω.length))
  · exact zero_mem _

private theorem prod_map_gradedShift_eq {ω ω' : List B} (hl : ω.length = ω'.length)
    (h : ∀ m, ∀ z ∈ F m, (ω.map T).prod z - (ω'.map T).prod z ∈ lower F (m + ω.length)) :
    (ω.map (gradedShift hT)).prod = (ω'.map (gradedShift hT)).prod := by
  refine gradedEnd_ext fun g => ?_
  rw [prod_map_gradedShift_mk, prod_map_gradedShift_mk, graded_mk_eq_mk_iff]
  intro m
  rw [coe_prod_map_filteredShift_apply, coe_prod_map_filteredShift_apply, ← hl]
  split_ifs with hm
  · simpa [Nat.sub_add_cancel hm] using h _ _ (mem_filtered.mp g.property (m - ω.length))
  · simp

private theorem single_mem_filtered {m : ℕ} {x : V} (hx : x ∈ F m) :
    Pi.single m x ∈ filtered F := by
  classical
  rw [mem_filtered]
  intro j
  by_cases hj : j = m
  · subst hj
    simpa using hx
  · simp [hj]

/-- A word whose induced graded operator vanishes lowers the index of its values. -/
private theorem mem_lower_of_prod_map_gradedShift_eq_zero {ω : List B}
    (h : (ω.map (gradedShift hT)).prod = 0) {m : ℕ} {x : V} (hx : x ∈ F m) :
    (ω.map T).prod x ∈ lower F (m + ω.length) := by
  have h' := LinearMap.congr_fun h (Submodule.Quotient.mk ⟨_, single_mem_filtered hx⟩)
  rw [prod_map_gradedShift_mk, LinearMap.zero_apply, graded_mk_eq_zero_iff] at h'
  simpa [coe_prod_map_filteredShift_apply] using h' (m + ω.length)

/-- Two words of the same length inducing the same graded operator agree up to lower index. -/
private theorem sub_mem_lower_of_prod_map_gradedShift_eq {ω ω' : List B}
    (hl : ω.length = ω'.length)
    (h : (ω.map (gradedShift hT)).prod = (ω'.map (gradedShift hT)).prod) {m : ℕ} {x : V}
    (hx : x ∈ F m) : (ω.map T).prod x - (ω'.map T).prod x ∈ lower F (m + ω.length) := by
  have h' := LinearMap.congr_fun h (Submodule.Quotient.mk ⟨_, single_mem_filtered hx⟩)
  rw [prod_map_gradedShift_mk, prod_map_gradedShift_mk, graded_mk_eq_mk_iff] at h'
  simpa [coe_prod_map_filteredShift_apply, hl] using h' (m + ω.length)

variable (hself : ∀ i m, ∀ x ∈ F m, T i (T i x) ∈ F (m + 1))
  (hbraid : ∀ i j m, ∀ x ∈ F m,
    ((braidWord M i j).map T).prod x - ((braidWord M j i).map T).prod x ∈ F (m + M i j - 1))

include hself in
private theorem gradedShift_mul_self (i : B) : gradedShift hT i * gradedShift hT i = 0 := by
  simpa using prod_map_gradedShift_eq_zero hT (ω := [i, i]) fun m z hz => by
    rw [List.length_cons, List.length_singleton, lower_succ]
    simpa [mul_apply_eq_comp] using hself i m z hz

include hT hbraid in
private theorem prod_map_gradedShift_braidWord (i j : B) :
    ((braidWord M i j).map (gradedShift hT)).prod =
      ((braidWord M j i).map (gradedShift hT)).prod := by
  have hl : (braidWord M i j).length = (braidWord M j i).length := by
    simp [M.symmetric i j]
  refine prod_map_gradedShift_eq hT hl fun m z hz => ?_
  rcases Nat.eq_zero_or_pos (M i j) with h0 | hpos
  · have hji : M j i = 0 := by rw [M.symmetric]; exact h0
    simp [braidWord, h0, hji, alternatingWord]
  · have hlen : m + (braidWord M i j).length = (m + M i j - 1) + 1 := by simp; omega
    rw [hlen]
    exact hbraid i j m z hz

variable (cs : CoxeterSystem M W)

include hT hself hbraid in
/-- **Non-reduced words lower the index.** If the generators act by operators raising the index
by at most one, and satisfy the nilCoxeter relations up to lower index, then a non-reduced word
applied to an element of index `m` has index at most `m + ℓ - 1`, where `ℓ` is its length. -/
theorem prod_map_apply_mem_of_not_isReduced {ω : List B} (hω : ¬cs.IsReduced ω) {m : ℕ}
    {x : V} (hx : x ∈ F m) : (ω.map T).prod x ∈ F (m + ω.length - 1) :=
  lower_le _ <| mem_lower_of_prod_map_gradedShift_eq_zero hT
    (cs.prod_map_eq_zero_of_not_isReduced (gradedShift hT) (gradedShift_mul_self hT hself)
      (prod_map_gradedShift_braidWord hT hbraid) hω) hx

include hT hbraid in
/-- **Reduced expressions agree up to lower index.** If the generators act by operators raising
the index by at most one, and satisfy the braid relations up to lower index, then two reduced
expressions of the same group element, applied to an element of index `m`, agree up to index
`m + ℓ - 1`, where `ℓ` is their common length. -/
theorem prod_map_apply_sub_prod_map_apply_mem_of_isReduced {ω ω' : List B}
    (hω : cs.IsReduced ω) (hω' : cs.IsReduced ω') (hprod : cs.wordProd ω = cs.wordProd ω')
    {m : ℕ} {x : V} (hx : x ∈ F m) :
    (ω.map T).prod x - (ω'.map T).prod x ∈ F (m + ω.length - 1) :=
  lower_le _ <| sub_mem_lower_of_prod_map_gradedShift_eq hT (by rw [← hω, ← hω', hprod])
    (TauCeti.matsumoto cs (gradedShift hT) (prod_map_gradedShift_braidWord hT hbraid) hω hω'
      hprod) hx

end CoxeterSystem

namespace TauCeti

variable {k V : Type*} [Ring k] [AddCommGroup V] [Module k V] {F : ℕ → Submodule k V}

/-- For type `A`, the braid hypothesis of `CoxeterSystem.prod_map_apply_mem_of_not_isReduced`
follows from commutation of distant generators up to an error in `F (l + 1)` and the
length-three braid relation of adjacent generators up to an error in `F (l + 2)`, for inputs in
`F l`; in both cases the error lies one index below the expected index. -/
theorem prod_map_braidWord_coxeterMatrixA_apply_sub_mem {m : ℕ} {T : Fin m → Module.End k V}
    (hcomm : ∀ {i j : Fin m}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      ∀ l, ∀ x ∈ F l, T i (T j x) - T j (T i x) ∈ F (l + 1))
    (hbraid : ∀ {i j : Fin m}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      ∀ l, ∀ x ∈ F l, T i (T j (T i x)) - T j (T i (T j x)) ∈ F (l + 2))
    (i j : Fin m) (l : ℕ) (x : V) (hx : x ∈ F l) :
    ((CoxeterSystem.braidWord (CoxeterMatrix.A m) i j).map T).prod x -
        ((CoxeterSystem.braidWord (CoxeterMatrix.A m) j i).map T).prod x ∈
      F (l + CoxeterMatrix.A m i j - 1) := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  have hv : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · rw [CoxeterSystem.braidWord, coxeterMatrixA_eq_three hadj, CoxeterSystem.braidWord,
      coxeterMatrixA_eq_three hadj.symm, prod_map_alternatingWord_three,
      prod_map_alternatingWord_three]
    simpa [mul_apply_eq_comp] using neg_mem (hbraid hadj l x hx)
  · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    rw [CoxeterSystem.braidWord, coxeterMatrixA_eq_two h2, CoxeterSystem.braidWord,
      coxeterMatrixA_eq_two h2.symm, prod_map_alternatingWord_two,
      prod_map_alternatingWord_two]
    simpa [mul_apply_eq_comp] using hcomm h2 l x hx

end TauCeti
