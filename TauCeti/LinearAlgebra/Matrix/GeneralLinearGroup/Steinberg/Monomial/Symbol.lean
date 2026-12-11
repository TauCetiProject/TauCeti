/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Monomial
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Symbol
import TauCeti.GroupTheory.Commutator.Basic

/-!
# Steinberg symbols in the finite-rank Steinberg group

Let `R` be a ring and `ι` a finite index type. For commuting units `u, v` and pairwise distinct
indices `i, j, k`, the commutator `⁅h_{ij}(u), h_{ik}(v)⁆` of diagonal elements of the Steinberg
group `St_ι(R)` maps to the commutator of the commuting diagonal matrices `diag(u at i, u⁻¹ at j)`
and `diag(v at i, v⁻¹ at k)`. So it lies in the monomial kernel
`C_ι(R) = W_ι(R) ∩ ker (St_ι(R) → GL ι R)`, which is central (Milnor, Lemma 9.5).

When all units of `R` commute, for instance when `R` is commutative, centrality makes these
commutators behave like symbols already in finite rank, without passing to the stable group
(Milnor, §9):

* they do not depend on the triple `(i, j, k)`: conjugating by a Weyl element `w_{ab}(1)` moves
  the triple by the transposition of `a` and `b`, and changes the two diagonal elements only by
  central factors, while it fixes the central commutator;
* they are bimultiplicative and skew-symmetric (Milnor, Lemma 9.7);
* they satisfy `{u, -u} = 1` and, over a commutative ring, the Steinberg relation `{u, v} = 1`
  for `u + v = 1` (Milnor, Lemma 9.8).

For `St_n(R) = St_{Fin n}(R)` with `n ≥ 3` this defines the **finite-rank Steinberg symbol**
`{u, v}_n = ⁅h_{01}(u), h_{02}(v)⁆`. It is compatible with ring homomorphisms and with
stabilization, and its image in the stable Steinberg group `St(R)` is the Steinberg symbol `{u, v}`
of `K₂(R)`. The symbol `{-1, -1}_n` is the fourth power of every `w_{ij}(1)`; over `ℤ` this is the
element of Milnor's Theorem 10.1. By a theorem of Steinberg (Milnor, Theorem 9.11) the symbols
`{u, v}_n` generate the monomial kernel of a commutative ring; for a field this is the step towards
generation of `K₂` by symbols.

## Main definitions

* `TauCeti.IndexedSteinbergGroup.symbol`: the finite-rank Steinberg symbol
  `{u, v}_n = ⁅h_{01}(u), h_{02}(v)⁆ ∈ St_n(R)`.

## Main results

* `TauCeti.IndexedSteinbergGroup.commutatorElement_h_h_mem_monomialKernel`,
  `TauCeti.IndexedSteinbergGroup.commutatorElement_h_h_mem_center`: commutators of diagonal
  elements at commuting units lie in the monomial kernel, and are central.
* `TauCeti.IndexedSteinbergGroup.commutatorElement_h_h_eq_commutatorElement_h_h`: the commutator
  `⁅h_{ij}(u), h_{ik}(v)⁆` does not depend on the pairwise distinct triple `(i, j, k)`.
* `TauCeti.IndexedSteinbergGroup.commutatorElement_h_h_mul_left`,
  `TauCeti.IndexedSteinbergGroup.commutatorElement_h_h_mul_right`,
  `TauCeti.IndexedSteinbergGroup.commutatorElement_h_h_neg`,
  `TauCeti.IndexedSteinbergGroup.commutatorElement_h_h_of_add_eq_one`: bimultiplicativity, the
  relation `{u, -u} = 1` and the Steinberg relation in finite rank.
* `TauCeti.IndexedSteinbergGroup.commutatorElement_h_h_eq_symbol`,
  `TauCeti.IndexedSteinbergGroup.symbol_eq_h_mul_inv_mul_inv`: every such commutator in `St_n(R)`
  is `{u, v}_n`, which is the toral defect `h_{ik}(u v) h_{ik}(u)⁻¹ h_{ik}(v)⁻¹` at every pair.
* `TauCeti.IndexedSteinbergGroup.symbol_mul_left`, `TauCeti.IndexedSteinbergGroup.symbol_mul_right`,
  `TauCeti.IndexedSteinbergGroup.symbol_inv`, `TauCeti.IndexedSteinbergGroup.symbol_neg_self`,
  `TauCeti.IndexedSteinbergGroup.symbol_of_add_eq_one`: bimultiplicativity, skew-symmetry
  `{u, v}_n⁻¹ = {v, u}_n`, `{u, -u}_n = 1` and the Steinberg relation.
* `TauCeti.IndexedSteinbergGroup.map_symbol`,
  `TauCeti.IndexedSteinbergGroup.stabilize_symbol`,
  `TauCeti.IndexedSteinbergGroup.ofFin_symbol`: compatibility with ring homomorphisms and
  stabilization, and the image in `St(R)` is the Steinberg symbol.
* `TauCeti.IndexedSteinbergGroup.symbol_neg_one_neg_one`: `{-1, -1}_n = w_{ij}(1)⁴`.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §9,
  Lemmas 9.5 to 9.8, and §10, Theorem 10.1.
-/

public section

open scoped commutatorElement

namespace TauCeti

namespace IndexedSteinbergGroup

variable {ι R : Type*} [Ring R]

/-! ### Commutators of diagonal elements in finite rank -/

section FiniteIndex

variable [Fintype ι] [DecidableEq ι]

/-- For commuting units `u` and `v`, the commutator of two diagonal elements `h_{ij}(u)` and
`h_{kl}(v)` lies in the monomial kernel `C_ι(R)`: both lie in the monomial subgroup, and their
images are commuting diagonal matrices. -/
theorem commutatorElement_h_h_mem_monomialKernel {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    {u v : Rˣ} (huv : Commute u v) : ⁅h hij u, h hkl v⁆ ∈ monomialKernel ι R := by
  rw [mem_monomialKernel_iff, commutatorElement_def]
  have hu := h_mem_monomialSubgroup hij u
  have hv := h_mem_monomialSubgroup hkl v
  refine ⟨mul_mem (mul_mem (mul_mem hu hv) (inv_mem hu)) (inv_mem hv), ?_⟩
  rw [← commutatorElement_def, ← MonoidHom.mem_ker, toGL.commutatorElement_mem_ker_iff, toGL_h,
    toGL_h]
  -- Single-coordinate functions commute when their values do.
  have hsingle (a b : ι) {x y : Rˣ} (hxy : Commute x y) :
      Commute (Pi.mulSingle a x : ι → Rˣ) (Pi.mulSingle b y) := by
    by_cases hab : a = b
    · subst hab
      exact hxy.map (MonoidHom.mulSingle (fun _ : ι ↦ Rˣ) a)
    · exact Pi.mulSingle_commute (f := fun _ : ι ↦ Rˣ) hab x y
  refine Commute.map (Commute.mul_left ?_ ?_) _ <;> refine Commute.mul_right ?_ ?_ <;>
    refine hsingle _ _ ?_
  exacts [huv, huv.inv_right, huv.inv_left, huv.inv_left.inv_right]

omit [DecidableEq ι] in
/-- When `ι` has at least three elements, the commutator of two diagonal elements `h_{ij}(u)` and
`h_{kl}(v)` at commuting units is central in `St_ι(R)`. -/
theorem commutatorElement_h_h_mem_center (hι : 3 ≤ Fintype.card ι) {i j k l : ι} (hij : i ≠ j)
    (hkl : k ≠ l) {u v : Rˣ} (huv : Commute u v) :
    ⁅h hij u, h hkl v⁆ ∈ Subgroup.center (IndexedSteinbergGroup ι R) := by
  classical
  exact monomialKernel_le_center hι (commutatorElement_h_h_mem_monomialKernel hij hkl huv)

end FiniteIndex

section CommUnits

variable [Finite ι] [IsMulCommutative Rˣ]

/-- When the units of `R` commute, every commutator `⁅h_{ij}(a), h_{ik}(b)⁆` at pairwise distinct
`i, j, k` is central. -/
private theorem forall_commutatorElement_h_h_mem_center {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (a b : Rˣ) :
    ⁅h hij a, h hik b⁆ ∈ Subgroup.center (IndexedSteinbergGroup ι R) := by
  have := Fintype.ofFinite ι
  classical
  exact commutatorElement_h_h_mem_center (Fintype.two_lt_card_iff.2 ⟨i, j, k, hij, hik, hjk⟩)
    hij hik (mul_comm' a b)

/-- **Bimultiplicativity of symbols in finite rank, left variable.** When the units of `R`
commute and `i, j, k` are pairwise distinct,
`⁅h_{ij}(u u'), h_{ik}(v)⁆ = ⁅h_{ij}(u), h_{ik}(v)⁆ ⁅h_{ij}(u'), h_{ik}(v)⁆` in `St_ι(R)`. -/
theorem commutatorElement_h_h_mul_left {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u u' v : Rˣ) :
    ⁅h hij (u * u'), h hik v⁆ = ⁅h hij u, h hik v⁆ * ⁅h hij u', h hik v⁆ :=
  commutatorElement_h_h_mul_left_of_forall_mem_center hij hik hjk
    (forall_commutatorElement_h_h_mem_center hij hik hjk) u u' v

/-- **Bimultiplicativity of symbols in finite rank, right variable.** When the units of `R`
commute and `i, j, k` are pairwise distinct,
`⁅h_{ij}(u), h_{ik}(v v')⁆ = ⁅h_{ij}(u), h_{ik}(v)⁆ ⁅h_{ij}(u), h_{ik}(v')⁆` in `St_ι(R)`. -/
theorem commutatorElement_h_h_mul_right {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u v v' : Rˣ) :
    ⁅h hij u, h hik (v * v')⁆ = ⁅h hij u, h hik v⁆ * ⁅h hij u, h hik v'⁆ :=
  commutatorElement_h_h_mul_right_of_forall_mem_center hij hik hjk
    (forall_commutatorElement_h_h_mem_center hij hik hjk) u v v'

/-- **The relation `{u, -u} = 1` in finite rank.** When the units of `R` commute, `h_{ij}(u)` and
`h_{ik}(-u)` commute in `St_ι(R)`, for pairwise distinct `i, j, k`. -/
theorem commutatorElement_h_h_neg {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u : Rˣ) : ⁅h hij u, h hik (-u)⁆ = 1 :=
  commutatorElement_h_h_neg_of_forall_mem_center hij hik hjk
    (forall_commutatorElement_h_h_mem_center hij hik hjk) u

/-- Modulo central factors, `h_{pq}(c u) h_{pq}(c)⁻¹` is `h_{pq}(u)`, so these products of
diagonal elements have the same commutators as the `h_{pq}(u)`. -/
private theorem commutatorElement_h_mul_h_inv_h_mul_h_inv {p q r : ι} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (c u c' v : Rˣ) :
    ⁅h hpq (c * u) * (h hpq c)⁻¹, h hpr (c' * v) * (h hpr c')⁻¹⁆ = ⁅h hpq u, h hpr v⁆ := by
  -- With `m` a third index, `h_{ab}(c u) h_{ab}(c)⁻¹ = h_{ab}(u) ⁅h_{ab}(u), h_{am}(c)⁆⁻¹`.
  have hdefect {a b m : ι} (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) (c u : Rˣ) :
      ∃ z ∈ Subgroup.center (IndexedSteinbergGroup ι R), h hab (c * u) * (h hab c)⁻¹ =
        h hab u * z := by
    have hz := inv_mem (forall_commutatorElement_h_h_mem_center hab ham hbm u c)
    refine ⟨_, hz, ?_⟩
    rw [h_mul hab ham hbm u c, Subgroup.mem_center_iff.mp hz, mul_assoc, mul_assoc,
      mul_inv_cancel, mul_one]
  obtain ⟨z, hz, hzu⟩ := hdefect hpq hpr hqr c u
  obtain ⟨z', hz', hzv⟩ := hdefect hpr hpq hqr.symm c' v
  rw [hzu, hzv, commutatorElement_mul_mul_of_mem_center hz hz']

open scoped IsMulCommutative in
/-- Conjugation by the Weyl element `w_{ab}(1)` shows that the commutator `⁅h_{ij}(u), h_{ik}(v)⁆`
is unchanged when the transposition of `a` and `b` is applied to the indices. -/
private theorem commutatorElement_h_h_eq_swap [DecidableEq ι] {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (a b : ι) (u v : Rˣ) :
    ⁅h hij u, h hik v⁆ = ⁅h ((Equiv.swap a b).injective.ne hij) u,
      h ((Equiv.swap a b).injective.ne hik) v⁆ := by
  have := Fintype.ofFinite ι
  by_cases hab : a = b
  · subst hab
    congr 1 <;> exact h_congr (by simp) (by simp) rfl
  have hι : 3 ≤ Fintype.card ι := Fintype.two_lt_card_iff.2 ⟨i, j, k, hij, hik, hjk⟩
  set g := w hab (1 : Rˣ)
  have hg := w_mem_monomialSubgroup hab (1 : Rˣ)
  have hgσ := toGL_w hab (1 : Rˣ)
  set d : ι → Rˣ := Pi.mulSingle a (-1⁻¹) * Pi.mulSingle b 1
  calc ⁅h hij u, h hik v⁆ = g * ⁅h hij u, h hik v⁆ * g⁻¹ := by
        rw [Subgroup.mem_center_iff.mp (forall_commutatorElement_h_h_mem_center hij hik hjk u v) g,
          mul_inv_cancel_right]
    _ = ⁅g * h hij u * g⁻¹, g * h hik v * g⁻¹⁆ := by
        simp only [← MulAut.conj_apply, map_commutatorElement]
    _ = ⁅h ((Equiv.swap a b).injective.ne hij) (d i * (d j)⁻¹ * u) *
            (h ((Equiv.swap a b).injective.ne hij) (d i * (d j)⁻¹))⁻¹,
          h ((Equiv.swap a b).injective.ne hik) (d i * (d k)⁻¹ * v) *
            (h ((Equiv.swap a b).injective.ne hik) (d i * (d k)⁻¹))⁻¹⁆ := by
        rw [mul_h_mul_inv_of_toGL_eq hι hg hgσ hij, mul_h_mul_inv_of_toGL_eq hι hg hgσ hik,
          mul_right_comm (d i) u, mul_right_comm (d i) v]
    _ = _ := commutatorElement_h_mul_h_inv_h_mul_h_inv _ _
        ((Equiv.swap a b).injective.ne hjk) _ _ _ _

/-- Applying any permutation `σ` to the indices does not change the commutator
`⁅h_{ij}(u), h_{ik}(v)⁆`, by induction on `σ` as a product of transpositions. -/
private theorem commutatorElement_h_h_eq_perm (σ : Equiv.Perm ι) {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (u v : Rˣ) :
    ⁅h hij u, h hik v⁆ = ⁅h (σ.injective.ne hij) u, h (σ.injective.ne hik) v⁆ := by
  classical
  induction σ using Equiv.Perm.swap_induction_on generalizing i j k with
  | one => rfl
  | swap_mul τ a b _ ih =>
    rw [ih hij hik hjk, commutatorElement_h_h_eq_swap (τ.injective.ne hij) (τ.injective.ne hik)
      (τ.injective.ne hjk) a b]
    exact congrArg₂ (⁅·, ·⁆)
      (h_congr (Equiv.Perm.mul_apply ..).symm (Equiv.Perm.mul_apply ..).symm rfl)
      (h_congr (Equiv.Perm.mul_apply ..).symm (Equiv.Perm.mul_apply ..).symm rfl)

/-- **Symbols do not depend on the indices.** When the units of `R` commute, the commutator
`⁅h_{ij}(u), h_{ik}(v)⁆` in `St_ι(R)` is the same for all pairwise distinct triples
`(i, j, k)`. -/
theorem commutatorElement_h_h_eq_commutatorElement_h_h {i j k i' j' k' : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k') (u v : Rˣ) :
    ⁅h hij u, h hik v⁆ = ⁅h hij' u, h hik' v⁆ := by
  have hinj {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      Function.Injective ![a, b, c] := by
    refine Fin.cons_injective_iff.2 ⟨?_, Matrix.injective_pair_iff_ne.2 hbc⟩
    simp [hab, hac]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ (hinj hij hik hjk) (hinj hij' hik' hjk')
  rw [commutatorElement_h_h_eq_perm σ hij hik hjk]
  exact congrArg₂ (⁅·, ·⁆) (h_congr (by simpa using hσ 0) (by simpa using hσ 1) rfl)
    (h_congr (by simpa using hσ 0) (by simpa using hσ 2) rfl)

end CommUnits

/-- **The Steinberg relation in finite rank.** Over a commutative ring, if `u + v = 1` for units
`u` and `v`, then `h_{ij}(u)` and `h_{ik}(v)` commute in `St_ι(R)`, for pairwise distinct
`i, j, k`. -/
theorem commutatorElement_h_h_of_add_eq_one {R : Type*} [CommRing R] [Finite ι] {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {u v : Rˣ} (huv : (u : R) + v = 1) :
    ⁅h hij u, h hik v⁆ = 1 := by
  have hmul := commutatorElement_h_h_mul_right hij hik hjk u v v⁻¹
  rwa [mul_inv_cancel, h_one, commutatorElement_one_right,
    commutatorElement_h_h_inv_of_add_eq_one hij hik hjk huv, mul_one, eq_comm] at hmul

/-! ### The finite-rank Steinberg symbol -/

section Symbol

variable {n : ℕ}

/-- The finite-rank Steinberg symbol `{u, v}_n = ⁅h_{01}(u), h_{02}(v)⁆` in `St_n(R)`, for
`n ≥ 3`. When the units of `R` commute it lies in the monomial kernel, it equals
`⁅h_{ij}(u), h_{ik}(v)⁆` for all pairwise distinct `i, j, k`
(`TauCeti.IndexedSteinbergGroup.commutatorElement_h_h_eq_symbol`), and its image in `St(R)` is
the Steinberg symbol `{u, v}` (`TauCeti.IndexedSteinbergGroup.ofFin_symbol`). -/
def symbol (hn : 3 ≤ n) (u v : Rˣ) : IndexedSteinbergGroup (Fin n) R :=
  ⁅h (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨1, by omega⟩) (by simp) u,
    h (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨2, by omega⟩) (by simp) v⁆

/-- `{u, v}_n` is the commutator of `h_{01}(u)` and `h_{02}(v)`. -/
theorem symbol_def (hn : 3 ≤ n) (u v : Rˣ) :
    symbol (R := R) hn u v = ⁅h (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨1, by omega⟩) (by simp) u,
      h (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨2, by omega⟩) (by simp) v⁆ := by
  rw [symbol]

@[simp]
theorem symbol_one_left (hn : 3 ≤ n) (v : Rˣ) : symbol (R := R) hn 1 v = 1 := by
  rw [symbol_def, h_one, commutatorElement_one_left]

@[simp]
theorem symbol_one_right (hn : 3 ≤ n) (u : Rˣ) : symbol (R := R) hn u 1 = 1 := by
  rw [symbol_def, h_one, commutatorElement_one_right]

/-- A ring homomorphism `f` sends `{u, v}_n` to `{f u, f v}_n`. -/
@[simp]
theorem map_symbol {S : Type*} [Ring S] (f : R →+* S) (hn : 3 ≤ n) (u v : Rˣ) :
    map f (symbol hn u v) =
      symbol hn (Units.map (f : R →* S) u) (Units.map (f : R →* S) v) := by
  rw [symbol_def, symbol_def, map_commutatorElement, map_h, map_h]

/-- Stabilization `St_m(R) → St_n(R)` sends `{u, v}_m` to `{u, v}_n`. -/
@[simp]
theorem stabilize_symbol {m : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) (u v : Rˣ) :
    SteinbergGroup.stabilize hmn (symbol (R := R) hm u v) = symbol (hm.trans hmn) u v := by
  rw [symbol_def, symbol_def, map_commutatorElement, mapIndex_h, mapIndex_h]
  exact congrArg₂ (⁅·, ·⁆) (h_congr (by simp) (by simp) rfl) (h_congr (by simp) (by simp) rfl)

/-- The image of the finite-rank symbol `{u, v}_n` in the stable Steinberg group `St(R)` is the
Steinberg symbol `{u, v}` of `K₂(R)`. -/
theorem ofFin_symbol (hn : 3 ≤ n) {u v : Rˣ} (huv : Commute u v) :
    SteinbergGroup.ofFin R n (symbol hn u v) = (steinbergSymbol u v huv : SteinbergGroup R) := by
  rw [symbol_def, map_commutatorElement, SteinbergGroup.ofFin_h, SteinbergGroup.ofFin_h,
    coe_steinbergSymbol_eq_commutatorElement_h]

/-- For commuting units `u` and `v`, `{u, v}_n` lies in the monomial kernel `C_n(R)`. -/
theorem symbol_mem_monomialKernel (hn : 3 ≤ n) {u v : Rˣ} (huv : Commute u v) :
    symbol hn u v ∈ monomialKernel (Fin n) R := by
  rw [symbol_def]
  exact commutatorElement_h_h_mem_monomialKernel _ _ huv

/-- For commuting units `u` and `v`, `{u, v}_n` is central in `St_n(R)`. -/
theorem symbol_mem_center (hn : 3 ≤ n) {u v : Rˣ} (huv : Commute u v) :
    symbol hn u v ∈ Subgroup.center (IndexedSteinbergGroup (Fin n) R) :=
  monomialKernel_le_center (by simpa using hn) (symbol_mem_monomialKernel hn huv)

variable [IsMulCommutative Rˣ]

/-- **The finite-rank symbol does not depend on the indices**: when the units of `R` commute,
`⁅h_{ij}(u), h_{ik}(v)⁆ = {u, v}_n` for all pairwise distinct `i, j, k`. -/
theorem commutatorElement_h_h_eq_symbol (hn : 3 ≤ n) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (u v : Rˣ) : ⁅h hij u, h hik v⁆ = symbol hn u v := by
  rw [symbol_def]
  exact commutatorElement_h_h_eq_commutatorElement_h_h hij hik hjk _ _ (by simp) u v

/-- **The finite-rank symbol is a toral defect** (Milnor, Lemma 9.6): when the units of `R`
commute, `{u, v}_n = h_{ik}(u v) h_{ik}(u)⁻¹ h_{ik}(v)⁻¹` for every pair `i ≠ k`. -/
theorem symbol_eq_h_mul_inv_mul_inv (hn : 3 ≤ n) {i k : Fin n} (hik : i ≠ k) (u v : Rˣ) :
    symbol hn u v = h hik (u * v) * (h hik u)⁻¹ * (h hik v)⁻¹ := by
  obtain ⟨j, hji, hjk⟩ := ENat.exists_ne_ne_of_three_le (by simpa using hn) i k
  rw [← commutatorElement_h_h_eq_symbol hn hji.symm hik hjk,
    commutatorElement_h_h' hji.symm hik hjk]

/-- **Bimultiplicativity of the finite-rank symbol, left variable** (Milnor, Lemma 9.7). -/
theorem symbol_mul_left (hn : 3 ≤ n) (u u' v : Rˣ) :
    symbol hn (u * u') v = symbol hn u v * symbol hn u' v := by
  simp only [symbol_def]
  exact commutatorElement_h_h_mul_left _ _ (by simp) u u' v

/-- **Bimultiplicativity of the finite-rank symbol, right variable** (Milnor, Lemma 9.7). -/
theorem symbol_mul_right (hn : 3 ≤ n) (u v v' : Rˣ) :
    symbol hn u (v * v') = symbol hn u v * symbol hn u v' := by
  simp only [symbol_def]
  exact commutatorElement_h_h_mul_right _ _ (by simp) u v v'

/-- **Skew-symmetry of the finite-rank symbol** (Milnor, Lemma 9.7): `{u, v}_n⁻¹ = {v, u}_n`. -/
theorem symbol_inv (hn : 3 ≤ n) (u v : Rˣ) : (symbol hn u v)⁻¹ = symbol hn v u := by
  rw [symbol_def, commutatorElement_inv]
  exact commutatorElement_h_h_eq_symbol hn _ _ (by simp) v u

/-- **The relation `{u, -u}_n = 1`** (Milnor, Lemma 9.8), when the units of `R` commute. -/
@[simp]
theorem symbol_neg_self (hn : 3 ≤ n) (u : Rˣ) : symbol hn u (-u) = 1 := by
  rw [symbol_def]
  exact commutatorElement_h_h_neg _ _ (by simp) u

/-- `{-1, -1}_n` is the fourth power of the Weyl element `w_{ij}(1)`, for every pair `i ≠ j`,
when the units of `R` commute. Over `ℤ` this is the generator of `K₂(ℤ)` (Milnor, Theorem 10.1). -/
theorem symbol_neg_one_neg_one (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    symbol (R := R) hn (-1) (-1) = w hij 1 ^ 4 := by
  obtain ⟨k, hki, hkj⟩ := ENat.exists_ne_ne_of_three_le (by simpa using hn) i j
  rw [← commutatorElement_h_h_eq_symbol hn hki.symm hij hkj,
    commutatorElement_h_neg_one_h_neg_one hki.symm hij hkj]

end Symbol

/-- **The Steinberg relation for the finite-rank symbol** (Milnor, Lemma 9.8): over a commutative
ring, `{u, v}_n = 1` when `u + v = 1`. -/
theorem symbol_of_add_eq_one {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) {u v : Rˣ}
    (huv : (u : R) + v = 1) : symbol hn u v = 1 := by
  rw [symbol_def]
  exact commutatorElement_h_h_of_add_eq_one _ _ (by simp) huv

end IndexedSteinbergGroup

end TauCeti
