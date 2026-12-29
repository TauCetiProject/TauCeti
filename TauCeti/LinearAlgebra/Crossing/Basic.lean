/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Filter.AtTopBot.Defs
public import TauCeti.NumberTheory.Zsqrtd.PClose

/-!
# Square terms and the two-error crossing rule

On four parties `0, 1, 2, 3` with a common index type `X`, the crossing tensor is the product of
the wire between `0` and `2` and the wire between `1` and `3`: its coordinate at
`x : Fin 4 → X` is `1` when `x 0 = x 2` and `x 1 = x 3`, and `0` otherwise
(`TauCeti.crossingCoeff`). For `X = Fin w → Fin 2` it is the crossing tensor `X_w`, the product
of two wires of `w` bits each.

A square term of widths `(u, v)` with coefficients in `R` is the contraction
`∑ i j a b, t₀(x₀, i, b) t₁(x₁, i, a) t₂(x₂, j, a) t₃(x₃, j, b)` of four tables, with `i, j`
ranging over `u`-bit labels and `a, b` over `v`-bit labels (`TauCeti.SquareTerm`). The labels
`i` and `j` run along the sides `0–1` and `2–3` of the square `0, 1, 2, 3`, and `a` and `b` along
the sides `1–2` and `3–0`, so a square term routes `u + v` bits, its load, around the square
instead of across its diagonals. The two-error crossing rule uses integral square terms, with
`R = ℤ`, and an integral square term has height `h` when all entries of its tables are at most
`2 ^ h` in absolute value.

The two-error crossing rule (`TauCeti.TwoErrorCrossingRule`) asks that the crossing tensor be
approximated, under the two errors of `P`-closeness (`TauCeti.IsPClose`), by sums of few square
terms of small load and of height linear in `w`: for all integers `A ≥ 0` and `D ≥ 1` there is an
integer `C` such that, for all large `w`, `X_w` is `(A w)`-close to a sum of at most `2 ^ ⌊w/D⌋`
terms `2 ^ e τ`, where `τ` is a square term of height `C w` and load at most `w`, and `|e| ≤ C w`.
The predicate `TauCeti.HasCloseCrossingResolution` packages one such approximation, with the
precision, the height, the load and the number of terms as parameters.

## Main definitions

* `TauCeti.crossingCoeff`: the coordinates of the crossing tensor.
* `TauCeti.SquareTerm`: square terms with coefficients in `R`, with their load
  (`TauCeti.SquareTerm.load`) and coordinates (`TauCeti.SquareTerm.coeff`). Coefficients act by
  scaling the first table, by a `MulAction` over a monoid.
* `TauCeti.SquareTerm.IsOfHeight`: heights of integral square terms.
* `TauCeti.SquareTerm.ofEmbedding`: the square term whose labels are elements of finite types,
  read as bit labels through embeddings.
* `TauCeti.HasCloseCrossingResolution`: the crossing tensor is `P`-close to a sum of at most `N`
  terms `2 ^ e τ` with `|e| ≤ H`, `τ` of height `H` and load at most `L`.
* `TauCeti.TwoErrorCrossingRule`: the two-error crossing rule.

## Main results

* `TauCeti.crossingCoeff_comp`: the crossing tensor is unchanged under an injective relabelling of
  the indices.
* `TauCeti.SquareTerm.coeff_smul`: scaling the first table scales the coordinates.
* `TauCeti.SquareTerm.table_ofEmbedding`: the tables of `TauCeti.SquareTerm.ofEmbedding` are the
  given tables, extended by `0` along the embeddings.
* `TauCeti.SquareTerm.coeff_ofEmbedding`: the coordinates of `TauCeti.SquareTerm.ofEmbedding` are
  the contraction of its tables over the finite label types.
* `TauCeti.HasCloseCrossingResolution.mono`: resolutions survive a lower precision, a larger
  height, a larger load and more terms.
-/

public section

open Filter

namespace TauCeti

variable {X : Type*}

/-! ### The crossing tensor -/

/-- The coordinate of the crossing tensor at `x : Fin 4 → X`: the product of the wire between the
parties `0` and `2` and the wire between the parties `1` and `3`, which is `1` when `x 0 = x 2` and
`x 1 = x 3`, and `0` otherwise. -/
def crossingCoeff [DecidableEq X] (x : Fin 4 → X) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

theorem crossingCoeff_def [DecidableEq X] (x : Fin 4 → X) :
    crossingCoeff x = if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0 :=
  (rfl)

/-- The coordinate of the crossing tensor is `1` exactly on the tuples with `x 0 = x 2` and
`x 1 = x 3`. -/
@[simp]
theorem crossingCoeff_eq_one_iff [DecidableEq X] {x : Fin 4 → X} :
    crossingCoeff x = 1 ↔ x 0 = x 2 ∧ x 1 = x 3 := by
  rw [crossingCoeff_def]
  split_ifs with h <;> simp [h]

/-- The coordinate of the crossing tensor is `0` exactly off the tuples with `x 0 = x 2` and
`x 1 = x 3`. -/
@[simp]
theorem crossingCoeff_eq_zero_iff [DecidableEq X] {x : Fin 4 → X} :
    crossingCoeff x = 0 ↔ ¬(x 0 = x 2 ∧ x 1 = x 3) := by
  rw [crossingCoeff_def]
  split_ifs with h <;> simp [h]

theorem crossingCoeff_eq_one [DecidableEq X] {x : Fin 4 → X} (h₀₂ : x 0 = x 2)
    (h₁₃ : x 1 = x 3) : crossingCoeff x = 1 :=
  crossingCoeff_eq_one_iff.2 ⟨h₀₂, h₁₃⟩

theorem crossingCoeff_eq_zero [DecidableEq X] {x : Fin 4 → X} (h : ¬(x 0 = x 2 ∧ x 1 = x 3)) :
    crossingCoeff x = 0 :=
  crossingCoeff_eq_zero_iff.2 h

/-- The crossing tensor is unchanged under relabelling the indices by an injective map. -/
@[simp]
theorem crossingCoeff_comp [DecidableEq X] {Y : Type*} [DecidableEq Y] {f : X → Y}
    (hf : Function.Injective f) (x : Fin 4 → X) : crossingCoeff (f ∘ x) = crossingCoeff x := by
  simp only [crossingCoeff_def, Function.comp_apply, hf.eq_iff]

/-! ### Square terms -/

/-- A square term with coefficients in `R` on four parties with index type `X`. It has widths `u`
and `v` and four tables `table k : X → (Fin u → Fin 2) → (Fin v → Fin 2) → R`, one for each party
`k`. Its coordinates are the contraction
`∑ i j a b, table 0 x₀ i b * table 1 x₁ i a * table 2 x₂ j a * table 3 x₃ j b`
(`TauCeti.SquareTerm.coeff`): the `u`-bit labels `i` and `j` join the parties `0, 1` and
`2, 3`, and the `v`-bit labels `a` and `b` join the parties `1, 2` and `3, 0`. -/
structure SquareTerm (R : Type*) (X : Type*) where
  /-- The width of the labels joining the parties `0, 1` and the parties `2, 3`. -/
  u : ℕ
  /-- The width of the labels joining the parties `1, 2` and the parties `3, 0`. -/
  v : ℕ
  /-- The table of each party: a coefficient for every index at that party, every `u`-bit label
  and every `v`-bit label. -/
  table : Fin 4 → X → (Fin u → Fin 2) → (Fin v → Fin 2) → R

namespace SquareTerm

variable {R : Type*}

/-- The load `u + v` of a square term: the number of bits it routes around the square. -/
def load (τ : SquareTerm R X) : ℕ :=
  τ.u + τ.v

theorem load_def (τ : SquareTerm R X) : τ.load = τ.u + τ.v :=
  (rfl)

/-- The coordinate of a square term at `x : Fin 4 → X`, the contraction of its four tables. -/
def coeff [Mul R] [AddCommMonoid R] (τ : SquareTerm R X) (x : Fin 4 → X) : R :=
  ∑ i, ∑ j, ∑ a, ∑ b,
    τ.table 0 (x 0) i b * τ.table 1 (x 1) i a * τ.table 2 (x 2) j a * τ.table 3 (x 3) j b

theorem coeff_def [Mul R] [AddCommMonoid R] (τ : SquareTerm R X) (x : Fin 4 → X) :
    τ.coeff x = ∑ i, ∑ j, ∑ a, ∑ b,
      τ.table 0 (x 0) i b * τ.table 1 (x 1) i a * τ.table 2 (x 2) j a * τ.table 3 (x 3) j b :=
  (rfl)

/-! #### The zero square term -/

section Zero

variable [Zero R]

/-- The zero square term, of widths `(0, 0)` with zero tables. -/
instance : Zero (SquareTerm R X) :=
  ⟨⟨0, 0, 0⟩⟩

@[simp]
theorem u_zero : (0 : SquareTerm R X).u = 0 :=
  (rfl)

@[simp]
theorem v_zero : (0 : SquareTerm R X).v = 0 :=
  (rfl)

@[simp]
theorem table_zero : (0 : SquareTerm R X).table = 0 :=
  (rfl)

@[simp]
theorem load_zero : (0 : SquareTerm R X).load = 0 := by
  simp [load_def]

end Zero

@[simp]
theorem coeff_zero [NonUnitalNonAssocSemiring R] (x : Fin 4 → X) :
    (0 : SquareTerm R X).coeff x = 0 := by
  simp [coeff_def]

/-! #### Scaling a square term -/

section SMul

variable [Mul R]

/-- The coefficients act on square terms by scaling the table of the party `0`, which, over a
non-unital semiring, scales every coordinate (`TauCeti.SquareTerm.coeff_smul`). -/
instance : SMul R (SquareTerm R X) :=
  ⟨fun c τ => ⟨τ.u, τ.v, Function.update τ.table 0 (c • τ.table 0)⟩⟩

/-- Scaling a square term: the widths are unchanged, and the table of the party `0` is scaled. -/
theorem smul_def (c : R) (τ : SquareTerm R X) :
    c • τ = ⟨τ.u, τ.v, Function.update τ.table 0 (c • τ.table 0)⟩ :=
  (rfl)

@[simp]
theorem u_smul (c : R) (τ : SquareTerm R X) : (c • τ).u = τ.u :=
  (rfl)

@[simp]
theorem v_smul (c : R) (τ : SquareTerm R X) : (c • τ).v = τ.v :=
  (rfl)

@[simp]
theorem load_smul (c : R) (τ : SquareTerm R X) : (c • τ).load = τ.load := by
  simp [load_def]

/-- The tables of `c • τ`: the table of the party `0` is scaled by `c`. -/
theorem table_smul (c : R) (τ : SquareTerm R X) :
    (c • τ).table = Function.update τ.table 0 (c • τ.table 0) :=
  (rfl)

/-- The table of the party `0` of `c • τ` is that of `τ` scaled by `c`. -/
@[simp]
theorem table_smul_apply_zero (c : R) (τ : SquareTerm R X) : (c • τ).table 0 = c • τ.table 0 := by
  rw [table_smul, Function.update_self]

/-- The tables of the parties other than `0` are the same in `c • τ` and in `τ`. -/
@[simp]
theorem table_smul_apply_of_ne {k : Fin 4} (hk : k ≠ 0) (c : R) (τ : SquareTerm R X) :
    (c • τ).table k = τ.table k := by
  rw [table_smul, Function.update_of_ne hk]

end SMul

/-- Scaling by `1` changes nothing, and scaling twice is scaling by the product. -/
instance [Monoid R] : MulAction R (SquareTerm R X) where
  one_smul τ := by simp [smul_def]
  mul_smul c₁ c₂ τ := by
    rw [smul_def c₁ (c₂ • τ), smul_def c₂ τ, smul_def (c₁ * c₂) τ]
    simp [mul_smul]

/-- Scaling the zero square term gives the zero square term. -/
instance [MulZeroClass R] : SMulZeroClass R (SquareTerm R X) where
  smul_zero c := by
    have h : c • (0 : SquareTerm R X).table 0 = (0 : SquareTerm R X).table 0 := by simp
    rw [smul_def, h, Function.update_eq_self]

/-- Scaling the table of the party `0` by `c` scales every coordinate of the square term by `c`. -/
@[simp]
theorem coeff_smul [NonUnitalSemiring R] (c : R) (τ : SquareTerm R X) (x : Fin 4 → X) :
    (c • τ).coeff x = c * τ.coeff x := by
  simp only [coeff_def, table_smul_apply_zero,
    table_smul_apply_of_ne (show (1 : Fin 4) ≠ 0 by decide),
    table_smul_apply_of_ne (show (2 : Fin 4) ≠ 0 by decide),
    table_smul_apply_of_ne (show (3 : Fin 4) ≠ 0 by decide), Finset.mul_sum, Pi.smul_apply,
    smul_eq_mul, mul_assoc]
  -- The two sides differ only in the label types `Fin (c • τ).v` and `Fin τ.v`, equal by `v_smul`.
  rfl

/-! #### Heights of integral square terms -/

/-- An integral square term has height `h` when every entry of its tables has absolute value at
most `2 ^ h`. -/
def IsOfHeight (τ : SquareTerm ℤ X) (h : ℕ) : Prop :=
  ∀ k y i a, |τ.table k y i a| ≤ 2 ^ h

theorem isOfHeight_iff {τ : SquareTerm ℤ X} {h : ℕ} :
    τ.IsOfHeight h ↔ ∀ k y i a, |τ.table k y i a| ≤ 2 ^ h :=
  Iff.rfl

theorem IsOfHeight.mono {τ : SquareTerm ℤ X} {h h' : ℕ} (hτ : τ.IsOfHeight h) (hh : h ≤ h') :
    τ.IsOfHeight h' := fun k y i a =>
  (hτ k y i a).trans (pow_le_pow_right₀ one_le_two hh)

@[simp]
theorem isOfHeight_zero (h : ℕ) : (0 : SquareTerm ℤ X).IsOfHeight h := fun _ _ _ _ => by
  simp

/-- Scaling a square term of height `h` by an integer of absolute value at most `2 ^ a` gives a
square term of height `a + h`. -/
theorem IsOfHeight.smul {τ : SquareTerm ℤ X} {h a : ℕ} (hτ : τ.IsOfHeight h) {c : ℤ}
    (hc : |c| ≤ 2 ^ a) : (c • τ).IsOfHeight (a + h) := by
  intro k y i b
  rw [pow_add]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [table_smul_apply_zero, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul hc (hτ 0 y i b) (abs_nonneg _) (by positivity)
  · rw [table_smul_apply_of_ne hk]
    exact (hτ k y i b).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two))

/-! #### Square terms with labels in finite types -/

section OfEmbedding

variable {R I I' J J' : Type*} {u v : ℕ}

/-! The tables of `ofEmbedding` are extended by `0` along two maps, one for each label. -/

section Extend

variable {A A' B B' : Type*} [Zero R] (e : A → B) (e' : A' → B')

private theorem extend_extend_of_notMem (t : A → A' → R) {i : B} {a : B'}
    (h : i ∉ Set.range e ∨ a ∉ Set.range e') :
    Function.extend e (fun i => Function.extend e' (t i) 0) 0 i a = 0 := by
  rcases h with hi | ha
  · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, Pi.zero_apply]
  · rcases Set.range_extend_subset e (fun i => Function.extend e' (t i) 0) 0 ⟨i, rfl⟩ with
      ⟨j, hj⟩ | ⟨_, _, hj⟩
    · rw [← hj]
      exact Function.extend_apply' _ _ _ ha
    · rw [← hj, Pi.zero_apply, Pi.zero_apply]

private theorem extend_extend_mem {s : Set R} (h0 : 0 ∈ s) {t : A → A' → R}
    (ht : ∀ i a, t i a ∈ s) (i : B) (a : B') :
    Function.extend e (fun i => Function.extend e' (t i) 0) 0 i a ∈ s := by
  rcases Set.range_extend_subset e (fun i => Function.extend e' (t i) 0) 0 ⟨i, rfl⟩ with
    ⟨j, hj⟩ | ⟨_, _, hj⟩
  · rw [← hj]
    dsimp only
    rcases Set.range_extend_subset e' (t j) 0 ⟨a, rfl⟩ with ⟨b, hb⟩ | ⟨_, _, hb⟩
    · exact hb ▸ ht j b
    · exact hb ▸ h0
  · exact hj ▸ h0

end Extend

/-- The square term of widths `(u, v)` whose labels `i`, `j`, `a` and `b` are elements of the
types `I`, `I'`, `J` and `J'`, read as bit labels through the embeddings `eI`, `eI'`, `eJ` and
`eJ'`. The table of each party is the given table at labels in the ranges of the embeddings, and
`0` at the other labels. So its coordinates are the contraction
`∑ i j a b, t₀ x₀ i b * t₁ x₁ i a * t₂ x₂ j a * t₃ x₃ j b` over `I`, `I'`, `J` and `J'`
(`TauCeti.SquareTerm.coeff_ofEmbedding`). -/
noncomputable def ofEmbedding [Zero R] (eI : I ↪ (Fin u → Fin 2)) (eI' : I' ↪ (Fin u → Fin 2))
    (eJ : J ↪ (Fin v → Fin 2)) (eJ' : J' ↪ (Fin v → Fin 2)) (t₀ : X → I → J' → R)
    (t₁ : X → I → J → R) (t₂ : X → I' → J → R) (t₃ : X → I' → J' → R) : SquareTerm R X :=
  ⟨u, v, ![fun y i b => Function.extend eI (fun i => Function.extend eJ' (t₀ y i) 0) 0 i b,
    fun y i a => Function.extend eI (fun i => Function.extend eJ (t₁ y i) 0) 0 i a,
    fun y j a => Function.extend eI' (fun j => Function.extend eJ (t₂ y j) 0) 0 j a,
    fun y j b => Function.extend eI' (fun j => Function.extend eJ' (t₃ y j) 0) 0 j b]⟩

variable (eI : I ↪ (Fin u → Fin 2)) (eI' : I' ↪ (Fin u → Fin 2)) (eJ : J ↪ (Fin v → Fin 2))
  (eJ' : J' ↪ (Fin v → Fin 2))

section Zero

variable [Zero R] (t₀ : X → I → J' → R) (t₁ : X → I → J → R) (t₂ : X → I' → J → R)
  (t₃ : X → I' → J' → R)

@[simp]
theorem u_ofEmbedding : (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).u = u :=
  (rfl)

@[simp]
theorem v_ofEmbedding : (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).v = v :=
  (rfl)

@[simp]
theorem load_ofEmbedding : (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).load = u + v := by
  simp [load_def]

/-- The tables of `ofEmbedding`: the given tables, extended by `0` along the embeddings. The labels
are transported along `u_ofEmbedding` and `v_ofEmbedding`. -/
theorem table_ofEmbedding (k : Fin 4) (y : X)
    (i : Fin (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).u → Fin 2)
    (a : Fin (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).v → Fin 2) :
    (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).table k y i a =
      (![fun y => Function.extend eI (fun i => Function.extend eJ' (t₀ y i) 0) 0,
        fun y => Function.extend eI (fun i => Function.extend eJ (t₁ y i) 0) 0,
        fun y => Function.extend eI' (fun j => Function.extend eJ (t₂ y j) 0) 0,
        fun y => Function.extend eI' (fun j => Function.extend eJ' (t₃ y j) 0) 0] :
          Fin 4 → X → (Fin u → Fin 2) → (Fin v → Fin 2) → R) k y
        (i ∘ Fin.cast (u_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).symm)
        (a ∘ Fin.cast (v_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).symm) :=
  (rfl)

/-- The table of the party `0` of `ofEmbedding` at labels in the ranges of the embeddings. -/
@[simp]
theorem table_ofEmbedding_zero (y : X) (i : I) (b : J') :
    (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).table 0 y
      (eI i ∘ Fin.cast (u_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃))
      (eJ' b ∘ Fin.cast (v_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃)) = t₀ y i b := by
  simp [table_ofEmbedding, Function.comp_def, eI.injective.extend_apply,
    eJ'.injective.extend_apply]

/-- The table of the party `1` of `ofEmbedding` at labels in the ranges of the embeddings. -/
@[simp]
theorem table_ofEmbedding_one (y : X) (i : I) (a : J) :
    (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).table 1 y
      (eI i ∘ Fin.cast (u_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃))
      (eJ a ∘ Fin.cast (v_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃)) = t₁ y i a := by
  simp [table_ofEmbedding, Function.comp_def, eI.injective.extend_apply,
    eJ.injective.extend_apply]

/-- The table of the party `2` of `ofEmbedding` at labels in the ranges of the embeddings. -/
@[simp]
theorem table_ofEmbedding_two (y : X) (j : I') (a : J) :
    (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).table 2 y
      (eI' j ∘ Fin.cast (u_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃))
      (eJ a ∘ Fin.cast (v_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃)) = t₂ y j a := by
  simp [table_ofEmbedding, Function.comp_def, eI'.injective.extend_apply,
    eJ.injective.extend_apply]

/-- The table of the party `3` of `ofEmbedding` at labels in the ranges of the embeddings. -/
@[simp]
theorem table_ofEmbedding_three (y : X) (j : I') (b : J') :
    (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).table 3 y
      (eI' j ∘ Fin.cast (u_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃))
      (eJ' b ∘ Fin.cast (v_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃)) = t₃ y j b := by
  simp [table_ofEmbedding, Function.comp_def, eI'.injective.extend_apply,
    eJ'.injective.extend_apply]

/-- The table of the party `0` of `ofEmbedding` is `0` at labels outside the ranges of the
embeddings. -/
theorem table_ofEmbedding_zero_of_notMem (y : X) {i : Fin u → Fin 2} {b : Fin v → Fin 2}
    (h : i ∉ Set.range eI ∨ b ∉ Set.range eJ') :
    (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).table 0 y
      (i ∘ Fin.cast (u_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃))
      (b ∘ Fin.cast (v_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃)) = 0 := by
  simpa [table_ofEmbedding, Function.comp_def] using extend_extend_of_notMem eI eJ' (t₀ y) h

/-- The table of the party `1` of `ofEmbedding` is `0` at labels outside the ranges of the
embeddings. -/
theorem table_ofEmbedding_one_of_notMem (y : X) {i : Fin u → Fin 2} {a : Fin v → Fin 2}
    (h : i ∉ Set.range eI ∨ a ∉ Set.range eJ) :
    (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).table 1 y
      (i ∘ Fin.cast (u_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃))
      (a ∘ Fin.cast (v_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃)) = 0 := by
  simpa [table_ofEmbedding, Function.comp_def] using extend_extend_of_notMem eI eJ (t₁ y) h

/-- The table of the party `2` of `ofEmbedding` is `0` at labels outside the ranges of the
embeddings. -/
theorem table_ofEmbedding_two_of_notMem (y : X) {j : Fin u → Fin 2} {a : Fin v → Fin 2}
    (h : j ∉ Set.range eI' ∨ a ∉ Set.range eJ) :
    (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).table 2 y
      (j ∘ Fin.cast (u_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃))
      (a ∘ Fin.cast (v_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃)) = 0 := by
  simpa [table_ofEmbedding, Function.comp_def] using extend_extend_of_notMem eI' eJ (t₂ y) h

/-- The table of the party `3` of `ofEmbedding` is `0` at labels outside the ranges of the
embeddings. -/
theorem table_ofEmbedding_three_of_notMem (y : X) {j : Fin u → Fin 2} {b : Fin v → Fin 2}
    (h : j ∉ Set.range eI' ∨ b ∉ Set.range eJ') :
    (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).table 3 y
      (j ∘ Fin.cast (u_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃))
      (b ∘ Fin.cast (v_ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃)) = 0 := by
  simpa [table_ofEmbedding, Function.comp_def] using extend_extend_of_notMem eI' eJ' (t₃ y) h

/-- Every entry of the tables of `ofEmbedding` is `0` or an entry of one of the given tables: a
set of coefficients containing `0` and all entries of the given tables contains all entries. -/
theorem table_ofEmbedding_mem {s : Set R} (h0 : 0 ∈ s) (h₀ : ∀ y i b, t₀ y i b ∈ s)
    (h₁ : ∀ y i a, t₁ y i a ∈ s) (h₂ : ∀ y j a, t₂ y j a ∈ s) (h₃ : ∀ y j b, t₃ y j b ∈ s)
    (k : Fin 4) (y : X) (i : Fin (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).u → Fin 2)
    (a : Fin (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).v → Fin 2) :
    (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).table k y i a ∈ s := by
  rw [table_ofEmbedding]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · exact extend_extend_mem eI eJ' h0 (h₀ y) _ _
  · exact extend_extend_mem eI eJ h0 (h₁ y) _ _
  · exact extend_extend_mem eI' eJ h0 (h₂ y) _ _
  · exact extend_extend_mem eI' eJ' h0 (h₃ y) _ _

end Zero

/-- The tables of `ofEmbedding` have height `h` if the given tables do. -/
theorem isOfHeight_ofEmbedding {h : ℕ} {t₀ : X → I → J' → ℤ} {t₁ : X → I → J → ℤ}
    {t₂ : X → I' → J → ℤ} {t₃ : X → I' → J' → ℤ} (h₀ : ∀ y i b, |t₀ y i b| ≤ 2 ^ h)
    (h₁ : ∀ y i a, |t₁ y i a| ≤ 2 ^ h) (h₂ : ∀ y j a, |t₂ y j a| ≤ 2 ^ h)
    (h₃ : ∀ y j b, |t₃ y j b| ≤ 2 ^ h) :
    (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).IsOfHeight h :=
  table_ofEmbedding_mem (s := {c | |c| ≤ 2 ^ h}) eI eI' eJ eJ' t₀ t₁ t₂ t₃ (by simp) h₀ h₁ h₂ h₃

/-- The coordinates of `ofEmbedding` are the contraction of the given tables over the label types
`I`, `I'`, `J` and `J'`. -/
@[simp]
theorem coeff_ofEmbedding [NonUnitalNonAssocSemiring R] [Fintype I] [Fintype I']
    [Fintype J] [Fintype J'] (t₀ : X → I → J' → R) (t₁ : X → I → J → R) (t₂ : X → I' → J → R)
    (t₃ : X → I' → J' → R) (x : Fin 4 → X) :
    (ofEmbedding eI eI' eJ eJ' t₀ t₁ t₂ t₃).coeff x =
      ∑ i, ∑ j, ∑ a, ∑ b, t₀ (x 0) i b * t₁ (x 1) i a * t₂ (x 2) j a * t₃ (x 3) j b := by
  simp only [coeff_def, ofEmbedding, Matrix.cons_val]
  -- Reindex the four sums along the embeddings, one at a time: at a label outside the range of
  -- an embedding, one of the tables vanishes.
  symm
  refine Fintype.sum_of_injective eI eI.injective _ _ (fun i hi => ?_) fun i => ?_
  · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero
      fun b _ => ?_
    simp [Function.extend_apply' _ _ _ hi]
  refine Fintype.sum_of_injective eI' eI'.injective _ _ (fun j hj => ?_) fun j => ?_
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp [Function.extend_apply' _ _ _ hj]
  refine Fintype.sum_of_injective eJ eJ.injective _ _ (fun a ha => ?_) fun a => ?_
  · refine Finset.sum_eq_zero fun b _ => ?_
    simp [eI.injective.extend_apply, Function.extend_apply' _ _ _ ha]
  refine Fintype.sum_of_injective eJ' eJ'.injective _ _ (fun b hb => ?_) fun b => ?_
  · simp [eI.injective.extend_apply, Function.extend_apply' _ _ _ hb]
  simp [eI.injective.extend_apply, eI'.injective.extend_apply, eJ.injective.extend_apply,
    eJ'.injective.extend_apply]

end OfEmbedding

end SquareTerm

/-! ### Resolutions of the crossing tensor and the two-error crossing rule -/

/-- The crossing tensor on the index type `X` is `P`-close to a sum of at most `N` terms
`2 ^ e l * τ l`, where each `τ l` is a square term of height `H` and load at most `L`, and each
exponent `e l` has `|e l| ≤ H`. -/
def HasCloseCrossingResolution (X : Type*) [DecidableEq X] (P H L N : ℕ) : Prop :=
  ∃ (m : ℕ) (e : Fin m → ℤ) (τ : Fin m → SquareTerm ℤ X), m ≤ N ∧
    (∀ l, |e l| ≤ H ∧ (τ l).IsOfHeight H ∧ (τ l).load ≤ L) ∧
    ∀ x : Fin 4 → X,
      IsPClose P (crossingCoeff x) (∑ l, (2 : ℂ) ^ e l * ((τ l).coeff x : ℂ))

theorem hasCloseCrossingResolution_iff [DecidableEq X] {P H L N : ℕ} :
    HasCloseCrossingResolution X P H L N ↔
      ∃ (m : ℕ) (e : Fin m → ℤ) (τ : Fin m → SquareTerm ℤ X), m ≤ N ∧
        (∀ l, |e l| ≤ H ∧ (τ l).IsOfHeight H ∧ (τ l).load ≤ L) ∧
        ∀ x : Fin 4 → X,
          IsPClose P (crossingCoeff x) (∑ l, (2 : ℂ) ^ e l * ((τ l).coeff x : ℂ)) :=
  Iff.rfl

/-- A resolution of the crossing tensor survives a lower precision, a larger height, a larger
load and a larger number of terms. -/
theorem HasCloseCrossingResolution.mono [DecidableEq X] {P H L N P' H' L' N' : ℕ}
    (h : HasCloseCrossingResolution X P H L N) (hP : P' ≤ P) (hH : H ≤ H') (hL : L ≤ L')
    (hN : N ≤ N') : HasCloseCrossingResolution X P' H' L' N' := by
  obtain ⟨m, e, τ, hm, hτ, hx⟩ := h
  refine ⟨m, e, τ, hm.trans hN, fun l => ?_, fun x => (hx x).mono hP⟩
  obtain ⟨he, hh, hl⟩ := hτ l
  exact ⟨he.trans (by exact_mod_cast hH), hh.mono hH, hl.trans hL⟩

/-- The two-error crossing rule: for all integers `A ≥ 0` and `D ≥ 1` there is an integer `C`
such that, for all large `w`, the crossing tensor `X_w` on the index type `Fin w → Fin 2` is
`(A w)`-close to a sum of at most `2 ^ ⌊w / D⌋` terms `2 ^ e τ`, where `τ` is a square term of
height `C w` and load at most `w` and `|e| ≤ C w`. This is a statement, not a theorem: it is not
proved here, only concluded from stronger hypotheses, and witnessed for `D = 1`. -/
def TwoErrorCrossingRule : Prop :=
  ∀ A D : ℕ, 1 ≤ D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    HasCloseCrossingResolution (Fin w → Fin 2) (A * w) (C * w) w (2 ^ (w / D))

theorem twoErrorCrossingRule_iff :
    TwoErrorCrossingRule ↔ ∀ A D : ℕ, 1 ≤ D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
      HasCloseCrossingResolution (Fin w → Fin 2) (A * w) (C * w) w (2 ^ (w / D)) :=
  Iff.rfl

end TauCeti
