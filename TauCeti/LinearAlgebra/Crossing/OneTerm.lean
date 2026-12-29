/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Crossing.Basic

/-!
# The crossing tensor as one square term

The crossing tensor can be written with a single square term in two ways, each giving up one of
the constraints of the two-error crossing rule (`TauCeti.TwoErrorCrossingRule`).

*Unbounded heights.* On a finite index type `X` with `n` elements, the crossing tensor is
`P`-close, for every precision `P`, to one term `2 ^ (-P R) τ` with `R = n ^ 2 - 1`, where `τ` is a
square term of widths `(0, 0)`, so of load `0`. Number `X` by `a : X → {0, …, n - 1}` and the
pairs of indices by `ρ(x, x') = n a(x) + a(x')`, a bijection onto `{0, …, R}`. The term is
`2 ^ (-P R) M(x₀, x₁) M'(x₂, x₃)` with `M(x₀, x₁) = 2 ^ (P ρ(x₀, x₁))` and
`M'(x₂, x₃) = 2 ^ (P (R - ρ(x₂, x₃)))`, so it equals `2 ^ (P (ρ(x₀, x₁) - ρ(x₂, x₃)))`. This is `1`
on the support of the crossing tensor, a multiple of `2 ^ P` where `ρ(x₀, x₁) > ρ(x₂, x₃)`, and at
most `2⁻ᴾ` where `ρ(x₀, x₁) < ρ(x₂, x₃)`. Since `ρ` is a sum of a function of `x₀` and a function
of `x₁`, and `R - ρ` likewise, the four tables depend only on the index at their own party, and
no label is needed. For the crossing tensor `X_w` and the precision `A w`, the height is
`A (4 ^ w - 1) w`: the rule holds with a single term if its constant `C` may depend on `w`, so its
content lies in `C` being fixed before `w`.

*Doubled load.* On an index type `X` embedded in a product `Y × Z`, the crossing tensor is exactly
one square term whose tables have entries `0` and `1`. It splits each of the two wires `0–2` and
`1–3` into a `Y`-part and a `Z`-part. The `Y`-part of the wire `0–2` is routed through the corner
`1` and its `Z`-part through the corner `3`; the `Y`-part of the wire `1–3` is routed through the
corner `0` and its `Z`-part through the corner `2`. Each corner's table is the indicator that its
two sides carry its own index and pass the other parts on. So the labels `i`, `j`, `a`, `b` on the
sides `0–1`, `2–3`, `1–2`, `3–0` range over `Y × Y`, `Z × Z`, `Y × Z` and `Z × Y`. For `X_w`,
with `Y` and `Z` the labels of `⌈w/2⌉` and of `⌊w/2⌋` bits, the term has widths
`(2 ⌈w/2⌉, w)`, so load `2 w` for even `w`, twice the load the rule allows.

## Main results

* `TauCeti.hasCloseCrossingResolution_one`: on a finite index type `X`, the crossing tensor has a
  `P`-close resolution by one term of load `0` and height `P (|X| ^ 2 - 1)`.
* `TauCeti.hasCloseCrossingResolution_one_fin`: `X_w` has an `(A w)`-close resolution by one term
  of load `0` and height `A (4 ^ w - 1) w`.
* `TauCeti.exists_coeff_eq_crossingCoeff_of_embedding_prod`: on an index type embedded in
  `Y × Z`, the crossing tensor is one square term with tables of entries `0` and `1`, whose widths
  `(u, v)` satisfy `|Y| ^ 2, |Z| ^ 2 ≤ 2 ^ u` and `|Y| |Z| ≤ 2 ^ v`.
* `TauCeti.exists_coeff_eq_crossingCoeff`: `X_w` is one square term of widths `(2 ⌈w/2⌉, w)` with
  tables of entries `0` and `1`.
-/

public section

namespace TauCeti

open SquareTerm

variable {X : Type*}

/-! ### Unbounded heights -/

namespace OneTerm

/-- For natural numbers `n` and `m`, the number `2 ^ (P n - P m)` is `P`-close to `1` if `n = m`
and to `0` otherwise: it is a multiple of `2 ^ P` if `n > m`, and at most `2⁻ᴾ` if `n < m`. -/
private theorem isPClose_ite_two_zpow {P n m : ℕ} :
    IsPClose P (if n = m then 1 else 0) ((2 : ℂ) ^ ((P : ℤ) * n - P * m)) := by
  rcases lt_trichotomy n m with hnm | rfl | hnm
  · -- The term is at most `2⁻ᴾ`.
    simp only [hnm.ne, ↓reduceIte]
    refine IsPClose.of_norm_sub_le ?_
    rw [zero_sub, norm_neg, norm_zpow, Complex.norm_two, ← zpow_natCast, ← zpow_neg]
    refine zpow_le_zpow_right₀ one_le_two ?_
    have : (n : ℤ) + 1 ≤ m := by exact_mod_cast hnm
    nlinarith
  · simp
  · -- The term is a multiple of `2 ^ P`.
    simp only [hnm.ne', ↓reduceIte]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h : (2 : ℂ) ^ ((P : ℤ) * (m + k + 1 : ℕ) - P * m) =
        2 ^ P * ((2 ^ (P * k) : ℤ) : GaussianInt) := by
      rw [show (P : ℤ) * (m + k + 1 : ℕ) - P * m = ((P + P * k : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, pow_add]
      simp [map_ofNat]
    rw [h]
    simpa using (IsPClose.refl (P := P) (0 : ℂ)).add_two_pow_mul (2 ^ (P * k) : ℤ) |>.symm

/-- The coordinate of the term of `TauCeti.hasCloseCrossingResolution_one`: for `a₂, a₃ < n`, the
product `2 ^ (-P (n ^ 2 - 1)) 2 ^ (P n a₀) 2 ^ (P a₁) 2 ^ (P n (n - 1 - a₂)) 2 ^ (P (n - 1 - a₃))`
is `2 ^ (P (n a₀ + a₁) - P (n a₂ + a₃))`. -/
private theorem two_zpow_mul_eq {P n a₀ a₁ a₂ a₃ : ℕ} (h₂ : a₂ < n) (h₃ : a₃ < n) :
    (2 : ℂ) ^ (-((P * (n ^ 2 - 1) : ℕ) : ℤ)) * (2 ^ (P * (n * a₀)) * 2 ^ (P * a₁) *
      2 ^ (P * (n * (n - 1 - a₂))) * 2 ^ (P * (n - 1 - a₃))) =
      2 ^ ((P : ℤ) * (n * a₀ + a₁ : ℕ) - P * (n * a₂ + a₃ : ℕ)) := by
  have hn : 1 ≤ n := by omega
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero,
    ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
  congr 1
  push_cast [Nat.cast_sub hn, Nat.cast_sub (one_le_pow₀ hn), Nat.cast_sub (by omega : a₂ ≤ n - 1),
    Nat.cast_sub (by omega : a₃ ≤ n - 1)]
  ring

end OneTerm

/-- On a finite index type `X` with `n` elements, the crossing tensor is `P`-close to one term
`2 ^ (-P R) τ`, with `R = n ^ 2 - 1` and `τ` a square term of widths `(0, 0)`, so of load `0`,
and of height `P R`. Numbering `X` by `a : X → {0, …, n - 1}`, the term is
`2 ^ (P (n a(x₀) + a(x₁) - n a(x₂) - a(x₃)))`, which is `1` on the support of the crossing tensor,
a multiple of `2 ^ P` or at most `2⁻ᴾ` elsewhere. -/
theorem hasCloseCrossingResolution_one [Fintype X] [DecidableEq X] (P : ℕ) :
    HasCloseCrossingResolution X P (P * (Fintype.card X ^ 2 - 1)) 0 1 := by
  set n := Fintype.card X
  let a : X → ℕ := fun y => Fintype.equivFin X y
  have ha (y : X) : a y < n := (Fintype.equivFin X y).isLt
  -- The pairs are numbered by `ρ (y, y') = n a(y) + a(y')`, injectively.
  let ρ : X × X → ℕ := fun p =>
    finProdFinEquiv (Prod.map (Fintype.equivFin X) (Fintype.equivFin X) p)
  have hρ (y y' : X) : ρ (y, y') = n * a y + a y' := by
    simp only [ρ, a, Prod.map_apply, finProdFinEquiv_apply_val]
    ring
  have hρinj : Function.Injective ρ :=
    Fin.val_injective.comp <| finProdFinEquiv.injective.comp <|
      (Fintype.equivFin X).injective.prodMap (Fintype.equivFin X).injective
  have hR : n * (n - 1) + (n - 1) = n ^ 2 - 1 := by
    rcases n with _ | n
    · rfl
    · have : (n + 1) ^ 2 = (n + 1) * n + n + 1 := by ring
      simp only [Nat.add_sub_cancel]
      omega
  have hpow {k : ℕ} (hk : k ≤ n ^ 2 - 1) : |(2 : ℤ) ^ (P * k)| ≤ 2 ^ (P * (n ^ 2 - 1)) := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left P hk)
  let τ : SquareTerm ℤ X := ⟨0, 0, ![fun y _ _ => 2 ^ (P * (n * a y)), fun y _ _ => 2 ^ (P * a y),
    fun y _ _ => 2 ^ (P * (n * (n - 1 - a y))), fun y _ _ => 2 ^ (P * (n - 1 - a y))]⟩
  refine hasCloseCrossingResolution_iff.2 ⟨1, fun _ => -((P * (n ^ 2 - 1) : ℕ) : ℤ),
    fun _ => τ, le_rfl, fun _ => ⟨by simp, isOfHeight_iff.2 fun k y i b => ?_,
      by simp [τ, load_def]⟩, fun x => ?_⟩
  · have hle (y : X) : a y ≤ n - 1 := by have := ha y; omega
    have hA : n * (n - 1) ≤ n ^ 2 - 1 := hR ▸ Nat.le_add_right _ _
    have hB : n - 1 ≤ n ^ 2 - 1 := hR ▸ Nat.le_add_left _ _
    fin_cases k
    · exact hpow ((Nat.mul_le_mul_left n (hle y)).trans hA)
    · exact hpow ((hle y).trans hB)
    · exact hpow ((Nat.mul_le_mul_left n (Nat.sub_le _ _)).trans hA)
    · exact hpow ((Nat.sub_le _ _).trans hB)
  · have hcoeff : (τ.coeff x : ℂ) = 2 ^ (P * (n * a (x 0))) * 2 ^ (P * a (x 1)) *
        2 ^ (P * (n * (n - 1 - a (x 2)))) * 2 ^ (P * (n - 1 - a (x 3))) := by
      simp [τ, coeff_def]
    have hcross : crossingCoeff x = if ρ (x 0, x 1) = ρ (x 2, x 3) then 1 else 0 := by
      simp only [crossingCoeff_def, hρinj.eq_iff, Prod.mk.injEq]
    rw [Fin.sum_univ_one, hcoeff, OneTerm.two_zpow_mul_eq (ha _) (ha _), hcross, hρ, hρ]
    exact_mod_cast OneTerm.isPClose_ite_two_zpow

/-- The crossing tensor `X_w` is `(A w)`-close to one term `2 ^ e τ`, where `τ` is a square term of
widths `(0, 0)` and height `A (4 ^ w - 1) w`, and `|e| ≤ A (4 ^ w - 1) w`. So the resolutions
asked for by the two-error crossing rule exist with a single term, even of load `0`, if the
constant `C` may depend on `w`, here `C = A (4 ^ w - 1)`. -/
theorem hasCloseCrossingResolution_one_fin (w A : ℕ) :
    HasCloseCrossingResolution (Fin w → Fin 2) (A * w) (A * (4 ^ w - 1) * w) 0 1 := by
  have h := hasCloseCrossingResolution_one (X := Fin w → Fin 2) (A * w)
  rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm w 2, pow_mul,
    show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.mul_right_comm] at h

/-! ### Doubled load -/

namespace OneTerm

variable {Y Z : Type*} [DecidableEq Y] [DecidableEq Z]

/-- The routed crossing on `Y × Z`: the contraction of the four indicator tables of the routing in
which the `Y`-part of the wire `0–2` passes the corner `1`, its `Z`-part the corner `3`, the
`Y`-part of the wire `1–3` the corner `0`, and its `Z`-part the corner `2`, is the crossing
tensor. -/
private theorem sum_route [Fintype Y] [Fintype Z] (p₀ p₁ p₂ p₃ : Y × Z) :
    ∑ i : Y × Y, ∑ j : Z × Z, ∑ a : Y × Z, ∑ b : Z × Y,
      (if i.1 = p₀.1 ∧ b.1 = p₀.2 ∧ i.2 = b.2 then 1 else 0 : ℤ) *
        (if i.2 = p₁.1 ∧ a.2 = p₁.2 ∧ a.1 = i.1 then 1 else 0) *
        (if a.1 = p₂.1 ∧ j.1 = p₂.2 ∧ j.2 = a.2 then 1 else 0) *
        (if b.2 = p₃.1 ∧ j.2 = p₃.2 ∧ j.1 = b.1 then 1 else 0) =
      if p₀ = p₂ ∧ p₁ = p₃ then 1 else 0 := by
  -- The four indicators hold together exactly when the labels are the ones read off from `p₀`
  -- and `p₁`, and `p₂ = p₀`, `p₃ = p₁`.
  have key (i : Y × Y) (j : Z × Z) (a : Y × Z) (b : Z × Y) :
      (((i.1 = p₀.1 ∧ b.1 = p₀.2 ∧ i.2 = b.2) ∧ (i.2 = p₁.1 ∧ a.2 = p₁.2 ∧ a.1 = i.1)) ∧
          (a.1 = p₂.1 ∧ j.1 = p₂.2 ∧ j.2 = a.2)) ∧ (b.2 = p₃.1 ∧ j.2 = p₃.2 ∧ j.1 = b.1) ↔
        b = (p₀.2, p₁.1) ∧ a = (p₀.1, p₁.2) ∧ j = (p₀.2, p₁.2) ∧ i = (p₀.1, p₁.1) ∧
          (p₀ = p₂ ∧ p₁ = p₃) := by
    obtain ⟨i₁, i₂⟩ := i
    obtain ⟨j₁, j₂⟩ := j
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨b₁, b₂⟩ := b
    obtain ⟨y₀, z₀⟩ := p₀
    obtain ⟨y₁, z₁⟩ := p₁
    obtain ⟨y₂, z₂⟩ := p₂
    obtain ⟨y₃, z₃⟩ := p₃
    simp only [Prod.mk.injEq]
    grind
  simp only [ite_zero_mul_ite_zero, mul_one]
  simp only [key, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end OneTerm

/-- On an index type `X` embedded in a product `Y × Z`, the crossing tensor is exactly one square
term with tables of entries `0` and `1`, of widths `(u, v)` with `|Y| ^ 2, |Z| ^ 2 ≤ 2 ^ u` and
`|Y| |Z| ≤ 2 ^ v`. The labels on the sides `0–1`, `2–3`, `1–2` and `3–0` of the square carry
pairs in `Y × Y`, `Z × Z`, `Y × Z` and `Z × Y`: the `Y`-part of the wire `0–2` runs through the
corner `1` and its `Z`-part through the corner `3`, and the `Y`-part of the wire `1–3` runs
through the corner `0` and its `Z`-part through the corner `2`. -/
theorem exists_coeff_eq_crossingCoeff_of_embedding_prod {Y Z : Type*} [Fintype Y] [Fintype Z]
    [DecidableEq X] (φ : X ↪ Y × Z) {u v : ℕ}
    (hY : Fintype.card Y ^ 2 ≤ 2 ^ u) (hZ : Fintype.card Z ^ 2 ≤ 2 ^ u)
    (hYZ : Fintype.card Y * Fintype.card Z ≤ 2 ^ v) :
    ∃ τ : SquareTerm ℤ X, τ.u = u ∧ τ.v = v ∧
      (∀ k y i a, τ.table k y i a = 0 ∨ τ.table k y i a = 1) ∧
      ∀ x, τ.coeff x = crossingCoeff x := by
  classical
  obtain ⟨eI⟩ : Nonempty (Y × Y ↪ (Fin u → Fin 2)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [← sq] using hY)
  obtain ⟨eI'⟩ : Nonempty (Z × Z ↪ (Fin u → Fin 2)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [← sq] using hZ)
  obtain ⟨eJ⟩ : Nonempty (Y × Z ↪ (Fin v → Fin 2)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hYZ)
  obtain ⟨eJ'⟩ : Nonempty (Z × Y ↪ (Fin v → Fin 2)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hYZ)
  refine ⟨ofEmbedding eI eI' eJ eJ'
    (fun y i b => if i.1 = (φ y).1 ∧ b.1 = (φ y).2 ∧ i.2 = b.2 then 1 else 0)
    (fun y i a => if i.2 = (φ y).1 ∧ a.2 = (φ y).2 ∧ a.1 = i.1 then 1 else 0)
    (fun y j a => if a.1 = (φ y).1 ∧ j.1 = (φ y).2 ∧ j.2 = a.2 then 1 else 0)
    (fun y j b => if b.2 = (φ y).1 ∧ j.2 = (φ y).2 ∧ j.1 = b.1 then 1 else 0),
    by simp, by simp, fun k y i a => ?_, fun x => ?_⟩
  · have hind (p : Prop) [Decidable p] : (if p then 1 else 0 : ℤ) ∈ ({0, 1} : Set ℤ) := by
      split_ifs <;> simp
    exact table_ofEmbedding_mem (s := {0, 1}) _ _ _ _ _ _ _ _ (by simp) (fun _ _ _ => hind _)
      (fun _ _ _ => hind _) (fun _ _ _ => hind _) (fun _ _ _ => hind _) k y i a
  · rw [coeff_ofEmbedding, OneTerm.sum_route, ← crossingCoeff_comp φ.injective, crossingCoeff_def]
    simp only [Function.comp_apply]

/-- The crossing tensor `X_w` is exactly one square term of widths `(2 ⌈w/2⌉, w)` with tables of
entries `0` and `1`, so of load `2 w` for even `w`. It is the term of
`TauCeti.exists_coeff_eq_crossingCoeff_of_embedding_prod` for the labels of `w` bits read as pairs
of labels of `⌈w/2⌉` and of `⌊w/2⌋` bits. -/
theorem exists_coeff_eq_crossingCoeff (w : ℕ) :
    ∃ τ : SquareTerm ℤ (Fin w → Fin 2), τ.u = 2 * ((w + 1) / 2) ∧ τ.v = w ∧
      (∀ k y i a, τ.table k y i a = 0 ∨ τ.table k y i a = 1) ∧
      ∀ x, τ.coeff x = crossingCoeff x := by
  have hw : (w + 1) / 2 + w / 2 = w := by omega
  have hcard : Fintype.card (Fin w → Fin 2) =
      Fintype.card ((Fin ((w + 1) / 2) → Fin 2) × (Fin (w / 2) → Fin 2)) := by
    simp [← pow_add, hw]
  refine exists_coeff_eq_crossingCoeff_of_embedding_prod
    (Fintype.equivOfCardEq hcard).toEmbedding ?_ ?_ ?_
  · simp [← pow_mul, mul_comm]
  · simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by omega)
  · simp [← pow_add, hw]

end TauCeti
