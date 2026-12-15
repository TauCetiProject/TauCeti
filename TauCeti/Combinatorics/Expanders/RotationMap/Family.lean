/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.RotationMap.Power
public import TauCeti.Combinatorics.Expanders.RotationMap.ZigZag

/-!
# Explicit expander family via iterated squaring and zig-zag product

This file constructs the Reingold–Vadhan–Wigderson constant-degree expander family obtained by
alternating graph squaring and the zig-zag product with a fixed base rotation map `H`.

Given an equivalence `e : P ≃ P'`, `TauCeti.relabelPorts e R` renames the ports of a rotation map
`R : V × P → V × P` along `e`. Relabeling preserves involutivity
(`TauCeti.relabelPorts_involutive_iff`), adjacency counts (`TauCeti.adjCount_relabelPorts`), the
normalized adjacency matrix (`TauCeti.normAdj_relabelPorts`), and the spectral parameter
(`TauCeti.secondEigenvalue_relabelPorts`).

For a base rotation map `H : W × Q → W × Q` and an equivalence `e : (Fin 2 → Q × Q) ≃ W`
matching the port set of a square of degree `d²` with the `d⁴` vertices of `H`, the family
`TauCeti.zigZagFamily H e n` on vertex types `TauCeti.zigZagFamilyVertex W n` is defined by
`G₀ = H²` (with ports relabeled to `Q × Q`) and `G_{n + 1} = zigZag (G_n²) H` (with the ports of
`G_n²` relabeled to `W` along `e`). Whenever `H` is involutive with `secondEigenvalue H ≤ 1 / 4`,
every member `G_n` is an involutive rotation map of degree `d²` on `(Fintype.card W) ^ (n + 1)`
vertices with `secondEigenvalue (zigZagFamily H e n) ≤ 1 / 2` (`TauCeti.zigZagFamily_spec`).

## Main definitions

* `TauCeti.relabelPorts`: port relabeling of a rotation map along an equivalence.
* `TauCeti.zigZagFamilyVertex`: the iterated vertex type `W, W × W, (W × W) × W, ...`.
* `TauCeti.zigZagFamily`: the Reingold–Vadhan–Wigderson expander family `G₀ = H²`,
  `G_{n + 1} = zigZag (G_n²) H`.

## Main results

* `TauCeti.relabelPorts_involutive_iff`, `TauCeti.adjCount_relabelPorts`,
  `TauCeti.normAdj_relabelPorts`, `TauCeti.secondEigenvalue_relabelPorts`: invariance of
  involutivity, adjacency counts, normalized adjacency matrix, and spectral parameter under port
  relabeling.
* `TauCeti.card_zigZagFamilyVertex`, `TauCeti.card_zigZagFamilyVertex_of_equiv`: vertex count
  `(Fintype.card W) ^ (n + 1) = (Fintype.card Q) ^ (4 * (n + 1))`.
* `TauCeti.zigZagFamily_involutive`: every member of the family is involutive when `H` is.
* `TauCeti.secondEigenvalue_zigZagFamily_le`: uniform spectral bound `λ(G_n) ≤ 1 / 2` when `H` is
  involutive and `λ(H) ≤ 1 / 4`.
* `TauCeti.zigZagFamily_spec`: combined specification of involutivity, vertex count, and spectral
  bound for `zigZagFamily`.

## Implementation notes

`TauCeti.zigZagFamilyVertex` is declared as an `abbrev` (reducible and exposed) so that
`zigZagFamilyVertex W 0` reduces definitionally to `W` and `zigZagFamilyVertex W (n + 1)` reduces
to `zigZagFamilyVertex W n × W` at reducible transparency, allowing downstream `simp` and `rw`
calls using `zigZagFamily_zero` and `zigZagFamily_succ` to match enclosing applications cleanly.
The spectral bound follows by induction on `n` from `secondEigenvalue_rotationPower` at exponent
`2` and the additive zig-zag bound `secondEigenvalue_zigZag_le_add`.

## References

* O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*, Annals of Mathematics 155 (2002), Theorem 1.4, p. 161.
  [arXiv:math/0406038](https://arxiv.org/abs/math/0406038)
* S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bulletin of the
  American Mathematical Society 43 (2006), Section 9.2 and Proposition 9.2, p. 509.
-/

public section

namespace TauCeti

section RelabelPorts

variable {V P P' : Type*}

/-- Relabel the ports of a rotation map `R : V × P → V × P` along an equivalence `e : P ≃ P'`. -/
def relabelPorts (e : P ≃ P') (R : V × P → V × P) : V × P' → V × P' :=
  fun x ↦
    let y := R (x.1, e.symm x.2)
    (y.1, e y.2)

/-- Applying `relabelPorts e R` translates the port back along `e.symm`, applies `R`, and
translates the arrival port forward along `e`. -/
@[simp] theorem relabelPorts_apply (e : P ≃ P') (R : V × P → V × P) (x : V × P') :
    relabelPorts e R x = let y := R (x.1, e.symm x.2); (y.1, e y.2) := (rfl)

/-- A port-relabeled rotation map is involutive if and only if the original rotation map is
involutive. -/
@[simp] theorem relabelPorts_involutive_iff (e : P ≃ P') (R : V × P → V × P) :
    Function.Involutive (relabelPorts e R) ↔ Function.Involutive R := by
  refine ⟨fun h ⟨v, p⟩ ↦ ?_, fun h ⟨v, p⟩ ↦ ?_⟩
  · have hv := h (v, e p)
    simpa only [relabelPorts_apply, Equiv.symm_apply_apply, Prod.mk.eta, Prod.ext_iff,
      Equiv.apply_eq_iff_eq] using hv
  · simp only [relabelPorts_apply, Equiv.symm_apply_apply, Prod.mk.eta, h _,
      Equiv.apply_symm_apply]

/-- Relabeling ports preserves the adjacency count matrix. -/
@[simp] theorem adjCount_relabelPorts [DecidableEq V] [Fintype P] [Fintype P']
    (e : P ≃ P') (R : V × P → V × P) :
    adjCount (relabelPorts e R) = adjCount R := by
  ext v w
  simp only [adjCount_apply, relabelPorts_apply]
  exact Finset.card_equiv e.symm fun p' ↦ by simp

/-- Relabeling ports preserves the normalized adjacency matrix. -/
@[simp] theorem normAdj_relabelPorts [DecidableEq V] [Fintype P] [Fintype P']
    (e : P ≃ P') (R : V × P → V × P) :
    normAdj (relabelPorts e R) = normAdj R := by
  rw [normAdj_eq_inv_card_smul_map_adjCount, normAdj_eq_inv_card_smul_map_adjCount,
    adjCount_relabelPorts, Fintype.card_congr e]

/-- Relabeling ports preserves the spectral parameter `secondEigenvalue`. -/
@[simp] theorem secondEigenvalue_relabelPorts [Fintype V] [DecidableEq V] [Fintype P] [Fintype P']
    (e : P ≃ P') (R : V × P → V × P) :
    secondEigenvalue (relabelPorts e R) = secondEigenvalue R :=
  secondEigenvalue_eq_of_adjCount_eq (adjCount_relabelPorts e R)

end RelabelPorts

section ZigZagFamily

universe u v

/-- The vertex types of the Reingold–Vadhan–Wigderson expander family:
`W, W × W, (W × W) × W, ...`. -/
abbrev zigZagFamilyVertex (W : Type u) : ℕ → Type u
  | 0 => W
  | n + 1 => zigZagFamilyVertex W n × W

/-- Each vertex type `zigZagFamilyVertex W n` is finite when `W` is finite. -/
instance instFintypeZigZagFamilyVertex (W : Type u) [Fintype W] :
    ∀ n, Fintype (zigZagFamilyVertex W n)
  | 0 => inferInstanceAs (Fintype W)
  | n + 1 =>
    letI := instFintypeZigZagFamilyVertex W n
    inferInstanceAs (Fintype (zigZagFamilyVertex W n × W))

/-- Each vertex type `zigZagFamilyVertex W n` has decidable equality when `W` does. -/
instance instDecidableEqZigZagFamilyVertex (W : Type u) [DecidableEq W] :
    ∀ n, DecidableEq (zigZagFamilyVertex W n)
  | 0 => inferInstanceAs (DecidableEq W)
  | n + 1 =>
    letI := instDecidableEqZigZagFamilyVertex W n
    inferInstanceAs (DecidableEq (zigZagFamilyVertex W n × W))

/-- The `n`-th vertex type `zigZagFamilyVertex W n` has `(Fintype.card W) ^ (n + 1)` elements. -/
@[simp] theorem card_zigZagFamilyVertex (W : Type u) [Fintype W] (n : ℕ) :
    Fintype.card (zigZagFamilyVertex W n) = Fintype.card W ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

/-- When `e : (Fin 2 → Q × Q) ≃ W`, `zigZagFamilyVertex W n` has `d ^ (4 * (n + 1))` vertices,
where `d = Fintype.card Q`. -/
theorem card_zigZagFamilyVertex_of_equiv {W : Type u} {Q : Type v} [Fintype W] [Fintype Q]
    (e : (Fin 2 → Q × Q) ≃ W) (n : ℕ) :
    Fintype.card (zigZagFamilyVertex W n) = Fintype.card Q ^ (4 * (n + 1)) := by
  have hW : Fintype.card W = Fintype.card Q ^ 4 := by
    rw [← Fintype.card_congr e, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [card_zigZagFamilyVertex, hW, ← pow_mul]

/-- The Reingold–Vadhan–Wigderson expander family `G₀ = H²`, `G_{n + 1} = zigZag (G_n²) H`: the
ports of `H²` are relabeled to `Q × Q` via `piFinTwoEquiv`, and the ports of `G_n²` are relabeled
to `W` along `e`. -/
def zigZagFamily {W : Type u} {Q : Type v} (H : W × Q → W × Q) (e : (Fin 2 → Q × Q) ≃ W) :
    (n : ℕ) → zigZagFamilyVertex W n × (Q × Q) → zigZagFamilyVertex W n × (Q × Q)
  | 0 => relabelPorts (piFinTwoEquiv fun _ ↦ Q) (rotationPower H 2)
  | n + 1 => zigZag (relabelPorts e (rotationPower (zigZagFamily H e n) 2)) H

/-- Base case `G₀ = H²` (with ports relabeled to `Q × Q`) of the zig-zag expander family. -/
@[simp] theorem zigZagFamily_zero {W : Type u} {Q : Type v} (H : W × Q → W × Q)
    (e : (Fin 2 → Q × Q) ≃ W) :
    zigZagFamily H e 0 = relabelPorts (piFinTwoEquiv fun _ ↦ Q) (rotationPower H 2) := (rfl)

/-- Inductive step `G_{n + 1} = zigZag (G_n²) H` (with ports of `G_n²` relabeled along `e`) of the
zig-zag expander family. -/
@[simp] theorem zigZagFamily_succ {W : Type u} {Q : Type v} (H : W × Q → W × Q)
    (e : (Fin 2 → Q × Q) ≃ W) (n : ℕ) :
    zigZagFamily H e (n + 1) =
      zigZag (relabelPorts e (rotationPower (zigZagFamily H e n) 2)) H := (rfl)

/-- Every member of `zigZagFamily H e` is involutive whenever the base map `H` is involutive. -/
theorem zigZagFamily_involutive {W : Type u} {Q : Type v} {H : W × Q → W × Q}
    (hH : Function.Involutive H) (e : (Fin 2 → Q × Q) ≃ W) (n : ℕ) :
    Function.Involutive (zigZagFamily H e n) := by
  induction n with
  | zero => exact (relabelPorts_involutive_iff _ _).2 (rotationPower_involutive hH 2)
  | succ n ih =>
    exact zigZag_involutive
      ((relabelPorts_involutive_iff e _).2 (rotationPower_involutive ih 2)) hH

/-- Uniform spectral expansion bound for the Reingold–Vadhan–Wigderson family: if `H` is
involutive with `secondEigenvalue H ≤ 1 / 4`, then `secondEigenvalue (zigZagFamily H e n) ≤ 1 / 2`
for every `n`. -/
theorem secondEigenvalue_zigZagFamily_le {W : Type u} {Q : Type v} [Fintype W] [DecidableEq W]
    [Fintype Q] {H : W × Q → W × Q} (hH : Function.Involutive H)
    (e : (Fin 2 → Q × Q) ≃ W) (hHquarter : secondEigenvalue H ≤ 1 / 4) (n : ℕ) :
    secondEigenvalue (zigZagFamily H e n) ≤ 1 / 2 := by
  induction n with
  | zero =>
    rw [zigZagFamily_zero, secondEigenvalue_relabelPorts,
      secondEigenvalue_rotationPower hH two_ne_zero]
    nlinarith [secondEigenvalue_nonneg H]
  | succ n ih =>
    have hstep : secondEigenvalue (zigZagFamily H e (n + 1)) ≤
        secondEigenvalue (zigZagFamily H e n) ^ 2 + secondEigenvalue H := by
      rw [zigZagFamily_succ]
      refine (secondEigenvalue_zigZag_le_add
        ((relabelPorts_involutive_iff e _).2
          (rotationPower_involutive (zigZagFamily_involutive hH e n) 2))
        hH).trans_eq ?_
      rw [secondEigenvalue_relabelPorts,
        secondEigenvalue_rotationPower (zigZagFamily_involutive hH e n) two_ne_zero]
    nlinarith [secondEigenvalue_nonneg (zigZagFamily H e n)]

/-- **Explicit expander family specification** (Hoory–Linial–Wigderson, Proposition 9.2;
Reingold–Vadhan–Wigderson, Theorem 1.4): if `H` is an involutive rotation map with
`secondEigenvalue H ≤ 1 / 4` and `e : (Fin 2 → Q × Q) ≃ W`, then for every `n` the rotation map
`zigZagFamily H e n` is involutive, has `(Fintype.card W) ^ (n + 1)` vertices (and degree
`(Fintype.card Q) ^ 2`), and satisfies `secondEigenvalue (zigZagFamily H e n) ≤ 1 / 2`. -/
theorem zigZagFamily_spec {W : Type u} {Q : Type v} [Fintype W] [DecidableEq W] [Fintype Q]
    (H : W × Q → W × Q) (hH : Function.Involutive H)
    (e : (Fin 2 → Q × Q) ≃ W) (hHquarter : secondEigenvalue H ≤ 1 / 4) (n : ℕ) :
    Function.Involutive (zigZagFamily H e n) ∧
      Fintype.card (zigZagFamilyVertex W n) = Fintype.card W ^ (n + 1) ∧
      secondEigenvalue (zigZagFamily H e n) ≤ 1 / 2 :=
  ⟨zigZagFamily_involutive hH e n, card_zigZagFamilyVertex W n,
    secondEigenvalue_zigZagFamily_le hH e hHquarter n⟩

end ZigZagFamily

end TauCeti
