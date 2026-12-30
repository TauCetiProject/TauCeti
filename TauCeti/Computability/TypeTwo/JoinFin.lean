/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.Computability.TypeTwo.Computable
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Data.PFun.Basic

/-!
# Iterated joins and unjoins of finitely many streams

This file iterates the binary stream join `TauCeti.TypeTwo.join` to combine finitely many
streams `xs : Fin m → ℕ → ℕ` into a single stream `joinFin xs : ℕ → ℕ`:

* for `m = 0`, `joinFin xs` is the constant-zero stream;
* for `m = 1`, `joinFin xs` is `xs 0`;
* for `m + 2`, `joinFin xs = join (xs 0) (joinFin (Fin.tail xs))`.

The inverse `unjoinFin` repeatedly separates even and odd addresses (`fun k => x (2 * k)` and
`fun k => x (2 * k + 1)`), giving an equivalence `joinFinEquiv : (Fin m → ℕ → ℕ) ≃ (ℕ → ℕ)`
whenever `1 ≤ m`. We also record Type-2 computability of `id`, even/odd extraction, composition,
binary and finite joins, unjoin projections, and the coordinatewise pairing/unpairing maps
relating pairs of streams `(ℕ → ℕ) × (ℕ → ℕ)` to single streams `ℕ → ℕ` through `Nat.pair`.

## Main definitions

* `TauCeti.TypeTwo.joinFin`: iterated join of a finite tuple of streams.
* `TauCeti.TypeTwo.unjoinFin`: inverse extraction of the components of a joined stream.
* `TauCeti.TypeTwo.joinFinEquiv`: equivalence `(Fin m → ℕ → ℕ) ≃ (ℕ → ℕ)` for `1 ≤ m`.

## Main results

* `TauCeti.TypeTwo.join_even_odd`: recombining the even and odd addresses recovers a stream.
* `TauCeti.TypeTwo.unjoinFin_joinFin` and `TauCeti.TypeTwo.joinFin_unjoinFin`: round-trip laws
  for `joinFin` and `unjoinFin`.
* `TauCeti.TypeTwo.Type2Computable.comp`, `TauCeti.TypeTwo.type2Computable_join`,
  `TauCeti.TypeTwo.type2Computable_unjoinFin_apply`,
  `TauCeti.TypeTwo.type2Computable_joinFin`: Type-2 computability of composition, joins, and
  unjoin projections.
* `TauCeti.TypeTwo.type2Computable_pair_even_odd` and
  `TauCeti.TypeTwo.type2Computable_join_unpair`: Type-2 computable conversions between binary
  joins and coordinatewise `Nat.pair`-coded streams.
-/

public section

open TauCeti.Oracle.Single

namespace TauCeti.TypeTwo

/-! ### Splitting and recombining binary joins -/

/-- Joining the even- and odd-indexed substreams recovers the original stream. -/
@[simp]
theorem join_even_odd (x : ℕ → ℕ) :
    join (fun k => x (2 * k)) (fun k => x (2 * k + 1)) = x := by
  funext z
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' z
  · exact join_two_mul _ _ k
  · exact join_two_mul_add_one _ _ k

/-! ### Iterated finite joins and unjoins -/

/-- Iterated join of `m` streams: `0` yields the constant-zero stream, `1` returns the sole
stream, and `m + 2` joins the head with the iterated join of the tail. -/
def joinFin : {m : ℕ} → (Fin m → ℕ → ℕ) → ℕ → ℕ
  | 0, _ => fun _ => 0
  | 1, xs => xs 0
  | _ + 2, xs => join (xs 0) (joinFin (Fin.tail xs))

/-- The iterated join of zero streams is the constant-zero stream. -/
@[simp]
theorem joinFin_zero (xs : Fin 0 → ℕ → ℕ) : joinFin xs = fun _ => 0 := (rfl)

/-- The iterated join of one stream is that stream. -/
@[simp]
theorem joinFin_one (xs : Fin 1 → ℕ → ℕ) : joinFin xs = xs 0 := (rfl)

/-- The iterated join of `m + 2` streams joins the first stream with the join of the tail. -/
theorem joinFin_add_two {m : ℕ} (xs : Fin (m + 2) → ℕ → ℕ) :
    joinFin xs = join (xs 0) (joinFin (Fin.tail xs)) := (rfl)

/-- On a pair of streams, `joinFin` agrees with `join`. -/
@[simp]
theorem joinFin_pair (x y : ℕ → ℕ) : joinFin ![x, y] = join x y := by
  simp [joinFin_add_two]

/-- On `Fin.cons x xs` with a nonempty tail, `joinFin` joins `x` with `joinFin xs`. -/
@[simp]
theorem joinFin_cons_succ {m : ℕ} (x : ℕ → ℕ) (xs : Fin (m + 1) → ℕ → ℕ) :
    joinFin (Fin.cons x xs) = join x (joinFin xs) := by
  rw [joinFin_add_two]
  simp [Fin.tail_cons]

/-- Inverse of `joinFin`: extracts `m` streams from a single stream by repeatedly splitting even
and odd addresses. -/
def unjoinFin : (m : ℕ) → (ℕ → ℕ) → Fin m → ℕ → ℕ
  | 0, _ => Fin.elim0
  | 1, x => ![x]
  | m + 2, x => Fin.cons (fun k => x (2 * k)) (unjoinFin (m + 1) (fun k => x (2 * k + 1)))

/-- Extracting zero streams yields the empty tuple. -/
@[simp]
theorem unjoinFin_zero (x : ℕ → ℕ) : unjoinFin 0 x = Fin.elim0 := (rfl)

/-- Extracting one stream yields the singleton tuple. -/
@[simp]
theorem unjoinFin_one (x : ℕ → ℕ) : unjoinFin 1 x = ![x] := (rfl)

/-- Extracting `m + 2` streams places the even addresses first and splits the odd addresses. -/
theorem unjoinFin_add_two (m : ℕ) (x : ℕ → ℕ) :
    unjoinFin (m + 2) x =
      Fin.cons (fun k => x (2 * k)) (unjoinFin (m + 1) (fun k => x (2 * k + 1))) := (rfl)

/-- `unjoinFin` is a left inverse to `joinFin`. -/
@[simp]
theorem unjoinFin_joinFin {m : ℕ} (xs : Fin m → ℕ → ℕ) : unjoinFin m (joinFin xs) = xs := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    cases m with
    | zero =>
      funext i
      fin_cases i
      rfl
    | succ m =>
      rw [joinFin_add_two, unjoinFin_add_two]
      simp only [join_two_mul, join_two_mul_add_one, ih]
      exact Fin.cons_self_tail xs

/-- For `1 ≤ m`, `unjoinFin m` is a right inverse to `joinFin`. -/
@[simp]
theorem joinFin_unjoinFin {m : ℕ} (hm : 1 ≤ m) (x : ℕ → ℕ) : joinFin (unjoinFin m x) = x := by
  induction m generalizing x with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [unjoinFin_add_two, joinFin_cons_succ, ih (by omega), join_even_odd]

/-- For `1 ≤ m`, iterated stream joining is an equivalence between `Fin m → ℕ → ℕ` and `ℕ → ℕ`. -/
def joinFinEquiv {m : ℕ} (hm : 1 ≤ m) : (Fin m → ℕ → ℕ) ≃ (ℕ → ℕ) where
  toFun := joinFin
  invFun := unjoinFin m
  left_inv := unjoinFin_joinFin
  right_inv := joinFin_unjoinFin hm

/-- Applying `joinFinEquiv` computes `joinFin`. -/
@[simp]
theorem joinFinEquiv_apply {m : ℕ} (hm : 1 ≤ m) (xs : Fin m → ℕ → ℕ) :
    joinFinEquiv hm xs = joinFin xs := (rfl)

/-- Applying the inverse of `joinFinEquiv` computes `unjoinFin`. -/
@[simp]
theorem joinFinEquiv_symm_apply {m : ℕ} (hm : 1 ≤ m) (x : ℕ → ℕ) :
    (joinFinEquiv hm).symm x = unjoinFin m x := (rfl)

/-! ### Type-2 computability of stream operations -/

/-- The identity map on Baire space is Type-2 computable. -/
theorem type2Computable_id : Type2Computable (fun x : ℕ → ℕ => x) :=
  type2Computable_iff.2 ⟨Code.oracle, fun x n => by simp [PFun.coe_val]⟩

/-- Taking even addresses is Type-2 computable. -/
theorem type2Computable_even : Type2Computable (fun (x : ℕ → ℕ) k => x (2 * k)) := by
  obtain ⟨c, hc⟩ := Code.exists_code_of_computable Primrec.nat_double.to_comp
  exact type2Computable_iff.2 ⟨Code.comp Code.oracle c, fun x n => by
    rw [Code.eval_comp_oracle (hc _ n), PFun.coe_val]⟩

/-- Taking odd addresses is Type-2 computable. -/
theorem type2Computable_odd : Type2Computable (fun (x : ℕ → ℕ) k => x (2 * k + 1)) := by
  obtain ⟨c, hc⟩ := Code.exists_code_of_computable Primrec.nat_double_succ.to_comp
  exact type2Computable_iff.2 ⟨Code.comp Code.oracle c, fun x n => by
    rw [Code.eval_comp_oracle (hc _ n), PFun.coe_val]⟩

/-- Type-2 computable maps are closed under composition. -/
theorem Type2Computable.comp {F G : (ℕ → ℕ) → ℕ → ℕ}
    (hG : Type2Computable G) (hF : Type2Computable F) :
    Type2Computable (G ∘ F) := by
  obtain ⟨eG, hG⟩ := type2Computable_iff.1 hG
  obtain ⟨eF, hF⟩ := type2Computable_iff.1 hF
  exact type2Computable_iff.2 ⟨eG.subst eF, fun x n => by
    have hx : Code.eval (x : ℕ →. ℕ) eF = (F x : ℕ →. ℕ) :=
      funext fun k => (hF x k).trans (PFun.coe_val _ k).symm
    rw [Code.eval_subst, hx, hG (F x) n]
    rfl⟩

/-- The pointwise join of two Type-2 computable maps is Type-2 computable. -/
theorem type2Computable_join {F G : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2Computable F) (hG : Type2Computable G) :
    Type2Computable (fun x => join (F x) (G x)) := by
  obtain ⟨eF, hF⟩ := type2Computable_iff.1 hF
  obtain ⟨eG, hG⟩ := type2Computable_iff.1 hG
  obtain ⟨J, -, hJ⟩ := Code.exists_parityJoin
  exact type2Computable_iff.2 ⟨J eF eG, fun x n => by
    rw [hJ n (hF x (n / 2)) (hG x (n / 2)), join_apply]⟩

/-- Each component projection of `unjoinFin` is Type-2 computable. -/
theorem type2Computable_unjoinFin_apply (m : ℕ) (i : Fin m) :
    Type2Computable (fun x => unjoinFin m x i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases m with
    | zero =>
      fin_cases i
      exact type2Computable_id
    | succ m =>
      refine Fin.cases ?_ (fun j => ?_) i
      · exact type2Computable_even
      · exact (ih j).comp type2Computable_odd

/-- The iterated join of a finite family of Type-2 computable maps is Type-2 computable. -/
theorem type2Computable_joinFin {m : ℕ} {F : Fin m → (ℕ → ℕ) → ℕ → ℕ}
    (hF : ∀ i, Type2Computable (F i)) :
    Type2Computable (fun x => joinFin (fun i => F i x)) := by
  induction m with
  | zero => exact type2Computable_iff.2 ⟨Code.zero, fun _ _ => by simp⟩
  | succ m ih =>
    cases m with
    | zero => exact hF 0
    | succ m => exact type2Computable_join (hF 0) (ih fun i => hF i.succ)

/-- Pairing the even and odd addresses coordinatewise via `Nat.pair` is Type-2 computable. -/
theorem type2Computable_pair_even_odd :
    Type2Computable (fun z i => Nat.pair (z (2 * i)) (z (2 * i + 1))) := by
  obtain ⟨eE, hE⟩ := type2Computable_iff.1 type2Computable_even
  obtain ⟨eO, hO⟩ := type2Computable_iff.1 type2Computable_odd
  exact type2Computable_iff.2 ⟨Code.pair eE eO, fun z i => by
    rw [Code.eval_pair_of_left_eq_some (hE z i), hO z i, Part.map_some]⟩

/-- Unpairing a stream coordinatewise via `Nat.unpair` and joining the two components is Type-2
computable. -/
theorem type2Computable_join_unpair :
    Type2Computable (fun w => join (fun i => (w i).unpair.1) (fun i => (w i).unpair.2)) := by
  refine type2Computable_join ?_ ?_
  · exact type2Computable_iff.2 ⟨Code.comp Code.left Code.oracle, fun w i => by
      rw [Code.eval_comp, Code.eval_oracle, PFun.coe_val, PFun.some_bind, Code.eval_left]⟩
  · exact type2Computable_iff.2 ⟨Code.comp Code.right Code.oracle, fun w i => by
      rw [Code.eval_comp, Code.eval_oracle, PFun.coe_val, PFun.some_bind, Code.eval_right]⟩

end TauCeti.TypeTwo
