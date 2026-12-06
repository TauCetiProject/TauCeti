/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Combinatorics.Additive.ImageCard

/-!
# Counting integer points through their classes modulo a submodule

Let `S ⊆ ℤ^ι` be a finite set of integer points and `V ⊆ K^ι` a submodule over a ring `K`
(in the applications, a subspace over a field), and write `π_V : K^ι → K^ι / V` for the quotient
map, applied to integer points through the coordinate cast `ℤ^ι → K^ι`. Two points of `S` in the
same class modulo `V` differ by a point of `(S - S) ∩ V`, so for every additive map `f` out of
`ℤ^ι`,

`#f(S) ≤ #π_V(S) · #f((S - S) ∩ V)`.

This is the additive form of `AddMonoidHom.ncard_image_le_mul_ncard_image_sub_inter_ker` for the
homomorphism `π_V ∘ cast`, whose kernel is the set of integer points lying in `V`.

## Main results

* `AddMonoidHom.ncard_image_le_ncard_image_mkQ_mul_ncard_image_sub_inter`: the inequality above.
* `TauCeti.finite_sub_inter` and `TauCeti.zero_mem_sub_inter`: for a finite `S`, the set
  `(S - S) ∩ V` is finite, and for a nonempty `S` it contains `0`.
* `TauCeti.mul_pow_mul_lt_mul_ncard_sub_inter`: with `m = #ι` and `d = dim V`, the inequality
  `(d + 1) #π_V(S) ≤ (m + 1) T₀^(m-d)` turns `(m + 1) T₀^m x < y #S` into
  `(d + 1) T₀^d x < y #((S - S) ∩ V)`.
-/

public section

open Module Set
open scoped Pointwise

variable {ι K : Type*} [Ring K]

namespace AddMonoidHom

/-- **Counting through the classes modulo `V`.** For a finite set `S ⊆ ℤ^ι`, a submodule
`V ⊆ K^ι` and an additive map `f` out of `ℤ^ι`, the images of the elements of `S` in one class
modulo `V` are translates of images of elements of `(S - S) ∩ V`, so
`#f(S) ≤ #π_V(S) · #f((S - S) ∩ V)`. -/
theorem ncard_image_le_ncard_image_mkQ_mul_ncard_image_sub_inter {B : Type*} [AddZeroClass B]
    (f : (ι → ℤ) →+ B) {S : Set (ι → ℤ)} (hS : S.Finite) (V : Submodule K (ι → K)) :
    (f '' S).ncard ≤ ((fun s ↦ V.mkQ fun i ↦ (s i : K)) '' S).ncard *
      (f '' ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V})).ncard := by
  let φ : (ι → ℤ) →+ ι → K := AddMonoidHom.compLeft (Int.castAddHom K) _
  have hπ : ⇑(V.mkQ.toAddMonoidHom.comp φ) = fun s ↦ V.mkQ fun i ↦ (s i : K) := by
    funext s
    exact congrArg V.mkQ (funext fun i ↦ by simp [φ])
  have hker : ((V.mkQ.toAddMonoidHom.comp φ).ker : Set (ι → ℤ)) =
      {s | (fun i ↦ (s i : K)) ∈ V} := by
    ext s
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, hπ, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Set.mem_ofPred_eq]
  have h := f.ncard_image_le_mul_ncard_image_sub_inter_ker (V.mkQ.toAddMonoidHom.comp φ) hS
  rwa [hker, hπ] at h

end AddMonoidHom

namespace TauCeti

/-- If `S ⊆ ℤ^ι` is finite, so is the set `(S - S) ∩ V` of differences of elements of `S` lying
in a submodule `V ⊆ K^ι`. -/
theorem finite_sub_inter {S : Set (ι → ℤ)} (hS : S.Finite) (V : Submodule K (ι → K)) :
    ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V}).Finite :=
  (hS.sub hS).inter_of_left _

/-- If `S ⊆ ℤ^ι` is nonempty, the set `(S - S) ∩ V` of differences of elements of `S` lying in a
submodule `V ⊆ K^ι` contains `0`. -/
theorem zero_mem_sub_inter {S : Set (ι → ℤ)} (hS : S.Nonempty) (V : Submodule K (ι → K)) :
    (0 : ι → ℤ) ∈ (S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V} := ⟨hS.zero_mem_sub, by
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, Int.cast_zero]
  exact V.zero_mem⟩

/-- With `m = #ι` and `d = dim V`, the inequality `(d + 1) #π_V(S) ≤ (m + 1) T₀^(m-d)` (in the
applications, that of a residual subspace in Waldschmidt's rank argument) turns
`(m + 1) T₀^m x < y #S` into `(d + 1) T₀^d x < y #((S - S) ∩ V)`, because each class of `S`
modulo `V` is a translate of a subset of `(S - S) ∩ V`. -/
theorem mul_pow_mul_lt_mul_ncard_sub_inter [Fintype ι] [StrongRankCondition K]
    {S : Set (ι → ℤ)} {T₀ x y : ℕ} {V : Submodule K (ι → K)}
    (hV : (finrank K V + 1) * ((fun s ↦ V.mkQ fun i ↦ (s i : K)) '' S).ncard ≤
      (Fintype.card ι + 1) * T₀ ^ (Fintype.card ι - finrank K V))
    (hcard : (Fintype.card ι + 1) * T₀ ^ Fintype.card ι * x < y * S.ncard) :
    (finrank K V + 1) * T₀ ^ finrank K V * x <
      y * ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V}).ncard := by
  set d := finrank K V
  set m := Fintype.card ι
  have hS : S.Finite := Set.finite_of_ncard_pos (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcard)
  have hcount := (AddMonoidHom.id _).ncard_image_le_ncard_image_mkQ_mul_ncard_image_sub_inter hS V
  rw [AddMonoidHom.coe_id, Set.image_id, Set.image_id] at hcount
  have hd : d ≤ m := (Submodule.finrank_le V).trans_eq (finrank_fintype_fun_eq_card K)
  have hpow : T₀ ^ m = T₀ ^ (m - d) * T₀ ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  refine Nat.lt_of_mul_lt_mul_left (a := (m + 1) * T₀ ^ (m - d)) ?_
  calc (m + 1) * T₀ ^ (m - d) * ((d + 1) * T₀ ^ d * x)
      = (d + 1) * ((m + 1) * T₀ ^ m * x) := by rw [hpow]; ring
    _ < (d + 1) * (y * S.ncard) := Nat.mul_lt_mul_of_pos_left hcard d.succ_pos
    _ ≤ y * ((d + 1) * ((fun s ↦ V.mkQ fun i ↦ (s i : K)) '' S).ncard *
          ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V}).ncard) := by
        rw [mul_left_comm, mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcount)
    _ ≤ (m + 1) * T₀ ^ (m - d) * (y * ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V}).ncard) := by
        rw [mul_left_comm]
        exact Nat.mul_le_mul_right _ hV

end TauCeti
