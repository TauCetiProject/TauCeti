/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Quotient.Defs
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
* `TauCeti.finite_and_nonempty_sub_inter`: for a nonempty finite `S`, the set `(S - S) ∩ V` is
  finite and contains `0`.
-/

public section

open Set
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

/-- If `S ⊆ ℤ^ι` is nonempty and finite, the set `(S - S) ∩ V` of differences of elements of `S`
lying in a submodule `V ⊆ K^ι` is finite and contains `0`. -/
theorem finite_and_nonempty_sub_inter {S : Set (ι → ℤ)} (hS : 0 < S.ncard)
    (V : Submodule K (ι → K)) :
    ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V}).Finite ∧
      ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V}).Nonempty := by
  have hfin : S.Finite := finite_of_ncard_pos hS
  obtain ⟨s, hs⟩ := (ncard_pos hfin).mp hS
  exact ⟨(hfin.sub hfin).inter_of_left _, 0, ⟨s, hs, s, hs, sub_self s⟩, by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, Int.cast_zero]
    exact V.zero_mem⟩

end TauCeti
