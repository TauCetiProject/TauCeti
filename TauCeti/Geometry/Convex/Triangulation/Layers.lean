/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Fin.Compression
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Restricting staircase layers to an ordered face

In a subdivision through a box point, heights are assigned using a single ordering of all
vertices. A simplex between consecutive layers has weights of the form `a l + z`, with
`z` a natural tuple vanishing at a distinguished coordinate. On each layer the offsets
form a staircase, meaning that the prefix sums of one exceed those of the other by zero
or one, in one of the two orders.

To compute the index one needs this description in the induced ordering of a single face.
`TauCeti.exists_biUnion_image_sum_smul_of_layers` gives the integer offsets in these local
coordinates, preserving the staircase comparisons, the total weights and the set of points.
Only the weights need to vanish outside the face. The translations themselves may be nonzero
there, since they cancel in comparisons on one layer.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, arXiv:1405.1687v3, Lemmas 4.15 and 4.16 (the two layers of a Cayley polytope).
-/

public section

namespace TauCeti

open Finset

variable {m n : ℕ} {𝕜 : Type*} [AddCommGroupWithOne 𝕜] [CharZero 𝕜]

private theorem prefixSum_intCast_comp_eq_or_eq_add_one (e : Fin m ↪o Fin n)
    {a : Fin n → 𝕜} {z w : Fin n → ℕ}
    (hz : ∀ i ∉ Set.range e, a i + z i = 0) (hw : ∀ i ∉ Set.range e, a i + w i = 0)
    (h : ∀ k, prefixSum k w = prefixSum k z ∨ prefixSum k w = prefixSum k z + 1) (k : ℕ) :
    prefixSum k (fun i ↦ (w (e i) : ℤ)) = prefixSum k (fun i ↦ (z (e i) : ℤ)) ∨
    prefixSum k (fun i ↦ (w (e i) : ℤ)) = prefixSum k (fun i ↦ (z (e i) : ℤ)) + 1 := by
  have heq : Set.EqOn (fun i ↦ (w i : ℤ)) (fun i ↦ (z i : ℤ)) (Set.range e)ᶜ := by
    intro i hi
    have hi' : w i = z i := Nat.cast_injective (R := 𝕜)
      (add_left_cancel ((hw i hi).trans (hz i hi).symm))
    simp [hi']
  have hd (j : ℕ) : prefixSum j (fun i ↦ (w i : ℤ)) -
      prefixSum j (fun i ↦ (z i : ℤ)) ∈ ({0, 1} : Set ℤ) := by
    have cast (u : Fin n → ℕ) : (↑(prefixSum j u) : ℤ) = prefixSum j (fun i ↦ (u i : ℤ)) :=
      map_prefixSum (Nat.castAddMonoidHom ℤ) j u
    rw [← cast, ← cast, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hj := h j
    omega
  have hk := prefixSum_comp_orderEmbedding_sub_mem e heq hd k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Function.comp_def] at hk
  omega

private theorem finite_layer_offsets (a : Fin n → 𝕜) (S : Finset (Fin n → 𝕜)) (q : Fin n) :
    {z : Fin n → ℕ | z q = 0 ∧ a + Nat.cast ∘ z ∈ S}.Finite := by
  have hinj : Function.Injective (fun z : Fin n → ℕ ↦ a + Nat.cast ∘ z) := by
    intro z w h
    exact funext fun i ↦ Nat.cast_injective (R := 𝕜) (congrFun (add_left_cancel h) i)
  exact (S.finite_toSet.preimage hinj.injOn).subset fun _ h ↦ h.2

variable {E κ : Type*} [AddCommMonoid E] [SMulWithZero 𝕜 E] [DecidableEq E]

/-- Restrict layers of staircase points to the ordered face enumerated by `e`. If the weights
in `S` are supported on the face, their combinations of the vertices `v` are exactly the union
of the indicated layers in face coordinates. Each local offset vanishes at `p`, and the local
weights retain their common sum `t`. The layers may be empty. -/
theorem exists_biUnion_image_sum_smul_of_layers (e : Fin m ↪o Fin n) (p : Fin m)
    (v : Fin n → E) {S : Finset (Fin n → 𝕜)} {D : Finset κ} {a : κ → Fin n → 𝕜} {t : 𝕜}
    (hs : ∀ x ∈ S, ∀ i ∉ Set.range e, x i = 0) (ht : ∀ x ∈ S, ∑ i, x i = t)
    (hl : ∀ x ∈ S, ∃ l ∈ D, ∃ z : Fin n → ℕ, z (e p) = 0 ∧ x = a l + Nat.cast ∘ z)
    (hc : ∀ l ∈ D, ∀ z w : Fin n → ℕ, z (e p) = 0 → w (e p) = 0 →
      a l + Nat.cast ∘ z ∈ S → a l + Nat.cast ∘ w ∈ S →
      (∀ k, prefixSum k w = prefixSum k z ∨ prefixSum k w = prefixSum k z + 1) ∨
        ∀ k, prefixSum k z = prefixSum k w ∨ prefixSum k z = prefixSum k w + 1) :
    ∃ Z : κ → Finset (Fin m → ℤ),
      (S.image fun x ↦ ∑ i, x i • v i) =
        D.biUnion (fun l ↦ (Z l).image fun z ↦ ∑ i, (a l (e i) + z i) • v (e i)) ∧
      ∀ l ∈ D, (∀ z ∈ Z l, z p = 0) ∧ (∀ z ∈ Z l, ∑ i, (a l (e i) + z i) = t) ∧
        ∀ z ∈ Z l, ∀ w ∈ Z l,
          (∀ k, prefixSum k w = prefixSum k z ∨ prefixSum k w = prefixSum k z + 1) ∨
            ∀ k, prefixSum k z = prefixSum k w ∨ prefixSum k z = prefixSum k w + 1 := by
  let Z (l : κ) := (finite_layer_offsets (a l) S (e p)).toFinset.image
    fun z i ↦ (z (e i) : ℤ)
  have mem {l : κ} {u : Fin m → ℤ} : u ∈ Z l ↔
      ∃ z : Fin n → ℕ, (z (e p) = 0 ∧ a l + Nat.cast ∘ z ∈ S) ∧
        (fun i ↦ (z (e i) : ℤ)) = u := by
    simp only [Z, mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have point {l : κ} {z : Fin n → ℕ} (hz : a l + Nat.cast ∘ z ∈ S) :
      ∑ i, (a l (e i) + ((z (e i) : ℤ) : 𝕜)) • v (e i) =
        ∑ i, (a l i + z i) • v i := by
    refine Fintype.sum_of_injective e e.injective _ _ (fun j hj ↦ ?_) (fun i ↦ ?_)
    · exact (congrArg (· • v j) (hs _ hz j hj)).trans (zero_smul _ _)
    · simp
  refine ⟨Z, ?_, fun l hl ↦ ⟨?_, ?_, ?_⟩⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨l, hl, z, hz, rfl⟩ := hl x hx
      exact mem_biUnion.mpr ⟨l, hl, mem_image.mpr ⟨_, mem.mpr ⟨z, ⟨hz, hx⟩, rfl⟩, point hx⟩⟩
    · intro hy
      obtain ⟨l, _, hy⟩ := mem_biUnion.mp hy
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
      obtain ⟨z, ⟨_, hz⟩, rfl⟩ := mem.mp hu
      exact mem_image.mpr ⟨_, hz, (point hz).symm⟩
  · intro u hu
    obtain ⟨z, ⟨hz, _⟩, rfl⟩ := mem.mp hu
    simp [hz]
  · intro u hu
    obtain ⟨z, ⟨_, hz⟩, rfl⟩ := mem.mp hu
    exact (Fintype.sum_of_injective e e.injective _ _ (hs _ hz) (fun i ↦ by simp)).trans (ht _ hz)
  · intro u hu w hw
    obtain ⟨z, ⟨hz, hzs⟩, rfl⟩ := mem.mp hu
    obtain ⟨y, ⟨hy, hys⟩, rfl⟩ := mem.mp hw
    exact (hc l hl z y hz hy hzs hys).imp
      (prefixSum_intCast_comp_eq_or_eq_add_one e (a := a l) (hs _ hzs) (hs _ hys))
      (prefixSum_intCast_comp_eq_or_eq_add_one e (a := a l) (hs _ hys) (hs _ hzs))

end TauCeti
