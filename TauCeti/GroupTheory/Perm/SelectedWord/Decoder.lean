/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import TauCeti.GroupTheory.Perm.SelectedWord.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import TauCeti.Algebra.Module.ZMod.Exponent

/-!
# Decoders, and tables of permutations compiled through them

A *decoder* reads an address out of a scratch register whose initial state is unknown. For a set `A`
of addresses, a scratch set `S` and coefficients `R`, an `(m, r)`-decoder has `r` rounds. In the
round `i` an address `a` moves the scratch by a permutation `move i a`, which is a word of `m`
selected families, and a *mask*, a vector `mask i s : A → R`, is read off the new state. The
defining property is that the masks of the `r` rounds add up to the unit vector at `a`, whatever the
initial state `s` is.

Let `φ` be a homomorphism from the additive monoid `A → R` to the permutations of `X`. Moving the
scratch, applying `φ (mask i s)` to the data and moving the scratch back is a word of `2 m + 1` gate
families. The `r` rounds together apply `φ` of the unit vector at `a` and restore the scratch. So
the table `a ↦ φ (Pi.single a 1)` is a word of length `r (2 m + 1)`, and a table whose entries lie
in a product `G₀ G₁ ⋯` of `L` commutative subgroups of exponent dividing `n` is a word of length
`L r (2 m + 1)`, through a decoder with coefficients in `ZMod n`.

## Main definitions

* `TauCeti.Decoder`: `(m, r)`-decoders for the addresses `A` on the scratch set `S`, with
  coefficients in `R`.
* `TauCeti.Decoder.mapCoeffs`: change of coefficients.
* `TauCeti.Decoder.ofEquivProd`: a decoder on `S` is one on every set in bijection with some
  `S × T`.

## Main results

* `TauCeti.Decoder.prodCongrRight_monoidHom_single_mem_gateFamilies_pow`: the table
  `a ↦ φ (Pi.single a 1)` is a word of length `r (2 m + 1)`.
* `TauCeti.Decoder.prodCongrRight_mem_gateFamilies_pow_of_forall_mem_prod`: a table with entries
  in a product of `L` commutative subgroups of exponent dividing `n` is a word of length
  `L r (2 m + 1)`.
-/

public section

open Equiv Set
open scoped Pointwise

namespace TauCeti

variable {R R' A S S' T X : Type*} [DecidableEq A] {m r : ℕ}

/-- An `(m, r)`-*decoder* for the addresses `A` on the scratch set `S`, with coefficients in `R`:
`r` families of permutations of `S`, each a word of `m` selected families, and `r` maps `S → A → R`,
such that for every address `a` and every state `s` the vectors read off the moved states
`move i a s` add up to the unit vector at `a`. -/
@[ext]
structure Decoder (R A S : Type*) [AddCommMonoid R] [One R] [DecidableEq A] (m r : ℕ) where
  /-- The vector read off a state of the scratch in the round `i`. -/
  mask (i : Fin r) (s : S) : A → R
  /-- The permutation of the scratch that the address `a` applies in the round `i`. -/
  move (i : Fin r) (a : A) : Perm S
  /-- The moves of each round are a word of `m` selected families. -/
  move_mem (i : Fin r) : move i ∈ selectedFamilies A (Perm S) ^ m
  /-- The vectors read in the `r` rounds add up to the unit vector at the address. -/
  sum_mask_move (a : A) (s : S) : ∑ i, mask i (move i a s) = Pi.single a 1

namespace Decoder

section AddCommMonoid

variable [AddCommMonoid R] [One R] [AddCommMonoid R'] [One R']

/-- Change of coefficients of a decoder along an additive homomorphism that preserves `1`. -/
def mapCoeffs (D : Decoder R A S m r) (f : R →+ R') (hf : f 1 = 1) : Decoder R' A S m r where
  mask i s := f ∘ D.mask i s
  move := D.move
  move_mem := D.move_mem
  sum_mask_move a s := by
    ext b
    simpa [Finset.sum_apply, Pi.single_apply, apply_ite f, hf] using
      congr(f ($(D.sum_mask_move a s) b))

@[simp]
theorem mapCoeffs_mask (D : Decoder R A S m r) (f : R →+ R') (hf : f 1 = 1) (i : Fin r) (s : S) :
    (D.mapCoeffs f hf).mask i s = f ∘ D.mask i s := (rfl)

@[simp]
theorem mapCoeffs_move (D : Decoder R A S m r) (f : R →+ R') (hf : f 1 = 1) :
    (D.mapCoeffs f hf).move = D.move := (rfl)

/-- A decoder on `S` gives one on every set `S'` in bijection with a product `S × T`: the moves and
the masks do not use the second factor. -/
def ofEquivProd (D : Decoder R A S m r) (e : S' ≃ S × T) : Decoder R A S' m r where
  mask i s := D.mask i (e s).1
  move i a := e.symm.permCongr ((D.move i a).prodCongr (Equiv.refl T))
  move_mem i := by
    convert comp_mem_selectedFamilies_pow
      (e.symm.permCongrHom.toMonoidHom.comp (Perm.prodCongrReflHom S T)) (D.move_mem i) using 1
    ext a s
    simp
  sum_mask_move a s := by simpa using D.sum_mask_move a (e s).1

@[simp]
theorem ofEquivProd_mask (D : Decoder R A S m r) (e : S' ≃ S × T) (i : Fin r) (s : S') :
    (D.ofEquivProd e).mask i s = D.mask i (e s).1 := (rfl)

@[simp]
theorem ofEquivProd_move (D : Decoder R A S m r) (e : S' ≃ S × T) (i : Fin r) (a : A) :
    (D.ofEquivProd e).move i a = e.symm.permCongr ((D.move i a).prodCongr (Equiv.refl T)) := (rfl)

/-- In a round of a decoder, moving the scratch, applying `φ` of the mask to the data and moving the
scratch back is a word of `2 m + 1` gate families. -/
private theorem round_mem_gateFamilies_pow (D : Decoder R A S m r)
    (φ : Multiplicative (A → R) →* Perm X) (i : Fin r) :
    (fun a => prodCongrRight fun s => φ (.ofAdd (D.mask i (D.move i a s)))) ∈
      gateFamilies A {q | ∀ s, q s ∈ Set.range φ} ^ (2 * m + 1) := by
  have hmove := prodCongr_refl_mem_gateFamilies_pow (X := X) (Q := {q | ∀ s, q s ∈ Set.range φ})
    (D.move_mem i)
  have hinv := prodCongr_refl_mem_gateFamilies_pow (X := X) (Q := {q | ∀ s, q s ∈ Set.range φ})
    (inv_mem_selectedFamilies_pow.2 (D.move_mem i))
  have hctl := const_prodCongrRight_mem_gateFamilies (A := A)
    (show (fun s => φ (.ofAdd (D.mask i s))) ∈ {q | ∀ s, q s ∈ Set.range φ} from
      fun s => mem_range_self _)
  rw [show 2 * m + 1 = m + 1 + m by omega, pow_add, pow_add, pow_one]
  convert Set.mul_mem_mul (Set.mul_mem_mul hinv hctl) hmove using 1
  ext a x <;> simp

/-- **Compilation through a decoder.** Let `φ` be a homomorphism from the additive monoid `A → R` to
the permutations of `X`. Through an `(m, r)`-decoder on `S`, the table that applies `φ` of the unit
vector at the address to `X`, and restores the state of the scratch `S` whatever it is, is a word of
length `r (2 m + 1)`. Its controlled permutations apply to `X` only values of `φ`. -/
theorem prodCongrRight_monoidHom_single_mem_gateFamilies_pow (D : Decoder R A S m r)
    (φ : Multiplicative (A → R) →* Perm X) :
    (fun a => prodCongrRight fun _ : S => φ (.ofAdd (Pi.single a 1))) ∈
      gateFamilies A {q | ∀ s, q s ∈ Set.range φ} ^ (r * (2 * m + 1)) := by
  convert prodCongrRight_list_prod_mem_gateFamilies_pow (D.round_mem_gateFamilies_pow φ) using 4
    with a s
  rw [← D.sum_mask_move a s, ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn,
    Function.comp_def]

end AddCommMonoid

/-- **Tables with entries in a product of commutative subgroups of exponent `n`.** Let `G₀, G₁, …`
be `L` commutative subgroups of the permutations of `X` in which `g ^ n = 1`, and let every entry
`π a` of a table lie in the product `G₀ G₁ ⋯`. Through an `(m, r)`-decoder on `S` with coefficients
in `ZMod n`, the table that applies `π a` to `X` and restores the scratch is a word of length
`L r (2 m + 1)`. Each of its controlled permutations takes its values in one of the subgroups. -/
theorem prodCongrRight_mem_gateFamilies_pow_of_forall_mem_prod [Finite A] {n L : ℕ}
    (D : Decoder (ZMod n) A S m r) (G : Fin L → Subgroup (Perm X)) [∀ j, IsMulCommutative (G j)]
    (hG : ∀ j, ∀ g ∈ G j, g ^ n = 1) {π : A → Perm X}
    (hπ : ∀ a, π a ∈ (List.ofFn fun j => (G j : Set (Perm X))).prod) :
    (fun a => prodCongrRight fun _ : S => π a) ∈
      gateFamilies A {q | ∃ j, ∀ s, q s ∈ G j} ^ (L * (r * (2 * m + 1))) := by
  simp only [Set.mem_prod_list_ofFn] at hπ
  choose g hg using hπ
  choose φ hφ hφg using fun j =>
    (G j).exists_monoidHom_ofAdd_single (hG j) (g := fun a => (g a j : Perm X))
      fun a => (g a j).property
  have hword (j : Fin L) : (fun a => prodCongrRight fun _ : S => (g a j : Perm X)) ∈
      gateFamilies A {q | ∃ j, ∀ s, q s ∈ G j} ^ (r * (2 * m + 1)) := by
    have hsub : {q : S → Perm X | ∀ s, q s ∈ Set.range (φ j)} ⊆ {q | ∃ j, ∀ s, q s ∈ G j} :=
      fun q hq => ⟨j, fun s => hφ j (hq s)⟩
    simpa only [hφg] using
      pow_subset_pow_left (gateFamilies_mono hsub)
        (D.prodCongrRight_monoidHom_single_mem_gateFamilies_pow (φ j))
  simpa only [hg] using prodCongrRight_list_prod_mem_gateFamilies_pow hword

end Decoder

end TauCeti
