/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic

/-!
# Reversing a list-indexed product of cyclic groups

For a list `l : List ℕ`, the product `∏ᵢ ZMod lᵢ` of the cyclic rings over the positions of `l`
is written `(i : Fin l.length) → ZMod l[i]`, as in `TauCeti.AddCommGroup.invariantFactors`.
Listing the factors in the opposite order gives an isomorphic ring: position `j` of the reversed
list `l.reverse` is position `l.length - 1 - j` of `l`.

## Main definitions

* `TauCeti.ZMod.piReverseRingEquiv l`: the ring isomorphism between the products over `l` and
  over `l.reverse` that reindexes the factors.

## Main results

* `TauCeti.ZMod.val_piReverseRingEquiv_apply`: the coordinate `j` of the image of `x` has the
  canonical representative of the coordinate `l.length - 1 - j` of `x`.
-/

public section

namespace TauCeti

namespace ZMod

variable (l : List ℕ)

/-- The ring isomorphism `∏ ZMod lᵢ ≃+* ∏ ZMod (l.reverse)ⱼ` between the products of the cyclic
rings over the positions of a list `l` and over the positions of its reverse: coordinate `j` of
the image is coordinate `l.length - 1 - j` of the argument. -/
def piReverseRingEquiv :
    ((i : Fin l.length) → _root_.ZMod l[i]) ≃+*
      ((j : Fin l.reverse.length) → _root_.ZMod l.reverse[j]) :=
  let σ : Fin l.reverse.length ≃ Fin l.length := (finCongr List.length_reverse).trans Fin.revPerm
  have hσ (j : Fin l.reverse.length) : l.reverse[j] = l[σ j] := by
    have hj : (j : ℕ) < l.length := by simpa using j.isLt
    simp only [List.getElem_reverse, σ, Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply,
      Fin.getElem_fin, Fin.val_rev, Fin.val_cast]
    congr 1
    omega
  (RingEquiv.piCongrLeft (fun i ↦ _root_.ZMod l[i]) σ).symm.trans
    (RingEquiv.piCongrRight fun j ↦ (_root_.ZMod.ringEquivCongr (hσ j)).symm)

variable {l}

/-- Coordinate `j` of the image of `x` under `TauCeti.ZMod.piReverseRingEquiv` has the canonical
representative of coordinate `l.length - 1 - j` of `x`. -/
@[simp]
theorem val_piReverseRingEquiv_apply (x : (i : Fin l.length) → _root_.ZMod l[i])
    (j : Fin l.reverse.length) :
    (piReverseRingEquiv l x j).val = (x (Fin.rev (j.cast List.length_reverse))).val := by
  simp only [piReverseRingEquiv, RingEquiv.trans_apply, RingEquiv.piCongrRight_apply,
    RingEquiv.piCongrLeft, RingEquiv.symm_symm, RingEquiv.piCongrLeft'_apply,
    _root_.ZMod.ringEquivCongr_symm, Equiv.symm_symm]
  exact _root_.ZMod.ringEquivCongr_val _ _

end ZMod

end TauCeti
