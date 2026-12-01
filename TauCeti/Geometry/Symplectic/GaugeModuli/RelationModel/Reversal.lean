/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Basic
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.Reversal
import TauCeti.Topology.Homeomorph.Quotient

/-!
# Orientation reversal of the twisted `SU(r)` representation model

The reversal `TauCeti.reverseSwap : (A_j, B_j)_j ↦ (B_(g+1-j), A_(g+1-j))_j` inverts the ordered
commutator product, so it exchanges the twisted relation sets `relationSet r ζ g` and
`relationSet r ζ⁻¹ g` (`TauCeti.reverseSwap_mem_relationSet_inv_iff`). Being continuous, involutive
and equivariant for simultaneous conjugation, it gives a conjugation-equivariant homeomorphism
`relationSet r ζ g ≃ₜ relationSet r ζ⁻¹ g` and a homeomorphism of the representation models
`relationModuli r ζ g ≃ₜ relationModuli r ζ⁻¹ g`, for every `ζ : ℂ`.

Reversing the orientation of a closed surface replaces the degree `d` by `-d`, hence
`ζ = exp(2πi d/r)` by `ζ⁻¹`; these homeomorphisms compare the representation models of a surface
and of the same surface with the opposite orientation, which the sign conventions for holonomy
around the removed disc distinguish (Wehrheim–Woodward, *Floer field theory for coprime rank and
degree*, Remark 3.3.7). Since `ζ⁻¹` is a primitive `r`-th root of unity whenever `ζ` is, both sides
are coprime models together.

## Main definitions

* `TauCeti.GaugeModuli.relationSetReverse`: the homeomorphism
  `relationSet r ζ g ≃ₜ relationSet r ζ⁻¹ g` induced by `reverseSwap`.
* `TauCeti.GaugeModuli.relationModuliReverse`: the induced homeomorphism
  `relationModuli r ζ g ≃ₜ relationModuli r ζ⁻¹ g`.

## Main results

* `TauCeti.GaugeModuli.continuous_reverseSwap`: `reverseSwap` is continuous.
* `TauCeti.GaugeModuli.relationSetReverse_conjAct_smul`: `relationSetReverse` is equivariant for
  simultaneous `SU(r)`-conjugation.
* `TauCeti.GaugeModuli.relationModuliReverse_mk`: `relationModuliReverse` sends the class of a
  tuple to the class of its reversal.

## References

* Katrin Wehrheim and Chris T. Woodward, *Floer field theory for coprime rank and degree*,
  arXiv:1601.04924, Remark 3.3.7.
-/

public section

open Matrix

namespace TauCeti

namespace GaugeModuli

/-- The reversal `(A_j, B_j)_j ↦ (B_(g+1-j), A_(g+1-j))_j` is continuous. -/
@[fun_prop]
theorem continuous_reverseSwap (r g : ℕ) :
    Continuous (reverseSwap : (Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ ×
      Matrix.specialUnitaryGroup (Fin r) ℂ) → _) :=
  continuous_pi fun j =>
    (continuous_swap.comp (continuous_apply j.rev)).congr fun x => (reverseSwap_apply x j).symm

/-- **Orientation reversal of the twisted relation set.** The reversal
`(A_j, B_j)_j ↦ (B_(g+1-j), A_(g+1-j))_j` is a homeomorphism from `relationSet r ζ g` onto
`relationSet r ζ⁻¹ g`, for every `ζ : ℂ`. Its inverse is again the reversal. -/
def relationSetReverse (r : ℕ) (ζ : ℂ) (g : ℕ) : relationSet r ζ g ≃ₜ relationSet r ζ⁻¹ g where
  toFun x := ⟨reverseSwap x.val, reverseSwap_mem_relationSet x.property⟩
  invFun y := ⟨reverseSwap y.val, reverseSwap_mem_relationSet_iff.2 y.property⟩
  left_inv x := Subtype.ext (reverseSwap_reverseSwap x.val)
  right_inv y := Subtype.ext (reverseSwap_reverseSwap y.val)
  continuous_toFun := ((continuous_reverseSwap r g).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_reverseSwap r g).comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_relationSetReverse_apply {r : ℕ} {ζ : ℂ} {g : ℕ} (x : relationSet r ζ g) :
    (relationSetReverse r ζ g x : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ ×
      Matrix.specialUnitaryGroup (Fin r) ℂ) = reverseSwap x.val :=
  (rfl)

@[simp]
theorem coe_relationSetReverse_symm_apply {r : ℕ} {ζ : ℂ} {g : ℕ} (y : relationSet r ζ⁻¹ g) :
    ((relationSetReverse r ζ g).symm y : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ ×
      Matrix.specialUnitaryGroup (Fin r) ℂ) = reverseSwap y.val :=
  (rfl)

/-- The orientation reversal of the twisted relation set is equivariant for simultaneous
`SU(r)`-conjugation. -/
@[simp]
theorem relationSetReverse_conjAct_smul {r : ℕ} {ζ : ℂ} {g : ℕ}
    (u : ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ)) (x : relationSet r ζ g) :
    relationSetReverse r ζ g (u • x) = u • relationSetReverse r ζ g x :=
  Subtype.ext (reverseSwap_conjAct_smul u x.val)

/-- The inverse of the orientation reversal of the twisted relation set is equivariant for
simultaneous `SU(r)`-conjugation. -/
@[simp]
theorem relationSetReverse_symm_conjAct_smul {r : ℕ} {ζ : ℂ} {g : ℕ}
    (u : ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ)) (y : relationSet r ζ⁻¹ g) :
    (relationSetReverse r ζ g).symm (u • y) = u • (relationSetReverse r ζ g).symm y :=
  Subtype.ext (reverseSwap_conjAct_smul u y.val)

/-- **Orientation reversal of the representation model.** The reversal
`(A_j, B_j)_j ↦ (B_(g+1-j), A_(g+1-j))_j` descends to a homeomorphism from `relationModuli r ζ g`
onto `relationModuli r ζ⁻¹ g`, for every `ζ : ℂ`. -/
noncomputable def relationModuliReverse (r : ℕ) (ζ : ℂ) (g : ℕ) :
    relationModuli r ζ g ≃ₜ relationModuli r ζ⁻¹ g :=
  Homeomorph.Quotient.congr (relationSetReverse r ζ g) fun x₁ x₂ => by
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact exists_congr fun u => by
      rw [← relationSetReverse_conjAct_smul, (relationSetReverse r ζ g).injective.eq_iff]

/-- `relationModuliReverse` sends the class of a tuple to the class of its reversal. -/
@[simp]
theorem relationModuliReverse_mk {r : ℕ} {ζ : ℂ} {g : ℕ} (x : relationSet r ζ g) :
    relationModuliReverse r ζ g (Quotient.mk _ x) = Quotient.mk _ (relationSetReverse r ζ g x) :=
  Homeomorph.Quotient.congr_mk _ _ x

/-- The inverse of `relationModuliReverse` sends the class of a tuple to the class of its
reversal. -/
@[simp]
theorem relationModuliReverse_symm_mk {r : ℕ} {ζ : ℂ} {g : ℕ} (y : relationSet r ζ⁻¹ g) :
    (relationModuliReverse r ζ g).symm (Quotient.mk _ y) =
      Quotient.mk _ ((relationSetReverse r ζ g).symm y) := by
  rw [Homeomorph.symm_apply_eq, relationModuliReverse_mk, Homeomorph.apply_symm_apply]

end GaugeModuli

end TauCeti
