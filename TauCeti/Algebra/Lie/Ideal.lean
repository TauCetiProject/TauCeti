/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Basic
import TauCeti.Algebra.Lie.Basic

/-!
# Lie ideals as Lie subalgebras, and their centralizers

The centralizer of an ideal `J` of a Lie algebra `L` is again an ideal, the kernel
`LieModule.ker R L J` of the action of `L` on `J`. If `L = I ⊕ J` is a direct sum of two ideals and
`J` has trivial centre, then the centralizer of `J` is `I`. In particular the centralizer of an
ideal of a semisimple Lie algebra is its complement, which for a simple ideal is the sum of the
other simple ideals.

## Main results

* `LieIdeal.toLieSubalgebra_injective`: distinct ideals are distinct as Lie subalgebras.
* `LieIdeal.toLieSubalgebra_iSup`: the supremum of a family of ideals is also their supremum as Lie
  subalgebras.
* `LieIdeal.mem_ker_iff`: `LieModule.ker R L J` is the centralizer of `J`.
* `LieIdeal.ker_eq_of_isCompl`: the centralizer of a complemented ideal with trivial centre is its
  complement.
* `LieIdeal.center_eq_bot_of_isCompl`: a complemented ideal of a Lie algebra with trivial centre has
  trivial centre.
* `LieAlgebra.IsSemisimple.ker_eq_compl`: in a semisimple Lie algebra it is the complement.
* `LieAlgebra.IsSemisimple.compl_eq_iSup_ne`: the complement of a simple ideal of a semisimple
  Lie algebra is the supremum of the other simple ideals.
-/

public section

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

namespace LieIdeal

variable (R L) in
/-- Distinct Lie ideals are distinct as Lie subalgebras. -/
theorem toLieSubalgebra_injective :
    Function.Injective (fun I : LieIdeal R L ↦ (I : LieSubalgebra R L)) := by
  intro I J h
  rwa [← LieSubalgebra.toSubmodule_inj, toLieSubalgebra_toSubmodule, toLieSubalgebra_toSubmodule,
    LieSubmodule.toSubmodule_inj] at h

/-- Two Lie ideals are equal as Lie subalgebras exactly when they are equal. -/
@[simp]
theorem toLieSubalgebra_inj {I J : LieIdeal R L} :
    (I : LieSubalgebra R L) = (J : LieSubalgebra R L) ↔ I = J :=
  (toLieSubalgebra_injective R L).eq_iff

/-- A Lie ideal is zero as a Lie subalgebra exactly when it is zero. -/
@[simp]
theorem toLieSubalgebra_eq_bot_iff {I : LieIdeal R L} : (I : LieSubalgebra R L) = ⊥ ↔ I = ⊥ := by
  rw [← LieSubalgebra.toSubmodule_inj, toLieSubalgebra_toSubmodule, LieSubalgebra.bot_toSubmodule,
    LieSubmodule.toSubmodule_eq_bot]

/-- The supremum of a family of Lie ideals, as a Lie subalgebra, is the supremum of the family of
Lie subalgebras. -/
@[simp]
theorem toLieSubalgebra_iSup {ι : Sort*} (I : ι → LieIdeal R L) :
    ((⨆ i, I i : LieIdeal R L) : LieSubalgebra R L) = ⨆ i, (I i : LieSubalgebra R L) := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun i _ hx ↦ le_iSup I i hx)
  rw [mem_toLieSubalgebra, ← LieSubmodule.mem_toSubmodule, LieSubmodule.iSup_toSubmodule] at hx
  have hle : ⨆ i, (I i).toSubmodule ≤ (⨆ i, (I i : LieSubalgebra R L)).toSubmodule :=
    iSup_le fun i ↦ le_iSup (fun i ↦ (I i : LieSubalgebra R L)) i
  exact hle hx

/-- The kernel of the action of `L` on an ideal `J` is the centralizer of `J`. -/
theorem mem_ker_iff {J : LieIdeal R L} {x : L} :
    x ∈ LieModule.ker R L J ↔ ∀ y ∈ J, ⁅x, y⁆ = 0 := by
  simp [LieModule.mem_ker, Subtype.ext_iff]

/-- Disjoint ideals centralize each other. -/
theorem le_ker_of_disjoint {I J : LieIdeal R L} (h : Disjoint I J) : I ≤ LieModule.ker R L J :=
  fun _ hx ↦ mem_ker_iff.mpr fun _ hy ↦ lie_eq_zero_of_disjoint h hx hy

/-- If a Lie algebra is the direct sum of two ideals `I` and `J`, and `J` has trivial centre, then
`I` is the centralizer of `J`. -/
theorem ker_eq_of_isCompl {I J : LieIdeal R L} (h : IsCompl I J)
    (hJ : LieAlgebra.center R J = ⊥) : LieModule.ker R L J = I := by
  refine le_antisymm (fun x hx ↦ ?_) (le_ker_of_disjoint h.disjoint)
  obtain ⟨a, ha, b, hb, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp
    (h.sup_eq_top ▸ LieSubmodule.mem_top x : x ∈ I ⊔ J)
  -- The component `b` in `J` centralizes `J`, so it is central in `J`.
  have hbJ : b ∈ LieModule.ker R L J := by
    simpa using sub_mem hx (le_ker_of_disjoint h.disjoint ha)
  have hb0 : (⟨b, hb⟩ : J) ∈ LieAlgebra.center R J := by
    rw [LieModule.mem_maxTrivSubmodule]
    refine fun d ↦ Subtype.ext ?_
    rw [LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket, ← lie_skew,
      mem_ker_iff.mp hbJ d d.property, neg_zero, ZeroMemClass.coe_zero]
  rw [hJ, LieSubmodule.mem_bot] at hb0
  have hb0' : b = 0 := congrArg Subtype.val hb0
  rwa [hb0', add_zero]

/-- A direct summand of a Lie algebra with trivial centre has trivial centre. -/
theorem center_eq_bot_of_isCompl {I J : LieIdeal R L} (h : IsCompl I J)
    (hcenter : LieAlgebra.center R L = ⊥) : LieAlgebra.center R J = ⊥ := by
  refine (LieSubmodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext ?_
  have hx0 : (x : L) ∈ LieAlgebra.center R L := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro z
    obtain ⟨c, hc, d, hd, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp
      (h.sup_eq_top ▸ LieSubmodule.mem_top z : z ∈ I ⊔ J)
    rw [add_lie, lie_eq_zero_of_disjoint h.disjoint hc x.property, zero_add]
    simpa using congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule R J J x).mp hx ⟨d, hd⟩)
  rwa [hcenter, LieSubmodule.mem_bot] at hx0

end LieIdeal

namespace LieAlgebra.IsSemisimple

variable [IsSemisimple R L]

/-- The centralizer of an ideal of a semisimple Lie algebra is its complement. -/
@[simp]
theorem ker_eq_compl (I : LieIdeal R L) : LieModule.ker R L I = Iᶜ :=
  LieIdeal.ker_eq_of_isCompl isCompl_compl.symm
    (LieIdeal.center_eq_bot_of_isCompl isCompl_compl.symm (center_eq_bot R L))

/-- The complement of a simple ideal of a semisimple Lie algebra is the supremum of the other simple
ideals. -/
theorem compl_eq_iSup_ne (I : {I : LieIdeal R L // IsAtom I}) :
    (I : LieIdeal R L)ᶜ =
      ⨆ J : {J : {J : LieIdeal R L // IsAtom J} // J ≠ I}, (J.val : LieIdeal R L) := by
  refine le_antisymm (codisjoint_iff_compl_le_right.mp ?_) (iSup_le fun J ↦ ?_)
  · rw [codisjoint_iff, eq_top_iff, ← sSup_atoms_eq_top (R := R) (L := L)]
    refine sSup_le fun J hJ ↦ ?_
    by_cases h : J = I
    · exact h ▸ le_sup_left
    · exact le_sup_of_le_right <|
        le_iSup (fun J : {J : {J : LieIdeal R L // IsAtom J} // J ≠ I} ↦ (J.val : LieIdeal R L))
          ⟨⟨J, hJ⟩, fun hJI ↦ h (congrArg Subtype.val hJI)⟩
  · exact le_compl_iff_disjoint_right.mpr
      (J.val.property.disjoint_of_ne I.property (Subtype.coe_ne_coe.mpr J.property))

end LieAlgebra.IsSemisimple
