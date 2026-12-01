/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.ConjClasses
public import TauCeti.GroupTheory.SurfaceGroup.Basic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.CSA
import TauCeti.GroupTheory.FreeGroup.CSA
import TauCeti.GroupTheory.SurfaceGroup.Boundary

/-!
# The algebraic pure mapping class group of a surface group

For the orientable surface group `S⁺(g, m)` and its peripheral elements, the subgroup
`TauCeti.autFixingConjClasses` of automorphisms fixing the conjugacy class of every peripheral
element is the algebraic pure mapping class group
`TauCeti.SurfaceGroup.Orientable.pureMappingClassAut g m`: the automorphisms sending each
peripheral element `pⱼ` to a conjugate of `pⱼ`. It contains every inner automorphism, and for a
closed surface it is the whole automorphism group. The based action of the pure mapping class
group of a punctured surface on its fundamental group lands in this subgroup, under the standard
presentation of the fundamental group [Farb–Margalit, §8.2].

Unless the surface is the disc, no peripheral element is conjugate to its inverse: the group
`S⁺(g, m)` is free for `m ≥ 1`, free groups are commutative-transitive and torsion-free, and the
peripheral elements are nontrivial. Hence no element of the pure group sends `pⱼ` to a conjugate of
`pⱼ⁻¹`.

## Main definitions

* `TauCeti.SurfaceGroup.Orientable.pureMappingClassAut`: the algebraic pure mapping class group
  of `S⁺(g, m)`.
* `TauCeti.SurfaceGroup.Orientable.annulusInversion`: the inversion automorphism of the annulus
  group `S⁺(0, 2) ≅ ℤ`.
* `TauCeti.SurfaceGroup.Orientable.handleTransvectionAut`: the Dehn/handle transvection
  automorphism of `S⁺(g, 0)` sending `a₀ ↦ b₀ ^ m * a₀` and fixing all other standard generators.

## Main results

* `TauCeti.SurfaceGroup.Orientable.range_conj_le_pureMappingClassAut`: the pure group contains
  every inner automorphism.
* `TauCeti.SurfaceGroup.Orientable.pureMappingClassAut_zero`: without peripheral elements the
  pure group is the whole automorphism group.
* `TauCeti.SurfaceGroup.Orientable.not_isConj_peripheral_inv`: away from the disc, `pⱼ` is not
  conjugate to `pⱼ⁻¹`.
* `TauCeti.SurfaceGroup.Orientable.not_isConj_apply_peripheral_inv`: away from the disc, no
  element of the pure group sends `pⱼ` to a conjugate of `pⱼ⁻¹`.
* `TauCeti.SurfaceGroup.Orientable.annulusInversion_not_mem_pureMappingClassAut`: the inversion
  of the annulus group `S⁺(0, 2) ≅ ℤ` is an automorphism outside the pure group.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press (2012),
  §8.2, for the action of the pure mapping class group on the fundamental group and the
  algebraic pure mapping class group.
* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Definition 1.1.1, where MCG-finiteness is defined through the action of the
  mapping class group on conjugacy classes of representations of the surface group.
-/

public section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

variable {g m : ℕ}

/-- **The algebraic pure mapping class group** of the orientable surface group `S⁺(g, m)`: the
automorphisms sending each peripheral element `pⱼ` to a conjugate of `pⱼ` (Farb–Margalit, §8.2). -/
abbrev pureMappingClassAut (g m : ℕ) : Subgroup (MulAut (Orientable g m)) :=
  autFixingConjClasses (peripheral g m)

theorem mem_pureMappingClassAut {φ : MulAut (Orientable g m)} :
    φ ∈ pureMappingClassAut g m ↔ ∀ j, IsConj (φ (peripheral g m j)) (peripheral g m j) :=
  mem_autFixingConjClasses

/-- The pure mapping class group contains every inner automorphism. -/
theorem range_conj_le_pureMappingClassAut :
    (MulAut.conj : Orientable g m →* MulAut (Orientable g m)).range ≤ pureMappingClassAut g m :=
  range_conj_le_autFixingConjClasses _

/-- For a closed surface the pure mapping class group is the whole automorphism group. -/
@[simp]
theorem pureMappingClassAut_zero (g : ℕ) : pureMappingClassAut g 0 = ⊤ :=
  autFixingConjClasses_of_isEmpty _

/-- **Peripheral elements are not conjugate to their inverses.** Unless the surface is the disc
`S⁺(0, 1)`, where `p₁ = 1`, no peripheral element of `S⁺(g, m)` is conjugate to its inverse. -/
theorem not_isConj_peripheral_inv (h : g ≠ 0 ∨ m ≠ 1) (j : Fin m) :
    ¬IsConj (peripheral g m j) (peripheral g m j)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero j.pos.ne'
  have hne : peripheral g (m + 1) j ≠ 1 := fun h1 ↦
    not_isOfFinOrder_peripheral h j (h1 ▸ IsOfFinOrder.one)
  exact IsFreeGroup.isCommTransitive.not_isConj_inv hne

/-- Unless the surface is the disc, no element of the pure mapping class group sends a peripheral
element `pⱼ` to a conjugate of `pⱼ⁻¹`. -/
theorem not_isConj_apply_peripheral_inv (h : g ≠ 0 ∨ m ≠ 1) {φ : MulAut (Orientable g m)}
    (hφ : φ ∈ pureMappingClassAut g m) (j : Fin m) :
    ¬IsConj (φ (peripheral g m j)) (peripheral g m j)⁻¹ := fun hj ↦
  not_isConj_peripheral_inv h j ((isConj_apply_iff_of_mem_autFixingConjClasses hφ j).1 hj)

/-! ### The annulus -/

private theorem orientableWord_annulus (α β : Fin 0 → Orientable 0 2)
    (γ : Fin 2 → Orientable 0 2) : orientableWord α β γ = γ 0 * γ 1 := by
  simp [orientableWord_of_commute (finZeroElim : ∀ i, Commute (α i) (β i)), List.ofFn_succ]

private theorem orientableWord_inv_peripheral_annulus :
    orientableWord (finZeroElim : Fin 0 → Orientable 0 2) finZeroElim
      (fun j ↦ (peripheral 0 2 j)⁻¹) = 1 := by
  have h := orientableWord_a_b_peripheral 0 2
  rw [orientableWord_annulus] at h ⊢
  rw [← mul_inv_rev, inv_eq_one]
  exact mul_eq_one_comm.1 h

/-- The endomorphism of the annulus group `S⁺(0, 2) ≅ ℤ` inverting both peripheral elements. -/
private def annulusInversionHom : Orientable 0 2 →* Orientable 0 2 :=
  lift finZeroElim finZeroElim (fun j ↦ (peripheral 0 2 j)⁻¹)
    orientableWord_inv_peripheral_annulus

private theorem annulusInversionHom_comp_self :
    annulusInversionHom.comp annulusInversionHom = MonoidHom.id _ := by
  ext j
  · exact j.elim0
  · exact j.elim0
  · simp [annulusInversionHom]

/-- The automorphism of the annulus group `S⁺(0, 2) ≅ ℤ` inverting both peripheral elements. -/
def annulusInversion : MulAut (Orientable 0 2) :=
  MonoidHom.toMulEquiv annulusInversionHom annulusInversionHom annulusInversionHom_comp_self
    annulusInversionHom_comp_self

@[simp]
theorem annulusInversion_peripheral (j : Fin 2) :
    annulusInversion (peripheral 0 2 j) = (peripheral 0 2 j)⁻¹ := by
  simp [annulusInversion, annulusInversionHom]

/-- The automorphism of the annulus group inverting the peripheral elements is not pure: in
`S⁺(0, 2) ≅ ℤ` a peripheral element is conjugate only to itself. -/
theorem annulusInversion_not_mem_pureMappingClassAut :
    annulusInversion ∉ pureMappingClassAut 0 2 := fun h ↦
  not_isConj_apply_peripheral_inv (by decide) h 0 (by
    rw [annulusInversion_peripheral])

/-! ### Handle transvections on closed orientable surface groups -/

private def handleTransvectionHom (g : ℕ) (hg : 0 < g) (m : ℤ) :
    Orientable g 0 →* Orientable g 0 :=
  lift
    (fun i ↦ if i = ⟨0, hg⟩ then (b g 0 i) ^ m * a g 0 i else a g 0 i)
    (b g 0)
    Fin.elim0
    (by
      have hcomm :
          (fun i : Fin g ↦
            ((if i = ⟨0, hg⟩ then (b g 0 i) ^ m * a g 0 i else a g 0 i)⁻¹ *
              (b g 0 i)⁻¹ *
              (if i = ⟨0, hg⟩ then (b g 0 i) ^ m * a g 0 i else a g 0 i) * b g 0 i)) =
          (fun i : Fin g ↦ (a g 0 i)⁻¹ * (b g 0 i)⁻¹ * a g 0 i * b g 0 i) := by
        ext i
        split_ifs
        · group
        · rfl
      rw [orientableWord_def, hcomm]
      have hrel := orientableWord_a_b_peripheral g 0
      simpa [orientableWord_def] using hrel)

private theorem handleTransvectionHom_comp_neg (g : ℕ) (hg : 0 < g) (m : ℤ) :
    (handleTransvectionHom g hg m).comp (handleTransvectionHom g hg (-m)) =
      MonoidHom.id (Orientable g 0) := by
  ext i
  · rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    dsimp only [handleTransvectionHom]
    rw [lift_a]
    split_ifs with h
    · rw [map_mul, map_zpow, lift_a, lift_b]
      simp only [h, ↓reduceIte]
      group
    · rw [lift_a]
      simp [h]
  · simp [handleTransvectionHom]
  · exact i.elim0

/-- **Dehn/handle transvection automorphism of `Orientable g 0`**: sends `a₀ ↦ b₀ ^ m * a₀` and
fixes all other standard generators. -/
def handleTransvectionAut (g : ℕ) (hg : 0 < g) (m : ℤ) : MulAut (Orientable g 0) :=
  MonoidHom.toMulEquiv (handleTransvectionHom g hg m) (handleTransvectionHom g hg (-m))
    (by simpa [neg_neg] using handleTransvectionHom_comp_neg g hg (-m))
    (handleTransvectionHom_comp_neg g hg m)

@[simp]
theorem handleTransvectionAut_a_self (g : ℕ) (hg : 0 < g) (m : ℤ) :
    handleTransvectionAut g hg m (a g 0 ⟨0, hg⟩) = (b g 0 ⟨0, hg⟩) ^ m * a g 0 ⟨0, hg⟩ := by
  simp [handleTransvectionAut, handleTransvectionHom]

@[simp]
theorem handleTransvectionAut_a_ne {g : ℕ} {hg : 0 < g} (m : ℤ) {i : Fin g} (hi : i ≠ ⟨0, hg⟩) :
    handleTransvectionAut g hg m (a g 0 i) = a g 0 i := by
  simp [handleTransvectionAut, handleTransvectionHom, hi]

@[simp]
theorem handleTransvectionAut_b (g : ℕ) (hg : 0 < g) (m : ℤ) (i : Fin g) :
    handleTransvectionAut g hg m (b g 0 i) = b g 0 i := by
  simp [handleTransvectionAut, handleTransvectionHom]

end Orientable

end SurfaceGroup

end TauCeti
