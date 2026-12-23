/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.Killing.CompactIdeal
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Killing.Prod

/-!
# Lie algebras with no compact factors

A simple ideal of a Lie algebra over an ordered field is *compact* if its Killing form is negative
definite. A Lie algebra has *no compact factors* if none of its simple ideals is compact. For a
finite-dimensional Lie algebra this means that no nonzero ideal, simple or not, has negative
definite Killing form, and that its compact ideal `LieAlgebra.compactIdeal`, the sum of the compact
simple ideals, is zero. If the Lie algebra is moreover semisimple, it also means that its
noncompact ideal is the whole algebra.

The property is invariant under isomorphism, a product of finite-dimensional Lie algebras has it
exactly when both factors do, and a simple Lie algebra has it exactly when its Killing form is not
negative definite.

As in Mathlib's `LieAlgebra.IsSemisimple`, simple ideals are the atoms of the lattice of Lie ideals.

## Main definitions

* `LieAlgebra.HasNoCompactFactors`: no simple ideal has negative definite Killing form.

## Main results

* `LieAlgebra.hasNoCompactFactors_iff_compactIdeal_eq_bot`,
  `LieAlgebra.hasNoCompactFactors_iff_noncompactIdeal_eq_top`: the characterizations by the compact
  and noncompact ideals, for finite-dimensional and finite-dimensional semisimple Lie algebras.
* `LieAlgebra.hasNoCompactFactors_iff_forall_ne_bot`: a finite-dimensional Lie algebra has no
  compact factors exactly when no nonzero ideal has negative definite Killing form.
* `LieEquiv.hasNoCompactFactors_iff`: invariance under isomorphism.
* `LieAlgebra.hasNoCompactFactors_prod_iff`: products of finite-dimensional Lie algebras.
* `LieAlgebra.hasNoCompactFactors_iff_of_isSimple`: simple Lie algebras.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §2.
-/

public section

open LieModule

namespace LieAlgebra

variable (K L : Type*) [Field K] [LinearOrder K] [LieRing L] [LieAlgebra K L]

/-- A Lie algebra over an ordered field has **no compact factors** if none of its simple ideals has
negative definite Killing form. The zero Lie algebra has no simple ideals, so it has no compact
factors. -/
def HasNoCompactFactors : Prop :=
  ∀ I : LieIdeal K L, IsAtom I → ¬ ∀ x : I, x ≠ 0 → killingForm K I x x < 0

variable {K L}

/-- Unfolds `LieAlgebra.HasNoCompactFactors`. -/
theorem hasNoCompactFactors_iff : HasNoCompactFactors K L ↔
    ∀ I : LieIdeal K L, IsAtom I → ¬ ∀ x : I, x ≠ 0 → killingForm K I x x < 0 :=
  Iff.rfl

/-- The zero Lie algebra has no compact factors. -/
theorem hasNoCompactFactors_of_subsingleton [Subsingleton L] : HasNoCompactFactors K L :=
  fun I hI ↦ absurd (Subsingleton.elim I ⊥) hI.1

/-- Isomorphic Lie algebras have negative definite Killing forms together. -/
private theorem forall_killingForm_neg_congr {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') : (∀ x : L, x ≠ 0 → killingForm K L x x < 0) ↔
      ∀ y : L', y ≠ 0 → killingForm K L' y y < 0 :=
  (e.surjective.forall.trans <| forall_congr' fun x ↦ by simp).symm

/-- The image of an ideal under an isomorphism of Lie algebras is isomorphic to the ideal, so the
Killing forms of the two are negative definite together. -/
private theorem forall_killingForm_neg_map_iff {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') (I : LieIdeal K L) :
    (∀ y : I.map e.toLieHom, y ≠ 0 → killingForm K _ y y < 0) ↔
      ∀ x : I, x ≠ 0 → killingForm K I x x < 0 :=
  (forall_killingForm_neg_congr <| LieEquiv.ofBijective (L₁ := I) (L₂ := I.map e.toLieHom)
    { toFun x := ⟨e x, LieIdeal.mem_map x.property⟩
      map_add' x y := Subtype.ext (map_add e (x : L) y)
      map_smul' c x := Subtype.ext (map_smul e c (x : L))
      map_lie' := Subtype.ext (e.map_lie _ _) }
    ⟨fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
      fun y ↦ ⟨⟨e.symm y, LieIdeal.mem_map_equiv.mp y.property⟩,
        Subtype.ext (e.apply_symm_apply y)⟩⟩).symm

/-- A simple Lie algebra has no compact factors exactly when its Killing form is not negative
definite. -/
theorem hasNoCompactFactors_iff_of_isSimple [IsSimple K L] :
    HasNoCompactFactors K L ↔ ¬ ∀ x : L, x ≠ 0 → killingForm K L x x < 0 := by
  rw [hasNoCompactFactors_iff, ← forall_killingForm_neg_congr LieIdeal.topEquiv]
  simp only [isAtom_iff_eq_top, forall_eq]

section FiniteDimensional

variable [FiniteDimensional K L]

/-- **A finite-dimensional Lie algebra has no compact factors exactly when its compact ideal is
zero.** -/
theorem hasNoCompactFactors_iff_compactIdeal_eq_bot :
    HasNoCompactFactors K L ↔ compactIdeal K L = ⊥ := by
  simp only [hasNoCompactFactors_iff, ← LieIdeal.forall_killingForm_neg_iff, ← le_bot_iff,
    compactIdeal_le_iff]
  exact forall₂_congr fun I hI ↦ forall_congr' fun _ ↦
    (iff_false_intro (mt le_bot_iff.mp hI.1)).symm

/-- A finite-dimensional semisimple Lie algebra has no compact factors exactly when its noncompact
ideal is the whole algebra. -/
theorem hasNoCompactFactors_iff_noncompactIdeal_eq_top [IsSemisimple K L] :
    HasNoCompactFactors K L ↔ noncompactIdeal K L = ⊤ := by
  rw [hasNoCompactFactors_iff_compactIdeal_eq_bot]
  have h := isCompl_compactIdeal_noncompactIdeal (K := K) (L := L)
  exact ⟨fun h₀ ↦ by simpa [h₀] using h.sup_eq_top, fun h₁ ↦ by simpa [h₁] using h.inf_eq_bot⟩

/-- `LieAlgebra.hasNoCompactFactors_iff_forall_ne_bot`, stated with the Killing form of `L`. -/
private theorem hasNoCompactFactors_iff_forall_ne_bot_ambient : HasNoCompactFactors K L ↔
    ∀ I : LieIdeal K L, I ≠ ⊥ → ¬ ∀ x ∈ I, x ≠ 0 → killingForm K L x x < 0 := by
  refine ⟨fun h I hI hneg ↦ ?_, fun h I hI hneg ↦ h I hI.1 (I.forall_killingForm_neg_iff.mpr hneg)⟩
  obtain ⟨J, hJ, hJI⟩ := (eq_bot_or_exists_atom_le I).resolve_left hI
  exact h J hJ (J.forall_killingForm_neg_iff.mp fun x hx ↦ hneg x (hJI hx))

/-- A finite-dimensional Lie algebra has no compact factors exactly when no nonzero ideal, simple or
not, has negative definite Killing form: every nonzero ideal contains a simple ideal. -/
theorem hasNoCompactFactors_iff_forall_ne_bot : HasNoCompactFactors K L ↔
    ∀ I : LieIdeal K L, I ≠ ⊥ → ¬ ∀ x : I, x ≠ 0 → killingForm K I x x < 0 :=
  hasNoCompactFactors_iff_forall_ne_bot_ambient.trans <| forall₂_congr fun I _ ↦
    I.forall_killingForm_neg_iff.not

/-- **A product of finite-dimensional Lie algebras has no compact factors exactly when neither
factor has any.** An ideal of the product with negative definite Killing form meets both factors
in ideals with negative definite Killing form; if these are zero, it is central, so it is zero. -/
@[simp]
theorem hasNoCompactFactors_prod_iff {L' : Type*} [LieRing L'] [LieAlgebra K L']
    [FiniteDimensional K L'] :
    HasNoCompactFactors K (L × L') ↔ HasNoCompactFactors K L ∧ HasNoCompactFactors K L' := by
  simp only [hasNoCompactFactors_iff_forall_ne_bot_ambient]
  refine ⟨fun h ↦ ⟨fun I hI hneg ↦ ?_, fun I hI hneg ↦ ?_⟩, fun ⟨h₁, h₂⟩ I hI hneg ↦ ?_⟩
  · refine h (I.comap (LieHom.fst K L L') ⊓ (⊥ : LieIdeal K L').comap (LieHom.snd K L L')) ?_ ?_
    · obtain ⟨x, hx, hx₀⟩ := not_forall₂.mp (mt (LieSubmodule.eq_bot_iff I).mpr hI)
      exact mt (LieSubmodule.eq_bot_iff _).mp fun h ↦
        hx₀ (congrArg Prod.fst (h (x, 0) ⟨hx, by simp⟩))
    · rintro p ⟨hp₁, hp₂⟩ hp
      have hp₂ : p.2 = 0 := by simpa using hp₂
      simpa [hp₂] using hneg p.1 hp₁ fun h ↦ hp (Prod.ext h hp₂)
  · refine h ((⊥ : LieIdeal K L).comap (LieHom.fst K L L') ⊓ I.comap (LieHom.snd K L L')) ?_ ?_
    · obtain ⟨x, hx, hx₀⟩ := not_forall₂.mp (mt (LieSubmodule.eq_bot_iff I).mpr hI)
      exact mt (LieSubmodule.eq_bot_iff _).mp fun h ↦
        hx₀ (congrArg Prod.snd (h (0, x) ⟨by simp, hx⟩))
    · rintro p ⟨hp₁, hp₂⟩ hp
      have hp₁ : p.1 = 0 := by simpa using hp₁
      simpa [hp₁] using hneg p.2 hp₂ fun h ↦ hp (Prod.ext hp₁ h)
  · have hA : I.comap (LieHom.inl K L L') = ⊥ := by
      by_contra hA
      exact h₁ _ hA fun x hx hx₀ ↦ by simpa using hneg (x, 0) hx (by simpa using hx₀)
    have hB : I.comap (LieHom.inr K L L') = ⊥ := by
      by_contra hB
      exact h₂ _ hB fun x hx hx₀ ↦ by simpa using hneg (0, x) hx (by simpa using hx₀)
    obtain ⟨p, hp, hp₀⟩ := not_forall₂.mp (mt (LieSubmodule.eq_bot_iff I).mpr hI)
    have hpq (q : L × L') : ⁅q, p⁆ = 0 := by
      have h₁ : ⁅q.1, p.1⁆ ∈ I.comap (LieHom.inl K L L') := by
        simpa using I.lie_mem (x := (q.1, (0 : L'))) hp
      have h₂ : ⁅q.2, p.2⁆ ∈ I.comap (LieHom.inr K L L') := by
        simpa using I.lie_mem (x := ((0 : L), q.2)) hp
      rw [hA, LieSubmodule.mem_bot] at h₁
      rw [hB, LieSubmodule.mem_bot] at h₂
      exact Prod.ext h₁ h₂
    have had : ad K (L × L') p = 0 := LinearMap.ext fun q ↦ by
      rw [ad_apply, ← lie_skew, hpq, neg_zero, LinearMap.zero_apply]
    exact (hneg p hp hp₀).ne (by simp [killingForm_apply_apply, had])

end FiniteDimensional

/-- Having no compact factors is invariant under isomorphism of Lie algebras. -/
theorem _root_.LieEquiv.hasNoCompactFactors_iff {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') : HasNoCompactFactors K L ↔ HasNoCompactFactors K L' := by
  rw [LieAlgebra.hasNoCompactFactors_iff, LieAlgebra.hasNoCompactFactors_iff,
    (LieIdeal.orderIsoMapComap e).surjective.forall]
  refine forall_congr' fun I ↦ ?_
  rw [OrderIso.isAtom_iff, LieIdeal.orderIsoMapComap_apply, forall_killingForm_neg_map_iff]

end LieAlgebra
