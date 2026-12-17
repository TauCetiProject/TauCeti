/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import TauCeti.LinearAlgebra.Basis.ChainIndicator

/-!
# The coordinate lattice modulo constants

The coordinatewise inclusion of integer into real functions descends modulo the
respective constant functions. On a finite ground set this gives the integral lattice
in which the indicator cones of Adiprasito, Huh and Katz, *Hodge theory for
combinatorial geometries*, §§2–3, are defined.
-/

public section

open Set Submodule Module

namespace TauCeti.Toric

/-- Coordinatewise inclusion of integer functions into real functions modulo constants. -/
noncomputable def intCastModConstants (ι : Type*) :
    ((ι → ℤ) ⧸ ℤ ∙ (1 : ι → ℤ)) →+ ((ι → ℝ) ⧸ ℝ ∙ (1 : ι → ℝ)) :=
  (liftQSpanSingleton (1 : ι → ℤ)
    (((ℝ ∙ (1 : ι → ℝ)).mkQ.restrictScalars ℤ).comp
      ((Int.castAddHom ℝ).compLeft ι).toIntLinearMap) (by
        have h : ((Int.castAddHom ℝ).compLeft ι).toIntLinearMap 1 = 1 := by
          funext i
          simp
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        rw [h]
        exact mem_span_singleton_self _)).toAddMonoidHom

/-- The image of a class is represented by the pointwise cast. -/
@[simp]
theorem intCastModConstants_mk {ι : Type*} (x : ι → ℤ) :
    intCastModConstants ι (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (fun i ↦ (x i : ℝ)) := (rfl)

/-- In particular the map preserves indicator vectors. -/
theorem intCastModConstants_indicator {ι : Type*} (s : Set ι) :
    intCastModConstants ι (Submodule.Quotient.mk (s.indicator 1)) =
      Submodule.Quotient.mk (s.indicator 1) := by
  rw [intCastModConstants_mk]
  apply congrArg Submodule.Quotient.mk
  funext i
  by_cases hi : i ∈ s <;> simp [hi]

/-- Modulo the all-ones vector, the integral coordinate lattice on a finite
ground set is a full lattice in the real quotient. -/
theorem _root_.Set.Finite.isIntegralLattice_intCastModConstants {α : Type*} {E : Set α}
    (hE : E.Finite) : IsIntegralLattice (intCastModConstants E) := by
  classical
  let := hE.fintype
  rcases isEmpty_or_nonempty E with h | h
  · exact isIntegralLattice_of_basis (ι := Empty) (Basis.empty _) (Basis.empty _) isEmptyElim
  obtain ⟨a⟩ := h
  -- For the empty chain and all but one element, the prescribed indices exhaust the basis.
  have hc : IsChain (· ⊆ ·) (∅ : Set (Set α)) := by simp
  obtain ⟨t, r, ht, -, hb⟩ := hc.exists_basis_quotient_indicator hE
    (sdiff_singleton_ssubset.mpr a.property) (by simp)
  have he : t = a := Subtype.ext <| by simpa [t.property] using ht
  subst t
  let f : ↥({a}ᶜ : Set E) → ↥(E \ {a.val}) :=
    fun i ↦ ⟨i.val.val, i.val.property, fun h ↦ i.property (Subtype.ext h)⟩
  have hf : Function.Injective f := by
    intro i j h
    have he := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext he)
  have hs := Finite.surjective_of_injective
    (r.injective.comp (Sum.inl_injective.comp hf))
  obtain ⟨b, hb', -⟩ := hb ℤ
  obtain ⟨c, hc', -⟩ := hb ℝ
  apply isIntegralLattice_of_basis b c
  intro j
  obtain ⟨i, rfl⟩ := hs j
  simp only [Function.comp_apply, hb', hc', intCastModConstants_indicator]

end TauCeti.Toric
