/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import TauCeti.LinearAlgebra.Quotient.Pi.SpanSingleton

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
      Submodule.Quotient.mk (fun i ↦ (x i : ℝ)) := by
  rw [intCastModConstants, LinearMap.toAddMonoidHom_coe]
  -- The vanishing proof is stated on the quotient representative of the composite.
  erw [liftQSpanSingleton_apply]
  have hc : (Int.castAddHom ℝ).compLeft ι x = fun i ↦ (x i : ℝ) := by ext; simp
  simp [hc]

/-- In particular the map preserves indicator vectors. -/
theorem intCastModConstants_indicator {ι : Type*} (s : Set ι) :
    intCastModConstants ι (Submodule.Quotient.mk (s.indicator 1)) =
      Submodule.Quotient.mk (s.indicator 1) := by
  rw [intCastModConstants_mk]
  apply congrArg Submodule.Quotient.mk
  funext i
  by_cases hi : i ∈ s <;> simp [hi]

/-- Modulo the all-ones vector, the integral coordinate lattice on a finite
index type is a full lattice in the real quotient. -/
theorem isIntegralLattice_intCastModConstants (ι : Type*) [Finite ι] :
    IsIntegralLattice (intCastModConstants ι) := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · exact isIntegralLattice_of_basis (ι := Empty) (Basis.empty _) (Basis.empty _) isEmptyElim
  obtain ⟨a⟩ := h
  -- Subtracting the coordinate at a identifies the quotient with the remaining coordinates.
  have basis (R : Type) [CommRing R] :
      ∃ b : Basis {i // i ≠ a} R ((ι → R) ⧸ R ∙ (1 : ι → R)),
        ∀ i, b i = Submodule.Quotient.mk (({i.val} : Set ι).indicator 1) := by
    let e := LinearEquiv.piSplitAt a (1 : ι → R) rfl
    let f := LinearMap.fst R _ _ ∘ₗ e.toLinearMap
    have hs : Function.Surjective f :=
      (LinearMap.fst_surjective (R := R)).comp e.surjective
    have hk : LinearMap.ker f = R ∙ (1 : ι → R) := by
      ext x
      rw [LinearMap.mem_ker, mem_span_singleton]
      constructor
      · intro hx
        refine ⟨(e x).2, e.injective ?_⟩
        rw [LinearEquiv.piSplitAt_smul]
        exact Prod.ext hx.symm rfl
      rintro ⟨c, rfl⟩
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e,
        LinearEquiv.piSplitAt_smul, LinearMap.fst_apply]
    let q := (quotEquivOfEq _ _ hk.symm).trans (f.quotKerEquivOfSurjective hs)
    refine ⟨(Pi.basisFun R _).map q.symm, fun i ↦ ?_⟩
    rw [Basis.map_apply, LinearEquiv.symm_apply_eq, Pi.basisFun_apply]
    simp [q, f, e, LinearEquiv.piSplitAt_single_of_ne _ _ _ i.property]
  obtain ⟨b, hb⟩ := basis ℤ
  obtain ⟨c, hc⟩ := basis ℝ
  exact isIntegralLattice_of_basis b c fun j ↦ by rw [hb, hc, intCastModConstants_indicator]

end TauCeti.Toric
