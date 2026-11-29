/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# The root of a power polynomial on its spectrum

The standard root algebra extracts an `n`-th root of a unit on its spectrum. This is the affine
computation shared by the étale and fppf Kummer sequences.
-/

public section

open CategoryTheory Polynomial TauCeti

namespace AlgebraicGeometry.Scheme

universe u

/-- The image of the given unit on the spectrum of the root algebra has an `n`-th root in
the global units. In degree zero the defining relation makes the image equal to one. -/
theorem exists_pow_eq_specMap_standardTameCover {R : CommRingCat.{u}} (t : Rˣ) (n : ℕ) :
    ∃ v : Γ(Spec (CommRingCat.of (standardTameCover R (t : R) n)), ⊤)ˣ,
      v ^ n =
        Units.map (Spec.map (CommRingCat.ofHom
          (algebraMap R (standardTameCover R (t : R) n)))).appTop.hom.toMonoidHom
          (Units.map (ΓSpecIso R).inv.hom.toMonoidHom t) := by
  let A := CommRingCat.of (standardTameCover R (t : R) n)
  have hPower : ∃ w : Aˣ, (w : A) ^ n = algebraMap R A (t : R) := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨1, by simpa only [pow_zero, ← AdjoinRoot.algebraMap_eq] using
        (AdjoinRoot.root_X_pow_sub_C_pow 0 (t : R))⟩
    · have hx := AdjoinRoot.isUnit_root_X_pow_sub_C t.isUnit hn
      exact ⟨hx.unit, by rw [IsUnit.unit_spec, AdjoinRoot.root_X_pow_sub_C_pow,
        ← AdjoinRoot.algebraMap_eq]⟩
  obtain ⟨w, hw⟩ := hPower
  refine ⟨Units.map (ΓSpecIso A).inv.hom.toMonoidHom w, Units.ext ?_⟩
  have h := congr($(ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))) (t : R))
  rw [Units.val_pow_eq_pow_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, ← map_pow, hw]
  exact h

end AlgebraicGeometry.Scheme
