/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Basic

/-!
# Descent of invariant functions to the compactified quotient

Let `Γ ≤ PSL(2, ℝ)`. A function `h` on the upper half-plane that is invariant under `Γ` is a
function on the orbit space `Γ \ ℍ`. Extended by `0` at the cusps, it is a function on the
compactified quotient `X(Γ)` (`Subgroup.CompactifiedQuotient.descend`), whose value at the orbit of
`τ` is `h τ` (`Subgroup.CompactifiedQuotient.descend_ofQuotient_mk`). The value `0` at the cusps is
a convention: what matters there is the germ, for instance for meromorphy at a cusp. Since the
orbit projection `ℍ → X(Γ)` is open, the descent is continuous at the orbit of every point where `h`
is continuous (`Subgroup.CompactifiedQuotient.continuousAt_descend`).

## Main declarations

* `Subgroup.CompactifiedQuotient.descend`: the function on `X(Γ)` attached to a function on `ℍ`.
* `Subgroup.CompactifiedQuotient.descend_ofQuotient_mk`: for invariant `h`, its value at the orbit
  of `τ` is `h τ`.
* `Subgroup.CompactifiedQuotient.continuousAt_descend`: continuity at the orbits of the points of
  continuity of `h`.
-/

public noncomputable section

open Filter MulAction
open scoped MatrixGroups UpperHalfPlane

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} {M : Type*} [Zero M] {h : ℍ → M}

/-- The function on `X(Γ)` with value `h` at a representative of an orbit and `0` at the cusps.
For `h` invariant under `Γ` it is the descent of `h` (`descend_ofQuotient_mk`). -/
def descend (h : ℍ → M) : Γ.CompactifiedQuotient → M
  | ofQuotient p => h p.out
  | ofCusp _ => 0

theorem descend_ofQuotient (h : ℍ → M) (p : orbitRel.Quotient Γ ℍ) :
    descend h (ofQuotient p : Γ.CompactifiedQuotient) = h p.out :=
  (rfl)

@[simp]
theorem descend_ofCusp (h : ℍ → M) (C : Γ.CuspOrbit) :
    descend h (ofCusp C : Γ.CompactifiedQuotient) = 0 :=
  (rfl)

/-- **The descent of an invariant function** takes the value `h τ` at the orbit of `τ`. -/
theorem descend_ofQuotient_mk (hh : ∀ γ ∈ Γ, ∀ τ : ℍ, h (γ • τ) = h τ) (τ : ℍ) :
    descend h (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) : Γ.CompactifiedQuotient) = h τ := by
  obtain ⟨γ, hγ⟩ := orbitRel_apply.mp (Quotient.mk_out (s := orbitRel Γ ℍ) τ)
  rw [descend_ofQuotient, ← hγ]
  exact hh γ γ.property τ

theorem descend_comp_ofQuotient_mk (hh : ∀ γ ∈ Γ, ∀ τ : ℍ, h (γ • τ) = h τ) :
    (descend h : Γ.CompactifiedQuotient → M) ∘ ofQuotient ∘ Quotient.mk (orbitRel Γ ℍ) = h :=
  funext (descend_ofQuotient_mk hh)

/-- The descent of an invariant function continuous at `τ` is continuous at the orbit of `τ`. -/
theorem continuousAt_descend [DiscreteTopology Γ] [TopologicalSpace M]
    (hh : ∀ γ ∈ Γ, ∀ τ : ℍ, h (γ • τ) = h τ) {τ : ℍ} (hc : ContinuousAt h τ) :
    ContinuousAt (descend h : Γ.CompactifiedQuotient → M)
      (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) := by
  have hπ : IsOpenMap (ofQuotient ∘ Quotient.mk (orbitRel Γ ℍ) : ℍ → Γ.CompactifiedQuotient) :=
    isOpenMap_ofQuotient.comp isOpenMap_quotient_mk'_mul
  refine (tendsto_map'_iff.mpr ?_).mono_left (hπ.nhds_le τ)
  rw [descend_comp_ofQuotient_mk hh, descend_ofQuotient_mk hh]
  exact hc

end Subgroup.CompactifiedQuotient
