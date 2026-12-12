/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RingTheory.Coherent.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.XYQuotient

/-!
# Checks and counterexamples for coherent modules and coherent rings

Noetherian rings are coherent, and over them coherence coincides with finite generation. The zero
module is coherent over every ring, and the zero ring is coherent. Polynomial rings in countably
many variables such as `ℤ[X_0, X_1, …]` (`MvPolynomial ℕ ℤ`) are coherent without being Noetherian,
and localization preserves coherence for arbitrary localization carriers.

In the opposite direction, the quotient `R[x, y_0, y_1, …] ⧸ (x y_0, x y_1, …)` over any nontrivial
commutative ring `R` (for instance a field `k`) is not coherent: its principal ideal `(x)` is
finitely generated, whereas the `x`-torsion ideal annihilating `x` contains the infinitely many
independent classes `y_0, y_1, …` and is not finitely generated, so `(x)` is not finitely
presented. In particular, as a module over itself this quotient is finitely presented (free of rank
one) without being coherent, separating coherence from finite presentation over non-Noetherian
rings.
-/

namespace TauCeti.CoherentChecks

/-- *coherent_test_noetherian*: a Noetherian ring is coherent, and over it coherence coincides with
finite generation. -/
example (R M : Type*) [Ring R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] :
    IsCoherentRing R ∧ (Module.IsCoherent R M ↔ Module.Finite R M) :=
  ⟨inferInstance, Module.isCoherent_iff_finite⟩

/-- *coherent_test_zero*: the zero module is coherent over every ring, and the zero ring is a
coherent ring. -/
example (R : Type*) [Ring R] :
    Module.IsCoherent R PUnit ∧ IsCoherentRing PUnit :=
  ⟨inferInstance, inferInstance⟩

/-- *coherent_test_infinitePolynomial*: `ℤ[X_0, X_1, …]` (`MvPolynomial ℕ ℤ`) is a coherent ring
that is not Noetherian. -/
example : IsCoherentRing (MvPolynomial ℕ ℤ) ∧ ¬ IsNoetherianRing (MvPolynomial ℕ ℤ) :=
  ⟨inferInstance, MvPolynomial.not_isNoetherianRing ℕ ℤ⟩

/-- Localization preserves ring coherence for any localization carrier, not just
`Localization T`. -/
example (R : Type*) [CommRing R] [IsCoherentRing R] (T : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization T S] : IsCoherentRing S :=
  IsCoherentRing.of_isLocalization T

/-- *coherent_test_nonCoherentRing* (*coherent_test_notJustFinitelyPresented*): over any nontrivial
commutative ring `R` (such as a field `k`), in `S = R[x, y_0, y_1, …] ⧸ (x y_0, x y_1, …)` (Stacks,
Section 10.90, Tag 05CU) the principal ideal `(x)` is finitely generated without being finitely
presented, so `S` is finitely presented over itself (free of rank one) yet is neither a coherent
`S`-module nor a coherent ring. -/
example (R : Type*) [CommRing R] [Nontrivial R] :
    let relIdeal : Ideal (MvPolynomial (Option ℕ) R) :=
      Ideal.span (Set.range fun n : ℕ ↦ MvPolynomial.X none * MvPolynomial.X (some n))
    let S := MvPolynomial (Option ℕ) R ⧸ relIdeal
    let xClass : S := Ideal.Quotient.mk relIdeal (MvPolynomial.X none)
    (Ideal.span {xClass}).FG ∧
      ¬ Module.FinitePresentation S ↥(Ideal.span {xClass}) ∧
      Module.FinitePresentation S S ∧
      ¬ Module.IsCoherent S S ∧
      ¬ IsCoherentRing S := by
  classical
  intro relIdeal S xClass
  -- The `x`-torsion ideal is not finitely generated: `S` is `TauCeti.XYQuotient R`.
  have hnot_fg : ¬ (Submodule.torsionBy S S xClass).FG := XYQuotient.not_fg_torsionBy_x R
  have hnot_fp : ¬ Module.FinitePresentation S ↥(Ideal.span {xClass}) := by
    intro hfp
    let mulX : S →ₗ[S] S := LinearMap.lsmul S S xClass
    have hrng : LinearMap.range mulX = Ideal.span {xClass} := by
      ext u
      simp only [LinearMap.mem_range, Ideal.mem_span_singleton, dvd_def, mulX,
        LinearMap.lsmul_apply, smul_eq_mul, eq_comm]
    have : Module.FinitePresentation S (LinearMap.range mulX) :=
      .of_equiv (LinearEquiv.ofEq _ _ hrng).symm
    have hker := Module.FinitePresentation.fg_ker_of_range mulX
    dsimp only [mulX] at hker
    rw [← Submodule.torsionBy_eq_ker_lsmul] at hker
    exact hnot_fg hker
  have hnot_coh : ¬ IsCoherentRing S := fun h ↦
    hnot_fp (h.finitePresentation_of_fg (Submodule.fg_span_singleton xClass))
  exact ⟨Submodule.fg_span_singleton xClass, hnot_fp, inferInstance, hnot_coh, hnot_coh⟩

end TauCeti.CoherentChecks
