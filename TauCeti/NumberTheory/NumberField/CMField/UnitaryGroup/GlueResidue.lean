/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.StringProjection
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Divisibility

/-!
# The residue obstruction for a glued adelic string

At each finite place, assume the level is either a unit or generates the maximal ideal.
A vector in the string projection that does not belong to the intersection lattice is then
nonzero in the one-dimensional residue quotient at some place dividing the level. This gives
a place at which its divided middle coordinate generates the local projection defect.
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E X : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype X] [DecidableEq X]

/-- For an odd glued string with componentwise squarefree level, a projected lattice vector
fails to have integral glued coordinates if and only if its last definite coefficient gives a
nonzero residue at some place where the level generates the maximal ideal. In the normalized
middle line of the projection, that residue generates the local quotient. -/
theorem not_exists_oddGluedBasis_mulVec_eq_projection_iff_exists_residue_ne_zero
    (r : ℕ) (u : unitary 𝔸ᶠ[E]) (π : 𝔸ᶠ[E]ˣ)
    {a : FiniteAdeleRing.integralAdeles (𝓞 E) E}
    (ha : (a : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]))
    (hsq : ∀ w : HeightOneSpectrum (𝓞 E), IsUnit (FiniteAdeleRing.integralProj E w a) ∨
      Ideal.span {FiniteAdeleRing.integralProj E w a} = IsLocalRing.maximalIdeal _)
    (v : SplitIndex r (X ⊕ Fin 2) → FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    (¬ ∃ w : SplitIndex r (X ⊕ Fin 2) → FiniteAdeleRing.integralAdeles (𝓞 E) E,
      oddGluedBasis r u π *ᵥ (fun i ↦ (w i : 𝔸ᶠ[E])) =
        oddGluedStringProjection r *ᵥ (oddGluedBasis r u π *ᵥ (fun i ↦ (v i : 𝔸ᶠ[E])))) ↔
      ∃ w : HeightOneSpectrum (𝓞 E),
        Ideal.span {FiniteAdeleRing.integralProj E w a} = IsLocalRing.maximalIdeal _ ∧
          IsLocalRing.residue _ (FiniteAdeleRing.integralProj E w
            (v (.inr (.inl (.inr 1))))) ≠ 0 := by
  refine (not_congr (exists_oddGluedBasis_mulVec_eq_projection_iff_dvd
    (O := (FiniteAdeleRing.integralAdeles (𝓞 E) E).toSubring) r u π ha v)).trans ?_
  rw [FiniteAdeleRing.dvd_iff_forall_integralProj_dvd, not_forall]
  have hres (w : HeightOneSpectrum (𝓞 E))
      (hm : Ideal.span {FiniteAdeleRing.integralProj E w a} = IsLocalRing.maximalIdeal _) :
      IsLocalRing.residue _ (FiniteAdeleRing.integralProj E w (v (.inr (.inl (.inr 1))))) = 0 ↔
        FiniteAdeleRing.integralProj E w a ∣
          FiniteAdeleRing.integralProj E w (v (.inr (.inl (.inr 1)))) := by
    rw [IsLocalRing.residue_eq_zero_iff, ← hm, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨w, hw⟩
    rcases hsq w with hu | hm
    · exact (hw hu.dvd).elim
    · exact ⟨w, hm, (not_congr (hres w hm)).2 hw⟩
  · rintro ⟨w, hm, hw⟩
    exact ⟨w, (not_congr (hres w hm)).1 hw⟩

end TauCeti
