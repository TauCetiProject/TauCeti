/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.HilbertProjection

/-!
# The Hilbert vacuum projection of named data

For a conjugation-free set of places `S` and a Schwartz–Bruhat function `Ψ` above `S`,
projecting the embedded named vector `Ψ · f` to the Hilbert vacuum subspace gives the
embedded vacuum projection of `f` multiplied by the box coefficient `⟨1_{B_S}, Ψ⟩_S`.
This is `TauCeti.WeilData.starProjection_hilbertVacuumSubspace_schrodingerOp`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField MeasureTheory
open scoped NumberField NumberField.AdeleRing InnerProductSpace

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] (s : n → ℤˣ) (S : Set (HeightOneSpectrum (𝓞 E)))

/-- For `S` disjoint from its conjugate and a Schwartz–Bruhat function `Ψ` above `S`, the
orthogonal projection of an embedded named vector `Ψ · f` is `⟨1_{B_S}, Ψ⟩_S` times the
embedded vacuum projection of `f`. -/
theorem starProjection_hilbertVacuumSubspace_schrodingerOp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) (f : W.spaceOfData s) :
    (W.hilbertVacuumSubspace s S).starProjection
        (toHilbertCompletion
          (W.schrodingerOp s hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f)) =
      localInner S (finiteVectorMeasure (𝓞 E) E n)
          ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1) Ψ •
        toHilbertCompletion (W.projOn s S f) := by
  rw [starProjection_hilbertVacuumSubspace_toHilbertCompletion, W.projOn_schrodingerOp hc hΨ,
    map_smul]

end TauCeti.WeilData
