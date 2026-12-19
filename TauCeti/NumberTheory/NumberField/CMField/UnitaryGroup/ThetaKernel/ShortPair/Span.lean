/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.ShortPair

/-!
# Linear combinations with a common short pair

In estimating absolute sums of theta terms one takes finite linear combinations with phases
depending on the test vector. If the lattice vectors and bounds of a short pair work for every
term, they still work for every form in the span. In the vanishing-mean alternative this uses
integrability on the compact quotient, since the totalized integral is not additive in general.
-/

public section

open IsDedekindDomain MeasureTheory NumberField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData.IsShortPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {W : WeilData Φ}
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  {g : adelicUnitaryGroup E s} {h : adelicUnitaryGroup E s'}
  {ℓ L : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ}
  {p q : Type*} [Fintype q] {d : p → n' → E} {c : q → n → E} {x y t : ℝ}

/-- Scaling a form preserves its short pairs, including for the zero scalar. -/
theorem smul (hℓ : W.IsShortPair S T g h ℓ Ψ d c x y t) (a : ℂ) :
    W.IsShortPair S T g h (a • ℓ) Ψ d c x y t := by
  refine { hℓ with invariant := fun z f ↦ ?_, support_or_mean_eq_zero := ?_ }
  · simp only [_root_.smul_apply, hℓ.invariant]
  rcases hℓ.support_or_mean_eq_zero with hs | hm
  · exact .inl hs
  right
  intro f
  let Z := Submodule.span E (Set.range fun ij : p × q ↦ S.rankOneMap (d ij.1) (c ij.2))
  exact (Z.rationalPoints.quotientMean_smul a (fun u : Z.adelicPoints ↦
    ℓ (W.dataHeisenbergRep (pairSigns s' s) ((S.hom T).frameCoords.symm u) f))).trans
    ((congrArg (a • ·) (hm f)).trans (smul_zero _))

variable [Finite p]

/-- A pair short for two forms is short for their sum with unchanged bounds. -/
theorem add (hℓ : W.IsShortPair S T g h ℓ Ψ d c x y t)
    (hL : W.IsShortPair S T g h L Ψ d c x y t) :
    W.IsShortPair S T g h (ℓ + L) Ψ d c x y t := by
  refine { hℓ with invariant := fun z f ↦ ?_, support_or_mean_eq_zero := ?_ }
  · simp only [_root_.add_apply, hℓ.invariant, hL.invariant]
  rcases hℓ.support_or_mean_eq_zero with hs | hm
  · exact .inl hs
  rcases hL.support_or_mean_eq_zero with hs | hn
  · exact .inl hs
  right
  intro f
  let Z := Submodule.span E (Set.range fun ij : p × q ↦ S.rankOneMap (d ij.1) (c ij.2))
  have hZ : ∀ γ ∈ Z, ∀ η ∈ Z, (S.hom T).gramForm γ η = 0 := fun _ hγ _ hη ↦
    S.gramForm_hom_eq_zero_of_mem_span_rankOneMap T hℓ.isotropic hγ hη
  let _ : MeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints) := borel _
  have : BorelSpace (Z.adelicPoints ⧸ Z.rationalPoints) := ⟨rfl⟩
  let ν : Measure (Z.adelicPoints ⧸ Z.rationalPoints) := Measure.addHaarMeasure ⊤
  have hi {l : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
      (hl : W.IsShortPair S T g h l Ψ d c x y t) :=
    (S.hom T).integrable_apply_dataHeisenbergRep_out W hZ
      (ℓ := l) (fun _ hγ ↦ hl.apply_dataHeisenbergRep_of_mem_span hγ) ν f
  have h₁ := (Z.rationalPoints.quotientMean_eq_integral_out ν _).symm.trans (hm f)
  have h₂ := (Z.rationalPoints.quotientMean_eq_integral_out ν _).symm.trans (hn f)
  rw [Z.rationalPoints.quotientMean_eq_integral_out ν]
  exact (integral_add (hi hℓ) (hi hL)).trans ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero _))

/-- A common short pair for a nonempty set of forms works throughout its complex span. -/
theorem of_mem_span {A : Set (W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)} (hne : A.Nonempty)
    (hA : ∀ l ∈ A, W.IsShortPair S T g h l Ψ d c x y t) (hℓ : ℓ ∈ Submodule.span ℂ A) :
    W.IsShortPair S T g h ℓ Ψ d c x y t := by
  induction hℓ using Submodule.span_induction with
  | mem l hl => exact hA l hl
  | zero =>
    obtain ⟨l, hl⟩ := hne
    have hz := (hA l hl).smul 0
    rw [show (0 : ℂ) • l = 0 from zero_smul ℂ l] at hz
    exact hz
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ _ hl => exact hl.smul a

end TauCeti.WeilData.IsShortPair
