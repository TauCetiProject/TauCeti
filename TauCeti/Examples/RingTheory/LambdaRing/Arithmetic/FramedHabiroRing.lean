/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Taylor.Framed

/-!
# Checks for the framed Habiro ring

* Over `ℤ[x]` the modified `q`-derivative sends `x ^ n` to `(q ^ n - 1) x ^ (n - 1)`.
* Over the Laurent polynomial ring `ℤ[x, x⁻¹]`, the localization of `ℤ[x]` at `x`, the Koszul
  complex of the modified `q`-derivative is isomorphic to that of `γ - 1`.
* For the empty frame there are no differentials: the Koszul complex is the framed Habiro ring in
  degree `0`.
-/

public section

noncomputable section

namespace TauCeti.FramedHabiroRingExamples

open ArithmeticLambdaStructure FramedHabiroRing

/-! ### The affine line and the torus over `ℤ` -/

/-- The coordinate ring `ℤ[x]` of the affine line. -/
abbrev Line : Type := MvPolynomial (Fin 1) ℤ

/-- The framed Habiro ring of `ℤ[x]`. -/
abbrev HabiroLine : Type := FramedHabiroRing isPerfectlyCovered_int (Fin 1) Line

/-- The modified `q`-derivative sends `x ^ n` to `(q ^ n - 1) x ^ (n - 1)`. -/
example (n : ℕ) :
    (modifiedQFraming isPerfectlyCovered_int (Fin 1) Line).qDeriv 0
        (algebraMap Line HabiroLine (.X 0) ^ n) =
      (CycloCompletion.fromPoly ℤ {n | 0 < n} Polynomial.X ^ n - 1) •
        algebraMap Line HabiroLine (.X 0) ^ (n - 1) :=
  modifiedQFraming_qDeriv_algebraMap_X_pow 0 n

/-- The coordinate ring `ℤ[x, x⁻¹]` of the torus. It is étale over `ℤ[x]`. -/
abbrev Torus : Type := Localization.Away (MvPolynomial.X 0 : Line)

instance : Algebra.Etale Line Torus := .of_isLocalizationAway (MvPolynomial.X 0)

/-- On the torus the coordinate is a unit, and the Koszul complex is that of `γ - 1`. -/
example : koszulComplex isPerfectlyCovered_int (Fin 1) Torus ≅ koszulCochainComplex
    (fun i ↦ (((modifiedQFraming isPerfectlyCovered_int (Fin 1) Torus).gamma i).toLinearMap - 1 :
      Module.End (CycloCompletion ℤ {n | 0 < n}) _))
    (modifiedQFraming isPerfectlyCovered_int (Fin 1) Torus).pairwise_commute_gamma_sub_one :=
  koszulComplexIsoOfIsUnit fun i ↦ by
    rw [Fin.fin_one_eq_zero i]
    exact IsLocalization.Away.algebraMap_isUnit _

/-! ### The empty frame -/

section EmptyFrame

universe u

variable {A : Type u} [CommRing A] {Λ : ArithmeticLambdaStructure A} (hΛ : Λ.IsPerfectlyCovered)
  (S : Type u) [CommRing S] [Algebra (MvPolynomial PEmpty.{u + 1} A) S]
  [Algebra.Etale (MvPolynomial PEmpty.{u + 1} A) S]

/-- For the empty frame the Koszul complex vanishes in the degrees `n ≠ 0`. -/
example {n : ℤ} (hn : n ≠ 0) (ω : (koszulComplex hΛ PEmpty S).X n) : ω = 0 := by
  refine Subtype.ext (funext fun J ↦ ?_)
  exact mem_koszulCochainsInt.1 ω.property J (by simpa [Finset.eq_empty_of_isEmpty J] using hn.symm)

/-- For the empty frame the term of degree `0` is the framed Habiro ring. -/
example : Function.Bijective fun ω : (koszulComplex hΛ PEmpty S).X 0 ↦ Subtype.val ω ∅ := by
  refine ⟨fun ω η h ↦ Subtype.ext (funext fun J ↦ ?_), fun f ↦
    ⟨⟨fun _ ↦ f, mem_koszulCochainsInt.2 fun J hJ ↦ ?_⟩, rfl⟩⟩
  · rw [Finset.eq_empty_of_isEmpty J]
    exact h
  · exact (hJ (by simp [Finset.eq_empty_of_isEmpty J])).elim

end EmptyFrame

end TauCeti.FramedHabiroRingExamples
