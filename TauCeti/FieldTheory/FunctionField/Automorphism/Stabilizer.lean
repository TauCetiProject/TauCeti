/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Automorphism.Elliptic

/-!
# Finite place stabilizers in genus one

Although a genus-one function field can have infinitely many automorphisms, the subgroup fixing
a rational place is finite over a perfect constant field. More generally, an elliptic
Weierstrass model suffices, with no perfectness assumption: translations act freely on rational
places, and their image has finite index in the automorphism group. Thus a place stabilizer
meets the translations trivially and is finite.

Consequently a subgroup of automorphisms of a genus-one function field over a perfect field is
finite exactly when a rational place has finite orbit. Over an algebraically closed field every
place is rational. These results allow finiteness arguments to use a finite orbit of places
even when the full automorphism group is infinite.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §3, p. 5: the genus-one place-stabilizer argument.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Proposition 6.1.7 and
  Exercise 6.14: translations and their finite-index image.
-/

public section

open MulAction

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Place.IsWeierstrassCoordinates

variable {P : Place k F} {W : WeierstrassCurve k} [W.IsElliptic] {x y : F}
  (h : P.IsWeierstrassCoordinates W x y)

/-- A translation of an elliptic function field fixes a rational place exactly when its
degree-zero divisor class is zero, written multiplicatively as `1`. -/
@[simp]
theorem translationHom_smul_eq_self_iff [DecidableEq k] (hF : IsFunctionField k F)
    (hP : P.degree = 1) {Q : Place k F} (hQ : Q.degree = 1)
    (c : Multiplicative (Divisor.degreeClass hF).ker) :
    h.translationHom hF hP c • Q = Q ↔ c = 1 := by
  constructor
  · intro hc
    have heq := h.divisorClass_pointDifference_translationHom_smul hF hP c hQ
    rw [hc, WeilDivisor.pointDifference_self, map_zero] at heq
    exact Multiplicative.toAdd.injective (Subtype.ext heq.symm)
  · rintro rfl
    simp

include h in
/-- For a function field with an elliptic Weierstrass model, the stabilizer of every rational
place is finite, even over an imperfect constant field. -/
theorem finite_stabilizer (hF : IsFunctionField k F) (hP : P.degree = 1)
    {Q : Place k F} (hQ : Q.degree = 1) : Finite (stabilizer (F ≃ₐ[k] F) Q) := by
  classical
  let S := stabilizer (F ≃ₐ[k] F) Q
  let T := (h.translationHom hF hP).range
  have : T.FiniteIndex := h.finiteIndex_range_translationHom hF hP
  have hbot : T.comap S.subtype = ⊥ := by
    apply eq_bot_iff.mpr
    intro σ hσ
    obtain ⟨c, hc⟩ := hσ
    have hfix : h.translationHom hF hP c • Q = Q := by
      rw [hc]
      exact mem_stabilizer_iff.mp σ.property
    have hc1 := (h.translationHom_smul_eq_self_iff hF hP hQ c).mp hfix
    apply Subtype.ext
    simpa [hc1] using hc.symm
  have : (T.comap S.subtype).FiniteIndex := inferInstance
  rw [hbot] at this
  exact Subgroup.finiteIndex_bot_iff.mp this

end Place.IsWeierstrassCoordinates

namespace Place

/-- The subgroup fixing a rational place of a genus-one function field over a perfect field is
finite. The rational place already implies exactness of the constants. -/
theorem finite_stabilizer_of_genus_eq_one [PerfectField k] (P : Place k F)
    (hF : IsFunctionField k F) (hg : genus k F = 1) (hP : P.degree = 1) :
    Finite (stabilizer (F ≃ₐ[k] F) P) := by
  obtain ⟨W, x, y, hW, h⟩ := P.exists_isWeierstrassCoordinates_isElliptic_of_genus_eq_one
    hF (P.isIntegrallyClosedIn_of_degree_eq_one hP) hg hP
  exact h.finite_stabilizer hF hP hP

/-- A subgroup of automorphisms of a genus-one function field over a perfect field is finite
exactly when the orbit of a rational place is finite. -/
theorem finite_iff_finite_orbit_of_genus_eq_one [PerfectField k] (P : Place k F)
    (hF : IsFunctionField k F) (hg : genus k F = 1) (hP : P.degree = 1)
    (H : Subgroup (F ≃ₐ[k] F)) : Finite H ↔ (orbit H P).Finite := by
  constructor
  · intro hH
    exact Finite.finite_mulAction_orbit P
  · intro hOrbit
    have := P.finite_stabilizer_of_genus_eq_one hF hg hP
    have : Finite (stabilizer H P) := Finite.of_injective
      (fun σ : stabilizer H P ↦
        (⟨σ.val.val, mem_stabilizer_iff.mpr (mem_stabilizer_iff.mp σ.property)⟩ :
          stabilizer (F ≃ₐ[k] F) P))
      (fun _ _ hσ ↦ Subtype.ext (Subtype.ext
        (congrArg (fun σ : stabilizer (F ≃ₐ[k] F) P ↦ σ.val) hσ)))
    have := hOrbit.to_subtype
    exact Finite.of_equiv _ (orbitProdStabilizerEquivGroup H P)

end Place

end TauCeti
