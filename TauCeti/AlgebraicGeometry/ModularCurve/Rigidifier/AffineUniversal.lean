/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Quotient

/-!
# Universality of the rigidifier quotient for affine targets

A morphism to an affine scheme that agrees on two arrows descends uniquely to their affine
coequalizer (`AlgebraicGeometry.Scheme.Hom.existsUnique_affineCoequalizer_desc`). Applied to a
represented fppf rigidification, this shows that the quotient of the rigidified problem is universal
for natural invariants with values in affine schemes, even when level structures have
automorphisms. This is the construction of coarse moduli schemes of Katz–Mazur 8.1.1, as a
quotient of a rigidified moduli problem, for affine targets.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.existsUnique_toDoubleQuotient_desc`: a
  natural invariant with values in an affine scheme factors uniquely through the quotient of a
  represented fppf rigidification.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 8.1.1 (coarse moduli schemes as quotients of rigidified
  moduli problems).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData

variable {B : Scheme.{u}} {P Q : ModuliProblem B} (D : Q.RelRepData)
  {V : EllObj B} (R : (P ⊗ Q).RepresentableBy V)

/-- A natural assignment of a morphism from the base of a level structure to an affine
scheme factors uniquely through the quotient of a represented fppf rigidification. -/
theorem existsUnique_toDoubleQuotient_desc {T : Scheme.{u}} [IsAffine T]
    (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
    (hs : D.HasProperty @Surjective) (t : ∀ X : EllObj B, P.obj (op X) → (X.base ⟶ T))
    (ht : ∀ {W X : EllObj B} (f : W ⟶ X) (a : P.obj (op X)),
      f.base ≫ t X a = t W (P.map f.op a)) :
    ∃! k : D.doubleQuotient R ⟶ T, ∀ (X : EllObj B) (a : P.obj (op X)),
      D.toDoubleQuotient R hf hl hs a ≫ k = t X a := by
  let τ := t V (R.homEquiv (𝟙 V)).1
  have rep {W : EllObj B} (g : W ⟶ V) : g.base ≫ τ = t W (R.homEquiv g).1 := by
    rw [show g = g ≫ 𝟙 V from (Category.comp_id g).symm, R.homEquiv_comp]
    rw [Functor.Monoidal.tensorObj_map_apply_fst]
    simpa [τ] using ht g (R.homEquiv (𝟙 V)).1
  have hτ : (D.rep V).hom ≫ τ = (D.doubleSnd R).base ≫ τ := by
    let g := V.baseChangeFunctorHom (D.rep V)
    have he : (R.homEquiv g).1 = (R.homEquiv (D.doubleSnd R)).1 := by
      simpa [g] using (D.fst_homEquiv_comp_doubleSnd R (𝟙 _)).symm
    exact (congrArg (· ≫ τ) (EllObj.baseChangeFunctorHom_base _).symm).trans
      ((rep g).trans ((congrArg (t _) he).trans (rep (D.doubleSnd R)).symm))
  obtain ⟨k, hk, uniq⟩ := Scheme.Hom.existsUnique_affineCoequalizer_desc _ _ τ hτ
  refine ⟨k, ?_, ?_⟩
  · intro X a
    have := D.hasProperty_iff.mp hf X
    have := D.hasProperty_iff.mp hl X
    have := D.hasProperty_iff.mp hs X
    let g := X.baseChangeFunctorHom (D.rep X)
    apply (cancel_epi (D.rep X).hom).mp
    let φ := R.homEquiv.symm (P.map g.op a, D.universal X)
    have hc := D.comp_toDoubleQuotient R hf hl hs a g (D.universal X)
    have hlhs : g.base ≫ D.toDoubleQuotient R hf hl hs a ≫ k = g.base ≫ t X a := calc
      _ = (g.base ≫ D.toDoubleQuotient R hf hl hs a) ≫ k := (Category.assoc _ _ _).symm
      _ = (φ.base ≫ D.doubleQuotientπ R) ≫ k := congrArg (· ≫ k) hc
      _ = φ.base ≫ τ := by rw [Category.assoc, hk]
      _ = t _ (P.map g.op a) := by simpa [φ] using rep φ
      _ = _ := (ht g a).symm
    have hbase : g.base = (D.rep X).hom := EllObj.baseChangeFunctorHom_base _
    exact (congrArg (· ≫ D.toDoubleQuotient R hf hl hs a ≫ k) hbase.symm).trans
      (hlhs.trans (congrArg (· ≫ t X a) hbase))
  · intro k' hk'
    apply uniq
    simpa [τ, D.toDoubleQuotient_fst_homEquiv R hf hl hs] using hk' V (R.homEquiv (𝟙 V)).1

end TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData
