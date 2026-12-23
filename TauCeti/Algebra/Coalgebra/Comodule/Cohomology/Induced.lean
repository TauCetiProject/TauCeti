/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Derived
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Fixed
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Exact
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Injective
public import Mathlib.CategoryTheory.CommSq
public import TauCeti.CategoryTheory.Abelian.RightDerived

/-!
# Shapiro's lemma for rational cohomology

For a morphism of flat bialgebras `f : C → D`, exact induction gives
`Hⁿ(C, Ind_f V) ≅ Hⁿ(D, V)`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §4.6, for Shapiro's lemma
  in rational cohomology.
-/

public section

open CategoryTheory Limits TauCeti TauCeti.Comodule.Cohomology

section

universe u v w y

namespace BialgHom

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable {D : Type w} [Semiring D] [Bialgebra R D] [Module.Flat R D] (f : C →ₐc[R] D)
variable (V : ComoduleCat.{u, w, max u v w y} R D)

attribute [local instance] Comodule.cofree

/-- For exact induction, the derived functors of invariants on `D`-comodules agree naturally
with induction followed by the derived functors of invariants on `C`-comodules. -/
noncomputable def rightDerivedInducedFixedIso
    [(ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom).PreservesEpimorphisms]
    (n : ℕ) :
    let := ComoduleCat.instEnoughInjectivesOfFlat.{u, v, max w y} R C
    let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} R D
    (ComoduleCat.fixedFunctor.{u, w, max u v w y} R D).rightDerived n ≅
      ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom ⋙
        (ComoduleCat.fixedFunctor R C).rightDerived n :=
  -- Instance search cannot infer the remaining universe from a maximum.
  let := ComoduleCat.instEnoughInjectivesOfFlat.{u, v, max w y} R C
  let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} R D
  let := CoalgHom.preservesInjectiveObjects_inducedFunctor.{u, v, w, max u w y} f.toCoalgHom
  let := CoalgHom.preservesHomology_inducedFunctor.{u, v, w, max u w y} f.toCoalgHom
  Functor.rightDerivedPrecompIso (ComoduleCat.fixedFunctor R D)
    (ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom)
    (ComoduleCat.fixedFunctor R C)
    (f.inducedCompFixedFunctorIso.{u, v, w, max u w y}).symm n

/-- The derived comparison is the precomposition isomorphism for invariants and induction. -/
theorem rightDerivedInducedFixedIso_def
    [(ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom).PreservesEpimorphisms]
    (n : ℕ) :
    let := ComoduleCat.instEnoughInjectivesOfFlat.{u, v, max w y} R C
    let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} R D
    let := CoalgHom.preservesInjectiveObjects_inducedFunctor.{u, v, w, max u w y} f.toCoalgHom
    let := CoalgHom.preservesHomology_inducedFunctor.{u, v, w, max u w y} f.toCoalgHom
    f.rightDerivedInducedFixedIso.{u, v, w, y} n =
      Functor.rightDerivedPrecompIso (ComoduleCat.fixedFunctor R D)
        (ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom)
        (ComoduleCat.fixedFunctor R C)
        (f.inducedCompFixedFunctorIso.{u, v, w, max u w y}).symm n := (rfl)

/-- **Shapiro's lemma for rational cohomology.** Let `f : C → D` be a morphism of flat bialgebras
such that induction along `f` is exact. Then the cohomology of `C` with coefficients in `Ind_f V`
is the cohomology of `D` with coefficients in `V`. -/
noncomputable def cohomologyInducedIso
    [(ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom).PreservesEpimorphisms]
    (n : ℕ) :
    cohomology.{u, v, max u v w y} R C ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V) n ≅
      cohomology.{u, w, max u v w y} R D V n :=
  (rightDerivedFixedFunctorIso.{u, v, max w y} R C
      ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V) n).symm ≪≫
    ((f.rightDerivedInducedFixedIso.{u, v, w, y} n).app V).symm ≪≫
    rightDerivedFixedFunctorIso.{u, w, max v y} R D V n

/-- The Shapiro map in each degree is the derived comparison transported to cohomology. -/
theorem cohomologyInducedIso_hom
    [(ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom).PreservesEpimorphisms]
    (n : ℕ) :
    (cohomologyInducedIso.{u, v, w, y} f V n).hom =
      (rightDerivedFixedFunctorIso.{u, v, max w y} R C
        ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V) n).inv ≫
      (f.rightDerivedInducedFixedIso.{u, v, w, y} n).inv.app V ≫
      (rightDerivedFixedFunctorIso.{u, w, max v y} R D V n).hom := (rfl)

/-- **Shapiro's lemma in degree zero.** On invariants, the isomorphism of Shapiro's lemma is
evaluation at the identity. -/
@[reassoc]
theorem cohomologyInducedIso_zero_hom_comp_cohomologyZeroIso_hom
    [(ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom).PreservesEpimorphisms] :
    (cohomologyInducedIso.{u, v, w, y} f V 0).hom ≫
        (cohomologyZeroIso.{u, w, max u v w y} R D V).hom =
      (cohomologyZeroIso.{u, v, max u v w y} R C
          ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V)).hom ≫
        (f.inducedCompFixedFunctorIso.{u, v, w, max u w y}).hom.app V := by
  let := ComoduleCat.instEnoughInjectivesOfFlat.{u, v, max w y} R C
  let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} R D
  let := CoalgHom.preservesInjectiveObjects_inducedFunctor.{u, v, w, max u w y} f.toCoalgHom
  let := CoalgHom.preservesHomology_inducedFunctor.{u, v, w, max u w y} f.toCoalgHom
  have hC := toRightDerivedZero_comp_rightDerivedFixedFunctorIso_hom_comp_cohomologyZeroIso_hom.{
    u, v, max w y} R C ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V)
  have hD := toRightDerivedZero_comp_rightDerivedFixedFunctorIso_hom_comp_cohomologyZeroIso_hom.{
    u, w, max v y} R D V
  have hP := Functor.toRightDerivedZero_app_comp_rightDerivedPrecompIso_hom_app
    (ComoduleCat.fixedFunctor R D)
    (ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom)
    (ComoduleCat.fixedFunctor R C)
    (f.inducedCompFixedFunctorIso.{u, v, w, max u w y}).symm V
  have hsq := CategoryTheory.CommSq.horiz_inv
    (f := asIso ((ComoduleCat.fixedFunctor R D).toRightDerivedZero.app V))
    (i := asIso ((ComoduleCat.fixedFunctor R C).toRightDerivedZero.app
      ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V)))
    (g := ((f.inducedCompFixedFunctorIso.{u, v, w, max u w y}).app V).inv)
    (h := ((f.rightDerivedInducedFixedIso.{u, v, w, y} 0).app V).hom) ⟨hP⟩
  rw [asIso_inv, asIso_inv, ← IsIso.eq_inv_of_hom_inv_id hD,
    ← IsIso.eq_inv_of_hom_inv_id hC] at hsq
  have h := hsq.vert_inv (g := (f.rightDerivedInducedFixedIso.{u, v, w, y} 0).app V)
    (h := ((f.inducedCompFixedFunctorIso.{u, v, w, max u w y}).app V).symm)
  rw [cohomologyInducedIso_hom, Category.assoc, Category.assoc]
  exact (Iso.inv_comp_eq _).2 (h.w.symm.trans (Category.assoc _ _ _))

end BialgHom

end
