/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Fixed
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Exact
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Injective
public import TauCeti.CategoryTheory.Abelian.RightDerived

/-!
# Shapiro's lemma for rational cohomology

For a morphism of flat bialgebras `f : C → D`, exact induction gives a natural comparison
between the derived functors of invariants on `D`-comodules and the derived functors of
invariants on `C`-comodules applied after induction.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §4.6, for Shapiro's lemma
  in rational cohomology.
-/

public section

open CategoryTheory TauCeti

section

universe u v w y

namespace BialgHom

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable {D : Type w} [Semiring D] [Bialgebra R D] [Module.Flat R D] (f : C →ₐc[R] D)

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

end BialgHom

end
