/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Maschke
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.BaseChange
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Comodule.StableLattice
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

/-!
# Covering finite comodules by scalar extensions

Let `H` be a coalgebra over a commutative semiring `R`, and let `A` be a commutative `R`-algebra.
This file compares the finite comodules over `A ⊗[R] H` with the scalar extensions `A ⊗[R] V` of
finite comodules `V` over `H`. If `H` is projective over `R`, each finite comodule over `A ⊗[R] H`
is a quotient of such a scalar extension. If `H` is also a Hopf algebra with a normalized
left invariant integral, each finite comodule over `A ⊗[R] H` that is projective over `A` is a
retract of such a scalar extension, by Maschke's theorem over `A ⊗[R] H`
(`TauCeti.Comodule.Hom.exists_rightInverse_of_surjective`).

Instead of projectivity of `H`, it is enough that `H` is flat over `R` and that each element of the
given comodule lies in an `H`-subcomodule that is finitely generated over `R`. The versions with the
suffix `_of_exists_mem` have these hypotheses.

## Main results

* `TauCeti.FGComoduleCat.exists_surjective_baseChange`: a finite comodule over `A ⊗[R] H` is a
  quotient of the scalar extension of a finite comodule over `H`.
* `TauCeti.FGComoduleCat.exists_retract_baseChange`: with a normalized integral, a finite projective
  comodule over `A ⊗[R] H` is a retract of such a scalar extension.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2, for the change of base ring and the
  local finiteness of representations.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w x

variable {R : Type u} [CommSemiring R] {A : Type x} [CommSemiring A] [Algebra R A] {H : Type v}

/-- Let the coalgebra `H` be flat over `R`. Let `M` be a comodule over `A ⊗[R] H` that is finitely
generated over `A`, such that every element of `M` lies in an `H`-subcomodule that is finitely
generated over `R`. Then `M` is a quotient of the scalar extension of an `H`-comodule that is
finitely generated over `R`. -/
theorem exists_surjective_baseChange_of_exists_mem [AddCommMonoid H] [Module R H]
    [Coalgebra R H] [Module.Flat R H]
    (M : FGComoduleCat.{x, max x v, max x w} A (A ⊗[R] H))
    (hM : ∀ m : (ComoduleCat.restrictScalars R A H).obj M.obj,
      ∃ V : Subcomodule R H ((ComoduleCat.restrictScalars R A H).obj M.obj),
        Module.Finite R V.toSubmodule ∧ m ∈ V) :
    ∃ (V : FGComoduleCat.{u, v, max x w} R H) (p : (baseChange R H A).obj V ⟶ M),
      Function.Surjective p := by
  let : Module R M := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := .of_compHom R A M
  let := Comodule.restrictScalars (R := R) (A := A) (C := H) (M := M)
  -- The object `(ComoduleCat.restrictScalars R A H).obj M.obj` is `M` with these structures by
  -- definition.
  have hM' : ∀ m : M, ∃ V : Subcomodule R H M, Module.Finite R V.toSubmodule ∧ m ∈ V := hM
  obtain ⟨V, hV, p, hp, -⟩ :=
    Comodule.exists_finite_subcomodule_surjective_baseChange_of_exists_mem (A := A) hM'
  have : Module.Finite R V := (Module.Finite.equiv_iff V.toSubmoduleEquiv).mpr hV
  let := Comodule.baseChange (R := R) (H := H) (M := V) A
  -- The object `(baseChange R H A).obj (of V)` is `A ⊗[R] V` by definition.
  let p' : of (A ⊗[R] V) ⟶ M := ofHom p
  exact ⟨of V, p', hp⟩

/-- Let the coalgebra `H` be projective over `R`. A comodule over `A ⊗[R] H` that is finitely
generated over `A` is a quotient of the scalar extension of an `H`-comodule that is finitely
generated over `R`. -/
theorem exists_surjective_baseChange [AddCommMonoid H] [Module R H] [Coalgebra R H]
    [Module.Projective R H]
    (M : FGComoduleCat.{x, max x v, max x w} A (A ⊗[R] H)) :
    ∃ (V : FGComoduleCat.{u, v, max x w} R H) (p : (baseChange R H A).obj V ⟶ M),
      Function.Surjective p :=
  exists_surjective_baseChange_of_exists_mem M Subcomodule.exists_finite_subcomodule_mem

section Integral

variable [Semiring H] [HopfAlgebra R H] {φ : H →ₗ[R] R}

/-- **Finite projective comodules are retracts of scalar extensions.** Let `H` be flat over `R` with
a left invariant integral `φ` such that `φ 1 = 1`. Let `M` be a comodule over `A ⊗[R] H` that is
finitely generated and projective over `A`, such that every element of `M` lies in an
`H`-subcomodule that is finitely generated over `R`. Then `M` is a retract of the scalar extension
of an `H`-comodule that is finitely generated over `R`. -/
theorem exists_retract_baseChange_of_exists_mem [Module.Flat R H]
    (hφ : φ.IsLeftInvariantIntegral) (h1 : φ 1 = 1)
    (M : FGComoduleCat.{x, max x v, max x w} A (A ⊗[R] H)) (hM : isProjective A _ M)
    (hM' : ∀ m : (ComoduleCat.restrictScalars R A H).obj M.obj,
      ∃ V : Subcomodule R H ((ComoduleCat.restrictScalars R A H).obj M.obj),
        Module.Finite R V.toSubmodule ∧ m ∈ V) :
    ∃ V : FGComoduleCat.{u, v, max x w} R H, Nonempty (Retract M ((baseChange R H A).obj V)) := by
  obtain ⟨V, p, hp⟩ := exists_surjective_baseChange_of_exists_mem M hM'
  have : Module.Projective A M := (isProjective_iff M).mp hM
  obtain ⟨t, ht⟩ := Comodule.Hom.exists_rightInverse_of_surjective
    (M := (baseChange R H A).obj V) (N := M) hφ h1 p.hom hp
  exact ⟨V, ⟨⟨ObjectProperty.homMk t, p, ObjectProperty.hom_ext _ ht⟩⟩⟩

/-- Let `H` be projective over `R` with a left invariant integral `φ` such that `φ 1 = 1`. A
comodule over `A ⊗[R] H` that is finitely generated and projective over `A` is a retract of the
scalar extension of an `H`-comodule that is finitely generated over `R`. -/
theorem exists_retract_baseChange [Module.Projective R H]
    (hφ : φ.IsLeftInvariantIntegral) (h1 : φ 1 = 1)
    (M : FGComoduleCat.{x, max x v, max x w} A (A ⊗[R] H)) (hM : isProjective A _ M) :
    ∃ V : FGComoduleCat.{u, v, max x w} R H, Nonempty (Retract M ((baseChange R H A).obj V)) :=
  exists_retract_baseChange_of_exists_mem hφ h1 M hM Subcomodule.exists_finite_subcomodule_mem

end Integral

end TauCeti.FGComoduleCat
