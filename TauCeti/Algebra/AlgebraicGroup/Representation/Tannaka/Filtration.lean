/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.SubgroupFunctor

/-!
# Filtered and graded tensor automorphisms of scalar extension

A cocharacter `l` of an affine group with coordinate algebra `H` over `R` grades every finite
`H`-comodule `M` by its weight spaces `Mₙ`, and filters it by the sums `Fᵃ M` of the `Mₙ` with
`n ≥ a`. For a commutative `R`-algebra `A` this gives three subgroups of the tensor automorphisms
of scalar extension `M ↦ A ⊗[R] M`:

* `BialgHom.filteredTensorAut` preserves the scalar extension of every step `Fᵃ M`.
* `BialgHom.gradedTensorAut` preserves the scalar extension of every weight space `Mₙ`.
* `BialgHom.trivialOnGradedTensorAut` acts as the identity on every consecutive quotient
  of the filtration.

For the filtered fibre functor defined by `l` these are the stabilizer `P` of the filtration, the
automorphism group `L` of the grading, and the subgroup `U` of filtration automorphisms that are
trivial on the associated graded. Both `L` and `U` are contained in `P`
(`BialgHom.gradedTensorAut_le_filteredTensorAut`,
`BialgHom.trivialOnGradedTensorAut_le_filteredTensorAut`), and `U` is normal in `P`
(`BialgHom.normal_trivialOnGradedTensorAut_subgroupOf`).

All three are instances of the groups attached to an arbitrary family of submodules in
`TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Stabilizer`.

Each condition is imposed on the components of an automorphism and of its inverse. All three
subgroups are defined for a bialgebra over a commutative semiring `R`. The third needs subtraction
in `A ⊗[R] M`, so there `A` is a commutative ring.

All three are stable under change of `A`. If `R` is a commutative ring they form group functors on
commutative `R`-algebras: `BialgHom.filteredTensorAutFunctor`, `BialgHom.gradedTensorAutFunctor` and
`BialgHom.trivialOnGradedTensorAutFunctor`. These are reducible special cases of
`TauCeti.Tannaka.tensorAutSubgroupFunctor`, so `TauCeti.Tannaka.tensorAutSubgroupFunctorIncl` gives
their inclusions into the functor of all tensor automorphisms.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*,
  arXiv:1111.1981v4, Definitions 4.7 and 4.8 (with `α = 1`) for `P` and `U`, and Lemma 4.21(i)
  for normality.
-/

public section

open CategoryTheory TauCeti TauCeti.Tannaka
open scoped TensorProduct

namespace BialgHom

universe u v

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)

section Preserving

variable (A : Type u) [CommSemiring A] [Algebra R A]

/-- The tensor automorphisms that, together with their inverses, preserve the scalar extension
of every step of the weight filtration on every finite comodule. -/
noncomputable def filteredTensorAut :
    Subgroup (Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)) :=
  tensorAutStabilizer fun M a ↦ (l.weightFiltration M a).baseChange A

/-- The tensor automorphisms that, together with their inverses, preserve the scalar extension
of every weight space of every finite comodule. -/
noncomputable def gradedTensorAut :
    Subgroup (Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)) :=
  tensorAutStabilizer fun M a ↦ (l.cocharacterWeightSpace M a).baseChange A

variable {A} {η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)}

/-- An automorphism is filtered exactly when its components and those of its inverse map the
scalar extension of every filtration step into itself. -/
@[simp]
theorem mem_filteredTensorAut :
    η ∈ filteredTensorAut l A ↔ ∀ (M : FGComoduleCat.{u, v, u} R H) (a : ℤ),
      Set.MapsTo (scalarExtensionComponent R H A η M)
        ((l.weightFiltration M a).baseChange A) ((l.weightFiltration M a).baseChange A) ∧
      Set.MapsTo (scalarExtensionComponent R H A η⁻¹ M)
        ((l.weightFiltration M a).baseChange A) ((l.weightFiltration M a).baseChange A) :=
  mem_tensorAutStabilizer

/-- An automorphism is graded exactly when its components and those of its inverse map the
scalar extension of every weight space into itself. -/
@[simp]
theorem mem_gradedTensorAut :
    η ∈ gradedTensorAut l A ↔ ∀ (M : FGComoduleCat.{u, v, u} R H) (a : ℤ),
      Set.MapsTo (scalarExtensionComponent R H A η M)
        ((l.cocharacterWeightSpace M a).baseChange A)
        ((l.cocharacterWeightSpace M a).baseChange A) ∧
      Set.MapsTo (scalarExtensionComponent R H A η⁻¹ M)
        ((l.cocharacterWeightSpace M a).baseChange A)
        ((l.cocharacterWeightSpace M a).baseChange A) :=
  mem_tensorAutStabilizer

variable (A)

/-- An automorphism preserving every weight space preserves every filtration step. -/
theorem gradedTensorAut_le_filteredTensorAut : gradedTensorAut l A ≤ filteredTensorAut l A :=
  -- The step at `a` is the sum of the weight spaces of weights `n ≥ a`.
  tensorAutStabilizer_le_of_exists_eq_biSup fun M a ↦ ⟨Set.Ici a, by
    simp only [l.weightFiltration_def, Submodule.baseChange_iSup, Set.mem_Ici]⟩

end Preserving

section TrivialOnGraded

variable (A : Type u) [CommRing A] [Algebra R A]

/-- The tensor automorphisms that, together with their inverses, act as the identity on every
consecutive quotient of the scalar extension of the weight filtration. -/
noncomputable def trivialOnGradedTensorAut :
    Subgroup (Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)) :=
  tensorAutTrivialOnSubquotient (F := fun M a ↦ (l.weightFiltration M a).baseChange A)
    (G := fun M a ↦ (l.weightFiltration M (a + 1)).baseChange A) fun M _ ↦
      Submodule.baseChange_mono A (l.weightFiltration_antitone M (Int.le_add_one le_rfl))

variable {A} in
/-- An automorphism is trivial on consecutive quotients exactly when its components and those of
its inverse move each vector of the scalar extension of `Fᵃ M` by a vector of that of
`Fᵃ⁺¹ M`. -/
@[simp]
theorem mem_trivialOnGradedTensorAut
    {η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)} :
    η ∈ trivialOnGradedTensorAut l A ↔ ∀ (M : FGComoduleCat.{u, v, u} R H) (a : ℤ),
      (∀ x ∈ (l.weightFiltration M a).baseChange A,
        scalarExtensionComponent R H A η M x - x ∈ (l.weightFiltration M (a + 1)).baseChange A) ∧
      (∀ x ∈ (l.weightFiltration M a).baseChange A,
        scalarExtensionComponent R H A η⁻¹ M x - x ∈
          (l.weightFiltration M (a + 1)).baseChange A) :=
  mem_tensorAutTrivialOnSubquotient

/-- An automorphism acting as the identity on consecutive quotients preserves every filtration
step. -/
theorem trivialOnGradedTensorAut_le_filteredTensorAut :
    trivialOnGradedTensorAut l A ≤ filteredTensorAut l A :=
  tensorAutTrivialOnSubquotient_le_tensorAutStabilizer _

/-- The automorphisms acting as the identity on consecutive quotients form a normal subgroup of
the filtered automorphisms. -/
instance normal_trivialOnGradedTensorAut_subgroupOf :
    ((trivialOnGradedTensorAut l A).subgroupOf (filteredTensorAut l A)).Normal :=
  normal_tensorAutTrivialOnSubquotient_subgroupOf _ le_rfl fun _ hη ↦
    mem_tensorAutStabilizer.mpr fun M a ↦ (mem_filteredTensorAut l).mp hη M (a + 1)

end TrivialOnGraded

section MapValue

variable {A B : Type u}

/-- Change of value algebra preserves filtered tensor automorphisms. -/
theorem filteredTensorAut_le_comap [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]
    (f : A →ₐ[R] B) :
    l.filteredTensorAut A ≤ (l.filteredTensorAut B).comap (tensorAutMapValueHom R H A B f) :=
  tensorAutStabilizer_baseChange_le_comap _ f

/-- Change of value algebra preserves graded tensor automorphisms. -/
theorem gradedTensorAut_le_comap [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]
    (f : A →ₐ[R] B) :
    l.gradedTensorAut A ≤ (l.gradedTensorAut B).comap (tensorAutMapValueHom R H A B f) :=
  tensorAutStabilizer_baseChange_le_comap _ f

/-- Change of value algebra preserves the tensor automorphisms that are trivial on graded
pieces. -/
theorem trivialOnGradedTensorAut_le_comap [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) :
    l.trivialOnGradedTensorAut A ≤
      (l.trivialOnGradedTensorAut B).comap (tensorAutMapValueHom R H A B f) :=
  tensorAutTrivialOnSubquotient_baseChange_le_comap
    (fun M _ ↦ l.weightFiltration_antitone M (Int.le_add_one le_rfl)) f

end MapValue

section Functor

variable {R : Type u} [CommRing R] {H : Type v} [Semiring H] [Bialgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)

/-- The filtered tensor automorphisms of scalar extension, as a functor of the value algebra. -/
noncomputable abbrev filteredTensorAutFunctor : CommAlgCat.{u} R ⥤ GrpCat.{max (u + 1) v} :=
  tensorAutSubgroupFunctor (fun A ↦ l.filteredTensorAut A)
    fun φ ↦ l.filteredTensorAut_le_comap φ.hom

/-- The graded tensor automorphisms of scalar extension, as a functor of the value algebra. -/
noncomputable abbrev gradedTensorAutFunctor : CommAlgCat.{u} R ⥤ GrpCat.{max (u + 1) v} :=
  tensorAutSubgroupFunctor (fun A ↦ l.gradedTensorAut A)
    fun φ ↦ l.gradedTensorAut_le_comap φ.hom

/-- The tensor automorphisms of scalar extension that are trivial on graded pieces, as a functor of
the value algebra. -/
noncomputable abbrev trivialOnGradedTensorAutFunctor :
    CommAlgCat.{u} R ⥤ GrpCat.{max (u + 1) v} :=
  tensorAutSubgroupFunctor (fun A ↦ l.trivialOnGradedTensorAut A)
    fun φ ↦ l.trivialOnGradedTensorAut_le_comap φ.hom

end Functor

end BialgHom
