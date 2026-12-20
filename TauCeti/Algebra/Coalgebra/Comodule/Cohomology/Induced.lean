/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Derived
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
public import TauCeti.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.RingTheory.Bialgebra.Hom

/-!
# Shapiro's lemma for rational cohomology

Let `f : C → D` be a morphism of flat bialgebras over a commutative ring `R`. For affine group
schemes it is a homomorphism `H → G`, with `C = O(G)` and `D = O(H)`. This file proves that the
rational cohomology of `G` with coefficients in an induced representation is the cohomology of `H`,
if induction from `H` to `G` is exact:
`Hⁿ(G, Ind V) ≅ Hⁿ(H, V)`.

Induction is right adjoint to the exact corestriction functor. Therefore it is left exact and
preserves injective comodules. If it also preserves epimorphisms, it sends an injective resolution
of `V` to an injective resolution of `Ind V`. The invariants of `Ind V` are the invariants of `V`,
so the two derived functors agree.

Exactness of induction is stated as the condition that the induction functor preserves
epimorphisms. Over a field it holds for example if the quotient `G / H` is affine.

## Main definitions

* `TauCeti.Comodule.fixedInducedEquiv`: the invariants of `Ind_f V` are the invariants of `V`.
* `TauCeti.ComoduleCat.inducedCompFixedFunctorIso`: the same statement for functors.
* `TauCeti.Comodule.Cohomology.cohomologyInducedIso`: Shapiro's lemma.

## Main results

* `TauCeti.ComoduleCat.preservesHomology_inducedFunctor`: induction is exact if it preserves
  epimorphisms.
* `TauCeti.ComoduleCat.preservesInjectiveObjects_inducedFunctor`: induction preserves injective
  comodules.
* `TauCeti.Comodule.Cohomology.cohomologyInducedIso_zero_hom_comp_cohomologyZeroIso_hom`: in degree
  zero, the isomorphism is evaluation at the identity.
* `TauCeti.Comodule.Cohomology.isZero_cohomology_induced_iff`: the vanishing criterion.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.4, I.4.5 and I.4.6.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v w y

namespace TauCeti

namespace Comodule

noncomputable section

section Fixed

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable {D : Type w} [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)
variable (V : Type y) [AddCommGroup V] [Module R V] [Comodule R D V]

attribute [local instance] cofree

/-- An invariant vector of an induced comodule is the tensor `v ⊗ 1` of its value `v` at the
identity. -/
private theorem eq_tmul_one_of_mem_fixed {t : induced f.toCoalgHom V}
    (ht : t ∈ fixedSubcomodule R C (induced f.toCoalgHom V)) :
    (t : V ⊗[R] C) = cofreeCounit R C V t ⊗ₜ[R] (1 : C) := by
  have h := rTensor_inducedEval_coact f.toCoalgHom t
  rw [mem_fixedSubcomodule.mp ht, LinearMap.rTensor_tmul] at h
  exact h.symm.trans (congrArg (· ⊗ₜ[R] (1 : C)) (inducedEval_apply f.toCoalgHom t))

/-- The value at the identity of an invariant vector is invariant. -/
private theorem cofreeCounit_mem_fixed {t : induced f.toCoalgHom V}
    (ht : t ∈ fixedSubcomodule R C (induced f.toCoalgHom V)) :
    cofreeCounit R C V t ∈ fixedSubcomodule R D V := by
  let := Corestrict (M := induced f.toCoalgHom V) f.toCoalgHom
  have h := (inducedEval f.toCoalgHom (M := V)).mem_fixedSubcomodule (m := t) (by
    rw [mem_fixedSubcomodule, corestrict_coact_apply, mem_fixedSubcomodule.mp ht]
    simp)
  rwa [inducedEval_apply] at h

/-- The tensor `v ⊗ 1` with an invariant vector `v` lies in the induced comodule. -/
private theorem tmul_one_mem_induced {v : V} (hv : v ∈ fixedSubcomodule R D V) :
    v ⊗ₜ[R] (1 : C) ∈ induced f.toCoalgHom V := by
  rw [mem_induced_iff, LinearMap.rTensor_tmul, mem_fixedSubcomodule.mp hv]
  simp [Algebra.TensorProduct.one_def]

private theorem tmul_one_mem_fixed {v : V} (hv : v ∈ fixedSubcomodule R D V) :
    (⟨v ⊗ₜ[R] (1 : C), tmul_one_mem_induced f V hv⟩ : induced f.toCoalgHom V) ∈
      fixedSubcomodule R C (induced f.toCoalgHom V) := by
  rw [← Hom.mem_fixedSubcomodule_iff_of_injective
    (Subcomodule.subtype (induced f.toCoalgHom V))
      (fun a b h ↦ Subtype.ext (by simpa using h)), mem_fixedSubcomodule]
  simp [Algebra.TensorProduct.one_def]

/-- **Invariants of an induced comodule.** Evaluation at the identity is an isomorphism from the
invariants of `Ind_f V` to the invariants of `V`. -/
def fixedInducedEquiv :
    fixedSubcomodule R C (induced f.toCoalgHom V) ≃ₗ[R] fixedSubcomodule R D V where
  toFun t := ⟨cofreeCounit R C V t.val, cofreeCounit_mem_fixed f V t.property⟩
  map_add' s t := Subtype.ext (by simp)
  map_smul' r t := Subtype.ext (by simp)
  invFun v := ⟨⟨v.val ⊗ₜ[R] (1 : C), tmul_one_mem_induced f V v.property⟩,
    tmul_one_mem_fixed f V v.property⟩
  left_inv t := Subtype.ext (Subtype.ext (eq_tmul_one_of_mem_fixed f V t.property).symm)
  right_inv v := Subtype.ext (by simp)

variable {V}

/-- The comparison of invariants applies the counit of `C`. -/
@[simp]
theorem coe_fixedInducedEquiv_apply
    (t : fixedSubcomodule R C (induced f.toCoalgHom V)) :
    (fixedInducedEquiv f V t : V) = cofreeCounit R C V t.val :=
  (rfl)

/-- The inverse comparison of invariants sends `v` to `v ⊗ 1`. -/
@[simp]
theorem coe_fixedInducedEquiv_symm_apply (v : fixedSubcomodule R D V) :
    (((fixedInducedEquiv f V).symm v).val : V ⊗[R] C) = v.val ⊗ₜ[R] (1 : C) :=
  (rfl)

end Fixed

end

end Comodule

namespace ComoduleCat

noncomputable section

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable {D : Type w} [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)

/-- **Invariants of induced comodules, as functors.** Induction followed by the invariants of `C`
is the functor of invariants of `D`. -/
def inducedCompFixedFunctorIso :
    inducedFunctor.{u, v, w, max v y} f.toCoalgHom ⋙ fixedFunctor R C ≅
      fixedFunctor.{u, w, max v y} R D :=
  NatIso.ofComponents (fun V ↦ (Comodule.fixedInducedEquiv f V).toModuleIso) fun {V V'} g ↦ by
    ext t
    refine Subtype.ext ?_
    have h := Comodule.inducedEval_inducedMap f.toCoalgHom g t.val
    rw [Comodule.inducedEval_apply, Comodule.inducedEval_apply] at h
    have h' := coe_fixedFunctor_map_hom_apply R C ((inducedFunctor f.toCoalgHom).map g) t
    refine (congrArg (fun z : Comodule.induced f.toCoalgHom V' ↦ Comodule.cofreeCounit R C V' z)
      h').trans ?_
    exact h.trans (coe_fixedFunctor_map_hom_apply R D g (Comodule.fixedInducedEquiv f V t)).symm

/-- The isomorphism of functors evaluates an invariant vector at the identity. -/
theorem coe_inducedCompFixedFunctorIso_hom_app_apply (V : ComoduleCat.{u, w, max v y} R D)
    (t : Comodule.fixedSubcomodule R C (Comodule.induced f.toCoalgHom V)) :
    Subtype.val (((inducedCompFixedFunctorIso f).hom.app V).hom t) =
      Comodule.cofreeCounit R C V t.val :=
  Comodule.coe_fixedInducedEquiv_apply f t

variable [Module.Flat R D]

/-- Corestriction preserves monomorphisms, because it does not change the underlying map. -/
instance : (corestrict.{u, v, w, y} f.toCoalgHom).PreservesMonomorphisms where
  preserves {M N} g hg := by
    have h := (ModuleCat.mono_iff_injective _).1 ((forget₂ _ (ModuleCat.{y} R)).map_mono g)
    exact (forget₂ _ (ModuleCat.{y} R)).mono_of_mono_map ((ModuleCat.mono_iff_injective _).2 h)

/-- Induction is exact if it preserves epimorphisms. -/
theorem preservesHomology_inducedFunctor
    [(inducedFunctor.{u, v, w, max v y} f.toCoalgHom).PreservesEpimorphisms] :
    (inducedFunctor.{u, v, w, max v y} f.toCoalgHom).PreservesHomology := by
  have : PreservesLimitsOfSize.{0, 0} (inducedFunctor.{u, v, w, max v y} f.toCoalgHom) :=
    (inducedAdjunction f.toCoalgHom).rightAdjoint_preservesLimits
  refine ((inducedFunctor.{u, v, w, max v y} f.toCoalgHom).exact_tfae.out 1 3).1 fun S hS ↦ ?_
  have := hS.mono_f
  have := hS.epi_g
  have h := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (inducedFunctor.{u, v, w, max v y} f.toCoalgHom)).1 inferInstance S hS
  exact
    { exact := h.1, mono_f := h.2,
      epi_g := (inducedFunctor.{u, v, w, max v y} f.toCoalgHom).map_epi S.g }

/-- Induction preserves injective comodules, because corestriction preserves monomorphisms. -/
theorem preservesInjectiveObjects_inducedFunctor :
    (inducedFunctor.{u, v, w, max v y} f.toCoalgHom).PreservesInjectiveObjects :=
  ⟨fun {I} _ ↦ Injective.injective_of_adjoint (inducedAdjunction f.toCoalgHom) I⟩

end

end ComoduleCat

namespace Comodule.Cohomology

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable {D : Type w} [Semiring D] [Bialgebra R D] [Module.Flat R D] (f : C →ₐc[R] D)
variable (V : ComoduleCat.{u, w, max u v w y} R D)

attribute [local instance] cofree

/-- The diagram chase for the statement in degree zero. The maps `t` and `t'` are the comparisons
of the invariants with their zeroth derived functors. -/
private theorem comp_eq_comp_of_toRightDerivedZero {A : Type*} [Category* A]
    {X X' Y Y' Z Z' : A} (t : X ⟶ Y) [IsIso t] (t' : X' ⟶ Y') (r : Y ≅ Z) (r' : Y' ≅ Z')
    (z : Z ⟶ X) (z' : Z' ⟶ X') (p : Y ≅ Y') (e : X' ≅ X) (h : t ≫ r.hom ≫ z = 𝟙 X)
    (h' : t' ≫ r'.hom ≫ z' = 𝟙 X') (hp : t ≫ p.hom = e.inv ≫ t') :
    (r'.symm ≪≫ p.symm ≪≫ r).hom ≫ z = z' ≫ e.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq, ← cancel_epi t, h, reassoc_of% hp, reassoc_of% h',
    Iso.inv_hom_id]

/-- **Shapiro's lemma for rational cohomology.** Let `f : C → D` be a morphism of flat bialgebras
such that induction along `f` is exact. Then the cohomology of `C` with coefficients in `Ind_f V`
is the cohomology of `D` with coefficients in `V`. -/
noncomputable def cohomologyInducedIso
    [(ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom).PreservesEpimorphisms]
    (n : ℕ) :
    cohomology.{u, v, max u v w y} R C ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V) n ≅
      cohomology.{u, w, max u v w y} R D V n :=
  -- The universe of `V` contains those of `R`, `C` and `D`. Unification does not find the library
  -- instances for this universe, so they are given here.
  haveI : EnoughInjectives (ComoduleCat.{u, v, max u v w y} R C) :=
    EnoughInjectives.of_adjunction (ComoduleCat.cofreeAdjunction.{u, v, max u w y} R C)
  haveI : EnoughInjectives (ComoduleCat.{u, w, max u v w y} R D) :=
    EnoughInjectives.of_adjunction (ComoduleCat.cofreeAdjunction.{u, w, max u v y} R D)
  letI F := ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom
  haveI : F.PreservesHomology := ComoduleCat.preservesHomology_inducedFunctor.{u, v, w, max u w y} f
  haveI : F.PreservesInjectiveObjects :=
    ComoduleCat.preservesInjectiveObjects_inducedFunctor.{u, v, w, max u w y} f
  (rightDerivedFixedFunctorIso.{u, v, max w y} R C
      ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V) n).symm ≪≫
    ((Functor.rightDerivedPrecompIso (ComoduleCat.fixedFunctor R D) F (ComoduleCat.fixedFunctor R C)
      (ComoduleCat.inducedCompFixedFunctorIso.{u, v, w, max u w y} f).symm n).app V).symm ≪≫
    rightDerivedFixedFunctorIso.{u, w, max v y} R D V n

/-- **Shapiro's lemma in degree zero.** On invariants, the isomorphism of Shapiro's lemma is
evaluation at the identity. -/
theorem cohomologyInducedIso_zero_hom_comp_cohomologyZeroIso_hom
    [(ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom).PreservesEpimorphisms] :
    (cohomologyInducedIso.{u, v, w, y} f V 0).hom ≫
        (cohomologyZeroIso.{u, w, max u v w y} R D V).hom =
      (cohomologyZeroIso.{u, v, max u v w y} R C
          ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V)).hom ≫
        (ComoduleCat.inducedCompFixedFunctorIso.{u, v, w, max u w y} f).hom.app V := by
  let : EnoughInjectives (ComoduleCat.{u, v, max u v w y} R C) :=
    EnoughInjectives.of_adjunction (ComoduleCat.cofreeAdjunction.{u, v, max u w y} R C)
  let : EnoughInjectives (ComoduleCat.{u, w, max u v w y} R D) :=
    EnoughInjectives.of_adjunction (ComoduleCat.cofreeAdjunction.{u, w, max u v y} R D)
  let F := ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom
  have : F.PreservesHomology := ComoduleCat.preservesHomology_inducedFunctor.{u, v, w, max u w y} f
  have : F.PreservesInjectiveObjects :=
    ComoduleCat.preservesInjectiveObjects_inducedFunctor.{u, v, w, max u w y} f
  have hC := toRightDerivedZero_comp_rightDerivedFixedFunctorIso_hom_comp_cohomologyZeroIso_hom.{
    u, v, max w y} R C ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V)
  have hD := toRightDerivedZero_comp_rightDerivedFixedFunctorIso_hom_comp_cohomologyZeroIso_hom.{
    u, w, max v y} R D V
  have hP := Functor.toRightDerivedZero_app_comp_rightDerivedPrecompIso_hom_app
    (ComoduleCat.fixedFunctor R D) F (ComoduleCat.fixedFunctor R C)
      (ComoduleCat.inducedCompFixedFunctorIso.{u, v, w, max u w y} f).symm V
  exact comp_eq_comp_of_toRightDerivedZero _ _ _ _ _ _ _
    ((ComoduleCat.inducedCompFixedFunctorIso.{u, v, w, max u w y} f).app V) hD hC hP

/-- If induction is exact, the cohomology of `Ind_f V` vanishes in a degree exactly when the
cohomology of `V` does. -/
theorem isZero_cohomology_induced_iff
    [(ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom).PreservesEpimorphisms]
    (n : ℕ) :
    IsZero (cohomology.{u, v, max u v w y} R C
        ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V) n) ↔
      IsZero (cohomology.{u, w, max u v w y} R D V n) :=
  (cohomologyInducedIso.{u, v, w, y} f V n).isZero_iff

end Comodule.Cohomology

end TauCeti
