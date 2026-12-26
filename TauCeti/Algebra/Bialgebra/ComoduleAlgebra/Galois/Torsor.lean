/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.BaseChange

import TauCeti.Algebra.Bialgebra.FaithfullyFlat
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Affine torsors as comodule algebras

Let `H` be an `R`-bialgebra, let `A` be a commutative `H`-comodule algebra and let `B` be an
algebra over which `A` is an algebra. If `H` is the coordinate ring of a flat affine group `G`, for
instance of any affine group over a field, then `X = Spec A` is a `G`-torsor over `Y = Spec B` for
the faithfully flat topology exactly when `B` acts on `A` by coinvariants, `A` is faithfully flat
over `B`, and the Galois map `A ⊗[B] A → A ⊗[R] H` is bijective. This file bundles the three
conditions as `TauCeti.ComoduleAlgebra.IsTorsor`. If `G` is not flat, they are sufficient but not
necessary: the trivial torsor `G` is then not flat over the base.

Torsors are stable under base change, a flat affine group is itself a torsor over the base ring, and
an equivariant morphism between two torsors over the same base is an isomorphism. For the last
statement let `f : A → A'` be the algebra map of the morphism. The base change along `f` of the
Galois map of `A` is the composite of the base change `A' ⊗[B] A → A' ⊗[B] A'` of `f` and the Galois
map of `A'`. So the base change of `f` along the faithfully flat map `B → A'` is bijective.

## Main definitions

* `TauCeti.ComoduleAlgebra.IsTorsor R H B A`: the comodule algebra `A` is a torsor over `B`.

## Main results

* `TauCeti.ComoduleAlgebra.IsTorsor.baseChange`: the base change of a torsor is a torsor.
* `TauCeti.ComoduleAlgebra.isTorsor_self`: a flat commutative Hopf algebra is a torsor over the base
  ring.
* `TauCeti.ComoduleAlgebra.IsTorsor.bijective_of_coact_eq`: a map of torsors over the same base
  is bijective.

## References

* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS, 1993, §8.1 and §8.5.
* M. Demazure and P. Gabriel, *Groupes algébriques* I, North-Holland, 1970, Chapitre III, §4.
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

variable (R H B A : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H] [CommRing A] [Algebra R A]
  [ComoduleAlgebra R H A] [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]

/-- The comodule algebra `A` over `H` is a **torsor over `B`**: the algebra `B` acts on `A` by
coinvariants, `A` is faithfully flat over `B`, and the Galois map `A ⊗[B] A → A ⊗[R] H` is
bijective. For `H` the coordinate ring of a flat affine group `G`, this says that `Spec A` is a
`G`-torsor over `Spec B` for the faithfully flat topology. -/
structure IsTorsor : Prop where
  /-- The base acts by coinvariants. -/
  algebraMap_mem (b : B) : algebraMap B A b ∈ coinvariants R H A
  /-- The total space is faithfully flat over the base. -/
  faithfullyFlat : Module.FaithfullyFlat B A
  /-- The Galois map is bijective. -/
  bijective_galoisMap : Function.Bijective (galoisMap B algebraMap_mem)

variable {R H B A}

namespace IsTorsor

/-- The coaction of a torsor is linear over the base. -/
theorem coact_algebraMap (hA : IsTorsor R H B A) (b : B) :
    Comodule.coact (R := R) (C := H) (algebraMap B A b) = algebraMap B A b ⊗ₜ[R] 1 :=
  mem_coinvariants.1 (hA.algebraMap_mem b)

/-- **The base change of a torsor is a torsor.** -/
theorem baseChange (hA : IsTorsor R H B A) (B' : Type*) [CommRing B'] [Algebra R B'] [Algebra B B']
    [IsScalarTower R B B'] :
    letI := ComoduleAlgebra.baseChange B' hA.algebraMap_mem
    IsTorsor R H B' (B' ⊗[B] A) :=
  letI := ComoduleAlgebra.baseChange B' hA.algebraMap_mem
  have := hA.faithfullyFlat
  { algebraMap_mem := algebraMap_mem_coinvariants_baseChange hA.algebraMap_mem
    faithfullyFlat := inferInstance
    bijective_galoisMap := galoisMap_baseChange_bijective B' _ hA.bijective_galoisMap }

variable {A' : Type*} [CommRing A'] [Algebra R A'] [ComoduleAlgebra R H A'] [Algebra B A']
  [IsScalarTower R B A']

/-- **A morphism of torsors is an isomorphism.** Let `B` act by coinvariants on the comodule algebra
`A`, and let the Galois map of `A` be bijective, as for a torsor. Then an algebra map over `B` from
`A` to a torsor that intertwines the coactions is bijective. -/
theorem bijective_of_coact_eq (hA' : IsTorsor R H B A')
    {hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A}
    (hβ : Function.Bijective (galoisMap B hB)) (f : A →ₐ[B] A')
    (hf : ∀ a, Comodule.coact (R := R) (C := H) (f a) =
      Algebra.TensorProduct.map (f.restrictScalars R) (AlgHom.id R H)
        (Comodule.coact (R := R) (C := H) a)) : Function.Bijective f := by
  have := hA'.faithfullyFlat
  let := f.toRingHom.toAlgebra
  have : IsScalarTower B A A' := .of_algebraMap_eq fun b ↦ (f.commutes b).symm
  have : IsScalarTower R A A' := .of_algebraMap_eq fun r ↦ ((f.restrictScalars R).commutes r).symm
  -- The base change along `f` of the Galois map of `A` is `a' ⊗ a ↦ a' • coact (f a)`.
  let β := LinearEquiv.ofBijective (galoisMap B hB).toLinearMap hβ
  have hβ' (a : A) : β (1 ⊗ₜ a) = Comodule.coact (R := R) (C := H) a :=
    (galoisMap_tmul _ 1 a).trans (one_mul _)
  let e : A' ⊗[B] A ≃ₗ[A'] A' ⊗[R] H :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange B A A' A' A).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (.refl A' A') β ≪≫ₗ
      TensorProduct.AlgebraTensorModule.cancelBaseChange R A A' A' H
  have hcancel (x : A ⊗[R] H) :
      TensorProduct.AlgebraTensorModule.cancelBaseChange R A A' A' H (1 ⊗ₜ x) =
        Algebra.TensorProduct.map (f.restrictScalars R) (AlgHom.id R H) x := by
    have hA : IsScalarTower.toAlgHom R A A' = f.restrictScalars R := by
      ext
      simp [RingHom.algebraMap_toAlgebra]
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, one_smul,
      AlgHom.rTensor_toLinearMap_apply, hA]
  have he : e.toLinearMap =
      (galoisMap B hA'.algebraMap_mem).toLinearMap ∘ₗ f.toLinearMap.baseChange A' := by
    ext a
    simp [e, hcancel, hβ', hf, ← Algebra.TensorProduct.one_def]
  refine (Module.FaithfullyFlat.lTensor_bijective_iff_bijective B A' f.toLinearMap).1 <|
    (Function.Bijective.of_comp_iff' hA'.bijective_galoisMap _).1 ?_
  have := e.bijective
  rwa [← LinearEquiv.coe_toLinearMap, he] at this

end IsTorsor

/-- **The trivial torsor over the base ring.** A flat commutative Hopf algebra is a torsor over the
base ring for the coaction by its comultiplication. -/
theorem isTorsor_self (R H : Type*) [CommRing R] [CommRing H] [HopfAlgebra R H]
    [Module.Flat R H] : IsTorsor R H R H where
  algebraMap_mem r := (coinvariants R H H).algebraMap_mem r
  faithfullyFlat := Bialgebra.faithfullyFlat_of_flat
  bijective_galoisMap := galoisMap_self_bijective

end TauCeti.ComoduleAlgebra
