/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CanonicalMap
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.Basic

/-!
# The canonical map of a closed subgroup is a Galois map

Let `G = Spec H` be an affine group scheme over a commutative ring `R`, and let `N` be the closed
subgroup cut out by a Hopf ideal `I`. Corestriction of the comultiplication makes `H` a comodule
algebra over `H ⧸ I`. This is the action of `N` on `G` by right translation. This file compares its
coaction, its coinvariants and its Galois map with the constructions for the Hopf ideal `I`. The
comparison is also made for a closed subgroup given by a surjective homomorphism `π : H → K` of Hopf
algebras, with `I` its kernel and `K` in place of `H ⧸ I`.

## Main results

* `TauCeti.HopfIdeal.corestrict_coact_eq_coinvariantCoaction`: the corestricted coaction is the
  coinvariant coaction of `I`.
* `TauCeti.HopfIdeal.coinvariants_corestrict_regular`: its coinvariants are the coinvariants of `I`.
* `TauCeti.HopfIdeal.galoisMap_corestrict_eq_canonicalMap`: its Galois map is the canonical map of
  `I`.
* `BialgHom.coinvariants_corestrict_eq_coinvariants_kerOfSurjective`,
  `BialgHom.coe_galoisMap_corestrict`: the coinvariants and the Galois map for a surjective
  homomorphism `π : H → K`.
* `BialgHom.bijective_galoisMap_corestrict_iff`: the Galois map over the invariant functions is
  bijective if and only if the canonical map is.
* `BialgHom.surjective_galoisMap_corestrict`, `TauCeti.HopfIdeal.surjective_galoisMap_corestrict`:
  the Galois map over `R` is surjective, that is, the action is free.

## References

* H.-J. Schneider, *Principal homogeneous spaces for arbitrary Hopf algebras*, Israel J. Math.
  **72** (1990), 167–195.
-/

public section

open scoped TensorProduct

namespace BialgHom

open TauCeti TauCeti.HopfIdeal

variable {R H K : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing K] [HopfAlgebra R K]
  (π : H →ₐc[R] K) (hπ : Function.Surjective π)

/-- For a closed subgroup `Spec K → G`, given by a surjective homomorphism `π : H → K`, the
functions invariant under right translation are the coinvariants of the kernel of `π`. -/
theorem coinvariants_corestrict_eq_coinvariants_kerOfSurjective :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    ComoduleAlgebra.coinvariants R K H = (kerOfSurjective π hπ).coinvariants := by
  let := ComoduleAlgebra.Corestrict (A := H) π
  ext h
  rw [π.mem_coinvariants_corestrict_iff, mem_coinvariants_kerOfSurjective_iff,
    Comodule.instSelf_coact, AlgHom.coe_tensorProduct_map_id, LinearMap.baseChange_eq_lTensor,
    AlgHom.toLinearMap_eq_coe, toAlgHom_toLinearMap, toCoalgHom_toLinearMap]

/-- The coinvariants of the kernel of `π` are coinvariant for the coaction of `K` on `H` by right
translation. -/
theorem algebraMap_mem_coinvariants_corestrict (b : (kerOfSurjective π hπ).coinvariants) :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    algebraMap (kerOfSurjective π hπ).coinvariants H b ∈ ComoduleAlgebra.coinvariants R K H :=
  (π.coinvariants_corestrict_eq_coinvariants_kerOfSurjective hπ).ge b.property

/-- **The Galois map of a closed subgroup** `Spec K → G`, given by a surjective homomorphism
`π : H → K`, is the canonical map of the kernel of `π`, followed by the isomorphism of `H ⧸ ker π`
with `K`. -/
theorem coe_galoisMap_corestrict :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    ⇑(ComoduleAlgebra.galoisMap (kerOfSurjective π hπ).coinvariants
        (π.algebraMap_mem_coinvariants_corestrict hπ)) =
      Algebra.TensorProduct.congr (.refl (R := R) (A₁ := H))
        (kerLiftBialgEquiv π hπ : _ ≃ₐ[R] _) ∘ (kerOfSurjective π hπ).canonicalMap := by
  let := ComoduleAlgebra.Corestrict (A := H) π
  ext z
  induction z with
  | add y z hy hz => simp only [map_add, hy, hz, Function.comp_apply]
  | tmul a b =>
    rw [ComoduleAlgebra.galoisMap_tmul, ComoduleAlgebra.corestrict_coact_apply,
      Comodule.instSelf_coact, Function.comp_apply, canonicalMap_tmul, map_mul]
    congr 1
    · simp
    · generalize Coalgebra.comul (R := R) b = c
      induction c with
      | add c d hc hd => simp only [map_add, hc, hd]
      | tmul c d => simp

/-- The Galois map of a closed subgroup `Spec K → G` over the invariant functions is bijective if
and only if the canonical map of the kernel of `π` is. -/
theorem bijective_galoisMap_corestrict_iff :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    Function.Bijective (ComoduleAlgebra.galoisMap (ComoduleAlgebra.coinvariants R K H)
        ComoduleAlgebra.algebraMap_coinvariants_mem) ↔
      Function.Bijective (kerOfSurjective π hπ).canonicalMap := by
  let := ComoduleAlgebra.Corestrict (A := H) π
  -- The two coinvariant subalgebras agree; replace one by the other in the Galois map.
  have h (C : Subalgebra R H) (hC : ComoduleAlgebra.coinvariants R K H = C)
      (hmem : ∀ c : C, algebraMap C H c ∈ ComoduleAlgebra.coinvariants R K H) :
      Function.Bijective (ComoduleAlgebra.galoisMap (ComoduleAlgebra.coinvariants R K H)
        ComoduleAlgebra.algebraMap_coinvariants_mem) ↔
      Function.Bijective (ComoduleAlgebra.galoisMap C hmem) := by
    subst hC
    exact Iff.rfl
  rw [h _ (π.coinvariants_corestrict_eq_coinvariants_kerOfSurjective hπ)
    (π.algebraMap_mem_coinvariants_corestrict hπ), π.coe_galoisMap_corestrict hπ,
    (AlgEquiv.bijective _).of_comp_iff']

include hπ in
/-- **The action of a closed subgroup `Spec K → G` by right translation is free**: the Galois map
over `R` is surjective, because `G × Spec K → G × G`, `(g, n) ↦ (g, g n)`, is a closed immersion. -/
theorem surjective_galoisMap_corestrict :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    Function.Surjective (ComoduleAlgebra.galoisMap R fun r ↦
      (ComoduleAlgebra.coinvariants R K H).algebraMap_mem r) := by
  let := ComoduleAlgebra.Corestrict (A := H) π
  refine (ComoduleAlgebra.surjective_galoisMap_iff_surjective_galoisMap
    (π.algebraMap_mem_coinvariants_corestrict hπ)).mp ?_
  rw [π.coe_galoisMap_corestrict hπ]
  exact (AlgEquiv.surjective _).comp (kerOfSurjective π hπ).canonicalMap_surjective

end BialgHom

namespace TauCeti

namespace HopfIdeal

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] (I : HopfIdeal R H)

/-- The coaction of `H ⧸ I` on `H` by right translation is the coinvariant coaction of `I`. -/
theorem corestrict_coact_eq_coinvariantCoaction (h : H) :
    letI := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
    Comodule.coact (R := R) (C := H ⧸ I.toIdeal) h = I.coinvariantCoaction h := by
  let := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
  rw [coinvariantCoaction_apply]
  simp only [← ComoduleAlgebra.coactAlgHom_apply, ComoduleAlgebra.corestrict_coactAlgHom,
    ComoduleAlgebra.coactAlgHom_self, AlgHom.comp_apply, Bialgebra.Quotient.mkBialgHom_toAlgHom,
    Bialgebra.comulAlgHom_apply]

/-- Right-translation invariants are the coinvariants of the regular comodule algebra
corestricted to the quotient Hopf algebra of the subgroup. -/
theorem coinvariants_corestrict_regular :
    letI := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
    ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H = I.coinvariants := by
  rw [BialgHom.coinvariants_corestrict_eq_coinvariants_kerOfSurjective _
    Ideal.Quotient.mk_surjective, kerOfSurjective_mkBialgHom]

/-- The coinvariants of the Hopf ideal `I` are coinvariant for the coaction of `H ⧸ I` on `H` by
right translation. -/
theorem algebraMap_mem_coinvariants_corestrict (b : I.coinvariants) :
    letI := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
    algebraMap I.coinvariants H b ∈ ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H :=
  I.coinvariants_corestrict_regular.ge b.property

/-- **The Galois map of a closed subgroup is the canonical map.** For the action of `N = V(I)` on
`G = Spec H` by right translation, the Galois map `H ⊗[B] H → H ⊗[R] (H ⧸ I)` over the invariant
functions `B` is the canonical map of `I`. -/
theorem galoisMap_corestrict_eq_canonicalMap :
    letI := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
    ComoduleAlgebra.galoisMap I.coinvariants I.algebraMap_mem_coinvariants_corestrict =
      I.canonicalMap := by
  let := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
  have hcoact (h : H) := (I.corestrict_coact_eq_coinvariantCoaction h).trans
    (I.coinvariantCoaction_apply h)
  exact Algebra.TensorProduct.ext' fun a b ↦ by
    rw [ComoduleAlgebra.galoisMap_tmul, canonicalMap_tmul, hcoact]

/-- **The action of a closed subgroup by right translation is free**: the Galois map over `R` is
surjective, because `G × N → G × G`, `(g, n) ↦ (g, g n)`, is a closed immersion. -/
theorem surjective_galoisMap_corestrict :
    letI := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
    Function.Surjective (ComoduleAlgebra.galoisMap R fun r ↦
      (ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H).algebraMap_mem r) :=
  (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal).surjective_galoisMap_corestrict
    Ideal.Quotient.mk_surjective

end HopfIdeal

end TauCeti
