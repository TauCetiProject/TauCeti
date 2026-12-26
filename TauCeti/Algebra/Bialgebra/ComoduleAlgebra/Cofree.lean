/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.Torsor
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic

/-!
# The cofree comodule algebra

Let `H` be a bialgebra over `R`, and let `B` be an `R`-algebra. The cofree comodule `B ⊗[R] H`, with
the coaction `b ⊗ h ↦ ∑ (b ⊗ h₁) ⊗ h₂`, is a comodule algebra. For commutative `B` and `H` it is the
trivial family `Spec B × G` over `Spec B`, on which `G = Spec H` acts by right translation on the
second factor.

It is cofree: for a comodule algebra `A`, the equivariant algebra maps `A → B ⊗[R] H` are the
algebra maps `A → B`. The map that belongs to `x : A → B` is `a ↦ ∑ x a₀ ⊗ a₁`, the family of orbit
maps `g ↦ x · g`. If `H` is a flat commutative Hopf algebra, then `B ⊗[R] H` is a torsor over `B`,
the trivial one.

## Main definitions

* `TauCeti.ComoduleAlgebra.cofree`: the comodule algebra `B ⊗[R] H`.
* `TauCeti.ComoduleAlgebra.cofreeCounit`: the projection `B ⊗[R] H → B`, `b ⊗ h ↦ ε h • b`.
* `TauCeti.ComoduleAlgebra.cofreeLift`: the equivariant map `A → B ⊗[R] H` of an algebra map
  `A → B`.

## Main results

* `TauCeti.ComoduleAlgebra.coact_cofreeLift`, `TauCeti.ComoduleAlgebra.cofreeCounit_comp_cofreeLift`
  and `TauCeti.ComoduleAlgebra.cofreeLift_cofreeCounit_comp`: the universal property.
* `TauCeti.ComoduleAlgebra.isTorsor_cofree`: the trivial torsor over `B`.
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

section Cofree

variable (R H B : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring B] [Algebra R B]

/-- The coaction of the cofree comodule as a composite of algebra maps. -/
theorem cofreeCoact_apply (x : B ⊗[R] H) :
    Comodule.cofreeCoact R H B x = (Algebra.TensorProduct.assoc R R R B H H).symm
      (Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.comulAlgHom R H) x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b h =>
    rw [Comodule.cofreeCoact_tmul, Algebra.TensorProduct.map_tmul]
    rfl

/-- The **cofree comodule algebra** `B ⊗[R] H`, with the coaction `b ⊗ h ↦ ∑ (b ⊗ h₁) ⊗ h₂`. Its
comodule is `TauCeti.Comodule.cofree`. It is not a global instance, since a tensor product can carry
several coactions. -/
@[expose, instance_reducible]
noncomputable def cofree : ComoduleAlgebra R H (B ⊗[R] H) where
  toComodule := Comodule.cofree R H B
  coact_one := (cofreeCoact_apply R H B 1).trans (by simp)
  coact_mul x y := (cofreeCoact_apply R H B (x * y)).trans (by
    rw [map_mul, map_mul, ← cofreeCoact_apply, ← cofreeCoact_apply]
    rfl)

variable {R H B} in
/-- The coaction of the cofree comodule algebra on pure tensors. -/
theorem coact_cofree_tmul (b : B) (h : H) :
    letI := cofree R H B
    Comodule.coact (R := R) (C := H) (b ⊗ₜ[R] h) =
      (Algebra.TensorProduct.assoc R R R B H H).symm (b ⊗ₜ Coalgebra.comul (R := R) h) :=
  Comodule.cofree_coact_tmul b h

/-- The projection `B ⊗[R] H → B` of the cofree comodule algebra, `b ⊗ h ↦ ε h • b`. -/
noncomputable def cofreeCounit : B ⊗[R] H →ₐ[R] B :=
  (Algebra.TensorProduct.rid R R B).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.counitAlgHom R H))

variable {R H B}

@[simp]
theorem cofreeCounit_tmul (b : B) (h : H) :
    cofreeCounit R H B (b ⊗ₜ h) = Coalgebra.counit (R := R) h • b := by
  simp [cofreeCounit]

/-- The linear map of the projection is `TauCeti.Comodule.cofreeCounit`. -/
theorem toLinearMap_cofreeCounit :
    (cofreeCounit R H B).toLinearMap = Comodule.cofreeCounit R H B :=
  TensorProduct.ext' fun b h ↦ by simp

variable {A : Type*} [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]

variable (H) in
/-- The equivariant algebra map `A → B ⊗[R] H`, `a ↦ ∑ x a₀ ⊗ a₁`, of an algebra map `x : A → B`.
-/
noncomputable def cofreeLift (x : A →ₐ[R] B) : A →ₐ[R] B ⊗[R] H :=
  (Algebra.TensorProduct.map x (AlgHom.id R H)).comp (coactAlgHom R H A)

theorem cofreeLift_apply (x : A →ₐ[R] B) (a : A) :
    cofreeLift H x a =
      Algebra.TensorProduct.map x (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a) := by
  simp [cofreeLift]

/-- The linear map of `cofreeLift H x` is that of `TauCeti.Comodule.Hom.cofreeLift`. -/
theorem toLinearMap_cofreeLift (x : A →ₐ[R] B) :
    letI := cofree R H B
    (Comodule.Hom.cofreeLift (C := H) x.toLinearMap).toLinearMap =
      (cofreeLift H x).toLinearMap := by
  refine LinearMap.ext fun a ↦ ?_
  rw [Comodule.Hom.cofreeLift_toLinearMap, AlgHom.toLinearMap_apply, cofreeLift_apply,
    LinearMap.comp_apply, AlgHom.rTensor_toLinearMap_apply]

/-- The map `cofreeLift H x` is equivariant. -/
theorem coact_cofreeLift (x : A →ₐ[R] B) (a : A) :
    letI := cofree R H B
    Comodule.coact (R := R) (C := H) (cofreeLift H x a) =
      Algebra.TensorProduct.map (cofreeLift H x) (AlgHom.id R H)
        (Comodule.coact (R := R) (C := H) a) :=
  letI := cofree R H B
  coact_apply_of_toLinearMap_eq (toLinearMap_cofreeLift x) a

/-- The value of `cofreeLift H x` at the unit section is `x`. -/
@[simp]
theorem cofreeCounit_comp_cofreeLift (x : A →ₐ[R] B) :
    (cofreeCounit R H B).comp (cofreeLift H x) = x := by
  refine AlgHom.toLinearMap_injective ?_
  rw [AlgHom.comp_toLinearMap, toLinearMap_cofreeCounit, ← toLinearMap_cofreeLift]
  exact Comodule.Hom.cofreeCounit_comp_cofreeLift (C := H) x.toLinearMap

/-- An equivariant map to the cofree comodule algebra is determined by its composite with the
projection. -/
theorem cofreeLift_cofreeCounit_comp (φ : A →ₐ[R] B ⊗[R] H)
    (hφ : letI := cofree R H B
      ∀ a, Comodule.coact (R := R) (C := H) (φ a) =
        Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a)) :
    cofreeLift H ((cofreeCounit R H B).comp φ) = φ := by
  let := cofree R H B
  refine AlgHom.toLinearMap_injective ?_
  rw [← toLinearMap_cofreeLift, AlgHom.comp_toLinearMap, toLinearMap_cofreeCounit]
  have h : (toComoduleHom φ hφ).toLinearMap = φ.toLinearMap :=
    LinearMap.ext (toComoduleHom_apply φ hφ)
  rw [← h, Comodule.Hom.cofreeLift_cofreeCounit_comp]

/-- The composite of `cofreeLift H x` with an equivariant map is the map of the composite. -/
theorem cofreeLift_comp {A' : Type*} [Semiring A'] [Algebra R A'] [ComoduleAlgebra R H A']
    (x : A →ₐ[R] B) (φ : A' →ₐ[R] A)
    (hφ : ∀ a, Comodule.coact (R := R) (C := H) (φ a) =
      Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a)) :
    (cofreeLift H x).comp φ = cofreeLift H (x.comp φ) := by
  refine AlgHom.ext fun a ↦ ?_
  rw [AlgHom.comp_apply, cofreeLift_apply, hφ, cofreeLift_apply, ← AlgHom.comp_apply,
    ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]

end Cofree

/-- **The trivial torsor.** Over an algebra `B`, the cofree comodule algebra of a flat commutative
Hopf algebra is a torsor. -/
theorem isTorsor_cofree (R H B : Type*) [CommRing R] [CommRing H] [HopfAlgebra R H]
    [Module.Flat R H] [CommRing B] [Algebra R B] :
    letI := cofree R H B
    IsTorsor R H B (B ⊗[R] H) := by
  have h := (isTorsor_self R H).baseChange B
  have e : baseChange B (isTorsor_self R H).algebraMap_mem = cofree R H B :=
    ComoduleAlgebra.ext <| Comodule.ext <| TensorProduct.ext' fun b h ↦ by
      let := baseChange B (isTorsor_self R H).algebraMap_mem
      exact (coact_baseChange (isTorsor_self R H).algebraMap_mem (b ⊗ₜ h)).trans
        ((baseChangeCoact_tmul _ b h).trans (Comodule.cofreeCoact_tmul b h).symm)
  rwa [e] at h

end TauCeti.ComoduleAlgebra
