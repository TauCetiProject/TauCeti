/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# Corestriction of comodule algebras

A bialgebra morphism corestricts a comodule algebra by applying that morphism to the
coefficient factor of the coaction. In particular, a quotient of a coordinate Hopf algebra
restricts the regular action to the closed subgroup it represents. This uses the comodule
corestriction `Comodule.Corestrict`, retaining the original algebra structure.

Coinvariants stay coinvariant after corestriction
(`BialgHom.coinvariants_le_coinvariants_corestrict`). Corestriction along an injective morphism does
not change the coinvariants of a flat comodule algebra
(`BialgHom.coinvariants_corestrict_of_injective`).
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

variable {R H K A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring K] [Bialgebra R K] [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- Corestriction of a comodule algebra along a bialgebra morphism. -/
@[implicit_reducible]
noncomputable def Corestrict (f : H →ₐc[R] K) : ComoduleAlgebra R K A where
  toComodule := Comodule.Corestrict f.toCoalgHom
  coact_one := by
    rw [Comodule.corestrict_coact_apply, coact_one]
    exact (Algebra.TensorProduct.map (AlgHom.id R A) f.toAlgHom).map_one
  coact_mul a b := by
    rw [Comodule.corestrict_coact_apply, coact_mul,
      Comodule.corestrict_coact_apply, Comodule.corestrict_coact_apply]
    exact (Algebra.TensorProduct.map (AlgHom.id R A) f.toAlgHom).map_mul _ _

/-- The underlying comodule of a corestricted comodule algebra is its corestriction. -/
theorem toComodule_corestrict (f : H →ₐc[R] K) :
    (Corestrict (A := A) f).toComodule = Comodule.Corestrict f.toCoalgHom := by
  rfl

/-- The corestricted coaction applies `id ⊗ f` to the original coaction. -/
theorem corestrict_coact_apply (f : H →ₐc[R] K) (a : A) :
    letI := Corestrict (A := A) f
    Comodule.coact (R := R) (C := K) a =
      Algebra.TensorProduct.map (AlgHom.id R A) f.toAlgHom
        (Comodule.coact (R := R) (C := H) a) := by
  rw [toComodule_corestrict, Comodule.corestrict_coact_apply]
  exact (DFunLike.congr_fun
    (Algebra.TensorProduct.toLinearMap_map (AlgHom.id R A) f.toAlgHom) _).symm

/-- The corestricted algebra coaction is the original coaction followed by `id ⊗ f`. -/
@[simp]
theorem corestrict_coactAlgHom (f : H →ₐc[R] K) :
    letI := Corestrict (A := A) f
    coactAlgHom R K A =
      (Algebra.TensorProduct.map (AlgHom.id R A) f.toAlgHom).comp (coactAlgHom R H A) := by
  ext a
  simp only [coactAlgHom_apply, AlgHom.comp_apply, corestrict_coact_apply]

/-- An element is coinvariant for the corestricted coaction exactly when the original coaction,
followed by `id ⊗ f`, sends it to `a ⊗ 1`. -/
theorem _root_.BialgHom.mem_coinvariants_corestrict_iff (f : H →ₐc[R] K) {a : A} :
    letI := Corestrict (A := A) f
    a ∈ coinvariants R K A ↔ Algebra.TensorProduct.map (AlgHom.id R A) f.toAlgHom
      (Comodule.coact (R := R) (C := H) a) = a ⊗ₜ[R] 1 := by
  let := Corestrict (A := A) f
  rw [mem_coinvariants, corestrict_coact_apply]

/-- Coinvariants stay coinvariant after corestriction: a function invariant under a group is
invariant under every group that acts through it. -/
theorem _root_.BialgHom.coinvariants_le_coinvariants_corestrict (f : H →ₐc[R] K) :
    letI := Corestrict (A := A) f
    coinvariants R H A ≤ coinvariants R K A := by
  intro a ha
  rw [f.mem_coinvariants_corestrict_iff, mem_coinvariants.1 ha, Algebra.TensorProduct.map_tmul,
    map_one, AlgHom.id_apply]

/-- Corestriction along an injective bialgebra morphism does not change the coinvariants of a flat
comodule algebra. -/
theorem _root_.BialgHom.coinvariants_corestrict_of_injective [Module.Flat R A] (f : H →ₐc[R] K)
    (hf : Function.Injective f) :
    letI := Corestrict (A := A) f
    coinvariants R K A = coinvariants R H A := by
  ext a
  rw [f.mem_coinvariants_corestrict_iff, mem_coinvariants,
    ← (Module.Flat.lTensor_preserves_injective_linearMap (M := A) f.toAlgHom.toLinearMap
      (by simpa using hf)).eq_iff]
  simp [LinearMap.lTensor_def, Algebra.TensorProduct.map_apply_eq_map]

end TauCeti.ComoduleAlgebra

open scoped Coalgebra
open Coalgebra TauCeti

namespace BialgHom

variable {R H K : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring K] [Bialgebra R K] (π : H →ₐc[R] K) (γ : K →ₐc[R] H)
  (h : π.comp γ = BialgHom.id R K)

include h in
/-- A bialgebra section `γ` of `π` is colinear for the coaction `h ↦ h₁ ⊗ π(h₂)`. -/
theorem corestrict_coact_apply_of_rightInverse (k : K) :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    Comodule.coact (R := R) (C := K) ((γ : K →ₐ[R] H) k) =
      Algebra.TensorProduct.map (γ : K →ₐ[R] H) (AlgHom.id R K) (comul k) := by
  rw [ComoduleAlgebra.corestrict_coact_apply]
  have hγ : comul (R := R) (γ k) = TensorProduct.map (γ : K →ₗ[R] H) (γ : K →ₗ[R] H) (comul k) :=
    (CoalgHomClass.map_comp_comul_apply γ k).symm
  have hπ (x : K) : π (γ x) = x := DFunLike.congr_fun h x
  refine (congrArg _ hγ).trans ?_
  rw [← (ℛ R k).eq]
  simp [hπ]

end BialgHom
