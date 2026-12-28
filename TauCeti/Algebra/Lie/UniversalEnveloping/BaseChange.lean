/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-!
# Universal enveloping algebras under extension of scalars

Let `A` be a commutative `R`-algebra and `L` a Lie algebra over `R`. The canonical map
`x ↦ ι (1 ⊗ x)` from `L` to the universal enveloping algebra of the base change `A ⊗[R] L` over `A`
is a Lie homomorphism over `R`, so it induces a ring homomorphism
`U_R(L) →+* U_A(A ⊗[R] L)`.

Mathlib equips `UniversalEnvelopingAlgebra A (A ⊗[R] L)` with an `A`-algebra structure only, not an
`R`-algebra structure, so the map is bundled as a ring homomorphism (as `MvPolynomial.map` is) and
its `R`-linearity is the separate statement `baseChangeRingHom_smul`.

The canonical generators `ι (a ⊗ x) = a • ι (1 ⊗ x)` of `U_A(A ⊗[R] L)` are `A`-multiples of images
of generators of `U_R(L)`. Hence the map carries the centre of `U_R(L)` into the centre of
`U_A(A ⊗[R] L)`. This is the naturality of central elements under extension of scalars; it fails
for an arbitrary Lie homomorphism, whose image need not generate the target. It is used to
transport Hochschild's central `p`-polynomials along a field extension.

## Main definitions

* `UniversalEnvelopingAlgebra.baseChangeRingHom`: the ring homomorphism
  `U_R(L) →+* U_A(A ⊗[R] L)` sending `ι x` to `ι (1 ⊗ x)`.
* `UniversalEnvelopingAlgebra.baseChangeAlgEquiv`: the `A`-algebra isomorphism
  `A ⊗[R] U_R(L) ≃ₐ[A] U_A(A ⊗[R] L)`, `a ⊗ u ↦ a • baseChangeRingHom u`, with inverse
  `ι (a ⊗ x) ↦ a ⊗ ι x`: the enveloping algebra commutes with extension of scalars.

## Main results

* `UniversalEnvelopingAlgebra.baseChangeRingHom_ι`: the characteristic equation on the
  canonical Lie generators.
* `UniversalEnvelopingAlgebra.baseChangeRingHom_unique`: it is the only ring homomorphism with
  these values on the Lie generators and the scalars.
* `UniversalEnvelopingAlgebra.baseChangeRingHom_smul`: the map is `R`-linear, `R` acting
  on the target through `algebraMap R A`.
* `UniversalEnvelopingAlgebra.baseChangeRingHom_mem_center`: central elements map to
  central elements.
* `UniversalEnvelopingAlgebra.baseChangeAlgEquiv_tmul` and
  `UniversalEnvelopingAlgebra.baseChangeAlgEquiv_symm_ι_tmul`: the values of the isomorphism and
  its inverse on pure tensors and on generators.
-/

public section

namespace UniversalEnvelopingAlgebra

open TensorProduct

universe u v w

-- Mathlib does not register the Lie ring of an associative ring as a global instance; the
-- commutator of two elements of an enveloping algebra is written with it below.
attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type u) (A : Type v) (L : Type w)
variable [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]

section Lift

-- `R` acts on `U_A(A ⊗[R] L)` through `A`. Mathlib registers no such `R`-algebra structure, so the
-- lift defining `baseChangeRingHom` and the lemmas proved through it share this local one.
private noncomputable local instance algebraOfBaseChange :
    Algebra R (UniversalEnvelopingAlgebra A (A ⊗[R] L)) :=
  Algebra.compHom _ (algebraMap R A)

private local instance isScalarTowerOfBaseChange :
    IsScalarTower R A (UniversalEnvelopingAlgebra A (A ⊗[R] L)) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The Lie homomorphism `x ↦ ι (1 ⊗ x)` over `R` whose lift is `baseChangeRingHom`. -/
private noncomputable def baseChangeLieHom :
    L →ₗ⁅R⁆ UniversalEnvelopingAlgebra A (A ⊗[R] L) where
  toFun x := ι A ((1 : A) ⊗ₜ[R] x)
  map_add' x y := by rw [tmul_add, map_add]
  map_smul' r x := by
    rw [tmul_smul, ← algebraMap_smul A, map_smul, algebraMap_smul, RingHom.id_apply]
  map_lie' {x y} := by
    rw [← LieHom.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, mul_one]

/-- The ring homomorphism `U_R(L) →+* U_A(A ⊗[R] L)` induced by the Lie homomorphism
`x ↦ ι (1 ⊗ x)`, for a commutative `R`-algebra `A`. It sends `ι x` to `ι (1 ⊗ x)` and
`algebraMap R _ r` to `algebraMap A _ (algebraMap R A r)`; see `baseChangeRingHom_ι` and
`baseChangeRingHom_algebraMap`, and `baseChangeRingHom_unique` for the uniqueness. -/
noncomputable def baseChangeRingHom :
    UniversalEnvelopingAlgebra R L →+*
      UniversalEnvelopingAlgebra A (A ⊗[R] L) :=
  (lift R (baseChangeLieHom R A L)).toRingHom

variable {R A L}

private theorem baseChangeLieHom_apply (x : L) :
    baseChangeLieHom R A L x = ι A ((1 : A) ⊗ₜ[R] x) :=
  rfl

private theorem baseChangeRingHom_apply (u : UniversalEnvelopingAlgebra R L) :
    baseChangeRingHom R A L u = lift R (baseChangeLieHom R A L) u :=
  rfl

/-- `baseChangeRingHom` sends the canonical generator `ι x` to `ι (1 ⊗ x)`. -/
-- `simp`-normal form is `baseChangeRingHom_ι'`, since `simp` unfolds `ι` through `ι_apply`.
theorem baseChangeRingHom_ι (x : L) :
    baseChangeRingHom R A L (ι R x) =
      ι A ((1 : A) ⊗ₜ[R] x) := by
  rw [baseChangeRingHom_apply, lift_ι_apply, baseChangeLieHom_apply]

/-- `baseChangeRingHom` sends the scalar `r` of `U_R(L)` to the scalar `algebraMap R A r`. -/
@[simp]
theorem baseChangeRingHom_algebraMap (r : R) :
    baseChangeRingHom R A L (algebraMap R _ r) =
      algebraMap A _ (algebraMap R A r) := by
  rw [baseChangeRingHom_apply, AlgHom.commutes, IsScalarTower.algebraMap_apply R A]

/-- `baseChangeRingHom` is the only ring homomorphism `U_R(L) →+* U_A(A ⊗[R] L)` sending `ι x`
to `ι (1 ⊗ x)` and the scalar `r` to the scalar `algebraMap R A r`. -/
theorem baseChangeRingHom_unique
    (g : UniversalEnvelopingAlgebra R L →+* UniversalEnvelopingAlgebra A (A ⊗[R] L))
    (hι : ∀ x, g (ι R x) = ι A ((1 : A) ⊗ₜ[R] x))
    (halg : ∀ r, g (algebraMap R _ r) = algebraMap A _ (algebraMap R A r)) :
    g = baseChangeRingHom R A L := by
  have hcomm (r : R) : g (algebraMap R _ r) = algebraMap R _ r :=
    (halg r).trans (IsScalarTower.algebraMap_apply R A _ r).symm
  have h : ({ g with commutes' := hcomm } : _ →ₐ[R] _) = lift R (baseChangeLieHom R A L) :=
    hom_ext R (LieHom.ext fun x => ((hι x).trans (baseChangeLieHom_apply x).symm).trans
      (lift_ι_apply R (baseChangeLieHom R A L) x).symm)
  exact RingHom.ext fun u => congrArg (· u) h

end Lift

variable {R A L}

/-- The `simp`-normal form of `baseChangeRingHom_ι`, stated for the canonical generators as `simp`
writes them: `ι R x` unfolds to `mkAlgHom R L (TensorAlgebra.ι R x)`. -/
@[simp]
theorem baseChangeRingHom_ι' (x : L) :
    baseChangeRingHom R A L
        (mkAlgHom R L (TensorAlgebra.ι R x)) =
      mkAlgHom A (A ⊗[R] L)
        (TensorAlgebra.ι A ((1 : A) ⊗ₜ[R] x)) :=
  baseChangeRingHom_ι x

/-- `baseChangeRingHom` is `R`-linear, `R` acting on `U_A(A ⊗[R] L)` through `algebraMap R A`. -/
@[simp]
theorem baseChangeRingHom_smul (r : R) (u : UniversalEnvelopingAlgebra R L) :
    baseChangeRingHom R A L (r • u) = algebraMap R A r • baseChangeRingHom R A L u := by
  rw [Algebra.smul_def, map_mul, baseChangeRingHom_algebraMap, ← Algebra.smul_def]

/-- **Central elements stay central under extension of scalars.** If `u` is central in `U_R(L)`,
its image under `baseChangeRingHom` is central in `U_A(A ⊗[R] L)`. -/
theorem baseChangeRingHom_mem_center {u : UniversalEnvelopingAlgebra R L}
    (hu : u ∈ Subalgebra.center R (UniversalEnvelopingAlgebra R L)) :
    baseChangeRingHom R A L u ∈
      Subalgebra.center A (UniversalEnvelopingAlgebra A (A ⊗[R] L)) := by
  -- Test centrality on the generators `ι (a ⊗ x) = a • ι (1 ⊗ x)`, where `ι (1 ⊗ x)` is the
  -- image of `ι x`.
  rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    have hx : Commute u (ι R x) := (Subalgebra.mem_center_iff.mp hu (ι R x)).symm
    have hax : a ⊗ₜ[R] x = a • ((1 : A) ⊗ₜ[R] x) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [hax, map_smul, lie_smul, ← baseChangeRingHom_ι, LieRing.of_associative_ring_bracket,
      (hx.map (baseChangeRingHom R A L)).eq, sub_self, smul_zero]
  | add s t hs ht => rw [map_add, lie_add, hs, ht, add_zero]

/-! ### The isomorphism `A ⊗[R] U_R(L) ≃ U_A(A ⊗[R] L)` -/

section Equiv

attribute [local instance] algebraOfBaseChange isScalarTowerOfBaseChange

-- With the file's local Lie ring on `U_R(L)`, the base change `A ⊗[R] U_R(L)` is also a Lie ring
-- by extension of scalars, with a bracket that is not definitionally the commutator. The lift out
-- of `U_A(A ⊗[R] L)` needs the commutator; declared later, this instance is tried first.
private local instance : LieRing (A ⊗[R] UniversalEnvelopingAlgebra R L) :=
  LieRing.ofAssociativeRing

variable (R A L)

/-- The `A`-algebra map `A ⊗[R] U_R(L) → U_A(A ⊗[R] L)`, `a ⊗ u ↦ a • baseChangeRingHom u`. -/
private noncomputable def tensorToBaseChange :
    A ⊗[R] UniversalEnvelopingAlgebra R L →ₐ[A] UniversalEnvelopingAlgebra A (A ⊗[R] L) :=
  Algebra.TensorProduct.lift (Algebra.ofId A _) (lift R (baseChangeLieHom R A L))
    fun a _ => by rw [Algebra.ofId_apply]; exact Algebra.commute_algebraMap_left a _

/-- The base change of `ι`, `a ⊗ x ↦ a ⊗ ι x`, sends brackets to commutators. -/
private theorem baseChange_ι_lie (s t : A ⊗[R] L) :
    (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).toLinearMap.baseChange A ⁅s, t⁆ =
      (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).toLinearMap.baseChange A s *
          (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).toLinearMap.baseChange A t -
        (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).toLinearMap.baseChange A t *
          (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).toLinearMap.baseChange A s := by
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ => rw [add_lie, map_add, h₁, h₂, map_add, add_mul, mul_add]; abel
  | tmul a x =>
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [lie_add, map_add, h₁, h₂, map_add, add_mul, mul_add]; abel
    | tmul b y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.baseChange_tmul,
        LieHom.coe_toLinearMap, LieHom.map_lie, LieRing.of_associative_ring_bracket,
        Algebra.TensorProduct.tmul_mul_tmul, mul_comm b a, tmul_sub]

/-- The `A`-algebra map `U_A(A ⊗[R] L) → A ⊗[R] U_R(L)` lifting the Lie algebra map
`a ⊗ x ↦ a ⊗ ι x`. -/
private noncomputable def baseChangeToTensor :
    UniversalEnvelopingAlgebra A (A ⊗[R] L) →ₐ[A] A ⊗[R] UniversalEnvelopingAlgebra R L :=
  lift A
    { toLinearMap := (ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).toLinearMap.baseChange A
      map_lie' := baseChange_ι_lie R A L _ _ }

private theorem baseChangeToTensor_ι_tmul (a : A) (x : L) :
    baseChangeToTensor R A L (ι A (a ⊗ₜ[R] x)) = a ⊗ₜ[R] ι R x := by
  rw [baseChangeToTensor, lift_ι_apply]
  -- The Lie homomorphism lifted above is a structure literal; it applies as its linear map.
  exact LinearMap.baseChange_tmul _ a x

private theorem tensorToBaseChange_tmul (a : A) (u : UniversalEnvelopingAlgebra R L) :
    tensorToBaseChange R A L (a ⊗ₜ[R] u) = a • baseChangeRingHom R A L u := by
  rw [tensorToBaseChange, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, ← Algebra.smul_def,
    baseChangeRingHom_apply]

/-- **Extension of scalars for universal enveloping algebras.** For a commutative `R`-algebra
`A`, the enveloping algebra of the base change `A ⊗[R] L` is the base change of the enveloping
algebra of `L`: `a ⊗ u ↦ a • baseChangeRingHom u`, with inverse `ι (a ⊗ x) ↦ a ⊗ ι x`. -/
noncomputable def baseChangeAlgEquiv :
    A ⊗[R] UniversalEnvelopingAlgebra R L ≃ₐ[A] UniversalEnvelopingAlgebra A (A ⊗[R] L) :=
  AlgEquiv.ofAlgHom (tensorToBaseChange R A L) (baseChangeToTensor R A L)
    (hom_ext A <| LieHom.ext fun t => by
      induction t using TensorProduct.inductionOn with
      | add s t hs ht =>
        simp only [LieHom.coe_comp, Function.comp_apply, map_add] at hs ht ⊢
        rw [hs, ht]
      | tmul a x =>
        simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.coe_comp,
          AlgHom.coe_id, id_eq]
        rw [baseChangeToTensor_ι_tmul, tensorToBaseChange_tmul, baseChangeRingHom_ι, ← map_smul,
          smul_tmul', smul_eq_mul, mul_one])
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _) <| hom_ext R <| LieHom.ext fun x => by
      simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.coe_comp,
        AlgHom.coe_restrictScalars', Algebra.TensorProduct.includeRight_apply, AlgHom.coe_id,
        id_eq]
      rw [tensorToBaseChange_tmul, one_smul, baseChangeRingHom_ι, baseChangeToTensor_ι_tmul])

variable {R A L}

/-- `baseChangeAlgEquiv` sends `a ⊗ u` to `a • baseChangeRingHom u`. -/
@[simp]
theorem baseChangeAlgEquiv_tmul (a : A) (u : UniversalEnvelopingAlgebra R L) :
    baseChangeAlgEquiv R A L (a ⊗ₜ[R] u) = a • baseChangeRingHom R A L u :=
  tensorToBaseChange_tmul R A L a u

/-- The inverse of `baseChangeAlgEquiv` sends the generator `ι (a ⊗ x)` to `a ⊗ ι x`. -/
theorem baseChangeAlgEquiv_symm_ι_tmul (a : A) (x : L) :
    (baseChangeAlgEquiv R A L).symm (ι A (a ⊗ₜ[R] x)) = a ⊗ₜ[R] ι R x :=
  baseChangeToTensor_ι_tmul R A L a x

/-- The `simp`-normal form of `baseChangeAlgEquiv_symm_ι_tmul`, stated for the canonical
generators as `simp` writes them. -/
@[simp]
theorem baseChangeAlgEquiv_symm_ι_tmul' (a : A) (x : L) :
    (baseChangeAlgEquiv R A L).symm
        (mkAlgHom A (A ⊗[R] L) (TensorAlgebra.ι A (a ⊗ₜ[R] x))) =
      a ⊗ₜ[R] mkAlgHom R L (TensorAlgebra.ι R x) :=
  baseChangeAlgEquiv_symm_ι_tmul a x

end Equiv

end UniversalEnvelopingAlgebra
