/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Restriction.OuterTensor
public import TauCeti.Algebra.NilHecke.Coinvariant.Duality
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# The socle of a parabolic nilHecke restriction

Transposing the splitting map under the Poincaré pairings embeds the outer tensor product
of the two smaller coinvariant modules into the coinvariant module on all strands.
Over a field its image is the simple socle of the restriction. The construction works
over arbitrary commutative rings, without dividing by factorials.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11, for Kato's theorem on parabolic restriction.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial PolynomialCoinvariant MulOpposite
open scoped TensorProduct TauCeti.Algebra.TensorProduct.External

variable {R : Type*} [CommRing R] {n m : ℕ}

-- These are the Poincaré pairings already constructed on the coinvariant algebras.
local notation "P" l => LinearMap.compr₂
  (LinearMap.mul R (PolynomialCoinvariant R (Fin l)))
  (PolynomialCoinvariant.longestDemazure R l)

variable (R n m) in
/-- The tensor product of the Poincaré pairings on the two coinvariant algebras. -/
def outerCoinvariantPairing : LinearMap.BilinForm R
    (PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m)) :=
  LinearMap.BilinForm.tmul (P n) (P m)

/-- On pure tensors the pairing is the product of the two integrals. -/
@[simp]
theorem outerCoinvariantPairing_tmul (p p' : PolynomialCoinvariant R (Fin n))
    (q q' : PolynomialCoinvariant R (Fin m)) :
    outerCoinvariantPairing R n m (p ⊗ₜ q) (p' ⊗ₜ q') =
      PolynomialCoinvariant.longestDemazure R m (q * q') *
        PolynomialCoinvariant.longestDemazure R n (p * p') := (rfl)

/-- The tensor Poincaré pairing is perfect over every commutative ring. -/
instance isPerfPair_outerCoinvariantPairing : (outerCoinvariantPairing R n m).IsPerfPair := by
  let e := (TensorProduct.congr (P n).toPerfPair (P m).toPerfPair).trans
    (TensorProduct.dualDistribEquiv R (PolynomialCoinvariant R (Fin n))
      (PolynomialCoinvariant R (Fin m)))
  have he : (outerCoinvariantPairing R n m) = e.toLinearMap := by
    apply TensorProduct.ext'
    intro p q
    apply TensorProduct.ext'
    intro p' q'
    simp [e, outerCoinvariantPairing]
  rw [he]
  exact LinearMap.IsPerfPair.of_bijective _ e.bijective

/-- Reflection gives the adjoint on each factor of the outer tensor product. -/
theorem outerCoinvariantPairing_tmul_smul
    (a : NilHeckeAlgebra R n) (b : NilHeckeAlgebra R m)
    (u v : PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m)) :
    outerCoinvariantPairing R n m ((a ⊗ₜ[R] b) • u) v =
      outerCoinvariantPairing R n m u
        ((unop (reverseOpEquiv R n a) ⊗ₜ[R] unop (reverseOpEquiv R m b)) • v) := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [smul_add, map_add, LinearMap.add_apply, hu, hu']
  | tmul p q =>
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' => simp only [smul_add, map_add, hv, hv']
    | tmul p' q' =>
      simp only [Algebra.TensorProduct.External.tmul_smul_tmul,
        outerCoinvariantPairing_tmul, longestDemazure_smul_mul]

variable (R n m) in
/-- The transpose of the splitting map with respect to the Poincaré pairings. -/
def splitBlocksTranspose :
    (PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m)) →ₗ[R]
      PolynomialCoinvariant R (Fin (n + m)) :=
  (P (n + m)).toPerfPair.symm.toLinearMap ∘ₗ
    (splitBlocks R n m).toLinearMap.dualMap ∘ₗ outerCoinvariantPairing R n m

/-- The transpose is characterized by integration against arbitrary coinvariant classes. -/
theorem longestDemazure_splitBlocksTranspose_mul
    (u : PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m))
    (q : PolynomialCoinvariant R (Fin (n + m))) :
    PolynomialCoinvariant.longestDemazure R (n + m) (splitBlocksTranspose R n m u * q) =
      outerCoinvariantPairing R n m u (splitBlocks R n m q) := by
  exact LinearMap.congr_fun ((P (n + m)).apply_symm_toPerfPair_self
    ((splitBlocks R n m).toLinearMap.dualMap (outerCoinvariantPairing R n m u))) q

/-- The transpose of the surjective splitting map is injective. -/
theorem splitBlocksTranspose_injective : Function.Injective (splitBlocksTranspose R n m) :=
  (P (n + m)).toPerfPair.symm.injective.comp
    ((LinearMap.dualMap_injective_of_surjective splitBlocks_surjective).comp
      (LinearMap.IsPerfPair.bijective_left (outerCoinvariantPairing R n m)).injective)

private theorem splitBlocksTranspose_tmul_smul (a : NilHeckeAlgebra R n)
    (b : NilHeckeAlgebra R m)
    (u : PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m)) :
    splitBlocksTranspose R n m ((a ⊗ₜ[R] b) • u) =
      (a ⊗ₜ[R] b) • splitBlocksTranspose R n m u := by
  apply (P (n + m)).toPerfPair.injective
  apply LinearMap.ext
  intro q
  simp only [LinearMap.toPerfPair_apply, LinearMap.compr₂_apply, LinearMap.mul_apply']
  calc
    _ = outerCoinvariantPairing R n m ((a ⊗ₜ[R] b) • u) (splitBlocks R n m q) :=
      longestDemazure_splitBlocksTranspose_mul _ _
    _ = outerCoinvariantPairing R n m u
        ((unop (reverseOpEquiv R n a) ⊗ₜ[R] unop (reverseOpEquiv R m b)) •
          splitBlocks R n m q) := outerCoinvariantPairing_tmul_smul _ _ _ _
    _ = outerCoinvariantPairing R n m u (splitBlocks R n m
        ((unop (reverseOpEquiv R n a) ⊗ₜ[R] unop (reverseOpEquiv R m b)) • q)) := by
      rw [splitBlocks_smul]
    _ = PolynomialCoinvariant.longestDemazure R (n + m)
        (splitBlocksTranspose R n m u *
          ((unop (reverseOpEquiv R n a) ⊗ₜ[R] unop (reverseOpEquiv R m b)) • q)) :=
      (longestDemazure_splitBlocksTranspose_mul _ _).symm
    _ = _ := by
      simpa only [tensorProduct_smul_eq_concat_smul, reverseOpEquiv_concat_tmul, unop_op]
        using (longestDemazure_smul_mul (concat n m (a ⊗ₜ[R] b))
          (splitBlocksTranspose R n m u) q).symm

variable (R n m) in
/-- The transpose of the splitting map as a map of modules over the two nilHecke blocks. -/
def splitBlocksTransposeLinearMap :
    (PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m))
      →ₗ[NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R m]
        PolynomialCoinvariant R (Fin (n + m)) :=
  Algebra.TensorProduct.linearMapOfFactors _ (splitBlocksTranspose R n m)
    (fun a u ↦ splitBlocksTranspose_tmul_smul a 1 u)
    (fun b u ↦ splitBlocksTranspose_tmul_smul 1 b u)

/-- Forgetting the block action recovers the Poincaré transpose. -/
@[simp]
theorem splitBlocksTransposeLinearMap_apply
    (u : PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m)) :
    splitBlocksTransposeLinearMap R n m u = splitBlocksTranspose R n m u := by
  rw [splitBlocksTransposeLinearMap, Algebra.TensorProduct.linearMapOfFactors_apply]

/-- The module transpose is injective over every commutative coefficient ring. -/
theorem splitBlocksTransposeLinearMap_injective :
    Function.Injective (splitBlocksTransposeLinearMap R n m) := by
  simpa only [Function.Injective, splitBlocksTransposeLinearMap_apply] using
    (splitBlocksTranspose_injective (R := R) (n := n) (m := m))

variable {K : Type*} [Field K]

/-- **The Poincaré transpose has image the socle.** The image is simple and hence equals
the unique simple submodule of the parabolic restriction. -/
theorem range_splitBlocksTransposeLinearMap :
    LinearMap.range (splitBlocksTransposeLinearMap K n m) =
      socle (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
        (PolynomialCoinvariant K (Fin (n + m))) := by
  let e := LinearEquiv.ofInjective (splitBlocksTransposeLinearMap K n m)
    (splitBlocksTransposeLinearMap_injective (R := K))
  have hs := e.isSimpleModule_iff.mp (isSimpleModule_outerTensor (K := K) (n := n) (m := m))
  exact (isSimpleModule_iff_isAtom.mp (isSimpleModule_socle_tensorProduct (K := K))).le_iff_eq
    (isSimpleModule_iff_isAtom.mp hs).ne_bot |>.mp (le_socle hs)

/-- **The socle of a parabolic nilHecke restriction is the outer tensor product.**
This is the ungraded identification, with inverse given by the Poincaré transpose of the
splitting map. -/
def socleEquivTensorProduct (K : Type*) [Field K] (n m : ℕ) :
    socle (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
        (PolynomialCoinvariant K (Fin (n + m)))
      ≃ₗ[NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m]
        PolynomialCoinvariant K (Fin n) ⊗[K] PolynomialCoinvariant K (Fin m) :=
  (LinearEquiv.ofEq _ _ range_splitBlocksTransposeLinearMap.symm).trans
    (LinearEquiv.ofInjective (splitBlocksTransposeLinearMap K n m)
      (splitBlocksTransposeLinearMap_injective (R := K))).symm

/-- The inverse socle identification is the Poincaré transpose. -/
@[simp]
theorem coe_socleEquivTensorProduct_symm
    (u : PolynomialCoinvariant K (Fin n) ⊗[K] PolynomialCoinvariant K (Fin m)) :
    ((socleEquivTensorProduct K n m).symm u : PolynomialCoinvariant K (Fin (n + m))) =
      splitBlocksTranspose K n m u := by
  simp [socleEquivTensorProduct, LinearEquiv.ofInjective_apply]

/-- Transposing the tensor associated to a socle vector recovers that vector. -/
@[simp]
theorem splitBlocksTranspose_socleEquivTensorProduct
    (q : socle (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
      (PolynomialCoinvariant K (Fin (n + m)))) :
    splitBlocksTranspose K n m (socleEquivTensorProduct K n m q) = q := by
  rw [← coe_socleEquivTensorProduct_symm, LinearEquiv.symm_apply_apply]

end TauCeti.NilHeckeAlgebra
