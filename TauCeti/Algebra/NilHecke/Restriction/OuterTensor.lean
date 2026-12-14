/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Restriction.Socle
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Coinvariant.TensorProduct
public import TauCeti.Algebra.TensorProduct.External
import Mathlib.LinearAlgebra.Contraction

/-!
# The head of a parabolic nilHecke restriction

The outer tensor product `L(n) ⊠ L(m)` of the coinvariant modules of `NHₙ` and `NHₘ` is the
tensor product of the two coinvariant algebras, on which `NHₙ ⊗ NHₘ` acts factorwise
(`TauCeti.BialgebraModule.tensorPairAction`, the module instance of the scope
`TauCeti.Algebra.TensorProduct.External`). Splitting
the variables into the first `n` and the last `m`
(`TauCeti.PolynomialCoinvariant.toTensorProduct`) maps the coinvariant module of `n + m` strands,
restricted to `NHₙ ⊗ NHₘ`, onto `L(n) ⊠ L(m)`
(`TauCeti.NilHeckeAlgebra.coinvariantToTensorProduct`). This holds over every commutative ring.

Over a field the outer tensor product is simple, because `NHₙ ⊗ NHₘ` acts through all of
`End(L(n)) ⊗ End(L(m)) = End(L(n) ⊗ L(m))`. The restriction has a unique maximal submodule, its
radical, so the kernel of the splitting map is the radical, and the head of the restriction is
`L(n) ⊠ L(m)` (`TauCeti.NilHeckeAlgebra.quotientJacobsonEquivTensorProduct`). This is the
ungraded head statement of Kato's theorem; the grading shift is not treated here.

## Main definitions

* `TauCeti.NilHeckeAlgebra.coinvariantToTensorProduct`: the surjection of the restriction onto
  `L(n) ⊠ L(m)`.
* `TauCeti.NilHeckeAlgebra.quotientJacobsonEquivTensorProduct`: over a field, the head of the
  restriction is isomorphic to `L(n) ⊠ L(m)`.

## Main results

* `TauCeti.NilHeckeAlgebra.toTensorProduct_smul`: splitting the variables is
  `NHₙ ⊗ NHₘ`-linear.
* `TauCeti.NilHeckeAlgebra.instIsSimpleModuleTensorProductPolynomialCoinvariant`: over a field,
  `L(n) ⊠ L(m)` is a simple `NHₙ ⊗ NHₘ`-module.
* `TauCeti.NilHeckeAlgebra.ker_coinvariantToTensorProduct`: over a field, the kernel of the
  splitting map is the radical of the restriction.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11, for Kato's theorem on parabolic restrictions.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial PolynomialCoinvariant
open scoped TensorProduct TauCeti.Algebra.TensorProduct.External

section CommRing

variable {R : Type*} [CommRing R] {n m : ℕ}

/-! ### Splitting the restriction -/

/-- The first block of strands acts on the split coinvariants through the left factor. -/
private theorem toTensorProduct_blockMap_zero_smul (a : NilHeckeAlgebra R n)
    (q : PolynomialCoinvariant R (Fin (n + m))) :
    toTensorProduct R n m (blockMap 0 n (n + m) (by omega) a • q) =
      (a ⊗ₜ[R] (1 : NilHeckeAlgebra R m)) • toTensorProduct R n m q := by
  induction q using induction_on_mk_rename_castAdd_mul with
  | mul p₁ p₂ =>
    have hc := (commute_blockMap (R := R) (a := 0) (b := n) (l := n + m) (by omega) (by omega)
      (by omega) a (polynomialMap R m p₂)).eq
    have h := congrArg (fun z ↦ coinvariantRepresentation R (n + m) z
      (mk R (Fin (n + m)) (rename (Fin.castAdd m) p₁))) hc
    simp only [map_mul, mul_apply_eq_comp,
      coinvariantRepresentation_blockMap_polynomialMap, LinearMap.mulLeft_apply,
      coinvariantRepresentation_blockMap_zero_mk_rename_castAdd] at h
    rw [smul_eq_coinvariantRepresentation, mul_comm, h]
    simp only [map_mul, toTensorProduct_mk_rename_castAdd, toTensorProduct_mk_rename_natAdd,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      Algebra.TensorProduct.External.tmul_smul_tmul, one_smul,
      smul_eq_coinvariantRepresentation, coinvariantRepresentation_mk]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- The last block of strands acts on the split coinvariants through the right factor. -/
private theorem toTensorProduct_blockMap_smul (b : NilHeckeAlgebra R m)
    (q : PolynomialCoinvariant R (Fin (n + m))) :
    toTensorProduct R n m (blockMap n m (n + m) (by omega) b • q) =
      ((1 : NilHeckeAlgebra R n) ⊗ₜ[R] b) • toTensorProduct R n m q := by
  induction q using induction_on_mk_rename_castAdd_mul with
  | mul p₁ p₂ =>
    have hc := (commute_blockMap (R := R) (a := 0) (b := n) (l := n + m) (by omega) (by omega)
      (by omega) (polynomialMap R n p₁) b).eq
    have h := congrArg (fun z ↦ coinvariantRepresentation R (n + m) z
      (mk R (Fin (n + m)) (rename (Fin.natAdd n) p₂))) hc
    simp only [map_mul, mul_apply_eq_comp,
      coinvariantRepresentation_blockMap_zero_polynomialMap, LinearMap.mulLeft_apply,
      coinvariantRepresentation_blockMap_mk_rename_natAdd] at h
    rw [smul_eq_coinvariantRepresentation, ← h]
    simp only [map_mul, toTensorProduct_mk_rename_castAdd, toTensorProduct_mk_rename_natAdd,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      Algebra.TensorProduct.External.tmul_smul_tmul, one_smul,
      smul_eq_coinvariantRepresentation, coinvariantRepresentation_mk]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- **Splitting the variables is `NHₙ ⊗ NHₘ`-linear.** The splitting of the coinvariants of
`n + m` variables intertwines the restriction to `NHₙ ⊗ NHₘ` with the factorwise action on
`L(n) ⊠ L(m)`. -/
theorem toTensorProduct_smul (z : NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R m)
    (q : PolynomialCoinvariant R (Fin (n + m))) :
    toTensorProduct R n m (z • q) = z • toTensorProduct R n m q := by
  induction z using TensorProduct.inductionOn generalizing q with
  | tmul a b =>
    have hab : a ⊗ₜ[R] b =
        (a ⊗ₜ[R] (1 : NilHeckeAlgebra R m)) * ((1 : NilHeckeAlgebra R n) ⊗ₜ[R] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [tensorProduct_smul_eq_concat_smul, concat_tmul, mul_smul,
      toTensorProduct_blockMap_zero_smul, toTensorProduct_blockMap_smul, ← mul_smul, ← hab]
  | add z w hz hw => rw [add_smul, map_add, hz, hw, add_smul]

variable (R n m) in
/-- **The restriction maps onto the outer tensor product.** Splitting the variables is an
`NHₙ ⊗ NHₘ`-linear map from the coinvariant module of `n + m` strands, restricted to
`NHₙ ⊗ NHₘ`, to `L(n) ⊠ L(m)`. -/
def coinvariantToTensorProduct :
    PolynomialCoinvariant R (Fin (n + m)) →ₗ[NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R m]
      PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m) where
  toFun := toTensorProduct R n m
  map_add' := map_add _
  map_smul' := toTensorProduct_smul

/-- The map onto the outer tensor product splits the variables. -/
@[simp]
theorem coinvariantToTensorProduct_apply (q : PolynomialCoinvariant R (Fin (n + m))) :
    coinvariantToTensorProduct R n m q = toTensorProduct R n m q :=
  (rfl)

/-- The map onto the outer tensor product is surjective. -/
theorem coinvariantToTensorProduct_surjective :
    Function.Surjective (coinvariantToTensorProduct R n m) :=
  toTensorProduct_surjective

end CommRing

/-! ### The head over a field -/

section Field

variable {K : Type*} [Field K] {n m : ℕ}

/-- Over a field, `NHₙ ⊗ NHₘ` acts on `L(n) ⊠ L(m)` through all of its linear endomorphisms. -/
theorem tensorPairAction_surjective :
    Function.Surjective (BialgebraModule.tensorPairAction (A := NilHeckeAlgebra K n)
      (B := NilHeckeAlgebra K m) K (PolynomialCoinvariant K (Fin n))
      (PolynomialCoinvariant K (Fin m))) := by
  intro φ
  obtain ⟨t, rfl⟩ := (homTensorHomEquiv K (PolynomialCoinvariant K (Fin n))
    (PolynomialCoinvariant K (Fin m)) (PolynomialCoinvariant K (Fin n))
    (PolynomialCoinvariant K (Fin m))).surjective φ
  induction t using TensorProduct.inductionOn with
  | tmul f g =>
    obtain ⟨a, rfl⟩ := coinvariantRepresentation_surjective f
    obtain ⟨b, rfl⟩ := coinvariantRepresentation_surjective g
    exact ⟨a ⊗ₜ b, TensorProduct.ext' fun p q ↦ by simp⟩
  | add s t hs ht =>
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ht
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩

/-- **The outer tensor product of coinvariant modules is simple.** Over a field, `L(n) ⊠ L(m)`
is a simple `NHₙ ⊗ NHₘ`-module. -/
instance instIsSimpleModuleTensorProductPolynomialCoinvariant :
    IsSimpleModule (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
      (PolynomialCoinvariant K (Fin n) ⊗[K] PolynomialCoinvariant K (Fin m)) := by
  have : Nontrivial (PolynomialCoinvariant K (Fin n) ⊗[K] PolynomialCoinvariant K (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := K) (by
      simp [Module.finrank_tensorProduct, finrank_eq_factorial, Nat.factorial_pos])
  -- Every vector is moved to every other by a linear endomorphism, hence by `NHₙ ⊗ NHₘ`.
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, fun v hv w ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := IsSimpleModule.toSpanSingleton_surjective
    (Module.End K (PolynomialCoinvariant K (Fin n) ⊗[K] PolynomialCoinvariant K (Fin m))) hv w
  obtain ⟨z, rfl⟩ := tensorPairAction_surjective φ
  exact ⟨z, hφ⟩

/-- **The kernel of the splitting map is the radical.** Over a field, the kernel of the map from
the restriction to `NHₙ ⊗ NHₘ` of the coinvariant module of `n + m` strands onto `L(n) ⊠ L(m)` is
the radical of the restriction. -/
theorem ker_coinvariantToTensorProduct :
    LinearMap.ker (coinvariantToTensorProduct K n m) =
      Module.jacobson (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
        (PolynomialCoinvariant K (Fin (n + m))) := by
  have hker : IsCoatom (LinearMap.ker (coinvariantToTensorProduct K n m)) := by
    rw [← isSimpleModule_iff_isCoatom]
    exact IsSimpleModule.congr ((coinvariantToTensorProduct K n m).quotKerEquivOfSurjective
      coinvariantToTensorProduct_surjective)
  exact (hker.le_iff_eq isCoatom_jacobson_tensorProduct.1 |>.mp
    (le_jacobson_tensorProduct_iff.mpr hker.1)).symm

variable (K n m) in
/-- **The head of a parabolic restriction is the outer tensor product.** Over a field, the head of
the coinvariant module of `n + m` strands, restricted to `NHₙ ⊗ NHₘ`, is `L(n) ⊠ L(m)`. -/
def quotientJacobsonEquivTensorProduct :
    (PolynomialCoinvariant K (Fin (n + m)) ⧸
        Module.jacobson (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
          (PolynomialCoinvariant K (Fin (n + m)))) ≃ₗ[NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m]
      PolynomialCoinvariant K (Fin n) ⊗[K] PolynomialCoinvariant K (Fin m) :=
  (Submodule.quotEquivOfEq _ _ ker_coinvariantToTensorProduct.symm).trans
    ((coinvariantToTensorProduct K n m).quotKerEquivOfSurjective
      coinvariantToTensorProduct_surjective)

/-- The head isomorphism splits the variables of a representative. -/
@[simp]
theorem quotientJacobsonEquivTensorProduct_mk (q : PolynomialCoinvariant K (Fin (n + m))) :
    quotientJacobsonEquivTensorProduct K n m (Submodule.Quotient.mk q) =
      toTensorProduct K n m q :=
  (rfl)

end Field

end TauCeti.NilHeckeAlgebra
