/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Ramification
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Dual
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.RestrictScalars
import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
import TauCeti.RingTheory.TotallySplit
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Pure q-difference normal forms

For a rational slope `a / r` with `r : ℕ+`, fixing a root `p^r = q` and restricting scalars
from the ramified extension `Ramified 𝕜 r` to `meromorphicGerms 𝕜 0` on the rank-one system
`Y(pu) = c u^(-a) Y(u)` yields the pure normal form `E(r, a, c)`. We compute its rank `r` and
determinant order `-a`, identify its dual `E(r, -a, c⁻¹)` and twist by rank-one integral-slope
modules, construct parameter-change isomorphisms `E(r, a, c₁) ≅ E(r, a, c₂)` when
`c₂ = c₁ p^k η^a`, and split its ramified base change into rank-one pieces.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque 355 (2013), §2.2.2.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) 16 (2007), Proposition 1.3 and Corollaries 1.5–1.7.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory TensorProduct ChangeOfRings TauCeti.FrobeniusModuleCat
open scoped Matrix ChangeOfRings

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace TauCeti.meromorphicGerms

section PureNormalForm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

local notation "K" => meromorphicGerms 𝕜 0

private theorem ramifiedConst_ne_zero (r : ℕ+) (c : 𝕜ˣ) :
    algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (c : 𝕜)) ≠ 0 := fun hz ↦
  c.ne_zero <| (algebraMap 𝕜 K).injective <|
    (algebraMap K (Ramified 𝕜 r)).injective (by simpa only [map_zero] using hz)

/-- The rank-one Frobenius module `Y(pu) = c u^(-a) Y(u)` over `Ramified 𝕜 r`. -/
@[expose]
def ramifiedRankOne (r : ℕ+) (p : 𝕜ˣ) (a : ℤ) (c : 𝕜ˣ) :
    FrobeniusModuleCat
      ((Ramified.rescale 𝕜 r p : Ramified 𝕜 r ≃+* Ramified 𝕜 r) :
        Ramified 𝕜 r →+* Ramified 𝕜 r) :=
  let F : ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r) ≃ₛₗ[
      ((Ramified.rescale 𝕜 r p : Ramified 𝕜 r ≃+* Ramified 𝕜 r) :
        Ramified 𝕜 r →+* Ramified 𝕜 r)]
      ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r) :=
    { toFun := fun x ↦ algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (c⁻¹ : 𝕜ˣ)) *
        Ramified.parameter 𝕜 r ^ a * Ramified.rescale 𝕜 r p x
      invFun := fun y ↦ (Ramified.rescale 𝕜 r p).symm
        (algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (c : 𝕜)) *
          Ramified.parameter 𝕜 r ^ (-a) * y)
      map_add' := fun _ _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ by simp only [RingHom.coe_coe, smul_eq_mul, map_mul]; ring
      left_inv := fun x ↦ (congrArg (Ramified.rescale 𝕜 r p).symm <| by
        simp only [Units.val_inv_eq_inv_val, map_inv₀, zpow_neg]
        field_simp [ramifiedConst_ne_zero r c, Ramified.parameter_ne_zero 𝕜 r]).trans
        ((Ramified.rescale 𝕜 r p).symm_apply_apply x)
      right_inv := fun y ↦ by
        dsimp only
        rw [(Ramified.rescale 𝕜 r p).apply_symm_apply]
        simp only [Units.val_inv_eq_inv_val, map_inv₀, zpow_neg]
        field_simp [ramifiedConst_ne_zero r c, Ramified.parameter_ne_zero 𝕜 r] }
  letI := ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_toLinearMap
    (Ramified.rescale 𝕜 r p) F
  ofFrobenius (ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r)) F.toLinearMap

/-- The underlying module of `ramifiedRankOne r p a c` is `Ramified 𝕜 r`. -/
theorem ramifiedRankOne_carrier (r : ℕ+) (p : 𝕜ˣ) (a : ℤ) (c : 𝕜ˣ) :
    (ramifiedRankOne r p a c).carrier = ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r) := rfl

/-- Action of the Frobenius operator on `ramifiedRankOne r p a c`. -/
@[simp]
theorem ramifiedRankOne_frobenius (r : ℕ+) (p : 𝕜ˣ) (a : ℤ) (c : 𝕜ˣ) (x : Ramified 𝕜 r) :
    (ramifiedRankOne r p a c).frobenius x =
      algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (c⁻¹ : 𝕜ˣ)) *
        Ramified.parameter 𝕜 r ^ a * Ramified.rescale 𝕜 r p x := by
  dsimp only [ramifiedRankOne]
  rw [frobenius_ofFrobenius]
  -- Evaluate the `toFun` field of the underlying linear equivalence on `x`.
  rfl

/-- The pure rational-slope normal form `E(r, a, c)` obtained by restricting scalars from
`Ramified 𝕜 r` to `meromorphicGerms 𝕜 0` on `ramifiedRankOne r p a c`. -/
@[expose]
def pureNormalForm (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) :
    FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K) :=
  (restrictScalars (algebraMap K (Ramified 𝕜 r))
    (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).obj (ramifiedRankOne r p a c)

/-- Underlying `K`-linear identification
`(pureNormalForm q r p hp a c).carrier ≃ₗ[K] Ramified 𝕜 r`. -/
@[expose]
def pureNormalFormCarrierEquiv (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ)
    (c : 𝕜ˣ) :
    (pureNormalForm q r p hp a c).carrier ≃ₗ[K] Ramified 𝕜 r :=
  (((restrictScalarsCompForgetIso (algebraMap K (Ramified 𝕜 r))
      (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).app (ramifiedRankOne r p a c)) ≪≫
    ModuleCat.restrictScalarsAlgebraMapIso (R := K) (S := Ramified 𝕜 r) _).toLinearEquiv

/-- `pureNormalFormCarrierEquiv` agrees on elements with `restrictScalarsCompForgetIso`. -/
theorem pureNormalFormCarrierEquiv_apply_eq (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) (y : (pureNormalForm q r p hp a c).carrier) :
    pureNormalFormCarrierEquiv q r p hp a c y =
      (restrictScalarsCompForgetIso (algebraMap K (Ramified 𝕜 r))
        (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).hom.app (ramifiedRankOne r p a c) y :=
  ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := K) (S := Ramified 𝕜 r) (Ramified 𝕜 r) _

/-- `pureNormalFormCarrierEquiv` intertwines the Frobenius of `E(r, a, c)` and
`ramifiedRankOne`. -/
theorem pureNormalFormCarrierEquiv_frobenius (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) (x : (pureNormalForm q r p hp a c).carrier) :
    pureNormalFormCarrierEquiv q r p hp a c ((pureNormalForm q r p hp a c).frobenius x) =
      (ramifiedRankOne r p a c).frobenius (pureNormalFormCarrierEquiv q r p hp a c x) := by
  rw [pureNormalFormCarrierEquiv_apply_eq, pureNormalFormCarrierEquiv_apply_eq]
  exact restrictScalarsCompForgetIso_hom_app_frobenius (algebraMap K (Ramified 𝕜 r))
    (Ramified.algebraMap_comp_rescale 𝕜 r p hp) (ramifiedRankOne r p a c) x

/-- Inverse compatibility of `pureNormalFormCarrierEquiv` with the Frobenius operators. -/
theorem pureNormalFormCarrierEquiv_symm_frobenius (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) (y : Ramified 𝕜 r) :
    (pureNormalFormCarrierEquiv q r p hp a c).symm ((ramifiedRankOne r p a c).frobenius y) =
      (pureNormalForm q r p hp a c).frobenius
        ((pureNormalFormCarrierEquiv q r p hp a c).symm y) := by
  let e := pureNormalFormCarrierEquiv q r p hp a c
  exact e.injective <| (e.apply_symm_apply _).trans <|
    (congrArg (ramifiedRankOne r p a c).frobenius (e.apply_symm_apply y).symm).trans
      (pureNormalFormCarrierEquiv_frobenius q r p hp a c (e.symm y)).symm

section CompleteBase
variable [CompleteSpace 𝕜]

/-- The standard `K`-basis `1, u, ..., u^(r-1)` of `pureNormalForm q r p hp a c`. -/
@[expose]
def pureNormalFormBasis (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) :
    Module.Basis (Fin r) K (pureNormalForm q r p hp a c).carrier :=
  (Ramified.basis 𝕜 r).map (pureNormalFormCarrierEquiv q r p hp a c).symm

/-- Under `pureNormalFormCarrierEquiv`, the `j`-th basis vector is `u ^ j`. -/
@[simp]
theorem pureNormalFormCarrierEquiv_pureNormalFormBasis (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) (j : Fin r) :
    pureNormalFormCarrierEquiv q r p hp a c (pureNormalFormBasis q r p hp a c j) =
      Ramified.parameter 𝕜 r ^ (j : ℕ) := by
  rw [pureNormalFormBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Ramified.basis_apply]

instance (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) :
    Module.Finite K (pureNormalForm q r p hp a c).carrier :=
  Module.Finite.of_basis (pureNormalFormBasis q r p hp a c)

instance (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) :
    Module.Projective K (pureNormalForm q r p hp a c).carrier :=
  Module.Projective.of_basis (pureNormalFormBasis q r p hp a c)

/-- The pure normal form `E(r, a, c)` has rank `r` over `meromorphicGerms 𝕜 0`. -/
theorem finrank_pureNormalForm (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ)
    (c : 𝕜ˣ) :
    Module.finrank K (pureNormalForm q r p hp a c).carrier = (r : ℕ) := by
  rw [Module.finrank_eq_card_basis (pureNormalFormBasis q r p hp a c), Fintype.card_fin]

/-- The permutation of `Fin r` given by adding `a mod r`. -/
@[expose]
def shiftModPerm (r : ℕ+) (a : ℤ) : Equiv.Perm (Fin r) :=
  haveI : NeZero (r : ℕ) := ⟨r.ne_zero⟩
  Equiv.addLeft ⟨(a % (r : ℤ)).toNat, by
    have hr : (0 : ℤ) < (r : ℕ) := Int.natCast_pos.mpr r.pos
    have _ := Int.emod_lt_of_pos a hr
    omega⟩

/-- The integer value of `shiftModPerm r a j` is `(a + j) % r`. -/
theorem val_shiftModPerm (r : ℕ+) (a : ℤ) (j : Fin r) :
    ((shiftModPerm r a j : ℕ) : ℤ) = (a + (j : ℤ)) % (r : ℤ) := by
  have hr : (0 : ℤ) < (r : ℕ) := Int.natCast_pos.mpr r.pos
  rw [shiftModPerm, Equiv.coe_addLeft, Fin.val_add, Int.natCast_emod, Nat.cast_add,
    Int.toNat_of_nonneg (Int.emod_nonneg a hr.ne'), Int.emod_add_emod]

/-- Action of the Frobenius operator of `E(r, a, c)` on `pureNormalFormBasis`. -/
theorem frobenius_pureNormalFormBasis (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) (j : Fin r) :
    (pureNormalForm q r p hp a c).frobenius (pureNormalFormBasis q r p hp a c j) =
      (((c⁻¹ * p ^ (j : ℕ) : 𝕜ˣ) : 𝕜) • coordinate (0 : 𝕜) ^ ((a + (j : ℤ)) / (r : ℤ))) •
        pureNormalFormBasis q r p hp a c (shiftModPerm r a j) := by
  apply (pureNormalFormCarrierEquiv q r p hp a c).injective
  rw [pureNormalFormCarrierEquiv_frobenius, map_smul,
    pureNormalFormCarrierEquiv_pureNormalFormBasis,
    pureNormalFormCarrierEquiv_pureNormalFormBasis, ramifiedRankOne_frobenius]
  have hu : Ramified.parameter 𝕜 r ^ (a + (j : ℤ)) =
      algebraMap K (Ramified 𝕜 r) (coordinate (0 : 𝕜) ^ ((a + (j : ℤ)) / (r : ℤ))) *
        Ramified.parameter 𝕜 r ^ (shiftModPerm r a j : ℕ) := by
    conv_lhs => rw [show a + (j : ℤ) = ((r : ℕ) : ℤ) * ((a + (j : ℤ)) / (r : ℤ)) +
      ((shiftModPerm r a j : ℕ) : ℤ) from
      by rw [val_shiftModPerm]; exact (Int.mul_ediv_add_emod _ _).symm]
    rw [zpow_add₀ (Ramified.parameter_ne_zero 𝕜 r), zpow_mul, zpow_natCast,
      Ramified.parameter_pow, ← map_zpow₀, zpow_natCast]
  rw [map_pow, Ramified.rescale_parameter, mul_pow, ← map_pow, ← map_pow,
    show algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (c⁻¹ : 𝕜ˣ)) * Ramified.parameter 𝕜 r ^ a *
        (algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K ((p : 𝕜) ^ (j : ℕ))) *
          Ramified.parameter 𝕜 r ^ (j : ℕ)) =
      algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (c⁻¹ * p ^ (j : ℕ) : 𝕜ˣ)) *
        Ramified.parameter 𝕜 r ^ (a + (j : ℤ)) by
      rw [zpow_add₀ (Ramified.parameter_ne_zero 𝕜 r), zpow_natCast, Units.val_mul,
        Units.val_pow_eq_pow_val, map_mul, map_mul]
      ring,
    hu, Algebra.smul_def, Algebra.smul_def, map_mul]
  ring

private theorem det_inv_systemMatrix_pureNormalForm (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) :
    ((((((pureNormalForm q r p hp a c).systemMatrix
        (pureNormalFormBasis q r p hp a c))⁻¹ : GL (Fin r) K) :
          Matrix (Fin r) (Fin r) K).det)) =
      Equiv.Perm.sign (shiftModPerm r a) • ∏ j : Fin r,
        (((c⁻¹ * p ^ (j : ℕ) : 𝕜ˣ) : 𝕜) • coordinate 0 ^ ((a + (j : ℤ)) / (r : ℤ))) := by
  let M := pureNormalForm q r p hp a c
  let b := pureNormalFormBasis q r p hp a c
  let w : Fin r → K := fun j ↦
    ((c⁻¹ * p ^ (j : ℕ) : 𝕜ˣ) : 𝕜) • coordinate 0 ^ ((a + (j : ℤ)) / (r : ℤ))
  have hinv : ∀ i j, (((M.systemMatrix b)⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) i j =
      if i = shiftModPerm r a j then w j else 0 := fun i j ↦ by
    have hc := congrArg (b.coord i)
      ((M.frobenius_basis b j).symm.trans (frobenius_pureNormalFormBasis q r p hp a c j))
    rw [map_sum] at hc
    dsimp only [b] at hc
    simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      eq_comm] at hc
    exact hc
  rw [Matrix.det_apply]
  refine (Finset.sum_eq_single (shiftModPerm r a) (fun τ _ hτ ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  · obtain ⟨j, hj⟩ : ∃ j, τ j ≠ shiftModPerm r a j := by
      by_contra hall
      push Not at hall
      exact hτ (Equiv.ext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [hinv]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj), smul_zero]
  · exact congrArg (Equiv.Perm.sign (shiftModPerm r a) • ·) <| Finset.prod_congr rfl fun j _ ↦
      by rw [hinv]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- The determinant of the system matrix (the matrix `A` of `Y(qz) = A Y(z)` in
`pureNormalFormBasis`) of `E(r, a, c)` has meromorphic order `-a`. -/
theorem order_det_systemMatrix_pureNormalForm (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) :
    order (((pureNormalForm q r p hp a c).systemMatrix
        (pureNormalFormBasis q r p hp a c) : Matrix (Fin r) (Fin r) K).det) = -a := by
  let A := (pureNormalForm q r p hp a c).systemMatrix (pureNormalFormBasis q r p hp a c)
  let w : Fin r → K := fun j ↦
    ((c⁻¹ * p ^ (j : ℕ) : 𝕜ˣ) : 𝕜) • coordinate 0 ^ ((a + (j : ℤ)) / (r : ℤ))
  have hord_inv : order ((A⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K).det = a := by
    rw [det_inv_systemMatrix_pureNormalForm q r p hp a c]
    obtain ⟨s, hs, hseq⟩ : ∃ s : 𝕜, s ≠ 0 ∧
        Equiv.Perm.sign (shiftModPerm r a) • ∏ j : Fin r, w j = s • ∏ j : Fin r, w j := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (shiftModPerm r a)) with h | h
      · exact ⟨1, one_ne_zero, by simp [h]⟩
      · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simp [h]⟩
    rw [hseq, order_smul_of_ne_zero hs, order_prod]
    have hw : ∀ j : Fin r, order (w j) = ((a + (j : ℤ)) / (r : ℤ) : ℤ) := fun j ↦ by
      dsimp only [w]
      rw [order_smul_of_ne_zero (Units.ne_zero _), order_coordinate_zpow]
    simp_rw [hw]
    norm_cast
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (a + (i : ℤ)) / (r : ℤ)) r]
    exact Int.sum_range_add_ediv a r.pos
  have hadd := congrArg order <| show (A : Matrix (Fin r) (Fin r) K).det *
      ((A⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K).det = 1 by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [order_mul, hord_inv, order_one] at hadd
  cases h : order (A : Matrix (Fin r) (Fin r) K).det with
  | top => simp [h] at hadd
  | coe m =>
    rw [h] at hadd
    exact congrArg ((↑) : ℤ → WithTop ℤ) <| eq_neg_of_add_eq_zero_left <|
      WithTop.coe_inj.mp (by simpa [WithTop.coe_add] using hadd)

private def ramifiedDualPairing (r : ℕ+) :
    Ramified 𝕜 r →ₗ[K] Module.Dual K (Ramified 𝕜 r) where
  toFun x := ((Ramified.basis 𝕜 r).coord 0).comp (LinearMap.mulLeft K x)
  map_add' _ _ := by ext y; simp [add_mul]
  map_smul' _ _ := by ext y; simp

private theorem fin_add_shift_eq_zero_or_eq_iff (r : ℕ+) (i t : Fin r) :
    let j : ℕ := if (i : ℕ) = 0 then 0 else (r : ℕ) - i
    ((t : ℕ) + j = 0 ∨ (t : ℕ) + j = r) ↔ t = i := by
  intro j
  have ht := t.isLt
  have hi := i.isLt
  constructor
  · rintro (h0 | hr)
    · apply Fin.ext
      dsimp only [j] at h0
      split_ifs at h0 with hi0 <;> omega
    · apply Fin.ext
      dsimp only [j] at hr
      split_ifs at hr with hi0 <;> omega
  · rintro rfl
    by_cases ht0 : (t : ℕ) = 0
    · left
      simp only [j, ht0, ↓reduceIte]
    · right
      simp only [j, ht0, ↓reduceIte]
      omega

private theorem ramifiedDualPairing_injective (r : ℕ+) :
    Function.Injective (ramifiedDualPairing (𝕜 := 𝕜) r) :=
  (injective_iff_map_eq_zero _).mpr fun x hx ↦ (Ramified.basis 𝕜 r).ext_elem fun i ↦ by
    let b := Ramified.basis 𝕜 r
    let j : Fin r := ⟨if (i : ℕ) = 0 then 0 else r - i, by split_ifs <;> omega⟩
    have h0 : b.coord 0 (x * b j) = 0 := LinearMap.congr_fun hx (b j)
    rw [← b.sum_repr x] at h0
    dsimp only [b] at h0
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul,
      Ramified.basis_coord_zero_mul_basis] at h0
    have huniq : ∀ t : Fin r, (if (t : ℕ) + (j : ℕ) = 0 then (1 : K)
        else if (t : ℕ) + (j : ℕ) = r then coordinate 0 else 0) ≠ 0 ↔ t = i := by
      intro t
      have hiff := fin_add_shift_eq_zero_or_eq_iff r i t
      constructor
      · intro hne
        by_cases h0 : (t : ℕ) + (j : ℕ) = 0
        · exact hiff.mp (Or.inl h0)
        · by_cases hr : (t : ℕ) + (j : ℕ) = r
          · exact hiff.mp (Or.inr hr)
          · simp only [h0, hr, ↓reduceIte, ne_eq, not_true_eq_false] at hne
      · rintro rfl
        rcases hiff.mpr rfl with h0 | hr
        · have hj0 : (t : ℕ) + (j : ℕ) = 0 := h0
          rw [show (if (t : ℕ) + (j : ℕ) = 0 then (1 : K)
              else if (t : ℕ) + (j : ℕ) = r then coordinate 0 else 0) = 1 from by simp [hj0]]
          exact one_ne_zero
        · have hjr : (t : ℕ) + (j : ℕ) = r := hr
          rw [show (if (t : ℕ) + (j : ℕ) = 0 then (1 : K)
              else if (t : ℕ) + (j : ℕ) = r then coordinate 0 else 0) = coordinate 0 from by
            have : (t : ℕ) + (j : ℕ) ≠ 0 := by
              have := r.pos
              dsimp only [j] at hjr ⊢
              omega
            simp [hjr]]
          exact coordinate_ne_zero 0
    rw [Finset.sum_eq_single i (fun t _ ht ↦ by
      rw [show (if (t : ℕ) + (j : ℕ) = 0 then (1 : K)
          else if (t : ℕ) + (j : ℕ) = r then coordinate 0 else 0) = 0 from
        by_contra fun hc ↦ ht ((huniq t).mp hc), mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h0
    exact (mul_eq_zero.mp h0).elim (fun hx0 ↦ by simpa [b] using hx0)
      fun hnz ↦ absurd hnz ((huniq i).mpr rfl)

private def ramifiedDualEquiv (r : ℕ+) :
    Ramified 𝕜 r ≃ₗ[K] Module.Dual K (Ramified 𝕜 r) :=
  haveI : Module.Finite K (Ramified 𝕜 r) := Module.Finite.of_basis (Ramified.basis 𝕜 r)
  have hinj := ramifiedDualPairing_injective (𝕜 := 𝕜) r
  LinearEquiv.ofBijective (ramifiedDualPairing r) ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
      hinj⟩

@[simp]
private theorem ramifiedDualEquiv_apply (r : ℕ+) (x y : Ramified 𝕜 r) :
    ramifiedDualEquiv r x y = (Ramified.basis 𝕜 r).coord 0 (x * y) :=
  rfl

private def pureNormalFormDualEquiv (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) :
    (pureNormalForm q r p hp (-a) c⁻¹).carrier ≃ₗ[K]
      Module.Dual K (pureNormalForm q r p hp a c).carrier :=
  (pureNormalFormCarrierEquiv q r p hp (-a) c⁻¹).trans
    ((ramifiedDualEquiv (𝕜 := 𝕜) r).trans
      (pureNormalFormCarrierEquiv q r p hp a c).dualMap)

private theorem pureNormalFormDualEquiv_apply (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ)
    (m : (pureNormalForm q r p hp (-a) c⁻¹).carrier)
    (y : (pureNormalForm q r p hp a c).carrier) :
    pureNormalFormDualEquiv q r p hp a c m y =
      (Ramified.basis 𝕜 r).coord 0
        (pureNormalFormCarrierEquiv q r p hp (-a) c⁻¹ m *
          pureNormalFormCarrierEquiv q r p hp a c y) :=
  rfl

private def pureNormalFormDualCarrierIso (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) :
    (pureNormalForm q r p hp (-a) c⁻¹).carrier ≅ (pureNormalForm q r p hp a c).dual.carrier :=
  (pureNormalFormDualEquiv q r p hp a c).toModuleIso

private theorem pureNormalFormDualIso_frobenius (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ)
    (m : (pureNormalForm q r p hp (-a) c⁻¹).carrier) :
    (pureNormalFormDualCarrierIso q r p hp a c).hom
        ((pureNormalForm q r p hp (-a) c⁻¹).frobenius m) =
      (pureNormalForm q r p hp a c).dual.frobenius
        ((pureNormalFormDualCarrierIso q r p hp a c).hom m) := by
  let c1 := pureNormalFormCarrierEquiv q r p hp (-a) c⁻¹
  let c2 := pureNormalFormCarrierEquiv q r p hp a c
  have hEq : pureNormalFormDualEquiv q r p hp a c
        ((pureNormalForm q r p hp (-a) c⁻¹).frobenius m) =
      (pureNormalForm q r p hp a c).dualFrobenius
        (pureNormalFormDualEquiv q r p hp a c m) := by
    rw [eq_dualFrobenius_iff]
    intro y
    simp only [pureNormalFormDualEquiv_apply]
    rw [pureNormalFormCarrierEquiv_frobenius, pureNormalFormCarrierEquiv_frobenius,
      ramifiedRankOne_frobenius, ramifiedRankOne_frobenius, show
        (algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K ((c⁻¹)⁻¹ : 𝕜ˣ)) *
          Ramified.parameter 𝕜 r ^ (-a) * Ramified.rescale 𝕜 r p (c1 m)) *
          (algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (c⁻¹ : 𝕜ˣ)) *
            Ramified.parameter 𝕜 r ^ a * Ramified.rescale 𝕜 r p (c2 y)) =
          Ramified.rescale 𝕜 r p (c1 m * c2 y) by
        rw [map_mul]
        simp only [Units.val_inv_eq_inv_val, inv_inv, map_inv₀, zpow_neg]
        field_simp [ramifiedConst_ne_zero r c, Ramified.parameter_ne_zero 𝕜 r],
      Ramified.basis_coord_rescale, Fin.val_zero, pow_zero, one_smul, hp]
    -- `meromorphicGerms.rescale q` and its `.toRingEquiv` agree on elements.
    rfl
  exact hEq.trans (LinearMap.congr_fun (frobenius_dual (pureNormalForm q r p hp a c)) _).symm

/-- The dual of `E(r, a, c)` is isomorphic to `E(r, -a, c⁻¹)`. -/
def pureNormalFormDualIso (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ)
    (c : 𝕜ˣ) :
    (pureNormalForm q r p hp a c).dual ≅ pureNormalForm q r p hp (-a) c⁻¹ :=
  (isoMkOfFrobenius (pureNormalFormDualCarrierIso q r p hp a c)
    (pureNormalFormDualIso_frobenius q r p hp a c)).symm

/-- The isomorphism from `E(r, -a, c⁻¹)` to `E(r, a, c) dual` acts via the zeroth coordinate of
the product in `Ramified 𝕜 r`. -/
@[simp]
theorem pureNormalFormDualIso_inv_apply (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) (m : (pureNormalForm q r p hp (-a) c⁻¹).carrier)
    (y : (pureNormalForm q r p hp a c).carrier) :
    (show Module.Dual K (pureNormalForm q r p hp a c).carrier from
        (pureNormalFormDualIso q r p hp a c).inv.hom.f m) y =
      (Ramified.basis 𝕜 r).coord 0
        (pureNormalFormCarrierEquiv q r p hp (-a) c⁻¹ m *
          pureNormalFormCarrierEquiv q r p hp a c y) := by
  have hinv : (show Module.Dual K (pureNormalForm q r p hp a c).carrier from
      (pureNormalFormDualIso q r p hp a c).inv.hom.f m) =
      (pureNormalFormDualCarrierIso q r p hp a c).hom m := by
    dsimp only
    rw [pureNormalFormDualIso, Iso.symm_inv, isoMkOfFrobenius_hom_hom_f]
  rw [hinv]
  exact pureNormalFormDualEquiv_apply q r p hp a c m y

/-- Pairing `E(r, a, c) dual` with `E(r, a, c)` via `pureNormalFormDualIso` recovers the dual
evaluation. -/
theorem basis_coord_zero_pureNormalFormDualIso_hom (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ)
    (φ : (pureNormalForm q r p hp a c).dual.carrier)
    (y : (pureNormalForm q r p hp a c).carrier) :
    (Ramified.basis 𝕜 r).coord 0
        (pureNormalFormCarrierEquiv q r p hp (-a) c⁻¹
            ((pureNormalFormDualIso q r p hp a c).hom.hom.f φ) *
          pureNormalFormCarrierEquiv q r p hp a c y) =
      (show Module.Dual K (pureNormalForm q r p hp a c).carrier from φ) y := by
  rw [← pureNormalFormDualIso_inv_apply q r p hp a c
    ((pureNormalFormDualIso q r p hp a c).hom.hom.f φ) y]
  have hid : (pureNormalFormDualIso q r p hp a c).inv.hom.f
      ((pureNormalFormDualIso q r p hp a c).hom.hom.f φ) = φ := by
    rw [← ModuleCat.comp_apply, ← comp_hom_f, Iso.hom_inv_id, id_hom_f, ModuleCat.id_apply]
  rw [hid]

end CompleteBase

private def pureNormalFormOneCarrierEquiv (q : 𝕜ˣ) (b : ℤ) (d : 𝕜ˣ) :
    (pureNormalForm q 1 q (by simp) b d).carrier ≃ₗ[K] K where
  toFun v := Ramified.ringEquivGerm 𝕜 1 (pureNormalFormCarrierEquiv q 1 q (by simp) b d v)
  invFun x :=
    (pureNormalFormCarrierEquiv q 1 q (by simp) b d).symm ((Ramified.ringEquivGerm 𝕜 1).symm x)
  map_add' _ _ := by simp
  map_smul' k v := by
    simp only [map_smul, Algebra.smul_def, map_mul, Ramified.ringEquivGerm_one_algebraMap,
      Algebra.algebraMap_self, RingHom.id_apply]
  left_inv v := by simp
  right_inv x := by simp

private def extendScalarsPureNormalFormOneHom (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (b : ℤ) (d : 𝕜ˣ) :
    pureNormalForm q 1 q (by simp) b d ⟶ pureNormalForm q r p hp ((r : ℤ) * b) d :=
  let f := algebraMap K (Ramified 𝕜 r)
  let h1q : q ^ ((1 : ℕ+) : ℕ) = q := by simp
  let e1 := pureNormalFormOneCarrierEquiv q b d
  let e2 := pureNormalFormCarrierEquiv q r p hp ((r : ℤ) * b) d
  let φK := e2.symm.toLinearMap.comp ((Algebra.linearMap K (Ramified 𝕜 r)).comp e1.toLinearMap)
  homMkOfFrobenius (ModuleCat.ofHom φK) fun v ↦ e2.injective <| by
    have he1 : ∀ w, e1 w = Ramified.ringEquivGerm 𝕜 1
        (pureNormalFormCarrierEquiv q 1 q h1q b d w) := fun _ ↦ rfl
    rw [show e2 ((ModuleCat.ofHom φK) ((pureNormalForm q 1 q h1q b d).frobenius v)) =
        f (e1 ((pureNormalForm q 1 q h1q b d).frobenius v)) from e2.apply_symm_apply _,
      show e2 ((pureNormalForm q r p hp ((r : ℤ) * b) d).frobenius ((ModuleCat.ofHom φK) v)) =
        (ramifiedRankOne r p ((r : ℤ) * b) d).frobenius (f (e1 v)) by
        rw [pureNormalFormCarrierEquiv_frobenius]
        exact congrArg (ramifiedRankOne r p ((r : ℤ) * b) d).frobenius (e2.apply_symm_apply _),
      he1, he1, pureNormalFormCarrierEquiv_frobenius, ramifiedRankOne_frobenius,
      ramifiedRankOne_frobenius]
    simp only [map_mul, map_zpow₀, Ramified.ringEquivGerm_one_algebraMap,
      Ramified.ringEquivGerm_parameter, Ramified.ringEquivGerm_rescale]
    dsimp only [f]
    rw [Ramified.rescale_algebraMap, hp,
      show algebraMap K (Ramified 𝕜 r) (coordinate (0 : 𝕜)) ^ b =
          Ramified.parameter 𝕜 r ^ ((r : ℤ) * b) by
        rw [← Ramified.parameter_pow, ← zpow_natCast, ← zpow_mul, mul_comm]]

private theorem extendScalarsPureNormalFormOne_leftInv (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (b : ℤ) (d : 𝕜ˣ)
    (ψ : (extendScalars (algebraMap K (Ramified 𝕜 r))
      (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).obj (pureNormalForm q 1 q (by simp) b d) ⟶
        ramifiedRankOne r p ((r : ℤ) * b) d)
    (h1 : ψ.hom.f ((1 : Ramified 𝕜 r) ⊗ₜ[K,algebraMap K (Ramified 𝕜 r)]
      (pureNormalFormOneCarrierEquiv q b d).symm 1) = (1 : Ramified 𝕜 r)) :
    ∀ t, (LinearMap.toSpanSingleton (Ramified 𝕜 r) _ ((1 : Ramified 𝕜 r) ⊗ₜ[K,
      algebraMap K (Ramified 𝕜 r)] (pureNormalFormOneCarrierEquiv q b d).symm 1))
        (ψ.hom.f t) = t := by
  let f := algebraMap K (Ramified 𝕜 r)
  let e1 := pureNormalFormOneCarrierEquiv q b d
  let gLin := LinearMap.toSpanSingleton (Ramified 𝕜 r) _ ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] e1.symm 1)
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul s v =>
    let s' : Ramified 𝕜 r := s
    have htm : (1 : Ramified 𝕜 r) ⊗ₜ[K, f] v =
        f (e1 v) • ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] e1.symm 1) := by
      have hv : v = e1 v • e1.symm 1 := e1.injective (by simp)
      have h1 : (1 : Ramified 𝕜 r) ⊗ₜ[K, f] v =
          (1 : Ramified 𝕜 r) ⊗ₜ[K, f] (e1 v • e1.symm 1) :=
        congrArg ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] ·) hv
      have h2 : (1 : Ramified 𝕜 r) ⊗ₜ[K, f] (e1 v • e1.symm 1) =
          (e1 v • (1 : Ramified 𝕜 r)) ⊗ₜ[K, f] e1.symm 1 :=
        (TensorProduct.smul_tmul _ _ _).symm
      have h3 : (e1 v • (1 : Ramified 𝕜 r)) ⊗ₜ[K, f] e1.symm 1 =
          f (e1 v) • ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] e1.symm 1) := by
        rw [Algebra.smul_def, mul_one]
        exact (ModuleCat.ExtendScalars.smul_one_tmul f (f (e1 v)) (e1.symm 1)).symm
      exact h1.trans (h2.trans h3)
    have hkey : s' ⊗ₜ[K, f] v = (s' * f (e1 v)) • ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] e1.symm 1) :=
      (ModuleCat.ExtendScalars.smul_one_tmul f s' v).symm.trans
        ((congrArg (s' • ·) htm).trans (smul_smul s' (f (e1 v)) _))
    have hstep1 : gLin (ψ.hom.f (s' ⊗ₜ[K, f] v)) =
        gLin (ψ.hom.f ((s' * f (e1 v)) • ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] e1.symm 1))) :=
      congrArg (fun u ↦ gLin (ψ.hom.f u)) hkey
    have hstep2 : gLin (ψ.hom.f ((s' * f (e1 v)) • ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] e1.symm 1))) =
        (s' * f (e1 v)) • gLin (ψ.hom.f ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] e1.symm 1)) :=
      (congrArg gLin (map_smul ψ.hom.f.hom (s' * f (e1 v)) _)).trans
        (map_smul gLin (s' * f (e1 v)) _)
    have hstep3 : (s' * f (e1 v)) • gLin (ψ.hom.f ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] e1.symm 1)) =
        (s' * f (e1 v)) • ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] e1.symm 1) := by
      rw [h1, LinearMap.toSpanSingleton_apply, one_smul]
    exact hstep1.trans (hstep2.trans (hstep3.trans hkey.symm))
  | add x y hx hy => exact (AddMonoidHom.eqLocusM (gLin.comp ψ.hom.f.hom).toAddMonoidHom
      (AddMonoidHom.id _)).add_mem hx hy

private theorem extendScalarsPureNormalFormOne_adj_apply_one_tmul (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (b : ℤ) (d : 𝕜ˣ)
    (v : (pureNormalForm q 1 q (by simp) b d).carrier) :
    (((extendScalarsRestrictScalarsAdj (algebraMap K (Ramified 𝕜 r))
        (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).homEquiv _ _).symm
      (extendScalarsPureNormalFormOneHom q r p hp b d)).hom.f
        ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] v) =
      algebraMap K (Ramified 𝕜 r) (pureNormalFormOneCarrierEquiv q b d v) := by
  let f := algebraMap K (Ramified 𝕜 r)
  let h := Ramified.algebraMap_comp_rescale 𝕜 r p hp
  let e1 := pureNormalFormOneCarrierEquiv q b d
  let e2 := pureNormalFormCarrierEquiv q r p hp ((r : ℤ) * b) d
  have h1 := extendScalarsRestrictScalarsAdj_homEquiv_symm_apply_one_tmul f h
    (pureNormalForm q 1 q (by simp) b d) (ramifiedRankOne r p ((r : ℤ) * b) d)
    (extendScalarsPureNormalFormOneHom q r p hp b d) v
  have h2 := (pureNormalFormCarrierEquiv_apply_eq q r p hp ((r : ℤ) * b) d
    ((extendScalarsPureNormalFormOneHom q r p hp b d).hom.f v)).symm
  have h3 : e2 ((extendScalarsPureNormalFormOneHom q r p hp b d).hom.f v) = f (e1 v) := by
    rw [extendScalarsPureNormalFormOneHom, homMkOfFrobenius_hom_f]
    exact e2.apply_symm_apply _
  exact h1.trans (h2.trans h3)

private def extendScalarsPureNormalFormOne (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (b : ℤ) (d : 𝕜ˣ) :
    (extendScalars (algebraMap K (Ramified 𝕜 r))
        (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).obj (pureNormalForm q 1 q (by simp) b d) ≅
      ramifiedRankOne r p ((r : ℤ) * b) d := by
  let f := algebraMap K (Ramified 𝕜 r)
  let h := Ramified.algebraMap_comp_rescale 𝕜 r p hp
  let h1q : q ^ ((1 : ℕ+) : ℕ) = q := by simp
  let e1 := pureNormalFormOneCarrierEquiv q b d
  let ψ := ((extendScalarsRestrictScalarsAdj f h).homEquiv
    (pureNormalForm q 1 q h1q b d) (ramifiedRankOne r p ((r : ℤ) * b) d)).symm
    (extendScalarsPureNormalFormOneHom q r p hp b d)
  have h1 : ψ.hom.f ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] e1.symm 1) = (1 : Ramified 𝕜 r) := by
    have hm := extendScalarsPureNormalFormOne_adj_apply_one_tmul q r p hp b d (e1.symm 1)
    simpa [ψ, e1] using hm
  let gLin : (ramifiedRankOne r p ((r : ℤ) * b) d).carrier →ₗ[Ramified 𝕜 r]
      ((extendScalars f h).obj (pureNormalForm q 1 q h1q b d)).carrier :=
    LinearMap.toSpanSingleton (Ramified 𝕜 r) _ ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] e1.symm 1)
  have hleft := extendScalarsPureNormalFormOne_leftInv q r p hp b d ψ h1
  have : IsIso ψ.hom.f := (ConcreteCategory.isIso_iff_bijective ψ.hom.f).mpr
    ⟨fun x₁ x₂ e ↦ (hleft x₁).symm.trans ((congrArg gLin e).trans (hleft x₂)),
      fun s : Ramified 𝕜 r ↦
      ⟨gLin s, (congrArg ψ.hom.f (LinearMap.toSpanSingleton_apply (Ramified 𝕜 r) _ _ s)).trans <|
        (map_smul ψ.hom.f.hom s _).trans <| (congrArg (s • ·) h1).trans (mul_one s)⟩⟩
  have : IsIso ((FrobeniusModuleCat.forget _).map ψ) := inferInstanceAs (IsIso ψ.hom.f)
  have : IsIso ψ := isIso_of_reflects_iso ψ (FrobeniusModuleCat.forget _)
  exact asIso ψ

private theorem extendScalarsPureNormalFormOne_hom_apply_one_tmul (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (b : ℤ) (d : 𝕜ˣ)
    (v : (pureNormalForm q 1 q (by simp) b d).carrier) :
    (extendScalarsPureNormalFormOne q r p hp b d).hom.hom.f
        ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] v) =
      algebraMap K (Ramified 𝕜 r)
        (Ramified.ringEquivGerm 𝕜 1 (pureNormalFormCarrierEquiv q 1 q (by simp) b d v)) := by
  dsimp [extendScalarsPureNormalFormOne]
  exact extendScalarsPureNormalFormOne_adj_apply_one_tmul q r p hp b d v

private def pureNormalFormTensorRankOneIsoE3 (r : ℕ+) (p : 𝕜ˣ) (a b : ℤ) (c d : 𝕜ˣ) :
    ramifiedRankOne r p a c ⊗ ramifiedRankOne r p ((r : ℤ) * b) d ≅
      ramifiedRankOne r p (a + (r : ℤ) * b) (c * d) :=
  let eLid : (ramifiedRankOne r p a c ⊗ ramifiedRankOne r p ((r : ℤ) * b) d).carrier ≅
      (ramifiedRankOne r p (a + (r : ℤ) * b) (c * d)).carrier :=
    λ_ (ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r))
  isoMkOfFrobenius eLid fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      let x0 : Ramified 𝕜 r := x
      let y0 : Ramified 𝕜 r := y
      let x' : Ramified 𝕜 r := (ramifiedRankOne r p a c).frobenius x0
      let y' : Ramified 𝕜 r := (ramifiedRankOne r p ((r : ℤ) * b) d).frobenius y0
      have h1 : eLid.hom ((ramifiedRankOne r p a c ⊗ ramifiedRankOne r p ((r : ℤ) * b) d).frobenius
            (x ⊗ₜ y)) = x' * y' := by
        refine (congrArg eLid.hom (tensor_frobenius_tmul (ramifiedRankOne r p a c)
          (ramifiedRankOne r p ((r : ℤ) * b) d) x y)).trans ?_
        exact (ModuleCat.MonoidalCategory.leftUnitor_hom_apply
          (M := ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r)) x' y').trans (smul_eq_mul x' y')
      have h2 : x' * y' =
          (ramifiedRankOne r p (a + (r : ℤ) * b) (c * d)).frobenius (x0 * y0) := by
        dsimp only [x', y']
        rw [ramifiedRankOne_frobenius, ramifiedRankOne_frobenius, ramifiedRankOne_frobenius,
          zpow_add₀ (Ramified.parameter_ne_zero 𝕜 r), mul_inv, Units.val_mul, map_mul, map_mul,
          map_mul]
        ring
      have h3 : (ramifiedRankOne r p (a + (r : ℤ) * b) (c * d)).frobenius (x0 * y0) =
          (ramifiedRankOne r p (a + (r : ℤ) * b) (c * d)).frobenius (eLid.hom (x ⊗ₜ y)) :=
        congrArg (ramifiedRankOne r p (a + (r : ℤ) * b) (c * d)).frobenius
          ((ModuleCat.MonoidalCategory.leftUnitor_hom_apply
            (M := ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r)) x0 y0).trans
            (smul_eq_mul x0 y0)).symm
      exact h1.trans (h2.trans h3)
    | add x y hx hy =>
      exact (AddMonoidHom.eqLocusM (eLid.hom.hom.toAddMonoidHom.comp
        (ramifiedRankOne r p a c ⊗ ramifiedRankOne r p ((r : ℤ) * b) d).frobenius.toAddMonoidHom)
        ((ramifiedRankOne r p (a + (r : ℤ) * b) (c * d)).frobenius.toAddMonoidHom.comp
          eLid.hom.hom.toAddMonoidHom)).add_mem hx hy

/-- Tensoring `E(r, a, c)` by the rank-one integer-slope module `E(1, b, d)` shifts `(a, c)` to
`(a + r b, c d)`. -/
def pureNormalFormTensorRankOneIso (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a b : ℤ) (c d : 𝕜ˣ) :
    pureNormalForm q r p hp a c ⊗ pureNormalForm q 1 q (by simp) b d ≅
      pureNormalForm q r p hp (a + (r : ℤ) * b) (c * d) :=
  let f := algebraMap K (Ramified 𝕜 r)
  let h := Ramified.algebraMap_comp_rescale 𝕜 r p hp
  restrictScalarsTensorIso f h (ramifiedRankOne r p a c) (pureNormalForm q 1 q (by simp) b d) ≪≫
    (restrictScalars f h).mapIso
      (whiskerLeftIso _ (extendScalarsPureNormalFormOne q r p hp b d) ≪≫
        pureNormalFormTensorRankOneIsoE3 r p a b c d)

private theorem pureNormalFormTensorRankOneIsoE3_hom_apply_tmul (r : ℕ+) (p : 𝕜ˣ) (a b : ℤ)
    (c d : 𝕜ˣ) (x y : Ramified 𝕜 r) :
    (pureNormalFormTensorRankOneIsoE3 r p a b c d).hom.hom.f
        (TensorProduct.tmul (Ramified 𝕜 r) (M := (ramifiedRankOne r p a c).carrier)
          (N := (ramifiedRankOne r p ((r : ℤ) * b) d).carrier) x y) = x * y := by
  dsimp only [pureNormalFormTensorRankOneIsoE3]
  exact (ConcreteCategory.congr_hom (isoMkOfFrobenius_hom_hom_f _ _) _).trans
    ((ModuleCat.MonoidalCategory.leftUnitor_hom_apply
      (M := ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r)) x y).trans (smul_eq_mul x y))

private theorem pureNormalFormTensorRankOneIso_eval_t (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a b : ℤ) (c d : 𝕜ˣ)
    (m : (pureNormalForm q r p hp a c).carrier)
    (n : (pureNormalForm q 1 q (by simp) b d).carrier) :
    let f := algebraMap K (Ramified 𝕜 r)
    let h := Ramified.algebraMap_comp_rescale 𝕜 r p hp
    let M1 := ramifiedRankOne r p a c
    let N1 := pureNormalForm q 1 q (by simp) b d
    let t := TensorProduct.tmul (Ramified 𝕜 r) (M := M1.carrier)
      (N := ((extendScalars f h).obj N1).carrier)
      ((restrictScalarsCompForgetIso f h).hom.app M1 m) ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] n)
    (whiskerLeft M1 (extendScalarsPureNormalFormOne q r p hp b d).hom ≫
        (pureNormalFormTensorRankOneIsoE3 r p a b c d).hom).hom.f t =
      pureNormalFormCarrierEquiv q r p hp a c m *
        f (Ramified.ringEquivGerm 𝕜 1 (pureNormalFormCarrierEquiv q 1 q (by simp) b d n)) := by
  intro f h M1 N1 t
  have hwhisk : (whiskerLeft M1 (extendScalarsPureNormalFormOne q r p hp b d).hom).hom.f t =
      TensorProduct.tmul (Ramified 𝕜 r) (M := M1.carrier)
        (N := (ramifiedRankOne r p ((r : ℤ) * b) d).carrier)
        ((restrictScalarsCompForgetIso f h).hom.app M1 m)
        (f (Ramified.ringEquivGerm 𝕜 1 (pureNormalFormCarrierEquiv q 1 q (by simp) b d n))) :=
    (ConcreteCategory.congr_hom
      (whiskerLeft_hom_f M1 (extendScalarsPureNormalFormOne q r p hp b d).hom) t).trans
      ((ModuleCat.MonoidalCategory.whiskerLeft_apply M1.carrier
        (extendScalarsPureNormalFormOne q r p hp b d).hom.hom.f
        ((restrictScalarsCompForgetIso f h).hom.app M1 m) ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] n)).trans
        (congrArg _ (extendScalarsPureNormalFormOne_hom_apply_one_tmul q r p hp b d n)))
  have hcomp := ConcreteCategory.congr_hom (comp_hom_f
    (whiskerLeft M1 (extendScalarsPureNormalFormOne q r p hp b d).hom)
    (pureNormalFormTensorRankOneIsoE3 r p a b c d).hom) t
  have hca : (((whiskerLeft M1 (extendScalarsPureNormalFormOne q r p hp b d).hom).hom.f ≫
      (pureNormalFormTensorRankOneIsoE3 r p a b c d).hom.hom.f) t) =
      (pureNormalFormTensorRankOneIsoE3 r p a b c d).hom.hom.f
        ((whiskerLeft M1 (extendScalarsPureNormalFormOne q r p hp b d).hom).hom.f t) :=
    rfl
  have hleft : (pureNormalFormTensorRankOneIsoE3 r p a b c d).hom.hom.f
      (TensorProduct.tmul (Ramified 𝕜 r) (M := M1.carrier)
        (N := (ramifiedRankOne r p ((r : ℤ) * b) d).carrier)
        ((restrictScalarsCompForgetIso f h).hom.app M1 m)
        (f (Ramified.ringEquivGerm 𝕜 1 (pureNormalFormCarrierEquiv q 1 q (by simp) b d n)))) =
      pureNormalFormCarrierEquiv q r p hp a c m *
        f (Ramified.ringEquivGerm 𝕜 1 (pureNormalFormCarrierEquiv q 1 q (by simp) b d n)) :=
    (pureNormalFormTensorRankOneIsoE3_hom_apply_tmul r p a b c d _ _).trans
      (congrArg (· * _) (pureNormalFormCarrierEquiv_apply_eq q r p hp a c m).symm)
  exact hcomp.trans (hca.trans ((congrArg _ hwhisk).trans hleft))

/-- Under `pureNormalFormCarrierEquiv`, `pureNormalFormTensorRankOneIso` maps a pure tensor
`m ⊗ₜ n` to the product of `m` with the base-field embedding of `n` in `Ramified 𝕜 r`. -/
@[simp]
theorem pureNormalFormTensorRankOneIso_hom_apply_tmul (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a b : ℤ) (c d : 𝕜ˣ)
    (m : (pureNormalForm q r p hp a c).carrier)
    (n : (pureNormalForm q 1 q (by simp) b d).carrier) :
    pureNormalFormCarrierEquiv q r p hp (a + (r : ℤ) * b) (c * d)
        ((pureNormalFormTensorRankOneIso q r p hp a b c d).hom.hom.f (m ⊗ₜ[K] n)) =
      pureNormalFormCarrierEquiv q r p hp a c m *
        algebraMap K (Ramified 𝕜 r)
          (Ramified.ringEquivGerm 𝕜 1 (pureNormalFormCarrierEquiv q 1 q (by simp) b d n)) := by
  let f := algebraMap K (Ramified 𝕜 r)
  let h := Ramified.algebraMap_comp_rescale 𝕜 r p hp
  let M1 := ramifiedRankOne r p a c
  let N1 := pureNormalForm q 1 q (by simp) b d
  let g := (whiskerLeft M1 (extendScalarsPureNormalFormOne q r p hp b d).hom ≫
    (pureNormalFormTensorRankOneIsoE3 r p a b c d).hom)
  have hfg : (pureNormalFormTensorRankOneIso q r p hp a b c d).hom.hom.f (m ⊗ₜ[K] n) =
      ((restrictScalars f h).map g).hom.f
        ((restrictScalarsTensorIso f h M1 N1).hom.hom.f (m ⊗ₜ[K] n)) := by
    dsimp only [pureNormalFormTensorRankOneIso]
    exact ConcreteCategory.congr_hom
      (comp_hom_f (restrictScalarsTensorIso f h M1 N1).hom ((restrictScalars f h).map g)) _
  let t := TensorProduct.tmul (Ramified 𝕜 r) (M := M1.carrier)
    (N := ((extendScalars f h).obj N1).carrier)
    ((restrictScalarsCompForgetIso f h).hom.app M1 m) ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] n)
  let X := M1 ⊗ (extendScalars f h).obj N1
  have hts : (restrictScalarsTensorIso f h M1 N1).hom.hom.f (m ⊗ₜ[K] n) =
      ((restrictScalarsCompForgetIso f h).inv.app X) t :=
    restrictScalarsTensorIso_hom_apply_tmul f h M1 N1 m n
  have hnat : (restrictScalarsCompForgetIso f h).hom.app
        (ramifiedRankOne r p (a + (r : ℤ) * b) (c * d)) (((restrictScalars f h).map g).hom.f
          ((restrictScalarsCompForgetIso f h).inv.app X t)) = g.hom.f t := by
    have h1 := ConcreteCategory.congr_hom ((restrictScalarsCompForgetIso f h).hom.naturality g)
      ((restrictScalarsCompForgetIso f h).inv.app X t)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h1
    exact h1.trans (congrArg ((ModuleCat.restrictScalars f).map g.hom.f)
      (Iso.inv_hom_id_app_apply (restrictScalarsCompForgetIso f h) X t))
  rw [pureNormalFormCarrierEquiv_apply_eq, hfg, hts, hnat]
  exact pureNormalFormTensorRankOneIso_eval_t q r p hp a b c d m n

private def pureNormalFormIsoOfEqMulEquiv (r : ℕ+) (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ) :
    Ramified 𝕜 r ≃ₗ[K] Ramified 𝕜 r where
  toFun x := Ramified.parameter 𝕜 r ^ k * Ramified.kummer 𝕜 r η⁻¹ x
  invFun y := Ramified.kummer 𝕜 r η (Ramified.parameter 𝕜 r ^ (-k) * y)
  map_add' _ _ := by simp [mul_add]
  map_smul' s x := by simp [Algebra.smul_def]; ring
  left_inv x := by
    dsimp only
    rw [← mul_assoc, ← zpow_add₀ (Ramified.parameter_ne_zero 𝕜 r), neg_add_cancel, zpow_zero,
      one_mul, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  right_inv y := by
    dsimp only
    rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply, ← mul_assoc,
      ← zpow_add₀ (Ramified.parameter_ne_zero 𝕜 r), add_neg_cancel, zpow_zero, one_mul]

private theorem pureNormalFormIsoOfEqMulEquiv_apply (r : ℕ+) (η : rootsOfUnity (r : ℕ) 𝕜)
    (k : ℤ) (x : Ramified 𝕜 r) :
    pureNormalFormIsoOfEqMulEquiv r η k x =
      Ramified.parameter 𝕜 r ^ k * Ramified.kummer 𝕜 r η⁻¹ x :=
  rfl

private theorem pureNormalFormIsoOfEqMul_frobenius (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) {c₁ c₂ : 𝕜ˣ} (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ)
    (hc : c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a) (m : (pureNormalForm q r p hp a c₁).carrier) :
    ((pureNormalFormCarrierEquiv q r p hp a c₁).toModuleIso ≪≫
        (pureNormalFormIsoOfEqMulEquiv r η k).toModuleIso ≪≫
        (pureNormalFormCarrierEquiv q r p hp a c₂).symm.toModuleIso).hom
        ((pureNormalForm q r p hp a c₁).frobenius m) =
      (pureNormalForm q r p hp a c₂).frobenius
        (((pureNormalFormCarrierEquiv q r p hp a c₁).toModuleIso ≪≫
          (pureNormalFormIsoOfEqMulEquiv r η k).toModuleIso ≪≫
          (pureNormalFormCarrierEquiv q r p hp a c₂).symm.toModuleIso).hom m) := by
  let e := pureNormalFormIsoOfEqMulEquiv r η k
  let c1 := pureNormalFormCarrierEquiv q r p hp a c₁
  let c2 := pureNormalFormCarrierEquiv q r p hp a c₂
  apply c2.injective
  have hL : c2 ((c1.toModuleIso ≪≫ e.toModuleIso ≪≫ c2.symm.toModuleIso).hom
      ((pureNormalForm q r p hp a c₁).frobenius m)) =
      e (c1 ((pureNormalForm q r p hp a c₁).frobenius m)) := c2.apply_symm_apply _
  have hR : c2 ((pureNormalForm q r p hp a c₂).frobenius ((c1.toModuleIso ≪≫ e.toModuleIso ≪≫
      c2.symm.toModuleIso).hom m)) = (ramifiedRankOne r p a c₂).frobenius (e (c1 m)) := by
    rw [pureNormalFormCarrierEquiv_frobenius]
    exact congrArg (ramifiedRankOne r p a c₂).frobenius (c2.apply_symm_apply _)
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [pureNormalFormCarrierEquiv_frobenius, ramifiedRankOne_frobenius, ramifiedRankOne_frobenius,
    pureNormalFormIsoOfEqMulEquiv_apply, pureNormalFormIsoOfEqMulEquiv_apply]
  have hk_comm : Ramified.kummer 𝕜 r η⁻¹ (Ramified.rescale 𝕜 r p (c1 m)) =
      Ramified.rescale 𝕜 r p (Ramified.kummer 𝕜 r η⁻¹ (c1 m)) := (RingEquiv.congr_fun
    (Ramified.commute_rescale_kummer (𝕜 := 𝕜) (d := r) p η⁻¹).eq (c1 m)).symm
  rw [map_mul, map_mul, map_mul, map_zpow₀, map_zpow₀, Ramified.kummer_parameter,
    AlgEquiv.commutes (Ramified.kummer 𝕜 r η⁻¹), Ramified.rescale_parameter, mul_zpow, mul_zpow,
    ← map_zpow₀, ← map_zpow₀, hk_comm, show (c₂⁻¹ : 𝕜ˣ) = c₁⁻¹ * (p⁻¹ : 𝕜ˣ) ^ k * ((η⁻¹ : 𝕜ˣ) ^ a)
      by rw [hc]; simp only [mul_inv, inv_zpow]]
  simp only [Subgroup.coe_inv, Units.val_mul, Units.val_zpow_eq_zpow_val,
    Units.val_inv_eq_inv_val, map_mul, map_zpow₀, map_inv₀, inv_zpow]
  field_simp [ramifiedConst_ne_zero r p]

/-- Rescaling `c` by a power `p^k` and an `r`-th root of unity `(η : 𝕜ˣ) ^ a` yields an
isomorphism `E(r, a, c₁) ≅ E(r, a, c₂)`. -/
def pureNormalFormIsoOfEqMul (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ)
    {c₁ c₂ : 𝕜ˣ} (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ)
    (hc : c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a) :
    pureNormalForm q r p hp a c₁ ≅ pureNormalForm q r p hp a c₂ :=
  isoMkOfFrobenius ((pureNormalFormCarrierEquiv q r p hp a c₁).toModuleIso ≪≫
      (pureNormalFormIsoOfEqMulEquiv r η k).toModuleIso ≪≫
      (pureNormalFormCarrierEquiv q r p hp a c₂).symm.toModuleIso)
    (pureNormalFormIsoOfEqMul_frobenius q r p hp a η k hc)

/-- Under `pureNormalFormCarrierEquiv`, `pureNormalFormIsoOfEqMul` multiplies by `u ^ k` and
applies the Kummer automorphism `η⁻¹`. -/
@[simp]
theorem pureNormalFormIsoOfEqMul_apply (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) {c₁ c₂ : 𝕜ˣ} (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ)
    (hc : c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a) (m : (pureNormalForm q r p hp a c₁).carrier) :
    pureNormalFormCarrierEquiv q r p hp a c₂
        ((pureNormalFormIsoOfEqMul q r p hp a η k hc).hom.hom.f m) =
      Ramified.parameter 𝕜 r ^ k * Ramified.kummer 𝕜 r η⁻¹
        (pureNormalFormCarrierEquiv q r p hp a c₁ m) := by
  rw [pureNormalFormIsoOfEqMul, isoMkOfFrobenius_hom_hom_f]
  exact (pureNormalFormCarrierEquiv q r p hp a c₂).apply_symm_apply _

/-- Projection from the ramified base change of `E(r, a, c)` onto the `η`-twisted rank-one
summand `ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a)`. -/
def extendScalarsPureNormalFormProj (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ)
    (c : 𝕜ˣ) (η : rootsOfUnity (r : ℕ) 𝕜) :
    (extendScalars (algebraMap K (Ramified 𝕜 r))
        (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).obj (pureNormalForm q r p hp a c) ⟶
      ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a) :=
  ((extendScalarsRestrictScalarsAdj (algebraMap K (Ramified 𝕜 r))
    (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).homEquiv _ _).symm
    (pureNormalFormIsoOfEqMul q r p hp a η 0 (by simp)).hom

/-- Evaluation of `extendScalarsPureNormalFormProj` on a pure tensor `1 ⊗ₜ m`. -/
theorem extendScalarsPureNormalFormProj_one_tmul (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) (η : rootsOfUnity (r : ℕ) 𝕜)
    (m : (pureNormalForm q r p hp a c).carrier) :
    (extendScalarsPureNormalFormProj q r p hp a c η).hom.f
        ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] m) =
      Ramified.kummer 𝕜 r η⁻¹ (pureNormalFormCarrierEquiv q r p hp a c m) :=
  (extendScalarsRestrictScalarsAdj_homEquiv_symm_apply_one_tmul (algebraMap K (Ramified 𝕜 r))
    (Ramified.algebraMap_comp_rescale 𝕜 r p hp) (pureNormalForm q r p hp a c) _
    (pureNormalFormIsoOfEqMul q r p hp a η 0 (by simp)).hom m).trans <|
    (pureNormalFormCarrierEquiv_apply_eq q r p hp a (c * (η : 𝕜ˣ) ^ a) _).symm.trans <|
      (pureNormalFormIsoOfEqMul_apply q r p hp a η 0 (by simp) m).trans
        (by rw [zpow_zero, one_mul])

private def extendScalarsPureNormalFormCarrierEquiv (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) [CompleteSpace 𝕜]
    [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] :
    ((extendScalars (algebraMap K (Ramified 𝕜 r))
        (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).obj (pureNormalForm q r p hp a c)).carrier ≃ₗ[
      Ramified 𝕜 r]
      ((η : rootsOfUnity (r : ℕ) 𝕜) →
        (FrobeniusModuleCat.forget _).obj (ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a))) := by
  have : IsScalarTower K (Ramified 𝕜 r) ((ModuleCat.restrictScalars (algebraMap K
      (Ramified 𝕜 r))).obj (ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r))) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  letI := TauCeti.Algebra.IsFiniteSplit.isFiniteSplit_tensorProduct_of_splits K
    (Ramified 𝕜 r) (Ramified 𝕜 r) fun x ↦ Normal.splits inferInstance x
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (Ramified 𝕜 r)
      ((ModuleCat.restrictScalars (algebraMap K (Ramified 𝕜 r))).obj
        (ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r))) :
      (ModuleCat.restrictScalars (algebraMap K (Ramified 𝕜 r))).obj
        (ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r)) ≃ₗ[Ramified 𝕜 r] Ramified 𝕜 r)
    (pureNormalFormCarrierEquiv q r p hp a c)).trans
    ((TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi K
      (Ramified 𝕜 r) (Ramified 𝕜 r)).toLinearEquiv.trans
      (LinearEquiv.funCongrLeft (Ramified 𝕜 r) (Ramified 𝕜 r)
        ((Ramified.algHomEquivRootsOfUnity 𝕜 r).trans (Equiv.inv _)).symm))

private theorem extendScalarsPureNormalFormCarrierEquiv_one_tmul (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)]
    (m : (pureNormalForm q r p hp a c).carrier) (η : rootsOfUnity (r : ℕ) 𝕜) :
    extendScalarsPureNormalFormCarrierEquiv q r p hp a c
        ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] m) η =
      Ramified.kummer 𝕜 r η⁻¹ (pureNormalFormCarrierEquiv q r p hp a c m) := by
  have := TauCeti.Algebra.IsFiniteSplit.isFiniteSplit_tensorProduct_of_splits K
    (Ramified 𝕜 r) (Ramified 𝕜 r) fun x ↦ Normal.splits inferInstance x
  -- Unfold the module-carrier wrapper `extendScalarsPureNormalFormCarrierEquiv` to evaluate on
  -- `1 ⊗ₜ m` via `IsFiniteSplit.tensorProductEquivPi_tmul`.
  change TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi K (Ramified 𝕜 r) (Ramified 𝕜 r)
      ((1 : Ramified 𝕜 r) ⊗ₜ[K] pureNormalFormCarrierEquiv q r p hp a c m)
      (((Ramified.algHomEquivRootsOfUnity 𝕜 r).trans (Equiv.inv _)).symm η) = _
  rw [TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi_tmul, one_mul,
    Equiv.symm_trans_apply, Equiv.inv_symm, Equiv.inv_apply,
    Ramified.algHomEquivRootsOfUnity_symm_apply, AlgEquiv.toAlgHom_apply]

section Splitting

universe u

local instance preservesFiniteLimits_extendScalars_coe {S : Type u} [CommRing S] (e : S ≃+* S) :
    PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (e : S →+* S)) := by
  rw [← RingEquiv.toRingHom_eq_coe]
  infer_instance

local instance preservesBiproduct_forget_of_ringEquiv {S : Type u} [CommRing S] (e : S ≃+* S)
    {J : Type*} [Finite J] (F : J → FrobeniusModuleCat (e : S →+* S)) :
    PreservesBiproduct F (FrobeniusModuleCat.forget (e : S →+* S)) :=
  preservesBiproduct_of_preservesProduct _

private theorem extendScalarsPureNormalFormIso_fac_proj (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) [CompleteSpace 𝕜]
    [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (η : rootsOfUnity (r : ℕ) 𝕜) :
    (FrobeniusModuleCat.forget _).map (extendScalarsPureNormalFormProj q r p hp a c η) =
      (extendScalarsPureNormalFormCarrierEquiv q r p hp a c).toModuleIso.hom ≫
        ModuleCat.ofHom (LinearMap.proj η) := by
  let f := algebraMap K (Ramified 𝕜 r)
  let eAllL := extendScalarsPureNormalFormCarrierEquiv q r p hp a c
  let lhsL := ((FrobeniusModuleCat.forget _).map
    (extendScalarsPureNormalFormProj q r p hp a c η)).hom
  let rhsL := (eAllL.toModuleIso.hom ≫ ModuleCat.ofHom (LinearMap.proj η)).hom
  refine ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
  induction t using TensorProduct.inductionOn with
  | tmul s m =>
    let s' : Ramified 𝕜 r := s
    have hs := ModuleCat.ExtendScalars.smul_one_tmul f s' m
    have h1 : lhsL (s' ⊗ₜ[K, f] m) = s' • lhsL ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] m) :=
      (congrArg lhsL hs.symm).trans (map_smul lhsL s' _)
    have h2 : s' • lhsL ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] m) =
        s' • rhsL ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] m) := by
      refine congrArg (s' • ·) ?_
      rw [show lhsL ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] m) =
          (extendScalarsPureNormalFormProj q r p hp a c η).hom.f
            ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] m) from rfl,
        extendScalarsPureNormalFormProj_one_tmul,
        ← extendScalarsPureNormalFormCarrierEquiv_one_tmul q r p hp a c m η]
      exact (ModuleCat.comp_apply eAllL.toModuleIso.hom (ModuleCat.ofHom (LinearMap.proj η))
        ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] m)).symm
    have h3 : s' • rhsL ((1 : Ramified 𝕜 r) ⊗ₜ[K, f] m) = rhsL (s' ⊗ₜ[K, f] m) :=
      (map_smul rhsL s' _).symm.trans (congrArg rhsL hs)
    exact h1.trans (h2.trans h3)
  | add x y hx hy => exact (AddMonoidHom.eqLocusM
      lhsL.toAddMonoidHom rhsL.toAddMonoidHom).add_mem hx hy

private theorem extendScalarsPureNormalFormIso_fac (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) [CompleteSpace 𝕜]
    [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] :
    let L : rootsOfUnity (r : ℕ) 𝕜 → FrobeniusModuleCat _ :=
      fun η ↦ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a)
    let piIso :
        ModuleCat.of (Ramified 𝕜 r)
            (∀ η : rootsOfUnity (r : ℕ) 𝕜, (FrobeniusModuleCat.forget _).obj (L η)) ≅
          ⨁ ((FrobeniusModuleCat.forget _).obj ∘ L) :=
      ((biproduct.isLimit ((FrobeniusModuleCat.forget _).obj ∘ L)).conePointUniqueUpToIso
        (ModuleCat.HasLimit.productLimitCone
          ((FrobeniusModuleCat.forget _).obj ∘ L)).isLimit).symm
    (FrobeniusModuleCat.forget _).map
        (biproduct.lift (extendScalarsPureNormalFormProj q r p hp a c)) ≫
      (Functor.mapBiproduct (FrobeniusModuleCat.forget _) L).hom =
      ((extendScalarsPureNormalFormCarrierEquiv q r p hp a c).toModuleIso ≪≫ piIso).hom := by
  intro L piIso
  let eAllL := extendScalarsPureNormalFormCarrierEquiv q r p hp a c
  rw [biproduct.map_lift_mapBiprod]
  refine biproduct.hom_ext _ _ fun η ↦ ?_
  rw [biproduct.lift_π]
  -- `eAllL.toModuleIso` has domain `M.carrier` while the goal's LHS has `(forget _).obj M`,
  -- which agree definitionally by `FrobeniusModuleCat.forget_obj`.
  change (FrobeniusModuleCat.forget _).map (extendScalarsPureNormalFormProj q r p hp a c η) =
    eAllL.toModuleIso.hom ≫ (piIso.hom ≫ biproduct.π ((FrobeniusModuleCat.forget _).obj ∘ L) η)
  have hpi : piIso.hom ≫ biproduct.π ((FrobeniusModuleCat.forget _).obj ∘ L) η =
      ModuleCat.ofHom (LinearMap.proj η) :=
    IsLimit.conePointUniqueUpToIso_inv_comp
      (biproduct.isLimit ((FrobeniusModuleCat.forget _).obj ∘ L))
      (ModuleCat.HasLimit.productLimitCone ((FrobeniusModuleCat.forget _).obj ∘ L)).isLimit
      (Discrete.mk η)
  rw [hpi]
  exact extendScalarsPureNormalFormIso_fac_proj q r p hp a c η

/-- Over a field with enough `r`-th roots of unity, the ramified base change of `E(r, a, c)`
splits into the direct sum of the rank-one modules `ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a)`. -/
def extendScalarsPureNormalFormIso (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ)
    (c : 𝕜ˣ) [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] :
    letI := Fintype.ofFinite (rootsOfUnity (r : ℕ) 𝕜)
    (extendScalars (algebraMap K (Ramified 𝕜 r))
        (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).obj (pureNormalForm q r p hp a c) ≅
      ⨁ fun η : rootsOfUnity (r : ℕ) 𝕜 ↦ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a) := by
  classical
  letI := Fintype.ofFinite (rootsOfUnity (r : ℕ) 𝕜)
  let L : rootsOfUnity (r : ℕ) 𝕜 → FrobeniusModuleCat _ :=
    fun η ↦ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a)
  let cmp := Functor.mapBiproduct (FrobeniusModuleCat.forget _) L
  let ψ := biproduct.lift (extendScalarsPureNormalFormProj q r p hp a c)
  let piIso :
      ModuleCat.of (Ramified 𝕜 r)
          (∀ η : rootsOfUnity (r : ℕ) 𝕜, (FrobeniusModuleCat.forget _).obj (L η)) ≅
        ⨁ ((FrobeniusModuleCat.forget _).obj ∘ L) :=
    ((biproduct.isLimit ((FrobeniusModuleCat.forget _).obj ∘ L)).conePointUniqueUpToIso
      (ModuleCat.HasLimit.productLimitCone
        ((FrobeniusModuleCat.forget _).obj ∘ L)).isLimit).symm
  let eAll := (extendScalarsPureNormalFormCarrierEquiv q r p hp a c).toModuleIso ≪≫ piIso
  have : IsIso ((FrobeniusModuleCat.forget _).map ψ) := by
    rw [(Iso.eq_comp_inv cmp).mpr (extendScalarsPureNormalFormIso_fac q r p hp a c)]
    exact (eAll ≪≫ cmp.symm).isIso_hom
  have : IsIso ψ := isIso_of_reflects_iso ψ (FrobeniusModuleCat.forget _)
  exact asIso ψ

end Splitting

/-- Projection compatibility of `extendScalarsPureNormalFormIso` onto the `η`-th direct summand. -/
@[simp]
theorem extendScalarsPureNormalFormIso_hom_π (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)]
    (η : rootsOfUnity (r : ℕ) 𝕜) :
    letI := Fintype.ofFinite (rootsOfUnity (r : ℕ) 𝕜)
    (extendScalarsPureNormalFormIso q r p hp a c).hom ≫ biproduct.π _ η =
      extendScalarsPureNormalFormProj q r p hp a c η := by
  dsimp [extendScalarsPureNormalFormIso]
  exact biproduct.lift_π _ η

end PureNormalForm

end TauCeti.meromorphicGerms
