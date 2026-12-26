/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Ramification
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Dual
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.RestrictScalars
import TauCeti.Logic.Equiv.Fin.Basic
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
`c₂ = c₁ p^k η^a`, and split its ramified base change into rank-one pieces when `𝕜` is
complete and has enough `r`-th roots of unity.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque 355 (2013), §2.2.2.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) 16 (2007), Proposition 1.3 and Corollaries 1.5–1.7.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory TensorProduct ChangeOfRings TauCeti.FrobeniusModuleCat
open scoped Matrix ChangeOfRings Fin.CommRing

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace TauCeti.meromorphicGerms

section PureNormalForm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

local notation "K" => meromorphicGerms 𝕜 0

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
    (Ramified.rescale 𝕜 r p : Ramified 𝕜 r ≃+* Ramified 𝕜 r).toSemilinearEquiv.trans
      (LinearEquiv.smulOfNeZero _ _
        (algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (c⁻¹ : 𝕜ˣ)) *
          Ramified.parameter 𝕜 r ^ a)
        (mul_ne_zero ((map_ne_zero (algebraMap K (Ramified 𝕜 r))).mpr
            ((map_ne_zero (algebraMap 𝕜 K)).mpr c⁻¹.ne_zero))
          (zpow_ne_zero _ (Ramified.parameter_ne_zero 𝕜 r))))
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
  -- The semilinear composition first rescales `x` and then multiplies by the coefficient.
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
@[simp]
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

@[simp] theorem not_isZero_pureNormalForm (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) :
    ¬ IsZero (pureNormalForm q r p hp a c) := by
  intro h
  have : Subsingleton (pureNormalForm q r p hp a c).carrier :=
    ModuleCat.isZero_iff_subsingleton.mp ((FrobeniusModuleCat.forget _).map_isZero h)
  exact zero_ne_one ((pureNormalFormCarrierEquiv q r p hp a c).surjective.subsingleton.elim 0 1)

section CompleteBase
section

open scoped ModuleCat.Algebra
variable (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ)

/-- Identify the underlying vector space with scalar germs in the ramified coordinate. -/
def pureNormalFormGermEquiv : (pureNormalForm q r p hp a c).carrier ≃ₗ[𝕜] K where
  toAddEquiv := (pureNormalFormCarrierEquiv q r p hp a c).toAddEquiv.trans
    (Ramified.ringEquivGerm 𝕜 r).toAddEquiv
  map_smul' t x := by
    -- The structure field uses the underlying function of the composed additive equivalence.
    change Ramified.ringEquivGerm 𝕜 r (pureNormalFormCarrierEquiv q r p hp a c (t • x)) =
      t • Ramified.ringEquivGerm 𝕜 r (pureNormalFormCarrierEquiv q r p hp a c x)
    rw [← IsScalarTower.algebraMap_smul K t x, map_smul,
      Algebra.smul_def, Algebra.smul_def]
    simp

@[simp]
theorem pureNormalFormGermEquiv_apply (x : (pureNormalForm q r p hp a c).carrier) :
    pureNormalFormGermEquiv q r p hp a c x =
      Ramified.ringEquivGerm 𝕜 r (pureNormalFormCarrierEquiv q r p hp a c x) := by rfl

@[simp]
theorem pureNormalFormGermEquiv_symm_apply (y : K) :
    (pureNormalFormGermEquiv q r p hp a c).symm y =
      (pureNormalFormCarrierEquiv q r p hp a c).symm (.ofGerm y) := by
  apply (pureNormalFormGermEquiv q r p hp a c).injective
  rw [LinearEquiv.apply_symm_apply, pureNormalFormGermEquiv_apply,
    LinearEquiv.apply_symm_apply, Ramified.ringEquivGerm_ofGerm]

end

variable [CompleteSpace 𝕜]

/-- The standard `K`-basis `1, u, ..., u^(r-1)` of `pureNormalForm q r p hp a c`. -/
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

/-- The pure normal form `E(r, a, c)` has rank `r` over `meromorphicGerms 𝕜 0`. -/
@[simp]
theorem finrank_pureNormalForm (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ)
    (c : 𝕜ˣ) :
    Module.finrank K (pureNormalForm q r p hp a c).carrier = (r : ℕ) := by
  rw [Module.finrank_eq_card_basis (pureNormalFormBasis q r p hp a c), Fintype.card_fin]

/-- Action of the Frobenius operator of `E(r, a, c)` on `pureNormalFormBasis`. -/
theorem frobenius_pureNormalFormBasis (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) (j : Fin r) :
    (pureNormalForm q r p hp a c).frobenius (pureNormalFormBasis q r p hp a c j) =
      (((c⁻¹ * p ^ (j : ℕ) : 𝕜ˣ) : 𝕜) • coordinate (0 : 𝕜) ^ ((a + (j : ℤ)) / (r : ℤ))) •
        pureNormalFormBasis q r p hp a c (Equiv.addLeft (a : Fin r) j) := by
  apply (pureNormalFormCarrierEquiv q r p hp a c).injective
  rw [pureNormalFormCarrierEquiv_frobenius, map_smul,
    pureNormalFormCarrierEquiv_pureNormalFormBasis,
    pureNormalFormCarrierEquiv_pureNormalFormBasis, ramifiedRankOne_frobenius]
  have hu : Ramified.parameter 𝕜 r ^ (a + (j : ℤ)) =
      algebraMap K (Ramified 𝕜 r) (coordinate (0 : 𝕜) ^ ((a + (j : ℤ)) / (r : ℤ))) *
        Ramified.parameter 𝕜 r ^ (Equiv.addLeft (a : Fin r) j : ℕ) := by
    have hdiv : a + (j : ℤ) = (r : ℤ) * ((a + (j : ℤ)) / (r : ℤ)) +
        ((Equiv.addLeft (a : Fin r) j : ℕ) : ℤ) := by
      simpa only [Equiv.coe_addLeft, add_comm (a : Fin r)] using
        (Int.mul_ediv_add_val_add_intCast a j).symm
    conv_lhs => rw [hdiv]
    rw [zpow_add₀ (Ramified.parameter_ne_zero 𝕜 r), zpow_mul, zpow_natCast,
      Ramified.parameter_pow, ← map_zpow₀, zpow_natCast]
  rw [← zpow_natCast (Ramified.parameter 𝕜 r) (j : ℕ), Ramified.rescale_parameter_zpow]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Algebra.smul_def, map_mul, map_pow,
    zpow_natCast]
  rw [← zpow_natCast (Ramified.parameter 𝕜 r) (j : ℕ)]
  calc
    _ = algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (c⁻¹ : 𝕜ˣ)) *
        (algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (p : 𝕜))) ^ (j : ℕ) *
        (Ramified.parameter 𝕜 r ^ a * Ramified.parameter 𝕜 r ^ (j : ℤ)) := by ring
    _ = _ := by
      rw [← zpow_add₀ (Ramified.parameter_ne_zero 𝕜 r), hu]
      ring

private theorem det_inv_systemMatrix_pureNormalForm (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) :
    ((((((pureNormalForm q r p hp a c).systemMatrix
        (pureNormalFormBasis q r p hp a c))⁻¹ : GL (Fin r) K) :
          Matrix (Fin r) (Fin r) K).det)) =
      Equiv.Perm.sign (Equiv.addLeft (a : Fin r)) • ∏ j : Fin r,
        (((c⁻¹ * p ^ (j : ℕ) : 𝕜ˣ) : 𝕜) • coordinate 0 ^ ((a + (j : ℤ)) / (r : ℤ))) := by
  let M := pureNormalForm q r p hp a c
  let b := pureNormalFormBasis q r p hp a c
  let w : Fin r → K := fun j ↦
    ((c⁻¹ * p ^ (j : ℕ) : 𝕜ˣ) : 𝕜) • coordinate 0 ^ ((a + (j : ℤ)) / (r : ℤ))
  have hinv : ∀ i j, (((M.systemMatrix b)⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) i j =
      if i = Equiv.addLeft (a : Fin r) j then w j else 0 := fun i j ↦ by
    have hc := congrArg (b.coord i)
      ((M.frobenius_basis b j).symm.trans (frobenius_pureNormalFormBasis q r p hp a c j))
    rw [map_sum] at hc
    dsimp only [b] at hc
    simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hc
    exact hc
  let σ : Equiv.Perm (Fin r) := Equiv.addLeft (a : Fin r)
  have heq : (((M.systemMatrix b)⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) =
      (Matrix.diagonal w).submatrix σ.symm id := by
    apply Matrix.ext
    intro i j
    rw [hinv, Matrix.submatrix_apply, Matrix.diagonal_apply, id_eq]
    -- Express the nonzero entry condition using the permutation and its inverse.
    change (if i = σ j then w j else 0) = if σ.symm i = j then w (σ.symm i) else 0
    by_cases hij : σ.symm i = j
    · simp [σ.symm_apply_eq.mp hij]
    · simp [hij, mt σ.symm_apply_eq.mpr hij]
  -- Fold the module and basis abbreviations so the permuted-diagonal identity rewrites.
  change (((M.systemMatrix b)⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K).det = _
  rw [heq, Matrix.det_permute, Matrix.det_diagonal, Equiv.Perm.sign_symm]
  simp only [σ, w, Units.smul_def, zsmul_eq_mul]

/-- The determinant of the system matrix (the matrix `A` of `Y(qz) = A Y(z)` in
`pureNormalFormBasis`) of `E(r, a, c)` has meromorphic order `-a`. -/
@[simp↓]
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
        Equiv.Perm.sign (Equiv.addLeft (a : Fin r)) • ∏ j : Fin r, w j = s • ∏ j : Fin r, w j := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.addLeft (a : Fin r))) with h | h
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
  have hdet : (A : Matrix (Fin r) (Fin r) K).det *
      ((A⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [eq_inv_of_mul_eq_one_left hdet, order_inv, hord_inv]

private def pureNormalFormDualEquiv (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) :
    (pureNormalForm q r p hp (-a) c⁻¹).carrier ≃ₗ[K]
      Module.Dual K (pureNormalForm q r p hp a c).carrier :=
  (pureNormalFormCarrierEquiv q r p hp (-a) c⁻¹).trans
    ((Ramified.dualEquiv 𝕜 r).trans
      (pureNormalFormCarrierEquiv q r p hp a c).dualMap)

private theorem pureNormalFormDualEquiv_apply (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ)
    (m : (pureNormalForm q r p hp (-a) c⁻¹).carrier)
    (y : (pureNormalForm q r p hp a c).carrier) :
    pureNormalFormDualEquiv q r p hp a c m y =
      (Ramified.basis 𝕜 r).coord 0
        (pureNormalFormCarrierEquiv q r p hp (-a) c⁻¹ m *
          pureNormalFormCarrierEquiv q r p hp a c y) := by
  simp only [pureNormalFormDualEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    Ramified.dualEquiv_apply]

private def pureNormalFormDualCarrierIso (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) :
    (pureNormalForm q r p hp (-a) c⁻¹).carrier ≅ (pureNormalForm q r p hp a c).dual.carrier :=
  (pureNormalFormDualEquiv q r p hp a c).toModuleIso

private theorem pureNormalFormDualCarrierIso_hom_apply (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ)
    (m : (pureNormalForm q r p hp (-a) c⁻¹).carrier) :
    (pureNormalFormDualCarrierIso q r p hp a c).hom m =
      pureNormalFormDualEquiv q r p hp a c m := by
  -- `ofHom_apply` needs the codomain written as `ModuleCat.of` of the linear dual.
  change (pureNormalFormDualEquiv q r p hp a c).toModuleIso.hom m = _
  rw [LinearEquiv.toModuleIso_hom, ModuleCat.ofHom_apply, LinearEquiv.coe_toLinearMap]

private theorem pureNormalFormDualIso_frobenius (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ)
    (m : (pureNormalForm q r p hp (-a) c⁻¹).carrier) :
    (pureNormalFormDualCarrierIso q r p hp a c).hom
        ((pureNormalForm q r p hp (-a) c⁻¹).frobenius m) =
      (pureNormalForm q r p hp a c).dual.frobenius
        ((pureNormalFormDualCarrierIso q r p hp a c).hom m) := by
  simp only [pureNormalFormDualCarrierIso_hom_apply, frobenius_dual]
  -- The dual carrier bundles `Module.Dual` (see `dual_carrier`).
  -- State the equality in `Module.Dual` so that `eq_dualFrobenius_iff` can rewrite it.
  change pureNormalFormDualEquiv q r p hp a c
      ((pureNormalForm q r p hp (-a) c⁻¹).frobenius m) =
    (pureNormalForm q r p hp a c).dualFrobenius (pureNormalFormDualEquiv q r p hp a c m)
  let c1 := pureNormalFormCarrierEquiv q r p hp (-a) c⁻¹
  let c2 := pureNormalFormCarrierEquiv q r p hp a c
  rw [eq_dualFrobenius_iff]
  intro y
  simp only [pureNormalFormDualEquiv_apply]
  -- The scalar coefficients `c * u ^ (-a)` and `c⁻¹ * u ^ a` of the two Frobenius maps cancel.
  have hcancel : (algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K ((c⁻¹)⁻¹ : 𝕜ˣ)) *
        Ramified.parameter 𝕜 r ^ (-a) * Ramified.rescale 𝕜 r p (c1 m)) *
        (algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (c⁻¹ : 𝕜ˣ)) *
          Ramified.parameter 𝕜 r ^ a * Ramified.rescale 𝕜 r p (c2 y)) =
        Ramified.rescale 𝕜 r p (c1 m * c2 y) := by
    rw [map_mul]
    simp only [Units.val_inv_eq_inv_val, inv_inv, map_inv₀, zpow_neg]
    have hc_ne := (map_ne_zero (algebraMap K (Ramified 𝕜 r))).mpr
      ((map_ne_zero (algebraMap 𝕜 K)).mpr c.ne_zero)
    field_simp [hc_ne, Ramified.parameter_ne_zero 𝕜 r]
  rw [pureNormalFormCarrierEquiv_frobenius, pureNormalFormCarrierEquiv_frobenius,
    ramifiedRankOne_frobenius, ramifiedRankOne_frobenius, hcancel,
    Ramified.basis_coord_rescale, Fin.val_zero, pow_zero, one_smul, hp]
  simp only [c1, c2, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv]

/-- The dual of `E(r, a, c)` is isomorphic to `E(r, -a, c⁻¹)`. -/
def pureNormalFormDualIso (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ)
    (c : 𝕜ˣ) :
    (pureNormalForm q r p hp a c).dual ≅ pureNormalForm q r p hp (-a) c⁻¹ :=
  (isoMkOfFrobenius (pureNormalFormDualCarrierIso q r p hp a c)
    (pureNormalFormDualIso_frobenius q r p hp a c)).symm

/-- The isomorphism from `E(r, -a, c⁻¹)` to `E(r, a, c) dual` acts via the zeroth coordinate of
the product in `Ramified 𝕜 r`. By `FrobeniusModuleCat.dual_carrier`, the result is evaluated
as a linear form on the carrier of `E(r, a, c)`. -/
@[simp]
theorem pureNormalFormDualIso_inv_apply (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) (m : (pureNormalForm q r p hp (-a) c⁻¹).carrier)
    (y : (pureNormalForm q r p hp a c).carrier) :
    (show Module.Dual K (pureNormalForm q r p hp a c).carrier from
        (pureNormalFormDualIso q r p hp a c).inv.hom.f m) y =
      (Ramified.basis 𝕜 r).coord 0
        (pureNormalFormCarrierEquiv q r p hp (-a) c⁻¹ m *
          pureNormalFormCarrierEquiv q r p hp a c y) := by
  rw [pureNormalFormDualIso, Iso.symm_inv, isoMkOfFrobenius_hom_hom_f,
    pureNormalFormDualCarrierIso_hom_apply, pureNormalFormDualEquiv_apply]

/-- Pairing `E(r, a, c) dual` with `E(r, a, c)` via `pureNormalFormDualIso` recovers the dual
evaluation, using `FrobeniusModuleCat.dual_carrier` to view the dual element as a linear form. -/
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
    (pureNormalForm q 1 q (by simp) b d).carrier ≃ₗ[K] K :=
  (pureNormalFormCarrierEquiv q 1 q (by simp) b d).trans
    (AlgEquiv.ofCommutes (Ramified.ringEquivGerm 𝕜 1)
      (Ramified.ringEquivGerm_one_algebraMap 𝕜)).toLinearEquiv

private theorem pureNormalFormOneCarrierEquiv_apply (q : 𝕜ˣ) (b : ℤ) (d : 𝕜ˣ)
    (v : (pureNormalForm q 1 q (by simp) b d).carrier) :
    pureNormalFormOneCarrierEquiv q b d v =
      Ramified.ringEquivGerm 𝕜 1 (pureNormalFormCarrierEquiv q 1 q (by simp) b d v) :=
  rfl

private def extendScalarsPureNormalFormOneMap (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (b : ℤ) (d : 𝕜ˣ) :
    (pureNormalForm q 1 q (by simp) b d).carrier ⟶
      (pureNormalForm q r p hp ((r : ℤ) * b) d).carrier :=
  ModuleCat.ofHom <|
    (pureNormalFormCarrierEquiv q r p hp ((r : ℤ) * b) d).symm.toLinearMap.comp
      ((Algebra.linearMap K (Ramified 𝕜 r)).comp (pureNormalFormOneCarrierEquiv q b d).toLinearMap)

private theorem pureNormalFormCarrierEquiv_extendScalarsPureNormalFormOneMap (q : 𝕜ˣ) (r : ℕ+)
    (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (b : ℤ) (d : 𝕜ˣ)
    (v : (pureNormalForm q 1 q (by simp) b d).carrier) :
    pureNormalFormCarrierEquiv q r p hp ((r : ℤ) * b) d
        (extendScalarsPureNormalFormOneMap q r p hp b d v) =
      algebraMap K (Ramified 𝕜 r) (pureNormalFormOneCarrierEquiv q b d v) := by
  simp only [extendScalarsPureNormalFormOneMap, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Algebra.linearMap_apply, LinearEquiv.apply_symm_apply]

private def extendScalarsPureNormalFormOneHom (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (b : ℤ) (d : 𝕜ˣ) :
    pureNormalForm q 1 q (by simp) b d ⟶ pureNormalForm q r p hp ((r : ℤ) * b) d :=
  homMkOfFrobenius (extendScalarsPureNormalFormOneMap q r p hp b d) fun v ↦
    (pureNormalFormCarrierEquiv q r p hp ((r : ℤ) * b) d).injective <| by
      rw [pureNormalFormCarrierEquiv_frobenius,
        pureNormalFormCarrierEquiv_extendScalarsPureNormalFormOneMap,
        pureNormalFormCarrierEquiv_extendScalarsPureNormalFormOneMap,
        pureNormalFormOneCarrierEquiv_apply, pureNormalFormOneCarrierEquiv_apply,
        pureNormalFormCarrierEquiv_frobenius, ramifiedRankOne_frobenius,
        ramifiedRankOne_frobenius]
      simp only [map_mul, map_zpow₀, Ramified.ringEquivGerm_one_algebraMap,
        Ramified.ringEquivGerm_parameter, Ramified.ringEquivGerm_rescale]
      -- The base coordinate `z = u ^ r` raised to `b` is `u ^ (r * b)`.
      have hpow : algebraMap K (Ramified 𝕜 r) (coordinate (0 : 𝕜)) ^ b =
          Ramified.parameter 𝕜 r ^ ((r : ℤ) * b) := by
        rw [← Ramified.parameter_pow, ← zpow_natCast, ← zpow_mul, mul_comm]
      rw [Ramified.rescale_algebraMap, hp, hpow]

private theorem extendScalarsPureNormalFormOne_adj_apply_one_tmul (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (b : ℤ) (d : 𝕜ˣ)
    (v : (pureNormalForm q 1 q (by simp) b d).carrier) :
    (((extendRestrictScalarsAdj (algebraMap K (Ramified 𝕜 r))
        (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).homEquiv _ _).symm
      (extendScalarsPureNormalFormOneHom q r p hp b d)).hom.f
        ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] v) =
      algebraMap K (Ramified 𝕜 r) (pureNormalFormOneCarrierEquiv q b d v) := by
  let f := algebraMap K (Ramified 𝕜 r)
  let h := Ramified.algebraMap_comp_rescale 𝕜 r p hp
  have h1 := extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul f h
    (pureNormalForm q 1 q (by simp) b d) (ramifiedRankOne r p ((r : ℤ) * b) d)
    (extendScalarsPureNormalFormOneHom q r p hp b d) v
  have h2 := (pureNormalFormCarrierEquiv_apply_eq q r p hp ((r : ℤ) * b) d
    ((extendScalarsPureNormalFormOneHom q r p hp b d).hom.f v)).symm
  have h3 : pureNormalFormCarrierEquiv q r p hp ((r : ℤ) * b) d
      ((extendScalarsPureNormalFormOneHom q r p hp b d).hom.f v) =
      f (pureNormalFormOneCarrierEquiv q b d v) := by
    rw [extendScalarsPureNormalFormOneHom, homMkOfFrobenius_hom_f,
      pureNormalFormCarrierEquiv_extendScalarsPureNormalFormOneMap]
  exact h1.trans (h2.trans h3)

private theorem isIso_extendScalarsPureNormalFormOneIso (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (b : ℤ) (d : 𝕜ˣ) :
    let f := algebraMap K (Ramified 𝕜 r)
    let h := Ramified.algebraMap_comp_rescale 𝕜 r p hp
    let ψ := ((extendRestrictScalarsAdj f h).homEquiv _ _).symm
      (extendScalarsPureNormalFormOneHom q r p hp b d)
    IsIso ψ := by
  intro f h ψ
  let S := Ramified 𝕜 r
  let M := (pureNormalForm q 1 q (by simp) b d).carrier
  let g : M →ₗ[K] S :=
    (Algebra.linearMap K S).comp (pureNormalFormOneCarrierEquiv q b d).toLinearMap
  have hg : IsBaseChange S g :=
    IsBaseChange.comp_equiv (pureNormalFormOneCarrierEquiv q b d)
      (Algebra.linearMap K S) (IsBaseChange.linearMap K S)
  let e := (ModuleCat.extendRestrictScalarsAdj f).homEquiv M (ModuleCat.of S S)
  let g' := ModuleCat.ofHom (X := M) g ≫
    (ModuleCat.restrictScalarsAlgebraMapIso (R := K) (S := S) S).inv
  have hψ : ψ.hom.f = e.symm g' := by
    refine ModuleCat.ExtendScalars.hom_ext fun v ↦ ?_
    -- Restate the generator using the Frobenius carrier and its ring-map tensor notation.
    change ψ.hom.f ((1 : S) ⊗ₜ[K, f] v) = (e.symm g') ((1 : S) ⊗ₜ[K, f] v)
    rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul,
      extendScalarsPureNormalFormOne_adj_apply_one_tmul]
    simp only [g', ModuleCat.comp_apply]
    exact (ModuleCat.restrictScalarsAlgebraMapIso_inv_apply (R := K) (S := S) S (g v)).symm
  have : IsIso ((FrobeniusModuleCat.forget _).map ψ) := by
    rw [FrobeniusModuleCat.forget_map, hψ]
    exact ModuleCat.isIso_extendRestrictScalarsAdj_homEquiv_symm_of_isBaseChange hg
  exact isIso_of_reflects_iso ψ (FrobeniusModuleCat.forget _)

/-- Base change of the integral-slope normal form `E(1, b, d)` to `Ramified 𝕜 r` has
ramified exponent `r * b` and constant `d`. -/
def extendScalarsPureNormalFormOneIso (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (b : ℤ) (d : 𝕜ˣ) :
    (extendScalars (algebraMap K (Ramified 𝕜 r))
        (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).obj (pureNormalForm q 1 q (by simp) b d) ≅
      ramifiedRankOne r p ((r : ℤ) * b) d :=
  let f := algebraMap K (Ramified 𝕜 r)
  let h := Ramified.algebraMap_comp_rescale 𝕜 r p hp
  let ψ := ((extendRestrictScalarsAdj f h).homEquiv _ _).symm
    (extendScalarsPureNormalFormOneHom q r p hp b d)
  haveI : IsIso ψ := isIso_extendScalarsPureNormalFormOneIso q r p hp b d
  asIso ψ

/-- The scalar-change comparison sends `1 ⊗ₜ v` to the image of the degree-one germ of `v`
in the ramified field. -/
@[simp↓]
theorem extendScalarsPureNormalFormOneIso_hom_apply_one_tmul (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (b : ℤ) (d : 𝕜ˣ)
    (v : (pureNormalForm q 1 q (by simp) b d).carrier) :
    (extendScalarsPureNormalFormOneIso q r p hp b d).hom.hom.f
        ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] v) =
      algebraMap K (Ramified 𝕜 r)
        (Ramified.ringEquivGerm 𝕜 1 (pureNormalFormCarrierEquiv q 1 q (by simp) b d v)) := by
  rw [extendScalarsPureNormalFormOneIso, asIso_hom]
  exact (extendScalarsPureNormalFormOne_adj_apply_one_tmul q r p hp b d v).trans
    (congrArg (algebraMap K (Ramified 𝕜 r)) (pureNormalFormOneCarrierEquiv_apply q b d v))

private theorem ramified_leftUnitor_hom_tmul (r : ℕ+) (x y : Ramified 𝕜 r) :
    (λ_ (ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r))).hom (x ⊗ₜ[Ramified 𝕜 r] y) = x * y :=
  (ModuleCat.MonoidalCategory.leftUnitor_hom_apply
    (M := ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r)) x y).trans (smul_eq_mul x y)

/-- Multiplication identifies the tensor product of ramified rank-one modules with the rank-one
module with summed exponent and multiplied constant. -/
def ramifiedRankOneTensorIso (r : ℕ+) (p : 𝕜ˣ) (a b : ℤ) (c d : 𝕜ˣ) :
    ramifiedRankOne r p a c ⊗ ramifiedRankOne r p b d ≅
      ramifiedRankOne r p (a + b) (c * d) :=
  let eLid : (ramifiedRankOne r p a c ⊗ ramifiedRankOne r p b d).carrier ≅
      (ramifiedRankOne r p (a + b) (c * d)).carrier :=
    λ_ (ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r))
  isoMkOfFrobenius eLid <| map_tensor_frobenius
    (M := ramifiedRankOne r p a c) (N := ramifiedRankOne r p b d)
    (P := ramifiedRankOne r p (a + b) (c * d)) eLid.hom fun x y ↦ by
      let x0 : Ramified 𝕜 r := x
      let y0 : Ramified 𝕜 r := y
      let x' : Ramified 𝕜 r := (ramifiedRankOne r p a c).frobenius x0
      let y' : Ramified 𝕜 r := (ramifiedRankOne r p b d).frobenius y0
      have h1 : eLid.hom ((ramifiedRankOne r p a c ⊗ ramifiedRankOne r p b d).frobenius
            (x ⊗ₜ y)) = x' * y' := by
        refine (congrArg eLid.hom (tensor_frobenius_tmul (ramifiedRankOne r p a c)
          (ramifiedRankOne r p b d) x y)).trans ?_
        exact ramified_leftUnitor_hom_tmul r x' y'
      have h2 : x' * y' =
          (ramifiedRankOne r p (a + b) (c * d)).frobenius (x0 * y0) := by
        dsimp only [x', y']
        rw [ramifiedRankOne_frobenius, ramifiedRankOne_frobenius, ramifiedRankOne_frobenius,
          zpow_add₀ (Ramified.parameter_ne_zero 𝕜 r), mul_inv, Units.val_mul, map_mul, map_mul,
          map_mul]
        ring
      have h3 : (ramifiedRankOne r p (a + b) (c * d)).frobenius (x0 * y0) =
          (ramifiedRankOne r p (a + b) (c * d)).frobenius (eLid.hom (x ⊗ₜ y)) :=
        congrArg (ramifiedRankOne r p (a + b) (c * d)).frobenius
          (ramified_leftUnitor_hom_tmul r x0 y0).symm
      exact h1.trans (h2.trans h3)

/-- The ramified rank-one tensor comparison sends `x ⊗ₜ y` to `x * y`. -/
@[simp↓]
theorem ramifiedRankOneTensorIso_hom_apply_tmul (r : ℕ+) (p : 𝕜ˣ) (a b : ℤ)
    (c d : 𝕜ˣ) (x y : Ramified 𝕜 r) :
    (ramifiedRankOneTensorIso r p a b c d).hom.hom.f
        (TensorProduct.tmul (Ramified 𝕜 r) (M := (ramifiedRankOne r p a c).carrier)
          (N := (ramifiedRankOne r p b d).carrier) x y) = x * y := by
  dsimp only [ramifiedRankOneTensorIso]
  exact (ConcreteCategory.congr_hom (isoMkOfFrobenius_hom_hom_f _ _) _).trans
    (ramified_leftUnitor_hom_tmul r x y)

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
      (whiskerLeftIso _ (extendScalarsPureNormalFormOneIso q r p hp b d) ≪≫
        ramifiedRankOneTensorIso r p a ((r : ℤ) * b) c d)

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
    (whiskerLeft M1 (extendScalarsPureNormalFormOneIso q r p hp b d).hom ≫
        (ramifiedRankOneTensorIso r p a ((r : ℤ) * b) c d).hom).hom.f t =
      pureNormalFormCarrierEquiv q r p hp a c m *
        f (Ramified.ringEquivGerm 𝕜 1 (pureNormalFormCarrierEquiv q 1 q (by simp) b d n)) := by
  intro f h M1 N1 t
  -- Whiskering acts on the ordinary module tensor product after unfolding the carriers.
  erw [comp_hom_f, ModuleCat.comp_apply, whiskerLeft_hom_f]
  dsimp only [t]
  erw [ModuleCat.MonoidalCategory.whiskerLeft_apply,
    extendScalarsPureNormalFormOneIso_hom_apply_one_tmul,
    ramifiedRankOneTensorIso_hom_apply_tmul,
    ← pureNormalFormCarrierEquiv_apply_eq q r p hp a c m]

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
  let g := (whiskerLeft M1 (extendScalarsPureNormalFormOneIso q r p hp b d).hom ≫
    (ramifiedRankOneTensorIso r p a ((r : ℤ) * b) c d).hom)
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
    Ramified 𝕜 r ≃ₗ[K] Ramified 𝕜 r :=
  (Ramified.kummer 𝕜 r η⁻¹).toLinearEquiv.trans
    ((LinearEquiv.smulOfNeZero _ _ (Ramified.parameter 𝕜 r ^ k)
      (zpow_ne_zero _ (Ramified.parameter_ne_zero 𝕜 r))).restrictScalars K)

private theorem pureNormalFormIsoOfEqMulEquiv_apply (r : ℕ+) (η : rootsOfUnity (r : ℕ) 𝕜)
    (k : ℤ) (x : Ramified 𝕜 r) :
    pureNormalFormIsoOfEqMulEquiv r η k x =
      Ramified.parameter 𝕜 r ^ k * Ramified.kummer 𝕜 r η⁻¹ x :=
  rfl

private def pureNormalFormIsoOfEqMulCarrier (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c₁ c₂ : 𝕜ˣ) (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ) :
    (pureNormalForm q r p hp a c₁).carrier ≅ (pureNormalForm q r p hp a c₂).carrier :=
  (pureNormalFormCarrierEquiv q r p hp a c₁).toModuleIso ≪≫
    (pureNormalFormIsoOfEqMulEquiv r η k).toModuleIso ≪≫
    (pureNormalFormCarrierEquiv q r p hp a c₂).symm.toModuleIso

private theorem pureNormalFormIsoOfEqMulCarrier_apply (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) {c₁ c₂ : 𝕜ˣ} (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ)
    (m : (pureNormalForm q r p hp a c₁).carrier) :
    (pureNormalFormIsoOfEqMulCarrier q r p hp a c₁ c₂ η k).hom m =
      (pureNormalFormCarrierEquiv q r p hp a c₂).symm
        (pureNormalFormIsoOfEqMulEquiv r η k (pureNormalFormCarrierEquiv q r p hp a c₁ m)) := by
  simp only [pureNormalFormIsoOfEqMulCarrier, Iso.trans_hom, ModuleCat.hom_comp,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

private theorem pureNormalFormIsoOfEqMul_frobenius (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) {c₁ c₂ : 𝕜ˣ} (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ)
    (hc : c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a) (m : (pureNormalForm q r p hp a c₁).carrier) :
    (pureNormalFormIsoOfEqMulCarrier q r p hp a c₁ c₂ η k).hom
        ((pureNormalForm q r p hp a c₁).frobenius m) =
      (pureNormalForm q r p hp a c₂).frobenius
        ((pureNormalFormIsoOfEqMulCarrier q r p hp a c₁ c₂ η k).hom m) := by
  apply (pureNormalFormCarrierEquiv q r p hp a c₂).injective
  rw [pureNormalFormIsoOfEqMulCarrier_apply, pureNormalFormIsoOfEqMulCarrier_apply,
    LinearEquiv.apply_symm_apply, pureNormalFormCarrierEquiv_frobenius,
    pureNormalFormCarrierEquiv_frobenius, ramifiedRankOne_frobenius, ramifiedRankOne_frobenius,
    LinearEquiv.apply_symm_apply, pureNormalFormIsoOfEqMulEquiv_apply,
    pureNormalFormIsoOfEqMulEquiv_apply]
  have hk_comm : Ramified.kummer 𝕜 r η⁻¹
        (Ramified.rescale 𝕜 r p (pureNormalFormCarrierEquiv q r p hp a c₁ m)) =
      Ramified.rescale 𝕜 r p
        (Ramified.kummer 𝕜 r η⁻¹ (pureNormalFormCarrierEquiv q r p hp a c₁ m)) :=
    (RingEquiv.congr_fun (Ramified.commute_rescale_kummer (𝕜 := 𝕜) (d := r) p η⁻¹).eq
      (pureNormalFormCarrierEquiv q r p hp a c₁ m)).symm
  have hc' : (c₂⁻¹ : 𝕜ˣ) = c₁⁻¹ * (p⁻¹ : 𝕜ˣ) ^ k * ((η⁻¹ : 𝕜ˣ) ^ a) := by
    rw [hc]
    simp only [mul_inv, inv_zpow]
  rw [hc', map_mul (Ramified.rescale 𝕜 r p), Ramified.rescale_parameter_zpow]
  simp only [map_mul, map_zpow₀, Ramified.kummer_parameter,
    AlgEquiv.commutes (Ramified.kummer 𝕜 r η⁻¹), mul_zpow, Subgroup.coe_inv,
    Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, map_inv₀, inv_zpow]
  rw [hk_comm]
  have hp_ne := (map_ne_zero (algebraMap K (Ramified 𝕜 r))).mpr
    ((map_ne_zero (algebraMap 𝕜 K)).mpr p.ne_zero)
  field_simp [hp_ne]

/-- Rescaling `c` by a power `p^k` and an `r`-th root of unity `(η : 𝕜ˣ) ^ a` yields an
isomorphism `E(r, a, c₁) ≅ E(r, a, c₂)`. -/
def pureNormalFormIsoOfEqMul (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ)
    {c₁ c₂ : 𝕜ˣ} (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ)
    (hc : c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a) :
    pureNormalForm q r p hp a c₁ ≅ pureNormalForm q r p hp a c₂ :=
  isoMkOfFrobenius (pureNormalFormIsoOfEqMulCarrier q r p hp a c₁ c₂ η k)
    (pureNormalFormIsoOfEqMul_frobenius q r p hp a η k hc)

/-- Under `pureNormalFormCarrierEquiv`, `pureNormalFormIsoOfEqMul` multiplies by `u ^ k` and
applies the Kummer automorphism `η⁻¹`. -/
@[simp]
theorem pureNormalFormIsoOfEqMul_hom_apply (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) {c₁ c₂ : 𝕜ˣ} (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ)
    (hc : c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a) (m : (pureNormalForm q r p hp a c₁).carrier) :
    pureNormalFormCarrierEquiv q r p hp a c₂
        ((pureNormalFormIsoOfEqMul q r p hp a η k hc).hom.hom.f m) =
      Ramified.parameter 𝕜 r ^ k * Ramified.kummer 𝕜 r η⁻¹
        (pureNormalFormCarrierEquiv q r p hp a c₁ m) := by
  rw [pureNormalFormIsoOfEqMul, isoMkOfFrobenius_hom_hom_f,
    pureNormalFormIsoOfEqMulCarrier_apply, LinearEquiv.apply_symm_apply,
    pureNormalFormIsoOfEqMulEquiv_apply]

/-- The map from the ramified base change of `E(r, a, c)` to the `η`-twisted rank-one module.
It is a projection in the direct-sum splitting when `𝕜` is complete and has enough
`r`-th roots of unity. -/
def extendScalarsPureNormalFormProj (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ)
    (c : 𝕜ˣ) (η : rootsOfUnity (r : ℕ) 𝕜) :
    (extendScalars (algebraMap K (Ramified 𝕜 r))
        (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).obj (pureNormalForm q r p hp a c) ⟶
      ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a) :=
  ((extendRestrictScalarsAdj (algebraMap K (Ramified 𝕜 r))
    (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).homEquiv _ _).symm
    (pureNormalFormIsoOfEqMul q r p hp a η 0 (by simp)).hom

/-- The projection is adjoint to the change of parameter by the given root of unity. -/
theorem extendScalarsPureNormalFormProj_def (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) (η : rootsOfUnity (r : ℕ) 𝕜) :
    extendScalarsPureNormalFormProj q r p hp a c η =
      ((extendRestrictScalarsAdj (algebraMap K (Ramified 𝕜 r))
        (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).homEquiv _ _).symm
        (pureNormalFormIsoOfEqMul q r p hp a η 0 (by simp)).hom := (rfl)

/-- Evaluation of `extendScalarsPureNormalFormProj` on a pure tensor `1 ⊗ₜ m`. -/
@[simp↓]
theorem extendScalarsPureNormalFormProj_apply_one_tmul (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) (η : rootsOfUnity (r : ℕ) 𝕜)
    (m : (pureNormalForm q r p hp a c).carrier) :
    (extendScalarsPureNormalFormProj q r p hp a c η).hom.f
        ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] m) =
      Ramified.kummer 𝕜 r η⁻¹ (pureNormalFormCarrierEquiv q r p hp a c m) :=
  (extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul (algebraMap K (Ramified 𝕜 r))
    (Ramified.algebraMap_comp_rescale 𝕜 r p hp) (pureNormalForm q r p hp a c) _
    (pureNormalFormIsoOfEqMul q r p hp a η 0 (by simp)).hom m).trans <|
    (pureNormalFormCarrierEquiv_apply_eq q r p hp a (c * (η : 𝕜ˣ) ^ a) _).symm.trans <|
      (pureNormalFormIsoOfEqMul_hom_apply q r p hp a η 0 (by simp) m).trans
        (by rw [zpow_zero, one_mul])

private def extendScalarsPureNormalFormCarrierEquiv (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) [CompleteSpace 𝕜]
    [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] :
    ((extendScalars (algebraMap K (Ramified 𝕜 r))
        (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).obj (pureNormalForm q r p hp a c)).carrier ≃ₗ[
      Ramified 𝕜 r]
      ((η : rootsOfUnity (r : ℕ) 𝕜) →
        (FrobeniusModuleCat.forget _).obj (ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a))) :=
  -- Restricting scalars keeps Ramified 𝕜 r as the underlying field, so the scalar tower
  -- law below is the defining equation of its K-action.
  haveI : IsScalarTower K (Ramified 𝕜 r) ((ModuleCat.restrictScalars (algebraMap K
      (Ramified 𝕜 r))).obj (ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r))) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  letI := TauCeti.Algebra.IsFiniteSplit.isFiniteSplit_tensorProduct_of_splits K
    (Ramified 𝕜 r) (Ramified 𝕜 r) fun x ↦ Normal.splits inferInstance x
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (Ramified 𝕜 r)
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
  -- The restricted module has the same underlying field, so the first factor is sent by
  -- the identity. Expose the ordinary tensor product before evaluating the splitting:
  -- rewriting inside the bundled equivalence would require identifying the module carriers.
  change TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi K (Ramified 𝕜 r) (Ramified 𝕜 r)
      ((1 : Ramified 𝕜 r) ⊗ₜ[K] pureNormalFormCarrierEquiv q r p hp a c m)
      (((Ramified.algHomEquivRootsOfUnity 𝕜 r).trans (Equiv.inv _)).symm η) = _
  simp [TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi_tmul,
    Ramified.algHomEquivRootsOfUnity_symm_apply]

private theorem extendScalarsPureNormalFormIso_fac_proj (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) [CompleteSpace 𝕜]
    [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] (η : rootsOfUnity (r : ℕ) 𝕜) :
    (FrobeniusModuleCat.forget _).map (extendScalarsPureNormalFormProj q r p hp a c η) =
      (extendScalarsPureNormalFormCarrierEquiv q r p hp a c).toModuleIso.hom ≫
        ModuleCat.ofHom (LinearMap.proj η) := by
  refine ModuleCat.ExtendScalars.hom_ext fun m ↦ ?_
  -- The carrier of scalar extension uses the same tensor product as ordinary scalar extension.
  change ((FrobeniusModuleCat.forget _).map
      (extendScalarsPureNormalFormProj q r p hp a c η))
      ((1 : Ramified 𝕜 r) ⊗ₜ[K, algebraMap K (Ramified 𝕜 r)] m) = _
  erw [FrobeniusModuleCat.forget_map, extendScalarsPureNormalFormProj_apply_one_tmul,
    ModuleCat.comp_apply]
  exact (extendScalarsPureNormalFormCarrierEquiv_one_tmul q r p hp a c m η).symm

private def extendScalarsPureNormalFormPiIso (r : ℕ+) (p : 𝕜ˣ)
    (a : ℤ) (c : 𝕜ˣ)
    [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] :
    let L : rootsOfUnity (r : ℕ) 𝕜 → FrobeniusModuleCat _ :=
      fun η ↦ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a)
    ModuleCat.of (Ramified 𝕜 r)
            (∀ η : rootsOfUnity (r : ℕ) 𝕜, (FrobeniusModuleCat.forget _).obj (L η)) ≅
          ⨁ ((FrobeniusModuleCat.forget _).obj ∘ L) := by
  intro L
  exact ((biproduct.isLimit ((FrobeniusModuleCat.forget _).obj ∘ L)).conePointUniqueUpToIso
        (ModuleCat.HasLimit.productLimitCone
          ((FrobeniusModuleCat.forget _).obj ∘ L)).isLimit).symm

private theorem extendScalarsPureNormalFormIso_fac (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) [CompleteSpace 𝕜]
    [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] :
    let L : rootsOfUnity (r : ℕ) 𝕜 → FrobeniusModuleCat _ :=
      fun η ↦ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a)
    let piIso := extendScalarsPureNormalFormPiIso r p a c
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

private theorem isIso_extendScalarsPureNormalFormLift (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) [CompleteSpace 𝕜]
    [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] :
    IsIso (biproduct.lift (extendScalarsPureNormalFormProj q r p hp a c)) := by
  let L : rootsOfUnity (r : ℕ) 𝕜 → FrobeniusModuleCat _ :=
    fun η ↦ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a)
  let cmp := Functor.mapBiproduct (FrobeniusModuleCat.forget _) L
  let ψ := biproduct.lift (extendScalarsPureNormalFormProj q r p hp a c)
  let piIso := extendScalarsPureNormalFormPiIso r p a c
  let eAll := (extendScalarsPureNormalFormCarrierEquiv q r p hp a c).toModuleIso ≪≫ piIso
  have : IsIso ((FrobeniusModuleCat.forget _).map ψ) := by
    rw [(Iso.eq_comp_inv cmp).mpr (extendScalarsPureNormalFormIso_fac q r p hp a c)]
    exact (eAll ≪≫ cmp.symm).isIso_hom
  exact isIso_of_reflects_iso ψ (FrobeniusModuleCat.forget _)

/-- Over a field with enough `r`-th roots of unity, the ramified base change of `E(r, a, c)`
splits into the direct sum of the rank-one modules `ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a)`. -/
def extendScalarsPureNormalFormIso (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ)
    (c : 𝕜ˣ) [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] :
    (extendScalars (algebraMap K (Ramified 𝕜 r))
        (Ramified.algebraMap_comp_rescale 𝕜 r p hp)).obj (pureNormalForm q r p hp a c) ≅
      ⨁ fun η : rootsOfUnity (r : ℕ) 𝕜 ↦ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a) :=
  haveI := isIso_extendScalarsPureNormalFormLift q r p hp a c
  asIso (biproduct.lift (extendScalarsPureNormalFormProj q r p hp a c))

/-- Projection compatibility of `extendScalarsPureNormalFormIso` onto the `η`-th direct summand. -/
@[simp]
theorem extendScalarsPureNormalFormIso_hom_π (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)]
    (η : rootsOfUnity (r : ℕ) 𝕜) :
    (extendScalarsPureNormalFormIso q r p hp a c).hom ≫ biproduct.π _ η =
      extendScalarsPureNormalFormProj q r p hp a c η := by
  rw [extendScalarsPureNormalFormIso, asIso_hom]
  exact biproduct.lift_π _ η

end PureNormalForm

end TauCeti.meromorphicGerms
