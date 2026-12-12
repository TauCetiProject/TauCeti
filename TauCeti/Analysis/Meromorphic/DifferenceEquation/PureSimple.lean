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

section Helpers

private theorem hermite_fin_sum (r : ℕ+) (a : ℤ) :
    ∑ j : Fin r, (a + (j : ℤ)) / (r : ℤ) = a := by
  set rZ : ℤ := ((r : ℕ) : ℤ); have hr : 0 < rZ := Int.natCast_pos.mpr r.pos
  set q₀ := a / rZ; set m := a % rZ
  have hm0 : 0 ≤ m := Int.emod_nonneg a hr.ne'; have hmr : m < rZ := Int.emod_lt_of_pos a hr
  have hdecomp : a = rZ * q₀ + m := (Int.mul_ediv_add_emod a rZ).symm
  have hterm : ∀ j : Fin r,
      (a + (j : ℤ)) / rZ = q₀ + if rZ ≤ m + (j : ℤ) then 1 else 0 := fun j ↦ by
    have _ := Int.ofNat_lt.mpr j.isLt; rw [hdecomp, Int.add_assoc, Int.mul_add_ediv_left _ _ hr.ne']
    split_ifs with h
    · rw [show m + (j : ℤ) = rZ + (m + (j : ℤ) - rZ) from by ring, Int.add_ediv_of_dvd_left
        dvd_rfl, Int.ediv_self hr.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
    · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun j : Fin r ↦ rZ ≤ m + (j : ℤ)).card = m.toNat := by
    simp_rw [show ∀ j : Fin r, (rZ ≤ m + (j : ℤ)) ↔ (r : ℕ) - m.toNat ≤ (j : ℕ) from
      fun j ↦ by omega]
    exact (Finset.card_bij (fun (j : Fin r) _ ↦ (j : ℕ)) (fun j hj ↦ Finset.mem_Ico.mpr
      ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩) (fun _ _ _ _ ↦ Fin.ext) (fun k hk ↦ ⟨⟨k,
        (Finset.mem_Ico.mp hk).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_Ico.mp hk).1⟩, rfl⟩)).trans (by rw [Nat.card_Ico]; omega)
  rw [hcard, Int.toNat_of_nonneg hm0]; linarith [hdecomp]

private theorem order_prod_fin {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]
    (s : Finset ι) (w : ι → meromorphicGerms 𝕜 0) :
    order (∏ j ∈ s, w j) = ∑ j ∈ s, order (w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using order_coordinate_zpow (0 : 𝕜) 0
  | insert j s hj ih => rw [Finset.prod_insert hj, order_mul, ih, Finset.sum_insert hj]

end Helpers

section PureSimple

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

local notation "K" => meromorphicGerms 𝕜 0

private theorem ramifiedParameter_ne_zero (r : ℕ+) : Ramified.parameter 𝕜 r ≠ 0 := fun h ↦ by
  have hp := Ramified.parameter_pow (𝕜 := 𝕜) r
  rw [h, zero_pow r.ne_zero] at hp
  exact coordinate_ne_zero 0 ((algebraMap K (Ramified 𝕜 r)).injective (by simpa using hp.symm))

private theorem ramifiedConst_ne_zero (r : ℕ+) (c : 𝕜ˣ) :
    algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (c : 𝕜)) ≠ 0 := fun hz ↦
  c.ne_zero <| (algebraMap 𝕜 K).injective <|
    (algebraMap K (Ramified 𝕜 r)).injective (by simpa only [map_zero] using hz)

/-- Compatibility of `algebraMap : meromorphicGerms 𝕜 0 →+* Ramified 𝕜 r` with the shifts
`rescale q` and `Ramified.rescale 𝕜 r p` when `p^r = q`. -/
theorem pureSimpleCommute (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) :
    (algebraMap K (Ramified 𝕜 r)).comp ((rescale q).toRingEquiv : K →+* K) =
      ((Ramified.rescale 𝕜 r p : Ramified 𝕜 r ≃+* Ramified 𝕜 r) :
          Ramified 𝕜 r →+* Ramified 𝕜 r).comp
        (algebraMap K (Ramified 𝕜 r)) := by
  refine RingHom.ext fun f ↦ ?_; rw [RingHom.comp_apply, RingHom.comp_apply]
  change algebraMap K (Ramified 𝕜 r) (rescale q f) =
    Ramified.rescale 𝕜 r p (algebraMap K (Ramified 𝕜 r) f)
  rw [Ramified.rescale_algebraMap, hp]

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
        field_simp [ramifiedConst_ne_zero r c, ramifiedParameter_ne_zero r]).trans
        ((Ramified.rescale 𝕜 r p).symm_apply_apply x)
      right_inv := fun y ↦ by dsimp only; rw [(Ramified.rescale 𝕜 r p).apply_symm_apply]
                              simp only [Units.val_inv_eq_inv_val, map_inv₀, zpow_neg]
                              field_simp [ramifiedConst_ne_zero r c, ramifiedParameter_ne_zero r] }
  letI := ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_toLinearMap
    (Ramified.rescale 𝕜 r p) F
  ofFrobenius (ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r)) F.toLinearMap

/-- The underlying module of `ramifiedRankOne r p a c` is `Ramified 𝕜 r`. -/
theorem ramifiedRankOne_carrier (r : ℕ+) (p : 𝕜ˣ) (a : ℤ) (c : 𝕜ˣ) :
    (ramifiedRankOne r p a c).carrier = ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r) := rfl

/-- Action of the Frobenius operator on `ramifiedRankOne r p a c`. -/
@[simp]
theorem ramifiedRankOne_frobenius (r : ℕ+) (p : 𝕜ˣ) (a : ℤ) (c : 𝕜ˣ) (x : Ramified 𝕜 r) :
  (ramifiedRankOne r p a c).frobenius x = algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (c⁻¹ : 𝕜ˣ)) *
    Ramified.parameter 𝕜 r ^ a * Ramified.rescale 𝕜 r p x := by simp [ramifiedRankOne]; rfl

/-- The pure rational-slope module `E(r, a, c)` obtained by restricting scalars from
`Ramified 𝕜 r` to `meromorphicGerms 𝕜 0` on `ramifiedRankOne r p a c`. -/
def pureSimple (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) :
    FrobeniusModuleCat ((rescale q).toRingEquiv : K →+* K) :=
  (restrictScalars (algebraMap K (Ramified 𝕜 r)) (pureSimpleCommute q r p hp)).obj
    (ramifiedRankOne r p a c)

/-- Underlying `K`-linear identification `(pureSimple q r p hp a c).carrier ≃ₗ[K] Ramified 𝕜 r`. -/
def pureSimpleCarrierEquiv (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) :
    (pureSimple q r p hp a c).carrier ≃ₗ[K] Ramified 𝕜 r :=
  (((restrictScalarsCompForgetIso (algebraMap K (Ramified 𝕜 r)) (pureSimpleCommute q r p hp)).app
    (ramifiedRankOne r p a c)) ≪≫
    ModuleCat.restrictScalarsAlgebraMapIso (R := K) (S := Ramified 𝕜 r) _).toLinearEquiv

private theorem pureSimpleCarrierEquiv_apply_eq (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) (y : (pureSimple q r p hp a c).carrier) :
    pureSimpleCarrierEquiv q r p hp a c y = (restrictScalarsCompForgetIso (algebraMap K
      (Ramified 𝕜 r)) (pureSimpleCommute q r p hp)).hom.app (ramifiedRankOne r p a c) y :=
  ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := K) (S := Ramified 𝕜 r) (Ramified 𝕜 r) _

/-- `pureSimpleCarrierEquiv` intertwines the Frobenius of `E(r, a, c)` and `ramifiedRankOne`. -/
theorem pureSimpleCarrierEquiv_frobenius (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) (x : (pureSimple q r p hp a c).carrier) :
    pureSimpleCarrierEquiv q r p hp a c ((pureSimple q r p hp a c).frobenius x) =
      (ramifiedRankOne r p a c).frobenius (pureSimpleCarrierEquiv q r p hp a c x) := by
  rw [pureSimpleCarrierEquiv_apply_eq, pureSimpleCarrierEquiv_apply_eq]
  exact restrictScalarsCompForgetIso_hom_app_frobenius (algebraMap K (Ramified 𝕜 r))
    (pureSimpleCommute q r p hp) (ramifiedRankOne r p a c) x

/-- Inverse compatibility of `pureSimpleCarrierEquiv` with the Frobenius operators. -/
theorem pureSimpleCarrierEquiv_symm_frobenius (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) (y : Ramified 𝕜 r) :
    (pureSimpleCarrierEquiv q r p hp a c).symm ((ramifiedRankOne r p a c).frobenius y) =
      (pureSimple q r p hp a c).frobenius ((pureSimpleCarrierEquiv q r p hp a c).symm y) := by
  let e := pureSimpleCarrierEquiv q r p hp a c
  exact e.injective <| (e.apply_symm_apply _).trans <|
    (congrArg (ramifiedRankOne r p a c).frobenius (e.apply_symm_apply y).symm).trans
      (pureSimpleCarrierEquiv_frobenius q r p hp a c (e.symm y)).symm

section CompleteBase
variable [CompleteSpace 𝕜]

/-- The standard `K`-basis `1, u, ..., u^(r-1)` of `pureSimple q r p hp a c`. -/
def pureSimpleBasis (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) :
    Module.Basis (Fin r) K (pureSimple q r p hp a c).carrier :=
  (Ramified.basis 𝕜 r).map (pureSimpleCarrierEquiv q r p hp a c).symm

instance (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) :
    Module.Finite K (pureSimple q r p hp a c).carrier :=
  Module.Finite.of_basis (pureSimpleBasis q r p hp a c)

instance (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) :
    Module.Projective K (pureSimple q r p hp a c).carrier :=
  Module.Projective.of_basis (pureSimpleBasis q r p hp a c)

/-- The pure normal form `E(r, a, c)` has rank `r` over `meromorphicGerms 𝕜 0`. -/
theorem finrank_pureSimple (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) :
    Module.finrank K (pureSimple q r p hp a c).carrier = (r : ℕ) := by
  rw [Module.finrank_eq_card_basis (pureSimpleBasis q r p hp a c), Fintype.card_fin]

private def shiftModPerm (r : ℕ+) (a : ℤ) : Equiv.Perm (Fin r) :=
  haveI : NeZero (r : ℕ) := ⟨r.ne_zero⟩
  Equiv.addLeft ⟨(a % (r : ℤ)).toNat, by
    have hr : (0 : ℤ) < (r : ℕ) := Int.natCast_pos.mpr r.pos
    have _ := Int.emod_lt_of_pos a hr; omega⟩

private theorem val_shiftModPerm (r : ℕ+) (a : ℤ) (j : Fin r) :
    ((shiftModPerm r a j : ℕ) : ℤ) = (a + (j : ℤ)) % (r : ℤ) := by
  have hr : (0 : ℤ) < (r : ℕ) := Int.natCast_pos.mpr r.pos
  change ((((a % (r : ℤ)).toNat + (j : ℕ)) % (r : ℕ) : ℕ) : ℤ) = _
  rw [Int.natCast_emod, Nat.cast_add, Int.toNat_of_nonneg (Int.emod_nonneg a hr.ne'),
    Int.emod_add_emod]

private theorem frobenius_pureSimpleBasis (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) (j : Fin r) :
    (pureSimple q r p hp a c).frobenius (pureSimpleBasis q r p hp a c j) =
      (((c⁻¹ * p ^ (j : ℕ) : 𝕜ˣ) : 𝕜) • coordinate (0 : 𝕜) ^ ((a + (j : ℤ)) / (r : ℤ))) •
        pureSimpleBasis q r p hp a c (shiftModPerm r a j) := by
  let e := pureSimpleCarrierEquiv q r p hp a c; apply e.injective
  have hb : ∀ k : Fin r,
      e (pureSimpleBasis q r p hp a c k) = Ramified.parameter 𝕜 r ^ (k : ℕ) := fun k ↦ by
    rw [pureSimpleBasis, Module.Basis.map_apply, e.apply_symm_apply, Ramified.basis_apply]
  rw [pureSimpleCarrierEquiv_frobenius, map_smul, hb j, hb (shiftModPerm r a j),
    ramifiedRankOne_frobenius]
  have hu : Ramified.parameter 𝕜 r ^ (a + (j : ℤ)) =
      algebraMap K (Ramified 𝕜 r) (coordinate (0 : 𝕜) ^ ((a + (j : ℤ)) / (r : ℤ))) *
        Ramified.parameter 𝕜 r ^ (shiftModPerm r a j : ℕ) := by
    conv_lhs => rw [show a + (j : ℤ) = ((r : ℕ) : ℤ) * ((a + (j : ℤ)) / (r : ℤ)) +
      ((shiftModPerm r a j : ℕ) : ℤ) from
      by rw [val_shiftModPerm]; exact (Int.mul_ediv_add_emod _ _).symm]
    rw [zpow_add₀ (ramifiedParameter_ne_zero r), zpow_mul, zpow_natCast, Ramified.parameter_pow,
      ← map_zpow₀, zpow_natCast]
  rw [map_pow, Ramified.rescale_parameter, mul_pow, ← map_pow, ← map_pow,
    show algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (c⁻¹ : 𝕜ˣ)) * Ramified.parameter 𝕜 r ^ a *
        (algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K ((p : 𝕜) ^ (j : ℕ))) *
          Ramified.parameter 𝕜 r ^ (j : ℕ)) =
      algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (c⁻¹ * p ^ (j : ℕ) : 𝕜ˣ)) *
        Ramified.parameter 𝕜 r ^ (a + (j : ℤ)) by
      rw [zpow_add₀ (ramifiedParameter_ne_zero r), zpow_natCast, Units.val_mul,
        Units.val_pow_eq_pow_val, map_mul, map_mul]; ring,
    hu, Algebra.smul_def, Algebra.smul_def, map_mul]; ring

private theorem det_inv_systemMatrix_pureSimple (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) :
    ((((((pureSimple q r p hp a c).systemMatrix (pureSimpleBasis q r p hp a c))⁻¹ :
      GL (Fin r) K) : Matrix (Fin r) (Fin r) K).det)) =
      Equiv.Perm.sign (shiftModPerm r a) • ∏ j : Fin r,
        (((c⁻¹ * p ^ (j : ℕ) : 𝕜ˣ) : 𝕜) • coordinate 0 ^ ((a + (j : ℤ)) / (r : ℤ))) := by
  let M := pureSimple q r p hp a c; let b := pureSimpleBasis q r p hp a c
  let w : Fin r → K := fun j ↦
    ((c⁻¹ * p ^ (j : ℕ) : 𝕜ˣ) : 𝕜) • coordinate 0 ^ ((a + (j : ℤ)) / (r : ℤ))
  have hinv : ∀ i j, (((M.systemMatrix b)⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) i j =
      if i = shiftModPerm r a j then w j else 0 := fun i j ↦ by
    have hc := congrArg (b.coord i)
      ((M.frobenius_basis b j).symm.trans (frobenius_pureSimpleBasis q r p hp a c j))
    rw [map_sum] at hc; dsimp only [b] at hc
    simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      eq_comm] at hc
    exact hc
  rw [Matrix.det_apply]
  refine (Finset.sum_eq_single (shiftModPerm r a) (fun τ _ hτ ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  · obtain ⟨j, hj⟩ : ∃ j, τ j ≠ shiftModPerm r a j := by
      by_contra hall; push Not at hall; exact hτ (Equiv.ext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [hinv]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj), smul_zero]
  · exact congrArg (Equiv.Perm.sign (shiftModPerm r a) • ·) <| Finset.prod_congr rfl fun j _ ↦
      by rw [hinv]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- The determinant of the Frobenius matrix of `E(r, a, c)` has meromorphic order `-a`. -/
theorem order_det_systemMatrix_pureSimple (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) :
    order (((pureSimple q r p hp a c).systemMatrix (pureSimpleBasis q r p hp a c) :
      Matrix (Fin r) (Fin r) K).det) = -a := by
  let A := (pureSimple q r p hp a c).systemMatrix (pureSimpleBasis q r p hp a c)
  let w : Fin r → K := fun j ↦
    ((c⁻¹ * p ^ (j : ℕ) : 𝕜ˣ) : 𝕜) • coordinate 0 ^ ((a + (j : ℤ)) / (r : ℤ))
  have hord_inv : order ((A⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K).det = a := by
    rw [det_inv_systemMatrix_pureSimple q r p hp a c]
    obtain ⟨s, hs, hseq⟩ : ∃ s : 𝕜, s ≠ 0 ∧
        Equiv.Perm.sign (shiftModPerm r a) • ∏ j : Fin r, w j = s • ∏ j : Fin r, w j := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (shiftModPerm r a)) with h | h
      · exact ⟨1, one_ne_zero, by simp [h]⟩
      · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simp [h]⟩
    rw [hseq, order_smul_of_ne_zero hs, order_prod_fin]
    have hw : ∀ j : Fin r, order (w j) = ((a + (j : ℤ)) / (r : ℤ) : ℤ) := fun j ↦ by
      dsimp only [w]; rw [order_smul_of_ne_zero (Units.ne_zero _), order_coordinate_zpow]
    simp_rw [hw]; norm_cast; exact hermite_fin_sum r a
  have hadd := congrArg order <| show (A : Matrix (Fin r) (Fin r) K).det *
      ((A⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K).det = 1 by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [order_mul, hord_inv, show order (1 : K) = 0 from by
    simpa using order_coordinate_zpow (0 : 𝕜) 0] at hadd
  cases h : order (A : Matrix (Fin r) (Fin r) K).det with
  | top => simp [h] at hadd
  | coe m =>
    rw [h] at hadd
    exact congrArg ((↑) : ℤ → WithTop ℤ) <| eq_neg_of_add_eq_zero_left <|
      WithTop.coe_inj.mp (by simpa [WithTop.coe_add] using hadd)

private theorem ramifiedZeroCoord_rescale (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (w : Ramified 𝕜 r) :
    (Ramified.basis 𝕜 r).coord 0 (Ramified.rescale 𝕜 r p w) =
      rescale q ((Ramified.basis 𝕜 r).coord 0 w) := by
  let b := Ramified.basis 𝕜 r; conv_lhs => rw [← b.sum_repr w]
  rw [map_sum, map_sum]
  have hterm : ∀ j : Fin r, b.coord 0 (Ramified.rescale 𝕜 r p (b.repr w j • b j)) =
      if j = 0 then rescale q (b.repr w 0) else 0 := fun j ↦ by
    rw [show Ramified.rescale 𝕜 r p (b.repr w j • b j) =
        (rescale q (b.repr w j) * algebraMap 𝕜 K ((p : 𝕜) ^ (j : ℕ))) • b j by
      rw [Algebra.smul_def, map_mul, Ramified.rescale_algebraMap, hp, Ramified.basis_apply, map_pow,
        Ramified.rescale_parameter, mul_pow, ← map_pow, ← map_pow, Algebra.smul_def, map_mul]; ring,
      map_smul]
    by_cases hj : j = 0
    · subst hj; simp [Module.Basis.coord_apply, b.repr_self]
    · have hbj0 : b.coord 0 (b j) = 0 := by
        rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hj)]
      simp [hj, hbj0]
  dsimp only [b] at hterm ⊢; simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

private theorem ramifiedZeroCoord_mul_basis (r : ℕ+) (i j : Fin r) :
    (Ramified.basis 𝕜 r).coord 0 (Ramified.basis 𝕜 r i * Ramified.basis 𝕜 r j) =
      if (i : ℕ) + (j : ℕ) = 0 then (1 : K)
      else if (i : ℕ) + (j : ℕ) = r then coordinate 0 else 0 := by
  have hj0 : ∀ k : Fin r, k ≠ 0 → (Ramified.basis 𝕜 r).coord 0 (Ramified.basis 𝕜 r k) = 0 :=
    fun k hk ↦ by rw [Module.Basis.coord_apply, (Ramified.basis 𝕜 r).repr_self,
      Finsupp.single_eq_of_ne hk.symm]
  have hc1 : contract r (1 : K) 0 = 1 := by
    simpa [Module.Basis.coord_apply] using show (Ramified.basis 𝕜 r).coord 0 1 = 1 by
      rw [show (1 : Ramified 𝕜 r) = Ramified.basis 𝕜 r 0 by simp [Ramified.basis_apply],
        Module.Basis.coord_apply, (Ramified.basis 𝕜 r).repr_self, Finsupp.single_eq_same]
  rw [Ramified.basis_apply, Ramified.basis_apply, ← pow_add]
  by_cases h0 : (i : ℕ) + (j : ℕ) = 0
  · simp [h0, hc1]
  · simp only [h0, ↓reduceIte]
    by_cases hr : (i : ℕ) + (j : ℕ) = r
    · simp [hr, Ramified.parameter_pow, Algebra.algebraMap_eq_smul_one, map_smul, hc1]
    · simp only [hr, ↓reduceIte]
      by_cases hlt : (i : ℕ) + (j : ℕ) < (r : ℕ)
      · rw [← Ramified.basis_apply 𝕜 r ⟨_, hlt⟩]
        exact hj0 _ fun h ↦ h0 (congrArg Fin.val h)
      · rw [show (i : ℕ) + (j : ℕ) = (r : ℕ) + ((i : ℕ) + (j : ℕ) - r) from by omega, pow_add,
          Ramified.parameter_pow, ← Algebra.smul_def,
          ← Ramified.basis_apply 𝕜 r ⟨(i : ℕ) + (j : ℕ) - r, by omega⟩, map_smul,
          hj0 _ fun h ↦ by simp only [Fin.ext_iff, Fin.val_zero] at h; omega, smul_zero]

private def ramifiedDualPairing (r : ℕ+) :
    Ramified 𝕜 r →ₗ[K] Module.Dual K (Ramified 𝕜 r) where
  toFun x := ((Ramified.basis 𝕜 r).coord 0).comp (LinearMap.mulLeft K x)
  map_add' _ _ := by ext y; simp [add_mul]
  map_smul' _ _ := by ext y; simp

private theorem ramifiedDualPairing_injective (r : ℕ+) :
    Function.Injective (ramifiedDualPairing (𝕜 := 𝕜) r) :=
  (injective_iff_map_eq_zero _).mpr fun x hx ↦ (Ramified.basis 𝕜 r).ext_elem fun i ↦ by
    let b := Ramified.basis 𝕜 r
    let j : Fin r := ⟨if (i : ℕ) = 0 then 0 else r - i, by split_ifs <;> omega⟩
    have h0 : b.coord 0 (x * b j) = 0 := LinearMap.congr_fun hx (b j)
    rw [← b.sum_repr x] at h0; dsimp only [b] at h0
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul,
      ramifiedZeroCoord_mul_basis] at h0
    have huniq : ∀ t : Fin r, (if (t : ℕ) + (j : ℕ) = 0 then (1 : K)
        else if (t : ℕ) + (j : ℕ) = r then coordinate 0 else 0) ≠ 0 ↔ t = i := fun t ↦ by
      have ht := t.isLt; have hi := i.isLt; dsimp only [j]
      refine ⟨fun hne ↦ by_contra fun hti ↦ ?_, by rintro rfl; split_ifs <;>
        simp [one_ne_zero, coordinate_ne_zero] <;> omega⟩
      have hval : (t : ℕ) ≠ (i : ℕ) := fun h ↦ hti (Fin.ext h)
      split_ifs at hne with h1 h2 h3 h4 <;> simp_all [one_ne_zero, coordinate_ne_zero] <;> omega
    rw [Finset.sum_eq_single i (fun t _ ht ↦ by
      rw [show (if (t : ℕ) + (j : ℕ) = 0 then (1 : K)
          else if (t : ℕ) + (j : ℕ) = r then coordinate 0 else 0) = 0 from
        by_contra fun hc ↦ ht ((huniq t).mp hc), mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h0
    exact (mul_eq_zero.mp h0).elim (fun hx0 ↦ by simpa [b] using hx0)
      fun hnz ↦ absurd hnz ((huniq i).mpr rfl)

/-- The dual of `E(r, a, c)` is isomorphic to `E(r, -a, c⁻¹)`. -/
def pureSimpleDualIso (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) :
    (pureSimple q r p hp a c).dual ≅ pureSimple q r p hp (-a) c⁻¹ := by
  haveI : Module.Finite K (Ramified 𝕜 r) := Module.Finite.of_basis (Ramified.basis 𝕜 r)
  have hinj := ramifiedDualPairing_injective (𝕜 := 𝕜) r
  let eDual : (Ramified 𝕜 r) ≃ₗ[K] Module.Dual K (Ramified 𝕜 r) :=
    LinearEquiv.ofBijective (ramifiedDualPairing r) ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
        hinj⟩
  let c1 := pureSimpleCarrierEquiv q r p hp (-a) c⁻¹; let c2 := pureSimpleCarrierEquiv q r p hp a c
  refine (isoMkOfFrobenius (c1.toModuleIso ≪≫ eDual.toModuleIso ≪≫ c2.dualMap.toModuleIso)
    fun m ↦ ?_).symm
  have hEq : ((c1.toModuleIso ≪≫ eDual.toModuleIso ≪≫ c2.dualMap.toModuleIso).hom
      ((pureSimple q r p hp (-a) c⁻¹).frobenius m) :
      Module.Dual K (pureSimple q r p hp a c).carrier) =
      (pureSimple q r p hp a c).dualFrobenius
        ((c1.toModuleIso ≪≫ eDual.toModuleIso ≪≫ c2.dualMap.toModuleIso).hom m) := by
    rw [eq_dualFrobenius_iff]; intro y
    change (Ramified.basis 𝕜 r).coord 0 (c1 ((pureSimple q r p hp (-a) c⁻¹).frobenius m) *
        c2 ((pureSimple q r p hp a c).frobenius y)) =
      rescale q ((Ramified.basis 𝕜 r).coord 0 (c1 m * c2 y))
    rw [pureSimpleCarrierEquiv_frobenius, pureSimpleCarrierEquiv_frobenius,
      ramifiedRankOne_frobenius, ramifiedRankOne_frobenius, show
        (algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K ((c⁻¹)⁻¹ : 𝕜ˣ)) * Ramified.parameter 𝕜 r ^ (-a)
          * Ramified.rescale 𝕜 r p (c1 m)) * (algebraMap K (Ramified 𝕜 r) (algebraMap 𝕜 K (c⁻¹ :
            𝕜ˣ)) * Ramified.parameter 𝕜 r ^ a * Ramified.rescale 𝕜 r p (c2 y)) =
          Ramified.rescale 𝕜 r p (c1 m * c2 y) by
        rw [map_mul]; simp only [Units.val_inv_eq_inv_val, inv_inv, map_inv₀, zpow_neg]
        field_simp [ramifiedConst_ne_zero r c, ramifiedParameter_ne_zero r],
      ramifiedZeroCoord_rescale q r p hp]
  rw [frobenius_dual]; exact hEq

end CompleteBase

private theorem ramifiedOne_algebraMap (x : Ramified 𝕜 1) :
    algebraMap K (Ramified 𝕜 1) (Ramified.ringEquivGerm 𝕜 1 x) = x :=
  (Ramified.ringEquivGerm 𝕜 1).injective <| by
    rw [Ramified.ringEquivGerm_algebraMap]
    exact laurentSeries_injective (a := 0) <| by ext n; rw [laurentSeries_pullbackPow]; simp

private theorem ringEquivGerm_one_algebraMap (x : K) :
    Ramified.ringEquivGerm 𝕜 1 (algebraMap K (Ramified 𝕜 1) x) = x := by
  simpa only [RingEquiv.apply_symm_apply] using congrArg (Ramified.ringEquivGerm 𝕜 1)
    (ramifiedOne_algebraMap ((Ramified.ringEquivGerm 𝕜 1).symm x))

private def pureSimpleOneCarrierEquiv (q : 𝕜ˣ) (b : ℤ) (d : 𝕜ˣ) :
    (pureSimple q 1 q (by simp) b d).carrier ≃ₗ[K] K where
  toFun v := Ramified.ringEquivGerm 𝕜 1 (pureSimpleCarrierEquiv q 1 q (by simp) b d v)
  invFun x :=
    (pureSimpleCarrierEquiv q 1 q (by simp) b d).symm ((Ramified.ringEquivGerm 𝕜 1).symm x)
  map_add' _ _ := by simp
  map_smul' k v := by simp only [map_smul, Algebra.smul_def, map_mul, ringEquivGerm_one_algebraMap,
    Algebra.algebraMap_self, RingHom.id_apply]
  left_inv v := by simp
  right_inv x := by simp

private def extendScalarsPureSimpleOneHom (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (b : ℤ) (d : 𝕜ˣ) :
    pureSimple q 1 q (by simp) b d ⟶ pureSimple q r p hp ((r : ℤ) * b) d :=
  let f := algebraMap K (Ramified 𝕜 r); let h1q : q ^ ((1 : ℕ+) : ℕ) = q := by simp
  let e1 := pureSimpleOneCarrierEquiv q b d
  let e2 := pureSimpleCarrierEquiv q r p hp ((r : ℤ) * b) d
  let φK := e2.symm.toLinearMap.comp ((Algebra.linearMap K (Ramified 𝕜 r)).comp e1.toLinearMap)
  homMkOfFrobenius (ModuleCat.ofHom φK) fun v ↦ e2.injective <| by
    have he1 : ∀ w, e1 w = Ramified.ringEquivGerm 𝕜 1 (pureSimpleCarrierEquiv q 1 q h1q b d w) :=
      fun _ ↦ rfl
    rw [show e2 ((ModuleCat.ofHom φK) ((pureSimple q 1 q h1q b d).frobenius v)) =
        f (e1 ((pureSimple q 1 q h1q b d).frobenius v)) from e2.apply_symm_apply _,
      show e2 ((pureSimple q r p hp ((r : ℤ) * b) d).frobenius ((ModuleCat.ofHom φK) v)) =
        (ramifiedRankOne r p ((r : ℤ) * b) d).frobenius (f (e1 v)) by
        rw [pureSimpleCarrierEquiv_frobenius]
        exact congrArg (ramifiedRankOne r p ((r : ℤ) * b) d).frobenius (e2.apply_symm_apply _),
      he1, he1, pureSimpleCarrierEquiv_frobenius, ramifiedRankOne_frobenius,
      ramifiedRankOne_frobenius]
    simp only [map_mul, map_zpow₀, ringEquivGerm_one_algebraMap, Ramified.ringEquivGerm_parameter,
      Ramified.ringEquivGerm_rescale]
    dsimp only [f]
    rw [Ramified.rescale_algebraMap, hp, show algebraMap K (Ramified 𝕜 r) (coordinate (0 : 𝕜)) ^ b =
    Ramified.parameter 𝕜 r ^ ((r : ℤ) * b) by
      rw [← Ramified.parameter_pow, ← zpow_natCast, ← zpow_mul, mul_comm]]

private theorem extendScalarsPureSimpleOne_leftInv (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (b : ℤ) (d : 𝕜ˣ)
    (ψ : (extendScalars (algebraMap K (Ramified 𝕜 r)) (pureSimpleCommute q r p hp)).obj
      (pureSimple q 1 q (by simp) b d) ⟶ ramifiedRankOne r p ((r : ℤ) * b) d)
    (h1 : ψ.hom.f ((1 : Ramified 𝕜 r) ⊗ₜ[K,algebraMap K (Ramified 𝕜 r)]
      (pureSimpleOneCarrierEquiv q b d).symm 1) = (1 : Ramified 𝕜 r)) :
    ∀ t, (LinearMap.toSpanSingleton (Ramified 𝕜 r) _ ((1 : Ramified 𝕜 r) ⊗ₜ[K,
      algebraMap K (Ramified 𝕜 r)] (pureSimpleOneCarrierEquiv q b d).symm 1)) (ψ.hom.f t) = t := by
  let f := algebraMap K (Ramified 𝕜 r); let e1 := pureSimpleOneCarrierEquiv q b d
  let gLin := LinearMap.toSpanSingleton (Ramified 𝕜 r) _ ((1 : Ramified 𝕜 r) ⊗ₜ[K,f] e1.symm 1)
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul s v =>
    let s' : Ramified 𝕜 r := s
    have htm : (1 : Ramified 𝕜 r) ⊗ₜ[K,f] v =
        f (e1 v) • ((1 : Ramified 𝕜 r) ⊗ₜ[K,f] e1.symm 1) := by
      have hv : v = e1 v • e1.symm 1 := e1.injective (by simp)
      conv_lhs => rw [hv]
      refine (TensorProduct.smul_tmul _ _ _).symm.trans ?_
      change (e1 v • (1 : Ramified 𝕜 r)) ⊗ₜ[K,f] e1.symm 1 = _
      rw [show e1 v • (1 : Ramified 𝕜 r) = f (e1 v) by rw [Algebra.smul_def, mul_one]]
      exact (ModuleCat.ExtendScalars.smul_one_tmul f (f (e1 v)) (e1.symm 1)).symm
    have hkey : s' ⊗ₜ[K,f] v = (s' * f (e1 v)) • ((1 : Ramified 𝕜 r) ⊗ₜ[K,f] e1.symm 1) :=
      (ModuleCat.ExtendScalars.smul_one_tmul f s' v).symm.trans
        ((congrArg (s' • ·) htm).trans (smul_smul s' (f (e1 v)) _))
    exact (congrArg (gLin.comp ψ.hom.f.hom) hkey).trans <| (map_smul _ _ _).trans <|
      (congrArg (fun u ↦ (s' * f (e1 v)) • gLin u) h1).trans <| (congrArg ((s' * f (e1 v)) • ·) <|
        (LinearMap.toSpanSingleton_apply (Ramified 𝕜 r) _ _ 1).trans (one_smul _ _)).trans
        hkey.symm
  | add x y hx hy => exact (AddMonoidHom.eqLocusM (gLin.comp ψ.hom.f.hom).toAddMonoidHom
      (AddMonoidHom.id _)).add_mem hx hy

private def extendScalarsPureSimpleOne (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (b : ℤ) (d : 𝕜ˣ) :
    (extendScalars (algebraMap K (Ramified 𝕜 r)) (pureSimpleCommute q r p hp)).obj
        (pureSimple q 1 q (by simp) b d) ≅
      ramifiedRankOne r p ((r : ℤ) * b) d := by
  let f := algebraMap K (Ramified 𝕜 r); let h := pureSimpleCommute q r p hp
  let h1q : q ^ ((1 : ℕ+) : ℕ) = q := by simp
  let e1 := pureSimpleOneCarrierEquiv q b d
  let ψ := ((extendScalarsRestrictScalarsAdj f h).homEquiv
    (pureSimple q 1 q h1q b d) (ramifiedRankOne r p ((r : ℤ) * b) d)).symm
    (extendScalarsPureSimpleOneHom q r p hp b d)
  have h1 : ψ.hom.f ((1 : Ramified 𝕜 r) ⊗ₜ[K,f] e1.symm 1) = (1 : Ramified 𝕜 r) := by
    have hm : ψ.hom.f ((1 : Ramified 𝕜 r) ⊗ₜ[K,f] e1.symm 1) = f (e1 (e1.symm 1)) :=
      (extendScalarsRestrictScalarsAdj_homEquiv_symm_apply_one_tmul f h _ _ _ _).trans <|
        (congrArg ((restrictScalarsCompForgetIso f h).hom.app _) (congrArg (fun u ↦ u (e1.symm 1))
          (homMkOfFrobenius_hom_f (M := pureSimple q 1 q h1q b d)
            (N := pureSimple q r p hp ((r : ℤ) * b) d) _ _))).trans <|
          (pureSimpleCarrierEquiv_apply_eq q r p hp ((r : ℤ) * b) d _).symm.trans
            ((pureSimpleCarrierEquiv q r p hp ((r : ℤ) * b) d).apply_symm_apply _)
    simpa [e1] using hm
  let gLin : (ramifiedRankOne r p ((r : ℤ) * b) d).carrier →ₗ[Ramified 𝕜 r]
      ((extendScalars f h).obj (pureSimple q 1 q h1q b d)).carrier :=
    LinearMap.toSpanSingleton (Ramified 𝕜 r) _ ((1 : Ramified 𝕜 r) ⊗ₜ[K,f] e1.symm 1)
  have hleft := extendScalarsPureSimpleOne_leftInv q r p hp b d ψ h1
  have : IsIso ψ.hom.f := (ConcreteCategory.isIso_iff_bijective ψ.hom.f).mpr
    ⟨fun x₁ x₂ e ↦ (hleft x₁).symm.trans ((congrArg gLin e).trans (hleft x₂)),
      fun s : Ramified 𝕜 r ↦
      ⟨gLin s, (congrArg ψ.hom.f (LinearMap.toSpanSingleton_apply (Ramified 𝕜 r) _ _ s)).trans <|
        (map_smul ψ.hom.f.hom s _).trans <| (congrArg (s • ·) h1).trans (mul_one s)⟩⟩
  have : IsIso ((FrobeniusModuleCat.forget _).map ψ) := inferInstanceAs (IsIso ψ.hom.f)
  have : IsIso ψ := isIso_of_reflects_iso ψ (FrobeniusModuleCat.forget _); exact asIso ψ

/-- Tensoring `E(r, a, c)` by the rank-one integer-slope module `E(1, b, d)` shifts `(a, c)` to
`(a + r b, c d)`. -/
def pureSimpleTensorRankOneIso (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a b : ℤ) (c d : 𝕜ˣ) :
    pureSimple q r p hp a c ⊗ pureSimple q 1 q (by simp) b d ≅
      pureSimple q r p hp (a + (r : ℤ) * b) (c * d) := by
  let f := algebraMap K (Ramified 𝕜 r); let h := pureSimpleCommute q r p hp
  let eLid : (ramifiedRankOne r p a c ⊗ ramifiedRankOne r p ((r : ℤ) * b) d).carrier ≅
      (ramifiedRankOne r p (a + (r : ℤ) * b) (c * d)).carrier :=
    λ_ (ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r))
  let e3 : ramifiedRankOne r p a c ⊗ ramifiedRankOne r p ((r : ℤ) * b) d ≅
      ramifiedRankOne r p (a + (r : ℤ) * b) (c * d) :=
    isoMkOfFrobenius eLid fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul x y =>
        refine (congrArg eLid.hom (tensor_frobenius_tmul (ramifiedRankOne r p a c)
          (ramifiedRankOne r p ((r : ℤ) * b) d) x y)).trans ?_
        let x0 : Ramified 𝕜 r := x; let y0 : Ramified 𝕜 r := y
        let x' : Ramified 𝕜 r := (ramifiedRankOne r p a c).frobenius x0
        let y' : Ramified 𝕜 r := (ramifiedRankOne r p ((r : ℤ) * b) d).frobenius y0
        refine ((ModuleCat.MonoidalCategory.leftUnitor_hom_apply
            (M := ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r)) x' y').trans
            (smul_eq_mul x' y')).trans <| Eq.trans ?_ (congrArg
          (ramifiedRankOne r p (a + (r : ℤ) * b) (c * d)).frobenius
          ((ModuleCat.MonoidalCategory.leftUnitor_hom_apply
            (M := ModuleCat.of (Ramified 𝕜 r) (Ramified 𝕜 r)) x0 y0).trans
            (smul_eq_mul x0 y0))).symm
        have hx' : x' = _ := ramifiedRankOne_frobenius r p a c x0
        have hy' : y' = _ := ramifiedRankOne_frobenius r p ((r : ℤ) * b) d y0
        change x' * y' = (ramifiedRankOne r p (a + (r : ℤ) * b) (c * d)).frobenius (x0 * y0)
        rw [hx', hy', ramifiedRankOne_frobenius, zpow_add₀ (ramifiedParameter_ne_zero r), mul_inv,
          Units.val_mul, map_mul, map_mul, map_mul]; ring
      | add x y hx hy =>
        exact (AddMonoidHom.eqLocusM (eLid.hom.hom.toAddMonoidHom.comp
          (ramifiedRankOne r p a c ⊗ ramifiedRankOne r p ((r : ℤ) * b) d).frobenius.toAddMonoidHom)
          ((ramifiedRankOne r p (a + (r : ℤ) * b) (c * d)).frobenius.toAddMonoidHom.comp
            eLid.hom.hom.toAddMonoidHom)).add_mem hx hy
  exact restrictScalarsTensorIso f h (ramifiedRankOne r p a c) (pureSimple q 1 q (by simp) b d) ≪≫
    (restrictScalars f h).mapIso (whiskerLeftIso _ (extendScalarsPureSimpleOne q r p hp b d) ≪≫ e3)

private def pureSimpleIsoOfEqMulEquiv (r : ℕ+) (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ) :
    Ramified 𝕜 r ≃ₗ[K] Ramified 𝕜 r where
  toFun x := Ramified.parameter 𝕜 r ^ k * Ramified.kummer 𝕜 r η⁻¹ x
  invFun y := Ramified.kummer 𝕜 r η (Ramified.parameter 𝕜 r ^ (-k) * y)
  map_add' _ _ := by simp [mul_add]
  map_smul' s x := by simp [Algebra.smul_def]; ring
  left_inv x := by dsimp only; rw [← mul_assoc, ← zpow_add₀ (ramifiedParameter_ne_zero r),
    neg_add_cancel, zpow_zero, one_mul, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    AlgEquiv.one_apply]
  right_inv y := by dsimp only; rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    AlgEquiv.one_apply, ← mul_assoc, ← zpow_add₀ (ramifiedParameter_ne_zero r), add_neg_cancel,
    zpow_zero, one_mul]

private theorem pureSimpleIsoOfEqMul_frobenius (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) {c₁ c₂ : 𝕜ˣ} (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ)
    (hc : c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a) (m : (pureSimple q r p hp a c₁).carrier) :
    ((pureSimpleCarrierEquiv q r p hp a c₁).toModuleIso ≪≫
        (pureSimpleIsoOfEqMulEquiv r η k).toModuleIso ≪≫
        (pureSimpleCarrierEquiv q r p hp a c₂).symm.toModuleIso).hom
        ((pureSimple q r p hp a c₁).frobenius m) =
      (pureSimple q r p hp a c₂).frobenius
        (((pureSimpleCarrierEquiv q r p hp a c₁).toModuleIso ≪≫
          (pureSimpleIsoOfEqMulEquiv r η k).toModuleIso ≪≫
          (pureSimpleCarrierEquiv q r p hp a c₂).symm.toModuleIso).hom m) := by
  let e := pureSimpleIsoOfEqMulEquiv r η k
  let c1 := pureSimpleCarrierEquiv q r p hp a c₁; let c2 := pureSimpleCarrierEquiv q r p hp a c₂
  apply c2.injective
  have hL : c2 ((c1.toModuleIso ≪≫ e.toModuleIso ≪≫ c2.symm.toModuleIso).hom
      ((pureSimple q r p hp a c₁).frobenius m)) =
      e (c1 ((pureSimple q r p hp a c₁).frobenius m)) := c2.apply_symm_apply _
  have hR : c2 ((pureSimple q r p hp a c₂).frobenius ((c1.toModuleIso ≪≫ e.toModuleIso ≪≫
      c2.symm.toModuleIso).hom m)) = (ramifiedRankOne r p a c₂).frobenius (e (c1 m)) := by
    rw [pureSimpleCarrierEquiv_frobenius]
    exact congrArg (ramifiedRankOne r p a c₂).frobenius (c2.apply_symm_apply _)
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [pureSimpleCarrierEquiv_frobenius, ramifiedRankOne_frobenius, ramifiedRankOne_frobenius]
  change Ramified.parameter 𝕜 r ^ k * Ramified.kummer 𝕜 r η⁻¹ _ =
    _ * _ * Ramified.rescale 𝕜 r p (Ramified.parameter 𝕜 r ^ k * Ramified.kummer 𝕜 r η⁻¹ _)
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
def pureSimpleIsoOfEqMul (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ)
    {c₁ c₂ : 𝕜ˣ} (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ)
    (hc : c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a) :
    pureSimple q r p hp a c₁ ≅ pureSimple q r p hp a c₂ :=
  isoMkOfFrobenius ((pureSimpleCarrierEquiv q r p hp a c₁).toModuleIso ≪≫
      (pureSimpleIsoOfEqMulEquiv r η k).toModuleIso ≪≫
      (pureSimpleCarrierEquiv q r p hp a c₂).symm.toModuleIso)
    (pureSimpleIsoOfEqMul_frobenius q r p hp a η k hc)

private theorem pureSimpleIsoOfEqMul_apply (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) {c₁ c₂ : 𝕜ˣ} (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ)
    (hc : c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a) (m : (pureSimple q r p hp a c₁).carrier) :
    pureSimpleCarrierEquiv q r p hp a c₂
        ((pureSimpleIsoOfEqMul q r p hp a η k hc).hom.hom.f m) =
      Ramified.parameter 𝕜 r ^ k * Ramified.kummer 𝕜 r η⁻¹
        (pureSimpleCarrierEquiv q r p hp a c₁ m) := by
  rw [pureSimpleIsoOfEqMul, isoMkOfFrobenius_hom_hom_f]
  exact (pureSimpleCarrierEquiv q r p hp a c₂).apply_symm_apply _

/-- Projection from the ramified base change of `E(r, a, c)` onto the `η`-twisted rank-one
summand `ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a)`. -/
def extendScalarsPureSimpleProj (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ)
    (c : 𝕜ˣ) (η : rootsOfUnity (r : ℕ) 𝕜) :
    (extendScalars (algebraMap K (Ramified 𝕜 r)) (pureSimpleCommute q r p hp)).obj
        (pureSimple q r p hp a c) ⟶ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a) :=
  ((extendScalarsRestrictScalarsAdj (algebraMap K (Ramified 𝕜 r))
    (pureSimpleCommute q r p hp)).homEquiv _ _).symm
    (pureSimpleIsoOfEqMul q r p hp a η 0 (by simp)).hom

/-- Evaluation of `extendScalarsPureSimpleProj` on a pure tensor `1 ⊗ₜ m`. -/
theorem extendScalarsPureSimpleProj_one_tmul (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) (η : rootsOfUnity (r : ℕ) 𝕜) (m : (pureSimple q r p hp a c).carrier) :
    (extendScalarsPureSimpleProj q r p hp a c η).hom.f
        ((1 : Ramified 𝕜 r) ⊗ₜ[K,algebraMap K (Ramified 𝕜 r)] m) =
      Ramified.kummer 𝕜 r η⁻¹ (pureSimpleCarrierEquiv q r p hp a c m) :=
  (extendScalarsRestrictScalarsAdj_homEquiv_symm_apply_one_tmul (algebraMap K (Ramified 𝕜 r))
    (pureSimpleCommute q r p hp) (pureSimple q r p hp a c) _
    (pureSimpleIsoOfEqMul q r p hp a η 0 (by simp)).hom m).trans <|
    (pureSimpleCarrierEquiv_apply_eq q r p hp a (c * (η : 𝕜ˣ) ^ a) _).symm.trans <|
      (pureSimpleIsoOfEqMul_apply q r p hp a η 0 (by simp) m).trans (by simp)

private def rootsOfUnityEquivAlgHom (r : ℕ+) [CompleteSpace 𝕜]
    [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] :
    rootsOfUnity (r : ℕ) 𝕜 ≃ (Ramified 𝕜 r →ₐ[K] Ramified 𝕜 r) :=
  (((Normal.algHomEquivAut K (Ramified 𝕜 r) (Ramified 𝕜 r)).trans
    (Ramified.galEquivRootsOfUnity 𝕜 r)).trans (Equiv.inv _)).symm

private def extendScalarsPureSimpleCarrierEquiv (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) [CompleteSpace 𝕜]
    [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] :
    ((extendScalars (algebraMap K (Ramified 𝕜 r)) (pureSimpleCommute q r p hp)).obj
        (pureSimple q r p hp a c)).carrier ≃ₗ[Ramified 𝕜 r]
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
    (pureSimpleCarrierEquiv q r p hp a c)).trans
    ((TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi K
      (Ramified 𝕜 r) (Ramified 𝕜 r)).toLinearEquiv.trans
      (LinearEquiv.funCongrLeft (Ramified 𝕜 r) (Ramified 𝕜 r) (rootsOfUnityEquivAlgHom r)))

private theorem extendScalarsPureSimpleCarrierEquiv_one_tmul (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)]
    (m : (pureSimple q r p hp a c).carrier) (η : rootsOfUnity (r : ℕ) 𝕜) :
    extendScalarsPureSimpleCarrierEquiv q r p hp a c
        ((1 : Ramified 𝕜 r) ⊗ₜ[K,algebraMap K (Ramified 𝕜 r)] m) η =
      Ramified.kummer 𝕜 r η⁻¹ (pureSimpleCarrierEquiv q r p hp a c m) := by
  have := TauCeti.Algebra.IsFiniteSplit.isFiniteSplit_tensorProduct_of_splits K
    (Ramified 𝕜 r) (Ramified 𝕜 r) fun x ↦ Normal.splits inferInstance x
  change TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi K (Ramified 𝕜 r) (Ramified 𝕜 r)
      ((1 : Ramified 𝕜 r) ⊗ₜ[K] pureSimpleCarrierEquiv q r p hp a c m)
      (rootsOfUnityEquivAlgHom r η) = _
  rw [TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi_tmul, one_mul, show
    rootsOfUnityEquivAlgHom r η = (Normal.algHomEquivAut K (Ramified 𝕜 r) (Ramified 𝕜 r)).symm
      ((Ramified.galEquivRootsOfUnity 𝕜 r).symm η⁻¹) from by simp [rootsOfUnityEquivAlgHom],
    Ramified.galEquivRootsOfUnity_symm_apply, Normal.algHomEquivAut_symm_apply]; rfl

private def moduleCatPiIsoBiproduct {R : Type*} [Ring R] {J : Type*} [Fintype J] [DecidableEq J]
    (F : J → ModuleCat R) [HasBiproduct F] : ModuleCat.of R (∀ j, F j) ≅ ⨁ F where
  hom := ModuleCat.ofHom (∑ j : J, (biproduct.ι F j).hom.comp (LinearMap.proj j))
  inv := biproduct.desc fun j ↦ ModuleCat.ofHom (LinearMap.single R (fun i ↦ F i) j)
  hom_inv_id := by
    refine ModuleCat.hom_ext (LinearMap.ext fun g ↦ funext fun k ↦ ?_)
    have ht : ∀ j : J, (biproduct.desc fun i ↦ ModuleCat.ofHom (LinearMap.single R (fun i ↦ F i)
        i)).hom ((biproduct.ι F j).hom (g j)) = Pi.single j (g j) := fun j ↦ by
      change (biproduct.ι F j ≫ _).hom (g j) = _; rw [biproduct.ι_desc]; rfl
    simp [ModuleCat.hom_comp, LinearMap.coe_sum, Finset.sum_apply, map_sum, ht]
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun j ↦ ?_; rw [biproduct.ι_desc_assoc, Category.comp_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply, LinearMap.single_apply]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by rw [Pi.single_eq_of_ne hkj, map_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), Pi.single_eq_same]

private theorem moduleCatPiIsoBiproduct_hom_comp_π {R : Type*} [Ring R] {J : Type*} [Fintype J]
    [DecidableEq J] (F : J → ModuleCat R) [HasBiproduct F] (k : J) :
    (moduleCatPiIsoBiproduct F).hom ≫ biproduct.π F k = ModuleCat.ofHom (LinearMap.proj k) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
  simp only [moduleCatPiIsoBiproduct, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.coe_sum, Finset.sum_apply, map_sum, LinearMap.proj_apply]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
      change (biproduct.ι F j ≫ biproduct.π F k).hom (g j) = 0; rw [biproduct.ι_π_ne F hjk]; rfl)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  change (biproduct.ι F k ≫ biproduct.π F k).hom (g k) = g k; rw [biproduct.ι_π_self F k]; rfl

private theorem extendScalarsPureSimpleIso_fac (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ)
    (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ) [CompleteSpace 𝕜]
    [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] [Fintype (rootsOfUnity (r : ℕ) 𝕜)]
    [DecidableEq (rootsOfUnity (r : ℕ) 𝕜)] :
    let L : rootsOfUnity (r : ℕ) 𝕜 → FrobeniusModuleCat _ :=
      fun η ↦ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a)
    have : PreservesFiniteLimits (ModuleCat.extendScalars
        ((Ramified.rescale 𝕜 r p : Ramified 𝕜 r ≃+* Ramified 𝕜 r) :
          Ramified 𝕜 r →+* Ramified 𝕜 r)) := by rw [← RingEquiv.toRingHom_eq_coe]; infer_instance
    have : PreservesBiproduct L (FrobeniusModuleCat.forget _) :=
      preservesBiproduct_of_preservesProduct _
    (FrobeniusModuleCat.forget _).map (biproduct.lift (extendScalarsPureSimpleProj q r p hp a c)) ≫
      (Functor.mapBiproduct (FrobeniusModuleCat.forget _) L).hom =
      ((extendScalarsPureSimpleCarrierEquiv q r p hp a c).toModuleIso ≪≫
        moduleCatPiIsoBiproduct ((FrobeniusModuleCat.forget _).obj ∘ L)).hom := by
  dsimp only; let f := algebraMap K (Ramified 𝕜 r)
  let eAllL := extendScalarsPureSimpleCarrierEquiv q r p hp a c; rw [biproduct.map_lift_mapBiprod]
  refine biproduct.hom_ext _ _ fun η ↦ ?_; rw [biproduct.lift_π]
  change (FrobeniusModuleCat.forget _).map (extendScalarsPureSimpleProj q r p hp a c η) =
    eAllL.toModuleIso.hom ≫ ((moduleCatPiIsoBiproduct _).hom ≫ biproduct.π _ η)
  rw [moduleCatPiIsoBiproduct_hom_comp_π]
  let lhsL := ((FrobeniusModuleCat.forget _).map (extendScalarsPureSimpleProj q r p hp a c η)).hom
  let rhsL := (eAllL.toModuleIso.hom ≫ ModuleCat.ofHom (LinearMap.proj η)).hom
  refine ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
  induction t using TensorProduct.inductionOn with
  | tmul s m =>
    let s' : Ramified 𝕜 r := s; have hs := ModuleCat.ExtendScalars.smul_one_tmul f s' m
    exact (congrArg lhsL hs.symm).trans <| (map_smul lhsL s' _).trans <| Eq.trans (congrArg (s' • ·)
      <| (extendScalarsPureSimpleProj_one_tmul q r p hp a c η m).trans
        (extendScalarsPureSimpleCarrierEquiv_one_tmul q r p hp a c m η).symm) <|
      (map_smul rhsL s' _).symm.trans (congrArg rhsL hs)
  | add x y hx hy => exact (AddMonoidHom.eqLocusM
      lhsL.toAddMonoidHom rhsL.toAddMonoidHom).add_mem hx hy

/-- Over a field with enough `r`-th roots of unity, the ramified base change of `E(r, a, c)`
splits into the direct sum of the rank-one modules `ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a)`. -/
def extendScalarsPureSimpleIso (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ)
    (c : 𝕜ˣ) [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)] :
    letI := Fintype.ofFinite (rootsOfUnity (r : ℕ) 𝕜)
    (extendScalars (algebraMap K (Ramified 𝕜 r)) (pureSimpleCommute q r p hp)).obj
        (pureSimple q r p hp a c) ≅
      ⨁ fun η : rootsOfUnity (r : ℕ) 𝕜 ↦ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a) := by
  classical
  letI := Fintype.ofFinite (rootsOfUnity (r : ℕ) 𝕜)
  let L : rootsOfUnity (r : ℕ) 𝕜 → FrobeniusModuleCat _ :=
    fun η ↦ ramifiedRankOne r p a (c * (η : 𝕜ˣ) ^ a)
  have : PreservesFiniteLimits (ModuleCat.extendScalars
      ((Ramified.rescale 𝕜 r p : Ramified 𝕜 r ≃+* Ramified 𝕜 r) :
        Ramified 𝕜 r →+* Ramified 𝕜 r)) := by rw [← RingEquiv.toRingHom_eq_coe]; infer_instance
  have : PreservesBiproduct L (FrobeniusModuleCat.forget _) :=
    preservesBiproduct_of_preservesProduct _
  let cmp := Functor.mapBiproduct (FrobeniusModuleCat.forget _) L
  let ψ := biproduct.lift (extendScalarsPureSimpleProj q r p hp a c)
  let eAll := (extendScalarsPureSimpleCarrierEquiv q r p hp a c).toModuleIso ≪≫
    moduleCatPiIsoBiproduct ((FrobeniusModuleCat.forget _).obj ∘ L)
  have : IsIso ((FrobeniusModuleCat.forget _).map ψ) := by
    rw [(Iso.eq_comp_inv cmp).mpr (extendScalarsPureSimpleIso_fac q r p hp a c)]; exact
      (eAll ≪≫ cmp.symm).isIso_hom
  have : IsIso ψ := isIso_of_reflects_iso ψ (FrobeniusModuleCat.forget _); exact asIso ψ

/-- Projection compatibility of `extendScalarsPureSimpleIso` onto the `η`-th direct summand. -/
@[simp]
theorem extendScalarsPureSimpleIso_hom_π (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q)
    (a : ℤ) (c : 𝕜ˣ) [CompleteSpace 𝕜] [HasEnoughRootsOfUnity 𝕜 (r : ℕ)]
    (η : rootsOfUnity (r : ℕ) 𝕜) :
    letI := Fintype.ofFinite (rootsOfUnity (r : ℕ) 𝕜)
    (extendScalarsPureSimpleIso q r p hp a c).hom ≫ biproduct.π _ η =
      extendScalarsPureSimpleProj q r p hp a c η := by
  dsimp [extendScalarsPureSimpleIso]; exact biproduct.lift_π _ η

end PureSimple

end TauCeti.meromorphicGerms
