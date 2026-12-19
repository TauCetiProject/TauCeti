/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.SkewLaurent.Ext.Basic
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.BirkhoffGuenther
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PositiveSlope
import Mathlib.LinearAlgebra.Matrix.Vec
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Morphisms and extensions between integral-slope normal forms

Let `𝕜` be a nontrivially normed field, `K = 𝕜({z})` the field of meromorphic germs at zero, and
`σ` the shift `f(z) ↦ f(qz)` for a unit `q`. A difference module is in *integral-slope normal
form* of slope `μ` in a basis when its system matrix there is `z^(-μ) C`, with `C` constant and
invertible. Let `N` and `M` be in normal form of slopes `ν` and `μ`, with bases indexed by `ι`
and `κ`. In these bases, the difference operator `f ↦ Φ_M ∘ f ∘ Φ_N⁻¹ - f` on `N →ₗ M`, whose
kernel and cokernel compute `Hom(N, M)` and `Ext¹(N, M)`, becomes a block difference operator
(`systemMatrix_mul_toMatrix_homFrobeniusSubOne`). Consequently:

* if `μ ≠ ν`, the operator is injective and there are no nonzero morphisms `N ⟶ M`
  (`subsingleton_hom_of_ne`);
* if `ν < μ`, `‖q‖ < 1` and `𝕜` is complete, the operator is bijective
  (`homFrobeniusSubOne_bijective_of_lt`), so every extension of `N` by `M` splits
  (`subsingleton_extOne_of_lt`);
* if `μ < ν`, `‖q‖ < 1` and `𝕜` is complete, the Laurent polynomials
  `∑_{-ν ≤ ℓ < -μ} U_ℓ z^ℓ` with constant `κ × ι` matrices `U_ℓ` represent the cokernel exactly
  once (`blockLaurentPolyAddEquivCokerHom`), which identifies `Ext¹(N, M)` with `ν - μ` copies of
  `Matrix κ ι 𝕜` (`blockLaurentPolyAddEquivExtOne`). The cokernel of the block operator is a
  `𝕜`-vector space of dimension `|κ| |ι| (ν - μ)` (`finrank_quotient_range_blockDiffOp`).

The statements allow any automorphism `σ` of `K` that agrees with `rescale q`. This covers the
generator of an action of `Multiplicative ℤ` acting through `rescale q`, which is the form of the
shift required by the comparison `extOneAddEquivCokerHom` with `Ext`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §§3.1–3.2 and Appendix A.7.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse **16** (2007), §1.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian Function Module Multiplicative
open scoped Kronecker Matrix

namespace TauCeti.FrobeniusModuleCat

open meromorphicGerms

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section NormalForm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "K" => meromorphicGerms 𝕜 0

variable {q : 𝕜ˣ} {σ : meromorphicGerms 𝕜 0 ≃+* meromorphicGerms 𝕜 0}
  {N M : FrobeniusModuleCat (σ : meromorphicGerms 𝕜 0 →+* meromorphicGerms 𝕜 0)}
  {b : Basis ι (meromorphicGerms 𝕜 0) N.carrier} {c : Basis κ (meromorphicGerms 𝕜 0) M.carrier}
  {μ ν : ℤ} {A : GL κ 𝕜} {B : GL ι 𝕜}
  (hσ : ∀ f, σ f = rescale q f)
  (hN : (N.systemMatrix b).val =
    coordinate (0 : 𝕜) ^ (-ν) • B.val.map (algebraMap 𝕜 (meromorphicGerms 𝕜 0)))
  (hM : (M.systemMatrix c).val =
    coordinate (0 : 𝕜) ^ (-μ) • A.val.map (algebraMap 𝕜 (meromorphicGerms 𝕜 0)))
include hσ hN hM

/-- For modules in integral-slope normal form `z^(-ν) B` and `z^(-μ) A`, clearing the system
matrix of the target turns the difference operator on `N →ₗ M` into the block operator
`X ↦ X(qz) z^(-ν) B - z^(-μ) A X`. -/
theorem systemMatrix_mul_toMatrix_homFrobeniusSubOne (f : N.carrier →ₗ[K] M.carrier) :
    (M.systemMatrix c).val * LinearMap.toMatrix b c (homFrobeniusSubOne N M f) =
      blockDiffOp q μ ν A.val B.val (LinearMap.toMatrix b c f) := by
  have hmap : (LinearMap.toMatrix b c f).map σ = (LinearMap.toMatrix b c f).map (rescale q) :=
    congrArg _ (funext hσ)
  rw [toMatrix_homFrobeniusSubOne, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Units.mul_inv, Matrix.one_mul, blockDiffOp_apply, hmap, hN, hM]

omit hσ hN in
private theorem val_inv_systemMatrix :
    ((M.systemMatrix c)⁻¹).val = coordinate (0 : 𝕜) ^ μ • (A⁻¹).val.map (algebraMap 𝕜 K) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← zpow_add₀ (coordinate_ne_zero 0),
    neg_add_cancel, zpow_zero, one_smul, ← Matrix.map_mul, Units.mul_inv,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- When the source has the smaller slope, the vectorized difference operator on `N →ₗ M` is the
normalized positive-slope operator of the gap `μ - ν`. -/
private theorem vec_toMatrix_homFrobeniusSubOne (hνμ : ν < μ) (f : N.carrier →ₗ[K] M.carrier) :
    (LinearMap.toMatrix b c (homFrobeniusSubOne N M f)).vec =
      monomialMulRescaleSub q (μ - ν).toNat ((B.val)ᵀ ⊗ₖ (A⁻¹).val)
        (LinearMap.toMatrix b c f).vec := by
  set X := LinearMap.toMatrix b c f
  have hmap : X.map σ = X.map (rescale q) := congrArg _ (funext hσ)
  have hgap : coordinate (0 : 𝕜) ^ (-ν) * coordinate (0 : 𝕜) ^ μ =
      coordinate (0 : 𝕜) ^ (μ - ν).toNat := by
    rw [← zpow_add₀ (coordinate_ne_zero 0), ← zpow_natCast, Int.toNat_of_nonneg (by omega),
      neg_add_eq_sub]
  have hkron : ((((B.val)ᵀ ⊗ₖ (A⁻¹).val).map (algebraMap 𝕜 K)).mulVec (X.map (rescale q)).vec) =
      ((A⁻¹).val.map (algebraMap 𝕜 K) * X.map (rescale q) * B.val.map (algebraMap 𝕜 K)).vec := by
    rw [Matrix.map_kronecker, Matrix.transpose_map, Matrix.kronecker_mulVec_vec,
      Matrix.transpose_transpose]
  rw [toMatrix_homFrobeniusSubOne, val_inv_systemMatrix hM, hN, hmap, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, smul_smul, hgap, Matrix.vec_sub, Matrix.vec_smul, ← hkron]
  funext p
  simp [Matrix.mulVec, dotProduct, Matrix.vec_map, Algebra.smul_def, X]

/-- Between integral-slope normal forms of distinct slopes, the difference operator on `N →ₗ M`
is injective. -/
theorem homFrobeniusSubOne_injective_of_ne (hμν : μ ≠ ν) :
    Injective (homFrobeniusSubOne N M) := by
  intro f g h
  apply (LinearMap.toMatrix b c).injective
  rcases lt_or_gt_of_ne hμν with hlt | hgt
  · apply blockDiffOp_injective q hlt A B
    rw [← systemMatrix_mul_toMatrix_homFrobeniusSubOne hσ hN hM,
      ← systemMatrix_mul_toMatrix_homFrobeniusSubOne hσ hN hM, h]
  · apply Matrix.vec_inj.mp
    apply monomialMulRescaleSub_injective q (by omega : 0 < (μ - ν).toNat)
    rw [← vec_toMatrix_homFrobeniusSubOne hσ hN hM hgt,
      ← vec_toMatrix_homFrobeniusSubOne hσ hN hM hgt, h]

/-- **Hom vanishing between distinct slopes.** There are no nonzero morphisms between modules in
integral-slope normal forms of distinct slopes. -/
theorem subsingleton_hom_of_ne (hμν : μ ≠ ν) : Subsingleton (N ⟶ M) :=
  ⟨fun f g ↦ hom_ext <| ModuleCat.hom_ext <| homFrobeniusSubOne_injective_of_ne hσ hN hM hμν <| by
    rw [homFrobeniusSubOne_hom_eq_zero, homFrobeniusSubOne_hom_eq_zero]⟩

/-- When the source has the smaller slope, `‖q‖ < 1` and `𝕜` is complete, the difference operator
on `N →ₗ M` is bijective. -/
theorem homFrobeniusSubOne_bijective_of_lt [CompleteSpace 𝕜] (hq : ‖(q : 𝕜)‖ < 1)
    (hνμ : ν < μ) : Bijective (homFrobeniusSubOne N M) := by
  let e := (LinearMap.toMatrix b c).toEquiv.trans (Matrix.vecLinearEquiv K).toEquiv
  have he (f : N.carrier →ₗ[K] M.carrier) : e f = (LinearMap.toMatrix b c f).vec := by
    simp [e, Matrix.vecLinearEquiv_apply]
  apply (Bijective.of_comp_iff' e.bijective _).mp
  have hcomp : e ∘ homFrobeniusSubOne N M =
      monomialMulRescaleSub q (μ - ν).toNat ((B.val)ᵀ ⊗ₖ (A⁻¹).val) ∘ e := by
    funext f
    simp only [comp_apply, he, vec_toMatrix_homFrobeniusSubOne hσ hN hM hνμ]
  rw [hcomp]
  exact (monomialMulRescaleSub_bijective q hq (by omega) _).comp e.bijective

/-- A matrix `Y` lies in the range of the block operator exactly when the map with matrix
`A_M⁻¹ Y` lies in the range of the difference operator on `N →ₗ M`. -/
private theorem toLin_inv_systemMatrix_mul_mem_range_iff (Y : Matrix κ ι (K)) :
    Matrix.toLin b c (((M.systemMatrix c)⁻¹).val * Y) ∈
        LinearMap.range (homFrobeniusSubOne N M) ↔
      Y ∈ LinearMap.range (blockDiffOp q μ ν A.val B.val) := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨LinearMap.toMatrix b c g, ?_⟩
    rw [← systemMatrix_mul_toMatrix_homFrobeniusSubOne hσ hN hM, hg, LinearMap.toMatrix_toLin,
      ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  · rintro ⟨X, hX⟩
    refine ⟨Matrix.toLin b c X, (LinearMap.toMatrix b c).injective ?_⟩
    rw [LinearMap.toMatrix_toLin, ← Matrix.one_mul (LinearMap.toMatrix b c _),
      ← Units.inv_mul (M.systemMatrix c), Matrix.mul_assoc,
      systemMatrix_mul_toMatrix_homFrobeniusSubOne hσ hN hM, LinearMap.toMatrix_toLin, hX]

/-- A Laurent polynomial tuple representing the class of `A_M X_f` in the cokernel of the block
operator gives a representative of the class of `f` in the cokernel of the difference operator. -/
private theorem mk_toLin_eq_mk_of_eq [CompleteSpace 𝕜] (hq : ‖(q : 𝕜)‖ < 1) (hμν : μ < ν)
    {u : Fin (ν - μ).toNat → Matrix κ ι 𝕜} {f : N.carrier →ₗ[K] M.carrier}
    (hu : blockLaurentPolyEquivQuotientRange q hq hμν A B u =
      Submodule.Quotient.mk ((M.systemMatrix c).val * LinearMap.toMatrix b c f)) :
    (Submodule.Quotient.mk (Matrix.toLin b c
        (((M.systemMatrix c)⁻¹).val * blockLaurentPolyToGerm μ ν u)) :
      (N.carrier →ₗ[K] M.carrier) ⧸
        LinearMap.range (homFrobeniusSubOne N M)) = Submodule.Quotient.mk f := by
  rw [blockLaurentPolyEquivQuotientRange_apply, Submodule.Quotient.eq] at hu
  have hsub : Matrix.toLin b c (((M.systemMatrix c)⁻¹).val * blockLaurentPolyToGerm μ ν u) - f =
      Matrix.toLin b c (((M.systemMatrix c)⁻¹).val * (blockLaurentPolyToGerm μ ν u -
        (M.systemMatrix c).val * LinearMap.toMatrix b c f)) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
      map_sub, Matrix.toLin_toMatrix]
  rw [Submodule.Quotient.eq, hsub, toLin_inv_systemMatrix_mul_mem_range_iff hσ hN hM]
  exact hu

private theorem bijective_mk_toLin_blockLaurentPolyToGerm [CompleteSpace 𝕜]
    (hq : ‖(q : 𝕜)‖ < 1) (hμν : μ < ν) :
    Bijective fun u : Fin (ν - μ).toNat → Matrix κ ι 𝕜 ↦
      (Submodule.Quotient.mk (Matrix.toLin b c
        (((M.systemMatrix c)⁻¹).val * blockLaurentPolyToGerm μ ν u)) :
          (N.carrier →ₗ[K] M.carrier) ⧸
            LinearMap.range (homFrobeniusSubOne N M)) := by
  let E := blockLaurentPolyEquivQuotientRange q hq hμν A B
  refine ⟨fun u v huv ↦ E.injective ?_, fun x ↦ ?_⟩
  · rw [Submodule.Quotient.eq, ← map_sub, ← Matrix.mul_sub, ← map_sub,
      toLin_inv_systemMatrix_mul_mem_range_iff hσ hN hM] at huv
    rw [blockLaurentPolyEquivQuotientRange_apply, blockLaurentPolyEquivQuotientRange_apply,
      Submodule.Quotient.eq, ← map_sub]
    exact huv
  · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨_, mk_toLin_eq_mk_of_eq hσ hN hM hq hμν (E.apply_symm_apply _)⟩

/-- **Cokernel for an increasing slope gap.** When the target has the smaller slope `μ < ν`,
`‖q‖ < 1` and `𝕜` is complete, the Laurent polynomials `∑_{-ν ≤ ℓ < -μ} U_ℓ z^ℓ` with constant
`κ × ι` matrices `U_ℓ` represent the cokernel of the difference operator on `N →ₗ M` exactly once:
a tuple `U` goes to the class of the map whose matrix is `A_M⁻¹ ∑_ℓ U_ℓ z^ℓ`. -/
def blockLaurentPolyAddEquivCokerHom [CompleteSpace 𝕜] (hq : ‖(q : 𝕜)‖ < 1) (hμν : μ < ν) :
    (Fin (ν - μ).toNat → Matrix κ ι 𝕜) ≃+
      (N.carrier →ₗ[K] M.carrier) ⧸
        LinearMap.range (homFrobeniusSubOne N M) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun u ↦ Submodule.Quotient.mk (Matrix.toLin b c
        (((M.systemMatrix c)⁻¹).val * blockLaurentPolyToGerm μ ν u)))
      fun u v ↦ by simp [Matrix.mul_add])
    (bijective_mk_toLin_blockLaurentPolyToGerm hσ hN hM hq hμν)

/-- `blockLaurentPolyAddEquivCokerHom` sends `U` to the class of the map with matrix
`A_M⁻¹ ∑_ℓ U_ℓ z^ℓ`. -/
@[simp]
theorem blockLaurentPolyAddEquivCokerHom_apply [CompleteSpace 𝕜] (hq : ‖(q : 𝕜)‖ < 1)
    (hμν : μ < ν) (u : Fin (ν - μ).toNat → Matrix κ ι 𝕜) :
    blockLaurentPolyAddEquivCokerHom hσ hN hM hq hμν u =
      Submodule.Quotient.mk (Matrix.toLin b c
        (((M.systemMatrix c)⁻¹).val * blockLaurentPolyToGerm μ ν u)) :=
  (rfl)

/-- The Laurent polynomial coordinates of the class of `f` are those of the class of `A_M X_f` in
the cokernel of the block operator, where `X_f` is the matrix of `f`. -/
theorem blockLaurentPolyAddEquivCokerHom_symm_mk [CompleteSpace 𝕜] (hq : ‖(q : 𝕜)‖ < 1)
    (hμν : μ < ν) (f : N.carrier →ₗ[K] M.carrier) :
    (blockLaurentPolyAddEquivCokerHom hσ hN hM hq hμν).symm (Submodule.Quotient.mk f) =
      (blockLaurentPolyEquivQuotientRange q hq hμν A B).symm
        (Submodule.Quotient.mk ((M.systemMatrix c).val * LinearMap.toMatrix b c f)) :=
  (AddEquiv.symm_apply_eq _).mpr
    (mk_toLin_eq_mk_of_eq hσ hN hM hq hμν (LinearEquiv.apply_symm_apply _ _)).symm

end NormalForm

section Ext

universe w

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [MulSemiringAction (Multiplicative ℤ) (meromorphicGerms 𝕜 0)]

variable [HasExt.{w} (FrobeniusModuleCat (MulSemiringAction.toRingEquiv (Multiplicative ℤ)
    (meromorphicGerms 𝕜 0) (ofAdd (1 : ℤ)) : meromorphicGerms 𝕜 0 →+* meromorphicGerms 𝕜 0))]
  {q : 𝕜ˣ} {N M : FrobeniusModuleCat (MulSemiringAction.toRingEquiv (Multiplicative ℤ)
    (meromorphicGerms 𝕜 0) (ofAdd (1 : ℤ)) : meromorphicGerms 𝕜 0 →+* meromorphicGerms 𝕜 0)}
  {b : Basis ι (meromorphicGerms 𝕜 0) N.carrier} {c : Basis κ (meromorphicGerms 𝕜 0) M.carrier}
  {μ ν : ℤ} {A : GL κ 𝕜} {B : GL ι 𝕜}
  (hτ : ∀ f, (ofAdd (1 : ℤ) : Multiplicative ℤ) • f = rescale q f)
  (hN : (N.systemMatrix b).val =
    coordinate (0 : 𝕜) ^ (-ν) • B.val.map (algebraMap 𝕜 (meromorphicGerms 𝕜 0)))
  (hM : (M.systemMatrix c).val =
    coordinate (0 : 𝕜) ^ (-μ) • A.val.map (algebraMap 𝕜 (meromorphicGerms 𝕜 0)))
include hτ hN hM

/-- **Extensions in increasing slope order split.** For the shift generating an action of
`Multiplicative ℤ`, if the source has the smaller slope `ν < μ`, `‖q‖ < 1` and `𝕜` is complete,
then `Ext¹(N, M)` vanishes. -/
theorem subsingleton_extOne_of_lt [CompleteSpace 𝕜] (hq : ‖(q : 𝕜)‖ < 1) (hνμ : ν < μ) :
    Subsingleton (Ext.{w} N M 1) := by
  have := Module.Free.of_basis b
  have hsurj := (homFrobeniusSubOne_bijective_of_lt
    (fun f ↦ (MulSemiringAction.toRingEquiv_apply_apply _ _ _ _).trans (hτ f)) hN hM hq hνμ).2
  have : Subsingleton ((N.carrier →ₗ[meromorphicGerms 𝕜 0] M.carrier) ⧸
      LinearMap.range (homFrobeniusSubOne N M)) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hsurj)
  exact (extOneAddEquivCokerHom N M).injective.subsingleton

/-- **`Ext¹` for an increasing slope gap.** For the shift generating an action of
`Multiplicative ℤ`, if the target has the smaller slope `μ < ν`, `‖q‖ < 1` and `𝕜` is complete,
then `Ext¹(N, M)` is identified with `ν - μ` copies of `Matrix κ ι 𝕜`: a tuple `U` goes to the
class of the cocycle with matrix `A_M⁻¹ ∑_{-ν ≤ ℓ < -μ} U_ℓ z^ℓ`. -/
def blockLaurentPolyAddEquivExtOne [CompleteSpace 𝕜] (hq : ‖(q : 𝕜)‖ < 1) (hμν : μ < ν) :
    (Fin (ν - μ).toNat → Matrix κ ι 𝕜) ≃+ Ext.{w} N M 1 :=
  have := Module.Free.of_basis b
  (blockLaurentPolyAddEquivCokerHom
    (fun f ↦ (MulSemiringAction.toRingEquiv_apply_apply _ _ _ _).trans (hτ f)) hN hM hq
    hμν).trans (extOneAddEquivCokerHom N M).symm

/-- Under `extOneAddEquivCokerHom`, a Laurent polynomial tuple `U` goes to the class of the map with
matrix `A_M⁻¹ ∑_{-ν ≤ ℓ < -μ} U_ℓ z^ℓ`. -/
theorem extOneAddEquivCokerHom_blockLaurentPolyAddEquivExtOne [CompleteSpace 𝕜]
    [Module.Projective (meromorphicGerms 𝕜 0) N.carrier] (hq : ‖(q : 𝕜)‖ < 1) (hμν : μ < ν)
    (u : Fin (ν - μ).toNat → Matrix κ ι 𝕜) :
    extOneAddEquivCokerHom N M (blockLaurentPolyAddEquivExtOne hτ hN hM hq hμν u) =
      Submodule.Quotient.mk (Matrix.toLin b c
        (((M.systemMatrix c)⁻¹).val * blockLaurentPolyToGerm μ ν u)) :=
  (extOneAddEquivCokerHom N M).apply_symm_apply _

end Ext

end TauCeti.FrobeniusModuleCat
