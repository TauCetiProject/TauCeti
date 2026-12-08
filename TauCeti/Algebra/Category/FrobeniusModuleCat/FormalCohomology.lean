/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.Formal

/-!
# Vanishing of formal difference cohomology

For a difference module over the Laurent field, the differential `Φ - 1` is invertible
if a positive iterate of `Φ` or `Φ⁻¹` raises the order in a Laurent basis. For a system
`σ(x) = Ax`, invertibility holds when either `A` or `A⁻¹` has entries of positive order.
This applies to both signs of a nonzero integral slope in the normal form
`A = X^d C`, with `C` invertible and constant. The kernel and cokernel give the
vanishing of the two difference cohomology groups.

See Ramis, Sauloy and Zhang, *Local analytic classification of q-difference equations*,
§3.1.1 and Appendix A.7.
-/

public section

open CategoryTheory CategoryTheory.Limits Module
open scoped LaurentSeries Matrix

namespace TauCeti.FrobeniusModuleCat

open TauCeti.LaurentSeries

variable {K ι : Type*} [Field K] {σ : K⸨X⸩ →+* K⸨X⸩}
  (M : FrobeniusModuleCat σ)

private theorem bijective_sub_id_of_iterate_mem_lattice_succ [Finite ι]
    (F : M.carrier →+ M.carrier) (b : Basis ι K⸨X⸩ M.carrier) (r : ℕ)
    (h : ∀ (a : ℤ) (x : M.carrier), (∀ i, b.equivFun x i ∈ lattice K K a) →
      ∀ i, b.equivFun (F^[r] x) i ∈ lattice K K (a + 1)) :
    Function.Bijective (fun x ↦ F x - x) := by
  let e : M.carrier ≃ₗ[ℤ] (ι → K⸨X⸩) := b.equivFun.restrictScalars ℤ
  let U : Module.End ℤ M.carrier := F.toIntLinearMap
  let T := e.conjRingEquiv U
  have hU : ⇑U = ⇑F := rfl
  have he (x : M.carrier) : e x = b.equivFun x := rfl
  have hT (a : ℤ) (x : ι → K⸨X⸩) (hx : ∀ i, x i ∈ lattice K K a) (i : ι) :
      (T ^ r) x i ∈ lattice K K (a + 1) := by
    have hx' : ∀ j, b.equivFun (e.symm x) j ∈ lattice K K a := by
      rw [← he, e.apply_symm_apply]
      exact hx
    rw [← (e.conjRingEquiv).map_pow]
    simpa only [LinearEquiv.conjRingEquiv_apply_apply, pow_apply_eq_iterate, hU, he] using
      h a (e.symm x) hx' i
  have hbij := e.symm.bijective.comp ((bijective_sub_one_of_pow_mem_lattice_succ T r hT).comp
    e.bijective)
  have hdiff : (fun x ↦ e.symm ((T - 1) (e x))) = (fun x ↦ F x - x) := by
    funext x
    simp only [T, LinearMap.sub_apply, one_apply_eq_self, map_sub,
      LinearEquiv.conjRingEquiv_apply_apply, e.symm_apply_apply, hU]
  simpa only [Function.comp_def, hdiff] using hbij

/-- If a positive iterate of Frobenius raises Laurent order in a basis, the formal
difference differential is bijective. -/
theorem bijective_frobeniusSubOne_of_iterate_mem_lattice_succ [Finite ι]
    (b : Basis ι K⸨X⸩ M.carrier) (r : ℕ)
    (h : ∀ (a : ℤ) (x : M.carrier), (∀ i, b.equivFun x i ∈ lattice K K a) →
      ∀ i, b.equivFun (M.frobenius^[r] x) i ∈ lattice K K (a + 1)) :
    Function.Bijective M.frobeniusSubOne := by
  have hd : (fun x ↦ M.frobenius x - x) = ⇑M.frobeniusSubOne :=
    (funext M.frobeniusSubOne_apply).symm
  rw [← hd]
  exact M.bijective_sub_id_of_iterate_mem_lattice_succ M.frobenius.toAddMonoidHom b r h

section InverseIterate

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {τ : K⸨X⸩ ≃+* K⸨X⸩} (N : FrobeniusModuleCat (τ : K⸨X⸩ →+* K⸨X⸩))

/-- If a positive iterate of inverse Frobenius raises Laurent order in a basis, the formal
difference differential is bijective. -/
theorem bijective_frobeniusSubOne_of_inverse_iterate_mem_lattice_succ [Finite ι]
    (b : Basis ι K⸨X⸩ N.carrier) (r : ℕ)
    (h : ∀ (a : ℤ) (x : N.carrier), (∀ i, b.equivFun x i ∈ lattice K K a) →
      ∀ i, b.equivFun (N.frobeniusEquiv.symm^[r] x) i ∈ lattice K K (a + 1)) :
    Function.Bijective N.frobeniusSubOne := by
  let F := N.frobeniusEquiv.symm.toAddEquiv.toAddMonoidHom
  have hinv := N.bijective_sub_id_of_iterate_mem_lattice_succ F b r h
  have hd : (fun x : N.carrier ↦ -(F (N.frobeniusEquiv x) - N.frobeniusEquiv x)) =
      ⇑N.frobeniusSubOne := by
    funext x
    have hF : F (N.frobeniusEquiv x) = x := N.frobeniusEquiv.symm_apply_apply x
    rw [hF, neg_sub, frobeniusEquiv_apply, frobeniusSubOne_apply]
  have hneg : Function.Bijective (fun x : N.carrier ↦ -x) := neg_involutive.bijective
  rw [← hd]
  exact hneg.comp (hinv.comp N.frobeniusEquiv.bijective)

end InverseIterate

section SystemMatrix

variable {q : Kˣ} (N : FrobeniusModuleCat ((rescale q).toRingEquiv : K⸨X⸩ →+* K⸨X⸩))
  [Fintype ι] [DecidableEq ι] (b : Basis ι K⸨X⸩ N.carrier)

/-- The differential is bijective if the system matrix or its inverse has entries of positive
Laurent order. -/
theorem bijective_frobeniusSubOne_of_systemMatrix_mem_lattice
    (h : (∀ i j, (N.systemMatrix b).val i j ∈ lattice K K 1) ∨
      (∀ i j, ((N.systemMatrix b)⁻¹).val i j ∈ lattice K K 1)) :
    Function.Bijective N.frobeniusSubOne := by
  let A := N.systemMatrix b
  let e := b.equivFun
  have hcoord (x : N.carrier) : e (N.frobeniusSubOne x) =
      A⁻¹.val *ᵥ (fun j ↦ rescale q (e x j)) - e x := by
    rw [frobeniusSubOne_apply, map_sub]
    congr 1
    exact N.repr_frobenius b x
  suffices Function.Bijective (e ∘ N.frobeniusSubOne) by
    simpa [Function.comp_def] using e.symm.bijective.comp this
  rcases h with h | h
  · have hleft : Function.Bijective (fun x : ι → K⸨X⸩ ↦ A⁻¹.val *ᵥ x) :=
      (Matrix.GeneralLinearGroup.toLin A⁻¹).toLinearEquiv.bijective
    have hmul : A⁻¹.val * A.val = 1 := A.inv_val
    have hbij := hleft.comp ((A.val.bijective_rescale_sub_mulVec q h).comp e.bijective)
    simpa only [Function.comp_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hmul,
      Matrix.one_mulVec, hcoord] using hbij
  · simpa only [Function.comp_def, hcoord] using
      (A⁻¹.val.bijective_mulVec_rescale_sub q h).comp e.bijective

/-- A formal system with matrix `X^d C`, where `C` is constant and invertible and
`d ≠ 0`, has bijective difference differential. -/
theorem bijective_frobeniusSubOne_of_systemMatrix_eq_monomial (d : ℤ) (C : GL ι K)
    (hd : d ≠ 0)
    (hA : (N.systemMatrix b).val =
      (HahnSeries.single d (1 : K) : K⸨X⸩) • C.val.map HahnSeries.C) :
    Function.Bijective N.frobeniusSubOne := by
  have hpos (a : ℤ) (ha : 0 < a) (D : Matrix ι ι K) (i j : ι) :
      ((HahnSeries.single a (1 : K) : K⸨X⸩) • D.map HahnSeries.C) i j ∈ lattice K K 1 := by
    simpa only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, HahnSeries.C_apply,
      HahnSeries.single_mul_single, add_zero, one_mul] using
      single_mem_lattice (R := K) (by omega : 1 ≤ a) (D i j)
  have hinv : ((N.systemMatrix b)⁻¹).val =
      (HahnSeries.single (-d) (1 : K) : K⸨X⸩) • C⁻¹.val.map HahnSeries.C := by
    let A := N.systemMatrix b
    let B : Matrix ι ι K⸨X⸩ :=
      (HahnSeries.single (-d) (1 : K) : K⸨X⸩) • C⁻¹.val.map HahnSeries.C
    have hab : A.val * B = 1 := by
      have hC : C.val * C⁻¹.val = 1 := C.val_inv
      simp only [A, B, hA, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one, one_smul,
        ← RingHom.mapMatrix_apply, ← map_mul, hC, map_one]
    rw [← mul_one A⁻¹.val, ← hab, ← mul_assoc]
    have ha : A⁻¹.val * A.val = 1 := A.inv_val
    rw [ha, one_mul]
  apply N.bijective_frobeniusSubOne_of_systemMatrix_mem_lattice b
  rcases lt_or_gt_of_ne hd with hneg | hpos'
  · exact Or.inr fun i j ↦ hinv ▸ hpos (-d) (by omega) C⁻¹.val i j
  · exact Or.inl fun i j ↦ hA ▸ hpos d hpos' C.val i j

end SystemMatrix

/-- The formal difference complex has zero cohomology in every degree when its
differential is bijective. -/
theorem isZero_homology_of_bijective_frobeniusSubOne (n : ℤ)
    (h : Function.Bijective M.frobeniusSubOne) :
    IsZero (M.cochainComplex.homology n) := by
  rw [frobeniusSubOne_def] at h
  rcases eq_or_ne n 0 with rfl | h₀
  · exact (M.fixedRingFrobenius.isZero_subOneComplex_homology₀_iff
      ComplexShape.up_rel_zero_one).mpr h.injective
  rcases eq_or_ne n 1 with rfl | h₁
  · exact (M.fixedRingFrobenius.isZero_subOneComplex_homology₁_iff
      ComplexShape.up_rel_zero_one).mpr h.surjective
  exact M.fixedRingFrobenius.isZero_subOneComplex_homology ComplexShape.up_rel_zero_one n h₀ h₁

end TauCeti.FrobeniusModuleCat
