/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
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

/-- If a positive iterate of Frobenius raises Laurent order in a basis, the formal
difference differential is bijective. -/
theorem frobeniusSubOne_bijective_of_iterate_mem_lattice_succ [Finite ι]
    (b : Basis ι K⸨X⸩ M.carrier) (r : ℕ)
    (h : ∀ (a : ℤ) (x : M.carrier), (∀ i, b.equivFun x i ∈ lattice K K a) →
      ∀ i, b.equivFun (M.frobenius^[r] x) i ∈ lattice K K (a + 1)) :
    Function.Bijective M.frobeniusSubOne := by
  have hd : ⇑(M.frobenius.toAddMonoidHom - AddMonoidHom.id M.carrier) = ⇑M.frobeniusSubOne := by
    funext x
    simp only [AddMonoidHom.sub_apply, LinearMap.toAddMonoidHom_coe, AddMonoidHom.id_apply,
      frobeniusSubOne_apply]
  rw [← hd]
  exact M.frobenius.toAddMonoidHom.sub_id_bijective_of_iterate_mem_lattice_succ b r h

section InverseIterate

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {τ : K⸨X⸩ ≃+* K⸨X⸩} (N : FrobeniusModuleCat (τ : K⸨X⸩ →+* K⸨X⸩))

/-- If a positive iterate of inverse Frobenius raises Laurent order in a basis, the formal
difference differential is bijective. -/
theorem frobeniusSubOne_bijective_of_inverse_iterate_mem_lattice_succ [Finite ι]
    (b : Basis ι K⸨X⸩ N.carrier) (r : ℕ)
    (h : ∀ (a : ℤ) (x : N.carrier), (∀ i, b.equivFun x i ∈ lattice K K a) →
      ∀ i, b.equivFun (N.frobeniusEquiv.symm^[r] x) i ∈ lattice K K (a + 1)) :
    Function.Bijective N.frobeniusSubOne := by
  let F := N.frobeniusEquiv.symm.toLinearMap.toAddMonoidHom
  have hF : ⇑F = ⇑N.frobeniusEquiv.symm := by
    simp only [F, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap]
  have hinv := F.sub_id_bijective_of_iterate_mem_lattice_succ b r (by simpa only [hF] using h)
  have hd : (fun x ↦ -((F - AddMonoidHom.id N.carrier) (N.frobeniusEquiv x))) =
      ⇑N.frobeniusSubOne := by
    funext x
    rw [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, hF, LinearEquiv.symm_apply_apply, neg_sub,
      frobeniusEquiv_apply, frobeniusSubOne_apply]
  have hneg : Function.Bijective (fun x : N.carrier ↦ -x) := neg_involutive.bijective
  rw [← hd]
  exact hneg.comp (hinv.comp N.frobeniusEquiv.bijective)

end InverseIterate

section SystemMatrix

variable {q : Kˣ} (N : FrobeniusModuleCat ((rescale q).toRingEquiv : K⸨X⸩ →+* K⸨X⸩))
  [Fintype ι] [DecidableEq ι] (b : Basis ι K⸨X⸩ N.carrier)

/-- The differential is bijective if the system matrix or its inverse has entries of positive
Laurent order. -/
theorem frobeniusSubOne_bijective_of_systemMatrix_mem_lattice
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
  apply (Function.Bijective.of_comp_iff' e.bijective _).mp
  rcases h with h | h
  · have hleft : Function.Bijective (fun x : ι → K⸨X⸩ ↦ A⁻¹.val *ᵥ x) := by
      simpa only [LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
        Matrix.GeneralLinearGroup.coe_toLin, Matrix.coe_mulVecLin] using
        (Matrix.GeneralLinearGroup.toLin A⁻¹).toLinearEquiv.bijective
    have hmul : A⁻¹.val * A.val = 1 := A.inv_val
    have hbij := hleft.comp ((A.val.rescale_sub_mulVec_bijective q h).comp e.bijective)
    simpa only [Function.comp_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hmul,
      Matrix.one_mulVec, hcoord] using hbij
  · simpa only [Function.comp_def, hcoord] using
      (A⁻¹.val.mulVec_rescale_sub_bijective q h).comp e.bijective

/-- A formal system with matrix `X^d C`, where `C` is constant and invertible and
`d ≠ 0`, has bijective difference differential. -/
theorem frobeniusSubOne_bijective_of_systemMatrix_eq_monomial (d : ℤ) (C : GL ι K)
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
    refine Units.inv_eq_of_mul_eq_one_right (u := N.systemMatrix b) ?_
    rw [hA]
    simp [smul_smul, HahnSeries.single_mul_single]
  apply N.frobeniusSubOne_bijective_of_systemMatrix_mem_lattice b
  rcases lt_or_gt_of_ne hd with hneg | hpos'
  · exact Or.inr fun i j ↦ hinv ▸ hpos (-d) (by omega) C⁻¹.val i j
  · exact Or.inl fun i j ↦ hA ▸ hpos d hpos' C.val i j

end SystemMatrix

end TauCeti.FrobeniusModuleCat
