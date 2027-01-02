/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.VerticalStrip.SharpSymbol.Interpolation
public import TauCeti.LinearAlgebra.RootSystem.RealForm
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Weyl-invariant sharp symbols for a real-form involution set

In coordinates from a basis of the character lattice, the shifts for each involution lie in
one affine translate of the half-integral lattice. They also lie in the range of the negative
eigenspace projection, complementary to its kernel. These two facts supply the hypotheses of
sharp interpolation, giving symbols that retain any prescribed finite set of parameters.

See Beuzart-Plessis, Liu, Zhang and Zhu, *Isolation of cuspidal spectrum, with application to
the Gan–Gross–Prasad conjecture*, §2.2, Lemma 2.10 (arXiv:1912.07169v3).
-/

public section

open Matrix Module TensorProduct

namespace RootPairing

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℤ M]
  [AddCommGroup N] [Module ℤ N] [Module.Free ℤ N] [Module.Finite ℤ N]
  (P : RootPairing ι ℤ M N)
variable {κ : Type*} [Fintype κ]

/-- In coordinates from a basis of the character lattice, the complex images of the real-form
shifts lie in the coset of the half-integral lattice based at the projected Weyl vector. -/
theorem shiftedLattice_image_subset_affineSpectralLattice (c : Basis κ ℤ M)
    (b : (P.baseChange ℝ).Base) (ϑ : P.Aut) :
    let e := (c.baseChange ℝ).equivFun
    let a := e (P.negEigenProjection ℝ ϑ (TauCeti.weylVector (P.baseChange ℝ) b))
    (fun y i ↦ (e y i : ℂ)) '' P.shiftedLattice ℝ b ϑ ⊆
      TauCeti.affineSpectralLattice (fun i ↦ (a i : ℂ))
        (fun i ↦ (2 : ℂ)⁻¹ • Pi.basisFun ℂ κ i) := by
  classical
  intro e a z hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨m, rfl⟩ := mem_shiftedLattice_iff.1 hy
  refine TauCeti.mem_affineSpectralLattice.2 ⟨c.equivFun (m - ϑ • m), ?_⟩
  have hcoord (i : κ) : e (P.negEigenProjection ℝ ϑ ((1 : ℝ) ⊗ₜ[ℤ] m)) i =
      (2 : ℝ)⁻¹ * (c.equivFun (m - ϑ • m) i : ℝ) := by
    have h := congrArg (fun x ↦ e x i) (P.two_smul_negEigenProjection_tmul ℝ ϑ m)
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, e, Basis.baseChange_equivFun_one_tmul,
      eq_intCast] at h
    linarith
  ext i
  simp [a, map_add, hcoord, Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply,
    zsmul_eq_mul, mul_comm]

/-- For the finite set of involutions in the Weyl coset `W ϑ₀`, there is a Weyl-invariant sharp
symbol nonzero at every point of a prescribed finite set, in coordinates from a basis of the
character lattice. -/
theorem exists_mem_sharpSymbols_invariant_forall_ne_zero [DecidableEq κ]
    (c : Basis κ ℤ M) (b : (P.baseChange ℝ).Base) (ϑ₀ : P.Aut) (A : Finset (κ → ℂ)) :
    let e := (c.baseChange ℝ).equivFun
    let W := P.weylGroup.map ((Matrix.GeneralLinearGroup.toLin' (c.baseChange ℝ)).symm.toMonoidHom
      |>.comp ((DistribMulAction.toModuleEnd ℝ (ℝ ⊗[ℤ] M)).comp
        (Equiv.baseChangeHom P ℝ)).toHomUnits)
    let θ := (fun ϑ ↦ ((e.conj (P.negEigenProjection ℝ ϑ)).ker,
      e '' P.shiftedLattice ℝ b ϑ)) '' P.realFormInvolutions ϑ₀
    ∃ μ ∈ TauCeti.sharpSymbols θ ⊓ (TauCeti.invariantFunctions W).toNonUnitalSubalgebra,
      ∀ z ∈ A, μ z ≠ 0 := by
  intro e W θ
  have : Finite P.weylGroup := by
    let := Fintype.ofFinite ι
    exact P.finite_weylGroup_of_isAnisotropic
  have hW : (W : Set (GL κ ℝ)).Finite := by
    dsimp only [W]
    rw [Subgroup.coe_map]
    exact (Set.toFinite _).image _
  have : Finite W := hW.to_subtype
  refine W.exists_mem_sharpSymbols_invariant_forall_ne_zero (θ := θ)
    ((P.finite_realFormInvolutions ϑ₀).image _) ?_ A
  rintro _ ⟨ϑ, hϑ, rfl⟩
  let q := e.conj (P.negEigenProjection ℝ ϑ)
  let a := e (P.negEigenProjection ℝ ϑ (TauCeti.weylVector (P.baseChange ℝ) b))
  have hq : IsIdempotentElem q := by
    change IsIdempotentElem (e.conj _)
    rw [← LinearEquiv.conjRingEquiv_apply_eq_conj]
    exact (P.isIdempotentElem_negEigenProjection ℝ (mem_realFormInvolutions_iff.1 hϑ).2).map
      e.conjRingEquiv
  let generators (i : κ) := (2 : ℂ)⁻¹ • Pi.basisFun ℂ κ i
  let index := (Fintype.equivFin κ).symm
  refine ⟨q.range, Fintype.card κ, (fun i ↦ (a i : ℂ)), generators ∘ index,
    (LinearMap.IsIdempotentElem.isCompl hq).symm, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨m, rfl⟩ := mem_shiftedLattice_iff.1 hy
    exact ⟨e (TauCeti.weylVector (P.baseChange ℝ) b + (1 : ℝ) ⊗ₜ[ℤ] m),
      by simp [q, LinearEquiv.conj_apply_apply]⟩
  · have hgen : LinearIndependent ℂ generators :=
      (Pi.basisFun ℂ κ).linearIndependent.smul_of_isRightRegular fun _ ↦
        (IsRegular.of_ne_zero (inv_ne_zero (by norm_num))).right
    exact hgen.comp _ index.injective
  · rw [Set.image_image, TauCeti.affineSpectralLattice_eq_vadd_span,
      index.surjective.range_comp, ← TauCeti.affineSpectralLattice_eq_vadd_span]
    exact P.shiftedLattice_image_subset_affineSpectralLattice c b ϑ

end RootPairing
