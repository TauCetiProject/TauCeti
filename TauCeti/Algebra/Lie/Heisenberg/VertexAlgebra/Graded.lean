/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.VertexAlgebra.Basic
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Grading
public import TauCeti.Algebra.Vertex.Graded
public import TauCeti.Algebra.Vertex.WeightOne
import TauCeti.Algebra.Vertex.FieldDegree

/-!
# Heisenberg graded vertex algebras

The existing Fock carrier of a module with basis b is graded by creation weight:
the variable attached to a basis vector at index n has weight n + 1. For any symmetric
bilinear form, including degenerate and zero forms, the reconstructed fields have the
corresponding mode degrees. With a finite basis, every weight piece is finitely generated.

The proof follows Fedor Popov's [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA)
revision faedf8eb9e3fe275d3ac09e645aac694e496e965, specifically
VOA/Examples/HeisenbergNFock.lean, VOA/Examples/HeisenbergNVertex.lean and
VOA/Examples/HeisenbergGrading.lean, including HeisenbergNVertex.YN_gradedField_of_mem:
The caller supplies the basis, bilinear form and symmetry proof. The HeisenbergNFock
creation and annihilation degree laws give mode shifts on every homogeneous input state.
Leonardo Rastelli is credited for informal mathematical contributions in the source project.
The existing reconstruction requires additive torsion-freeness of the Fock space.
No conformal vector or central charge is chosen.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

open _root_.SymmetricAlgebra _root_.VertexOperator
open scoped VertexOperator BigOperators

variable {R H ι : Type*} [CommRing R] [AddCommGroup H] [Module R H]

private abbrev coordinates (b : Module.Basis ι R H) :=
  equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b)

private theorem hasWeight_bosonField (b : Module.Basis ι R H) (B : LinearMap.BilinForm R H)
    (h : H) : HasWeight (b.heisenbergSignedWeightPiece) 1 (bosonField B h) := by
  apply hasWeight_def.mpr
  intro q n p hp
  rw [ncoeff_bosonField]
  cases n with
  | ofNat n =>
    cases n with
    | zero => simp [modeOperator_zero]
    | succ j =>
      rw [Int.ofNat_eq_natCast, Nat.cast_succ, modeOperator_natCast_add_one_apply]
      have hw : q + 1 - ((j : ℤ) + 1) - 1 = q - j - 1 := by ring
      rw [hw]
      exact Module.Basis.heisenberg_annihilation_mem_signedWeightPiece b B j h hp
  | negSucc j =>
    have hn : Int.negSucc j = -(j : ℤ) - 1 := by omega
    rw [hn, modeOperator_neg_natCast_sub_one_apply]
    apply (b.mem_heisenbergSignedWeightPiece).mpr
    rw [map_mul]
    have hh := Module.Basis.heisenberg_ι_single_mem_weightPiece b j h
    have hhZ := b.mem_heisenbergSignedWeightPiece.mp
      ((b.heisenbergSignedWeightPiece_natCast (j + 1)).symm ▸ hh)
    convert hhZ.mul ((b.mem_heisenbergSignedWeightPiece).mp hp) using 1
    push_cast
    ring

variable [HasUniqueDiv (HeisenbergFockSpace R H)]

private theorem hasWeight_field_creation_pow (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) (i : Σ _ : ℕ, ι) (e : ℕ)
    {p : HeisenbergFockSpace R H} {w : ℤ}
    (hp : HasWeight (b.heisenbergSignedWeightPiece) w ((formalVertexAxioms B hB).field p)) :
    HasWeight (b.heisenbergSignedWeightPiece) (e * ((i.1 : ℤ) + 1) + w)
      ((formalVertexAxioms B hB).field
        (_root_.SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single i.1 (b i.2)) ^ e * p)) := by
  induction e with
  | zero => simpa using hp
  | succ e ih =>
    have he : _root_.SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single i.1 (b i.2)) ^ (e + 1) * p =
        _root_.SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single i.1 (b i.2)) *
          (_root_.SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single i.1 (b i.2)) ^ e * p) := by
      rw [pow_succ]
      ring
    rw [he]
    have hfield := formalVertexAxioms_field_modeOperator_apply B hB (b i.2)
      (-(i.1 : ℤ) - 1) (_root_.SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single i.1 (b i.2)) ^ e * p)
    simp only [modeOperator_neg_natCast_sub_one_apply] at hfield
    rw [hfield]
    convert (hasWeight_bosonField b B (b i.2)).nthProduct ih (-(i.1 : ℤ) - 1) using 1
    push_cast
    ring

private theorem hasWeight_field_monomial (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) (c : R) (d : (Σ _ : ℕ, ι) →₀ ℕ) :
    HasWeight b.heisenbergSignedWeightPiece
      (Finsupp.weight (fun i : Σ _ : ℕ, ι ↦ (i.1 : ℤ) + 1) d)
      ((formalVertexAxioms B hB).field ((coordinates b).symm (MvPolynomial.monomial d c))) := by
  induction d using Finsupp.induction with
  | zero =>
    have hfield : (formalVertexAxioms B hB).field (1 : HeisenbergFockSpace R H) = idField := by
      simpa only [formalVertexAxioms_vacuum] using (formalVertexAxioms B hB).field_vacuum
    have hC : (coordinates b).symm (MvPolynomial.C c) =
        algebraMap R (HeisenbergFockSpace R H) c := (coordinates b).symm.commutes c
    rw [MvPolynomial.monomial_zero', hC, Algebra.algebraMap_eq_smul_one, map_smul, hfield]
    simpa only [map_zero] using (hasWeight_idField (b.heisenbergSignedWeightPiece)).smul c
  | single_add i e d _ _ ih =>
    rw [MvPolynomial.monomial_single_add, map_mul, map_pow,
      SymmetricAlgebra.equivMvPolynomial_symm_X, Finsupp.coe_basis]
    rw [map_add, Finsupp.weight_single]
    simpa only [nsmul_eq_mul] using hasWeight_field_creation_pow b B hB i e ih

private theorem hasWeight_field_of_mem (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) {w : ℕ} {p : HeisenbergFockSpace R H}
    (hp : p ∈ weightPiece b w) :
    HasWeight (b.heisenbergSignedWeightPiece) w ((formalVertexAxioms B hB).field p) := by
  classical
  have hp' := (mem_weightPiece b).mp hp
  have hpZ : (coordinates b p).IsWeightedHomogeneous
      (fun i : Σ _ : ℕ, ι ↦ (i.1 : ℤ) + 1) (w : ℤ) := by
    simpa [Function.comp_def] using hp'.comp_weight (Nat.castAddMonoidHom ℤ)
  have hm : HasWeight (b.heisenbergSignedWeightPiece) w
      ((formalVertexAxioms B hB).field ((coordinates b).symm (coordinates b p))) := by
    generalize coordinates b p = x at hpZ ⊢
    induction hpZ using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => simpa only [map_zero] using hasWeight_zero (b.heisenbergSignedWeightPiece) w
    | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
    | monomial d c hd =>
      rw [← hd]
      exact hasWeight_field_monomial b B hB c d
  simpa only [AlgEquiv.symm_apply_apply] using hm

/-- The Heisenberg vertex algebra with creation-weight grading in the basis b.
The form may be degenerate or zero. Weight pieces are finitely generated as R-modules
when the basis index type is finite. -/
def _root_.Module.Basis.heisenbergGradedFormalVertexAxioms (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) :
    TauCeti.GradedFormalVertexAxioms R (HeisenbergFockSpace R H) where
  toFormalVertexAxioms := formalVertexAxioms B hB
  grading := weightPiece b
  isInternal_grading := isInternal_weightPiece b
  grading_zero := by
    rw [formalVertexAxioms_vacuum]
    exact weightPiece_zero_eq_span b
  ncoeff_field_apply_mem_grading := by
    intro p q r n a v ha hv hr
    have h := (hasWeight_field_of_mem b B hB ha).map_mem n
      ((b.heisenbergSignedWeightPiece_natCast q).symm ▸ hv)
    have hw : (q : ℤ) + p - n - 1 = r := by omega
    rw [hw] at h
    exact b.heisenbergSignedWeightPiece_natCast r ▸ h
  ncoeff_field_apply_eq_zero := by
    intro p q n a v ha hv hn
    have h := (hasWeight_field_of_mem b B hB ha).map_mem n
      ((b.heisenbergSignedWeightPiece_natCast q).symm ▸ hv)
    have hneg : (q : ℤ) + p - n - 1 < 0 := by omega
    simpa only [b.heisenbergSignedWeightPiece_neg hneg, Submodule.mem_bot] using h

/-- The graded reconstruction has the canonical creation-weight pieces. -/
@[simp] theorem _root_.Module.Basis.heisenbergGradedFormalVertexAxioms_grading
    (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) :
    (Module.Basis.heisenbergGradedFormalVertexAxioms b B hB).grading = weightPiece b := by
  unfold Module.Basis.heisenbergGradedFormalVertexAxioms
  rfl

/-- The underlying vertex algebra is the existing reconstruction from the boson currents. -/
@[simp] theorem _root_.Module.Basis.heisenbergGradedFormalVertexAxioms_toFormalVertexAxioms
    (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) :
    (Module.Basis.heisenbergGradedFormalVertexAxioms b B hB).toFormalVertexAxioms =
      formalVertexAxioms B hB := by
  unfold Module.Basis.heisenbergGradedFormalVertexAxioms
  rfl

/-- Every pair in the entire weight-one space has zero zero-product, for every symmetric form. -/
@[simp] theorem _root_.Module.Basis.heisenberg_weightOneZeroProduct_eq_zero (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (x y : (Module.Basis.heisenbergGradedFormalVertexAxioms b B hB).grading 1) :
    (Module.Basis.heisenbergGradedFormalVertexAxioms b B hB).weightOneZeroProduct x y = 0 := by
  have hx : (x : HeisenbergFockSpace R H) ∈
      LinearMap.range (_root_.SymmetricAlgebra.ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle 0) :=
    by
      rw [← Module.Basis.heisenberg_weightPiece_one_eq_range b]
      simpa only [Module.Basis.heisenbergGradedFormalVertexAxioms_grading] using x.property
  obtain ⟨h, hh⟩ := hx
  apply Subtype.ext
  rw [TauCeti.GradedFormalVertexAxioms.coe_weightOneZeroProduct_apply_apply,
    Module.Basis.heisenbergGradedFormalVertexAxioms_toFormalVertexAxioms, ← hh]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply,
    formalVertexAxioms_field_ι_single_zero, ncoeff_bosonField,
    modeOperator_zero, LinearMap.zero_apply, Submodule.coe_zero]

/-- The Lie algebra on the full weight-one space is abelian. -/
@[simp] theorem _root_.Module.Basis.heisenberg_lie_weightOne_eq_zero (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (x y : (Module.Basis.heisenbergGradedFormalVertexAxioms b B hB).grading 1) : ⁅x, y⁆ = 0 := by
  rw [TauCeti.GradedFormalVertexAxioms.lie_eq_weightOneZeroProduct]
  exact Module.Basis.heisenberg_weightOneZeroProduct_eq_zero b B hB x y

end TauCeti.HeisenbergFockSpace
