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
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous.Derivation

/-!
# Heisenberg graded vertex algebras

The existing Fock carrier of a module with basis b is graded by creation weight:
the variable attached to a basis vector at index n has weight n + 1. For any symmetric
bilinear form, including degenerate and zero forms, the reconstructed fields have the
corresponding mode degrees. With a finite basis, every weight piece is finitely generated.

The proof follows Fedor Popov's finite-rank construction at revision
faedf8eb9e3fe275d3ac09e645aac694e496e965, HeisenbergNVertex.YN_gradedField_of_mem:
first grade the currents, then creation monomials, and finally the finite sum of monomial
fields. Leonardo Rastelli is credited for informal mathematical contributions in the source
project. The native Fock construction supplies the arbitrary symmetric bilinear form over
a commutative ring; its existing reconstruction requires additive torsion-freeness of Fock.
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

private def G (b : Module.Basis ι R H) (q : ℤ) : Submodule R (HeisenbergFockSpace R H) :=
  (MvPolynomial.weightedHomogeneousSubmodule R (fun i : Σ _ : ℕ, ι ↦ (i.1 : ℤ) + 1) q).comap
    (coordinates b).toLinearMap

private theorem mem_G (b : Module.Basis ι R H) {p : HeisenbergFockSpace R H} {q : ℤ} :
    p ∈ G b q ↔
      (coordinates b p).IsWeightedHomogeneous (fun i : Σ _ : ℕ, ι ↦ (i.1 : ℤ) + 1) q := by
  rw [G, Submodule.mem_comap, MvPolynomial.mem_weightedHomogeneousSubmodule]
  rfl

private theorem G_natCast (b : Module.Basis ι R H) (q : ℕ) : G b q = weightPiece b q := by
  have hw (d : (Σ _ : ℕ, ι) →₀ ℕ) :
      Finsupp.weight (fun i : Σ _ : ℕ, ι ↦ (i.1 : ℤ) + 1) d =
        (Finsupp.weight (fun i : Σ _ : ℕ, ι ↦ i.1 + 1) d : ℤ) := by
    simpa [Function.comp_def] using
      Finsupp.weight_comp (Nat.castAddMonoidHom ℤ) (fun i : Σ _ : ℕ, ι ↦ i.1 + 1) d
  ext p
  rw [mem_G, mem_weightPiece]
  constructor
  · intro hp d hd
    have h := hp hd
    rw [hw] at h
    exact_mod_cast h
  · intro hp d hd
    rw [hw, hp hd]

private theorem G_neg (b : Module.Basis ι R H) {q : ℤ} (hq : q < 0) : G b q = ⊥ := by
  ext p
  rw [Submodule.mem_bot, mem_G]
  constructor
  · intro hp
    apply (coordinates b).injective
    simpa only [map_zero] using hp.eq_zero_of_neg (fun i ↦ by omega) hq
  · rintro rfl
    simpa only [map_zero] using MvPolynomial.isWeightedHomogeneous_zero R
      (fun i : Σ _ : ℕ, ι ↦ (i.1 : ℤ) + 1) q

private theorem annihilation_mem_G (b : Module.Basis ι R H) (B : LinearMap.BilinForm R H)
    (j : ℕ) (h : H) {p : HeisenbergFockSpace R H} {q : ℤ} (hp : p ∈ G b q) :
    annihilation B j h p ∈ G b (q - j - 1) := by
  let E := coordinates b
  let D : Derivation R (MvPolynomial (Σ _ : ℕ, ι) R) (MvPolynomial (Σ _ : ℕ, ι) R) :=
    { toLinearMap := E.toLinearMap ∘ₗ (annihilation B j h).toLinearMap ∘ₗ E.symm.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' x y := by
        simp [LinearMap.comp_apply, Derivation.leibniz, smul_eq_mul] }
  have hD (i : Σ _ : ℕ, ι) :
      (D (MvPolynomial.X i)).IsWeightedHomogeneous
        (fun i : Σ _ : ℕ, ι ↦ (i.1 : ℤ) + 1) ((i.1 : ℤ) + 1 + (-(j : ℤ) - 1)) := by
    have he : D (MvPolynomial.X i) =
        MvPolynomial.C (((j : R) + 1) * B h ((Finsupp.single i.1 (b i.2)) j)) := by
      change E (annihilation B j h (E.symm (MvPolynomial.X i))) = _
      rw [show E.symm (MvPolynomial.X i) =
        _root_.SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single i.1 (b i.2)) from
          by simpa only [Finsupp.coe_basis] using
            equivMvPolynomial_symm_X (Finsupp.basis fun _ : ℕ ↦ b) i]
      rw [annihilation_ι, E.commutes, Algebra.algebraMap_eq_smul_one,
        MvPolynomial.smul_eq_C_mul, mul_one]
    rw [he]
    by_cases hij : i.1 = j
    · subst j
      convert MvPolynomial.isWeightedHomogeneous_C
        (w := fun i : Σ _ : ℕ, ι ↦ (i.1 : ℤ) + 1) _ using 1
      ring
    · simp only [Finsupp.single_apply, ite_eq_right hij, map_zero, mul_zero]
      exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  have hc := (mem_G b).mp hp
  have hd := hc.derivation (-(j : ℤ) - 1) D hD
  apply (mem_G b).mpr
  change (E (annihilation B j h p)).IsWeightedHomogeneous _ _
  change (E (annihilation B j h (E.symm (E p)))).IsWeightedHomogeneous _ _ at hd
  simpa only [E.symm_apply_apply, sub_eq_add_neg, add_assoc] using hd

private theorem hasWeight_bosonField (b : Module.Basis ι R H) (B : LinearMap.BilinForm R H)
    (h : H) : HasWeight (G b) 1 (bosonField B h) := by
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
      exact annihilation_mem_G b B j h hp
  | negSucc j =>
    rw [show Int.negSucc j = -(j : ℤ) - 1 by omega, modeOperator_neg_natCast_sub_one_apply]
    apply (mem_G b).mpr
    rw [map_mul]
    have hh := ι_single_mem_weightPiece b j h
    have hhZ := (mem_G b).mp ((G_natCast b (j + 1)).symm ▸ hh)
    convert hhZ.mul ((mem_G b).mp hp) using 1
    push_cast
    ring

variable [HasUniqueDiv (HeisenbergFockSpace R H)]

private theorem hasWeight_field_creation_pow (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) (i : Σ _ : ℕ, ι) (e : ℕ)
    {p : HeisenbergFockSpace R H} {w : ℤ}
    (hp : HasWeight (G b) w ((formalVertexAxioms B hB).field p)) :
    HasWeight (G b) (e * ((i.1 : ℤ) + 1) + w)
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
    HasWeight (G b) (Finsupp.weight (fun i : Σ _ : ℕ, ι ↦ (i.1 : ℤ) + 1) d)
      ((formalVertexAxioms B hB).field ((coordinates b).symm (MvPolynomial.monomial d c))) := by
  induction d using Finsupp.induction with
  | zero =>
    have hfield : (formalVertexAxioms B hB).field (1 : HeisenbergFockSpace R H) = idField := by
      simpa only [formalVertexAxioms_vacuum] using (formalVertexAxioms B hB).field_vacuum
    have hC : (coordinates b).symm (MvPolynomial.C c) =
        algebraMap R (HeisenbergFockSpace R H) c := (coordinates b).symm.commutes c
    rw [MvPolynomial.monomial_zero', hC, Algebra.algebraMap_eq_smul_one, map_smul, hfield]
    simpa only [map_zero] using (hasWeight_idField (G b)).smul c
  | single_add i e d _ _ ih =>
    rw [MvPolynomial.monomial_single_add, map_mul, map_pow, equivMvPolynomial_symm_X]
    simp only [coordinates, Finsupp.coe_basis]
    rw [map_add, Finsupp.weight_single]
    simpa only [nsmul_eq_mul] using hasWeight_field_creation_pow b B hB i e ih

private theorem hasWeight_field_of_mem (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) {w : ℕ} {p : HeisenbergFockSpace R H}
    (hp : p ∈ weightPiece b w) :
    HasWeight (G b) w ((formalVertexAxioms B hB).field p) := by
  classical
  have hp' := (mem_weightPiece b).mp hp
  have hpZ : (coordinates b p).IsWeightedHomogeneous
      (fun i : Σ _ : ℕ, ι ↦ (i.1 : ℤ) + 1) (w : ℤ) := by
    simpa [Function.comp_def] using hp'.comp_weight (Nat.castAddMonoidHom ℤ)
  have hdecomp : p = ∑ d ∈ (coordinates b p).support,
      (coordinates b).symm (MvPolynomial.monomial d ((coordinates b p).coeff d)) := by
    calc
      p = (coordinates b).symm (coordinates b p) := ((coordinates b).symm_apply_apply p).symm
      _ = _ := by conv_lhs => rw [(coordinates b p).as_sum]; rw [map_sum]
  rw [hdecomp, map_sum]
  apply Finset.sum_induction
  · intro x y hx hy
    exact hx.add hy
  · exact hasWeight_zero (G b) w
  · intro d hd
    have h := hasWeight_field_monomial b B hB ((coordinates b p).coeff d) d
    rw [hpZ (MvPolynomial.mem_support_iff.mp hd)] at h
    exact h

/-- The Heisenberg vertex algebra with creation-weight grading in the basis b.
The form may be degenerate or zero, and each weight piece is finite when b has a finite index. -/
def gradedFormalVertexAxioms (b : Module.Basis ι R H)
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
    have h := (hasWeight_field_of_mem b B hB ha).map_mem n ((G_natCast b q).symm ▸ hv)
    have hw : (q : ℤ) + p - n - 1 = r := by omega
    rw [hw] at h
    exact G_natCast b r ▸ h
  ncoeff_field_apply_eq_zero := by
    intro p q n a v ha hv hn
    have h := (hasWeight_field_of_mem b B hB ha).map_mem n ((G_natCast b q).symm ▸ hv)
    have hneg : (q : ℤ) + p - n - 1 < 0 := by omega
    simpa only [G_neg b hneg, Submodule.mem_bot] using h

/-- The graded reconstruction has the canonical creation-weight pieces. -/
@[simp] theorem gradedFormalVertexAxioms_grading (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) :
    (gradedFormalVertexAxioms b B hB).grading = weightPiece b := by
  unfold gradedFormalVertexAxioms
  rfl

/-- The underlying vertex algebra is the existing reconstruction from the boson currents. -/
@[simp] theorem gradedFormalVertexAxioms_toFormalVertexAxioms (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) :
    (gradedFormalVertexAxioms b B hB).toFormalVertexAxioms = formalVertexAxioms B hB := by
  unfold gradedFormalVertexAxioms
  rfl

/-- Every pair in the entire weight-one space has zero zero-product, for every symmetric form. -/
@[simp] theorem weightOneZeroProduct_eq_zero (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (x y : (gradedFormalVertexAxioms b B hB).grading 1) :
    (gradedFormalVertexAxioms b B hB).weightOneZeroProduct x y = 0 := by
  have hx : (x : HeisenbergFockSpace R H) ∈
      LinearMap.range (_root_.SymmetricAlgebra.ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle 0) :=
    by
      rw [← weightPiece_one_eq_range b]
      simpa only [gradedFormalVertexAxioms_grading] using x.property
  obtain ⟨h, hh⟩ := hx
  apply Subtype.ext
  rw [TauCeti.GradedFormalVertexAxioms.coe_weightOneZeroProduct_apply_apply,
    gradedFormalVertexAxioms_toFormalVertexAxioms, ← hh]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply,
    formalVertexAxioms_field_ι_single_zero, ncoeff_bosonField,
    modeOperator_zero, LinearMap.zero_apply, Submodule.coe_zero]

/-- The Lie algebra on the full weight-one space is abelian. -/
@[simp] theorem lie_weightOne_eq_zero (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (x y : (gradedFormalVertexAxioms b B hB).grading 1) : ⁅x, y⁆ = 0 := by
  rw [TauCeti.GradedFormalVertexAxioms.lie_eq_weightOneZeroProduct]
  exact weightOneZeroProduct_eq_zero b B hB x y

end TauCeti.HeisenbergFockSpace
