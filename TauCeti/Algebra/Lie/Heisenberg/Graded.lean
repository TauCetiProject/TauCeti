/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.VertexAlgebra
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Grading
public import TauCeti.Algebra.Vertex.Graded
public import TauCeti.Algebra.Vertex.WeightOne
import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.PDeriv
import TauCeti.Algebra.Vertex.FieldDegree
import TauCeti.Data.Finsupp.Weight.NatSucc

/-!
# The rank-one Heisenberg graded vertex algebra at every level

The existing Heisenberg Fock state carrier is graded by total creation weight: variable n has
weight n + 1. The reconstructed fields preserve this grading with the vertex mode shift, for
all levels k, including zero. Weight zero is the vacuum line, and the weight-one Lie bracket
vanishes on every pair of weight-one states.

The argument follows Fedor Popov and Leonardo Rastelli's Heisenberg grading formalization:
[Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA), revision
faedf8eb9e3fe275d3ac09e645aac694e496e965, `VOA/Examples/HeisenbergGrading.lean`.
In particular, generator degree and creation-word induction correspond to osc_mem_gradingZ,
GradedField.nprod and Yword_gradedField; the finite monomial sum is taken before using field
linearity, as in Y_gradedField_of_mem. The weight-one zero-product check is va1_grading_mode.

The native construction works over a commutative ring when its existing Fock carrier has
HasUniqueDiv. No nonzero-level, field, characteristic-zero or finite-dimensional hypothesis is
added. The complex source is an exact specialization. This constructs a graded formal vertex
algebra and its weight-one bracket, without choosing a conformal vector or central charge.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R : Type*} [CommRing R] [HasUniqueDiv (TauCeti.HeisenbergFockSpace R R)]


open _root_.SymmetricAlgebra _root_.VertexOperator
open scoped VertexOperator BigOperators

private abbrev Fock := TauCeti.HeisenbergFockSpace R R
private abbrev b : Module.Basis ℕ R (ℕ →₀ R) := Finsupp.basisSingleOne
private abbrev E := equivMvPolynomial (b (R := R))
private def levelForm (k : R) : LinearMap.BilinForm R R := k • LinearMap.mul R R

omit [HasUniqueDiv (TauCeti.HeisenbergFockSpace R R)] in
private theorem levelForm_symm (k : R) : (levelForm k).IsSymm := by
  apply LinearMap.BilinForm.isSymm_def.mpr
  intro x y
  simp [levelForm, mul_comm]

private abbrev A (k : R) :=
  TauCeti.HeisenbergFockSpace.formalVertexAxioms (levelForm k) (levelForm_symm k)

private def G (q : ℤ) : Submodule R (Fock (R := R)) :=
  (MvPolynomial.weightedHomogeneousSubmodule R (fun i : ℕ ↦ (i : ℤ) + 1) q).comap
    (E (R := R)).toLinearMap

omit [HasUniqueDiv (TauCeti.HeisenbergFockSpace R R)] in
private theorem mem_G {p : (Fock (R := R))} {q : ℤ} : p ∈ (G (R := R)) q ↔
    ((E (R := R)) p).IsWeightedHomogeneous (fun i : ℕ ↦ (i : ℤ) + 1) q := by
  rw [G, Submodule.mem_comap, MvPolynomial.mem_weightedHomogeneousSubmodule]
  rfl

omit [HasUniqueDiv (TauCeti.HeisenbergFockSpace R R)] in
private theorem signed_weight (d : ℕ →₀ ℕ) :
    Finsupp.weight (fun i : ℕ ↦ (i : ℤ) + 1) d = (Finsupp.weight Nat.succ d : ℤ) := by
  simpa [Function.comp_def, Nat.succ_eq_add_one] using
    Finsupp.weight_comp (Nat.castAddMonoidHom ℤ) Nat.succ d

omit [HasUniqueDiv (TauCeti.HeisenbergFockSpace R R)] in
private theorem G_natCast (q : ℕ) :
    (G (R := R)) q =
      TauCeti.HeisenbergFockSpace.weightPiece (Module.Basis.singleton PUnit.{1} R) q := by
  ext p
  rw [mem_G, TauCeti.HeisenbergFockSpace.mem_weightPiece_singleton]
  constructor
  · intro hp d hd
    have h := hp hd
    rw [signed_weight] at h
    exact_mod_cast h
  · intro hp d hd
    rw [signed_weight, hp hd]

omit [HasUniqueDiv (TauCeti.HeisenbergFockSpace R R)] in
private theorem G_neg {q : ℤ} (hq : q < 0) : (G (R := R)) q = ⊥ := by
  ext p
  rw [Submodule.mem_bot, mem_G]
  constructor
  · intro hp
    apply (E (R := R)).injective
    simpa only [map_zero] using hp.eq_zero_of_neg (fun i ↦ by omega) hq
  · rintro rfl
    simpa only [map_zero] using MvPolynomial.isWeightedHomogeneous_zero R
      (fun i : ℕ ↦ (i : ℤ) + 1) q

-- The signed version avoids a separate division or positive-characteristic argument.
omit [HasUniqueDiv (TauCeti.HeisenbergFockSpace R R)] in
private theorem weighted_pderiv {q : ℤ} {p : MvPolynomial ℕ R}
    (hp : p.IsWeightedHomogeneous (fun i : ℕ ↦ (i : ℤ) + 1) q) (j : ℕ) :
    (MvPolynomial.pderiv j p).IsWeightedHomogeneous
      (fun i : ℕ ↦ (i : ℤ) + 1) (q - j - 1) := by
  intro d hd
  rw [MvPolynomial.coeff_pderiv] at hd
  have h := hp (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single] at h
  simp only [one_nsmul] at h
  omega

omit [HasUniqueDiv (TauCeti.HeisenbergFockSpace R R)] in
private theorem annihilation_coordinates (k : R) (j : ℕ) (p : (Fock (R := R))) :
    (E (R := R)) (TauCeti.HeisenbergFockSpace.annihilation (levelForm k) j 1 p) =
      (((j : R) + 1) * k) • MvPolynomial.pderiv j ((E (R := R)) p) := by
  have ha : TauCeti.HeisenbergFockSpace.annihilation (levelForm k) j 1 =
      (((j : R) + 1) * k) • pderiv (b.coord j) := by
    apply derivation_ext
    intro v
    simp [TauCeti.HeisenbergFockSpace.annihilation_ι, pderiv_ι,
      b, levelForm, Algebra.smul_def, mul_assoc]
  simp only [ha, FunLike.coe_smul, Pi.smul_apply, map_smul,
    equivMvPolynomial_pderiv_coord]

omit [HasUniqueDiv (TauCeti.HeisenbergFockSpace R R)] in
private theorem hasWeight_bosonField (k : R) :
    HasWeight (G (R := R)) 1 (TauCeti.HeisenbergFockSpace.bosonField (levelForm k) 1) := by
  apply hasWeight_def.mpr
  intro q n p hp
  rw [TauCeti.HeisenbergFockSpace.ncoeff_bosonField]
  have hp' := mem_G.mp hp
  cases n with
  | ofNat n =>
    cases n with
    | zero => simp [TauCeti.HeisenbergFockSpace.modeOperator_zero]
    | succ j =>
      rw [Int.ofNat_eq_natCast, Nat.cast_succ,
        TauCeti.HeisenbergFockSpace.modeOperator_natCast_add_one_apply]
      apply mem_G.mpr
      rw [annihilation_coordinates]
      have h := (MvPolynomial.weightedHomogeneousSubmodule R
        (fun i : ℕ ↦ (i : ℤ) + 1) (q - j - 1)).smul_mem
          (((j : R) + 1) * k) (weighted_pderiv hp' j)
      rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at h
      convert h using 1
      omega
  | negSucc j =>
    rw [show Int.negSucc j = -(j : ℤ) - 1 by omega,
      TauCeti.HeisenbergFockSpace.modeOperator_neg_natCast_sub_one_apply]
    apply mem_G.mpr
    rw [map_mul]
    have hX : (E (R := R)) (ι R (ℕ →₀ R) (Finsupp.single j 1)) = MvPolynomial.X j := by
      simpa only [b, Finsupp.coe_basisSingleOne] using equivMvPolynomial_ι_apply b j
    rw [hX]
    convert (MvPolynomial.isWeightedHomogeneous_X (R := R)
      (fun i : ℕ ↦ (i : ℤ) + 1) j).mul hp' using 1
    omega

private theorem hasWeight_field_creation_pow (k : R) (i e : ℕ) {p : (Fock (R := R))} {w : ℤ}
    (hp : HasWeight (G (R := R)) w ((A k).field p)) :
    HasWeight (G (R := R)) (e * ((i : ℤ) + 1) + w)
      ((A k).field (ι R (ℕ →₀ R) (Finsupp.single i 1) ^ e * p)) := by
  induction e with
  | zero => simpa using hp
  | succ e ih =>
    have he : ι R (ℕ →₀ R) (Finsupp.single i 1) ^ (e + 1) * p =
        ι R (ℕ →₀ R) (Finsupp.single i 1) *
          (ι R (ℕ →₀ R) (Finsupp.single i 1) ^ e * p) := by rw [pow_succ]; ring
    rw [he]
    have hfield := TauCeti.HeisenbergFockSpace.formalVertexAxioms_field_modeOperator_apply
      (levelForm k) (levelForm_symm k) 1 (-(i : ℤ) - 1)
      (ι R (ℕ →₀ R) (Finsupp.single i 1) ^ e * p)
    simp only [TauCeti.HeisenbergFockSpace.modeOperator_neg_natCast_sub_one_apply] at hfield
    rw [hfield]
    convert (hasWeight_bosonField k).nthProduct ih (-(i : ℤ) - 1) using 1
    push_cast
    ring

private theorem hasWeight_field_monomial (k : R) (c : R) (d : ℕ →₀ ℕ) :
    HasWeight (G (R := R)) (Finsupp.weight (fun i : ℕ ↦ (i : ℤ) + 1) d)
      ((A k).field ((E (R := R)).symm (MvPolynomial.monomial d c))) := by
  induction d using Finsupp.induction with
  | zero =>
    have hfield : (A k).field (1 : (Fock (R := R))) = idField := by
      simpa only [A, TauCeti.HeisenbergFockSpace.formalVertexAxioms_vacuum] using
        (A k).field_vacuum
    have hC : (E (R := R)).symm (MvPolynomial.C c) = algebraMap R (Fock (R := R)) c :=
      (E (R := R)).symm.commutes c
    rw [MvPolynomial.monomial_zero', hC, Algebra.algebraMap_eq_smul_one,
      map_smul, hfield]
    simpa only [map_zero] using (hasWeight_idField (G (R := R))).smul c
  | single_add i e d _ _ ih =>
    rw [MvPolynomial.monomial_single_add, map_mul, map_pow]
    have hX : (E (R := R)).symm (MvPolynomial.X i) = ι R (ℕ →₀ R) (Finsupp.single i 1) := by
      simpa only [b, Finsupp.coe_basisSingleOne] using equivMvPolynomial_symm_X b i
    rw [hX, map_add, Finsupp.weight_single]
    simpa only [nsmul_eq_mul] using hasWeight_field_creation_pow k i e ih

-- The finite support is used before summing fields, exactly as in Popov's Y_gradedField_of_mem.
private theorem hasWeight_field_of_mem (k : R) {w : ℕ} {p : (Fock (R := R))}
    (hp : p ∈ TauCeti.HeisenbergFockSpace.weightPiece (Module.Basis.singleton PUnit.{1} R) w) :
    HasWeight (G (R := R)) w ((A k).field p) := by
  classical
  have hp' := (TauCeti.HeisenbergFockSpace.mem_weightPiece_singleton (R := R)).mp hp
  have hdecomp : p =
      ∑ d ∈ ((E (R := R)) p).support,
        (E (R := R)).symm (MvPolynomial.monomial d (((E (R := R)) p).coeff d)) := by
    calc
      p = (E (R := R)).symm ((E (R := R)) p) := ((E (R := R)).symm_apply_apply p).symm
      _ = _ := by conv_lhs => rw [((E (R := R)) p).as_sum]; rw [map_sum]
  rw [hdecomp, map_sum]
  apply Finset.sum_induction
  · intro x y hx hy
    exact hx.add hy
  · exact hasWeight_zero (G (R := R)) w
  · intro d hd
    have h := hasWeight_field_monomial k (((E (R := R)) p).coeff d) d
    rw [signed_weight, hp' (MvPolynomial.mem_support_iff.mp hd)] at h
    exact h

omit [HasUniqueDiv (TauCeti.HeisenbergFockSpace R R)] in
private theorem zero_piece :
    TauCeti.HeisenbergFockSpace.weightPiece (Module.Basis.singleton PUnit.{1} R) 0 =
      R ∙ (1 : (Fock (R := R))) := by
  ext p
  constructor
  · intro hp
    have hp' := (TauCeti.HeisenbergFockSpace.mem_weightPiece_singleton (R := R)).mp hp
    have hE : (E (R := R)) p = MvPolynomial.C (((E (R := R)) p).coeff 0) :=
      hp'.eq_C_coeff_zero (fun i ↦ Nat.succ_pos i)
    have hstate : p = algebraMap R (Fock (R := R)) (((E (R := R)) p).coeff 0) := by
      apply (E (R := R)).injective
      exact hE.trans ((E (R := R)).commutes (((E (R := R)) p).coeff 0)).symm
    rw [hstate, Algebra.algebraMap_eq_smul_one]
    exact (R ∙ (1 : (Fock (R := R)))).smul_mem _ (Submodule.mem_span_singleton_self _)
  · intro hp
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hp
    rw [TauCeti.HeisenbergFockSpace.mem_weightPiece_singleton]
    have h := (MvPolynomial.weightedHomogeneousSubmodule R Nat.succ 0).smul_mem c
      (MvPolynomial.isWeightedHomogeneous_one R Nat.succ)
    simpa only [map_smul, map_one, MvPolynomial.mem_weightedHomogeneousSubmodule] using h

/-- The canonical CFT grading on the rank-one Heisenberg formal vertex algebra at every level.
This does not specify a conformal vector, central charge or a general signed conformal VOA. -/
def gradedFormalVertexAxioms (k : R) :
    TauCeti.GradedFormalVertexAxioms R (TauCeti.HeisenbergFockSpace R R) where
  toFormalVertexAxioms := A k
  grading := TauCeti.HeisenbergFockSpace.weightPiece (Module.Basis.singleton PUnit.{1} R)
  isInternal_grading := TauCeti.HeisenbergFockSpace.isInternal_weightPiece
    (Module.Basis.singleton PUnit.{1} R)
  grading_zero := by
    rw [TauCeti.HeisenbergFockSpace.formalVertexAxioms_vacuum]
    exact zero_piece
  ncoeff_field_apply_mem_grading := by
    intro p q r n a v ha hv hr
    have h := (hasWeight_field_of_mem k ha).map_mem n (((G_natCast (R := R)) q).symm ▸ hv)
    have hw : (q : ℤ) + p - n - 1 = r := by omega
    rw [hw] at h
    exact (G_natCast (R := R)) r ▸ h
  ncoeff_field_apply_eq_zero := by
    intro p q n a v ha hv hn
    have h := (hasWeight_field_of_mem k ha).map_mem n (((G_natCast (R := R)) q).symm ▸ hv)
    have hneg : (q : ℤ) + p - n - 1 < 0 := by omega
    simpa only [(G_neg (R := R)) hneg, Submodule.mem_bot] using h

/-- A successor-weight-one exponent has precisely the first creation variable. -/
private theorem exponent_eq_single_zero {d : ℕ →₀ ℕ}
    (hd : Finsupp.weight Nat.succ d = 1) : d = Finsupp.single 0 1 := by
  classical
  have hz (i : ℕ) (hi : i ≠ 0) : d i = 0 := by
    by_contra hn
    have bound := Finsupp.le_weight_of_ne_zero' Nat.succ hn
    rw [hd] at bound
    omega
  have he : d = Finsupp.single 0 (d 0) := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp
    · simp [hi, hz i hi]
  rw [he, Finsupp.weight_single] at hd
  have h0 : d 0 = 1 := by simpa using hd
  simpa only [h0] using he

omit [HasUniqueDiv (TauCeti.HeisenbergFockSpace R R)] in
/-- Creation weight one consists exactly of scalar multiples of the first generator. -/
theorem weightPiece_singleton_one_eq_span :
    weightPiece (Module.Basis.singleton PUnit.{1} R) 1 =
      R ∙ ι R (ℕ →₀ R) (Finsupp.single 0 1) := by
  ext p
  constructor
  · intro hp
    have hp' := (mem_weightPiece_singleton (R := R)).mp hp
    have he := hp'.eq_monomial_of_unique_weight fun d hd ↦ exponent_eq_single_zero hd
    have hstate : p =
        ((E (R := R)) p).coeff (Finsupp.single 0 1) •
          ι R (ℕ →₀ R) (Finsupp.single 0 1) := by
      apply (E (R := R)).injective
      rw [map_smul]
      have hX : (E (R := R)) (ι R (ℕ →₀ R) (Finsupp.single 0 1)) =
          MvPolynomial.X 0 := by
        simpa only [b, Finsupp.coe_basisSingleOne] using equivMvPolynomial_ι_apply b 0
      rw [hX]
      simpa only [← MvPolynomial.C_mul_X_pow_eq_monomial, pow_one,
        MvPolynomial.smul_eq_C_mul] using he
    rw [hstate]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro hp
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hp
    rw [mem_weightPiece_singleton, map_smul]
    have hX : (E (R := R)) (ι R (ℕ →₀ R) (Finsupp.single 0 1)) =
        MvPolynomial.X 0 := by
      simpa only [b, Finsupp.coe_basisSingleOne] using equivMvPolynomial_ι_apply b 0
    rw [hX]
    have h := (MvPolynomial.weightedHomogeneousSubmodule R Nat.succ 1).smul_mem c
      (by simpa using MvPolynomial.isWeightedHomogeneous_X (R := R) Nat.succ 0)
    simpa only [MvPolynomial.mem_weightedHomogeneousSubmodule] using h

/-- All weight-one brackets vanish, at every level over the native scalar ring. -/
theorem weightOneZeroProduct_eq_zero (k : R)
    (x y : (gradedFormalVertexAxioms k).grading 1) :
    (gradedFormalVertexAxioms k).weightOneZeroProduct x y = 0 := by
  have hx : (x : (Fock (R := R))) ∈
      R ∙ ι R (ℕ →₀ R) (Finsupp.single 0 1) :=
    weightPiece_singleton_one_eq_span (R := R) ▸ x.property
  have hy : (y : (Fock (R := R))) ∈
      R ∙ ι R (ℕ →₀ R) (Finsupp.single 0 1) :=
    weightPiece_singleton_one_eq_span (R := R) ▸ y.property
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hy
  apply Subtype.ext
  rw [TauCeti.GradedFormalVertexAxioms.coe_weightOneZeroProduct_apply_apply]
  change (((A k).field (x : (Fock (R := R))))[[0]]) (y : (Fock (R := R))) = 0
  rw [← hc, ← hd]
  simp [A, TauCeti.HeisenbergFockSpace.formalVertexAxioms_field_ι_single_zero,
    TauCeti.HeisenbergFockSpace.ncoeff_bosonField,
    TauCeti.HeisenbergFockSpace.modeOperator_zero]

/-- The roadmap's generating-state zero-product check uses the reconstructed field. -/
theorem generatingState_zeroProduct (k : R) :
    (((gradedFormalVertexAxioms k).field
      (ι R (ℕ →₀ R) (Finsupp.single 0 1)))[[0]])
        (ι R (ℕ →₀ R) (Finsupp.single 0 1)) = 0 := by
  simp [gradedFormalVertexAxioms, A,
    TauCeti.HeisenbergFockSpace.formalVertexAxioms_field_ι_single_zero,
    TauCeti.HeisenbergFockSpace.ncoeff_bosonField,
    TauCeti.HeisenbergFockSpace.modeOperator_zero]

end TauCeti.HeisenbergFockSpace
