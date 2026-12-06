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
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.PDeriv
import TauCeti.Algebra.Vertex.FieldDegree
import TauCeti.Data.Finsupp.Weight.NatSucc

/-!
# The rank-one Heisenberg graded vertex algebra at every level

The existing Heisenberg Fock state carrier is graded by total creation weight: variable n has
weight n + 1. The reconstructed fields preserve this grading with the vertex mode shift, for
all levels k, including zero. Weight zero is the vacuum line, and the weight-one Lie bracket
vanishes on every pair of weight-one states.

The construction follows Fedor Popov's formalization with informal mathematical contributions
by Leonardo Rastelli: [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA), revision
faedf8eb9e3fe275d3ac09e645aac694e496e965, `VOA/Examples/HeisenbergGrading.lean`.

The native construction works over a commutative ring when its existing Fock carrier has
HasUniqueDiv. No nonzero-level, field, characteristic-zero or finite-dimensional hypothesis is
added. This constructs a graded formal vertex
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
omit [HasUniqueDiv (TauCeti.HeisenbergFockSpace R R)] in
private theorem E_ι_single (j : ℕ) :
    (E (R := R)) (ι R (ℕ →₀ R) (Finsupp.single j 1)) = MvPolynomial.X j := by
  simpa only [b, Finsupp.coe_basisSingleOne] using equivMvPolynomial_ι_apply b j

omit [HasUniqueDiv (TauCeti.HeisenbergFockSpace R R)] in
private theorem E_symm_X (j : ℕ) :
    (E (R := R)).symm (MvPolynomial.X j) = ι R (ℕ →₀ R) (Finsupp.single j 1) := by
  simpa only [b, Finsupp.coe_basisSingleOne] using equivMvPolynomial_symm_X b j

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
private theorem G_natCast (q : ℕ) :
    (G (R := R)) q =
      TauCeti.HeisenbergFockSpace.weightPiece (Module.Basis.singleton PUnit.{1} R) q := by
  have hw (d : ℕ →₀ ℕ) :
      Finsupp.weight (fun i : ℕ ↦ (i : ℤ) + 1) d = (Finsupp.weight Nat.succ d : ℤ) := by
    simpa [Function.comp_def, Nat.succ_eq_add_one] using
      Finsupp.weight_comp (Nat.castAddMonoidHom ℤ) Nat.succ d
  ext p
  rw [mem_G, TauCeti.HeisenbergFockSpace.mem_weightPiece_singleton]
  constructor
  · intro hp d hd
    have h := hp hd
    rw [hw] at h
    exact_mod_cast h
  · intro hp d hd
    rw [hw, hp hd]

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
          (((j : R) + 1) * k) (hp'.pderiv (i := j) (n' := q - j - 1) (by ring))
      rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at h
      convert h using 1
      omega
  | negSucc j =>
    rw [show Int.negSucc j = -(j : ℤ) - 1 by omega,
      TauCeti.HeisenbergFockSpace.modeOperator_neg_natCast_sub_one_apply]
    apply mem_G.mpr
    rw [map_mul]
    rw [E_ι_single]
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
    rw [E_symm_X, map_add, Finsupp.weight_single]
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
    have hw : Finsupp.weight (fun i : ℕ ↦ (i : ℤ) + 1) d =
        (Finsupp.weight Nat.succ d : ℤ) := by
      simpa [Function.comp_def, Nat.succ_eq_add_one] using
        Finsupp.weight_comp (Nat.castAddMonoidHom ℤ) Nat.succ d
    rw [hw, hp' (MvPolynomial.mem_support_iff.mp hd)] at h
    exact h

/-- The rank-one Heisenberg vertex algebra with its total creation-weight grading: variable n
has weight n + 1, weight zero is the vacuum line, and the n-th mode sends weights p, q to
p + q - n - 1. No conformal vector or central charge is specified. -/
def gradedFormalVertexAxioms (k : R) :
    TauCeti.GradedFormalVertexAxioms R (TauCeti.HeisenbergFockSpace R R) where
  toFormalVertexAxioms := A k
  grading := TauCeti.HeisenbergFockSpace.weightPiece (Module.Basis.singleton PUnit.{1} R)
  isInternal_grading := TauCeti.HeisenbergFockSpace.isInternal_weightPiece
    (Module.Basis.singleton PUnit.{1} R)
  grading_zero := by
    rw [TauCeti.HeisenbergFockSpace.formalVertexAxioms_vacuum]
    exact weightPiece_zero_eq_span _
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

/-- The grading is the native total creation-weight grading. -/
@[simp] theorem gradedFormalVertexAxioms_grading (k : R) :
    (gradedFormalVertexAxioms k).grading =
      weightPiece (Module.Basis.singleton PUnit.{1} R) := by
  unfold gradedFormalVertexAxioms
  rfl

/-- The underlying state-field algebra is the native Heisenberg reconstruction at level k. -/
@[simp] theorem gradedFormalVertexAxioms_toFormalVertexAxioms (k : R) :
    (gradedFormalVertexAxioms k).toFormalVertexAxioms =
      formalVertexAxioms (k • LinearMap.mul R R)
        (by simpa only [levelForm] using levelForm_symm k) := by
  unfold gradedFormalVertexAxioms A levelForm
  rfl

/-- All weight-one zero products vanish, at every level over the native scalar ring. -/
@[simp] theorem weightOneZeroProduct_eq_zero (k : R)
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
  rw [gradedFormalVertexAxioms_toFormalVertexAxioms]
  rw [← hc, ← hd]
  simp [TauCeti.HeisenbergFockSpace.formalVertexAxioms_field_ι_single_zero,
    TauCeti.HeisenbergFockSpace.ncoeff_bosonField,
    TauCeti.HeisenbergFockSpace.modeOperator_zero]


/-- The native Lie bracket on weight one vanishes at every level. -/
@[simp] theorem lie_weightOne_eq_zero (k : R)
    (x y : (gradedFormalVertexAxioms k).grading 1) : ⁅x, y⁆ = 0 := by
  rw [TauCeti.GradedFormalVertexAxioms.lie_eq_weightOneZeroProduct]
  exact weightOneZeroProduct_eq_zero k x y

end TauCeti.HeisenbergFockSpace
