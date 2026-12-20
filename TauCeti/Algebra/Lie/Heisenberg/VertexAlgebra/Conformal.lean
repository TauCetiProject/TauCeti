/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Vertex.Conformal.SelfProduct
public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Quadratic.SelfProduct
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Quadratic.Degree
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Quadratic.Gram
public import TauCeti.Algebra.Lie.Heisenberg.VertexAlgebra.Graded

/-!
# The intrinsic conformal Heisenberg Fock vertex algebra

A finite identity contraction supplies the quadratic state, central charge and
degree action for the existing reconstructed Fock vertex algebra. The resulting
CFT-type object retains all state fields and the actual signed creation-weight
pieces. For a finite-dimensional generator module with symmetric nondegenerate
form, the half basis/dual-basis contraction yields the intrinsic Gram state and
central charge equal to the generator rank. Changing the basis gives the same
normalized vertex operator algebra.

The rank-one complex normalization is compared with Kac, arXiv:1512.00821v2,
Example 4.1 and Proposition 4.6, pages 26–27, and Frenkel,
Vertex Algebras and Algebraic Curves, arXiv:math/0007054v4, page 875-12.
The arbitrary-basis Gram construction over a characteristic-zero field is
proved here, rather than asserted to be a theorem of these rank-one examples.
The native constructor retains its normalized zero cases. For a nonzero generator
space the conformal vector is nonzero, as required by Frenkel's Definition 3.1.
-/

public section
noncomputable section
open LinearMap.BilinForm
open scoped VertexOperator
namespace TauCeti.HeisenbergFockSpace
open TauCeti TauCeti.HeisenbergFockSpace TauCeti.HeisenbergFockSpace
open TauCeti.HeisenbergFockSpace TauCeti.CFTTypeVertexOperatorAlgebraAxioms
variable {R H I J : Type*} [Field R] [CharZero R] [AddCommGroup H] [Module R H]

/-- The CFT-type vertex operator algebra on Fock space with the finite quadratic state
of an identity contraction as conformal vector, central charge `finrank R H`, and
signed creation-weight grading. -/
def finiteContractionCFT (basis : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset J) (c : J → R) (a b : J → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h) :
    CFTTypeVertexOperatorAlgebraAxioms R (HeisenbergFockSpace R H) := by
  letI := moduleFinite_of_contraction B s c a b hc
  letI := Module.Finite.finite_basis basis
  letI := Module.Free.of_basis basis
  have hF := gradedFormalVertexAxioms_toFormalVertexAxioms basis B hB
  have hf := congrArg FormalVertexAxioms.field hF
  have ht := congrArg FormalVertexAxioms.translation hF
  have hv := congrArg FormalVertexAxioms.vacuum hF
  refine ofGraded (gradedFormalVertexAxioms basis B hB)
    (signedWeightPiece basis) ?_ (moduleFinite_signedWeightPiece basis)
    (finiteQuadraticState s c a b) (Module.finrank R H : R) ?_ ?_
  · intro n
    rw [gradedFormalVertexAxioms_grading, signedWeightPiece_natCast]
  · apply FormalVertexAxioms.lie_ncoeff_conformal_eq_of_self_product
    intro n
    rw [hf, ht, hv]
    simpa only [formalVertexAxioms_translation, formalVertexAxioms_vacuum,
      Derivation.coeFn_coe] using
        ncoeff_formalVertexAxioms_field_finiteQuadraticState_apply_self_eq_finrank B hB s c a b hc n
  · intro d p hp
    rw [hf]
    exact ncoeff_one_formalVertexAxioms_field_finiteQuadraticState_apply_of_mem_signedWeightPiece
      basis B hB s c a b hc hp

/-- The native conformal construction keeps all actual reconstructed state fields. -/
@[simp] theorem finiteContractionCFT_toFormalVertexAxioms (basis : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) (s : Finset J)
    (c : J → R) (a b : J → H) (hc) :
    (finiteContractionCFT basis B hB s c a b hc).toFormalVertexAxioms =
      formalVertexAxioms B hB := by
  unfold finiteContractionCFT
  rw [ofGraded_toFormalVertexAxioms, gradedFormalVertexAxioms_toFormalVertexAxioms]

/-- The actual conformal vector is the finite quadratic Fock state. -/
@[simp] theorem finiteContractionCFT_conformalVector (basis : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) (s : Finset J)
    (c : J → R) (a b : J → H) (hc) :
    (finiteContractionCFT basis B hB s c a b hc).conformalVector =
      finiteQuadraticState s c a b := by
  unfold finiteContractionCFT
  exact ofGraded_conformalVector ..

/-- A nontrivial native Fock carrier has central charge equal to the generator rank. -/
@[simp] theorem finiteContractionCFT_centralCharge
    (basis : Module.Basis I R H) (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset J) (c : J → R) (a b : J → H) (hc) :
    (finiteContractionCFT basis B hB s c a b hc).centralCharge =
      (Module.finrank R H : R) := by
  unfold finiteContractionCFT
  exact ofGraded_centralCharge_of_nontrivial ..

/-- A nonzero generator space gives a nonzero finite-contraction conformal state. -/
theorem finiteContractionCFT_conformalVector_ne_zero [Nontrivial H]
    (basis : Module.Basis I R H) (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset J) (c : J → R) (a b : J → H) (hc) :
    (finiteContractionCFT basis B hB s c a b hc).conformalVector ≠ 0 := by
  let := moduleFinite_of_contraction B s c a b hc
  intro hz
  rw [finiteContractionCFT_conformalVector] at hz
  have hp := ncoeff_formalVertexAxioms_field_finiteQuadraticState_apply_self_eq_finrank B hB s c a
    b hc 3
  have hs : ((Module.finrank R H : R) / 2) • (1 : HeisenbergFockSpace R H) = 0 := by
    simpa [hz] using hp.symm
  have hn : (Module.finrank R H : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Module.finrank_pos (R := R) (M := H)))
  exact (div_ne_zero hn (by norm_num)) ((smul_eq_zero.mp hs).resolve_right one_ne_zero)

/-- The finite-contraction CFT retains the actual signed Fock weight spaces. -/
@[simp] theorem finiteContractionCFT_grading (basis : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) (s : Finset J)
    (c : J → R) (a b : J → H) (hc) (d : ℤ) :
    (finiteContractionCFT basis B hB s c a b hc).grading d = signedWeightPiece basis d := by
  unfold finiteContractionCFT
  exact ofGraded_grading ..

end TauCeti.HeisenbergFockSpace

open scoped VertexOperator BigOperators
namespace TauCeti.HeisenbergFockSpace
open Module TauCeti TauCeti.HeisenbergFockSpace TauCeti.HeisenbergFockSpace
variable {R H I : Type*} [Field R] [AddCommGroup H] [Module R H]
variable [FiniteDimensional R H]

variable [CharZero R]

/-- A symmetric nondegenerate Gram form supplies the genuine intrinsic Fock CFT. -/
def cftTypeVertexAxioms (basis : Basis I R H) (B : LinearMap.BilinForm R H)
    (hB : B.IsSymm) (hn : B.Nondegenerate) :
    CFTTypeVertexOperatorAlgebraAxioms R (HeisenbergFockSpace R H) := by
  classical
  have : Finite I := Module.Finite.finite_basis basis
  let : Fintype I := Fintype.ofFinite I
  exact finiteContractionCFT basis B hB Finset.univ (fun _ ↦ (2 : R)⁻¹)
    basis (B.dualBasis hn basis) (sum_inv_two_smul_basis_dualBasis_add_eq_self B hB hn basis (by
      norm_num))

/-- The intrinsic CFT retains all native reconstructed state fields. -/
@[simp] theorem cftTypeVertexAxioms_toFormalVertexAxioms
    (basis : Basis I R H) (B : LinearMap.BilinForm R H)
    (hB : B.IsSymm) (hn : B.Nondegenerate) :
    (cftTypeVertexAxioms basis B hB hn).toFormalVertexAxioms = formalVertexAxioms B hB := by
  unfold cftTypeVertexAxioms
  exact finiteContractionCFT_toFormalVertexAxioms ..

/-- The intrinsic CFT uses the existing basis-independent Gram conformal state. -/
@[simp] theorem cftTypeVertexAxioms_conformalVector
    (basis : Basis I R H) (B : LinearMap.BilinForm R H)
    (hB : B.IsSymm) (hn : B.Nondegenerate) :
    (cftTypeVertexAxioms basis B hB hn).conformalVector = quadraticState B hn := by
  classical
  have : Finite I := Module.Finite.finite_basis basis
  let : Fintype I := Fintype.ofFinite I
  unfold cftTypeVertexAxioms
  rw [finiteContractionCFT_conformalVector]
  exact finiteQuadraticState_eq_quadraticState B hB Finset.univ
    (fun _ ↦ (2 : R)⁻¹) basis (B.dualBasis hn basis)
    (sum_inv_two_smul_basis_dualBasis_add_eq_self B hB hn basis (by norm_num)) (by norm_num)

/-- The intrinsic CFT has central charge equal to the generator rank. -/
@[simp] theorem cftTypeVertexAxioms_centralCharge
    (basis : Basis I R H) (B : LinearMap.BilinForm R H)
    (hB : B.IsSymm) (hn : B.Nondegenerate) :
    (cftTypeVertexAxioms basis B hB hn).centralCharge = (Module.finrank R H : R) := by
  unfold cftTypeVertexAxioms
  exact finiteContractionCFT_centralCharge ..

/-- The intrinsic Fock conformal vector is nonzero when the generator space is nonzero. -/
theorem cftTypeVertexAxioms_conformalVector_ne_zero [Nontrivial H]
    (basis : Basis I R H) (B : LinearMap.BilinForm R H)
    (hB : B.IsSymm) (hn : B.Nondegenerate) :
    (cftTypeVertexAxioms basis B hB hn).conformalVector ≠ 0 := by
  unfold cftTypeVertexAxioms
  exact finiteContractionCFT_conformalVector_ne_zero basis B hB _ _ _ _ _

/-- Every integer coefficient of the intrinsic conformal field is the actual Gram-state field. -/
theorem cftTypeVertexAxioms_field_conformalVector (basis : Basis I R H)
    (B : LinearMap.BilinForm R H)
    (hB : B.IsSymm) (hn : B.Nondegenerate) (n : ℤ) (v : HeisenbergFockSpace R H) :
    (((cftTypeVertexAxioms basis B hB hn).field
      (cftTypeVertexAxioms basis B hB hn).conformalVector)[[n]]) v =
      (((formalVertexAxioms B hB).field (quadraticState B hn))[[n]]) v := by
  rw [cftTypeVertexAxioms_conformalVector]
  have hp := congrArg FormalVertexAxioms.field
    (cftTypeVertexAxioms_toFormalVertexAxioms basis B hB hn)
  rw [hp]
/-- Every signed integer grading is the actual Fock creation-weight grading. -/
@[simp] theorem cftTypeVertexAxioms_grading (basis : Basis I R H) (B : LinearMap.BilinForm R H)
    (hB : B.IsSymm) (hn : B.Nondegenerate) (d : ℤ) :
    (cftTypeVertexAxioms basis B hB hn).grading d = signedWeightPiece basis d := by
  unfold cftTypeVertexAxioms
  exact finiteContractionCFT_grading ..

/-- Changing the basis yields the same normalized native VOA. -/
theorem cftTypeVertexAxioms_basis_independent {J : Type*}
    (basis : Basis I R H) (other : Basis J R H)
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) (hn : B.Nondegenerate) :
    cftTypeVertexAxioms basis B hB hn = cftTypeVertexAxioms other B hB hn := by
  apply CFTTypeVertexOperatorAlgebraAxioms.ext
  apply VertexOperatorAlgebraAxioms.ext
  · exact (cftTypeVertexAxioms_toFormalVertexAxioms basis B hB hn).trans
      (cftTypeVertexAxioms_toFormalVertexAxioms other B hB hn).symm
  · exact (cftTypeVertexAxioms_conformalVector basis B hB hn).trans
      (cftTypeVertexAxioms_conformalVector other B hB hn).symm
end TauCeti.HeisenbergFockSpace

