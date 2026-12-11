/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.LinearAlgebra.SymplecticOLattice.Real
public import TauCeti.RingTheory.IntegralOrder.Star.Order
public import TauCeti.RingTheory.Semisimple.PositiveInvolution

/-!
# Integral PEL data

An integral PEL datum consists of a star-order in a semisimple rational algebra with
positive involution, a symplectic order-lattice, and a compatible almost complex structure
on the realification. The complex structure commutes with the coefficient action.

The rational space is the ambient space of the full lattice. The alternating form is
scalar-valued, using the identification of the Tate-twist line with the coefficient ring.
The sign convention is that `ψ(x, J x)` is positive on nonzero vectors. The complex
algebra map sends `i` to `J` and intertwines conjugation with adjunction for `ψ`.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*,
  Condition 1.2.1.2 and Definition 1.2.1.3.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

variable {B V : Type*} [Ring B] [StarRing B] [Algebra ℚ B]
  [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]

/-- An integral PEL datum on a rational representation of a semisimple algebra.
The order acts on the ambient space by restriction. Its stable full lattice may have rank zero,
and neither the order action nor the rational action is required to be faithful. -/
@[ext]
structure IntegralPELDatum [FiniteDimensional ℚ B] [IsSemisimpleRing B] (O : StarOrder B)
    (V : Type*) [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V] where
  /-- Positivity of the involution on the coefficient algebra. -/
  star_pos (b : B) (hb : b ≠ 0) : 0 < Algebra.semisimpleReducedTrace ℚ B (b * star b)
  /-- The lattice and its alternating pairing. -/
  lattice : SymplecticOLattice O V
  /-- The real almost complex structure. -/
  J : AlmostComplexStructure (ℝ ⊗[ℚ] V)
  /-- The complex structure commutes with the real extension of the coefficient action. -/
  commute_J (b : B) : Commute (baseChangeToModuleEnd ℚ ℝ B V b) J.toLinearMap
  /-- The real pairing is invariant under the complex structure and tames it. -/
  compatible : lattice.realSymplecticForm.Compatible J

namespace IntegralPELDatum

variable [FiniteDimensional ℚ B] [IsSemisimpleRing B] {O : StarOrder B}
  (D : IntegralPELDatum O V)

/-- The positive involution of the coefficient algebra of an integral PEL datum. -/
def positiveInvolution : PositiveInvolution B := .ofStarRing D.star_pos

/-- The positive involution uses the given star operation of the coefficient algebra. -/
@[simp]
theorem positiveInvolution_toStarRing : D.positiveInvolution.toStarRing = ‹StarRing B› := (rfl)

/-- The real pairing is positive on a nonzero vector paired with its image under `J`. -/
theorem pos {x : ℝ ⊗[ℚ] V} (hx : x ≠ 0) :
    0 < D.lattice.realSymplecticForm x (D.J x) :=
  D.compatible.tames x hx

/-- On a nonzero realification, the negative complex structure violates compatibility
with the same pairing. -/
theorem not_compatible_neg [Nontrivial (ℝ ⊗[ℚ] V)] :
    ¬ D.lattice.realSymplecticForm.Compatible (-D.J) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : ℝ ⊗[ℚ] V)
  have hneg := h.tames x hx
  rw [AlmostComplexStructure.neg_apply, SymplecticForm.apply_neg, neg_pos] at hneg
  exact (D.pos hx).not_gt hneg

/-- The real pairing of an integral PEL datum is nondegenerate. -/
theorem nondegenerate_real : (D.lattice.pairing.baseChange ℝ).Nondegenerate := by
  simpa only [SymplecticOLattice.realSymplecticForm_toBilinForm] using
    D.lattice.realSymplecticForm.nondegenerate

/-- The real bilinear form obtained by applying `J` in the second argument is symmetric. -/
theorem isSymm_associatedBilinForm :
    (D.lattice.realSymplecticForm.associatedBilinForm D.J).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  simp only [SymplecticForm.associatedBilinForm_apply]
  let ω := D.lattice.realSymplecticForm
  have hj (x y : ℝ ⊗[ℚ] V) : ω (D.J x) y = -ω x (D.J y) :=
    D.J.bilinForm_apply_left_eq_neg_apply_right
      (fun v w ↦ D.compatible.invariant_apply v w) x y
  calc
    ω x (D.J y) = -ω (D.J y) x := (ω.neg_eq (D.J y) x).symm
    _ = ω y (D.J x) := by rw [hj, neg_neg]

/-- The complex action of a PEL datum, with values in the centralizer of the real coefficient
action. Commuting with the image of the coefficients is equivalent to commuting with their
real span, since the endomorphisms are real-linear. -/
def h : ℂ →ₐ[ℝ] Subalgebra.centralizer ℝ (Set.range (baseChangeToModuleEnd ℚ ℝ B V)) := by
  let C := Subalgebra.centralizer ℝ (Set.range (baseChangeToModuleEnd ℚ ℝ B V))
  have hj : D.J.toLinearMap ∈ C := (Subalgebra.mem_centralizer_iff ℝ).mpr (by
    rintro _ ⟨b, rfl⟩
    exact D.commute_J b)
  refine (Complex.liftAux D.J.toLinearMap D.J.toLinearMap_mul_self).codRestrict C fun z ↦ ?_
  rw [Complex.liftAux_apply]
  exact add_mem (C.algebraMap_mem _) (C.smul_mem hj _)

/-- The PEL complex action sends `i` to the chosen complex structure. -/
@[simp]
theorem h_I : (D.h Complex.I : Module.End ℝ (ℝ ⊗[ℚ] V)) = D.J.toLinearMap := by
  simp only [h, AlgHom.coe_codRestrict, Complex.liftAux_apply_I]

/-- Evaluation of the complex action in real and imaginary parts. -/
theorem h_apply (z : ℂ) (x : ℝ ⊗[ℚ] V) :
    (D.h z : Module.End ℝ (ℝ ⊗[ℚ] V)) x = z.re • x + z.im • D.J x := by
  simp [h, Algebra.algebraMap_eq_smul_one]

/-- Complex conjugation is adjunction for the real alternating pairing. -/
theorem h_adjoint (z : ℂ) (x y : ℝ ⊗[ℚ] V) :
    D.lattice.realSymplecticForm ((D.h z : Module.End ℝ (ℝ ⊗[ℚ] V)) x) y =
      D.lattice.realSymplecticForm x ((D.h (star z) : Module.End ℝ (ℝ ⊗[ℚ] V)) y) := by
  let ω := D.lattice.realSymplecticForm
  have hj : ω.toBilinForm (D.J x) y = -ω.toBilinForm x (D.J y) :=
    D.J.bilinForm_apply_left_eq_neg_apply_right
      (fun v w ↦ D.compatible.invariant_apply v w) x y
  -- Evaluate using the underlying bilinear form so its linearity is available to simp.
  change ω.toBilinForm ((D.h z : Module.End ℝ (ℝ ⊗[ℚ] V)) x) y =
    ω.toBilinForm x ((D.h (star z) : Module.End ℝ (ℝ ⊗[ℚ] V)) y)
  simp [h_apply, Complex.star_def, hj]

/-- The star-adjointness of the lattice action extends to all rational coefficients. -/
theorem pairing_adjoint (b : B) (x y : V) :
    D.lattice.pairing (b • x) y = D.lattice.pairing x (star b • y) := by
  have hspan : Submodule.span ℚ (O : Set B) = ⊤ := O.isOrder.span_eq_top
  have hb : b ∈ Submodule.span ℚ (O : Set B) := hspan ▸ Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem b hb => exact D.lattice.adjoint ⟨b, hb⟩ x y
  | zero => simp
  | add b c _ _ hb hc => simp [add_smul, hb, hc]
  | smul q b _ hb =>
    simp [smul_assoc, hb]

/-- The involution gives the adjoint of the coefficient action also on the realification. -/
theorem realPairing_adjoint (b : B) (x y : ℝ ⊗[ℚ] V) :
    D.lattice.realSymplecticForm (baseChangeToModuleEnd ℚ ℝ B V b x) y =
      D.lattice.realSymplecticForm x (baseChangeToModuleEnd ℚ ℝ B V (star b) y) := by
  -- The adjoint-pair theorem acts on the underlying bilinear form of the real pairing.
  change D.lattice.realSymplecticForm.toBilinForm _ _ = _
  simp only [SymplecticOLattice.realSymplecticForm_toBilinForm, baseChangeToModuleEnd_apply]
  exact LinearMap.IsAdjointPair.baseChange (A := ℝ)
    (f := DistribSMul.toLinearMap ℚ V b) (g := DistribSMul.toLinearMap ℚ V (star b))
    (D.pairing_adjoint b) x y

/-- Passing to a full star-suborder restricts the lattice action and retains the bilinear form
and the real complex structure. -/
def ofSubOrder {P : StarOrder B} (hle : P ≤ O) : IntegralPELDatum P V where
  star_pos := D.star_pos
  lattice :=
    { toSubmodule :=
        { D.lattice.toSubmodule.toAddSubgroup with
          smul_mem' := fun a _ hx ↦ D.lattice.toSubmodule.smul_mem ⟨a, hle a.property⟩ hx }
      isFullLattice := D.lattice.isFullLattice
      pairing := D.lattice.pairing
      isAlt := D.lattice.isAlt
      nondegenerate := D.lattice.nondegenerate
      integral := D.lattice.integral
      adjoint := fun a ↦ D.lattice.adjoint ⟨a, hle a.property⟩ }
  J := D.J
  commute_J := D.commute_J
  compatible := by
    convert D.compatible using 1
    apply SymplecticForm.toBilinForm_injective
    simp

/-- Restriction of the order preserves the underlying integer lattice. -/
@[simp]
theorem ofSubOrder_lattice {P : StarOrder B} (hle : P ≤ O) :
    (D.ofSubOrder hle).lattice.lattice = D.lattice.lattice := by
  ext x
  simp only [SymplecticOLattice.mem_lattice]
  rfl

/-- Restriction of the order leaves the rational form unchanged. -/
@[simp]
theorem ofSubOrder_form {P : StarOrder B} (hle : P ≤ O) :
    (D.ofSubOrder hle).lattice.pairing = D.lattice.pairing := (rfl)

/-- Restriction of the order retains the real complex structure. -/
@[simp]
theorem ofSubOrder_J {P : StarOrder B} (hle : P ≤ O) :
    (D.ofSubOrder hle).J = D.J := (rfl)

/-- The zero representation carries integral PEL data for every positive involution and
star-order. -/
def zero (O : StarOrder B) (V : Type*) [AddCommGroup V] [Module ℚ V]
    [Module B V] [IsScalarTower ℚ B V] [Subsingleton V]
    (hpos : ∀ b : B, b ≠ 0 → 0 < Algebra.semisimpleReducedTrace ℚ B (b * star b)) :
    IntegralPELDatum O V where
  star_pos := hpos
  lattice := SymplecticOLattice.zero O V
  J := ⟨0, Subsingleton.elim _ _⟩
  commute_J _ := Subsingleton.elim _ _
  compatible := .of_tames (by
    rw [SymplecticForm.invariant_iff]
    intro x y
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
    simp) (fun x hx ↦ (hx (Subsingleton.elim x 0)).elim)

/-- The zero datum has dual index one. -/
@[simp]
theorem dualIndex_zero (O : StarOrder B) (V : Type*) [AddCommGroup V] [Module ℚ V]
    [Module B V] [IsScalarTower ℚ B V] [Subsingleton V]
    (hpos : ∀ b : B, b ≠ 0 → 0 < Algebra.semisimpleReducedTrace ℚ B (b * star b)) :
    (zero O V hpos).lattice.dualIndex = 1 :=
  SymplecticOLattice.dualIndex_zero

end IntegralPELDatum

end TauCeti
