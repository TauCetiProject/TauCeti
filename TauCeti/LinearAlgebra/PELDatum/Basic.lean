/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticOLattice.Real
public import TauCeti.RingTheory.Semisimple.PositiveInvolution
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Order.Star.Rat
import TauCeti.RingTheory.Semisimple.Star.Basic

/-!
# Integral PEL data

An integral PEL datum consists of a full order in a finite-dimensional semisimple rational
algebra with positive involution, a symplectic lattice with adjoint order action, and a compatible
complex structure commuting with that action on the realification. We use the ambient rational
module presentation of `SymplecticOLattice`: the rational action restricts to the order, and the
realification of the lattice is identified with that of the rational module.

The alternating pairing is scalar-valued, using the identification of the Tate line with its
scalar coefficients via `2πi`. The positivity convention is `ψ(x, Jx) > 0` for nonzero `x`.
The order action may be nonfaithful, and the lattice may have rank zero.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, §1.2.1.
* R. Kottwitz, *Points on some Shimura varieties over finite fields*, §5.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℚ B]

/-- An integral PEL datum over a full star-order `O` in a rational semisimple algebra. The lattice
lies in a rational `B`-module `V`, and the compatible complex structure is on its realification.
The order action is obtained by restriction from `B`, with no faithfulness requirement. -/
structure IntegralPELDatum (O : StarOrder B) (V : Type*) [AddCommGroup V] [Module ℚ V]
    [Module B V] [IsScalarTower ℚ B V] where
  /-- Positivity of the given involution. -/
  star_pos : ∀ b : B, b ≠ 0 → 0 < Algebra.semisimpleReducedTrace ℚ B (b * star b)
  /-- The full symplectic lattice with an adjoint action of the order. -/
  lattice : SymplecticOLattice O V
  /-- The complex structure on the realification. -/
  J : AlmostComplexStructure (ℝ ⊗[ℚ] V)
  /-- The complex structure commutes with the extended algebra action. -/
  commute_J : ∀ b : B, Commute J.toLinearMap (baseChangeToModuleEnd ℚ ℝ B V b)
  /-- The real symplectic form is compatible with the complex structure. -/
  compatible : lattice.realForm.Compatible J

namespace IntegralPELDatum

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]
  {O O' : StarOrder B} (D : IntegralPELDatum O V)

/-- Recover the bundled positive involution on the rational algebra. -/
def positiveInvolution : PositiveInvolution B := PositiveInvolution.ofStarRing D.star_pos

@[simp]
theorem positiveInvolution_toStarRing : D.positiveInvolution.toStarRing = ‹StarRing B› := (rfl)

include D in
/-- The rationalized lattice spans a finite-dimensional rational vector space. -/
theorem finiteDimensional : FiniteDimensional ℚ V :=
  Module.Finite.of_isFullLattice D.lattice.lattice

include D in
/-- Positivity of the involution on the finite-dimensional algebra implies semisimplicity. -/
theorem isSemisimpleRing : IsSemisimpleRing B := by
  have : Submodule.IsFullLattice ℚ O.toSubalgebra.toSubmodule :=
    IntegralOrder.isOrder_iff_isFullLattice.mp O.isOrder
  have := Module.Finite.of_isFullLattice (A := ℚ) O.toSubalgebra.toSubmodule
  have := IsArtinianRing.of_finite ℚ B
  have := isProperStar_of_forall_pos_mul_star
    (Algebra.semisimpleReducedTrace ℚ B).toAddMonoidHom D.star_pos
  exact isSemisimpleRing_of_isProperStar B

/-- A datum is determined by its lattice and complex structure for the fixed order and action. -/
@[ext]
theorem ext {D₁ D₂ : IntegralPELDatum O V} (hL : D₁.lattice = D₂.lattice) (hJ : D₁.J = D₂.J) :
    D₁ = D₂ := by
  cases D₁
  cases D₂
  cases hL
  cases hJ
  rfl

/-- Positivity of the real pairing in the PEL sign convention. -/
theorem pos {x : ℝ ⊗[ℚ] V} (hx : x ≠ 0) : 0 < D.lattice.realForm x (D.J x) :=
  D.compatible.tames x hx

/-- The realified pairing is nondegenerate. -/
theorem nondegenerate_real : D.lattice.realForm.toBilinForm.Nondegenerate :=
  D.lattice.realForm.nondegenerate

/-- The extended algebra action is adjoint to the action of the involution, including for
coefficients outside the integral order. -/
theorem realForm_adjoint (b : B) (x y : ℝ ⊗[ℚ] V) :
    D.lattice.realForm (baseChangeToModuleEnd ℚ ℝ B V b x) y =
      D.lattice.realForm x (baseChangeToModuleEnd ℚ ℝ B V (star b) y) := by
  have he := LinearMap.IsAdjointPair.baseChange (A := ℝ)
    (f := DistribSMul.toLinearMap ℚ V b) (g := DistribSMul.toLinearMap ℚ V (star b))
    (D.lattice.adjoint_algebra b) x y
  simpa only [baseChangeToModuleEnd_apply, SymplecticOLattice.realForm_toBilinForm] using he

/-- The complex action `h(a+bi) = a + bJ` in the real endomorphism algebra. -/
def h : ℂ →ₐ[ℝ] Module.End ℝ (ℝ ⊗[ℚ] V) :=
  Complex.liftAux D.J.toLinearMap D.J.toLinearMap_mul_self

@[simp]
theorem h_apply (z : ℂ) (x : ℝ ⊗[ℚ] V) : D.h z x = z.re • x + z.im • D.J x := by
  simp [h, Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem h_I : D.h Complex.I = D.J.toLinearMap := Complex.liftAux_apply_I _ _

/-- The complex action commutes with every realified algebra operator. -/
theorem h_commute (z : ℂ) (b : B) : Commute (D.h z) (baseChangeToModuleEnd ℚ ℝ B V b) := by
  refine LinearMap.ext fun x => ?_
  have hj := LinearMap.congr_fun (D.commute_J b).eq x
  simp only [mul_apply_eq_comp, h_apply, map_add, map_smul] at hj ⊢
  rw [hj]

/-- Complex conjugation is adjoint to the complex action for the real symplectic pairing. -/
theorem h_adjoint (z : ℂ) (x y : ℝ ⊗[ℚ] V) :
    D.lattice.realForm (D.h z x) y = D.lattice.realForm x (D.h (star z) y) := by
  have hJ := D.J.bilinForm_apply_left_eq_neg_apply_right
    ((D.lattice.realForm.invariant_iff D.J).mp D.compatible.invariant) x y
  rw [D.lattice.realForm_toBilinForm] at hJ
  simp [h_apply, hJ, Complex.star_def]

/-- Construct the datum from the complex algebra action satisfying the adjoint, commutation
and positivity conditions. The complex structure is recovered from the action of `i`. -/
def ofH (hpos : ∀ b : B, b ≠ 0 →
    0 < Algebra.semisimpleReducedTrace ℚ B (b * star b))
    (L : SymplecticOLattice O V) (f : ℂ →ₐ[ℝ] Module.End ℝ (ℝ ⊗[ℚ] V))
    (hcomm : ∀ b z, Commute (f z) (baseChangeToModuleEnd ℚ ℝ B V b))
    (hadj : ∀ z x y, L.realForm (f z x) y = L.realForm x (f (star z) y))
    (hpositive : ∀ x, x ≠ 0 → 0 < L.realForm x (f Complex.I x)) : IntegralPELDatum O V := by
  have hsq : f Complex.I * f Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  let J : AlmostComplexStructure (ℝ ⊗[ℚ] V) :=
    ⟨f Complex.I, hsq⟩
  refine ⟨hpos, L, J, fun b => hcomm b Complex.I, ?_⟩
  refine (L.realForm.compatible_iff J).mpr ⟨(L.realForm.invariant_iff J).mpr ?_, hpositive⟩
  intro x y
  have he := hadj Complex.I x (J y)
  rw [Complex.star_def, Complex.conj_I, map_neg, LinearMap.neg_apply] at he
  have hj (v : ℝ ⊗[ℚ] V) : f Complex.I v = J v := rfl
  rw [hj, hj, J.apply_apply, neg_neg] at he
  exact he

@[simp]
theorem ofH_lattice (hpos : ∀ b : B, b ≠ 0 →
    0 < Algebra.semisimpleReducedTrace ℚ B (b * star b))
    (L : SymplecticOLattice O V) (f : ℂ →ₐ[ℝ] Module.End ℝ (ℝ ⊗[ℚ] V))
    (hcomm : ∀ b z, Commute (f z) (baseChangeToModuleEnd ℚ ℝ B V b))
    (hadj : ∀ z x y, L.realForm (f z x) y = L.realForm x (f (star z) y))
    (hpositive : ∀ x, x ≠ 0 → 0 < L.realForm x (f Complex.I x)) :
    (ofH hpos L f hcomm hadj hpositive).lattice = L := (rfl)

@[simp]
theorem ofH_h (hpos : ∀ b : B, b ≠ 0 →
    0 < Algebra.semisimpleReducedTrace ℚ B (b * star b))
    (L : SymplecticOLattice O V) (f : ℂ →ₐ[ℝ] Module.End ℝ (ℝ ⊗[ℚ] V))
    (hcomm : ∀ b z, Commute (f z) (baseChangeToModuleEnd ℚ ℝ B V b))
    (hadj : ∀ z x y, L.realForm (f z x) y = L.realForm x (f (star z) y))
    (hpositive : ∀ x, x ≠ 0 → 0 < L.realForm x (f Complex.I x)) :
    (ofH hpos L f hcomm hadj hpositive).h = f := by
  apply Complex.algHom_ext
  rw [h_I]
  rfl

/-- Reconstructing the datum from its complex action recovers the original datum. -/
@[simp]
theorem ofH_h_self : ofH D.star_pos D.lattice D.h (fun b z => D.h_commute z b)
    D.h_adjoint (fun x hx => by simpa only [D.h_I] using D.pos hx) = D := by
  refine ext ?_ ?_
  · rfl
  · apply AlmostComplexStructure.toLinearMap_injective
    exact D.h_I

/-- Reversing the complex structure while keeping the form violates positivity in positive rank. -/
theorem not_compatible_neg [Nontrivial (ℝ ⊗[ℚ] V)] :
    ¬ D.lattice.realForm.Compatible (-D.J) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : ℝ ⊗[ℚ] V)
  have hinj := D.compatible.tames.injective_add h.tames
  exact hx (hinj (by simp))

/-- Restriction to a full star-suborder leaves the pairing and complex structure unchanged. -/
def ofSubOrder (hO : O' ≤ O) : IntegralPELDatum O' V where
  star_pos := D.star_pos
  lattice := D.lattice.ofSubOrder hO
  J := D.J
  commute_J := D.commute_J
  compatible := by simpa using D.compatible

@[simp]
theorem ofSubOrder_lattice (hO : O' ≤ O) : (D.ofSubOrder hO).lattice = D.lattice.ofSubOrder hO :=
  (rfl)

@[simp]
theorem ofSubOrder_J (hO : O' ≤ O) : (D.ofSubOrder hO).J = D.J := (rfl)

@[simp]
theorem ofSubOrder_h (hO : O' ≤ O) : (D.ofSubOrder hO).h = D.h := (rfl)

/-- The zero datum for any full star-order in an algebra with positive involution. -/
def zero [Subsingleton V] (hpos : ∀ b : B, b ≠ 0 →
    0 < Algebra.semisimpleReducedTrace ℚ B (b * star b)) : IntegralPELDatum O V where
  star_pos := hpos
  lattice := SymplecticOLattice.zero O V
  J := ⟨0, Subsingleton.elim _ _⟩
  commute_J _ := Subsingleton.elim _ _
  compatible := by
    refine (SymplecticForm.compatible_iff _ _).mpr ⟨?_, ?_⟩
    · exact Subsingleton.elim _ _
    · intro x hx
      exact (hx (Subsingleton.elim _ _)).elim

@[simp]
theorem zero_lattice [Subsingleton V] (hpos : ∀ b : B, b ≠ 0 →
    0 < Algebra.semisimpleReducedTrace ℚ B (b * star b)) :
    (zero (O := O) (V := V) hpos).lattice = SymplecticOLattice.zero O V := (rfl)

-- The zero datum has dual index one.
example [Subsingleton V] (hpos : ∀ b : B, b ≠ 0 →
    0 < Algebra.semisimpleReducedTrace ℚ B (b * star b)) :
    (zero (O := O) (V := V) hpos).lattice.dualIndex = 1 := by simp

section Int

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- Construct an integral datum with scalar action from an integer symplectic lattice and a
compatible complex structure. This includes Siegel data of all polarization types. -/
def ofInt (L : SymplecticOLattice ℤ W) (J : AlmostComplexStructure (ℝ ⊗[ℚ] W))
    (hJ : L.realForm.Compatible J) : IntegralPELDatum StarOrder.int W where
  star_pos b hb := by
    simpa [Algebra.trace_self_apply] using mul_self_pos.2 hb
  lattice := L.ofInt
  J := J
  commute_J b := by
    have hb : baseChangeToModuleEnd ℚ ℝ ℚ W b = algebraMap ℚ _ b := by
      refine TensorProduct.AlgebraTensorModule.ext fun a x => ?_
      simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
    rw [hb]
    exact Algebra.commute_algebraMap_right b J.toLinearMap
  compatible := by simpa using hJ

@[simp]
theorem ofInt_lattice (L : SymplecticOLattice ℤ W) (J : AlmostComplexStructure (ℝ ⊗[ℚ] W))
    (hJ : L.realForm.Compatible J) : (ofInt L J hJ).lattice = L.ofInt := (rfl)

@[simp]
theorem ofInt_J (L : SymplecticOLattice ℤ W) (J : AlmostComplexStructure (ℝ ⊗[ℚ] W))
    (hJ : L.realForm.Compatible J) : (ofInt L J hJ).J = J := (rfl)

end Int

end IntegralPELDatum

end TauCeti
