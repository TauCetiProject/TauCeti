/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticOLattice.Real
public import TauCeti.RingTheory.Semisimple.PositiveInvolution
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Star.Rat

/-!
# Integral PEL data

An integral PEL datum consists of a full order in a finite-dimensional semisimple rational
algebra with positive involution, a symplectic lattice with adjoint order action, and a compatible
complex structure commuting with that action on the realification. We use the ambient rational
module presentation of `SymplecticOLattice`: the rational action restricts to the order, and the
realification of the lattice is identified with that of the rational module.

The alternating pairing is scalar-valued, using the identification of the Tate line with its
scalar coefficients via `2πi`. The positivity convention is `ψ(x, Jx) > 0` for nonzero `x`.
The order action may be nonfaithful, and the lattice may have rank zero. On a nonzero space the
opposite complex structure `-J` makes `ψ(x, -Jx)` negative definite, so it never gives a datum for
the same lattice (`IntegralPELDatum.wrong_sign`).

A rational complex structure on `V` which commutes with the algebra, preserves the pairing and is
tamed by it extends to a datum (`IntegralPELDatum.ofRatComplexStructure`).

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
    [Module B V] where
  /-- Positivity of the given involution. -/
  semisimpleReducedTrace_mul_star_pos :
    ∀ b : B, b ≠ 0 → 0 < Algebra.semisimpleReducedTrace ℚ B (b * star b)
  /-- The full symplectic lattice with an adjoint action of the order. -/
  lattice : SymplecticOLattice O V
  /-- The complex structure on the realification. -/
  J : AlmostComplexStructure (ℝ ⊗[ℚ] V)
  /-- The complex structure commutes with the extended algebra action. -/
  commute_J : ∀ b : B, Commute J.toLinearMap (baseChangeToModuleEnd ℚ ℝ B V b)
  /-- The real symplectic form is compatible with the complex structure. -/
  compatible : lattice.realForm.Compatible J

namespace IntegralPELDatum

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module B V]
  {O O' : StarOrder B} (D : IntegralPELDatum O V)

/-- Recover the bundled positive involution on the rational algebra. -/
def positiveInvolution : PositiveInvolution B :=
  PositiveInvolution.ofStarRing D.semisimpleReducedTrace_mul_star_pos

@[simp]
theorem positiveInvolution_toStarRing : D.positiveInvolution.toStarRing = ‹StarRing B› := (rfl)

include D in
/-- The rationalized lattice spans a finite-dimensional rational vector space. -/
theorem finiteDimensional : FiniteDimensional ℚ V :=
  Module.Finite.of_isFullLattice D.lattice.lattice

include D in
/-- Positivity of the involution on the finite-dimensional algebra implies semisimplicity. -/
theorem isSemisimpleRing : IsSemisimpleRing B := by
  have := O.isOrder.finiteDimensional
  exact isSemisimpleRing_of_forall_pos_semisimpleReducedTrace_mul_star
    D.semisimpleReducedTrace_mul_star_pos

/-- A datum is determined by its lattice and complex structure for the fixed order and action. -/
@[ext]
theorem ext {D₁ D₂ : IntegralPELDatum O V} (hL : D₁.lattice = D₂.lattice) (hJ : D₁.J = D₂.J) :
    D₁ = D₂ := by
  cases D₁
  cases D₂
  cases hL
  cases hJ
  rfl

/-- The complex action `h(a+bi) = a + bJ` in the real endomorphism algebra. -/
def h : ℂ →ₐ[ℝ] Module.End ℝ (ℝ ⊗[ℚ] V) :=
  D.J.toComplexAlgHom

@[simp]
theorem h_apply (z : ℂ) (x : ℝ ⊗[ℚ] V) : D.h z x = z.re • x + z.im • D.J x :=
  D.J.toComplexAlgHom_apply z x

@[simp]
theorem h_I : D.h Complex.I = D.J.toLinearMap :=
  D.J.toComplexAlgHom_I

/-- The complex action commutes with every realified algebra operator. -/
theorem h_commute (z : ℂ) (b : B) : Commute (D.h z) (baseChangeToModuleEnd ℚ ℝ B V b) := by
  refine LinearMap.ext fun x => ?_
  have hj := LinearMap.congr_fun (D.commute_J b).eq x
  simp only [mul_apply_eq_comp, h_apply, map_add, map_smul] at hj ⊢
  rw [hj]

/-- The adjoint of `h z` for the real symplectic pairing is `h (star z)`. -/
theorem h_adjoint (z : ℂ) (x y : ℝ ⊗[ℚ] V) :
    D.lattice.realForm (D.h z x) y = D.lattice.realForm x (D.h (star z) y) := by
  have hJ := D.compatible.invariant.apply_apply_eq_neg x y
  simp only [SymplecticOLattice.realForm_toBilinForm] at hJ
  simp [h_apply, hJ, Complex.star_def]

/-- Positivity of the alternating form composed with the action of `i`. -/
theorem pos (x : ℝ ⊗[ℚ] V) (hx : x ≠ 0) : 0 < D.lattice.realForm x (D.h Complex.I x) := by
  simpa only [h_I] using D.compatible.associated_pos hx

/-- **Negative definiteness for the wrong sign**: replacing `J` by `-J`, the form `ψ(x, -Jx)` is
negative definite. -/
theorem realForm_neg_J_neg {x : ℝ ⊗[ℚ] V} (hx : x ≠ 0) :
    D.lattice.realForm x ((-D.J) x) < 0 := by
  have h : D.lattice.realForm x (-D.J x) = -D.lattice.realForm x (D.J x) :=
    map_neg (D.lattice.realForm.toBilinForm x) (D.J x)
  rw [AlmostComplexStructure.neg_apply, h, neg_neg_iff_pos]
  exact D.compatible.associated_pos hx

/-- **The wrong sign.** On a nonzero space, two data with the same lattice never have opposite
complex structures: composing `h` with complex conjugation does not give a datum. On the zero
space `J = -J`, and the hypothesis is needed. -/
theorem wrong_sign [Nontrivial V] (D' : IntegralPELDatum O V) (hL : D'.lattice = D.lattice) :
    D'.J ≠ -D.J := fun hJ ↦
  D.compatible.tames.not_tames_neg (hJ ▸ hL ▸ D'.compatible.tames)

/-- Construct the datum from the complex algebra action satisfying the adjoint, commutation
and positivity conditions. The complex structure is recovered from the action of `i`. -/
def ofH (hpos : ∀ b : B, b ≠ 0 →
    0 < Algebra.semisimpleReducedTrace ℚ B (b * star b))
    (L : SymplecticOLattice O V) (f : ℂ →ₐ[ℝ] Module.End ℝ (ℝ ⊗[ℚ] V))
    (hcomm : ∀ b z, Commute (f z) (baseChangeToModuleEnd ℚ ℝ B V b))
    (hadj : ∀ z x y, L.realForm (f z x) y = L.realForm x (f (star z) y))
    (hpositive : ∀ x, x ≠ 0 → 0 < L.realForm x (f Complex.I x)) : IntegralPELDatum O V where
  semisimpleReducedTrace_mul_star_pos := hpos
  lattice := L
  J := AlmostComplexStructure.ofComplexAlgHom f
  commute_J b := by simpa using hcomm b Complex.I
  compatible := by
    let J := AlmostComplexStructure.ofComplexAlgHom f
    have hj (v : ℝ ⊗[ℚ] V) : f Complex.I v = J v := by
      simp [J]
    refine (L.realForm.compatible_iff J).mpr ⟨(L.realForm.invariant_iff J).mpr ?_, ?_⟩
    · intro x y
      simpa only [Complex.star_def, Complex.conj_I, map_neg, LinearMap.neg_apply, hj,
        J.apply_apply, neg_neg] using hadj Complex.I x (J y)
    · intro x hx
      rw [← hj]
      exact hpositive x hx

@[simp]
theorem ofH_lattice (hpos : ∀ b : B, b ≠ 0 →
    0 < Algebra.semisimpleReducedTrace ℚ B (b * star b))
    (L : SymplecticOLattice O V) (f : ℂ →ₐ[ℝ] Module.End ℝ (ℝ ⊗[ℚ] V))
    (hcomm : ∀ b z, Commute (f z) (baseChangeToModuleEnd ℚ ℝ B V b))
    (hadj : ∀ z x y, L.realForm (f z x) y = L.realForm x (f (star z) y))
    (hpositive : ∀ x, x ≠ 0 → 0 < L.realForm x (f Complex.I x)) :
    (ofH hpos L f hcomm hadj hpositive).lattice = L := (rfl)

/-- The complex structure of the reconstructed datum is the action of `i`. -/
@[simp]
theorem ofH_J_toLinearMap (hpos : ∀ b : B, b ≠ 0 →
    0 < Algebra.semisimpleReducedTrace ℚ B (b * star b))
    (L : SymplecticOLattice O V) (f : ℂ →ₐ[ℝ] Module.End ℝ (ℝ ⊗[ℚ] V))
    (hcomm : ∀ b z, Commute (f z) (baseChangeToModuleEnd ℚ ℝ B V b))
    (hadj : ∀ z x y, L.realForm (f z x) y = L.realForm x (f (star z) y))
    (hpositive : ∀ x, x ≠ 0 → 0 < L.realForm x (f Complex.I x)) :
    (ofH hpos L f hcomm hadj hpositive).J.toLinearMap = f Complex.I :=
  AlmostComplexStructure.ofComplexAlgHom_toLinearMap f

/-- The complex action of the datum constructed from `f` is `f` itself. -/
@[simp]
theorem ofH_h (hpos : ∀ b : B, b ≠ 0 →
    0 < Algebra.semisimpleReducedTrace ℚ B (b * star b))
    (L : SymplecticOLattice O V) (f : ℂ →ₐ[ℝ] Module.End ℝ (ℝ ⊗[ℚ] V))
    (hcomm : ∀ b z, Commute (f z) (baseChangeToModuleEnd ℚ ℝ B V b))
    (hadj : ∀ z x y, L.realForm (f z x) y = L.realForm x (f (star z) y))
    (hpositive : ∀ x, x ≠ 0 → 0 < L.realForm x (f Complex.I x)) :
    (ofH hpos L f hcomm hadj hpositive).h = f :=
  AlmostComplexStructure.toComplexAlgHom_ofComplexAlgHom f

/-- Reconstructing the datum from its complex action recovers the original datum. -/
@[simp]
theorem ofH_h_self :
    ofH D.semisimpleReducedTrace_mul_star_pos D.lattice D.h (fun b z => D.h_commute z b)
      D.h_adjoint D.pos = D :=
  ext rfl (AlmostComplexStructure.ofComplexAlgHom_toComplexAlgHom D.J)

section OfRatComplexStructure

variable (hpos : ∀ b : B, b ≠ 0 → 0 < Algebra.semisimpleReducedTrace ℚ B (b * star b))
  (L : SymplecticOLattice O V) (J : V →ₗ[ℚ] V) (hJ : ∀ v, J (J v) = -v)
  (hcomm : ∀ (b : B) (v : V), J (b • v) = b • J v)
  (hinv : ∀ v w, L.pairing (J v) (J w) = L.pairing v w)
  (hpositive : ∀ v, v ≠ 0 → 0 < L.pairing v (J v))

/-- **The integral PEL datum of a rational complex structure.** For a positive involution of `B`,
a `ℚ`-linear `J : V → V` with `J² = -1`, commuting with `B`, preserving the pairing and with
`ψ(v, Jv) > 0` for `v ≠ 0`, extends to the realification as the complex structure of an integral
PEL datum. -/
def ofRatComplexStructure : IntegralPELDatum O V where
  semisimpleReducedTrace_mul_star_pos := hpos
  lattice := L
  J.toLinearMap := J.baseChange ℝ
  J.square_neg := by
    rw [← LinearMap.baseChange_comp, show J ∘ₗ J = -LinearMap.id from LinearMap.ext hJ,
      LinearMap.baseChange_neg, LinearMap.baseChange_id]
  commute_J b := by
    have h : Commute J (DistribSMul.toLinearMap ℚ V b) := LinearMap.ext (hcomm b)
    rw [baseChangeToModuleEnd_apply]
    exact h.map (Module.End.baseChangeHom ℚ ℝ V)
  compatible := by
    refine .of_tames ((SymplecticForm.invariant_iff _ _).mpr fun x y ↦ ?_) fun x hx ↦ ?_
    · have h := LinearMap.BilinForm.baseChange_compl₁₂ (A := ℝ) L.pairing J J
      rw [show L.pairing.compl₁₂ J J = L.pairing from LinearMap.ext₂ hinv] at h
      simpa only [SymplecticOLattice.realForm_toBilinForm, LinearMap.compl₁₂_apply] using
        (LinearMap.congr_fun₂ h x y).symm
    · have := Module.Finite.of_isFullLattice (A := ℚ) L.lattice
      have hQ : (LinearMap.BilinMap.toQuadraticMap (L.pairing.compl₁₂ LinearMap.id J)).PosDef :=
        fun v hv ↦ hpositive v hv
      simpa using (LinearMap.BilinForm.posDef_toQuadraticMap_baseChange_iff (K := ℝ) _).mpr hQ x hx

@[simp]
theorem ofRatComplexStructure_lattice :
    (ofRatComplexStructure hpos L J hJ hcomm hinv hpositive).lattice = L := (rfl)

/-- The complex structure of the datum of a rational complex structure is its real extension. -/
@[simp]
theorem ofRatComplexStructure_J_toLinearMap :
    (ofRatComplexStructure hpos L J hJ hcomm hinv hpositive).J.toLinearMap = J.baseChange ℝ :=
  (rfl)

end OfRatComplexStructure

/-- Restriction to a full star-suborder leaves the pairing and complex structure unchanged. -/
def ofSubOrder (hO : O' ≤ O) : IntegralPELDatum O' V where
  semisimpleReducedTrace_mul_star_pos := D.semisimpleReducedTrace_mul_star_pos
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
  semisimpleReducedTrace_mul_star_pos := hpos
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
  semisimpleReducedTrace_mul_star_pos b hb := by
    simpa [Algebra.trace_self_apply] using mul_self_pos.2 hb
  lattice := L.ofInt
  J := J
  commute_J b := by
    have hb : baseChangeToModuleEnd ℚ ℝ ℚ W b = algebraMap ℚ _ b := by
      exact RingHom.congr_fun
        (RingHom.ext_rat (baseChangeToModuleEnd ℚ ℝ ℚ W) (algebraMap ℚ _)) b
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
