/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.WittGroup.Signature
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Milgram
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.NumberTheory.IntegralLattice.Unimodular.Indefinite

/-!
# The symmetric Witt group of the integers

A nonsingular symmetric form over `ℤ` is the same as a unimodular lattice. This file computes the
Witt groups of such forms:

* the signature is an isomorphism from the symmetric Witt group of `ℤ` to `ℤ`, and the form `⟨1⟩` is
  a generator;
* the signature of an even form is divisible by eight, and the signature divided by eight is an
  isomorphism from the Witt group of even forms over `ℤ` to `ℤ`. The `E₈` lattice is a generator.

So the homomorphism from the Witt group of even forms to the symmetric Witt group is the
multiplication by eight on `ℤ`.

The essential point is that a form `b` of signature zero is metabolic. The form `b ⊕ ⟨1⟩ ⊕ ⟨-1⟩` is
odd and indefinite, so it is determined up to isometry by its rank and its signature, and therefore
is isometric to `c ⊕ (-c)` for a sum `c` of copies of `⟨1⟩`. Hence it is metabolic, and the
metabolic summand `⟨1⟩ ⊕ ⟨-1⟩` can be cancelled. The divisibility by eight is a consequence of
Milgram's formula.

## Main definitions

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.ofIntegralLattice`: the nonsingular
  symmetric form over `ℤ` given by a unimodular lattice.
* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.typeE₈`: the form of the `E₈` lattice.
* `TauCeti.ModuleWithInvolution.SymmetricWittGroup.signatureEquiv`: the signature as an isomorphism
  from the symmetric Witt group of `ℤ` to `ℤ`.
* `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup.signatureDivEightEquiv`: the signature
  divided by eight as an isomorphism from the Witt group of even forms over `ℤ` to `ℤ`.

## Main results

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.exists_isIsometric_ofIntegralLattice`:
  every nonsingular symmetric form over `ℤ` is given by a unimodular lattice.
* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.isIsometric_iff_of_not_isEven`: odd
  indefinite forms over `ℤ` are classified by rank and signature.
* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.isMetabolic_iff_signature_eq_zero`: a form
  over `ℤ` is metabolic if and only if its signature is zero.
* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.IsEven.eight_dvd_signature`: the signature
  of an even form over `ℤ` is divisible by eight.
* `TauCeti.ModuleWithInvolution.EvenSymmetricWittGroup.eight_mul_signatureDivEightEquiv`: the
  comparison of the two isomorphisms.

## References

* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapters II and IV.
* J.-P. Serre, *A Course in Arithmetic*, Chapter V.
-/

public section

noncomputable section

namespace TauCeti.ModuleWithInvolution

namespace NonsingularSymmetricForm

/-! ### Forms over the integers and unimodular lattices -/

section OfIntegralLattice

variable {V : Type} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V) (hL : L.IsUnimodular)

/-- The nonsingular symmetric form over `ℤ` given by a unimodular lattice. -/
-- The body is exposed for the same reason as that of `ofBilin`.
@[expose, implicit_reducible] def ofIntegralLattice : (trivial ℤ ℤ).NonsingularSymmetricForm :=
  have := hL.isPerfPair_integralForm
  ofBilin L.integralForm L.isSymm_integralForm

/-- The bilinear form of the form of a unimodular lattice is the integral form of the lattice. -/
@[simp]
theorem toBilin_ofIntegralLattice :
    (ofIntegralLattice L hL).toBilin LinearMap.id = L.integralForm :=
  have := hL.isPerfPair_integralForm
  toBilin_ofBilin _ L.isSymm_integralForm

/-- The underlying module of the form of a unimodular lattice is the lattice. -/
@[simp]
theorem ofIntegralLattice_carrier : (ofIntegralLattice L hL).carrier = .of ℤ L :=
  rfl

/-- The values of the form of a unimodular lattice. -/
theorem ofIntegralLattice_form_apply (x y : L) :
    (ofIntegralLattice L hL).form x y = L.integralForm x y :=
  have := hL.isPerfPair_integralForm
  ofBilin_form_apply _ L.isSymm_integralForm x y

/-- The form of a unimodular lattice is even if and only if the lattice is. -/
@[simp]
theorem isEven_ofIntegralLattice_iff : (ofIntegralLattice L hL).IsEven ↔ L.IsEven := by
  rw [isEven_trivial_iff, IntegralLattice.isEven_iff_of_integralForm_equiv L L.integralForm
    (.refl ℤ _) fun _ ↦ rfl]
  exact forall_congr' fun x ↦ by rw [ofIntegralLattice_form_apply]

/-- The signature of the form of a unimodular lattice is the signature of the lattice. -/
@[simp]
theorem signature_ofIntegralLattice :
    (ofIntegralLattice L hL).signature ℚ = L.sigPos - L.sigNeg := by
  have e := LinearMap.BilinForm.Equivalent.toQuadraticMap ⟨L.rationalizationIsometry⟩
  rw [signature_def, toBilin_ofIntegralLattice, e.sigPos_eq, e.sigNeg_eq]

/-- The rank of the form of a unimodular lattice is the sum of the indices of inertia of the
lattice. -/
theorem finrank_ofIntegralLattice : Module.finrank ℤ (ofIntegralLattice L hL).carrier =
    L.sigPos + L.sigNeg := by
  have h := L.signature_sum_eq_finrank
  rw [(L.sigNull_eq_zero_iff_nondegenerate).2 hL.nondegenerate, add_zero, ← L.finrank_carrier] at h
  exact h.symm

variable {L} in
/-- The forms of two unimodular lattices are isometric if and only if the lattices are. -/
theorem isIsometric_ofIntegralLattice_iff {W : Type} [AddCommGroup W] [Module ℚ W]
    {M : IntegralLattice W} (hM : M.IsUnimodular) :
    IsIsometric (ofIntegralLattice L hL) (ofIntegralLattice M hM) ↔
      Nonempty (IntegralLattice.Isometry L M) := by
  rw [isIsometric_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨.ofCarrierEquiv g fun x y ↦ ?_⟩, fun ⟨e⟩ ↦ ⟨e.carrierEquiv, fun x y ↦ ?_⟩⟩
  · simpa only [ofIntegralLattice_form_apply] using hg x y
  · rw [ofIntegralLattice_form_apply, ofIntegralLattice_form_apply, e.carrierEquiv_map_integralForm]

/-- Every nonsingular symmetric form over `ℤ` is isometric to the form of a unimodular lattice. -/
theorem exists_isIsometric_ofIntegralLattice (X : (trivial ℤ ℤ).NonsingularSymmetricForm) :
    ∃ (n : ℕ) (L : IntegralLattice (Fin n → ℚ)) (hL : L.IsUnimodular),
      IsIsometric X (ofIntegralLattice L hL) := by
  let b := Module.finBasis ℤ X.carrier
  let B : LinearMap.BilinForm ℤ X.carrier := X.toBilin LinearMap.id
  have hG : (B.toMatrix b).IsSymm := (B.isSymm_toMatrix_iff_isSymm b).2 (X.isSymm_toBilin _)
  let L := IntegralLattice.ofGramMatrix (Pi.basisFun ℚ _) (B.toMatrix b) hG
  have hL : L.IsUnimodular := by
    rw [IntegralLattice.isUnimodular_iff_isUnit_determinant,
      IntegralLattice.determinant_ofGramMatrix]
    exact b.isUnit_det_of_isPerfPair b B inferInstance
  let g := b.equiv
    (IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ _) (B.toMatrix b) hG) (.refl _)
  have hg : L.integralForm.comp g.toLinearMap g.toLinearMap = B :=
    LinearMap.BilinForm.ext_basis b fun i j ↦ by simp [g, L]
  refine ⟨_, L, hL, isIsometric_iff.2 ⟨g, fun x y ↦ ?_⟩⟩
  rw [ofIntegralLattice_form_apply]
  exact (LinearMap.congr_fun₂ hg x y).trans (X.toBilin_apply _ x y)

/-- The form of the `E₈` lattice. -/
def typeE₈ : (trivial ℤ ℤ).NonsingularSymmetricForm :=
  ofIntegralLattice _ IntegralLattice.isUnimodular_typeE₈RootLattice

/-- The definition of the form of the `E₈` lattice. -/
theorem typeE₈_def : typeE₈ =
    ofIntegralLattice _ IntegralLattice.isUnimodular_typeE₈RootLattice :=
  (rfl)

/-- The form of the `E₈` lattice is even. -/
@[simp]
theorem isEven_typeE₈ : typeE₈.IsEven :=
  (isEven_ofIntegralLattice_iff ..).2 IntegralLattice.isEven_typeE₈RootLattice

/-- The form of the `E₈` lattice has signature eight. -/
@[simp]
theorem signature_typeE₈ : typeE₈.signature ℚ = 8 := by
  have h := IntegralLattice.isPosDef_typeE₈RootLattice.signature_eq
  simp only [IntegralLattice.signature, Prod.mk.injEq] at h
  rw [typeE₈_def, signature_ofIntegralLattice, h.1, h.2.2, IntegralLattice.finrank_carrier]
  simp

end OfIntegralLattice

/-! ### Forms of signature zero -/

variable {X Y : (trivial ℤ ℤ).NonsingularSymmetricForm}

/-- **Odd indefinite forms over `ℤ`** are isometric if and only if they have the same rank and the
same signature. -/
theorem isIsometric_iff_of_not_isEven (hX : ¬X.IsEven) (hY : ¬Y.IsEven)
    (h : |X.signature ℚ| < Module.finrank ℤ X.carrier) :
    IsIsometric X Y ↔ Module.finrank ℤ X.carrier = Module.finrank ℤ Y.carrier ∧
      X.signature ℚ = Y.signature ℚ := by
  refine ⟨fun h ↦ ⟨?_, h.signature_eq ℚ⟩, fun ⟨hr, hs⟩ ↦ ?_⟩
  · obtain ⟨g, -⟩ := isIsometric_iff.1 h
    exact g.finrank_eq
  · obtain ⟨m, L, hL, hXL⟩ := exists_isIsometric_ofIntegralLattice X
    obtain ⟨n, M, hM, hYM⟩ := exists_isIsometric_ofIntegralLattice Y
    obtain ⟨g, -⟩ := isIsometric_iff.1 hXL
    obtain ⟨g', -⟩ := isIsometric_iff.1 hYM
    rw [hXL.signature_eq ℚ, signature_ofIntegralLattice] at h hs
    rw [hYM.signature_eq ℚ, signature_ofIntegralLattice] at hs
    rw [g.finrank_eq, finrank_ofIntegralLattice] at h hr
    rw [g'.finrank_eq, finrank_ofIntegralLattice] at hr
    rw [abs_lt] at h
    rw [hXL.isEven_iff, isEven_ofIntegralLattice_iff] at hX
    rw [hYM.isEven_iff, isEven_ofIntegralLattice_iff] at hY
    have hL' := L.sigNull_eq_zero_iff_nondegenerate.2 hL.nondegenerate
    have hM' := M.sigNull_eq_zero_iff_nondegenerate.2 hM.nondegenerate
    refine hXL.trans (.trans ((isIsometric_ofIntegralLattice_iff hL hM).2 ?_) hYM.symm)
    refine IntegralLattice.nonempty_isometry_of_isUnimodular_of_not_isEven_of_isIndefinite hL hM hX
      hY (L.isIndefinite_iff_sigPos_pos_and_sigNeg_pos.2 ⟨by omega, by omega⟩) ?_
    simp only [IntegralLattice.signature, Prod.mk.injEq]
    omega

/-- **A form over `ℤ` is metabolic if and only if its signature is zero.** -/
theorem isMetabolic_iff_signature_eq_zero : IsMetabolic X ↔ X.signature ℚ = 0 := by
  refine ⟨fun h ↦ h.signature_eq_zero ℚ, fun h ↦ ?_⟩
  have hU : IsMetabolic ((unit ℤ).orthogonalSum (-unit ℤ)) := isMetabolic_orthogonalSum_neg_self _
  rw [← isMetabolic_orthogonalSum_iff_left hU]
  -- The sum is isometric to `c ⊕ (-c)`, where `c` is the sum of `p + 1` copies of `⟨1⟩` and `2 * p`
  -- is the rank of the given form.
  obtain ⟨n, L, hL, hXL⟩ := exists_isIsometric_ofIntegralLattice X
  obtain ⟨g, -⟩ := isIsometric_iff.1 hXL
  have hr := g.finrank_eq
  rw [finrank_ofIntegralLattice] at hr
  have hs := h
  rw [hXL.signature_eq ℚ, signature_ofIntegralLattice] at hs
  let C := ofIntegralLattice _ (IntegralLattice.isUnimodular_unitLattice (Fin (L.sigPos + 1)))
  have hC : Module.finrank ℤ C.carrier = L.sigPos + 1 := by
    rw [finrank_ofIntegralLattice, IntegralLattice.sigPos_unitLattice,
      IntegralLattice.sigNeg_unitLattice, Fintype.card_fin]
  have hC' : Module.finrank ℤ (C.orthogonalSum (-C)).carrier = 2 * L.sigPos + 2 := by
    rw [orthogonalSum_carrier, neg_carrier]
    exact Module.finrank_prod.trans (by omega)
  have hX' : Module.finrank ℤ (X.orthogonalSum ((unit ℤ).orthogonalSum (-unit ℤ))).carrier =
      2 * L.sigPos + 2 := by
    rw [orthogonalSum_carrier, orthogonalSum_carrier, neg_carrier, unit_carrier]
    refine Module.finrank_prod.trans ?_
    rw [hr, Module.finrank_prod, Module.finrank_self]
    omega
  refine (isMetabolic_orthogonalSum_neg_self C).of_isIsometric
    ((isIsometric_iff_of_not_isEven ?_ ?_ ?_).2 ⟨hC'.trans hX'.symm, by simp [h]⟩)
  · simp [C]
  · simp
  · rw [hC']
    simp
    omega

/-- **The signature of an even form over `ℤ` is divisible by eight.** -/
theorem IsEven.eight_dvd_signature (hX : X.IsEven) : 8 ∣ X.signature ℚ := by
  obtain ⟨n, L, hL, h⟩ := exists_isIsometric_ofIntegralLattice X
  rw [h.isEven_iff, isEven_ofIntegralLattice_iff] at hX
  rw [h.signature_eq ℚ, signature_ofIntegralLattice]
  exact L.eight_dvd_sigPos_sub_sigNeg_of_isUnimodular hX hL

end NonsingularSymmetricForm

open NonsingularSymmetricForm

namespace SymmetricWittGroup

/-- **The symmetric Witt group of `ℤ` is `ℤ`**, by the signature. -/
def signatureEquiv : (trivial ℤ ℤ).SymmetricWittGroup ≃+ ℤ :=
  .ofBijective (signature ℤ ℚ) ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ by
    obtain ⟨X, rfl⟩ := mk_surjective x
    rw [signature_mk, ← isMetabolic_iff_signature_eq_zero] at hx
    exact mk_eq_zero_of_isMetabolic hx, signature_surjective ℤ ℚ⟩

/-- The isomorphism `signatureEquiv` is the signature homomorphism. -/
@[simp]
theorem coe_signatureEquiv :
    (signatureEquiv : (trivial ℤ ℤ).SymmetricWittGroup →+ ℤ) = signature ℤ ℚ :=
  (rfl)

/-- The isomorphism `signatureEquiv` sends the class of a form to its signature. -/
@[simp]
theorem signatureEquiv_mk (X : (trivial ℤ ℤ).NonsingularSymmetricForm) :
    signatureEquiv (mk X) = X.signature ℚ := by
  rw [← AddMonoidHom.coe_ofClass signatureEquiv, coe_signatureEquiv, signature_mk]

/-- The inverse of `signatureEquiv` sends `n` to `n` times the class of `⟨1⟩`. -/
@[simp]
theorem signatureEquiv_symm_apply (n : ℤ) : signatureEquiv.symm n = n • mk (unit ℤ) := by
  rw [AddEquiv.symm_apply_eq, map_zsmul, signatureEquiv_mk, signature_unit, smul_eq_mul, mul_one]

end SymmetricWittGroup

namespace EvenSymmetricWittGroup

/-- The signature divided by eight, on the Witt group of even forms over `ℤ`. -/
private def signatureDivEight : (trivial ℤ ℤ).EvenSymmetricWittGroup →+ ℤ :=
  lift (fun X _ ↦ X.signature ℚ / 8)
    (fun X Y hX _ ↦ by
      rw [signature_orthogonalSum, Int.add_ediv_of_dvd_left hX.eight_dvd_signature])
    fun _ _ h ↦ by rw [h.signature_eq_zero ℚ, Int.zero_ediv]

private theorem signatureDivEight_mk {X : (trivial ℤ ℤ).NonsingularSymmetricForm}
    (hX : X.IsEven) : signatureDivEight (mk X hX) = X.signature ℚ / 8 :=
  lift_mk ..

private theorem signatureDivEight_bijective : Function.Bijective signatureDivEight := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun n ↦ ⟨n • mk typeE₈ isEven_typeE₈, ?_⟩⟩
  · induction x with | mk X hX =>
    rw [signatureDivEight_mk] at hx
    exact mk_eq_zero_of_isMetabolic hX <| isMetabolic_iff_signature_eq_zero.2 <|
      Int.eq_zero_of_ediv_eq_zero hX.eight_dvd_signature hx
  · simp [signatureDivEight_mk]

/-- **The Witt group of even forms over `ℤ` is `ℤ`**, by the signature divided by eight. -/
def signatureDivEightEquiv : (trivial ℤ ℤ).EvenSymmetricWittGroup ≃+ ℤ :=
  .ofBijective signatureDivEight signatureDivEight_bijective

/-- The isomorphism `signatureDivEightEquiv` sends the class of an even form to its signature
divided by eight. -/
@[simp]
theorem signatureDivEightEquiv_mk {X : (trivial ℤ ℤ).NonsingularSymmetricForm} (hX : X.IsEven) :
    signatureDivEightEquiv (mk X hX) = X.signature ℚ / 8 :=
  signatureDivEight_mk hX

/-- The inverse of `signatureDivEightEquiv` sends `n` to `n` times the class of the form of the `E₈`
lattice. -/
@[simp]
theorem signatureDivEightEquiv_symm_apply (n : ℤ) :
    signatureDivEightEquiv.symm n = n • mk typeE₈ isEven_typeE₈ := by
  rw [AddEquiv.symm_apply_eq, map_zsmul, signatureDivEightEquiv_mk, signature_typeE₈]
  simp

/-- The signature of a class of even forms is eight times its image under
`signatureDivEightEquiv`. Therefore the homomorphism from the Witt group of even forms over `ℤ` to
the symmetric Witt group is the multiplication by eight on `ℤ`. -/
theorem eight_mul_signatureDivEightEquiv (x : (trivial ℤ ℤ).EvenSymmetricWittGroup) :
    8 * signatureDivEightEquiv x =
      SymmetricWittGroup.signatureEquiv (toSymmetricWittGroup (trivial ℤ ℤ) x) := by
  induction x with | mk X hX =>
  rw [signatureDivEightEquiv_mk, toSymmetricWittGroup_mk, SymmetricWittGroup.signatureEquiv_mk,
    Int.mul_ediv_cancel' hX.eight_dvd_signature]

end EvenSymmetricWittGroup

end TauCeti.ModuleWithInvolution
