/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Wall.Split
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Quadratic
public import TauCeti.LinearAlgebra.Matrix.Signature
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Milgram
import TauCeti.NumberTheory.IntegralLattice.Unimodular.Indefinite

/-!
# The signature isomorphism of the Wall group of symmetric forms

A Wall form over `ℤ` with `ε = 1` is an even unimodular form. Its signature is divisible by
eight, and the signature divided by eight is an isomorphism from the Wall group of forms to `ℤ`
under which `E₈` goes to one.

## Main definitions

* `TauCeti.WallQuadraticForm.signature`.
* `TauCeti.WallQuadraticForm.ofIntegralLattice`: the Wall form of an even unimodular lattice.
* `TauCeti.WallQuadraticForm.toLattice`: the even unimodular lattice of a Wall form.
* `TauCeti.wallFormGroupSignature`: `wallFormGroup 1 ≃+ ℤ`.

## References

* Alex Gu, *The Novikov conjecture for all groups*, `Novikov/WallSurgery/LGroup`,
  prior formalization of the signature in `EvenSignature.lean` for Wall’s hermitian forms.
  https://github.com/FireflySentinel/novikov-conjecture
  Commit `bd1337ba494a1344717df3de0954fbc0af984641`.

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition, Theorem 13A.1.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter II.
-/

public section

open Module Matrix
open scoped TensorProduct

namespace TauCeti
open IntegralLattice

namespace WallQuadraticForm
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The signature of a Wall form with `ε = 1`, computed over the rationals. -/
noncomputable def signature [Module.Free ℤ M] [Module.Finite ℤ M]
    (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) : ℤ :=
  Matrix.signature ((LinearMap.BilinForm.toMatrix (finBasis ℤ M) Q.pairing).map (Int.castRingHom ℚ))

/-- The signature may be computed in any finite basis. -/
theorem signature_eq_matrixSignature [Module.Free ℤ M] [Module.Finite ℤ M]
    (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) (b : Basis ι ℤ M) :
    Q.signature = Matrix.signature ((LinearMap.BilinForm.toMatrix b Q.pairing).map
      (Int.castRingHom ℚ)) := by
  rw [signature, ← algebraMap_int_eq, ← LinearMap.BilinForm.toMatrix_baseChange,
    ← LinearMap.BilinForm.toMatrix_baseChange, LinearMap.BilinForm.signature_toMatrix,
    LinearMap.BilinForm.signature_toMatrix]

/-- Isometric forms have the same signature. -/
theorem Equivalent.signature_eq [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N]
    [Module.Finite ℤ N]
    {Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M} {S : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) N}
    (h : Q.Equivalent S) : Q.signature = S.signature := by
  obtain ⟨e⟩ := h
  let b := finBasis ℤ M
  have hg : LinearMap.BilinForm.toMatrix (b.map e.toLinearEquiv) S.pairing =
      LinearMap.BilinForm.toMatrix b Q.pairing := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, Basis.map_apply, e.pairing_map]
  rw [Q.signature_eq_matrixSignature b, S.signature_eq_matrixSignature (b.map e.toLinearEquiv), hg]

/-- The signature of the negative of a form. -/
@[simp] theorem signature_neg [Module.Free ℤ M] [Module.Finite ℤ M]
    (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) :
    Q.neg.signature = -Q.signature := by
  rw [signature, signature, neg_pairing, map_neg, Matrix.map_neg _ (map_neg _),
    Matrix.signature_neg]

/-- The signature is additive on orthogonal sums. -/
@[simp] theorem signature_prod [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N]
    [Module.Finite ℤ N]
    (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) (S : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) N) :
    (Q.prod S).signature = Q.signature + S.signature := by
  let b := finBasis ℤ M
  let c := finBasis ℤ N
  have hg : LinearMap.BilinForm.toMatrix (b.prod c) (Q.prod S).pairing =
      fromBlocks (LinearMap.BilinForm.toMatrix b Q.pairing) 0 0
        (LinearMap.BilinForm.toMatrix c S.pairing) := by
    ext (i | i) (j | j) <;> simp [LinearMap.BilinForm.toMatrix_apply]
  rw [(Q.prod S).signature_eq_matrixSignature (b.prod c), hg, fromBlocks_map,
    Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
    Matrix.signature_fromBlocks_zero, Q.signature_eq_matrixSignature b,
    S.signature_eq_matrixSignature c]

/-- Hyperbolic forms have signature zero. -/
@[simp] theorem signature_hyperbolic [Module.Free ℤ M] [Module.Finite ℤ M]
    (hε : ((1 : ℤˣ) : ℤ) ^ 2 = 1) : (hyperbolic ℤ M hε).signature = 0 := by
  have h : (hyperbolic ℤ M hε).neg.signature = (hyperbolic ℤ M hε).signature :=
    Equivalent.signature_eq ⟨IsometryEquiv.hyperbolicNeg hε⟩
  rw [signature_neg] at h
  omega

/-- The signature is a stable isometry invariant. -/
theorem StablyEquivalent.signature_eq [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N]
    [Module.Finite ℤ N]
    {Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M} {S : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) N}
    (h : StablyEquivalent (ε := 1) Q S) : Q.signature = S.signature := by
  obtain ⟨a, b, h⟩ := h
  have h' := h.signature_eq
  rwa [signature_prod, signature_prod, signature_hyperbolic, signature_hyperbolic,
    add_zero, add_zero] at h'

section Lattice
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The Wall form of an even unimodular lattice, with refinement half the norm. -/
noncomputable def ofIntegralLattice (L : IntegralLattice V) (hE : L.IsEven)
    (hU : L.IsUnimodular) : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) L where
  pairing := L.integralForm
  refinement :=
    (Ideal.Quotient.mkₐ ℤ (Ideal.span {1 - ((1 : ℤˣ) : ℤ)})).toLinearMap.compQuadraticMap
      (L.quadraticForm hE)
  pairing_swap x y := by rw [Units.val_one, one_mul, L.isSymm_integralForm.eq]
  bijective_pairing :=
    have : L.IsNondegenerate := ⟨hU.nondegenerate⟩
    L.isUnimodular_iff_integralForm_bijective.1 hU
  polar_refinement x y := by
    have h := polar_quadraticForm L hE x y
    simp only [QuadraticMap.polar] at h ⊢
    simp [← h]
  pairing_self x a ha := by
    rw [LinearMap.compQuadraticMap_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk] at ha
    have h : a - L.quadraticForm hE x = 0 := by
      have h := Ideal.Quotient.eq.1 ha
      rwa [Units.val_one, sub_self, Ideal.span_singleton_zero, Ideal.mem_bot] at h
    have h2 : L.integralForm x x = 2 * L.quadraticForm hE x := by
      rw [← polar_quadraticForm L hE, QuadraticMap.polar_self, two_nsmul, two_mul]
    rw [h2, sub_eq_zero.1 h, Units.val_one, one_add_one_eq_two]

/-- The pairing of the Wall form of a lattice. -/
@[simp]
theorem ofIntegralLattice_pairing (L : IntegralLattice V) (hE : L.IsEven) (hU : L.IsUnimodular) :
    (ofIntegralLattice L hE hU).pairing = L.integralForm := (rfl)

/-- The refinement of the Wall form of a lattice. -/
-- Not `@[simp]`: `simp` rewrites `((1 : ℤˣ) : ℤ)` inside the type of the left-hand side.
theorem ofIntegralLattice_refinement (L : IntegralLattice V) (hE : L.IsEven)
    (hU : L.IsUnimodular) (x : L) :
    (ofIntegralLattice L hE hU).refinement x =
      Ideal.Quotient.mk (Ideal.span {1 - ((1 : ℤˣ) : ℤ)}) (L.quadraticForm hE x) := (rfl)

/-- The signature of the Wall form of a lattice is the signature of the lattice. -/
@[simp] theorem signature_ofIntegralLattice (L : IntegralLattice V) (hE : L.IsEven)
    (hU : L.IsUnimodular) :
    (ofIntegralLattice L hE hU).signature = (L.sigPos : ℤ) - L.sigNeg := by
  set b := Module.Free.chooseBasis ℤ L
  set c := L.rationalBasis
  have hG : (LinearMap.BilinForm.toMatrix b (ofIntegralLattice L hE hU).pairing).map
      (Int.castRingHom ℚ) = LinearMap.BilinForm.toMatrix c L.form := by
    ext i j
    simp only [Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply, ofIntegralLattice_pairing,
      c, b, rationalBasis_apply, eq_intCast, integralForm_cast]
  rw [(ofIntegralLattice L hE hU).signature_eq_matrixSignature b, hG,
    LinearMap.BilinForm.signature_toMatrix, IntegralLattice.sigPos, IntegralLattice.sigNeg]

end Lattice

section ToLattice
variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The lattice of a Wall form with `ε = 1`: its pairing, rationalized. -/
noncomputable abbrev toLattice (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) :
    IntegralLattice (ℚ ⊗[ℤ] M) :=
  ofIntegralForm Q.pairing (Q.isSymm_pairing Units.val_one)

/-- The rational form of the lattice of a Wall form is its rationalized pairing. -/
theorem toLattice_form (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) :
    (toLattice Q).form = Q.pairing.baseChange ℚ :=
  ofIntegralForm_form _ _

private theorem integralForm_toLattice (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) (x y : M) :
    (toLattice Q).integralForm
        (ofIntegralForm.carrierEquiv Q.pairing (Q.isSymm_pairing Units.val_one) x)
      (ofIntegralForm.carrierEquiv Q.pairing (Q.isSymm_pairing Units.val_one) y) = Q.pairing x y :=
  ofIntegralForm.integralForm_carrierEquiv _ _ x y

/-- The lattice of a Wall form with `ε = 1` is even. -/
theorem isEven_toLattice (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) : (toLattice Q).IsEven := by
  refine (isEven_iff_of_integralForm_equiv _ Q.pairing
    (ofIntegralForm.carrierEquiv Q.pairing (Q.isSymm_pairing Units.val_one))
    fun x ↦ integralForm_toLattice Q x x).2 fun x ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Q.refinement x)
  rw [Q.pairing_self _ _ ha]
  exact ⟨a, by rw [Units.val_one]; ring⟩

/-- The lattice of a Wall form with `ε = 1` is unimodular. -/
theorem isUnimodular_toLattice (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) :
    (toLattice Q).IsUnimodular := by
  have hg : (toLattice Q).gramMatrix ((finBasis ℤ M).map
      (ofIntegralForm.carrierEquiv Q.pairing (Q.isSymm_pairing Units.val_one))) =
      LinearMap.BilinForm.toMatrix (finBasis ℤ M) Q.pairing := by
    ext i j
    rw [gramMatrix_apply, Basis.map_apply, Basis.map_apply, integralForm_toLattice,
      LinearMap.BilinForm.toMatrix_apply]
  rw [(toLattice Q).isUnimodular_iff_isUnit_gramDet
    ((finBasis ℤ M).map (ofIntegralForm.carrierEquiv Q.pairing (Q.isSymm_pairing Units.val_one))),
    gramDet_def, hg]
  exact Q.isUnit_det_toMatrix_pairing _

/-- The signature of a Wall form is the difference of the positive and negative indices of its
lattice. -/
theorem signature_eq_sigPos_sub_sigNeg_toLattice (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) :
    Q.signature = ((toLattice Q).sigPos : ℤ) - (toLattice Q).sigNeg := by
  rw [signature, ← algebraMap_int_eq, ← LinearMap.BilinForm.toMatrix_baseChange,
    LinearMap.BilinForm.signature_toMatrix, IntegralLattice.sigPos, IntegralLattice.sigNeg,
    toLattice_form]

/-- The canonical isometry from a Wall form with `ε = 1` to the Wall form of its lattice. -/
noncomputable def isometryEquivToLattice (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) :
    Q.IsometryEquiv (ofIntegralLattice Q.toLattice Q.isEven_toLattice
      Q.isUnimodular_toLattice) where
  toLinearEquiv := ofIntegralForm.carrierEquiv Q.pairing (Q.isSymm_pairing Units.val_one)
  pairing_map x y := by rw [ofIntegralLattice_pairing]; exact integralForm_toLattice Q x y
  refinement_map x := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Q.refinement x)
    have h := integralForm_toLattice Q x x
    rw [Q.pairing_self _ _ ha, ← polar_quadraticForm _ Q.isEven_toLattice,
      QuadraticMap.polar_self, two_nsmul] at h
    simp only [Units.val_one] at h
    rw [ofIntegralLattice_refinement, ← ha]
    congr 1
    linarith

/-- The isometry to the lattice sends `x` to `1 ⊗ x`. -/
@[simp] theorem coe_isometryEquivToLattice_apply (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M)
    (x : M) : ((isometryEquivToLattice Q).toLinearEquiv x : ℚ ⊗[ℤ] M) = 1 ⊗ₜ x :=
  ofIntegralForm.coe_carrierEquiv_apply _ _ x

/-- The signature of a symmetric Wall form on a finite free module is divisible by eight. -/
theorem eight_dvd_signature (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) : (8 : ℤ) ∣ Q.signature := by
  rw [signature_eq_sigPos_sub_sigNeg_toLattice]
  exact Q.toLattice.eight_dvd_sigPos_sub_sigNeg_of_isUnimodular Q.isEven_toLattice
    Q.isUnimodular_toLattice

/-- A form with `ε = 1` of positive rank and signature zero has a vector on which the refinement
vanishes and which pairs to one with some vector. -/
private theorem exists_isotropic_of_signature_eq_zero (hn : 0 < finrank ℤ M)
    (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) (hQ : Q.signature = 0) :
    ∃ x y, Q.pairing x y = 1 ∧ Q.refinement x = 0 := by
  let e : M ≃ₗ[ℤ] toLattice Q :=
    ofIntegralForm.carrierEquiv Q.pairing (Q.isSymm_pairing Units.val_one)
  have hsig : (toLattice Q).sigPos = (toLattice Q).sigNeg := by
    rw [signature_eq_sigPos_sub_sigNeg_toLattice] at hQ
    omega
  have hrank : 0 < finrank ℤ (toLattice Q) := by rw [← e.finrank_eq]; exact hn
  have hsum := (toLattice Q).signature_sum_eq_finrank
  rw [Q.isUnimodular_toLattice.sigNull_eq_zero, ← (toLattice Q).finrank_carrier] at hsum
  have h := Q.isUnimodular_toLattice.not_anisotropic_norm
    ((toLattice Q).isIndefinite_iff_sigPos_pos_and_sigNeg_pos.mpr ⟨by omega, by omega⟩)
  obtain ⟨v, hv, h0⟩ := (toLattice Q).exists_isPrimitive_integralNorm_eq_zero h
  obtain ⟨w, rfl⟩ := e.surjective v
  have hw := IsPrimitive.of_map (g := e.toLinearMap) (v := w) hv
  obtain ⟨y, hy⟩ := Q.exists_pairing_eq_one (x := w)
    (Module.isUnimodular_iff.mpr (isPrimitive_def.mp hw))
  have hww : Q.pairing w w = 0 := by
    rw [← integralForm_toLattice, ← integralNorm_apply]
    exact h0
  refine ⟨w, y, hy, ?_⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Q.refinement w)
  have h := Q.pairing_self w a ha
  rw [hww, Units.val_one] at h
  rw [← ha, show a = 0 by omega, map_zero]

end ToLattice

end WallQuadraticForm

open WallQuadraticForm
variable {M : Type*} [AddCommGroup M]

/-- The signature divided by eight, on the Wall group of forms. -/
private noncomputable def signatureDivEight : wallFormGroup 1 →+ ℤ :=
  wallFormGroup.lift (fun _ Q ↦ Q.signature / 8)
    (fun _ _ Q S T h ↦ by
      rw [← h.signature_eq, signature_prod, Int.add_ediv_of_dvd_left (eight_dvd_signature Q)])
    (fun _ a H h ↦ by rw [h.signature_eq, signature_hyperbolic, Int.zero_ediv])

private theorem signatureDivEight_wallClass [Module.Free ℤ M] [Module.Finite ℤ M]
    (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) :
    signatureDivEight (wallClass (ε := 1) Q) = Q.signature / 8 := by
  have h := CoordinateWallForm.equivalent_ofForm Q
  rw [signatureDivEight, wallFormGroup.lift_wallClass_of_equivalent _ _ _ h, ← h.signature_eq]

private theorem injective_signatureDivEight : Function.Injective signatureDivEight := by
  refine wallFormGroup.injective_of_exists_isotropic _ fun n Q hn h ↦
    exists_isotropic_of_signature_eq_zero (by rwa [finrank_fin_fun]) Q ?_
  rw [signatureDivEight_wallClass] at h
  have h8 := eight_dvd_signature Q
  omega

private theorem signatureDivEight_typeE₈ : signatureDivEight (wallClass (ε := 1)
    (ofIntegralLattice typeE₈RootLattice isEven_typeE₈RootLattice
      isUnimodular_typeE₈RootLattice)) = 1 := by
  set Q := ofIntegralLattice typeE₈RootLattice isEven_typeE₈RootLattice
    isUnimodular_typeE₈RootLattice
  have hQ : Q.signature = 8 := by
    have h := isPosDef_typeE₈RootLattice.signature_eq
    simp only [IntegralLattice.signature, Prod.mk.injEq] at h
    have hr : Module.finrank ℤ typeE₈RootLattice = 8 := by
      rw [typeE₈RootLattice.finrank_carrier, finrank_fin_fun]
    rw [signature_ofIntegralLattice, h.1, h.2.2, hr]
    norm_num
  rw [signatureDivEight_wallClass, hQ]
  norm_num

/-- **The Wall group of symmetric forms over `ℤ`**: the signature divided by eight is an
isomorphism `wallFormGroup 1 ≃+ ℤ`. -/
noncomputable def wallFormGroupSignature : wallFormGroup 1 ≃+ ℤ :=
  AddEquiv.ofBijective signatureDivEight ⟨injective_signatureDivEight, fun t ↦
    ⟨t • wallClass (ε := 1) (ofIntegralLattice typeE₈RootLattice isEven_typeE₈RootLattice
      isUnimodular_typeE₈RootLattice), by
      rw [map_zsmul, signatureDivEight_typeE₈, smul_eq_mul, mul_one]⟩⟩

/-- The Wall invariant of a symmetric form is its signature divided by eight. -/
@[simp] theorem wallFormGroupSignature_wallClass [Module.Free ℤ M] [Module.Finite ℤ M]
    (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) :
    wallFormGroupSignature (wallClass Q) = Q.signature / 8 :=
  signatureDivEight_wallClass Q

/-- Eight times the value of the isomorphism on the class of a form is its signature. -/
theorem eight_mul_wallFormGroupSignature [Module.Free ℤ M] [Module.Finite ℤ M]
    (Q : WallQuadraticForm ℤ ((1 : ℤˣ) : ℤ) M) :
    8 * wallFormGroupSignature (wallClass Q) = Q.signature := by
  rw [wallFormGroupSignature_wallClass]
  exact Int.mul_ediv_cancel' (eight_dvd_signature Q)

/-- The class of `E₈` goes to one. -/
theorem wallFormGroupSignature_typeE₈ : wallFormGroupSignature (wallClass (ε := 1)
    (ofIntegralLattice typeE₈RootLattice isEven_typeE₈RootLattice
      isUnimodular_typeE₈RootLattice)) = 1 := signatureDivEight_typeE₈

end TauCeti
