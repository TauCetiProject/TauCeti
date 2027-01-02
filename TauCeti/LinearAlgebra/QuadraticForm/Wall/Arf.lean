/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Wall.Split
public import TauCeti.LinearAlgebra.QuadraticForm.Arf.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.ModTwo
import TauCeti.LinearAlgebra.QuadraticForm.Arf.Classification
import Mathlib.Data.ZMod.QuotientRing
import TauCeti.LinearAlgebra.FreeModule.ModN
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# The Arf isomorphism of the Wall group of skew-symmetric forms

The refinement of a Wall form over `ℤ` with `ε = -1` takes values in `ℤ ⧸ 2` and factors through
the reduction of the module modulo two, where it is a nonsingular quadratic form over `𝔽₂`. Its
Arf invariant is an isomorphism from the Wall group of forms to `ZMod 2`.

## Main definitions

* `TauCeti.WallQuadraticForm.modTwo`: the induced form on the quotient by twice the module.
* `TauCeti.WallQuadraticForm.arf`.
* `TauCeti.WallQuadraticForm.arfPlane`: the plane whose refinement is one on both basis vectors.
* `TauCeti.wallFormGroupArf`: `wallFormGroup (-1) ≃+ ZMod 2`.

## Main results

* `TauCeti.WallQuadraticForm.arf_eq_sum`: in a basis which is symplectic modulo two, the Arf
  invariant is the sum of the products of the values of the refinement on dual basis vectors.

## References

* Alex Gu, *The Novikov conjecture for all groups*, `Novikov/WallSurgery/LGroup`,
  prior formalization of the Arf invariant in `EvenArf.lean` for Wall’s hermitian forms.
  https://github.com/FireflySentinel/novikov-conjecture
  Commit `bd1337ba494a1344717df3de0954fbc0af984641`.

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition, Theorem 13A.1.
* W. Browder, *Surgery on Simply-Connected Manifolds*, Chapter III.
-/

public section

open Module Matrix

namespace TauCeti
namespace WallQuadraticForm
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] {ι : Type*} [Fintype ι]

/-- Reduction of the values of a refinement with `ε = -1` to `ZMod 2`. -/
noncomputable def toZModTwo : ℤ ⧸ Ideal.span {1 - ((-1 : ℤˣ) : ℤ)} ≃+* ZMod 2 :=
  (Ideal.quotEquivOfEq (by norm_num :
    Ideal.span {1 - ((-1 : ℤˣ) : ℤ)} = Ideal.span {((2 : ℕ) : ℤ)})).trans
      (Int.quotientSpanNatEquivZMod 2)

/-- The reduction of a class represented by an integer is its image in the two-element field. -/
-- Not `@[simp]`: `simp` already proves it with `eq_intCast` and `map_intCast`.
theorem toZModTwo_mk (a : ℤ) :
    toZModTwo (Ideal.Quotient.mk (Ideal.span {1 - ((-1 : ℤˣ) : ℤ)}) a) = (a : ZMod 2) := by
  rw [toZModTwo, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  exact DFunLike.congr_fun (Int.quotientSpanNatEquivZMod_comp_Quotient_mk 2) a

/-- The quadratic form on `M ⧸ 2M` defined by the refinement of a skew-symmetric Wall form: the
descent of the refinement with values in `ZMod 2`. -/
noncomputable def modTwo (Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M) :
    QuadraticForm (ZMod 2) (QuotSMulTop (2 : ℤ) M) :=
  (toZModTwo.toAddMonoidHom.toIntLinearMap.compQuadraticMap Q.refinement).descendModTwo

/-- Evaluating on a class recovers the refinement. -/
@[simp] theorem modTwo_mk (Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M) (x : M) :
    Q.modTwo (Submodule.Quotient.mk x) = toZModTwo (Q.refinement x) :=
  QuadraticMap.descendModTwo_mk _ x

/-- The polar of the reduced form is the reduction of the Wall pairing. -/
@[simp] theorem polar_modTwo_mk (Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M) (x y : M) :
    QuadraticMap.polar Q.modTwo (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      (Q.pairing x y : ZMod 2) := by
  rw [modTwo, QuadraticMap.polar_descendModTwo_mk]
  refine (QuadraticMap.polar_comp _ toZModTwo x y).trans ?_
  rw [Q.polar_refinement, toZModTwo_mk]

/-- The polar form of the reduction modulo two is nondegenerate. -/
theorem nondegenerate_modTwo (Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M) :
    Q.modTwo.polarBilin.Nondegenerate :=
  QuadraticMap.nondegenerate_polarBilin_descendModTwo _ Q.pairing Q.bijective_pairing
    fun x y ↦ (QuadraticMap.polar_descendModTwo_mk _ x y).symm.trans (Q.polar_modTwo_mk x y)

/-- An isometry induces an isometry on the quotients modulo two. -/
theorem IsometryEquiv.equivalent_modTwo {Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M}
    {S : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) N} (e : Q.IsometryEquiv S) :
    Q.modTwo.Equivalent S.modTwo := by
  refine ⟨⟨(modTwoEquivQuotSMulTop M).symm.trans ((ModN.congr e.toLinearEquiv.toAddEquiv 2).trans
    (modTwoEquivQuotSMulTop N)), fun v ↦ ?_⟩⟩
  induction v using Submodule.Quotient.induction_on with
  | _ x =>
    simp only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      modTwoEquivQuotSMulTop_symm_mk, ModN.congr_mkQ, modTwoEquivQuotSMulTop_mkQ, modTwo_mk,
      LinearEquiv.coe_toAddEquiv]
    exact congrArg toZModTwo (e.refinement_map x)

/-- The Arf invariant of a Wall form with `ε = -1`: that of its reduction modulo two. -/
noncomputable def arf (Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M) : ZMod 2 := Q.modTwo.arf

theorem arf_def (Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M) : Q.arf = Q.modTwo.arf := (rfl)

/-- Negating a form does not change its reduction modulo two. -/
@[simp] theorem modTwo_neg (Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M) :
    Q.neg.modTwo = Q.modTwo := by
  ext v
  induction v using Submodule.Quotient.induction_on with
  | _ x => rw [modTwo_mk, modTwo_mk, neg_refinement, map_neg, ZModModule.neg_eq_self]

/-- Negating a form does not change its Arf invariant. -/
@[simp] theorem arf_neg (Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M) : Q.neg.arf = Q.arf := by
  rw [arf_def, arf_def, modTwo_neg]

/-- Isometric forms have the same Arf invariant. -/
theorem Equivalent.arf_eq {Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M}
    {S : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) N} (h : Q.Equivalent S) : Q.arf = S.arf := by
  obtain ⟨e⟩ := h
  exact e.equivalent_modTwo.arf_eq

/-- Reduction modulo two commutes with orthogonal sums. -/
theorem equivalent_modTwo_prod (Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M)
    (S : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) N) :
    (Q.prod S).modTwo.Equivalent (Q.modTwo.prod S.modTwo) := by
  let e := (modTwoEquivQuotSMulTop (M × N)).symm.trans <|
    (ModN.prodLinearEquiv M N 2).trans <|
      (modTwoEquivQuotSMulTop M).prodCongr (modTwoEquivQuotSMulTop N)
  refine ⟨⟨e, fun v ↦ ?_⟩⟩
  induction v using Submodule.Quotient.induction_on with
  | _ x =>
    simp only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, e, LinearEquiv.trans_apply,
      modTwoEquivQuotSMulTop_symm_mk, ModN.prodLinearEquiv_mkQ, LinearEquiv.prodCongr_apply,
      modTwoEquivQuotSMulTop_mkQ, QuadraticMap.prod_apply, modTwo_mk, prod_refinement, map_add]

variable [Module.Finite ℤ M] [Module.Finite ℤ N]

/-- The Arf invariant is additive on orthogonal sums. -/
@[simp] theorem arf_prod (Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M)
    (S : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) N) : (Q.prod S).arf = Q.arf + S.arf := by
  rw [arf_def, arf_def, arf_def, (Q.equivalent_modTwo_prod S).arf_eq,
    QuadraticMap.arf_prod Q.nondegenerate_modTwo S.nondegenerate_modTwo]

variable [DecidableEq ι]

omit [Module.Finite ℤ M] in
/-- A form with a basis whose reduction is symplectic has Arf invariant the sum of the products
of the values of the reduced refinement. -/
theorem arf_eq_sum (Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M)
    (b : Basis (ι ⊕ ι) ℤ M) (h₁ : ∀ i j, (Q.pairing (b (.inl i)) (b (.inl j)) : ZMod 2) = 0)
    (h₂ : ∀ i j, (Q.pairing (b (.inr i)) (b (.inr j)) : ZMod 2) = 0)
    (h₃ : ∀ i j, (Q.pairing (b (.inl i)) (b (.inr j)) : ZMod 2) = if i = j then 1 else 0) :
    Q.arf = ∑ i, toZModTwo (Q.refinement (b (.inl i))) * toZModTwo (Q.refinement (b (.inr i))) := by
  have h₄ (i j : ι) : (Q.pairing (b (.inr i)) (b (.inl j)) : ZMod 2) =
      if j = i then 1 else 0 := by
    rw [Q.pairing_swap, Int.cast_mul, h₃, show (((-1 : ℤˣ) : ℤ) : ZMod 2) = 1 by decide, one_mul]
  have hJ : LinearMap.BilinForm.toMatrix b.modTwo Q.modTwo.polarBilin =
      J ι (ZMod 2) := by
    ext (i | i) (j | j) <;>
      rw [LinearMap.BilinForm.toMatrix_apply, Module.Basis.modTwo_apply, Module.Basis.modTwo_apply,
        QuadraticMap.polarBilin_apply_apply, polar_modTwo_mk]
    · simp [J, h₁]
    · simp [J, h₃, Matrix.one_apply, ZModModule.neg_eq_self]
    · simp [J, h₄, Matrix.one_apply, eq_comm]
    · simp [J, h₂]
  rw [arf, Q.modTwo.arf_eq_sum_of_toMatrix_polarBilin_eq_J hJ]
  simp only [Module.Basis.modTwo_apply, modTwo_mk]

/-- Hyperbolic forms have Arf invariant zero. -/
@[simp] theorem arf_hyperbolic [Module.Free ℤ M] (hε : ((-1 : ℤˣ) : ℤ) ^ 2 = 1) :
    (hyperbolic ℤ M hε).arf = 0 := by
  set e := finBasis ℤ M
  set b := e.prod e.dualBasis
  have hl (i : Fin (finrank ℤ M)) : b (.inl i) = (e i, 0) := by simp [b, Basis.prod_apply]
  have hr (i : Fin (finrank ℤ M)) : b (.inr i) = (0, e.dualBasis i) := by simp [b]
  rw [(hyperbolic ℤ M hε).arf_eq_sum b (by simp [hl]) (by simp [hr]) fun i j ↦ ?_]
  · exact Finset.sum_eq_zero fun i _ ↦ by rw [hl, hyperbolic_refinement]; simp
  rw [hl, hr, hyperbolic_pairing]
  simp only [LinearMap.zero_apply, zero_add, e.dualBasis_apply_self]
  by_cases h : i = j <;> simp [h, ZModModule.neg_eq_self]

/-- The Arf invariant is a stable isometry invariant. -/
theorem StablyEquivalent.arf_eq {Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M}
    {S : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) N} (h : StablyEquivalent (ε := -1) Q S) :
    Q.arf = S.arf := by
  obtain ⟨a, b, h⟩ := h
  have h' := Equivalent.arf_eq h
  rwa [arf_prod, arf_prod, arf_hyperbolic, arf_hyperbolic, add_zero, add_zero] at h'

/-- The bilinear form of the plane with both values of the refinement one. -/
private def arfMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ := fromBlocks 1 1 0 1

private theorem bijective_arfMatrix :
    Function.Bijective (toBilin' arfMatrix + ((-1 : ℤˣ) : ℤ) • (toBilin' arfMatrix).flip) := by
  have h : toBilin' arfMatrix + ((-1 : ℤˣ) : ℤ) • (toBilin' arfMatrix).flip =
      toBilin' (fromBlocks 0 1 (-1) 0) := by
    have hm : arfMatrix - arfMatrixᵀ = fromBlocks 0 1 (-1) 0 := by
      simp [arfMatrix, fromBlocks_transpose, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    rw [flip_toBilin', Units.val_neg, Units.val_one, neg_one_smul, ← sub_eq_add_neg, ← map_sub, hm]
  have hJ : (fromBlocks 0 1 (-1) 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ) =
      (J (Fin 1) ℤ)ᵀ := by simp [J, fromBlocks_transpose]
  rw [h, hJ]
  exact (Matrix.isPerfPair_toBilin'_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [det_transpose]; exact isUnit_det_J ..))).bijective_left

/-- The skew-symmetric plane whose refinement is one on both basis vectors. -/
def arfPlane : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) (Fin 1 ⊕ Fin 1 → ℤ) :=
  ofBilin (Int.isUnit_sq (-1 : ℤˣ).isUnit) (toBilin' arfMatrix) bijective_arfMatrix

/-- The pairing of the Arf plane. -/
@[simp] theorem arfPlane_pairing (x y : Fin 1 ⊕ Fin 1 → ℤ) :
    arfPlane.pairing x y = toBilin' (fromBlocks 1 1 0 1) x y -
      toBilin' (fromBlocks 1 1 0 1) y x := by
  rw [arfPlane, ofBilin_pairing, arfMatrix, Units.val_neg, Units.val_one, neg_one_mul,
    ← sub_eq_add_neg]

/-- The refinement of the Arf plane. -/
-- Not `@[simp]`: `simp` rewrites `((-1 : ℤˣ) : ℤ)` inside the type of the left-hand side.
theorem arfPlane_refinement (x : Fin 1 ⊕ Fin 1 → ℤ) :
    arfPlane.refinement x = Ideal.Quotient.mk (Ideal.span {1 - ((-1 : ℤˣ) : ℤ)})
      (toBilin' (fromBlocks 1 1 0 1) x x) := by rw [arfPlane, ofBilin_refinement, arfMatrix]

/-- The plane with both values of the refinement one has Arf invariant one. -/
@[simp] theorem arf_arfPlane : arfPlane.arf = 1 := by
  set b := Pi.basisFun ℤ (Fin 1 ⊕ Fin 1)
  have hp (s t : Fin 1 ⊕ Fin 1) : arfPlane.pairing (b s) (b t) = arfMatrix s t - arfMatrix t s := by
    rw [arfPlane, ofBilin_pairing, Pi.basisFun_apply, Pi.basisFun_apply, toBilin'_single,
      toBilin'_single, Units.val_neg, Units.val_one, neg_one_mul, ← sub_eq_add_neg]
  have hq (s : Fin 1 ⊕ Fin 1) :
      toZModTwo (arfPlane.refinement (b s)) = (arfMatrix s s : ZMod 2) := by
    rw [arfPlane, ofBilin_refinement, Pi.basisFun_apply, toBilin'_single, toZModTwo_mk]
  rw [arfPlane.arf_eq_sum b, Fin.sum_univ_one, hq, hq]
  · simp [arfMatrix]
  all_goals exact fun i j ↦ by rw [hp]; simp [arfMatrix, Subsingleton.elim i j]

/-- A form with `ε = -1` of positive rank and Arf invariant zero has a vector on which the
refinement vanishes and which pairs to one with some vector. -/
private theorem exists_isotropic_of_arf_eq_zero {n : ℕ} (hn : 0 < n)
    (Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) (Fin n → ℤ)) (hQ : Q.arf = 0) :
    ∃ x y, Q.pairing x y = 1 ∧ Q.refinement x = 0 := by
  have hnd := Q.nondegenerate_modTwo
  have hr : finrank (ZMod 2) (QuotSMulTop (2 : ℤ) (Fin n → ℤ)) = n := by
    rw [finrank_zmod_quotSMulTop_two, finrank_fin_fun]
  obtain ⟨U, hU, hUr⟩ :=
    (QuadraticMap.arf_eq_zero_iff_exists_isTotallyIsotropic_two_mul_finrank_eq hnd).1 hQ
  obtain ⟨⟨v, hvU⟩, hvU0⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.1 (by omega : 0 < finrank (ZMod 2) U)
  have hv : Q.modTwo v = 0 := hU.apply_eq_zero hvU
  have hv0 : v ≠ 0 := fun h ↦ hvU0 (Subtype.ext h)
  obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ v
  let c : Fin n → ℤ := fun i ↦ (w i % 2)
  have hc : (Submodule.Quotient.mk c : QuotSMulTop (2 : ℤ) (Fin n → ℤ)) = v := by
    rw [← hw, Submodule.mkQ_apply]
    refine (QuotSMulTop.mk_eq_iff.mpr ⟨fun i ↦ w i / 2, ?_⟩).symm
    exact funext fun i ↦ (Int.emod_add_mul_ediv (w i) 2).symm
  have hne : c ≠ 0 := fun h ↦ hv0 (hc.symm.trans (by rw [h, Submodule.Quotient.mk_zero]))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hci : c i = 1 := by
    simp only [c, Pi.zero_apply] at hi ⊢
    omega
  have hx : Q.refinement c = 0 := by
    refine toZModTwo.injective ?_
    rw [← modTwo_mk, hc, hv, map_zero]
  obtain ⟨y, hy⟩ := Q.exists_pairing_eq_one (x := c)
    (Module.isUnimodular_of_apply_eq_one (f := LinearMap.proj i) hci)
  exact ⟨_, y, hy, hx⟩

end WallQuadraticForm

open WallQuadraticForm

/-- The Arf invariant on the Wall group of skew-symmetric forms. -/
private noncomputable def arfHom : wallFormGroup (-1) →+ ZMod 2 :=
  wallFormGroup.lift (fun _ Q ↦ Q.arf)
    (fun _ _ Q S _ h ↦ (Equivalent.arf_eq h).symm.trans (arf_prod Q S))
    fun _ _ _ h ↦ (Equivalent.arf_eq h).trans (arf_hyperbolic _)

variable {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

private theorem arfHom_wallClass (Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M) :
    arfHom (wallClass Q) = Q.arf := by
  have h := CoordinateWallForm.equivalent_ofForm Q
  rw [arfHom, wallFormGroup.lift_wallClass_of_equivalent _ _ _ h, ← h.arf_eq]

private theorem bijective_arfHom : Function.Bijective arfHom := by
  refine ⟨wallFormGroup.injective_of_exists_isotropic _ fun n Q hn h ↦
    exists_isotropic_of_arf_eq_zero hn Q (by rwa [arfHom_wallClass] at h), fun t ↦ ?_⟩
  have h : arfHom (wallClass (ε := -1) arfPlane) = 1 := by rw [arfHom_wallClass, arf_arfPlane]
  refine ⟨(t.val : ℤ) • wallClass (ε := -1) arfPlane, ?_⟩
  rw [map_zsmul, h, zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **The Wall group of skew-symmetric forms over `ℤ`**: the Arf invariant is an isomorphism
`wallFormGroup (-1) ≃+ ZMod 2`. -/
noncomputable def wallFormGroupArf : wallFormGroup (-1) ≃+ ZMod 2 :=
  AddEquiv.ofBijective arfHom bijective_arfHom

/-- The isomorphism takes the class of a form to its Arf invariant. -/
@[simp] theorem wallFormGroupArf_wallClass (Q : WallQuadraticForm ℤ ((-1 : ℤˣ) : ℤ) M) :
    wallFormGroupArf (wallClass Q) = Q.arf := arfHom_wallClass Q

/-- The class of the plane with nonzero Arf invariant maps to one. -/
theorem wallFormGroupArf_arfPlane : wallFormGroupArf (wallClass arfPlane) = 1 := by simp

end TauCeti
