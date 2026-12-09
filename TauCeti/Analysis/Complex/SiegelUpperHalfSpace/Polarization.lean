/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelPeriodMatrix
public import TauCeti.Geometry.Hodge.WeightOne.Lattice.Morphism
public import TauCeti.Geometry.Hodge.WeightOne.RiemannForm.Hermitian
public import TauCeti.Geometry.Hodge.WeightOne.Standard
public import TauCeti.Geometry.Symplectic.Transport
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# The principal polarization of the fibres of the Siegel family

For `Ω` in the Siegel upper half space `H_g`, the fibre of the Siegel family over `Ω` is the
complex torus `ℂ^g / (ℤ^g + Ω ℤ^g)`, whose lattice is the image of the period map
`Π_Ω : ℤ^g × ℤ^g → ℂ^g`, `(a, b) ↦ Ω a + b` (`TauCeti.siegelPeriodMatrix`). This file equips the
fixed lattice `ℤ^{2g}` (`TauCeti.Hodge.StandardWeightOne.Lattice (Fin g)`) with the complex
structure of that fibre and shows that the standard unimodular alternating form is a principal
Riemann form for it, for every `Ω ∈ H_g`.

Since `Im Ω` is invertible, the real extension of `Π_Ω` is a real-linear isomorphism
`ℝ ⊗ ℤ^{2g} ≅ ℂ^g` (`TauCeti.SiegelUpperHalfSpace.periodEquiv`); transporting multiplication by
`i` along it gives the complex structure `J_Ω`
(`TauCeti.SiegelUpperHalfSpace.almostComplexStructure`). The Riemann form is
`E(x, y) = ∑ᵢ (x_{a,i} y_{b,i} - x_{b,i} y_{a,i})`, so that `E(Ω eᵢ, eⱼ) = δᵢⱼ` and `E` vanishes on
`ℤ^g` and on `Ω ℤ^g`. It is the negative `-Q` of the standard symplectic form
`Q = TauCeti.Hodge.StandardWeightOne.riemannForm`, whose sign is adapted to the lattice
`ℤ^g + i ℤ^g` with the opposite order of coordinates. The Hermitian form of `E` for `J_Ω` is
`H(z, w) = zᵀ (Im Ω)⁻¹ (conj w)` on `ℂ^g`; its positivity is that of `(Im Ω)⁻¹`.

The integral symplectic group acts compatibly: for `M ∈ Sp_{2g}(ℤ)` the lattice automorphism
`ρ(M) = M⁻ᵀ` (`TauCeti.siegelLatticeMap`) preserves `E`, and its real extension carries `J_Ω` to
`J_{M · Ω}`, because the period map intertwines it with the complex-linear fibre map
`R_M(Ω) = (C Ω + D)⁻ᵀ`. Hence `TauCeti.AlmostComplexStructure.latticeHodgeHom` makes `ρ(M)` a
morphism of weight-one Hodge structures from the fibre over `Ω` to the fibre over `M · Ω` that
preserves the polarization.

## Main declarations

* `TauCeti.siegelRealPeriodMap`: the real-linear period map `ℝ^{2g} → ℂ^g`, `v ↦ Π_Ω v`.
* `TauCeti.bijective_siegelRealPeriodMap`: it is bijective when `Im Ω` is invertible.
* `TauCeti.SiegelUpperHalfSpace.periodEquiv`: the real period isomorphism of the fibre over
  `Ω ∈ H_g`.
* `TauCeti.SiegelUpperHalfSpace.almostComplexStructure`: the complex structure `J_Ω` on
  `ℝ ⊗ ℤ^{2g}`.

## Main results

* `TauCeti.SiegelUpperHalfSpace.isRiemannForm`: `-Q` is a Riemann form for `J_Ω`; it is principal
  by `TauCeti.Hodge.StandardWeightOne.isPerfPair_neg_riemannForm`.
* `TauCeti.SiegelUpperHalfSpace.hermitian_eq`: its Hermitian form is `zᵀ (Im Ω)⁻¹ (conj w)`.
* `TauCeti.SiegelUpperHalfSpace.almostComplexStructure_basePoint`: at `Ω = i·1` the complex
  structure is the negative of the standard one.
* `TauCeti.SiegelUpperHalfSpace.periodEquiv_smul_baseChange_siegelLatticeMap`: the period
  equivariance `Π_{M · Ω} ∘ ρ(M) = R_M(Ω) ∘ Π_Ω` on the realification.
* `TauCeti.SiegelUpperHalfSpace.isComplexLinearMap_baseChange_siegelLatticeMap`: `ρ(M)` carries
  `J_Ω` to `J_{M · Ω}`; it preserves `Q`, hence `-Q`, by
  `TauCeti.Hodge.StandardWeightOne.riemannForm_mulVec_mulVec`, since `ρ(M)` is symplectic
  (`TauCeti.siegelLatticeMap_mem_symplecticGroup`).

## References

* Faltings–Chai, *Degeneration of Abelian Varieties*, I.6, pp. 29–30, for the Siegel family and
  its standard principal polarization.
* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §8.1, for the Hermitian form
  `zᵀ (Im Ω)⁻¹ (conj w)` of the principal polarization of `ℂ^g / (ℤ^g + Ω ℤ^g)`.
-/

public section

open Matrix Complex
open scoped TensorProduct ComplexOrder

namespace TauCeti

variable {g : ℕ}

/-! ### The real period map -/

/-- The **real period map** `ℝ^{2g} → ℂ^g`, `(a, b) ↦ Ω a + b`: the real-linear extension of the
period map `Π_Ω` of `TauCeti.siegelPeriodMatrix`. -/
noncomputable def siegelRealPeriodMap (Ω : Matrix (Fin g) (Fin g) ℂ) :
    (Fin g ⊕ Fin g → ℝ) →ₗ[ℝ] (Fin g → ℂ) :=
  (siegelPeriodMatrix Ω).mulVecLin.restrictScalars ℝ ∘ₗ
    Complex.ofRealCLM.toLinearMap.compLeft (Fin g ⊕ Fin g)

/-- The real period map is the period matrix applied to the complexified vector. -/
theorem siegelRealPeriodMap_apply (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℝ) :
    siegelRealPeriodMap Ω v = siegelPeriodMatrix Ω *ᵥ fun i ↦ (v i : ℂ) :=
  (rfl)

/-- The real period map sends `(a, b)` to `Ω a + b`. -/
theorem siegelRealPeriodMap_apply_eq (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℝ) :
    siegelRealPeriodMap Ω v =
      (Ω *ᵥ fun i ↦ (v (.inl i) : ℂ)) + fun i ↦ (v (.inr i) : ℂ) := by
  rw [siegelRealPeriodMap_apply, ← siegelPeriodMatrix_mulVec_sumElim]
  congr 1
  ext (i | i) <;> rfl

/-- The real part of `Π_Ω (a, b)` is `(Re Ω) a + b`. -/
theorem re_siegelRealPeriodMap_apply (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℝ)
    (i : Fin g) :
    (siegelRealPeriodMap Ω v i).re =
      ((Ω.map Complex.re) *ᵥ (v ∘ Sum.inl)) i + v (.inr i) := by
  simp [siegelRealPeriodMap_apply_eq, mulVec, dotProduct, Complex.re_sum]

/-- The imaginary part of `Π_Ω (a, b)` is `(Im Ω) a`. -/
theorem im_siegelRealPeriodMap_apply (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℝ)
    (i : Fin g) :
    (siegelRealPeriodMap Ω v i).im = ((Ω.map Complex.im) *ᵥ (v ∘ Sum.inl)) i := by
  simp [siegelRealPeriodMap_apply_eq, mulVec, dotProduct, Complex.im_sum]

/-- **The real period map is injective when `Im Ω` is invertible**: the imaginary part of
`Ω a + b` is `(Im Ω) a`, which determines `a`, and then the real part determines `b`. -/
theorem injective_siegelRealPeriodMap {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : (Ω.map Complex.im).det ≠ 0) : Function.Injective (siegelRealPeriodMap Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have ha : v ∘ Sum.inl = 0 := eq_zero_of_mulVec_eq_zero hΩ <| funext fun i ↦ by
    rw [← im_siegelRealPeriodMap_apply, hv, Pi.zero_apply, Complex.zero_im, Pi.zero_apply]
  ext (i | i)
  · exact congrFun ha i
  · have h := (re_siegelRealPeriodMap_apply Ω v i).symm.trans (congrArg (fun z ↦ (z i).re) hv)
    simpa [ha] using h

/-- **The real period map is bijective when `Im Ω` is invertible**: it is an injective real-linear
map between spaces of the same real dimension `2g`. -/
theorem bijective_siegelRealPeriodMap {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : (Ω.map Complex.im).det ≠ 0) : Function.Bijective (siegelRealPeriodMap Ω) := by
  refine ⟨injective_siegelRealPeriodMap hΩ, ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    (injective_siegelRealPeriodMap hΩ)
  simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  ring

namespace SiegelUpperHalfSpace

open Hodge Hodge.StandardWeightOne

/-! ### The complex structure of a fibre -/

/-- The **real period isomorphism** of the fibre over `Ω ∈ H_g`: the realification
`ℝ ⊗ ℤ^{2g}` of the lattice is identified with `ℂ^g` by `(a, b) ↦ Ω a + b`. -/
noncomputable def periodEquiv (Ω : SiegelUpperHalfSpace g) :
    Realification (StandardWeightOne.Lattice (Fin g)) ≃ₗ[ℝ] (Fin g → ℂ) :=
  (realCoord (Fin g)).trans <| LinearEquiv.ofBijective (siegelRealPeriodMap ↑Ω) <|
    bijective_siegelRealPeriodMap (det_im_ne_zero Ω.property)

/-- The real period isomorphism is the real period map in real coordinates. -/
theorem periodEquiv_apply (Ω : SiegelUpperHalfSpace g)
    (x : Realification (StandardWeightOne.Lattice (Fin g))) :
    periodEquiv Ω x = siegelRealPeriodMap ↑Ω (realCoord (Fin g) x) :=
  (rfl)

/-- The real period isomorphism sends a lattice vector `v` to its period `Π_Ω v`, so the image
of the lattice is `ℤ^g + Ω ℤ^g`. -/
@[simp]
theorem periodEquiv_one_tmul (Ω : SiegelUpperHalfSpace g) (v : StandardWeightOne.Lattice (Fin g)) :
    periodEquiv Ω (1 ⊗ₜ v) = siegelPeriodMatrix ↑Ω *ᵥ fun i ↦ (v i : ℂ) := by
  simp [periodEquiv_apply, siegelRealPeriodMap_apply]

/-- The **complex structure of the fibre over `Ω`** on the realification `ℝ ⊗ ℤ^{2g}`:
multiplication by `i` on `ℂ^g`, transported along the real period isomorphism. -/
noncomputable def almostComplexStructure (Ω : SiegelUpperHalfSpace g) :
    AlmostComplexStructure (Realification (StandardWeightOne.Lattice (Fin g))) :=
  (AlmostComplexStructure.ofComplexModule (Fin g → ℂ)).transport (periodEquiv Ω).symm

/-- Under the real period isomorphism, the complex structure of the fibre is multiplication
by `i`. -/
@[simp]
theorem periodEquiv_almostComplexStructure (Ω : SiegelUpperHalfSpace g)
    (x : Realification (StandardWeightOne.Lattice (Fin g))) :
    periodEquiv Ω (almostComplexStructure Ω x) = I • periodEquiv Ω x := by
  simp [almostComplexStructure, AlmostComplexStructure.ofComplexModule_apply]

/-! ### The Riemann form and its Hermitian form -/

/-- The **imaginary part of `zᵀ (Im Ω)⁻¹ (conj w)` on periods** is the standard alternating form
`∑ᵢ (aᵢ b'ᵢ - bᵢ a'ᵢ)` of `(a, b)` and `(a', b')`. -/
private theorem im_dotProduct_siegelRealPeriodMap {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Ω ∈ SiegelUpperHalfSpace g) (v w : Fin g ⊕ Fin g → ℝ) :
    (siegelRealPeriodMap Ω v ⬝ᵥ ((Ω.map Complex.im)⁻¹.map ((↑) : ℝ → ℂ) *ᵥ
        star (siegelRealPeriodMap Ω w))).im =
      ∑ i, (v (.inl i) * w (.inr i) - v (.inr i) * w (.inl i)) := by
  have hre (u : Fin g ⊕ Fin g → ℝ) : (fun i ↦ (siegelRealPeriodMap Ω u i).re) =
      Ω.map Complex.re *ᵥ (u ∘ Sum.inl) + u ∘ Sum.inr :=
    funext fun i ↦ re_siegelRealPeriodMap_apply Ω u i
  have him (u : Fin g ⊕ Fin g → ℝ) :
      (fun i ↦ (siegelRealPeriodMap Ω u i).im) = Ω.map Complex.im *ᵥ (u ∘ Sum.inl) :=
    funext fun i ↦ im_siegelRealPeriodMap_apply Ω u i
  have hX : (Ω.map Complex.re)ᵀ = Ω.map Complex.re := by rw [← transpose_map, transpose_eq hΩ]
  have hY : (Ω.map Complex.im)ᵀ = Ω.map Complex.im := by rw [← transpose_map, transpose_eq hΩ]
  have hYu : IsUnit (Ω.map Complex.im).det := (det_im_ne_zero hΩ).isUnit
  rw [im_dotProduct_map_ofReal_mulVec_star, hre, him, hre, him]
  generalize Ω.map Complex.re = X at *
  generalize Ω.map Complex.im = Y at *
  -- `Y` is symmetric and invertible, so `(Y a)ᵀ Y⁻¹ c = aᵀ c` and `cᵀ Y⁻¹ (Y a) = cᵀ a`, and `X`
  -- is symmetric, so `(X a)ᵀ c = aᵀ (X c)`.
  have hsymm {Z : Matrix (Fin g) (Fin g) ℝ} (hZ : Zᵀ = Z) (a c : Fin g → ℝ) :
      (Z *ᵥ a) ⬝ᵥ c = a ⬝ᵥ (Z *ᵥ c) := by
    rw [← vecMul_transpose, hZ, dotProduct_mulVec]
  rw [hsymm hY, mulVec_mulVec, mul_nonsing_inv _ hYu, one_mulVec, mulVec_mulVec,
    nonsing_inv_mul _ hYu, one_mulVec, add_dotProduct, hsymm hX, dotProduct_add]
  simp only [dotProduct, Function.comp_apply, Finset.sum_sub_distrib]
  ring

/-- The real extension of the Riemann form `-Q` of the Siegel fibre over `Ω` is the imaginary
part of `zᵀ (Im Ω)⁻¹ (conj w)` on periods. -/
private theorem baseChange_neg_riemannForm_apply (Ω : SiegelUpperHalfSpace g)
    (x y : Realification (StandardWeightOne.Lattice (Fin g))) :
    (-riemannForm (Fin g)).baseChange ℝ x y =
      (periodEquiv Ω x ⬝ᵥ ((Ω.val.map Complex.im)⁻¹.map ((↑) : ℝ → ℂ) *ᵥ
        star (periodEquiv Ω y))).im := by
  rw [periodEquiv_apply, periodEquiv_apply, im_dotProduct_siegelRealPeriodMap Ω.property,
    LinearMap.BilinForm.baseChange_neg, LinearMap.neg_apply, LinearMap.neg_apply,
    baseChange_riemannForm_apply]
  simp only [toBilin'_apply', J, fromBlocks_mulVec, zero_mulVec, neg_mulVec, one_mulVec, zero_add,
    add_zero, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    Function.comp_apply, mul_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_sub_distrib]
  ring

/-- **The standard principal polarization of the Siegel fibres.** For every `Ω` in the Siegel
upper half space, the standard alternating form `-Q`, with `-Q(Ω eᵢ, eⱼ) = δᵢⱼ` on periods, is a
Riemann form for the complex structure of the fibre over `Ω`. It is principal by
`TauCeti.Hodge.StandardWeightOne.isPerfPair_neg_riemannForm`. -/
theorem isRiemannForm (Ω : SiegelUpperHalfSpace g) :
    (almostComplexStructure Ω).IsRiemannForm (-riemannForm (Fin g)) where
  isAlt := (isRiemannForm_riemannForm (Fin g)).isAlt.neg
  invariant x y := by
    rw [baseChange_neg_riemannForm_apply Ω, baseChange_neg_riemannForm_apply Ω,
      periodEquiv_almostComplexStructure, periodEquiv_almostComplexStructure, star_smul,
      mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, Complex.star_def,
      Complex.conj_I, mul_neg, I_mul_I, neg_neg, one_mul]
  positive x hx := by
    -- `-Q_ℝ (J x, x)` is the real part of `zᵀ (Im Ω)⁻¹ (conj z)` for the period `z ≠ 0` of `x`,
    -- which is positive because `(Im Ω)⁻¹` is positive definite.
    rw [baseChange_neg_riemannForm_apply Ω, periodEquiv_almostComplexStructure, smul_dotProduct,
      smul_eq_mul, Complex.I_mul_im]
    have hz : star (periodEquiv Ω x) ≠ 0 :=
      star_ne_zero.mpr ((periodEquiv Ω).map_ne_zero_iff.mpr hx)
    have h := (posDef_im Ω.property).inv.map_ofReal.dotProduct_mulVec_pos hz
    rw [star_star] at h
    exact (Complex.pos_iff.mp h).1

/-- **The Hermitian form of the Siegel polarization** is `H(z, w) = zᵀ (Im Ω)⁻¹ (conj w)` on
periods. -/
theorem hermitian_eq (Ω : SiegelUpperHalfSpace g)
    (x y : Realification (StandardWeightOne.Lattice (Fin g))) :
    AlmostComplexStructure.RiemannForm.hermitian (almostComplexStructure Ω) (-riemannForm (Fin g))
        x y =
      periodEquiv Ω x ⬝ᵥ ((Ω.val.map Complex.im)⁻¹.map ((↑) : ℝ → ℂ) *ᵥ
        star (periodEquiv Ω y)) := by
  rw [AlmostComplexStructure.RiemannForm.hermitian_apply, baseChange_neg_riemannForm_apply Ω,
    baseChange_neg_riemannForm_apply Ω, periodEquiv_almostComplexStructure, smul_dotProduct,
    smul_eq_mul, Complex.I_mul_im, mul_comm I, Complex.re_add_im]

/-- At the base point `Ω = i·1` the complex structure of the fibre is the negative of the standard
complex structure `TauCeti.Hodge.StandardWeightOne.almostComplexStructure`, whose lattice is
`ℤ^g + i ℤ^g` with the opposite order of coordinates. -/
theorem almostComplexStructure_basePoint :
    almostComplexStructure (basePoint : SiegelUpperHalfSpace g) =
      -StandardWeightOne.almostComplexStructure (Fin g) := by
  refine AlmostComplexStructure.ext fun x ↦ (periodEquiv basePoint).injective ?_
  rw [periodEquiv_almostComplexStructure, AlmostComplexStructure.neg_apply, map_neg,
    periodEquiv_apply, periodEquiv_apply, realCoord_almostComplexStructure,
    siegelRealPeriodMap_apply_eq, siegelRealPeriodMap_apply_eq, coe_basePoint]
  ext i
  simp [J, fromBlocks_mulVec, smul_mulVec, neg_mulVec]
  linear_combination (↑(realCoord (Fin g) x (Sum.inl i)) : ℂ) * I_mul_I

/-! ### The symplectic action on the fibres -/

/-- **Period equivariance on the realification**: for `M ∈ Sp_{2g}(ℤ)`, the real extension of the
lattice map `ρ(M) = M⁻ᵀ` followed by the period isomorphism of `M · Ω` is the period isomorphism of
`Ω` followed by the complex-linear fibre map `R_M(Ω) = (C Ω + D)⁻ᵀ`. -/
theorem periodEquiv_smul_baseChange_siegelLatticeMap (M : symplecticGroup (Fin g) ℤ)
    (Ω : SiegelUpperHalfSpace g) (x : Realification (StandardWeightOne.Lattice (Fin g))) :
    periodEquiv (M • Ω) ((siegelLatticeMap M.val).mulVecLin.baseChange ℝ x) =
      siegelFiberMap M.val Ω *ᵥ periodEquiv Ω x := by
  have h := TensorProduct.isBaseChange ℤ (StandardWeightOne.Lattice (Fin g)) ℝ
  refine LinearMap.congr_fun (h.algHom_ext
    ((periodEquiv (M • Ω)).toLinearMap ∘ₗ (siegelLatticeMap M.val).mulVecLin.baseChange ℝ)
    (((siegelFiberMap M.val Ω).mulVecLin.restrictScalars ℝ) ∘ₗ (periodEquiv Ω).toLinearMap)
    fun v ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.mk_apply,
    LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply, mulVecLin_apply,
    periodEquiv_one_tmul, val_smul]
  exact (siegelFiberMap_mulVec_siegelPeriodMatrix_mulVec M.property Ω.property v).symm

/-- **The integral symplectic group acts by complex-linear maps on the fibres**: for
`M ∈ Sp_{2g}(ℤ)`, the real extension of the lattice map `ρ(M) = M⁻ᵀ` carries the complex structure
of the fibre over `Ω` to that of the fibre over `M · Ω`. With
`TauCeti.Hodge.StandardWeightOne.riemannForm_mulVec_mulVec` and
`TauCeti.siegelLatticeMap_mem_symplecticGroup`, which show that `ρ(M)` preserves the Riemann form,
`TauCeti.AlmostComplexStructure.latticeHodgeHom` makes it a morphism of the weight-one Hodge
structures of the two fibres that preserves their polarizations. -/
theorem isComplexLinearMap_baseChange_siegelLatticeMap (M : symplecticGroup (Fin g) ℤ)
    (Ω : SiegelUpperHalfSpace g) :
    IsComplexLinearMap (almostComplexStructure Ω) (almostComplexStructure (M • Ω))
      ((siegelLatticeMap M.val).mulVecLin.baseChange ℝ) := by
  refine (isComplexLinearMap_iff_apply _ _ _).mpr fun x ↦ (periodEquiv (M • Ω)).injective ?_
  rw [periodEquiv_almostComplexStructure, periodEquiv_smul_baseChange_siegelLatticeMap,
    periodEquiv_smul_baseChange_siegelLatticeMap, periodEquiv_almostComplexStructure, mulVec_smul]

end SiegelUpperHalfSpace

end TauCeti
