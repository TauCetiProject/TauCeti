/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.CayleyChart
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Naturality
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling
import all TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Operator.ContinuousLinearEquiv.Conj
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# The pseudoholomorphic discs of a complex structure on a complex vector space

Let `F` be a finite-dimensional complex normed space and `J : F → (F →L[ℝ] F)` a field of complex
structures, `J(x)² = -1`, which is multiplication by `i` at the origin; for instance an almost
complex structure of a manifold read in exponential coordinates on a tangent space. The
rotation-equivariant families of `TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling` produce,
for `‖ξ‖ ≤ 1`, a `J`-holomorphic disc through `0` with first jet `ξ`, by rescaling a Beltrami disc
(`TauCeti.beltramiDisc`). This file names that disc:

`pseudoholomorphicDisc J t ξ z = t v(z / t)`,

where `v` is the Beltrami disc with first jet `ξ` of the coefficient
`x ↦ -cayleyCoord i (J (t x))` and `t > 0` is a small rescaling factor.

The disc is defined for every space `F` by one formula that does not mention coordinates, and it is
natural: a complex-linear isomorphism `A` carrying `J` to `J'` near `0` carries the discs of `J` to
those of `J'`, for small `t`, depending on `A`, and first jets `ξ` and `A ξ` in the closed unit
balls (`TauCeti.exists_pos_forall_pseudoholomorphicDisc_apply_eq`). The smallness of the rescaled
structures that is needed for this depends only on `F` and a bound for `‖A‖` and `‖A⁻¹‖`, as for
Beltrami discs (`TauCeti.exists_pos_forall_beltramiDisc_apply_eq`). This uniform version is used in
`TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Bundle` to show that the discs in the fibres of a
complex vector bundle form one family, jointly `C¹` in the base point, the first jet and the point.

If `J` is of class `C²` near `0`, with `J(0) = i` and `J(x)² = -1` near `0`, then for small `t > 0`
and `‖ξ‖ ≤ 1` the disc is `C¹` on the disc of radius `t / 2`, has first jet `ξ` and solves the
Cauchy–Riemann equation `∂ₛu + J(u) ∂ₜu = 0` there, and rotating the first jet rotates the
parameter (`TauCeti.exists_pos_forall_pseudoholomorphicDisc_cauchyRiemann`).

## Main definitions and results

* `TauCeti.pseudoholomorphicDisc`: the disc of `J` with rescaling factor `t` and first jet `ξ`.
* `TauCeti.pseudoholomorphicDisc_apply_zero`: its centre is `0`.
* `TauCeti.pseudoholomorphicDisc_apply_of_forall_apply_eq_I_smul`: for the constant structure
  `J = i`, `t ≠ 0` and `‖ξ‖ ≤ 1` it is the complex line `z ↦ z ξ`.
* `TauCeti.exists_pos_forall_pseudoholomorphicDisc_apply_eq`: for a fixed complex-linear isomorphism
  `A` carrying `J` to `J'` near `0`, naturality of the discs for all sufficiently small `t`,
  depending on `A`, and `‖ξ‖, ‖A ξ‖ ≤ 1`.
* `TauCeti.exists_pos_forall_pseudoholomorphicDisc_cauchyRiemann`: for small rescaling factors
  `t > 0` and `‖ξ‖ ≤ 1` the disc is, on the disc of radius `t / 2`, a `C¹` solution of the
  Cauchy–Riemann equation with first jet `ξ`.
* `TauCeti.exists_pos_forall_contDiffOn_uncurry_pseudoholomorphicDisc`: for `J` of class `C³` near
  `0`, the discs are jointly `C¹` in the first jet and the point.
* `TauCeti.exists_pos_forall_norm_pseudoholomorphicDisc_sub_sub_le`: the difference of the discs
  with first jets `ξ` and `ξ'` is within `|z| ‖ξ - ξ'‖ / 8` of `z (ξ - ξ')`.
* `TauCeti.exists_pos_forall_norm_fderiv_pseudoholomorphicDisc_sub_sub_le`: their derivatives at `z`
  differ by the derivative `w ↦ w (ξ - ξ')` of that map up to `‖ξ - ξ'‖ / 8`.
* `TauCeti.exists_pos_forall_pseudoholomorphicDisc_eq_smul`: if the complex line `z ↦ z ξ` is
  `J`-holomorphic near `0`, then it is the disc with first jet `ξ`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public noncomputable section

open Complex Metric Set Function Filter
open scoped NNReal Topology

namespace TauCeti

universe u v

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {F' : Type v} [NormedAddCommGroup F'] [NormedSpace ℂ F']

/-! ### The disc -/

section Disc

variable [FiniteDimensional ℂ F]

/-- The **pseudoholomorphic disc** `z ↦ t v(z / t)` of a field `J` of complex structures on `F`,
with rescaling factor `t` and first jet `ξ`: here `v` is the Beltrami disc (`TauCeti.beltramiDisc`)
with first jet `ξ` of the coefficient `x ↦ -cayleyCoord i (J (t x))`. Its centre is `u(0) = 0`. If
`J` is of class `C²` near `0`, with `J(0) = i` and `J(x)² = -1` near `0`, then for small `t > 0` and
`‖ξ‖ ≤ 1` it solves `∂ₛu + J(u) ∂ₜu = 0` on the disc of radius `t / 2`, with `∂ₛu(0) = ξ`
(`TauCeti.exists_pos_forall_pseudoholomorphicDisc_cauchyRiemann`). -/
def pseudoholomorphicDisc (J : F → F →L[ℝ] F) (t : ℝ) (ξ : F) (z : ℂ) : F :=
  t • beltramiDisc (fun x ↦ -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J (t • x))) ξ (t⁻¹ • z)

/-- The definition of `TauCeti.pseudoholomorphicDisc` as a rescaled Beltrami disc. -/
theorem pseudoholomorphicDisc_def (J : F → F →L[ℝ] F) (t : ℝ) (ξ : F) (z : ℂ) :
    pseudoholomorphicDisc J t ξ z = t • beltramiDisc
      (fun x ↦ -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J (t • x))) ξ (t⁻¹ • z) :=
  (rfl)

/-- Every pseudoholomorphic disc is centred at the origin. -/
@[simp]
theorem pseudoholomorphicDisc_apply_zero (J : F → F →L[ℝ] F) (t : ℝ) (ξ : F) :
    pseudoholomorphicDisc J t ξ 0 = 0 := by
  simp [pseudoholomorphicDisc]

/-- For every nonzero rescaling factor `t`, the disc with first jet `‖ξ‖ ≤ 1` of the constant
structure `J = i` is the complex line `z ↦ z ξ`. -/
theorem pseudoholomorphicDisc_apply_of_forall_apply_eq_I_smul {J : F → F →L[ℝ] F}
    (hJ : ∀ x v, J x v = I • v) {t : ℝ} (ht : t ≠ 0) {ξ : F} (hξ : ‖ξ‖ ≤ 1) (z : ℂ) :
    pseudoholomorphicDisc J t ξ z = z • ξ := by
  have h : (fun x ↦ -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J (t • x))) =
      (0 : F → F →L[ℝ] F) := funext fun x ↦ by
    rw [eq_lsmul_I (hJ (t • x)), cayleyCoord_self, neg_zero, Pi.zero_apply]
  rw [pseudoholomorphicDisc, h, beltramiDisc_zero_apply hξ, smul_assoc, smul_smul,
    mul_inv_cancel₀ ht, one_smul]

end Disc

/-! ### Structures that are small after rescaling -/

/-- The structure `J` is `η`-small after rescaling by `t`: on the closed ball of radius `4`,
`J (t x)² = -1` and `i + J (t x)` is invertible, and the Beltrami coefficient
`x ↦ -cayleyCoord i (J (t x))` vanishes at `0` and is differentiable with derivative bounded by `η`
and `η`-Lipschitz. -/
private structure RescaledSmall (J : F → F →L[ℝ] F) (η t : ℝ) : Prop where
  map_zero : (fun x ↦ -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J (t • x))) 0 = 0
  differentiableAt : ∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ
    (fun x ↦ -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J (t • x))) x
  norm_fderiv_le : ∀ x ∈ closedBall (0 : F) 4,
    ‖fderiv ℝ (fun x ↦ -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J (t • x))) x‖ ≤ η
  lipschitz_fderiv : ∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
    ‖fderiv ℝ (fun x ↦ -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J (t • x))) x -
      fderiv ℝ (fun x ↦ -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J (t • x))) y‖ ≤
        η * ‖x - y‖
  structure_apply : ∀ x ∈ closedBall (0 : F) 4, (∀ w, J (t • x) (J (t • x) w) = -w) ∧
    IsUnit (ContinuousLinearMap.lsmul ℝ ℂ I + J (t • x))

private theorem RescaledSmall.mono {J : F → F →L[ℝ] F} {η η' t : ℝ} (h : RescaledSmall J η t)
    (hη : η ≤ η') : RescaledSmall J η' t :=
  ⟨h.map_zero, h.differentiableAt,
    (fderiv_bounds_mono hη h.norm_fderiv_le h.lipschitz_fderiv).1,
    (fderiv_bounds_mono hη h.norm_fderiv_le h.lipschitz_fderiv).2, h.structure_apply⟩

/-- Being `η`-small after rescaling by `t` only depends on the structure near the points `t x`,
`‖x‖ ≤ 4`. -/
private theorem RescaledSmall.congr {J J' : F → F →L[ℝ] F} {η t : ℝ} (h : RescaledSmall J η t)
    (hJ : ∀ x ∈ closedBall (0 : F) 4, ∀ᶠ y in 𝓝 (t • x), J' y = J y) : RescaledSmall J' η t := by
  have hQ (x : F) (hx : x ∈ closedBall (0 : F) 4) :
      (fun x ↦ -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J' (t • x))) =ᶠ[𝓝 x]
        fun x ↦ -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J (t • x)) :=
    ((continuous_const_smul t).continuousAt.eventually (hJ x hx)).mono fun y hy ↦ by
      simp only [hy]
  refine ⟨(hQ 0 (mem_closedBall_self (by norm_num))).eq_of_nhds.trans h.map_zero,
    fun x hx ↦ (h.differentiableAt x hx).congr_of_eventuallyEq (hQ x hx), fun x hx ↦ ?_,
    fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [(hQ x hx).fderiv_eq]
    exact h.norm_fderiv_le x hx
  · rw [(hQ x hx).fderiv_eq, (hQ y hy).fderiv_eq]
    exact h.lipschitz_fderiv x hx y hy
  · rw [(hJ x hx).self_of_nhds]
    exact h.structure_apply x hx

/-- If `A` carries `J(x)` to `J'(A x)`, then `J'(A x)` is the conjugate of `J(x)` by `A`. -/
private theorem conj_structure {A : F ≃L[ℂ] F'} {J : F → F →L[ℝ] F} {J' : F' → F' →L[ℝ] F'} {x : F}
    (hJ : ∀ v, J' (A x) (A v) = A (J x v)) :
    (A.restrictScalars' ℝ).conjContinuousAlgEquiv (J x) = J' (A x) := by
  ext v
  simp [← hJ]

/-- If `A` carries `J(x)` to `J'(A x)`, it carries the Beltrami coefficient of `J(x)` to that of
`J'(A x)`. -/
private theorem conj_neg_cayleyCoord {A : F ≃L[ℂ] F'} {J : F → F →L[ℝ] F}
    {J' : F' → F' →L[ℝ] F'} {x : F} (hJ : ∀ v, J' (A x) (A v) = A (J x v)) :
    (A.restrictScalars' ℝ).conjContinuousAlgEquiv
        (-cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J x)) =
      -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J' (A x)) := by
  rw [map_neg, map_cayleyCoord, ContinuousLinearEquiv.conjContinuousAlgEquiv_restrictScalars'_lsmul,
    conj_structure hJ]

/-- If `Q` vanishes at `0` and, on the ball of radius `4`, is differentiable with derivative bounded
by `η` and `η`-Lipschitz, then `T ∘ Q ∘ S` has these properties with the bound `C η`, for bounded
linear maps with `‖T‖ ≤ C` and `‖S‖ ≤ 1`. -/
private theorem comp_bounds {Q : F → F →L[ℝ] F} {T : (F →L[ℝ] F) →L[ℝ] F' →L[ℝ] F'}
    {S : F' →L[ℝ] F} {C η : ℝ} (hT : ‖T‖ ≤ C) (hS : ‖S‖ ≤ 1)
    (hd : ∀ x ∈ closedBall (0 : F) 4, DifferentiableAt ℝ Q x)
    (h1 : ∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ Q x‖ ≤ η)
    (h2 : ∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
      ‖fderiv ℝ Q x - fderiv ℝ Q y‖ ≤ η * ‖x - y‖) :
    (∀ x ∈ closedBall (0 : F') 4, DifferentiableAt ℝ (fun x ↦ T (Q (S x))) x) ∧
      (∀ x ∈ closedBall (0 : F') 4, ‖fderiv ℝ (fun x ↦ T (Q (S x))) x‖ ≤ C * η) ∧
      ∀ x ∈ closedBall (0 : F') 4, ∀ y ∈ closedBall (0 : F') 4,
        ‖fderiv ℝ (fun x ↦ T (Q (S x))) x - fderiv ℝ (fun x ↦ T (Q (S x))) y‖ ≤
          C * η * ‖x - y‖ := by
  have hSmem (x : F') (hx : x ∈ closedBall (0 : F') 4) : S x ∈ closedBall (0 : F) 4 :=
    mem_closedBall_zero_iff.2 (((S.le_of_opNorm_le hS x).trans_eq (one_mul _)).trans
      (mem_closedBall_zero_iff.1 hx))
  have hC : 0 ≤ C := T.opNorm_nonneg.trans hT
  have hη : 0 ≤ η :=
    (fderiv ℝ Q 0).opNorm_nonneg.trans (h1 0 (mem_closedBall_self (by norm_num)))
  have hd' (x : F') (hx : x ∈ closedBall (0 : F') 4) :
      HasFDerivAt (fun x ↦ T (Q (S x))) (T.comp ((fderiv ℝ Q (S x)).comp S)) x :=
    T.hasFDerivAt.comp x ((hd _ (hSmem x hx)).hasFDerivAt.comp x S.hasFDerivAt)
  have hbound (L : F →L[ℝ] F →L[ℝ] F) : ‖T.comp (L.comp S)‖ ≤ C * ‖L‖ :=
    (T.opNorm_comp_le _).trans (mul_le_mul hT ((L.opNorm_comp_le S).trans
      (mul_le_of_le_one_right (norm_nonneg L) hS)) (norm_nonneg (L.comp S)) hC)
  refine ⟨fun x hx ↦ (hd' x hx).differentiableAt, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [(hd' x hx).fderiv]
    exact (hbound _).trans (by gcongr; exact h1 _ (hSmem x hx))
  · rw [(hd' x hx).fderiv, (hd' y hy).fderiv, ← ContinuousLinearMap.comp_sub,
      ← ContinuousLinearMap.sub_comp, mul_assoc]
    refine (hbound _).trans ?_
    gcongr
    refine (h2 _ (hSmem x hx) _ (hSmem y hy)).trans ?_
    gcongr
    rw [← map_sub]
    exact (S.le_of_opNorm_le hS _).trans_eq (one_mul _)

/-- **Rescaling and changing coordinates.** Let `A` carry `J` to `J'`, with `‖A‖, ‖A⁻¹‖ ≤ M`. If
`J` is `η`-small after rescaling by `t`, then `J'` is `M² η`-small after rescaling by `s t`,
for every `s > 0` with `s M ≤ 1`. -/
private theorem RescaledSmall.map {A : F ≃L[ℂ] F'} {M : ℝ} (hA : ‖(A : F →L[ℂ] F')‖ ≤ M)
    (hA' : ‖(A.symm : F' →L[ℂ] F)‖ ≤ M) {J : F → F →L[ℝ] F} {J' : F' → F' →L[ℝ] F'}
    (hJ : ∀ x v, J' (A x) (A v) = A (J x v)) {η t s : ℝ} (h : RescaledSmall J η t) (hs : 0 < s)
    (hsM : s * M ≤ 1) : RescaledSmall J' (M ^ 2 * η) (s * t) := by
  set Q : F → F →L[ℝ] F := fun x ↦ -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J (t • x))
  set T : (F →L[ℝ] F) →L[ℝ] F' →L[ℝ] F' :=
    ContinuousLinearEquiv.toContinuousLinearMap
      (A.restrictScalars' ℝ).conjContinuousAlgEquiv.toContinuousLinearEquiv
  have hT_apply (U : F →L[ℝ] F) : T U = (A.restrictScalars' ℝ).conjContinuousAlgEquiv U := by
    simp [T]
  have hM : 0 ≤ M := (norm_nonneg _).trans hA
  have hT : ‖T‖ ≤ M ^ 2 := by
    refine T.opNorm_le_bound (by positivity) fun U ↦ ?_
    calc ‖T U‖ = ‖(A.restrictScalars' ℝ).conjContinuousAlgEquiv U‖ := by rw [hT_apply]
      _ ≤ ‖(A.restrictScalars' ℝ : F →L[ℝ] F')‖ * ‖U‖ *
          ‖((A.restrictScalars' ℝ).symm : F' →L[ℝ] F)‖ :=
          (A.restrictScalars' ℝ).norm_conjContinuousAlgEquiv_apply_le U
      _ ≤ M * ‖U‖ * M := by
          rw [ContinuousLinearEquiv.restrictScalars'_symm,
            ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars',
            ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars',
            ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_restrictScalars]
          gcongr
      _ = M ^ 2 * ‖U‖ := by ring
  -- `S x = s A⁻¹ x` has norm at most `1` and preserves the balls of radius `4`.
  set S : F' →L[ℝ] F := s • (A.symm : F' →L[ℂ] F).restrictScalars ℝ
  have hS : ‖S‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, ContinuousLinearMap.norm_restrictScalars]
    exact (mul_le_mul_of_nonneg_left hA' hs.le).trans hsM
  have hSmem (x : F') (hx : x ∈ closedBall (0 : F') 4) : S x ∈ closedBall (0 : F) 4 :=
    mem_closedBall_zero_iff.2 (((S.le_of_opNorm_le hS x).trans_eq (one_mul _)).trans
      (mem_closedBall_zero_iff.1 hx))
  have hAS (x : F') : A (t • S x) = (s * t) • x := by
    simp [S, LinearMapClass.map_smul_of_tower A, smul_smul, mul_comm s t]
  -- The coefficient of `J'` is `T ∘ Q ∘ S`.
  have hQ : (fun x ↦ -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J' ((s * t) • x))) =
      fun x ↦ T (Q (S x)) := funext fun x ↦ by
    rw [← hAS x, hT_apply, conj_neg_cayleyCoord (hJ _)]
  obtain ⟨hd, h1, h2⟩ := comp_bounds hT hS h.differentiableAt h.norm_fderiv_le
    h.lipschitz_fderiv
  refine ⟨?_, hQ ▸ hd, hQ ▸ h1, hQ ▸ h2, fun x hx ↦ ?_⟩
  · have h0 : Q 0 = 0 := h.map_zero
    rw [hQ]
    simp [h0]
  · obtain ⟨h₁, h₂⟩ := h.structure_apply _ (hSmem x hx)
    rw [← hAS x]
    refine ⟨fun w ↦ ?_, ?_⟩
    · obtain ⟨w, rfl⟩ := A.surjective w
      rw [hJ, hJ, h₁, map_neg]
    · have := h₂.map (A.restrictScalars' ℝ).conjContinuousAlgEquiv
      rwa [map_add, ContinuousLinearEquiv.conjContinuousAlgEquiv_restrictScalars'_lsmul,
        conj_structure (hJ _)] at this

/-- **Changing coordinates at a smaller scale.** Let `A` carry `J` to `J'`, with
`‖A‖, ‖A⁻¹‖ ≤ M`. If `J` is `η`-small after rescaling by `t₀`, then `J'` is `M² η`-small after
rescaling by every `t > 0` with `t ≤ t₀ / M`. -/
private theorem RescaledSmall.map_of_le_div {A : F ≃L[ℂ] F'} {M : ℝ}
    (hA : ‖(A : F →L[ℂ] F')‖ ≤ M) (hA' : ‖(A.symm : F' →L[ℂ] F)‖ ≤ M) {J : F → F →L[ℝ] F}
    {J' : F' → F' →L[ℝ] F'} (hJ : ∀ x v, J' (A x) (A v) = A (J x v)) {η t₀ t : ℝ}
    (h : RescaledSmall J η t₀) (ht : 0 < t) (htM : t ≤ t₀ / M) :
    RescaledSmall J' (M ^ 2 * η) t := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hA
  obtain ⟨ht₀, hM₀⟩ : 0 < t₀ ∧ 0 < M :=
    (div_pos_iff.1 (ht.trans_le htM)).resolve_right fun h ↦ absurd hM (not_le.2 h.2)
  have := h.map hA hA' hJ (div_pos ht ht₀)
    (by rw [div_mul_eq_mul_div, div_le_one ht₀]; exact (le_div_iff₀ hM₀).1 htM)
  rwa [div_mul_cancel₀ _ ht₀.ne'] at this

/-- A structure that is `η`-small after rescaling by `t` is so after rescaling by any smaller
positive factor. -/
private theorem RescaledSmall.anti {J : F → F →L[ℝ] F} {η t t' : ℝ} (h : RescaledSmall J η t)
    (ht' : 0 < t') (htt' : t' ≤ t) : RescaledSmall J η t' := by
  have h1 : ‖((ContinuousLinearEquiv.refl ℂ F : F ≃L[ℂ] F) : F →L[ℂ] F)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have := h.map_of_le_div (J' := J) h1 h1 (fun _ _ ↦ rfl) ht' (by rwa [div_one])
  rwa [one_pow, one_mul] at this

/-- **One rescaling serves all nearby parameters.** For a family of structures `J p`, jointly of
class `C^(n+2)` near `(p₀, 0)`, with `J p 0 = i` for `p` near `p₀` and `(J p x)² = -1` near
`(p₀, 0)`, and for `η > 0`, all structures with `p` near `p₀` are `η`-small after rescaling by
every sufficiently small `t > 0`, and `J` is `C^(n+2)` at the points `(p, t x)`, `‖x‖ ≤ 4`. -/
private theorem exists_pos_forall_rescaledSmall [CompleteSpace F] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E → F → F →L[ℝ] F} {p₀ : E} {n : ℕ}
    (hJ : ContDiffAt ℝ (n + 2) (uncurry J) (p₀, 0)) (hJ0 : ∀ᶠ p in 𝓝 p₀, ∀ v, J p 0 v = I • v)
    (hJJ : ∀ᶠ q in 𝓝 (p₀, (0 : F)), ∀ v, J q.1 q.2 (J q.1 q.2 v) = -v) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∃ t₀ > (0 : ℝ), ∀ t ∈ Ioc 0 t₀, ∀ p ∈ closedBall p₀ r, RescaledSmall (J p) η t ∧
      ∀ x ∈ closedBall (0 : F) 4, ContDiffAt ℝ (n + 2) (uncurry J) (p, t • x) := by
  obtain ⟨r, hr, t₀, ht₀, -, -, -, h, -⟩ := exists_rescaled_beltrami_family
    (hJ.of_le (by exact_mod_cast le_add_self)) hJ0 hJJ
    (s := {q | ContDiffAt ℝ (n + 2) (uncurry J) q})
    (hJ.eventually (by
      exact_mod_cast (by simp : ∀ m : ℕ, (m : WithTop ℕ∞) ≠ (⊤ : ℕ∞)) (n + 2))) hη
  refine ⟨r, hr, t₀, ht₀, fun t ht p hp ↦ ?_⟩
  obtain ⟨h0, hd, hA, hL, hs⟩ := h p hp
  refine ⟨RescaledSmall.anti ⟨h0, hd, hA, hL, fun x hx ↦ (hs x hx).2⟩ ht.1 ht.2, fun x hx ↦ ?_⟩
  -- `t x = t₀ ((t / t₀) x)` with `‖(t / t₀) x‖ ≤ 4`.
  have hx' : (t / t₀) • x ∈ closedBall (0 : F) 4 := by
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (div_pos ht.1 ht₀).le]
    exact (mul_le_of_le_one_left (norm_nonneg x) ((div_le_one ht₀).2 ht.2)).trans hx
  have := (hs _ hx').1
  rwa [mem_ofPred_eq, smul_smul, mul_div_cancel₀ _ ht₀.ne'] at this

/-- A single structure `J` of class `C²` near `0`, with `J(0) = i` and `J(x)² = -1` near `0`, is
`η`-small after rescaling by every sufficiently small `t > 0`. -/
private theorem exists_pos_forall_rescaledSmall_of_contDiffAt [CompleteSpace F]
    {J : F → F →L[ℝ] F} (hJ : ContDiffAt ℝ 2 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) {η : ℝ} (hη : 0 < η) :
    ∃ t₀ > (0 : ℝ), ∀ t ∈ Ioc 0 t₀, RescaledSmall J η t := by
  -- Regard `J` as a family over `ℝ` that does not depend on the parameter.
  obtain ⟨r, hr, t₀, ht₀, hsmall⟩ := exists_pos_forall_rescaledSmall (n := 0)
    (J := fun _ : ℝ ↦ J) (p₀ := 0)
    (by
      rw [Nat.cast_zero, zero_add]
      exact ContDiffAt.comp ((0 : ℝ), (0 : F)) (g := J) hJ contDiffAt_snd)
    (.of_forall fun _ ↦ hJ0) ((continuous_snd.tendsto ((0 : ℝ), (0 : F))).eventually hJJ) hη
  exact ⟨t₀, ht₀, fun t ht ↦ (hsmall t ht 0 (mem_closedBall_self hr.le)).1⟩

section FiniteDimensional

variable [FiniteDimensional ℂ F]

/-! ### Naturality -/

/-- The discs of two structures that are both `η`-small after rescaling by `t` and correspond to
each other under `A` at the points `t x`, `‖x‖ ≤ 2`, correspond to each other, for first jets `ξ`
and `A ξ` in the closed unit balls, with `η` depending only on `F` and a bound for `A` and
`A⁻¹`. -/
private theorem exists_pos_forall_pseudoholomorphicDisc_map (F : Type u) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] (M : ℝ) :
    ∃ η > 0, ∀ {F' : Type v} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
      (A : F ≃L[ℂ] F'), ‖(A : F →L[ℂ] F')‖ ≤ M → ‖(A.symm : F' →L[ℂ] F)‖ ≤ M →
      ∀ (J : F → F →L[ℝ] F) (J' : F' → F' →L[ℝ] F') (t : ℝ),
        RescaledSmall J η t → RescaledSmall J' η t →
        (∀ x ∈ closedBall (0 : F) 2, ∀ v, J' (A (t • x)) (A v) = A (J (t • x) v)) →
        ∀ ξ : F, ‖ξ‖ ≤ 1 → ‖A ξ‖ ≤ 1 →
          ∀ z, pseudoholomorphicDisc J' t (A ξ) z = A (pseudoholomorphicDisc J t ξ z) := by
  obtain ⟨η, hη, h⟩ := exists_pos_forall_beltramiDisc_apply_eq.{u, v} F M
  refine ⟨η, hη, fun A hA hA' J J' t hJ hJ' hJJ' ξ hξ hξ' z ↦ ?_⟩
  rw [pseudoholomorphicDisc, pseudoholomorphicDisc, LinearMapClass.map_smul_of_tower A,
    h A hA hA' _ _ hJ.map_zero hJ.differentiableAt hJ'.differentiableAt
      hJ.norm_fderiv_le hJ'.norm_fderiv_le hJ.lipschitz_fderiv hJ'.lipschitz_fderiv
      (fun x hx v ↦ ?_) ξ hξ hξ']
  rw [← LinearMapClass.map_smul_of_tower A, ← conj_neg_cayleyCoord (hJJ' x hx)]
  simp

/-- **Pseudoholomorphic discs are natural under complex-linear isomorphisms.** Let `J` be a field
of real endomorphisms of a finite-dimensional complex normed space `F`, of class `C²` near `0`, with
`J(0) = i` and `J(x)² = -1` near `0`, and let the complex-linear isomorphism `A : F ≃ F'` carry `J`
to `J'` near `0`: `J'(A x) (A v) = A (J(x) v)` for all `x` near `0` and all `v`. Then for every
sufficiently small rescaling factor `t > 0`, `A` carries the discs of `J` to those of `J'`: the disc
of `J'` with first jet `A ξ` is `A ∘ pseudoholomorphicDisc J t ξ`, whenever `‖ξ‖ ≤ 1` and
`‖A ξ‖ ≤ 1`. -/
theorem exists_pos_forall_pseudoholomorphicDisc_apply_eq [FiniteDimensional ℂ F']
    {J : F → F →L[ℝ] F} (hJ : ContDiffAt ℝ 2 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) (A : F ≃L[ℂ] F') {J' : F' → F' →L[ℝ] F'}
    (hJ' : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J' (A x) (A v) = A (J x v)) :
    ∃ t₀ > 0, ∀ t ∈ Ioc 0 t₀, ∀ ξ : F, ‖ξ‖ ≤ 1 → ‖A ξ‖ ≤ 1 →
      ∀ z, pseudoholomorphicDisc J' t (A ξ) z = A (pseudoholomorphicDisc J t ξ z) := by
  have := FiniteDimensional.completeSpace ℂ F
  set M := max 1 (max ‖(A : F →L[ℂ] F')‖ ‖(A.symm : F' →L[ℂ] F)‖)
  have hM : 1 ≤ M := le_max_left _ _
  have hA : ‖(A : F →L[ℂ] F')‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hA' : ‖(A.symm : F' →L[ℂ] F)‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨η, hη, h⟩ := exists_pos_forall_pseudoholomorphicDisc_map.{u, v} F M
  obtain ⟨t₀, ht₀, hJt⟩ := exists_pos_forall_rescaledSmall_of_contDiffAt hJ hJ0 hJJ
    (η := η / M ^ 2) (by positivity)
  have hηM : η / M ^ 2 ≤ η := div_le_self hη.le (one_le_pow₀ hM)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hJ'
  refine ⟨min (t₀ / M) (ε / (5 * M)), by positivity, fun t ht ↦ ?_⟩
  have htM : t ≤ t₀ / M := ht.2.trans (min_le_left _ _)
  have htε : t * (M * 4) < ε := by
    have := (le_div_iff₀ (by positivity)).1 (ht.2.trans (min_le_right _ _))
    nlinarith [mul_pos ht.1 (one_pos.trans_le hM)]
  -- The conjugate `J''` of `J` by `A` is small after rescaling, and agrees with `J'` near `0`.
  set J'' : F' → F' →L[ℝ] F' := fun y ↦
    (A.restrictScalars' ℝ).conjContinuousAlgEquiv (J (A.symm y))
  have hJ'' (x v : F) : J'' (A x) (A v) = A (J x v) := by simp [J'']
  have heq (y : F') (hy : A.symm y ∈ ball (0 : F) ε) : J' y = J'' y := by
    simpa [J''] using (conj_structure (hball _ hy)).symm
  have hsmall : RescaledSmall J'' η t :=
    ((hJt t₀ ⟨ht₀, le_rfl⟩).map_of_le_div hA hA' hJ'' ht.1 htM).mono
      (mul_div_cancel₀ _ (by positivity)).le
  refine h A hA hA' J J' t ((hJt t ⟨ht.1, htM.trans (div_le_self ht₀.le hM)⟩).mono hηM)
    (hsmall.congr fun y hy ↦ ?_) fun x hx ↦ hball _ ?_
  · refine (A.symm.continuous.continuousAt.eventually (isOpen_ball.mem_nhds ?_)).mono heq
    rw [LinearMapClass.map_smul_of_tower A.symm, mem_ball_zero_iff, norm_smul,
      Real.norm_of_nonneg ht.1.le]
    refine (mul_le_mul_of_nonneg_left ?_ ht.1.le).trans_lt htε
    exact ((A.symm : F' →L[ℂ] F).le_of_opNorm_le hA' y).trans
      (by gcongr; exact mem_closedBall_zero_iff.1 hy)
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le]
    refine (mul_le_mul_of_nonneg_left ?_ ht.1.le).trans_lt htε
    linarith [mem_closedBall_zero_iff.1 hx]

/-! ### The Cauchy–Riemann equation -/

/-- For a structure that is small after rescaling by `t`, the disc with first jet `‖ξ‖ ≤ 1` is `C¹`
on the disc of radius `t / 2`, has first jet `ξ` and solves the Cauchy–Riemann equation there, and
rotating the first jet rotates the parameter. -/
private theorem exists_pos_forall_pseudoholomorphicDisc_props (F : Type u) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] :
    ∃ η > 0, ∀ {J : F → F →L[ℝ] F} {t : ℝ}, 0 < t → RescaledSmall J η t → ∀ ξ : F, ‖ξ‖ ≤ 1 →
      ContDiffOn ℝ 1 (pseudoholomorphicDisc J t ξ) (ball 0 (t / 2)) ∧
      fderiv ℝ (pseudoholomorphicDisc J t ξ) 0 1 = ξ ∧
      (∀ z ∈ ball (0 : ℂ) (t / 2), fderiv ℝ (pseudoholomorphicDisc J t ξ) z 1 +
        J (pseudoholomorphicDisc J t ξ z) (fderiv ℝ (pseudoholomorphicDisc J t ξ) z I) = 0) ∧
      ∀ c : ℂ, ‖c‖ = 1 → ∀ z,
        pseudoholomorphicDisc J t (c • ξ) z = pseudoholomorphicDisc J t ξ (c * z) := by
  obtain ⟨η, hη, -, -, hdisc, -⟩ :=
    exists_pos_exists_conjWirtingerDeriv_eq_and_apply_smul_eq_and_norm_sub_le (F := F)
  refine ⟨η, hη, fun {J t} ht hJ ξ hξ ↦ ?_⟩
  obtain ⟨hprops, hrot⟩ := hdisc _ hJ.map_zero hJ.differentiableAt hJ.norm_fderiv_le
    hJ.lipschitz_fderiv
  have h42 : closedBall (0 : F) 2 ⊆ closedBall 0 4 := closedBall_subset_closedBall (by norm_num)
  obtain ⟨hC, h0, h1, hb, heq⟩ := hprops ξ hξ
  obtain ⟨huC, -, hu1, hu⟩ := rescaled_disc ht hC h0 h1 hb heq
    fun x hx ↦ hJ.structure_apply x (h42 hx)
  refine ⟨huC, hu1, fun z hz ↦ (hu z hz).2.2, fun c hc z ↦ ?_⟩
  rw [pseudoholomorphicDisc, pseudoholomorphicDisc, hrot (fun x hx ↦ neg_cayleyCoord_apply_I_smul
    (hJ.structure_apply x (h42 hx)).1) ξ hξ c hc, mul_smul_comm]

/-- **Pseudoholomorphic discs of a complex structure.** Let `J` be a field of real endomorphisms of
a finite-dimensional complex normed space `F`, of class `C²` near `0`, with `J(0) = i` and
`J(x)² = -1` near `0`. Then for every sufficiently small rescaling factor `t > 0` and every first
jet `‖ξ‖ ≤ 1`, the disc `u = pseudoholomorphicDisc J t ξ` is `C¹` on the disc of radius `t / 2`,
has first jet `∂ₛu(0) = ξ` and solves the Cauchy–Riemann equation `∂ₛu + J(u) ∂ₜu = 0` there; its
centre is `0` (`TauCeti.pseudoholomorphicDisc_apply_zero`). Rotating the first jet rotates the
parameter: `u_{c ξ}(z) = u_ξ(c z)` for `|c| = 1`. -/
theorem exists_pos_forall_pseudoholomorphicDisc_cauchyRiemann {J : F → F →L[ℝ] F}
    (hJ : ContDiffAt ℝ 2 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) :
    ∃ t₀ > 0, ∀ t ∈ Ioc 0 t₀, ∀ ξ : F, ‖ξ‖ ≤ 1 →
      ContDiffOn ℝ 1 (pseudoholomorphicDisc J t ξ) (ball 0 (t / 2)) ∧
      fderiv ℝ (pseudoholomorphicDisc J t ξ) 0 1 = ξ ∧
      (∀ z ∈ ball (0 : ℂ) (t / 2), fderiv ℝ (pseudoholomorphicDisc J t ξ) z 1 +
        J (pseudoholomorphicDisc J t ξ z) (fderiv ℝ (pseudoholomorphicDisc J t ξ) z I) = 0) ∧
      ∀ c : ℂ, ‖c‖ = 1 → ∀ z,
        pseudoholomorphicDisc J t (c • ξ) z = pseudoholomorphicDisc J t ξ (c * z) := by
  have := FiniteDimensional.completeSpace ℂ F
  obtain ⟨η, hη, h⟩ := exists_pos_forall_pseudoholomorphicDisc_props F
  obtain ⟨t₀, ht₀, hJt⟩ := exists_pos_forall_rescaledSmall_of_contDiffAt hJ hJ0 hJJ hη
  exact ⟨t₀, ht₀, fun t ht ↦ h ht.1 (hJt t ht)⟩

/-- **Smooth families of pseudoholomorphic discs.** Let the structures `J p`, for `p` in an open
subset `U` of a finite-dimensional space, be small after rescaling by `t` and such that
`(p, x) ↦ J p x` is of class `C^(n+2)`, `n ≠ 0`, at `(p, t x)` for `‖x‖ ≤ 4`. Then, for first
jets `‖ξ‖ < 1` and points `|z| < t / 2`, the discs are jointly `C¹` in the parameter, the first jet
and the point, and for a fixed point `C^n` in the parameter and the first jet. -/
private theorem exists_pos_forall_contDiffOn_pseudoholomorphicDisc (F : Type u)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] :
    ∃ η > 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {J : E → F → F →L[ℝ] F} {t : ℝ} {U : Set E} {n : ℕ}, 0 < t → IsOpen U → n ≠ 0 →
      (∀ p ∈ U, RescaledSmall (J p) η t) →
      (∀ p ∈ U, ∀ x ∈ closedBall (0 : F) 4, ContDiffAt ℝ (n + 2) (uncurry J) (p, t • x)) →
      ContDiffOn ℝ 1 (fun x : (E × F) × ℂ ↦ pseudoholomorphicDisc (J x.1.1) t x.1.2 x.2)
          ((U ×ˢ ball 0 1) ×ˢ ball 0 (t / 2)) ∧
        ∀ z ∈ ball (0 : ℂ) (t / 2),
          ContDiffOn ℝ n (fun q : E × F ↦ pseudoholomorphicDisc (J q.1) t q.2 z)
            (U ×ˢ ball 0 1) := by
  have := FiniteDimensional.completeSpace ℂ F
  obtain ⟨η, hη, -, -, hdisc, -, -, -, hsmooth⟩ :=
    exists_pos_exists_conjWirtingerDeriv_eq_and_apply_smul_eq_and_norm_sub_le (F := F)
  refine ⟨η, hη, fun {E} _ _ _ {J t U n} ht hU hn hJ hJs ↦ ?_⟩
  -- Read the parameters in coordinates `e : E ≃ P` with `P` in the universe of `F`.
  let e : E ≃L[ℝ] ULift.{u} (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans ContinuousLinearEquiv.ulift.symm
  have hQs : ∀ p ∈ U, ∀ x ∈ closedBall (0 : F) 4, ContDiffAt ℝ (n + 2)
      (uncurry fun p x ↦ -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J p (t • x))) (p, x) :=
    fun p hp x hx ↦ (((analyticAt_cayleyCoord (𝕜 := ℝ)
      ((hJ p hp).structure_apply x hx).2).contDiffAt.comp (p, t • x) (hJs p hp x hx)).comp
        (p, x) (contDiff_fst.prodMk (contDiff_snd.const_smul t)).contDiffAt).neg
  have hQb := fun p (hp : p ∈ U) ↦ And.intro (hJ p hp).map_zero
    (And.intro (hJ p hp).norm_fderiv_le (hJ p hp).lipschitz_fderiv)
  have hprops := fun p (hp : p ∈ U) ↦ (hdisc _ (hJ p hp).map_zero (hJ p hp).differentiableAt
    (hJ p hp).norm_fderiv_le (hJ p hp).lipschitz_fderiv).1
  refine ⟨contDiffOn_one_uncurry_rescaled_disc e hU ht hn hQs hQb
    (fun Q' p' ξ' hξ' ↦ hsmooth Q' p' ξ' n hn hξ') fun p hp ξ hξ ↦ (hprops p hp ξ hξ.le).1,
    fun z hz ↦ (contDiffOn_rescaled_disc e hU ht hQs hQb
      (fun Q' p' ξ' hξ' ↦ hsmooth Q' p' ξ' n hn hξ') (fun p hp ξ hξ z hz ↦ ?_) hz).1⟩
  obtain ⟨hC, h0, h1, hb, heq⟩ := hprops p hp ξ hξ.le
  exact ((rescaled_disc ht hC h0 h1 hb heq fun x hx ↦ (hJ p hp).structure_apply x
    (closedBall_subset_closedBall (by norm_num) hx)).2.2.2 z hz).2.1

/-- **Joint regularity of the discs of one structure.** If `J` is of class `C³` near `0`, with
`J(0) = i` and `J(x)² = -1` near `0`, then for every sufficiently small rescaling factor `t > 0` the
discs `u_ξ = pseudoholomorphicDisc J t ξ` are jointly `C¹` in the first jet and the point, for
`‖ξ‖ < 1` and `|z| < t / 2`. -/
theorem exists_pos_forall_contDiffOn_uncurry_pseudoholomorphicDisc {J : F → F →L[ℝ] F}
    (hJ : ContDiffAt ℝ 3 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) :
    ∃ t₀ > 0, ∀ t ∈ Ioc 0 t₀, ContDiffOn ℝ 1 (uncurry (pseudoholomorphicDisc J t))
      (ball 0 1 ×ˢ ball 0 (t / 2)) := by
  have := FiniteDimensional.completeSpace ℂ F
  obtain ⟨η, hη, h⟩ := exists_pos_forall_contDiffOn_pseudoholomorphicDisc F
  -- Regard `J` as a family over `ℝ` that does not depend on the parameter.
  obtain ⟨r, hr, t₀, ht₀, hsmall⟩ := exists_pos_forall_rescaledSmall (n := 1)
    (J := fun _ : ℝ ↦ J) (p₀ := 0)
    (by
      have h3 : ((1 : ℕ) : WithTop ℕ∞) + 2 = 3 := by norm_num
      rw [h3]
      exact ContDiffAt.comp ((0 : ℝ), (0 : F)) (g := J) hJ contDiffAt_snd)
    (.of_forall fun _ ↦ hJ0) ((continuous_snd.tendsto ((0 : ℝ), (0 : F))).eventually hJJ) hη
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  have hC := (h (J := fun _ : ℝ ↦ J) (U := ball 0 r) (n := 1) ht.1 isOpen_ball one_ne_zero
    (fun p hp ↦ (hsmall t ht p (ball_subset_closedBall hp)).1)
    fun p hp ↦ (hsmall t ht p (ball_subset_closedBall hp)).2).1
  have hι : ContDiff ℝ 1 fun q : F × ℂ ↦ (((0 : ℝ), q.1), q.2) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  exact hC.comp hι.contDiffOn fun q hq ↦ ⟨⟨mem_ball_self hr, hq.1⟩, hq.2⟩

/-- **Dependence of the derivatives of the discs on the first jet.** If `J` is of class `C²` near
`0`, with `J(0) = i` and `J(x)² = -1` near `0`, then for every sufficiently small rescaling factor
`t > 0` the derivatives of the discs with first jets `ξ` and `ξ'` differ, on the disc of radius
`t / 2`, by `w ↦ w (ξ - ξ')` up to an error of at most `‖ξ - ξ'‖ / 8`. -/
theorem exists_pos_forall_norm_fderiv_pseudoholomorphicDisc_sub_sub_le {J : F → F →L[ℝ] F}
    (hJ : ContDiffAt ℝ 2 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) :
    ∃ t₀ > 0, ∀ t ∈ Ioc 0 t₀, ∀ ξ ξ' : F, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) (t / 2),
      ‖fderiv ℝ (pseudoholomorphicDisc J t ξ) z - fderiv ℝ (pseudoholomorphicDisc J t ξ') z -
        (ContinuousLinearMap.id ℝ ℂ).smulRight (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖ := by
  have := FiniteDimensional.completeSpace ℂ F
  obtain ⟨η, hη, -, -, hdisc, -, -, hjet, -⟩ :=
    exists_pos_exists_conjWirtingerDeriv_eq_and_apply_smul_eq_and_norm_sub_le (F := F)
  obtain ⟨t₀, ht₀, hJt⟩ := exists_pos_forall_rescaledSmall_of_contDiffAt hJ hJ0 hJJ hη
  refine ⟨t₀, ht₀, fun t ht ξ ξ' hξ hξ' z hz ↦ ?_⟩
  have hJ' := hJt t ht
  -- The derivative of a rescaled disc is that of the Beltrami disc at the rescaled point.
  have hprops (ζ : F) (hζ : ‖ζ‖ ≤ 1) : t⁻¹ • z ∈ closedBall (0 : ℂ) 1 ∧
      fderiv ℝ (pseudoholomorphicDisc J t ζ) z = fderiv ℝ (beltramiDisc
        (fun x ↦ -cayleyCoord (ContinuousLinearMap.lsmul ℝ ℂ I) (J (t • x))) ζ) (t⁻¹ • z) := by
    obtain ⟨hC, h0, h1, hb, heq⟩ := (hdisc _ hJ'.map_zero hJ'.differentiableAt hJ'.norm_fderiv_le
      hJ'.lipschitz_fderiv).1 ζ hζ
    obtain ⟨h₁, h₂, -⟩ := (rescaled_disc ht.1 hC h0 h1 hb heq fun x hx ↦
      hJ'.structure_apply x (closedBall_subset_closedBall (by norm_num) hx)).2.2.2 z hz
    exact ⟨h₁, h₂⟩
  rw [(hprops ξ hξ).2, (hprops ξ' hξ').2]
  exact hjet _ hJ'.map_zero hJ'.differentiableAt hJ'.norm_fderiv_le hJ'.lipschitz_fderiv
    ξ ξ' hξ hξ' _ (hprops ξ hξ).1

/-- **Dependence of the discs on the first jet.** If `J` is of class `C²` near `0`, with `J(0) = i`
and `J(x)² = -1` near `0`, then for every sufficiently small rescaling factor `t > 0` the difference
of the discs with first jets `ξ` and `ξ'` is close to that of the complex lines: it differs from
`z ↦ z (ξ - ξ')` by at most `|z| ‖ξ - ξ'‖ / 8` on the disc of radius `t / 2`. In particular
`u_ξ(z) ≠ u_ξ'(z)` for `0 < |z| < t / 2` when `ξ ≠ ξ'`, where `u_ξ` is the disc with first jet
`ξ`. -/
theorem exists_pos_forall_norm_pseudoholomorphicDisc_sub_sub_le {J : F → F →L[ℝ] F}
    (hJ : ContDiffAt ℝ 2 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) :
    ∃ t₀ > 0, ∀ t ∈ Ioc 0 t₀, ∀ ξ ξ' : F, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) (t / 2),
      ‖pseudoholomorphicDisc J t ξ z - pseudoholomorphicDisc J t ξ' z - z • (ξ - ξ')‖ ≤
        8⁻¹ * ‖ξ - ξ'‖ * ‖z‖ := by
  obtain ⟨t₁, ht₁, h₁⟩ := exists_pos_forall_pseudoholomorphicDisc_cauchyRiemann hJ hJ0 hJJ
  obtain ⟨t₂, ht₂, h₂⟩ := exists_pos_forall_norm_fderiv_pseudoholomorphicDisc_sub_sub_le hJ hJ0 hJJ
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, fun t ht ξ ξ' hξ hξ' z hz ↦ ?_⟩
  -- The derivative of the difference is bounded by `‖ξ - ξ'‖ / 8`, and the difference vanishes
  -- at `0`, so the mean value inequality applies.
  set L := (ContinuousLinearMap.id ℝ ℂ).smulRight (ξ - ξ')
  have hd {ζ : F} (hζ : ‖ζ‖ ≤ 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (t / 2)) :
      HasFDerivAt (pseudoholomorphicDisc J t ζ) (fderiv ℝ (pseudoholomorphicDisc J t ζ) w) w :=
    (((h₁ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ ζ hζ).1.contDiffAt
      (isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero).hasFDerivAt
  have h := (convex_ball (0 : ℂ) (t / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w ↦ pseudoholomorphicDisc J t ξ w - pseudoholomorphicDisc J t ξ' w - L w)
    (C := 8⁻¹ * ‖ξ - ξ'‖)
    (fun w hw ↦ (((hd hξ hw).sub (hd hξ' hw)).sub L.hasFDerivAt).hasFDerivWithinAt)
    (h₂ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩ ξ ξ' hξ hξ')
    (mem_ball_self (half_pos ht.1)) hz
  simpa [L] using h

/-- **Complex lines as pseudoholomorphic discs.** If `J` is of class `C²` near `0`, with `J(0) = i`
and `J(x)² = -1` near `0`, then for every sufficiently small rescaling factor `t > 0` and every
first jet `‖ξ‖ ≤ 1`: if `J(z ξ) ξ = i ξ` for `|z| ≤ t`, so that the complex line `z ↦ z ξ` is
`J`-holomorphic there, then the disc of `J` with first jet `ξ` is this line. -/
theorem exists_pos_forall_pseudoholomorphicDisc_eq_smul {J : F → F →L[ℝ] F}
    (hJ : ContDiffAt ℝ 2 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) :
    ∃ t₀ > 0, ∀ t ∈ Ioc 0 t₀, ∀ ξ : F, ‖ξ‖ ≤ 1 →
      (∀ z ∈ closedBall (0 : ℂ) t, J (z • ξ) ξ = I • ξ) →
        ∀ z, pseudoholomorphicDisc J t ξ z = z • ξ := by
  have := FiniteDimensional.completeSpace ℂ F
  obtain ⟨η, hη, h⟩ := exists_pos_forall_beltramiDisc_eq_smul F
  obtain ⟨t₀, ht₀, hJt⟩ := exists_pos_forall_rescaledSmall_of_contDiffAt hJ hJ0 hJJ hη
  refine ⟨t₀, ht₀, fun t ht ξ hξ hline z ↦ ?_⟩
  have hJ' := hJt t ht
  rw [pseudoholomorphicDisc, h _ hJ'.map_zero hJ'.differentiableAt hJ'.norm_fderiv_le
    hJ'.lipschitz_fderiv ξ hξ fun w hw ↦ ?_]
  · rw [smul_assoc, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul]
  -- The Beltrami coefficient `(A + i)⁻¹ (i - A)` of `A = J(t w ξ)` kills `ξ`, as `A ξ = i ξ`.
  have hwξ : w • ξ ∈ closedBall (0 : F) 4 := by
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg w, norm_nonneg ξ]
  obtain ⟨hsq, hunit⟩ := hJ'.structure_apply _ hwξ
  have hA : J (t • w • ξ) ξ = I • ξ := by
    rw [← smul_assoc]
    refine hline _ (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_right ht.1.le (mem_closedBall_zero_iff.1 hw)
  have hkey := add_apply_neg_cayleyCoord hsq hunit ξ
  rw [hA, sub_self] at hkey
  refine (ContinuousLinearMap.isUnit_iff_bijective.1 hunit).injective ?_
  rw [map_zero, add_apply, ContinuousLinearMap.lsmul_apply, add_comm]
  exact hkey

end FiniteDimensional

end TauCeti
