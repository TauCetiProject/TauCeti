/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Unitization
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import TauCeti.Algebra.Algebra.Unitization
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Basic
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Contraction

/-!
# Unitization of completely positive contractions

A complex-linear map `φ : A → B` between possibly nonunital C⋆-algebras extends to the
unitizations `A⁺¹ → B⁺¹` by `λ + a ↦ t λ + φ a` for any scalar `t`. If `φ` is `n`-positive and
`‖φ p‖ ≤ t` for every positive contraction `p`, then the extension is `n`-positive. In
particular the unital extension `λ + a ↦ λ + φ a` of a completely positive contraction is a
unital completely positive map (Blackadar II.6.9.5).

The proof compresses a positive matrix `[λᵢⱼ + aᵢⱼ]` over `A⁺¹` by an increasing approximate unit
`e` of `A`. The compression `[e aᵢⱼ e + λᵢⱼ e²]` lies in `M_n(A)` and is positive, so its image
`[φ(e aᵢⱼ e) + λᵢⱼ φ(e²)]` is positive. Adding the positive matrix `[λᵢⱼ (t - φ(e²))]` gives
`[φ(e aᵢⱼ e) + t λᵢⱼ]`, which tends to `[φ(aᵢⱼ) + t λᵢⱼ]`.

Applied with `n = 2`, the unital Kadison–Schwarz bound for the extension shows that a `2`-positive
map with `‖φ p‖ ≤ t` on positive contractions satisfies `‖φ a‖ ≤ t ‖a‖`. Hence the norm of a
continuous `2`-positive map is the limit of `‖φ e‖` along any increasing approximate unit `e`
(Blackadar II.6.9.5), the nonunital form of `‖φ‖ = ‖φ 1‖`.

## Main declarations

* `TauCeti.IsNPositive.unitizationLinearMap`: the extension `Unitization.linearMap t φ`,
  `λ + a ↦ t λ + φ a`, of an `n`-positive map that is bounded by `t` on positive contractions is
  `n`-positive.
* `TauCeti.IsNPositive.norm_apply_le_of_forall_nonneg`: a `2`-positive map bounded by `t` on
  positive contractions is bounded by `t`.
* `TauCeti.IsNPositive.tendsto_norm_nhds_opNorm`: for a continuous `2`-positive map `ψ`,
  `‖ψ e‖ → ‖ψ‖` along an increasing approximate unit, with the class version
  `CompletelyPositiveMapClass.tendsto_norm_nhds_opNorm_ofClass`.
* `CompletelyPositiveMap.unitization`: the unital completely positive extension `A⁺¹ →CP B⁺¹` of
  a completely positive contraction.
* `CompletelyPositiveMap.norm_unitization_apply_le`: the unital extension of a completely positive
  contraction is a contraction.
* `CompletelyPositiveMap.unitization_id`, `CompletelyPositiveMap.unitization_comp`: unital extension
  preserves identities and commutes with composition.
* `CompletelyPositiveMap.unitalExtension`: the unital completely positive extension
  `A⁺¹ →CP B` when the target is already unital.
* `CompletelyPositiveMap.unitalExtension_unique`: this is the unique unital completely positive
  map agreeing with the original map on the embedded algebra.
* `CompletelyPositiveMap.unitizationCompression`: for `e ∈ A`, the completely positive compression
  `x ↦ e⋆ x e` of `A⁺¹` into the ideal `A`, a contraction when `e` is
  (`CompletelyPositiveMap.norm_unitizationCompression_apply_le`).
* `CompletelyPositiveMap.unitizationConjStar`: for `u ∈ B⁺¹`, the completely positive conjugation
  `b ↦ u b u⋆` of the ideal `B`. If `v v⋆ + w w⋆ = 1`, then `a ↦ v ψ(a) v⋆ + w φ(a) w⋆` is a
  contraction when `ψ` and `φ` are
  (`CompletelyPositiveMap.norm_unitizationConjStar_comp_add_apply_le`).

## References

* B. Blackadar, *Operator Algebras*, II.6.9.5.
-/

public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder

namespace TauCeti

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- The extension `λ + a ↦ t λ + φ a` of an `n`-positive map `φ` with `‖φ p‖ ≤ t` for every
positive contraction `p` is `n`-positive. -/
theorem IsNPositive.unitizationLinearMap {n : ℕ} {φ : A →ₗ[ℂ] B} (hφ : IsNPositive n φ) {t : ℝ}
    (ht : ∀ p, 0 ≤ p → ‖p‖ ≤ 1 → ‖φ p‖ ≤ t) : IsNPositive n (Unitization.linearMap (t : ℂ) φ) := by
  refine isNPositive_iff.mpr fun M hM => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isNPositive_iff.mp (isNPositive_zero _) M hM
  have hcont : Continuous φ := hφ.continuous hn
  have hl := CStarAlgebra.increasingApproximateUnit A
  refine CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun w => ?_
  have hlim : Tendsto (fun e => ∑ i, ∑ j, star (w i) *
      (Unitization.inl (t * (M i j).fst) + (φ (e * (M i j).snd * e) : B⁺¹)) * w j)
      (CStarAlgebra.approximateUnit A)
      (𝓝 (∑ i, ∑ j, star (w i) * (M.map (Unitization.linearMap (t : ℂ) φ)) i j * w j)) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    rw [CStarMatrix.map_apply, Unitization.linearMap_apply]
    refine ((tendsto_const_nhds.add ?_).const_mul _).mul_const _
    exact (Unitization.continuous_inr.comp hcont).tendsto _ |>.comp (hl.tendsto_mul_self _)
  refine ge_of_tendsto hlim ?_
  filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he0 he1
  have hee0 : 0 ≤ e * e := he0.isSelfAdjoint.mul_self_nonneg
  have hee : 0 ≤ φ (e * e) := hφ.map_nonneg hn hee0
  have hc : 0 ≤ Unitization.inl (t : ℂ) - (φ (e * e) : B⁺¹) := by
    have h2 : ‖φ (e * e)‖ ≤ t := ht _ hee0 ((norm_mul_le _ _).trans (by nlinarith [norm_nonneg e]))
    have hinl : Unitization.inl (t : ℂ) = algebraMap ℝ B⁺¹ t := by
      simp [Unitization.algebraMap_eq_inl_comp]
    rw [sub_nonneg, hinl]
    exact (CStarAlgebra.norm_le_iff_le_algebraMap _ ((norm_nonneg _).trans h2)
      (Unitization.inr_nonneg_iff ℂ |>.mpr hee)).mp (by rwa [Unitization.norm_inr])
  have hcomp := CStarMatrix.star_left_conjugate_unitization_nonneg hM e
  rw [he0.star_eq] at hcomp
  have hy := hφ.map_cstarMatrix_nonneg hcomp
  have hy' := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
    (CompletelyPositiveMapClass.map_cstarMatrix_nonneg'
      (Unitization.inrNonUnitalStarAlgHom ℂ B) n _ hy) w
  -- the scalar matrix `[λᵢⱼ]` is the positive image of `M` under `Unitization.fstStarAlgHom`
  have hz := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (CStarMatrix.ofMatrix_smul_nonneg
    (CompletelyPositiveMapClass.map_cstarMatrix_nonneg' (Unitization.fstStarAlgHom ℂ A) n M hM)
    hc) w
  convert add_nonneg hy' hz using 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_mul, ← mul_add]
  congr 2
  ext <;> simp [map_add, map_smul, Unitization.inl_mul, mul_comm]

/-- A `2`-positive map with `‖φ p‖ ≤ t` for every positive contraction `p` satisfies
`‖φ a‖ ≤ t ‖a‖`. -/
theorem IsNPositive.norm_apply_le_of_forall_nonneg {φ : A →ₗ[ℂ] B} (hφ : IsNPositive 2 φ)
    {t : ℝ} (ht : ∀ p, 0 ≤ p → ‖p‖ ≤ 1 → ‖φ p‖ ≤ t) (a : A) : ‖φ a‖ ≤ t * ‖a‖ := by
  have h0 : 0 ≤ t := by simpa using ht 0 le_rfl (by simp)
  simpa [Unitization.norm_inr, ← Unitization.algebraMap_eq_inl, norm_algebraMap',
    abs_of_nonneg h0] using (hφ.unitizationLinearMap ht).norm_apply_le (a : A⁺¹)

/-- The norm of a continuous `2`-positive map `ψ` is the limit of `‖ψ e‖` along any increasing
approximate unit. -/
theorem IsNPositive.tendsto_norm_nhds_opNorm {ψ : A →L[ℂ] B} (hψ : IsNPositive 2 (ψ : A →ₗ[ℂ] B))
    {l : Filter A} (hl : l.IsIncreasingApproximateUnit) :
    Tendsto (fun e => ‖ψ e‖) l (𝓝 ‖ψ‖) := by
  refine tendsto_order.mpr ⟨fun s hs => ?_, fun s hs => ?_⟩
  · -- some positive contraction `p` has `s < ‖ψ p‖`, and `‖ψ (e p e)‖ ≤ ‖ψ e‖`
    obtain ⟨p, hp0, hp1, hp⟩ : ∃ p, 0 ≤ p ∧ ‖p‖ ≤ 1 ∧ s < ‖ψ p‖ := by
      by_contra! h
      have hs0 : 0 ≤ s := by simpa using h 0 le_rfl (by simp)
      exact hs.not_ge <| ContinuousLinearMap.opNorm_le_bound _ hs0
        (hψ.norm_apply_le_of_forall_nonneg h)
    have hlim : Tendsto (fun e => ‖ψ (e * p * e)‖) l (𝓝 ‖ψ p‖) :=
      ((continuous_norm.comp ψ.continuous).tendsto p).comp (hl.tendsto_mul_self p)
    filter_upwards [hlim.eventually (lt_mem_nhds hp), hl.eventually_nonneg, hl.eventually_norm]
      with e he he0 he1
    refine he.trans_le ?_
    simpa [hψ.toPositiveLinearMap_apply] using
      CStarAlgebra.norm_le_norm_of_le_of_nonneg
        (OrderHomClass.mono (hψ.toPositiveLinearMap two_pos)
          (CStarAlgebra.mul_mul_le_of_nonneg_of_norm_le_one he0 he1 hp0.isSelfAdjoint hp1))
        (_root_.map_nonneg (hψ.toPositiveLinearMap two_pos)
          (he0.isSelfAdjoint.conjugate_nonneg hp0))
  · filter_upwards [hl.eventually_norm] with e he
    exact (ψ.unit_le_opNorm e he).trans_lt hs

end TauCeti

namespace CompletelyPositiveMapClass

open TauCeti

variable {A B F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [FunLike F A B]
  [LinearMapClass F ℂ A B] [CompletelyPositiveMapClass F A B]

/-- The norm of a completely positive map, made continuous by
`PositiveContinuousLinearMap.ofClass`, is the limit of `‖φ e‖` along any increasing approximate
unit. -/
theorem tendsto_norm_nhds_opNorm_ofClass (φ : F) {l : Filter A}
    (hl : l.IsIncreasingApproximateUnit) :
    Tendsto (fun e => ‖φ e‖) l
      (𝓝 ‖((PositiveContinuousLinearMap.ofClass φ : A →P[ℂ] B) : A →L[ℂ] B)‖) :=
  (isNPositive φ 2).tendsto_norm_nhds_opNorm hl

end CompletelyPositiveMapClass

namespace CompletelyPositiveMap

open TauCeti

section

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- The unital extension `λ + a ↦ λ + φ a` of a completely positive contraction `φ : A → B` is a
unital completely positive map `A⁺¹ →CP B⁺¹`. -/
noncomputable def unitization (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) : A⁺¹ →CP B⁺¹ :=
  ofIsNPositive (Unitization.linearMap 1 φ.toLinearMap) fun n => by
    simpa using (φ.isNPositive n).unitizationLinearMap (t := 1) fun p _ hp => (hφ p).trans hp

/-- The underlying linear map of `φ.unitization hφ` is `Unitization.linearMap 1 φ`. -/
theorem toLinearMap_unitization (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) :
    (φ.unitization hφ).toLinearMap = Unitization.linearMap 1 φ.toLinearMap := by
  ext x <;> simp [unitization]

theorem unitization_apply (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (x : A⁺¹) :
    φ.unitization hφ x = Unitization.inl x.fst + (φ x.snd : B⁺¹) := by
  simp [unitization, Unitization.linearMap_apply]

@[simp]
theorem fst_unitization (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (x : A⁺¹) :
    (φ.unitization hφ x).fst = x.fst := by
  simp [unitization_apply]

@[simp]
theorem snd_unitization (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (x : A⁺¹) :
    (φ.unitization hφ x).snd = φ x.snd := by
  simp [unitization_apply]

@[simp]
theorem unitization_apply_inr (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (a : A) :
    φ.unitization hφ (a : A⁺¹) = (φ a : B⁺¹) := by
  simp [unitization_apply]

/-- The unital extension is the identity on scalars. -/
@[simp]
theorem unitization_apply_inl (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (c : ℂ) :
    φ.unitization hφ (Unitization.inl c) = Unitization.inl c := by
  simp [unitization_apply]

@[simp]
theorem unitization_apply_one (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) :
    φ.unitization hφ 1 = 1 := by
  simp [unitization_apply]

/-- The unital extension of a completely positive contraction is a contraction. -/
theorem norm_unitization_apply_le (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (x : A⁺¹) :
    ‖φ.unitization hφ x‖ ≤ ‖x‖ :=
  (CompletelyPositiveMapClass.norm_map_one_le_one_iff _).1
    (by rw [unitization_apply_one]; exact CStarRing.norm_one_le) x

/-- The unital extension of the identity is the identity. -/
@[simp]
theorem unitization_id (h : ∀ a, ‖CompletelyPositiveMap.id A a‖ ≤ ‖a‖) :
    (CompletelyPositiveMap.id A).unitization h = CompletelyPositiveMap.id A⁺¹ := by
  ext x <;> simp

/-- The unital extension of a composite is the composite of the unital extensions. -/
theorem unitization_comp (φ : A →CP B) (ψ : B →CP C) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (hψ : ∀ b, ‖ψ b‖ ≤ ‖b‖) (h : ∀ a, ‖ψ.comp φ a‖ ≤ ‖a‖) :
    (ψ.comp φ).unitization h = (ψ.unitization hψ).comp (φ.unitization hφ) := by
  ext x <;> simp

end

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- The extension `λ + a ↦ λ • 1 + φ a` of a completely positive contraction to the unitization
of its domain, with values in its original unital target. -/
noncomputable def unitalExtension (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) : A⁺¹ →CP B :=
  (CompletelyPositiveMap.ofClass
    (Unitization.starLift (NonUnitalStarAlgHom.id ℂ B))).comp (φ.unitization hφ)

/-- The extension sends the scalar coordinate to a scalar multiple of the target unit. -/
@[simp]
theorem unitalExtension_apply (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (x : A⁺¹) :
    φ.unitalExtension hφ x = x.fst • 1 + φ x.snd := by
  simp [unitalExtension, Unitization.starLift_apply_apply, Algebra.algebraMap_eq_smul_one]

/-- The extension agrees with the original map on the embedded algebra. -/
theorem unitalExtension_apply_inr (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (a : A) :
    φ.unitalExtension hφ (a : A⁺¹) = φ a := by
  simp

/-- The extension sends the unit to the unit. -/
theorem unitalExtension_apply_one (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) :
    φ.unitalExtension hφ 1 = 1 := by
  simp

/-- A unital completely positive map agreeing with `φ` on the embedded algebra is its unital
extension. -/
theorem unitalExtension_unique (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    {ψ : A⁺¹ →CP B} (hψ : ψ 1 = 1) (hφψ : ∀ a : A, ψ (a : A⁺¹) = φ a) :
    ψ = φ.unitalExtension hφ := by
  apply toLinearMap_injective
  apply Unitization.linearMap_ext
  · intro c
    simp only [coe_toLinearMap]
    have hc : Unitization.inl c = c • (1 : A⁺¹) := by
      simp [← Unitization.inl_one, ← Unitization.inl_smul]
    rw [hc, map_smul, map_smul, hψ, unitalExtension_apply_one]
  · intro a
    simp only [coe_toLinearMap]
    rw [unitalExtension_apply_inr, hφψ]

/-- The extension is contractive for the unitization norm. -/
theorem norm_unitalExtension_apply_le (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (x : A⁺¹) :
    ‖φ.unitalExtension hφ x‖ ≤ ‖x‖ :=
  (CompletelyPositiveMapClass.norm_map_one_le_one_iff _).mp
    (by simpa only [unitalExtension_apply_one] using (CStarRing.norm_one_le (E := B))) x

/-- The multiplicativity defect of the extension is the defect of the original map on the
algebra coordinates. -/
theorem unitalExtension_map_mul_sub (φ : A →CP B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (x y : A⁺¹) :
    φ.unitalExtension hφ (x * y) - φ.unitalExtension hφ x * φ.unitalExtension hφ y =
      φ (x.snd * y.snd) - φ x.snd * φ y.snd := by
  simp only [unitalExtension_apply, Unitization.fst_mul, Unitization.snd_mul,
    map_add, map_smul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_add, smul_smul, mul_comm]
  abel

section Compression

open Unitization

/-- For `e ∈ A`, the compression `x ↦ e⋆ x e` of the unitization `A⁺¹` into `A`, as a completely
positive map: the products `e⋆ x e` lie in the ideal `A` of `A⁺¹`, and compressing a positive
matrix over `A⁺¹` gives a positive matrix over `A`
(`CStarMatrix.star_left_conjugate_unitization_nonneg`). -/
noncomputable def unitizationCompression (e : A) : A⁺¹ →CP A where
  toLinearMap := sndHom ℂ ℂ A ∘ₗ LinearMap.mulLeftRight ℂ (star (e : A⁺¹), (e : A⁺¹))
  map_cstarMatrix_nonneg' k M hM := by
    convert CStarMatrix.star_left_conjugate_unitization_nonneg hM e using 1
    ext i j
    simp [add_mul, smul_mul_assoc, add_comm]

theorem unitizationCompression_apply (e : A) (x : A⁺¹) :
    unitizationCompression e x = (star (e : A⁺¹) * x * e).snd :=
  (rfl)

@[simp]
theorem unitizationCompression_apply_inr (e a : A) :
    unitizationCompression e (a : A⁺¹) = star e * a * e := by
  simp [unitizationCompression_apply, ← inr_star, ← inr_mul]

/-- For a contraction `e`, the compression `x ↦ e⋆ x e` is a contraction. -/
theorem norm_unitizationCompression_apply_le {e : A} (he : ‖e‖ ≤ 1) (x : A⁺¹) :
    ‖unitizationCompression e x‖ ≤ ‖x‖ := by
  rw [← norm_inr (𝕜 := ℂ), unitizationCompression_apply, inr_snd_of_fst_eq_zero (by simp)]
  calc ‖star (e : A⁺¹) * x * e‖ ≤ ‖star (e : A⁺¹)‖ * ‖x‖ * ‖(e : A⁺¹)‖ := norm_mul₃_le
    _ ≤ 1 * ‖x‖ * 1 := by
      gcongr <;> simpa [norm_star, norm_inr] using he
    _ = ‖x‖ := by ring

end Compression

section Conjugation

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- For `u` in the unitization `B⁺¹`, the conjugation `b ↦ u b u⋆` of the ideal `B`, as a completely
positive map `B →CP B`. -/
noncomputable def unitizationConjStar (u : B⁺¹) : B →CP B :=
  ofIsNPositive
    { toFun := u.conjStar
      map_add' := u.conjStar_add
      map_smul' := u.conjStar_smul } fun n => by
    refine IsNPositive.of_comp (Φ := Unitization.inrNonUnitalStarAlgHom ℂ B)
      Unitization.inr_injective ?_
    convert ((conj (star u)).comp (.ofClass (Unitization.inrNonUnitalStarAlgHom ℂ B))).isNPositive n
      using 1
    ext x <;> simp

@[simp] theorem unitizationConjStar_apply (u : B⁺¹) (b : B) :
    unitizationConjStar u b = u.conjStar b := by
  simp [unitizationConjStar]

/-- If `v v⋆ + w w⋆ ≤ 1` in `B⁺¹`, then `a ↦ v ψ(a) v⋆ + w φ(a) w⋆` is a contraction for all
completely positive contractions `ψ` and `φ`. -/
theorem norm_unitizationConjStar_comp_add_apply_le {v w : B⁺¹} (h : v * star v + w * star w ≤ 1)
    {ψ φ : A →CP B} (hψ : ∀ a, ‖ψ a‖ ≤ ‖a‖) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (a : A) :
    ‖((unitizationConjStar v).comp ψ + (unitizationConjStar w).comp φ) a‖ ≤ ‖a‖ := by
  set θ := (unitizationConjStar v).comp ψ + (unitizationConjStar w).comp φ
  have := (θ.isNPositive 2).norm_apply_le_of_forall_nonneg (t := 1) (fun p hp hp1 => ?_) a
  · simpa using this
  have key (χ : A →CP B) (hχ : ∀ a, ‖χ a‖ ≤ ‖a‖) (u : B⁺¹) :
      ((u.conjStar (χ p) : B) : B⁺¹) ≤ u * star u := by
    have h0 : 0 ≤ (χ p : B⁺¹) := Unitization.inr_nonneg_iff ℂ |>.mpr (map_nonneg χ hp)
    have h1 : (χ p : B⁺¹) ≤ 1 := by
      rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ h0, Unitization.norm_inr]
      exact (hχ p).trans hp1
    simpa using star_right_conjugate_le_conjugate h1 u
  have hp0 : 0 ≤ θ p := map_nonneg θ hp
  rw [coe_toLinearMap, ← Unitization.norm_inr (𝕜 := ℂ),
    CStarAlgebra.norm_le_one_iff_of_nonneg _ (Unitization.inr_nonneg_iff ℂ |>.mpr hp0)]
  refine le_trans ?_ h
  simpa [θ, Unitization.inr_add] using add_le_add (key ψ hψ v) (key φ hφ w)

end Conjugation

end CompletelyPositiveMap
