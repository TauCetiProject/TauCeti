/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Basic
public import TauCeti.Analysis.CStarAlgebra.Homotopy.KTheory
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Sum
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Orthogonal
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Orientation reversal on the K-theory of suspensions

A continuous map `γ : I → I` of the unit interval sending each endpoint to an endpoint induces a
`⋆`-endomorphism `f ↦ f ∘ γ` of the suspension `SA = CStarSuspension A`, viewed as the loops
`I → A` vanishing at `0` and `1` (`TauCeti.CStarSuspension.reparam`). Reparametrizations along a
homotopy of such maps are homotopic (`TauCeti.CStarSuspension.reparamHomotopy`), so they induce
the same maps on `K₀(SA)` and `K₁(SA)`.

The orientation reversal `TauCeti.CStarSuspension.symmEquiv`, `f ↦ (t ↦ f (1 - t))`, is the
reparametrization along `t ↦ 1 - t`, and it acts on `K₀(SA)` by negation and on `K₁(SA)` by
inversion (`TauCeti.CStarSuspension.unitizationKZero_map_symmEquiv`,
`TauCeti.CStarSuspension.unitizationKOne_map_symmEquiv`). The proof deforms the identity and the
reversal to the reparametrizations along `a(t) = min(1, 2t)` and `b(t) = min(1, 2 - 2t)`, which
have orthogonal ranges in `SA` and add up to the reparametrization along `t ↦ 1 - |1 - 2t|`; the
latter contracts to the zero map. On K-theory an orthogonal sum induces the sum of the two maps
(`TauCeti.UnitizationKZero.map_apply_eq_add_of_orthogonal`,
`TauCeti.UnitizationKOne.map_apply_eq_mul_of_mul_eq_zero`), so `[u] · [u ∘ (1 - ·)] = 1` in
`K₁(SA)`, and similarly in `K₀(SA)`.

On the double suspension `S²A`, exchanging the two suspension coordinates is homotopic to reversing
one of them (`TauCeti.CStarSuspension.flipStarAlgEquiv_homotopic_symmEquiv`): in the coordinate
`z ∈ ℂ` of `TauCeti.CStarSuspension.doubleEquivComplex` both are reflections of the plane, which are
joined by rotations. So the exchange also acts by `-1` on the K-theory of `S²A`.

## Main declarations

* `TauCeti.CStarSuspension.reparamHomotopy`: the homotopy between the reparametrizations along the
  two ends of a homotopy of maps of the unit interval.
* `TauCeti.CStarSuspension.unitizationKZero_map_symmEquiv`,
  `TauCeti.CStarSuspension.unitizationKOne_map_symmEquiv`: orientation reversal acts by negation on
  `K₀(SA)` and by inversion on `K₁(SA)`.
* `TauCeti.CStarSuspension.unitizationKZero_map_flipStarAlgEquiv`,
  `TauCeti.CStarSuspension.unitizationKOne_map_flipStarAlgEquiv`: exchanging the two suspension
  coordinates acts by negation on `K₀(S²A)` and by inversion on `K₁(S²A)`.
-/

public section

noncomputable section

open Filter Set unitInterval
open scoped CStarAlgebra ComplexConjugate

namespace TauCeti

namespace CStarSuspension

variable {A : Type*} [NonUnitalCStarAlgebra A]

section Reparam

variable (A) in
/-- The homotopy of `⋆`-endomorphisms of `SA` given by reparametrizing along each stage
`Γ.curry s` of a homotopy `Γ` of maps sending `0` and `1` to endpoints. -/
def reparamHomotopy (Γ : C(I × I, I))
    (h0 : ∀ s, Γ.curry s 0 = 0 ∨ Γ.curry s 0 = 1)
    (h1 : ∀ s, Γ.curry s 1 = 0 ∨ Γ.curry s 1 = 1) :
    NonUnitalStarAlgHom.Homotopy (reparam A (Γ.curry 0) (h0 0) (h1 0))
      (reparam A (Γ.curry 1) (h0 1) (h1 1)) where
  toHom := ContinuousMap.nonUnitalStarAlgHomOfPointwise
    (fun f ↦ ⟨fun s ↦ reparam A (Γ.curry s) (h0 s) (h1 s) f,
      isometry_toUnitIntervalMap.isEmbedding.isInducing.continuous_iff.2 <| by
        simpa only [Function.comp_def, toUnitIntervalMap_reparam] using
          (ContinuousMap.continuous_postcomp (toUnitIntervalMap f)).comp Γ.curry.continuous⟩)
    fun s ↦ ⟨reparam A (Γ.curry s) (h0 s) (h1 s), fun _ ↦ rfl⟩
  toHom_apply_zero _ := by rw [ContinuousMap.nonUnitalStarAlgHomOfPointwise_apply]; rfl
  toHom_apply_one _ := by rw [ContinuousMap.nonUnitalStarAlgHomOfPointwise_apply]; rfl

/-- At time `s`, `reparamHomotopy` sends `f` to its reparametrization along `Γ.curry s`. -/
@[simp]
theorem reparamHomotopy_toHom_apply (Γ : C(I × I, I))
    (h0 : ∀ s, Γ.curry s 0 = 0 ∨ Γ.curry s 0 = 1)
    (h1 : ∀ s, Γ.curry s 1 = 0 ∨ Γ.curry s 1 = 1) (f : CStarSuspension A) (s : I) :
    (reparamHomotopy A Γ h0 h1).toHom f s = reparam A (Γ.curry s) (h0 s) (h1 s) f := by
  rw [reparamHomotopy, ContinuousMap.nonUnitalStarAlgHomOfPointwise_apply]; rfl

/-- The stage of `reparamHomotopy` at time `s` is the reparametrization along `Γ.curry s`. -/
@[simp]
theorem eval_reparamHomotopy (Γ : C(I × I, I))
    (h0 : ∀ s, Γ.curry s 0 = 0 ∨ Γ.curry s 0 = 1)
    (h1 : ∀ s, Γ.curry s 1 = 0 ∨ Γ.curry s 1 = 1) (s : I) :
    (reparamHomotopy A Γ h0 h1).eval s = reparam A (Γ.curry s) (h0 s) (h1 s) := by
  ext f
  simp

end Reparam

section Orientation

/-- The homotopy `(s, t) ↦ min(1, (2 - s) t)` from `t ↦ min(1, 2t)` to the identity. -/
private def homotopyLeft : C(I × I, I) :=
  ⟨fun p ↦ projIcc (0 : ℝ) 1 zero_le_one ((2 - p.1) * p.2),
    continuous_projIcc.comp (by fun_prop)⟩

/-- The homotopy `(s, t) ↦ min(1, (2 - s)(1 - t))` from `t ↦ min(1, 2 - 2t)` to
`t ↦ 1 - t`. -/
private def homotopyRight : C(I × I, I) :=
  ⟨fun p ↦ projIcc (0 : ℝ) 1 zero_le_one ((2 - p.1) * (1 - p.2)),
    continuous_projIcc.comp (by fun_prop)⟩

/-- The homotopy `(s, t) ↦ (1 - s)(1 - |1 - 2t|)` from `t ↦ 1 - |1 - 2t|` to `0`. -/
private def homotopyTent : C(I × I, I) :=
  ⟨fun p ↦ projIcc (0 : ℝ) 1 zero_le_one ((1 - (p.1 : ℝ)) * (1 - |1 - 2 * (p.2 : ℝ)|)),
    continuous_projIcc.comp (by fun_prop)⟩

private theorem homotopyLeft_apply (p : I × I) :
    homotopyLeft p = projIcc (0 : ℝ) 1 zero_le_one ((2 - p.1) * p.2) :=
  (rfl)

private theorem homotopyRight_apply (p : I × I) :
    homotopyRight p = projIcc (0 : ℝ) 1 zero_le_one ((2 - p.1) * (1 - p.2)) :=
  (rfl)

private theorem homotopyTent_apply (p : I × I) :
    homotopyTent p =
      projIcc (0 : ℝ) 1 zero_le_one ((1 - (p.1 : ℝ)) * (1 - |1 - 2 * (p.2 : ℝ)|)) :=
  (rfl)

private theorem homotopyLeft_zero (s : I) :
    homotopyLeft.curry s 0 = 0 ∨ homotopyLeft.curry s 0 = 1 :=
  .inl <| by
    rw [ContinuousMap.curry_apply, homotopyLeft_apply]
    exact projIcc_of_le_left _ (by simp)

private theorem homotopyLeft_one (s : I) :
    homotopyLeft.curry s 1 = 0 ∨ homotopyLeft.curry s 1 = 1 :=
  .inr <| by
    rw [ContinuousMap.curry_apply, homotopyLeft_apply]
    exact projIcc_of_right_le _ (by simp only [Icc.coe_one, mul_one]; linarith [le_one s])

private theorem homotopyRight_zero (s : I) :
    homotopyRight.curry s 0 = 0 ∨ homotopyRight.curry s 0 = 1 :=
  .inr <| by
    rw [ContinuousMap.curry_apply, homotopyRight_apply]
    exact projIcc_of_right_le _
      (by simp only [Icc.coe_zero, sub_zero, mul_one]; linarith [le_one s])

private theorem homotopyRight_one (s : I) :
    homotopyRight.curry s 1 = 0 ∨ homotopyRight.curry s 1 = 1 :=
  .inl <| by
    rw [ContinuousMap.curry_apply, homotopyRight_apply]
    exact projIcc_of_le_left _ (by simp)

private theorem homotopyTent_zero (s : I) :
    homotopyTent.curry s 0 = 0 ∨ homotopyTent.curry s 0 = 1 :=
  .inl <| by
    rw [ContinuousMap.curry_apply, homotopyTent_apply]
    exact projIcc_of_le_left _ (by norm_num)

private theorem homotopyTent_one (s : I) :
    homotopyTent.curry s 1 = 0 ∨ homotopyTent.curry s 1 = 1 :=
  .inl <| by
    rw [ContinuousMap.curry_apply, homotopyTent_apply]
    exact projIcc_of_le_left _ (by norm_num)

private theorem homotopyLeft_curry_one : homotopyLeft.curry 1 = .id I := by
  ext t : 1
  rw [ContinuousMap.curry_apply, homotopyLeft_apply, ContinuousMap.id_apply]
  norm_num [projIcc_val]

private theorem homotopyRight_curry_one : homotopyRight.curry 1 = ⟨σ, continuous_symm⟩ := by
  ext t : 1
  rw [ContinuousMap.curry_apply, homotopyRight_apply, ContinuousMap.coe_mk]
  norm_num [← coe_symm_eq, projIcc_val]

private theorem homotopyTent_curry_one : homotopyTent.curry 1 = 0 := by
  ext t : 1
  rw [ContinuousMap.curry_apply, homotopyTent_apply, zero_apply]
  exact projIcc_of_le_left _ (by norm_num)

/-- At `s = 0`, at every time one of the reparametrizations along `homotopyLeft` and
`homotopyRight` is at the endpoint `1`, and `homotopyTent` agrees with the other one. -/
private theorem left_right_tent (t : I) :
    (homotopyLeft (0, t) = 1 ∧ homotopyTent (0, t) = homotopyRight (0, t)) ∨
      (homotopyRight (0, t) = 1 ∧ homotopyTent (0, t) = homotopyLeft (0, t)) := by
  simp only [homotopyLeft_apply, homotopyRight_apply, homotopyTent_apply, Icc.coe_zero,
    sub_zero, one_mul]
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · refine .inr ⟨projIcc_of_right_le _ (by linarith), ?_⟩
    rw [abs_of_nonneg (by linarith)]
    ring_nf
  · refine .inl ⟨projIcc_of_right_le _ (by linarith), ?_⟩
    rw [abs_of_nonpos (by linarith)]
    ring_nf

variable (A) in
/-- The identity and the orientation reversal of `SA` are homotopic to `⋆`-endomorphisms `α` and
`β` with orthogonal ranges whose sum is null-homotopic. -/
private theorem exists_orthogonal_homotopic_id_symmEquiv :
    ∃ α β τ : CStarSuspension A →⋆ₙₐ[ℂ] CStarSuspension A, (∀ f, τ f = α f + β f) ∧
      (∀ f g, α f * β g = 0) ∧ NonUnitalStarAlgHom.Homotopic α (.id ℂ _) ∧
      NonUnitalStarAlgHom.Homotopic β (symmEquiv ℂ A).toNonUnitalStarAlgHom ∧
      NonUnitalStarAlgHom.Homotopic τ 0 := by
  have hα := (reparamHomotopy A homotopyLeft homotopyLeft_zero homotopyLeft_one).homotopic
  have hβ := (reparamHomotopy A homotopyRight homotopyRight_zero homotopyRight_one).homotopic
  have hτ := (reparamHomotopy A homotopyTent homotopyTent_zero homotopyTent_one).homotopic
  simp_rw [homotopyLeft_curry_one, reparam_id] at hα
  simp_rw [homotopyRight_curry_one, reparam_symm] at hβ
  simp_rw [homotopyTent_curry_one, reparam_zero] at hτ
  refine ⟨_, _, _, fun f ↦ toUnitIntervalMap_injective ?_,
    fun f g ↦ toUnitIntervalMap_injective ?_, hα, hβ, hτ⟩
  · ext t : 1
    simp only [toUnitIntervalMap_reparam, map_add, add_apply,
      ContinuousMap.comp_apply, ContinuousMap.curry_apply]
    rcases left_right_tent t with ⟨h, ht⟩ | ⟨h, ht⟩ <;> simp [h, ht]
  · ext t : 1
    simp only [toUnitIntervalMap_reparam, map_mul, map_zero, mul_apply,
      ContinuousMap.comp_apply, ContinuousMap.curry_apply, zero_apply]
    rcases left_right_tent t with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

/-- **Orientation reversal acts by negation on `K₀` of a suspension.** For a class `x` of
`K₀(SA)`, the reversal `symmEquiv : f ↦ (t ↦ f (1 - t))` sends `x` to `-x`. -/
theorem unitizationKZero_map_symmEquiv (x : UnitizationKZero ℂ (CStarSuspension A)) :
    UnitizationKZero.map (symmEquiv ℂ A).toNonUnitalStarAlgHom x = -x := by
  obtain ⟨α, β, τ, hτ, hαβ, hα, hβ, hτ'⟩ := exists_orthogonal_homotopic_id_symmEquiv A
  have h := UnitizationKZero.map_apply_eq_add_of_orthogonal hτ hαβ x
  rw [hτ'.unitizationKZero_map_eq_zero, hα.unitizationKZero_map_eq, hβ.unitizationKZero_map_eq,
    UnitizationKZero.map_id, zero_apply, AddMonoidHom.id_apply] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- **Orientation reversal acts by inversion on `K₁` of a suspension.** For a class `x` of
`K₁(SA)`, the reversal `symmEquiv : f ↦ (t ↦ f (1 - t))` sends `x` to `x⁻¹`. -/
theorem unitizationKOne_map_symmEquiv (x : UnitizationKOne ℂ (CStarSuspension A)) :
    UnitizationKOne.map (symmEquiv ℂ A).toNonUnitalStarAlgHom x = x⁻¹ := by
  obtain ⟨α, β, τ, hτ, hαβ, hα, hβ, hτ'⟩ := exists_orthogonal_homotopic_id_symmEquiv A
  have h := UnitizationKOne.map_apply_eq_mul_of_mul_eq_zero hτ hαβ x
  rw [hτ'.unitizationKOne_map_eq_one, hα.unitizationKOne_map_eq, hβ.unitizationKOne_map_eq,
    UnitizationKOne.map_id, one_apply, MonoidHom.id_apply] at h
  exact eq_inv_of_mul_eq_one_right h.symm

end Orientation

section Flip

/-- The reflections `z ↦ exp(iπ(1 + r)/2) conj(z)` of the plane, for `r ∈ [0, 1]`. They join the
exchange `x + iy ↦ y + ix` of the two coordinates to the reversal `x + iy ↦ -x + iy` of the first
one. -/
private def planeReflection : CocompactMap (I × ℂ) ℂ where
  toFun p := Complex.exp (((Real.pi * (1 + p.1) / 2 : ℝ) : ℂ) * Complex.I) * conj p.2
  cocompact_tendsto' := by
    rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded]
    simp_rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, RCLike.norm_conj]
    exact tendsto_norm_cocompact_atTop.comp isProperMap_snd_of_compactSpace.tendsto_cocompact

private theorem planeReflection_apply (p : I × ℂ) :
    planeReflection p =
      Complex.exp (((Real.pi * (1 + p.1) / 2 : ℝ) : ℂ) * Complex.I) * conj p.2 :=
  rfl

private theorem planeReflection_zero (z : ℂ) : planeReflection (0, z) = ⟨z.im, z.re⟩ := by
  apply Complex.ext <;> simp [planeReflection_apply]

private theorem planeReflection_one (z : ℂ) : planeReflection (1, z) = ⟨-z.re, z.im⟩ := by
  apply Complex.ext <;> simp [planeReflection_apply, one_add_one_eq_two]

variable (A) in
/-- **Exchanging two suspension coordinates is homotopic to reversing one of them.** On the double
suspension `S²A`, the exchange `f ↦ (s ↦ t ↦ f t s)` is homotopic to the orientation reversal of the
outer coordinate: both are reflections of the plane, and a rotation joins them. -/
theorem flipStarAlgEquiv_homotopic_symmEquiv :
    NonUnitalStarAlgHom.Homotopic
      (ZeroAtInftyContinuousMap.flipStarAlgEquiv ℂ (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1)
        A).toNonUnitalStarAlgHom
      (symmEquiv ℂ (CStarSuspension A)).toNonUnitalStarAlgHom := by
  let e := doubleEquivComplex ℂ A
  let slice (r : I) : CocompactMap ℂ (I × ℂ) := ⟨.prodMk (.const ℂ r) (.id ℂ),
    .of_tendsto_comp (g := Prod.snd) tendsto_id
      isProperMap_snd_of_compactSpace.comap_cocompact.le⟩
  have h := ((NonUnitalStarAlgHom.Homotopy.ofCocompactMap (𝕜 := ℂ) (A := A)
    (g₀ := planeReflection.comp (slice 0)) (g₁ := planeReflection.comp (slice 1))
    planeReflection (fun _ ↦ rfl) fun _ ↦ rfl).homotopic.compRight
      e.toNonUnitalStarAlgHom).compLeft e.symm.toNonUnitalStarAlgHom
        (map_continuous e.symm.toNonUnitalStarAlgHom)
  have h₀ (z : ℂ) : slice 0 z = (0, z) := rfl
  have h₁ (z : ℂ) : slice 1 z = (1, z) := rfl
  convert h using 1
  · ext f s t
    simp [e, h₀, planeReflection_zero, -iooZeroOneHomeomorphReal_apply]
  · ext f s t
    simp [e, h₁, planeReflection_one, ← iooZeroOneHomeomorphReal_iooSymmHomeomorph,
      -iooZeroOneHomeomorphReal_apply]

/-- **Exchanging two suspension coordinates acts by negation on `K₀`** of the double suspension. -/
theorem unitizationKZero_map_flipStarAlgEquiv
    (x : UnitizationKZero ℂ (CStarSuspension (CStarSuspension A))) :
    UnitizationKZero.map (ZeroAtInftyContinuousMap.flipStarAlgEquiv ℂ (Ioo (0 : ℝ) 1)
      (Ioo (0 : ℝ) 1) A).toNonUnitalStarAlgHom x = -x := by
  rw [(flipStarAlgEquiv_homotopic_symmEquiv A).unitizationKZero_map_eq,
    unitizationKZero_map_symmEquiv]

/-- **Exchanging two suspension coordinates acts by inversion on `K₁`** of the double suspension. -/
theorem unitizationKOne_map_flipStarAlgEquiv
    (x : UnitizationKOne ℂ (CStarSuspension (CStarSuspension A))) :
    UnitizationKOne.map (ZeroAtInftyContinuousMap.flipStarAlgEquiv ℂ (Ioo (0 : ℝ) 1)
      (Ioo (0 : ℝ) 1) A).toNonUnitalStarAlgHom x = x⁻¹ := by
  rw [(flipStarAlgEquiv_homotopic_symmEquiv A).unitizationKOne_map_eq,
    unitizationKOne_map_symmEquiv]

end Flip

end CStarSuspension

end TauCeti
