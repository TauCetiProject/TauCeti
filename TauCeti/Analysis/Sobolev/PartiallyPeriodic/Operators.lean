/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Hilbert
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete

/-!
# Derivatives, inclusions and translations of partially periodic Sobolev spaces

For a discrete additive subgroup `Λ` of `EuclideanSpace ℝ (Fin n)`, the weak partial derivatives
`∂ᵢ : Hᵏ⁺¹_Λ → Hᵏ_Λ` and the inclusions `Hᵏ_Λ → Hˡ_Λ`, `l ≤ k`, are linear maps of norm at most
one that commute with each other (`inclusion_weakDeriv`), and every translation of the covering
space acts on `Hᵏ_Λ` by a linear isometry. The translations form an action of the covering space
(`translate_zero`, `translate_add`, `translate_symm`) and commute with the derivatives and the
inclusions (`weakDeriv_translate`, `inclusion_translate`).

## Main definitions

* `TauCeti.PartiallyPeriodicSobolev.weakDeriv i`: the `i`-th partial derivative.
* `TauCeti.PartiallyPeriodicSobolev.inclusion h`: the inclusion for `h : l ≤ k`.
* `TauCeti.PartiallyPeriodicSobolev.translate a`: translation by `a`.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Pointwise Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ] {k l : ℕ}
  {F : Set (EuclideanSpace ℝ (Fin n))}

/-! ### Inclusions -/

/-- The mixed Sobolev spaces decrease with the order. -/
theorem sobolevSpace_anti (h : l ≤ k) : sobolevSpace Λ k ≤ sobolevSpace Λ l := fun x hx ↦ by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  rw [mem_sobolevSpace_iff_ae hF] at hx ⊢
  exact ⟨hx.1, (sobolevNormSq_mono F _ h).trans_lt hx.2⟩

/-- An element of `Hˡ_Λ` whose squared mixed Sobolev norm is at most that of an element of `Hᵏ_Λ`,
over every fundamental domain, has at most its norm. -/
private theorem norm_le_of_sobolevNormSq_le {x : sobolevSpace Λ k} {y : sobolevSpace Λ l}
    (h : ∀ F, IsAddFundamentalDomain Λ F volume →
      sobolevNormSq F l (y : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) ≤
        sobolevNormSq F k (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)) : ‖y‖ ≤ ‖x‖ := by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  have h2 := h F hF
  rw [← eNorm_sq_eq_sobolevNormSq hF, ← eNorm_sq_eq_sobolevNormSq hF] at h2
  rw [← eNorm_le_iff_norm_le]
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2

/-- **The inclusion** `Hᵏ_Λ → Hˡ_Λ` for `l ≤ k`. -/
noncomputable def inclusion (h : l ≤ k) : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ l :=
  (Submodule.inclusion (sobolevSpace_anti h)).mkContinuous 1 fun x ↦ by
    rw [one_mul]
    exact norm_le_of_sobolevNormSq_le fun F _ ↦ sobolevNormSq_mono F _ h

/-- The inclusion does not change the function. -/
@[simp]
theorem coe_inclusion (h : l ≤ k) (x : sobolevSpace Λ k) :
    (inclusion h x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) = x := by
  simp [inclusion, LinearMap.mkContinuous_apply, Submodule.coe_inclusion]

/-- The inclusion does not increase the norm. -/
theorem norm_inclusion_le (h : l ≤ k) (x : sobolevSpace Λ k) : ‖inclusion h x‖ ≤ ‖x‖ :=
  norm_le_of_sobolevNormSq_le fun F _ ↦ sobolevNormSq_mono F _ h

/-- The inclusions are injective. -/
theorem inclusion_injective (h : l ≤ k) : Injective (inclusion (Λ := Λ) h) := fun x y hxy ↦
  Subtype.ext (by simpa using congrArg Subtype.val hxy)

/-- The inclusions compose. -/
@[simp]
theorem inclusion_inclusion {j : ℕ} (h : j ≤ l) (h' : l ≤ k) (x : sobolevSpace Λ k) :
    inclusion h (inclusion h' x) = inclusion (h.trans h') x :=
  Subtype.ext (by simp only [coe_inclusion])

/-- The inclusion of `Hᵏ_Λ` in itself is the identity. -/
@[simp]
theorem inclusion_self (x : sobolevSpace Λ k) : inclusion le_rfl x = x :=
  Subtype.ext (coe_inclusion _ _)

/-! ### Derivatives -/

/-- The class of the `i`-th weak derivative, for a chosen weak derivative family. -/
private noncomputable def weakDerivFun (i : Fin n) (x : sobolevSpace Λ (k + 1)) :
    sobolevSpace Λ k :=
  have hg := (exists_isWeakDerivFamily x).choose_spec
  have hm : AEStronglyMeasurable ((exists_isWeakDerivFamily x).choose (Pi.single i 1)) :=
    hg.aestronglyMeasurable (AEEqFun.aestronglyMeasurable _) _ (by simp)
  have hF := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain.choose_spec
  ⟨AEEqFun.mk _ hm, mk_mem_sobolevSpace hF hm
    (fun _ ha ↦ hg.comp_add_right_ae_eq (ae_periodic x ha) (by simp))
    ((hg.sobolevNormSq_single_le _ i).trans_lt ((mem_sobolevSpace_iff_ae hF).1 x.property).2)⟩

private theorem weakDerivFun_ae_eq (i : Fin n) {x : sobolevSpace Λ (k + 1)}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HasWeakLineDerivOn volume ⊤ (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) u'
      (EuclideanSpace.single i 1)) :
    (weakDerivFun i x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume] u' := by
  refine (AEEqFun.coeFn_mk _ _).trans ?_
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    ((exists_isWeakDerivFamily x).choose_spec.hasWeakLineDerivOn_single i).ae_eq hu

private theorem hasWeakLineDerivOn_weakDerivFun (i : Fin n) (x : sobolevSpace Λ (k + 1)) :
    HasWeakLineDerivOn volume ⊤ (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
      (weakDerivFun i x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (EuclideanSpace.single i 1) := by
  have h := (exists_isWeakDerivFamily x).choose_spec.hasWeakLineDerivOn_single i
  exact h.congr_ae_deriv (ae_restrict_of_ae (weakDerivFun_ae_eq i h).symm)

/-- **The weak partial derivative** `∂ᵢ : Hᵏ⁺¹_Λ → Hᵏ_Λ`. -/
noncomputable def weakDeriv (i : Fin n) : sobolevSpace Λ (k + 1) →L[ℝ] sobolevSpace Λ k :=
  LinearMap.mkContinuous
    { toFun := weakDerivFun i
      map_add' := fun x y ↦ sobolevSpace.ext <| by
        refine (weakDerivFun_ae_eq i ?_).trans (AEEqFun.coeFn_add _ _).symm
        exact ((hasWeakLineDerivOn_weakDerivFun i x).add
          (hasWeakLineDerivOn_weakDerivFun i y)).congr_ae
            (ae_restrict_of_ae (AEEqFun.coeFn_add _ _).symm)
      map_smul' := fun c x ↦ sobolevSpace.ext <| by
        refine (weakDerivFun_ae_eq i ?_).trans (AEEqFun.coeFn_smul _ _).symm
        exact ((hasWeakLineDerivOn_weakDerivFun i x).const_smul c).congr_ae
          (ae_restrict_of_ae (AEEqFun.coeFn_smul _ _).symm) } 1 fun x ↦ by
    rw [one_mul]
    refine norm_le_of_sobolevNormSq_le fun F _ ↦ ?_
    obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
    exact (sobolevNormSq_congr_ae (weakDerivFun_ae_eq i (hg.hasWeakLineDerivOn_single i))).trans_le
      (hg.sobolevNormSq_single_le F i)

/-- `weakDeriv i x` is the weak derivative of `x` in the direction of the `i`-th coordinate. -/
theorem hasWeakLineDerivOn_weakDeriv (i : Fin n) (x : sobolevSpace Λ (k + 1)) :
    HasWeakLineDerivOn volume ⊤ (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
      (weakDeriv i x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (EuclideanSpace.single i 1) :=
  hasWeakLineDerivOn_weakDerivFun i x

/-- `weakDeriv i x` is the class of any weak derivative of `x` in the direction of the `i`-th
coordinate. -/
theorem weakDeriv_ae_eq (i : Fin n) {x : sobolevSpace Λ (k + 1)}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HasWeakLineDerivOn volume ⊤ (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) u'
      (EuclideanSpace.single i 1)) :
    (weakDeriv i x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume] u' :=
  weakDerivFun_ae_eq i hu

/-- The partial derivatives do not increase the norm. -/
theorem norm_weakDeriv_le (i : Fin n) (x : sobolevSpace Λ (k + 1)) : ‖weakDeriv i x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using
    (weakDeriv i).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) x

/-- The partial derivatives commute with the inclusions. -/
theorem inclusion_weakDeriv (h : l ≤ k) (i : Fin n) (x : sobolevSpace Λ (k + 1)) :
    inclusion h (weakDeriv i x) = weakDeriv i (inclusion (Nat.succ_le_succ h) x) :=
  sobolevSpace.ext <| .symm <| weakDeriv_ae_eq i <| by
    simpa only [coe_inclusion] using hasWeakLineDerivOn_weakDeriv i x

/-! ### Translations -/

private theorem coeFn_comp_add_right (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    x.compMeasurePreserving (· + a) (measurePreserving_add_right volume a)
      =ᵐ[volume] fun y ↦ x (y + a) :=
  AEEqFun.coeFn_compMeasurePreserving _ _

private theorem sobolevNormSq_compMeasurePreserving (hF : IsAddFundamentalDomain Λ F volume)
    (x : sobolevSpace Λ k) (a : EuclideanSpace ℝ (Fin n)) :
    sobolevNormSq F k ((x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ).compMeasurePreserving (· + a)
      (measurePreserving_add_right volume a)) =
    sobolevNormSq F k (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  rw [sobolevNormSq_congr_ae (coeFn_comp_add_right _ a), sobolevNormSq_comp_add_right]
  exact (hF.vadd_of_comm a).sobolevNormSq_eq hF fun _ hb ↦ ae_periodic x hb

private theorem compMeasurePreserving_mem (x : sobolevSpace Λ k) (a : EuclideanSpace ℝ (Fin n)) :
    (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ).compMeasurePreserving (· + a)
      (measurePreserving_add_right volume a) ∈ sobolevSpace Λ k := by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  have hn := ((mem_sobolevSpace_iff_ae hF).1 x.property).2
  rw [← sobolevNormSq_compMeasurePreserving hF x a,
    sobolevNormSq_congr_ae (coeFn_comp_add_right _ a)] at hn
  rw [AEEqFun.compMeasurePreserving_eq_mk]
  refine mk_mem_sobolevSpace hF _ (fun b hb ↦ ?_) hn
  filter_upwards [(measurePreserving_add_right volume a).quasiMeasurePreserving.ae
    (ae_periodic x hb)] with y hy
  simpa only [comp_apply, add_right_comm] using hy

private noncomputable def translateₗ (a : EuclideanSpace ℝ (Fin n)) :
    sobolevSpace Λ k →ₗ[ℝ] sobolevSpace Λ k where
  toFun x := ⟨_, compMeasurePreserving_mem x a⟩
  map_add' x y := sobolevSpace.ext <| by
    filter_upwards [coeFn_comp_add_right (x + y : sobolevSpace Λ k).val a,
      coeFn_comp_add_right x.val a, coeFn_comp_add_right y.val a,
      (measurePreserving_add_right volume a).quasiMeasurePreserving.ae
        (AEEqFun.coeFn_add x.val y.val),
      AEEqFun.coeFn_add (x.val.compMeasurePreserving (· + a) (measurePreserving_add_right volume a))
        (y.val.compMeasurePreserving (· + a) (measurePreserving_add_right volume a))]
      with z h₁ h₂ h₃ h₄ h₅
    refine h₁.trans (h₄.trans (Eq.trans ?_ h₅.symm))
    rw [Pi.add_apply, Pi.add_apply, h₂, h₃]
  map_smul' c x := sobolevSpace.ext <| by
    filter_upwards [coeFn_comp_add_right (c • x : sobolevSpace Λ k).val a,
      coeFn_comp_add_right x.val a,
      (measurePreserving_add_right volume a).quasiMeasurePreserving.ae (AEEqFun.coeFn_smul c x.val),
      AEEqFun.coeFn_smul c
        (x.val.compMeasurePreserving (· + a) (measurePreserving_add_right volume a))]
      with z h₁ h₂ h₃ h₄
    refine h₁.trans (h₃.trans (Eq.trans ?_ h₄.symm))
    rw [Pi.smul_apply, Pi.smul_apply, h₂]

private theorem translateₗ_ae_eq (a : EuclideanSpace ℝ (Fin n)) (x : sobolevSpace Λ k) :
    (translateₗ a x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume]
      fun y ↦ (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (y + a) :=
  coeFn_comp_add_right _ a

private theorem translateₗ_translateₗ (a b : EuclideanSpace ℝ (Fin n)) (hab : a + b = 0)
    (x : sobolevSpace Λ k) : translateₗ a (translateₗ b x) = x :=
  sobolevSpace.ext <| by
    filter_upwards [translateₗ_ae_eq a (translateₗ b x),
      (measurePreserving_add_right volume a).quasiMeasurePreserving.ae (translateₗ_ae_eq b x)]
      with y h₁ h₂
    rw [h₁, h₂, add_assoc, hab, add_zero]

/-- **Translation** by `a` is a linear isometry of `Hᵏ_Λ`. -/
noncomputable def translate (a : EuclideanSpace ℝ (Fin n)) :
    sobolevSpace Λ k ≃ₗᵢ[ℝ] sobolevSpace Λ k where
  toLinearEquiv := .ofLinearMap (translateₗ a) (translateₗ (-a))
    (LinearMap.ext (translateₗ_translateₗ a (-a) (add_neg_cancel a)))
    (LinearMap.ext (translateₗ_translateₗ (-a) a (neg_add_cancel a)))
  norm_map' x := le_antisymm
    (norm_le_of_sobolevNormSq_le fun _ hF ↦ (sobolevNormSq_compMeasurePreserving hF x a).le)
    (norm_le_of_sobolevNormSq_le fun _ hF ↦ (sobolevNormSq_compMeasurePreserving hF x a).ge)

/-- `translate a x` is the class of `y ↦ x (y + a)`. -/
theorem translate_ae_eq (a : EuclideanSpace ℝ (Fin n)) (x : sobolevSpace Λ k) :
    (translate a x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume]
      fun y ↦ (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (y + a) :=
  translateₗ_ae_eq a x

/-- Translation by an element of `Λ` is the identity of `Hᵏ_Λ`. -/
theorem translate_of_mem {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Λ) (x : sobolevSpace Λ k) :
    translate a x = x :=
  sobolevSpace.ext ((translate_ae_eq a x).trans (ae_periodic x ha))

/-- Translation by zero is the identity of `Hᵏ_Λ`. -/
@[simp]
theorem translate_zero (x : sobolevSpace Λ k) : translate 0 x = x :=
  translate_of_mem Λ.zero_mem x

/-- Translation by `a + b` is translation by `b` followed by translation by `a`. -/
theorem translate_add (a b : EuclideanSpace ℝ (Fin n)) (x : sobolevSpace Λ k) :
    translate (a + b) x = translate a (translate b x) :=
  sobolevSpace.ext <| by
    filter_upwards [translate_ae_eq (a + b) x, translate_ae_eq a (translate b x),
      (measurePreserving_add_right volume a).quasiMeasurePreserving.ae (translate_ae_eq b x)]
      with y h₁ h₂ h₃
    rw [h₁, h₂, h₃, add_assoc]

/-- The inverse of the translation by `a` is the translation by `-a`. -/
@[simp]
theorem translate_symm (a : EuclideanSpace ℝ (Fin n)) :
    (translate a : sobolevSpace Λ k ≃ₗᵢ[ℝ] sobolevSpace Λ k).symm = translate (-a) :=
  LinearIsometryEquiv.ext fun x ↦ by
    rw [LinearIsometryEquiv.symm_apply_eq, ← translate_add, add_neg_cancel, translate_zero]

/-- The partial derivatives commute with translations. -/
theorem weakDeriv_translate (i : Fin n) (a : EuclideanSpace ℝ (Fin n))
    (x : sobolevSpace Λ (k + 1)) : weakDeriv i (translate a x) = translate a (weakDeriv i x) :=
  sobolevSpace.ext <| (weakDeriv_ae_eq i
    (((hasWeakLineDerivOn_weakDeriv i x).comp_add_right (mapsTo_univ _ _)).congr_ae
      (ae_restrict_of_ae (translate_ae_eq a x).symm))).trans (translate_ae_eq a _).symm

/-- The inclusions commute with translations. -/
theorem inclusion_translate (h : l ≤ k) (a : EuclideanSpace ℝ (Fin n)) (x : sobolevSpace Λ k) :
    inclusion h (translate a x) = translate a (inclusion h x) :=
  sobolevSpace.ext <| by
    have h' := translate_ae_eq a (inclusion h x)
    simp only [coe_inclusion] at h' ⊢
    exact (translate_ae_eq a x).trans h'.symm

end TauCeti.PartiallyPeriodicSobolev
