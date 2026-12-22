/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Hilbert
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete

/-!
# Derivatives, inclusions and translations of partially periodic Sobolev spaces

For a discrete additive subgroup `Λ` of `EuclideanSpace ℝ (Fin n)`, the weak partial derivatives
`∂ᵢ : Hᵏ⁺¹_Λ → Hᵏ_Λ` and the inclusions `Hᵏ_Λ → Hˡ_Λ`, `l ≤ k`, are linear maps of norm at most
one, and every translation of the covering space acts on `Hᵏ_Λ` by a linear isometry.

## Main definitions

* `TauCeti.PartiallyPeriodicSobolev.weakDeriv i`: the `i`-th partial derivative.
* `TauCeti.PartiallyPeriodicSobolev.inclusion h`: the inclusion for `h : l ≤ k`.
* `TauCeti.PartiallyPeriodicSobolev.translate a`: translation by `a`.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Pointwise Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} {k l : ℕ}
  {F : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}

/-! ### Norms of derivatives, lower order norms and translates -/

/-- The mixed Sobolev norm increases with the order. -/
theorem sobolevNormSq_mono (F : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (h : l ≤ k) : sobolevNormSq F l u ≤ sobolevNormSq F k u := by
  by_cases hu : ∃ g, IsWeakDerivFamily k u g
  · obtain ⟨g, hg⟩ := hu
    rw [hg.sobolevNormSq_eq, (hg.mono h).sobolevNormSq_eq, derivativeFamilyNormSq_def,
      derivativeFamilyNormSq_def]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  · rw [sobolevNormSq_eq_top_of_not_exists hu]
    exact le_top

/-- The mixed Sobolev norm of order `k` of a weak partial derivative is at most the mixed Sobolev
norm of order `k + 1` of the function. -/
theorem _root_.TauCeti.IsWeakDerivFamily.sobolevNormSq_single_le
    (hg : IsWeakDerivFamily (k + 1) u g) (F : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    sobolevNormSq F k (g (Pi.single i 1)) ≤ sobolevNormSq F (k + 1) u := by
  classical
  rw [(hg.shift i).sobolevNormSq_eq, hg.sobolevNormSq_eq, derivativeFamilyNormSq_def,
    derivativeFamilyNormSq_def, Finset.sum_range_succ' _ (k + 1)]
  refine le_add_right (Finset.sum_le_sum fun m _ ↦ ?_)
  -- Raising the `i`-th index embeds the multi-indices of order `m` in those of order `m + 1`.
  refine (Finset.sum_image (s := Finset.Nat.antidiagonalTuple n m) (g := (· + Pi.single i 1))
    (f := fun α ↦ ∫⁻ x in F, ‖g α x‖ₑ ^ 2) (add_left_injective _).injOn).symm.trans_le ?_
  refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun α hα ↦ ?_)
  rw [Finset.Nat.mem_antidiagonalTuple] at hα ⊢
  simp [Finset.sum_add_distrib, hα]

/-- The mixed Sobolev norm of a translate over `F` is the mixed Sobolev norm over the translate of
`F`. -/
theorem sobolevNormSq_comp_add_right (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    sobolevNormSq F k (fun x ↦ u (x + a)) = sobolevNormSq (a +ᵥ F) k u := by
  by_cases hu : ∃ g, IsWeakDerivFamily k u g
  · obtain ⟨g, hg⟩ := hu
    rw [hg.sobolevNormSq_eq, (hg.comp_add_right a).sobolevNormSq_eq, derivativeFamilyNormSq_def,
      derivativeFamilyNormSq_def]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    have hF : a +ᵥ F = (· + a) '' F := by
      ext x
      simp [mem_vadd_set_iff_neg_vadd_mem, add_comm]
    rw [hF]
    exact ((measurePreserving_add_right volume a).setLIntegral_comp_emb
      (measurableEmbedding_addRight a) (fun x ↦ ‖g α x‖ₑ ^ 2) F)
  · rw [sobolevNormSq_eq_top_of_not_exists hu, sobolevNormSq_eq_top_of_not_exists]
    rintro ⟨g, hg⟩
    exact hu ⟨_, by simpa using hg.comp_add_right (-a)⟩

variable [DiscreteTopology Λ]

/-! ### Inclusions -/

/-- The mixed Sobolev spaces decrease with the order. -/
theorem sobolevSpace_mono (h : l ≤ k) : sobolevSpace Λ k ≤ sobolevSpace Λ l := fun x hx ↦ by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  rw [mem_sobolevSpace_iff_ae hF] at hx ⊢
  exact ⟨hx.1, (sobolevNormSq_mono F _ h).trans_lt hx.2⟩

/-- A linear map between mixed Sobolev spaces that does not increase the squared mixed Sobolev norm
over any fundamental domain has norm at most one. -/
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
  (Submodule.inclusion (sobolevSpace_mono h)).mkContinuous 1 fun x ↦ by
    rw [one_mul]
    exact norm_le_of_sobolevNormSq_le fun F _ ↦ sobolevNormSq_mono F _ h

/-- The inclusion does not change the function. -/
@[simp]
theorem coe_inclusion (h : l ≤ k) (x : sobolevSpace Λ k) :
    (inclusion h x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) = x :=
  (rfl)

/-- The inclusion does not increase the norm. -/
theorem norm_inclusion_le (h : l ≤ k) (x : sobolevSpace Λ k) : ‖inclusion h x‖ ≤ ‖x‖ :=
  norm_le_of_sobolevNormSq_le fun F _ ↦ sobolevNormSq_mono F _ h

/-- The inclusions are injective. -/
theorem inclusion_injective (h : l ≤ k) : Injective (inclusion (Λ := Λ) h) := fun x y hxy ↦
  Subtype.ext (by simpa using congrArg Subtype.val hxy)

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
  have hg := (exists_isWeakDerivFamily x).choose_spec
  have h := hg.hasWeakLineDerivOn 0 i (by simp)
  rw [zero_add, hg.zero_eq] at h
  refine (AEEqFun.coeFn_mk _ _).trans ?_
  simpa only [Opens.coe_top, Measure.restrict_univ] using h.ae_eq hu

private theorem hasWeakLineDerivOn_weakDerivFun (i : Fin n) (x : sobolevSpace Λ (k + 1)) :
    HasWeakLineDerivOn volume ⊤ (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
      (weakDerivFun i x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (EuclideanSpace.single i 1) := by
  have hg := (exists_isWeakDerivFamily x).choose_spec
  have h := hg.hasWeakLineDerivOn 0 i (by simp)
  rw [zero_add, hg.zero_eq] at h
  exact h.congr_ae_deriv (ae_restrict_of_ae (weakDerivFun_ae_eq i h).symm)

/-- **The weak partial derivative** `∂ᵢ : Hᵏ⁺¹_Λ → Hᵏ_Λ`. -/
noncomputable def weakDeriv (i : Fin n) : sobolevSpace Λ (k + 1) →L[ℝ] sobolevSpace Λ k :=
  LinearMap.mkContinuous
    { toFun := weakDerivFun i
      map_add' := fun x y ↦ Subtype.ext <| AEEqFun.ext <| by
        refine (weakDerivFun_ae_eq i ?_).trans (AEEqFun.coeFn_add _ _).symm
        exact ((hasWeakLineDerivOn_weakDerivFun i x).add
          (hasWeakLineDerivOn_weakDerivFun i y)).congr_ae
            (ae_restrict_of_ae (AEEqFun.coeFn_add _ _).symm)
      map_smul' := fun c x ↦ Subtype.ext <| AEEqFun.ext <| by
        refine (weakDerivFun_ae_eq i ?_).trans (AEEqFun.coeFn_smul _ _).symm
        exact ((hasWeakLineDerivOn_weakDerivFun i x).const_smul c).congr_ae
          (ae_restrict_of_ae (AEEqFun.coeFn_smul _ _).symm) } 1 fun x ↦ by
    rw [one_mul]
    refine norm_le_of_sobolevNormSq_le fun F _ ↦ ?_
    obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
    have h := hg.hasWeakLineDerivOn 0 i (by simp)
    rw [zero_add, hg.zero_eq] at h
    exact (sobolevNormSq_congr_ae (weakDerivFun_ae_eq i h)).trans_le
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
  rw [sobolevNormSq_congr_ae (coeFn_comp_add_right _ a), sobolevNormSq_comp_add_right]
  exact (hF.vadd_of_comm a).sobolevNormSq_eq hF fun _ hb ↦ ae_periodic x hb

private theorem compMeasurePreserving_mem (x : sobolevSpace Λ k) (a : EuclideanSpace ℝ (Fin n)) :
    (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ).compMeasurePreserving (· + a)
      (measurePreserving_add_right volume a) ∈ sobolevSpace Λ k := by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  refine (mem_sobolevSpace_iff_ae hF).2 ⟨fun b hb ↦ ?_, ?_⟩
  · have h := coeFn_comp_add_right (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) a
    filter_upwards [h, (measurePreserving_add_right volume b).quasiMeasurePreserving.ae h,
      (measurePreserving_add_right volume a).quasiMeasurePreserving.ae (ae_periodic x hb)]
      with y h₁ h₂ h₃
    rw [h₁, h₂, add_right_comm, h₃]
  · rw [sobolevNormSq_compMeasurePreserving hF]
    exact ((mem_sobolevSpace_iff_ae hF).1 x.property).2

private noncomputable def translateₗ (a : EuclideanSpace ℝ (Fin n)) :
    sobolevSpace Λ k →ₗ[ℝ] sobolevSpace Λ k where
  toFun x := ⟨_, compMeasurePreserving_mem x a⟩
  map_add' x y := Subtype.ext <| AEEqFun.ext <| by
    filter_upwards [coeFn_comp_add_right (x + y : sobolevSpace Λ k).val a,
      coeFn_comp_add_right x.val a, coeFn_comp_add_right y.val a,
      (measurePreserving_add_right volume a).quasiMeasurePreserving.ae
        (AEEqFun.coeFn_add x.val y.val),
      AEEqFun.coeFn_add (x.val.compMeasurePreserving (· + a) (measurePreserving_add_right volume a))
        (y.val.compMeasurePreserving (· + a) (measurePreserving_add_right volume a))]
      with z h₁ h₂ h₃ h₄ h₅
    refine h₁.trans (h₄.trans (Eq.trans ?_ h₅.symm))
    rw [Pi.add_apply, Pi.add_apply, h₂, h₃]
  map_smul' c x := Subtype.ext <| AEEqFun.ext <| by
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
  Subtype.ext <| AEEqFun.ext <| by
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
  Subtype.ext (AEEqFun.ext ((translate_ae_eq a x).trans (ae_periodic x ha)))

end TauCeti.PartiallyPeriodicSobolev
