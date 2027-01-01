/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.KKTheory.TechnicalTheorem
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Multiplier
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated
public import TauCeti.Analysis.CStarAlgebra.Module.Graded
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Kasparov's technical theorem on a countably generated Hilbert module

For a countably generated graded Hilbert module `E`, the algebra `K(E)` of module-compact
operators is σ-unital and its multiplier algebra is the algebra of adjointable operators, so
Kasparov's technical theorem applies to it.

## Main declarations

* `TauCeti.CStarModuleGrading.exists_add_eq_one_of_gradedDerives`: the technical theorem for
  adjointable operators on `E` modulo module-compact operators.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Theorem 12.4.2.
-/

public section

open CStarModule TauCeti.AdjointableMap
open scoped MultiplierAlgebra

namespace TauCeti.CStarModuleGrading

private theorem isStrictlyPositive_of_surjective {B C : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [NonUnitalCStarAlgebra C] [PartialOrder C] (f : B →⋆ₙₐ[ℂ] C)
    (hfc : Continuous f) (hf : Function.Surjective f) {h : B}
    (hh : TauCeti.CStarAlgebra.IsStrictlyPositive h) (h0 : 0 ≤ f h) :
    TauCeti.CStarAlgebra.IsStrictlyPositive (f h) := by
  refine TauCeti.CStarAlgebra.isStrictlyPositive_def.mpr ⟨h0, ?_⟩
  have hd : Dense (Set.range fun x : B ↦ h * x * h) :=
    dense_iff_closure_eq.mpr (TauCeti.CStarAlgebra.isStrictlyPositive_def.mp hh).2
  refine ((hf.denseRange.dense_image hfc hd).mono ?_).closure_eq
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨f x, by simp only [map_mul]⟩

private theorem dense_range_mul_self_mul {B : Type*} [NonUnitalCStarAlgebra B] {k : B}
    (hd : Dense (Set.range fun x ↦ k * x * k)) :
    Dense (Set.range fun x ↦ (k * k) * x * (k * k)) := by
  have h : Set.range (fun x ↦ k * x * k) ⊆
      closure (Set.range fun x ↦ (k * k) * x * (k * k)) := by
    rintro _ ⟨x, rfl⟩
    have hc : Continuous fun y ↦ k * y * k :=
      (continuous_const.mul continuous_id).mul continuous_const
    refine closure_mono ?_ (image_closure_subset_closure_image hc ⟨x, hd x, rfl⟩)
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, by simp only [mul_assoc]⟩
  exact dense_closure.mp (hd.mono h)

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {γ : StarGrading A} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [CompleteSpace E] (S : CStarModuleGrading γ E)

variable (A E) in
/-- The module-compact operators as a C⋆-subalgebra of the adjointable operators. -/
private noncomputable abbrev compactSubalgebra :
    NonUnitalStarSubalgebra ℂ (AdjointableMap A E E) :=
  (compactOperatorIdeal A E).toNonUnitalStarSubalgebra

private theorem mem_compactSubalgebra {x : AdjointableMap A E E} :
    x ∈ compactSubalgebra A E ↔ x ∈ compactOperator A E E :=
  (compactOperatorIdeal A E).mem_toNonUnitalStarSubalgebra.trans mem_compactOperatorIdeal

/-- The module-compact operators are a closed subalgebra. -/
instance isClosed_compactOperatorIdeal_toNonUnitalStarSubalgebra :
    IsClosed ((compactOperatorIdeal A E).toNonUnitalStarSubalgebra :
      Set (AdjointableMap A E E)) := by
  rw [(compactOperatorIdeal A E).coe_toNonUnitalStarSubalgebra, coe_compactOperatorIdeal]
  exact isClosed_compactOperator

/-- The grading of the module-compact operators induced by a grading of the module. -/
private noncomputable def compactOperatorGrading : StarGrading (compactSubalgebra A E) where
  toStarAlgEquiv :=
    let α := S.operatorGrading
    have h (T : compactSubalgebra A E) : α T.val ∈ compactSubalgebra A E :=
      mem_compactSubalgebra.mpr
        (S.operatorGrading_mem_compactOperator (mem_compactSubalgebra.mp T.property))
    { toFun T := ⟨α T.val, h T⟩
      invFun T := ⟨α T.val, h T⟩
      left_inv T := Subtype.ext (α.apply_apply T.val)
      right_inv T := Subtype.ext (α.apply_apply T.val)
      map_mul' S T := Subtype.ext (map_mul α S.val T.val)
      map_add' S T := Subtype.ext (map_add α S.val T.val)
      map_star' T := Subtype.ext (map_star α T.val)
      map_smul' c T := Subtype.ext (map_smul α c T.val) }
  apply_apply' T := Subtype.ext (S.operatorGrading.apply_apply T.val)

private theorem multiplier_compactOperatorGrading (T : AdjointableMap A E E) :
    (compactOperatorGrading S).multiplier (multiplierStarAlgEquiv A E T) =
      multiplierStarAlgEquiv A E (S.operatorGrading T) := by
  refine DoubleCentralizer.ext_fst fun k ↦ ?_
  refine (StarGrading.multiplier_apply_fst _ _ _).trans (Subtype.ext ?_)
  change S.operatorGrading
    ((multiplierStarAlgEquiv A E T).fst (compactOperatorGrading S k)).val = _
  rw [coe_multiplierStarAlgEquiv_fst_apply, coe_multiplierStarAlgEquiv_fst_apply, map_mul]
  exact congrArg _ (S.operatorGrading.apply_apply k.val)

private theorem multiplierStarAlgEquiv_mem_coeTwoSidedIdeal_iff (T : AdjointableMap A E E) :
    multiplierStarAlgEquiv A E T ∈
        DoubleCentralizer.coeTwoSidedIdeal ℂ (compactSubalgebra A E) ↔
      T ∈ compactOperator A E E := by
  rw [DoubleCentralizer.mem_coeTwoSidedIdeal,
    mem_compactOperator_iff_exists_coe_eq_multiplierStarAlgEquiv]

private theorem exists_isStrictlyPositive_map {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] (Ψ : AdjointableMap A E E →⋆ₙₐ[ℂ] C) (hΨ : Continuous Ψ)
    (B : NonUnitalStarSubalgebra ℂ (AdjointableMap A E E))
    [IsClosed (B : Set (AdjointableMap A E E))] [IsClosed (B.map Ψ : Set C)]
    (h : ∃ h : B, TauCeti.CStarAlgebra.IsStrictlyPositive h) :
    ∃ h : B.map Ψ, TauCeti.CStarAlgebra.IsStrictlyPositive h := by
  obtain ⟨h, hh⟩ := h
  let e : B →⋆ₙₐ[ℂ] B.map Ψ :=
    (Ψ.comp (NonUnitalStarSubalgebraClass.subtype B)).codRestrict (B.map Ψ)
      fun b ↦ ⟨b, b.property, rfl⟩
  have he : Function.Surjective e := fun y ↦ by
    obtain ⟨x, hx, hxy⟩ := y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have h0 : 0 ≤ (h : AdjointableMap A E E) :=
    (TauCeti.CStarAlgebra.isStrictlyPositive_def.mp hh).1
  have hec : Continuous e := Continuous.subtype_mk (hΨ.comp continuous_subtypeVal) _
  exact ⟨e h, isStrictlyPositive_of_surjective e hec he hh (map_nonneg Ψ h0)⟩

/-- The module-compact operators on a countably generated module, viewed as a C⋆-subalgebra of
the adjointable operators, are σ-unital for every order making them a star-ordered ring. -/
theorem exists_isStrictlyPositive_toNonUnitalStarSubalgebra
    [PartialOrder (compactOperatorIdeal A E).toNonUnitalStarSubalgebra]
    [StarOrderedRing (compactOperatorIdeal A E).toNonUnitalStarSubalgebra]
    (hE : IsCountablyGenerated A E) :
    ∃ k : (compactOperatorIdeal A E).toNonUnitalStarSubalgebra,
      TauCeti.CStarAlgebra.IsStrictlyPositive k := by
  obtain ⟨k, hk⟩ := hE.exists_isStrictlyPositive
  let e : compactOperatorIdeal A E →⋆ₙₐ[ℂ] compactSubalgebra A E :=
    { toFun x := ⟨x.val, mem_compactSubalgebra.mpr (mem_compactOperatorIdeal.mp x.property)⟩
      map_smul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl
      map_star' _ := rfl }
  have he : Function.Surjective e := fun y ↦
    ⟨⟨y.val, mem_compactOperatorIdeal.mpr (mem_compactSubalgebra.mp y.property)⟩, rfl⟩
  have hec : Continuous e := Continuous.subtype_mk continuous_subtypeVal _
  have hsa : IsSelfAdjoint k :=
    .of_nonneg (TauCeti.CStarAlgebra.isStrictlyPositive_def.mp hk).1
  have hstar : star (e k) = e k := (map_star e k).symm.trans (congrArg e hsa.star_eq)
  have hd := dense_range_mul_self_mul (k := k)
    (dense_iff_closure_eq.mpr (TauCeti.CStarAlgebra.isStrictlyPositive_def.mp hk).2)
  refine ⟨star (e k) * e k, TauCeti.CStarAlgebra.isStrictlyPositive_def.mpr
    ⟨star_mul_self_nonneg _, ?_⟩⟩
  rw [hstar]
  refine ((he.denseRange.dense_image hec hd).mono ?_).closure_eq
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨e x, by simp only [map_mul]⟩

omit [StarOrderedRing A] [CompleteSpace E] in
private theorem gradedDerives_map {C : Type*} [CStarAlgebra C]
    (α : StarGrading (AdjointableMap A E E)) (β : StarGrading C)
    (Ψ : AdjointableMap A E E →⋆ₙₐ[ℂ] C) (h : ∀ T, β (Ψ T) = Ψ (α T))
    {B : NonUnitalStarSubalgebra ℂ (AdjointableMap A E E)} {d : AdjointableMap A E E}
    (hd : α.GradedDerives B d) : β.GradedDerives (B.map Ψ) (Ψ d) := by
  rcases StarGrading.gradedDerives_iff.mp hd with ⟨hde, hdb⟩ | ⟨hdo, hdb⟩
  · refine StarGrading.gradedDerives_iff.mpr (.inl ⟨StarGrading.mem_even.mpr ?_, ?_⟩)
    · rw [h, StarGrading.mem_even.mp hde]
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨_, hdb b hb, by rw [map_sub, map_mul, map_mul]; rfl⟩
  · refine StarGrading.gradedDerives_iff.mpr (.inr ⟨StarGrading.mem_odd.mpr ?_, ?_⟩)
    · rw [h, StarGrading.mem_odd.mp hdo]
      exact _root_.map_neg Ψ d
    · rintro _ ⟨b, hb, rfl⟩
      refine ⟨_, hdb b hb, ?_⟩
      change Ψ (d * b - α b * d) = Ψ d * Ψ b - β (Ψ b) * Ψ d
      rw [h, _root_.map_sub, _root_.map_mul, _root_.map_mul]

/-- **Kasparov's technical theorem** on a countably generated graded Hilbert module. Let `A₁` and
`A₂` be σ-unital C⋆-subalgebras of the adjointable operators on `E` with `A₁ * A₂` module-compact,
where `A₁` is stable under the grading, and let `Δ` be a separable set of homogeneous operators
graded-deriving `A₁`. Then there are even positive operators `M` and `N` with `M + N = 1` such
that `M * A₁`, `N * A₂` and `[M, Δ]` are module-compact. -/
theorem exists_add_eq_one_of_gradedDerives (hE : IsCountablyGenerated A E)
    (A₁ A₂ : NonUnitalStarSubalgebra ℂ (AdjointableMap A E E))
    [IsClosed (A₁ : Set (AdjointableMap A E E))] [IsClosed (A₂ : Set (AdjointableMap A E E))]
    (h₁ : ∃ h : A₁, TauCeti.CStarAlgebra.IsStrictlyPositive h)
    (h₂ : ∃ h : A₂, TauCeti.CStarAlgebra.IsStrictlyPositive h)
    (hγ : ∀ a ∈ A₁, S.operatorGrading a ∈ A₁)
    (h₁₂ : ∀ a ∈ A₁, ∀ b ∈ A₂, a * b ∈ compactOperator A E E)
    {Δ : Set (AdjointableMap A E E)} (hΔ : TopologicalSpace.IsSeparable Δ)
    (hd : ∀ d ∈ Δ, S.operatorGrading.GradedDerives A₁ d) :
    ∃ M N : AdjointableMap A E E, M ∈ S.operatorGrading.even ∧ N ∈ S.operatorGrading.even ∧
      0 ≤ M ∧ 0 ≤ N ∧ M + N = 1 ∧ (∀ a ∈ A₁, M * a ∈ compactOperator A E E) ∧
      (∀ a ∈ A₂, N * a ∈ compactOperator A E E) ∧
      ∀ d ∈ Δ, M * d - d * M ∈ compactOperator A E E := by
  let J := compactSubalgebra A E
  let := CStarAlgebra.spectralOrder J
  have := CStarAlgebra.spectralOrderedRing J
  let := CStarAlgebra.spectralOrder 𝓜(ℂ, J)
  have := CStarAlgebra.spectralOrderedRing 𝓜(ℂ, J)
  set Φ := multiplierStarAlgEquiv A E
  let Ψ : AdjointableMap A E E →⋆ₙₐ[ℂ] 𝓜(ℂ, J) := NonUnitalStarAlgHom.ofClass Φ
  have hΦi : Isometry Φ := StarAlgEquiv.isometry Φ
  have hclosed (B : NonUnitalStarSubalgebra ℂ (AdjointableMap A E E))
      [IsClosed (B : Set (AdjointableMap A E E))] : IsClosed (B.map Ψ : Set 𝓜(ℂ, J)) :=
    hΦi.isClosedEmbedding.isClosedMap _ ‹IsClosed (B : Set (AdjointableMap A E E))›
  have := hclosed A₁
  have := hclosed A₂
  have hgr (T) : (compactOperatorGrading S).multiplier (Ψ T) = Ψ (S.operatorGrading T) :=
    multiplier_compactOperatorGrading S T
  have hmem (T) : Ψ T ∈ DoubleCentralizer.coeTwoSidedIdeal ℂ J ↔ T ∈ compactOperator A E E :=
    multiplierStarAlgEquiv_mem_coeTwoSidedIdeal_iff T
  obtain ⟨M, N, hM, hN, hM0, hN0, hMN, hMA, hNA, hMd⟩ :=
    (compactOperatorGrading S).exists_add_eq_one_of_gradedDerives
      (exists_isStrictlyPositive_toNonUnitalStarSubalgebra hE) (A₁.map Ψ) (A₂.map Ψ)
      (exists_isStrictlyPositive_map Ψ hΦi.continuous A₁ h₁)
      (exists_isStrictlyPositive_map Ψ hΦi.continuous A₂ h₂)
      (by rintro _ ⟨a, ha, rfl⟩; exact ⟨_, hγ a ha, (hgr a).symm⟩)
      (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        rw [← map_mul]
        exact (hmem _).mpr (h₁₂ a ha b hb))
      (Δ := Ψ '' Δ) (hΔ.image hΦi.continuous)
      (by
        rintro _ ⟨d, hd', rfl⟩
        exact gradedDerives_map _ _ Ψ hgr (hd d hd'))
  have hΨ (m) : Ψ (Φ.symm m) = m := Φ.apply_symm_apply m
  have heven (m) (hm : m ∈ (compactOperatorGrading S).multiplier.even) :
      Φ.symm m ∈ S.operatorGrading.even := by
    refine StarGrading.mem_even.mpr (Φ.injective ?_)
    change Ψ _ = Ψ _
    rw [← hgr, hΨ, StarGrading.mem_even.mp hm]
  refine ⟨Φ.symm M, Φ.symm N, heven M hM, heven N hN, map_nonneg Φ.symm hM0,
    map_nonneg Φ.symm hN0, by rw [← map_add, hMN, map_one],
    fun a ha ↦ (hmem _).mp ?_, fun a ha ↦ (hmem _).mp ?_, fun d hd' ↦ (hmem _).mp ?_⟩
  · rw [map_mul, hΨ]
    exact hMA _ ⟨a, ha, rfl⟩
  · rw [map_mul, hΨ]
    exact hNA _ ⟨a, ha, rfl⟩
  · rw [map_sub, map_mul, map_mul, hΨ]
    exact hMd _ ⟨d, hd', rfl⟩

end TauCeti.CStarModuleGrading
