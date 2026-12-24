/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.NumberTheory.LocalField.Lattice

/-!
# Open subgroups normal in a larger group separate the image of a representation

Let `G` be a group, and let `Γ` be a compact topological group with a homomorphism `j : Γ → G` with
normal image, for example the geometric Galois group in a Weil group. Let `ρ` be a representation of
`G` on a finite-dimensional vector space `V` over a field `E` with the topology of a valuation, for
example a nonarchimedean local field or an algebraic closure of one, such that `Γ` acts
continuously. No topology on `G` is involved.

In general no lattice in `V` is stable under `G`, but the `𝒪[E]`-span `A` of `ρ (j Γ)` in `End V` is
stable under conjugation by `G`. It is open in its `E`-span, so for `c ≠ 0` in `E` the elements `γ`
with `ρ (j γ) - 1 ∈ c • A` form an open subgroup of `Γ`, whose image in `G` is normal. Since `Γ` is
compact, `A` is bounded, so the intersection of the subgroups for all `c` acts trivially.

So an element of `Γ` acts trivially on `V` as soon as it lies in every open subgroup of `Γ` whose
image in `G` is normal.

## Main results

* `Representation.apply_eq_one_of_forall_isOpen_normal_map`: the open subgroups of `Γ` with normal
  image in `G` detect the elements of `Γ` that act nontrivially.

## References

* C. Xue, *Smoothness of cohomology sheaves of stacks of shtukas*, Section 1.2, for the use of this
  statement for the Frobenius–Weil group.
-/

public section

open Module ValuativeRel Set Submodule

/-- A compact subset of a field with the topology of a valuation is bounded. -/
private theorem exists_ne_zero_forall_valuation_le {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsValuativeTopology E] {C : Set E} (hC : IsCompact C) :
    ∃ d : E, d ≠ 0 ∧ ∀ y ∈ C, valuation E y ≤ valuation E d := by
  have : Nonempty {d : E // d ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  let B (d : {d : E // d ≠ 0}) : Set E := {y | valuation E y ≤ valuation E d}
  have hB (d) : IsOpen (B d) := by
    have h : B d = (· / (d : E)) ⁻¹' 𝒪[E] := by
      ext y
      simp [B, Valuation.mem_integer_iff, div_le_one₀, pos_iff_ne_zero, d.property]
    exact h ▸ Valuation.isOpen_integer.preimage (by fun_prop)
  have hCB : C ⊆ ⋃ d, B d := fun y _ ↦ mem_iUnion.2 <| by
    obtain rfl | hy := eq_or_ne y 0
    · exact ⟨⟨1, one_ne_zero⟩, by simp [B]⟩
    · exact ⟨⟨y, hy⟩, le_refl (valuation E y)⟩
  have hmono {d e : {d : E // d ≠ 0}} (h : valuation E d ≤ valuation E e) : B d ⊆ B e :=
    fun y hy ↦ by
      rw [mem_ofPred_eq] at hy ⊢
      exact hy.trans h
  obtain ⟨d, hd⟩ := hC.elim_directed_cover B hB hCB fun d e ↦
    (le_total (valuation E d) (valuation E e)).elim (fun h ↦ ⟨e, hmono h, subset_rfl⟩)
      fun h ↦ ⟨d, subset_rfl, hmono h⟩
  exact ⟨d, d.property, fun y hy ↦ hd hy⟩

namespace Representation

variable {E V : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsValuativeTopology E]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] [TopologicalSpace V] [IsModuleTopology E V]
  {G Γ : Type*} [Group G] [Group Γ] [TopologicalSpace Γ]

omit [TopologicalSpace E] [IsValuativeTopology E] [FiniteDimensional E V] [TopologicalSpace V]
  [IsModuleTopology E V] [TopologicalSpace Γ] in
/-- The span over the valuation ring of the operators of a normal subgroup is stable under
multiplication by these operators and under conjugation. -/
private theorem span_range_stable {j : Γ →* G} (hj : j.range.Normal) (ρ : Representation E G V) :
    (∀ γ, ∀ a ∈ span 𝒪[E] (range fun γ ↦ ρ (j γ)), ρ (j γ) * a ∈
      span 𝒪[E] (range fun γ ↦ ρ (j γ))) ∧
    ∀ g, ∀ a ∈ span 𝒪[E] (range fun γ ↦ ρ (j γ)), ρ g * a * ρ g⁻¹ ∈
      span 𝒪[E] (range fun γ ↦ ρ (j γ)) := by
  refine ⟨fun γ ↦ ?_, fun g ↦ ?_⟩
  · refine (span_le (p := (span 𝒪[E] (range fun γ ↦ ρ (j γ))).comap
      (LinearMap.mulLeft 𝒪[E] (ρ (j γ))))).2 ?_
    rintro _ ⟨δ, rfl⟩
    exact subset_span ⟨γ * δ, by simp⟩
  · refine (span_le (p := (span 𝒪[E] (range fun γ ↦ ρ (j γ))).comap
      (LinearMap.mulRight 𝒪[E] (ρ g⁻¹) ∘ₗ LinearMap.mulLeft 𝒪[E] (ρ g)))).2 ?_
    rintro _ ⟨δ, rfl⟩
    obtain ⟨δ', hδ'⟩ := hj.conj_mem (j δ) ⟨δ, rfl⟩ g
    exact subset_span ⟨δ', by simp [hδ']⟩

omit [TopologicalSpace V] [IsModuleTopology E V] in
/-- If `γ` lies in every open subgroup of `Γ` whose image in `G` is normal, then it acts as the
identity modulo all nonzero multiples of the span of the operators of `Γ`. -/
private theorem exists_smul_eq_apply_sub_one {j : Γ →* G} (hj : j.range.Normal)
    (ρ : Representation E G V) (hr : Continuous fun γ ↦ ρ (j γ)) {γ : Γ}
    (hγ : ∀ U : Subgroup Γ, IsOpen (U : Set Γ) → (U.map j).Normal → γ ∈ U) {c : E} (hc : c ≠ 0) :
    ∃ a ∈ span 𝒪[E] (range fun γ ↦ ρ (j γ)), c • a = ρ (j γ) - 1 := by
  obtain ⟨hmul, hconj⟩ := span_range_stable hj ρ
  set A := span 𝒪[E] (range fun γ ↦ ρ (j γ))
  have hρA (γ : Γ) : ρ (j γ) ∈ A := subset_span ⟨γ, rfl⟩
  have h1 : 1 ∈ A := by simpa using hρA 1
  let U : Subgroup Γ :=
    { carrier := {γ | ∃ a ∈ A, c • a = ρ (j γ) - 1}
      one_mem' := ⟨0, zero_mem _, by simp⟩
      mul_mem' := by
        rintro a b ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩
        refine ⟨ρ (j a) * y + x, add_mem (hmul a y hy) hx, ?_⟩
        rw [smul_add, ← mul_smul_comm, hxa, hyb]
        simp [mul_sub]
      inv_mem' := by
        rintro a ⟨x, hx, hxa⟩
        refine ⟨-(ρ (j a⁻¹) * x), neg_mem (hmul _ x hx), ?_⟩
        rw [smul_neg, ← mul_smul_comm, hxa, mul_sub, ← map_mul ρ, ← map_mul j]
        simp }
  refine hγ U ?_ ⟨?_⟩
  · have : IsTopologicalAddGroup (End E V) := IsModuleTopology.isTopologicalAddGroup E _
    have : ContinuousSMul E (End E V) := IsModuleTopology.toContinuousSMul E _
    have hspan (a) (ha : a ∈ A) : c⁻¹ • a ∈ span E (A : Set (End E V)) :=
      smul_mem _ _ (subset_span ha)
    convert (A.isOpen_preimage_val_span (E := E)).preimage (Continuous.subtype_mk
      ((hr.sub continuous_const).const_smul c⁻¹) fun γ ↦ hspan _ (sub_mem (hρA γ) h1)) using 1
    ext δ
    exact ⟨fun ⟨a, ha, h⟩ ↦ by simpa [← h, inv_smul_smul₀ hc] using ha,
      fun h ↦ ⟨_, h, smul_inv_smul₀ hc _⟩⟩
  · rintro _ ⟨δ, ⟨x, hx, hxδ⟩, rfl⟩ g
    obtain ⟨δ', hδ'⟩ := hj.conj_mem (j δ) ⟨δ, rfl⟩ g
    refine ⟨δ', ⟨ρ g * x * ρ g⁻¹, hconj g x hx, ?_⟩, hδ'⟩
    rw [← smul_mul_assoc, ← mul_smul_comm, hxδ, hδ']
    simp [mul_sub, sub_mul, ← map_mul]

/-- **Open subgroups with normal image separate.** Let `Γ` be a compact topological group with a
homomorphism `j : Γ → G` with normal image, and let `ρ` be a finite-dimensional representation of
`G` over a field with the topology of a valuation such that `Γ` acts continuously. If `γ ∈ Γ` lies
in every open subgroup of `Γ` whose image in `G` is normal, then `j γ` acts trivially. -/
theorem apply_eq_one_of_forall_isOpen_normal_map [CompactSpace Γ] {j : Γ →* G}
    [hj : j.range.Normal] (ρ : Representation E G V) (hρ : ∀ v, Continuous fun γ ↦ ρ (j γ) v)
    {γ : Γ}
    (hγ : ∀ U : Subgroup Γ, IsOpen (U : Set Γ) → (U.map j).Normal → γ ∈ U) : ρ (j γ) = 1 := by
  have hr : Continuous fun γ ↦ ρ (j γ) := ((finBasis E V).continuous_iff_apply _).2 fun i ↦ hρ _
  by_cases hE : ∃ c : E, c ≠ 0 ∧ valuation E c < 1
  · -- a linear form is bounded on the span of the operators of `Γ`, hence zero on `ρ (j γ) - 1`
    refine sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff E _).1 fun φ ↦ ?_)
    obtain ⟨d, hd, hdφ⟩ := exists_ne_zero_forall_valuation_le
      (isCompact_range ((IsModuleTopology.continuous_of_linearMap φ).comp hr))
    have hbound (a) (ha : a ∈ span 𝒪[E] (range fun γ ↦ ρ (j γ))) :
        valuation E (φ a) ≤ valuation E d := by
      induction ha using span_induction with
      | mem a ha => obtain ⟨δ, rfl⟩ := ha; exact hdφ _ ⟨δ, rfl⟩
      | zero => simp
      | add a b _ _ ha hb => exact map_add φ a b ▸ (valuation E).map_add_le ha hb
      | smul x a _ ha =>
        rw [← algebraMap_smul E, map_smul, smul_eq_mul, map_mul]
        exact mul_le_of_le_one_of_le x.property ha
    by_contra h
    obtain ⟨e, he, he1⟩ := hE
    have hc : e * φ (ρ (j γ) - 1) / d ≠ 0 := div_ne_zero (mul_ne_zero he h) hd
    obtain ⟨a, ha, hac⟩ := exists_smul_eq_apply_sub_one hj ρ hr hγ hc
    have ha' : e * φ a = d := by
      have h' := congrArg φ hac
      rw [map_smul, smul_eq_mul] at h'
      field_simp at h'
      exact h'
    have ha0 : φ a ≠ 0 := right_ne_zero_of_mul (ha' ▸ hd)
    refine (hbound a ha).not_gt ?_
    rw [← ha', map_mul]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 ((valuation E).ne_zero_iff.2 ha0)) he1
  · -- the topology is discrete, so the kernel of `ρ ∘ j` is open
    have : DiscreteTopology E := by
      refine discreteTopology_of_isOpen_singleton_zero ?_
      have h : ({0} : Set E) = {c | (valuation E).restrict c < 1} := by
        ext c
        have := not_exists.1 hE c
        by_cases hc : c = 0 <;> simp_all [Valuation.restrict_lt_one_iff]
      exact h ▸ Valuation.isOpen_ball 1
    have : DiscreteTopology (End E V) := .of_continuous_injective
      (IsModuleTopology.continuous_of_linearMap (finBasis E (End E V)).equivFun.toLinearMap)
      (finBasis E (End E V)).equivFun.injective
    refine hγ (MonoidHom.ker (ρ.comp j)) ((isOpen_discrete {1}).preimage hr) ?_
    rw [← MonoidHom.comap_ker, Subgroup.map_comap_eq]
    infer_instance

end Representation
