/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry.FixingSubgroup
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Transvection.Basic

/-!
# Generating a symplectic plane by two transvection subgroups

For an alternating form over a field, two vectors with nonzero pairing generate a
nondegenerate plane. The transvection subgroups along them generate the transvections
in every direction in that plane. If the ambient form is nondegenerate, they generate
exactly the pointwise stabilizer of the orthogonal complement.

This is the group-theoretic step of Lawrence–Venkatesh, Lemma 2.13. We start with
both full parameter families. There are no restrictions on the characteristic or
the dimension of the ambient space.
-/

public section

open Submodule

namespace LinearMap.BilinForm.IsAlt

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {ω : LinearMap.BilinForm K V} (hω : ω.IsAlt) {e f : V}

/-- Two transvection subgroups with nonorthogonal directions generate the transvections
along the entire plane spanned by those directions. -/
theorem symplecticTransvection_mem_of_mem_span_pair {H : Subgroup ω.isometryGroup}
    (hef : ω e f ≠ 0) (he : ∀ t, hω.symplecticTransvection e t ∈ H)
    (hf : ∀ t, hω.symplecticTransvection f t ∈ H)
    {v : V} (hv : v ∈ span K {e, f}) (r : K) : hω.symplecticTransvection v r ∈ H := by
  obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hv
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero, symplecticTransvection_smul]
    exact he _
  -- Conjugate the transvection along b • f by the shear sending b • f to a • e + b • f.
  have hbf : hω.symplecticTransvection (b • f) r ∈ H := by
    rw [symplecticTransvection_smul]
    exact hf _
  have ht := he (a / (b * ω e f))
  have hm := H.mul_mem (H.mul_mem ht hbf) (H.inv_mem ht)
  rw [mul_symplecticTransvection_mul_inv, symplecticTransvection_apply, map_smul,
    smul_eq_mul, div_mul_cancel₀ _ (mul_ne_zero hb hef), add_comm] at hm
  exact hm

/-- Once an isometry fixes the first vector of the plane as well as the orthogonal
complement, it can only shear the second vector along the first. -/
private theorem eq_shear_of_fixes_orthogonal (hsep : ω.SeparatingRight) (hef : ω e f ≠ 0)
    {g : ω.isometryGroup} (hg : g ∈ fixingSubgroup ω.isometryGroup
      (ω.orthogonal (span K {e, f}) : Set V)) (hge : (g : V ≃ₗ[K] V) e = e) :
    ∃ t, g = hω.symplecticTransvection e t := by
  have hf : f ∈ span K {e, f} := subset_span (by simp)
  have hc := hω.isCompl_span_pair_orthogonal_of_isUnit (isUnit_iff_ne_zero.mpr hef)
  obtain ⟨a, b, hb⟩ := mem_span_pair.mp
    (ω.apply_mem_of_mem_fixingSubgroup_orthogonal_of_sup_eq_top hω.isRefl hsep hc.sup_eq_top hg hf)
  have heq := LinearMap.isometryGroup_map_app ω g e f
  rw [hge, ← hb, map_add, map_smul, map_smul, hω.self_eq_zero, smul_zero, zero_add,
    smul_eq_mul] at heq
  have hb1 : b = 1 := mul_right_cancel₀ hef (heq.trans (one_mul _).symm)
  subst b
  refine ⟨a / ω e f, Subtype.ext (LinearEquiv.ext fun x ↦ ?_)⟩
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_sup.mp (hc.sup_eq_top ▸ mem_top (x := x))
  obtain ⟨c, d, rfl⟩ := mem_span_pair.mp hp
  have hgq := (mem_fixingSubgroup_iff _).mp hg q hq
  rw [MulAction.subgroup_smul_def, LinearEquiv.smul_def] at hgq
  have heq' := (mem_orthogonal_span_pair_iff.mp hq).1
  simp only [map_add, map_smul, hge, ← hb, hgq, symplecticTransvection_apply,
    hω.self_eq_zero, heq', mul_zero, zero_smul, add_zero, one_smul, div_mul_cancel₀ _ hef]
  rw [add_comm f]

/-- A nonzero vector in the plane can be reached from `e` with at most two transvections
in the plane. If the pairing vanishes, use `f` as an intermediate vector. -/
private theorem exists_smul_eq_of_mem_plane {H : Subgroup ω.isometryGroup} (hef : ω e f ≠ 0)
    (hH : ∀ v ∈ span K {e, f}, ∀ r, hω.symplecticTransvection v r ∈ H)
    {v : V} (hv : v ∈ span K {e, f}) (hv0 : v ≠ 0) : ∃ k ∈ H, k • e = v := by
  have step {x y : V} (hx : x ∈ span K {e, f}) (hy : y ∈ span K {e, f})
      (hne : ω y x ≠ 0) : ∃ k ∈ H, k • x = y :=
    ⟨_, hH _ (sub_mem hy hx) _, by
      rw [MulAction.subgroup_smul_def, LinearEquiv.smul_def]
      exact hω.symplecticTransvection_sub_apply hne⟩
  have he : e ∈ span K {e, f} := subset_span (by simp)
  have hf : f ∈ span K {e, f} := subset_span (by simp)
  by_cases hve : ω v e = 0
  · have hvf : ω v f ≠ 0 := by
      intro hvf
      have hc := hω.isCompl_span_pair_orthogonal_of_isUnit (isUnit_iff_ne_zero.mpr hef)
      exact hv0 (disjoint_def.mp hc.disjoint v hv (mem_orthogonal_span_pair_iff.mpr
        ⟨hω.isRefl.eq_zero hve, hω.isRefl.eq_zero hvf⟩))
    obtain ⟨k, hk, hke⟩ := step he hf (fun h ↦ hef (hω.isRefl.eq_zero h))
    obtain ⟨l, hl, hlf⟩ := step hf hv hvf
    exact ⟨l * k, H.mul_mem hl hk, by rw [mul_smul, hke, hlf]⟩
  exact step he hv hve

/-- **Generation on a symplectic plane.** For two vectors with nonzero pairing in a
nondegenerate alternating space, the subgroup generated by the two full parameter families
is precisely the group of isometries acting trivially on the orthogonal complement of
their span. Here `Subgroup.closure` denotes ordinary group generation. -/
theorem closure_range_symplecticTransvection_union_range_eq_fixingSubgroup
    (hsep : ω.SeparatingRight) (hef : ω e f ≠ 0) :
    Subgroup.closure (Set.range (hω.symplecticTransvection e) ∪
      Set.range (hω.symplecticTransvection f)) =
      fixingSubgroup ω.isometryGroup (ω.orthogonal (span K {e, f}) : Set V) := by
  let H := Subgroup.closure (Set.range (hω.symplecticTransvection e) ∪
    Set.range (hω.symplecticTransvection f))
  let S := fixingSubgroup ω.isometryGroup (ω.orthogonal (span K {e, f}) : Set V)
  have hHS : H ≤ S := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro g hg
    refine (mem_fixingSubgroup_iff _).mpr fun x hx ↦ ?_
    rw [MulAction.subgroup_smul_def, LinearEquiv.smul_def]
    rcases hg with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · simp [(mem_orthogonal_span_pair_iff.mp hx).1]
    · simp [(mem_orthogonal_span_pair_iff.mp hx).2]
  refine le_antisymm hHS ?_
  intro g hg
  have he : ∀ t, hω.symplecticTransvection e t ∈ H :=
    fun t ↦ Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)
  have hf : ∀ t, hω.symplecticTransvection f t ∈ H :=
    fun t ↦ Subgroup.subset_closure (Or.inr ⟨t, rfl⟩)
  have hc := hω.isCompl_span_pair_orthogonal_of_isUnit (isUnit_iff_ne_zero.mpr hef)
  have hge := ω.apply_mem_of_mem_fixingSubgroup_orthogonal_of_sup_eq_top hω.isRefl hsep
    hc.sup_eq_top hg
    (show e ∈ span K {e, f} from subset_span (by simp))
  have he0 : e ≠ 0 := fun h ↦ hef (by simp [h])
  obtain ⟨k, hk, hke⟩ := hω.exists_smul_eq_of_mem_plane hef
    (fun _ hv ↦ hω.symplecticTransvection_mem_of_mem_span_pair hef he hf hv)
    hge ((map_ne_zero_iff _ (g : V ≃ₗ[K] V).injective).mpr he0)
  -- After matching the image of e, the remaining factor is a shear along e.
  have hfix : (k⁻¹ * g) • e = e := by
    rw [mul_smul, inv_smul_eq_iff]
    rw [MulAction.subgroup_smul_def g, LinearEquiv.smul_def]
    exact hke.symm
  rw [MulAction.subgroup_smul_def, LinearEquiv.smul_def] at hfix
  obtain ⟨r, hr⟩ := hω.eq_shear_of_fixes_orthogonal hsep hef
    (S.mul_mem (S.inv_mem (hHS hk)) hg) hfix
  have hkg : k⁻¹ * g ∈ H := hr.symm ▸ he r
  simpa only [mul_inv_cancel_left] using H.mul_mem hk hkg

end LinearMap.BilinForm.IsAlt
