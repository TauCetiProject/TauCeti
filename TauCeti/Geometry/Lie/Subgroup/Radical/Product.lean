/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Radical.Centralizer
import TauCeti.Geometry.Lie.Subgroup.LogProduct

/-!
# A local product with a normal subgroup

If two closed subgroups supply all Lie directions and the first one is
normal, their product covers a neighborhood. The Trotter product formula
keeps the first factor in the normal subgroup after the second factor has
been removed.
-/

public section

open Set Filter Topology NormedSpace TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H N C : Subgroup Aˣ} {x y : A}

private theorem tendsto_expUnit_smul_mul_pow (x y : A) :
    Tendsto (fun n : ℕ ↦ (TauCeti.expUnit ((1 / (n : ℝ)) • x) *
      TauCeti.expUnit ((1 / (n : ℝ)) • y)) ^ n) atTop (𝓝 (TauCeti.expUnit (x + y))) := by
  have := FiniteDimensional.completeSpace ℝ A
  have h := tendsto_lieExp_smul_mul_lieExp_smul_pow (I := 𝓘(ℝ, A)) (G := Aˣ)
    (unitsLieAlgebraEquiv.symm x) (unitsLieAlgebraEquiv.symm y) 1
  simpa only [lieExp_eq_expUnit, map_add, map_smul, LinearEquiv.apply_symm_apply, one_smul] using h

private theorem mul_pow_mul_inv_mem_of_normalizer {G : Type*} [Group G] {D : Subgroup G}
    {a b : G} (ha : a ∈ D) (hb : b ∈ Subgroup.normalizer (D : Set G)) (n : ℕ) :
    (a * b) ^ n * (b ^ n)⁻¹ ∈ D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_inv_rev]
    simpa only [mul_assoc] using D.mul_mem ha ((Subgroup.mem_normalizer_iff.mp hb _).mp ih)

/-- If `x` is tangent to the normal subgroup, then removing the
exponential of `y` from that of `x + y` gives a member of the subgroup. -/
theorem expUnit_add_mul_inv_mem_of_normalizer (hN : IsClosed (N : Set Aˣ))
    (hC : IsClosed (C : Set Aˣ)) (hn : C ≤ Subgroup.normalizer (N : Set Aˣ))
    (hx : x ∈ N.linearLieSubalgebra) (hy : y ∈ C.linearLieSubalgebra) :
    TauCeti.expUnit (x + y) * (TauCeti.expUnit y)⁻¹ ∈ N := by
  have := FiniteDimensional.completeSpace ℝ A
  have ht := (tendsto_expUnit_smul_mul_pow x y).mul_const (TauCeti.expUnit y)⁻¹
  apply hN.mem_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have he : TauCeti.expUnit ((1 / (n : ℝ)) • y) ^ n = TauCeti.expUnit y := by
    rw [← TauCeti.expUnitHom_apply, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hn'.ne'), TauCeti.expUnitHom_apply, one_smul]
  have hx' := Subgroup.mem_linearLieAlgebra_iff.mp
    ((Subgroup.mem_linearLieSubalgebra_iff hN).mp hx) (1 / n)
  have hy' := Subgroup.mem_linearLieAlgebra_iff.mp
    ((Subgroup.mem_linearLieSubalgebra_iff hC).mp hy) (1 / n)
  have hm := mul_pow_mul_inv_mem_of_normalizer hx' (hn hy') n
  rwa [he] at hm

private theorem exists_split {E : Type*} [AddCommGroup E] [Module ℝ E] (V W : Submodule ℝ E) :
    ∃ p : E →ₗ[ℝ] E, (∀ x, p x ∈ W) ∧ ∀ x ∈ V ⊔ W, x - p x ∈ V := by
  let f := V.subtype.coprod W.subtype
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨q, hq⟩ := s.exists_extend
  refine ⟨W.subtype.comp ((LinearMap.snd ℝ V W).comp q), fun x ↦ (q x).2.property, ?_⟩
  intro x hx
  have hxf : x ∈ f.range := by
    unfold f
    rwa [LinearMap.range_coprod, V.range_subtype, W.range_subtype]
  let z : f.range := ⟨x, hxf⟩
  have he : f (q x) = x := by
    have h : q x = s z := DFunLike.congr_fun hq z
    rw [h]
    exact congrArg Subtype.val (DFunLike.congr_fun hs z)
  change (q x).1.val + (q x).2.val = x at he
  change x - (q x).2.val ∈ V
  rw [← eq_sub_iff_add_eq.mpr he]
  exact (q x).1.property

/-- A locally continuous choice of the second factor in a product
of two closed subgroups with the first one normal. -/
theorem exists_local_factor_of_normalizer (hH : IsClosed (H : Set Aˣ))
    (hN : IsClosed (N : Set Aˣ)) (hC : IsClosed (C : Set Aˣ))
    (hn : C ≤ Subgroup.normalizer (N : Set Aˣ))
    (hle : H.linearLieSubalgebra.toSubmodule ≤
      N.linearLieSubalgebra.toSubmodule ⊔ C.linearLieSubalgebra.toSubmodule) :
    ∃ f : Aˣ → Aˣ, ContinuousAt f 1 ∧ f 1 = 1 ∧ (∀ g, f g ∈ C) ∧
      ∀ᶠ g in 𝓝[(H : Set Aˣ)] 1, g * (f g)⁻¹ ∈ N := by
  have := FiniteDimensional.completeSpace ℝ A
  obtain ⟨p, hp, hd⟩ := exists_split N.linearLieSubalgebra.toSubmodule
    C.linearLieSubalgebra.toSubmodule
  let f := fun g : Aˣ ↦ TauCeti.expUnit (p (log g.val))
  refine ⟨f, ?_, by simp [f], ?_, ?_⟩
  · have h : ContinuousAt (fun g : Aˣ ↦ log g.val) 1 :=
      (analyticAt_log_one ℝ A).continuousAt.comp_of_eq Units.continuous_val.continuousAt rfl
    exact TauCeti.continuous_expUnit.continuousAt.comp
      (p.continuous_of_finiteDimensional.continuousAt.comp h)
  · intro g
    have h := Subgroup.mem_linearLieAlgebra_iff.mp
      ((Subgroup.mem_linearLieSubalgebra_iff hC).mp (hp (log g.val))) 1
    rwa [one_smul] at h
  rw [nhdsWithin_eq_map_subtypeVal H.one_mem, eventually_map]
  have ht : Tendsto (fun g : H ↦ g.val.val) (𝓝 1) (𝓝 1) :=
    (Units.continuous_val.comp continuous_subtypeVal).continuousAt
  filter_upwards [eventually_log_mem_linearLieAlgebra_of_isClosed hH,
    ht.eventually (eventually_exp_log A)] with g hg he
  have hm := expUnit_add_mul_inv_mem_of_normalizer hN hC hn
    (hd _ (hle ((Subgroup.mem_linearLieSubalgebra_iff hH).mpr hg))) (hp (log g.val.val))
  have he' : TauCeti.expUnit (log g.val.val) = g.val := by
    apply Units.ext
    rw [TauCeti.expUnit_coe, he]
  rwa [sub_add_cancel, he'] at hm

/-- One can choose the slice factor continuously at the identity.
The remaining factor lies in `N` near the identity of `H`. -/
theorem exists_local_centralizerModRadical_factor (hH : IsClosed (H : Set Aˣ))
    (hN : IsClosed (N : Set Aˣ)) (hle : N ≤ H)
    (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) :
    ∃ f : Aˣ → Aˣ, ContinuousAt f 1 ∧ f 1 = 1 ∧ (∀ g, f g ∈ centralizerModRadical H N) ∧
      ∀ᶠ g in 𝓝[(H : Set Aˣ)] 1, g * (f g)⁻¹ ∈ N :=
  exists_local_factor_of_normalizer hH hN (isClosed_centralizerModRadical hH N)
    ((centralizerModRadical_le H N).trans hn)
    (linearLieSubalgebra_le_sup_centralizerModRadical hH hle hn)

/-- Each element of `H` sufficiently close to the identity is the product
of small elements of `N` and of the slice. -/
theorem eventually_exists_mul_centralizerModRadical (hH : IsClosed (H : Set Aˣ))
    (hN : IsClosed (N : Set Aˣ)) (hle : N ≤ H)
    (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) {B : Set Aˣ} (hb : B ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝[(H : Set Aˣ)] 1, ∃ n ∈ N, ∃ c ∈ centralizerModRadical H N,
      n ∈ B ∧ c ∈ B ∧ g = n * c := by
  obtain ⟨f, hf, h1, hc, he⟩ := exists_local_centralizerModRadical_factor hH hN hle hn
  have ht : Tendsto f (𝓝[(H : Set Aˣ)] 1) (𝓝 1) := by
    simpa only [h1] using hf.tendsto.mono_left (nhdsWithin_le_nhds (s := (H : Set Aˣ)))
  have ht' : Tendsto (fun g ↦ g * (f g)⁻¹) (𝓝[(H : Set Aˣ)] 1) (𝓝 1) := by
    simpa using (show Tendsto id (𝓝[(H : Set Aˣ)] 1) (𝓝 1) from nhdsWithin_le_nhds).mul ht.inv
  filter_upwards [he, ht hb, ht' hb] with g hg hc' hn'
  exact ⟨_, hg, _, hc g, hn', hc', (inv_mul_cancel_right _ _).symm⟩

end Subgroup
