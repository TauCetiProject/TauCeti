/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic

/-!
# Norm determinants on a sum of two subspaces

Let `U` and `W` be disjoint subspaces of a finite-dimensional inner product space and let `B` be an
injective linear map. The volume growth of `B` on `U ⊔ W` differs from the product of the volume
growths on `U` and on `W` by the ratio of the volumes spanned by unit frames of the pairs
`(B U, B W)` and `(U, W)`. The volume spanned by a pair is bounded above, and it bounds from below
the distance between vectors of the two subspaces. The constants below depend on `U` and `W` but
not on `B`, so the estimates apply uniformly to a sequence of maps.

## Main results

* `LinearMap.exists_normDet_domRestrict_sup_le`: `normDet` on `U ⊔ W` is at most a constant times
  the product of the `normDet`s on `U` and on `W`, and it is smaller than that when some `B u` with
  `u ∈ U` is close to some `B w` with `w ∈ W`, relative to its norm.
-/

public section

open Module

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The addition map `(u, w) ↦ u + w` from the Euclidean product of two subspaces. -/
private noncomputable def sumMap (U W : Submodule 𝕜 E) : WithLp 2 (U × W) →ₗ[𝕜] E :=
  U.subtype.coprod W.subtype ∘ₗ (WithLp.linearEquiv 2 𝕜 (U × W)).toLinearMap

omit [FiniteDimensional 𝕜 E] in
private theorem sumMap_apply {U W : Submodule 𝕜 E} (p : WithLp 2 (U × W)) :
    sumMap U W p = (p.fst : E) + (p.snd : E) := by
  simp [sumMap]

omit [FiniteDimensional 𝕜 E] in
private theorem norm_sumMap_apply_le {U W : Submodule 𝕜 E} (p : WithLp 2 (U × W)) :
    ‖sumMap U W p‖ ≤ 2 * ‖p‖ := by
  rw [sumMap_apply, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (WithLp.norm_fst_le _ p)
    (WithLp.norm_snd_le _ p))

private theorem normDet_sumMap_pos {U W : Submodule 𝕜 E} (h : Disjoint U W) :
    0 < (sumMap U W).normDet := by
  refine lt_of_le_of_ne (normDet_nonneg _) (Ne.symm ?_)
  rw [Ne, normDet_eq_zero_iff_ker_ne_bot, not_not, ker_eq_bot']
  intro p hp
  rw [sumMap_apply] at hp
  have hu : (p.fst : E) = 0 := by
    refine Submodule.disjoint_def.1 h _ p.fst.property ?_
    rw [eq_neg_of_add_eq_zero_left hp]
    exact W.neg_mem p.snd.property
  rw [hu, zero_add] at hp
  exact (WithLp.ext_iff 2).2 (Prod.ext (Subtype.ext hu) (Subtype.ext hp))

/-- The volume of a pair of subspaces bounds the distance between their vectors from below. -/
private theorem normDet_sumMap_mul_norm_le {U W : Submodule 𝕜 E} {u w : E} (hu : u ∈ U)
    (hw : w ∈ W) :
    (sumMap U W).normDet * ‖u‖ ≤ 2 ^ finrank 𝕜 (WithLp 2 (U × W)) * ‖u - w‖ := by
  set p : WithLp 2 (U × W) := WithLp.toLp 2 (⟨u, hu⟩, -⟨w, hw⟩)
  have hp : sumMap U W p = u - w := by simp [sumMap_apply, p, sub_eq_add_neg]
  have hup : ‖u‖ ≤ ‖p‖ := WithLp.norm_fst_le _ p
  rcases eq_or_ne p 0 with h0 | h0
  · rw [le_antisymm (by simpa [h0] using hup) (norm_nonneg u), mul_zero]
    positivity
  have hpow : ‖toContinuousLinearMap (sumMap U W)‖ ^ (finrank 𝕜 (WithLp 2 (U × W)) - 1) ≤
      2 ^ finrank 𝕜 (WithLp 2 (U × W)) :=
    (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_two
      norm_sumMap_apply_le) _).trans (pow_le_pow_right₀ one_le_two (Nat.sub_le _ _))
  have hstretch := minimalStretch_nonneg (sumMap U W)
  calc (sumMap U W).normDet * ‖u‖ ≤ ‖toContinuousLinearMap (sumMap U W)‖ ^
        (finrank 𝕜 (WithLp 2 (U × W)) - 1) * (sumMap U W).minimalStretch * ‖p‖ := by
        gcongr
        exact normDet_le_norm_pow_mul_minimalStretch (finrank_pos_iff_exists_ne_zero.2 ⟨p, h0⟩) _
    _ ≤ 2 ^ finrank 𝕜 (WithLp 2 (U × W)) * ‖u - w‖ := by
        rw [mul_assoc, ← hp]
        gcongr
        exact minimalStretch_mul_norm_le_norm_apply _ _

omit [FiniteDimensional 𝕜 F] in
/-- The norm determinant depends only on the inner products of the values. -/
private theorem normDet_eq_of_inner_eq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    {f : E →ₗ[𝕜] F} {g : E →ₗ[𝕜] G} (h : ∀ x y, inner 𝕜 (f x) (f y) = inner 𝕜 (g x) (g y)) :
    f.normDet = g.normDet := by
  refine (sq_eq_sq₀ f.normDet_nonneg g.normDet_nonneg).1 (RCLike.ofReal_injective (K := 𝕜) ?_)
  rw [f.normDet_sq_eq_det_gram (stdOrthonormalBasis 𝕜 E),
    g.normDet_sq_eq_det_gram (stdOrthonormalBasis 𝕜 E)]
  congr 1
  ext i j
  exact h _ _

omit [FiniteDimensional 𝕜 F] in
/-- The volume growth of an injective `B` on `U ⊔ W`, corrected by the volumes of the pairs
`(U, W)` and `(B U, B W)`, is the product of the volume growths on `U` and on `W`. -/
private theorem normDet_domRestrict_sup_mul (B : E →ₗ[𝕜] F) (hB : Function.Injective B)
    (U W : Submodule 𝕜 E) :
    (B.domRestrict (U ⊔ W)).normDet * (sumMap U W).normDet =
      (sumMap (U.map B) (W.map B)).normDet *
        ((B.domRestrict U).normDet * (B.domRestrict W).normDet) := by
  set e := WithLp.linearEquiv 2 𝕜 (U.map B × W.map B)
  -- `(u, w) ↦ (B u, B w)`, as a sum of two maps with orthogonal ranges.
  let f : U →ₗ[𝕜] WithLp 2 (U.map B × W.map B) :=
    e.symm.toLinearMap ∘ₗ inl 𝕜 _ _ ∘ₗ B.submoduleMap U
  let g : W →ₗ[𝕜] WithLp 2 (U.map B × W.map B) :=
    e.symm.toLinearMap ∘ₗ inr 𝕜 _ _ ∘ₗ B.submoduleMap W
  let K := f.coprod g ∘ₗ (WithLp.linearEquiv 2 𝕜 (U × W)).toLinearMap
  have hf : f.normDet = (B.domRestrict U).normDet :=
    normDet_eq_of_inner_eq fun x y ↦ by simp [f, e, WithLp.prod_inner_apply]
  have hg : g.normDet = (B.domRestrict W).normDet :=
    normDet_eq_of_inner_eq fun x y ↦ by simp [g, e, WithLp.prod_inner_apply]
  have hK : K.normDet = (B.domRestrict U).normDet * (B.domRestrict W).normDet := by
    rw [← hf, ← hg]
    exact normDet_coprod_of_orthogonal f g fun x y ↦ by simp [f, g, e, WithLp.prod_inner_apply]
  have hrank : finrank 𝕜 (WithLp 2 (U × W)) = finrank 𝕜 (WithLp 2 (U.map B × W.map B)) := by
    rw [(WithLp.linearEquiv 2 𝕜 (U × W)).finrank_eq, e.finrank_eq, finrank_prod, finrank_prod,
      ← (U.equivMapOfInjective B hB).finrank_eq, ← (W.equivMapOfInjective B hB).finrank_eq]
  have hcomm : B ∘ₗ sumMap U W = sumMap (U.map B) (W.map B) ∘ₗ K := by
    ext p
    simp [sumMap, K, f, g, e]
  have hrange : (sumMap U W).range = U ⊔ W := by
    rw [sumMap, range_comp_of_range_eq_top _ (LinearEquiv.range _), range_coprod,
      Submodule.range_subtype, Submodule.range_subtype]
  rw [← hK, ← normDet_comp_of_finrank_eq _ _ hrank, ← hcomm, normDet_comp,
    normDet_domRestrict_congr B hrange]

/-- **Volume growth on a sum of subspaces.** For disjoint subspaces `U` and `W` of a
finite-dimensional inner product space there is a constant `C`, independent of the injective linear
map `B`, such that the `normDet` of `B` on `U ⊔ W` is at most `C` times the product of its
`normDet`s on `U` and on `W`. If the images of `U` and `W` are close, it is smaller: for all `u ∈ U`
and `w ∈ W` the same bound holds after multiplication by `‖B u‖` on the left and by `‖B u - B w‖` on
the right. -/
theorem exists_normDet_domRestrict_sup_le {U W : Submodule 𝕜 E} (h : Disjoint U W) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : E →ₗ[𝕜] F, Function.Injective B →
      (B.domRestrict (U ⊔ W)).normDet ≤
        C * ((B.domRestrict U).normDet * (B.domRestrict W).normDet) ∧
      ∀ u ∈ U, ∀ w ∈ W, (B.domRestrict (U ⊔ W)).normDet * ‖B u‖ ≤
        C * ((B.domRestrict U).normDet * (B.domRestrict W).normDet) * ‖B u - B w‖ := by
  have hpos := normDet_sumMap_pos h
  refine ⟨2 ^ finrank 𝕜 (WithLp 2 (U × W)) / (sumMap U W).normDet, by positivity, fun B hB ↦ ?_⟩
  have hrank : finrank 𝕜 (WithLp 2 (U.map B × W.map B)) = finrank 𝕜 (WithLp 2 (U × W)) := by
    simp only [(WithLp.linearEquiv 2 𝕜 _).finrank_eq, finrank_prod,
      (U.equivMapOfInjective B hB).finrank_eq, (W.equivMapOfInjective B hB).finrank_eq]
  have hnn := mul_nonneg (B.domRestrict U).normDet_nonneg (B.domRestrict W).normDet_nonneg
  refine ⟨?_, fun u hu w hw ↦ ?_⟩
  · have hle := normDet_le_pow_finrank_of_norm_le _ (norm_sumMap_apply_le (U := U.map B)
      (W := W.map B))
    rw [hrank] at hle
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, normDet_domRestrict_sup_mul B hB]
    exact mul_le_mul_of_nonneg_right hle hnn
  · have hle := normDet_sumMap_mul_norm_le (Submodule.mem_map_of_mem (f := B) hu)
      (Submodule.mem_map_of_mem (f := B) hw)
    rw [hrank] at hle
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hpos, mul_right_comm,
      normDet_domRestrict_sup_mul B hB]
    linarith [mul_le_mul_of_nonneg_right hle hnn]

end LinearMap
