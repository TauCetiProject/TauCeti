/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
public import TauCeti.LinearAlgebra.Eigenspace.Dominant
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.Analysis.Normed.Operator.Spectral.Power
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Subspace iteration

For an endomorphism of a finite-dimensional complex inner product space,
`Module.End.exists_projectionGap_map_pow_dominantSubspace_le` bounds the projection gap
between the $k$th iterate of a starting subspace and the dominant subspace by $C r^k$.
The starting subspace must have the same dimension as the dominant subspace and be disjoint
from the subdominant subspace, and every eigenvalue of modulus below the positive threshold
$\alpha$ must have modulus strictly less than $r\alpha$. For $0 \le r < 1$, this gives
convergence to the dominant subspace with an $O(r^k)$ gap bound.

`Module.End.exists_projectionGap_map_pow_le` gives a general projection-gap bound in terms
of the power norms of the restrictions to complementary invariant subspaces.

The exact tangent bound for an endomorphism with an orthonormal eigenbasis,
`Module.End.directedProjectionGap_map_pow_mul_sqrt_le`, is in
`TauCeti.Analysis.InnerProductSpace.SubspaceIteration.Tangent`.

## References

* Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd edition, SIAM (2011),
  §5.1, Theorem 5.1, p. 116.
-/
public section

namespace Module.End

/-- For invariant subspaces `U` and `V` with invertible restriction to `U`, suppose
`U ≤ W ⊔ V` and `dim W ≤ dim U`. The projection gap of the iterates of `W` to `U`
is bounded by a constant independent of the iteration count times the product of the
power norms of the restriction to `V` and the inverse restriction to `U`. -/
theorem exists_projectionGap_map_pow_le {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (T : Module.End 𝕜 F) {U V W : Submodule 𝕜 F}
    [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]
    (hU : ∀ x ∈ U, T x ∈ U) (hV : ∀ x ∈ V, T x ∈ V)
    (A : (End 𝕜 U)ˣ) (hA : (A : End 𝕜 U) = T.restrict hU)
    (hUVW : U ≤ W ⊔ V) (hdim : Module.finrank 𝕜 W ≤ Module.finrank 𝕜 U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, (W.map (T ^ k)).projectionGap U ≤
      D * (‖(toContinuousLinearMap V (T.restrict hV)) ^ k‖ *
        ‖(toContinuousLinearMap U (↑A⁻¹ : End 𝕜 U)) ^ k‖) := by
  let add : W × V →ₗ[𝕜] F := W.subtype.coprod V.subtype
  have hrange : LinearMap.range add = W ⊔ V := by
    simp only [add, LinearMap.range_coprod, Submodule.range_subtype]
  obtain ⟨decomp, hdecomp⟩ := Module.projective_lifting_property add.rangeRestrict
    (Submodule.inclusion (hrange ▸ hUVW)) add.surjective_rangeRestrict
  let X : U →L[𝕜] V := ((LinearMap.snd 𝕜 W V).comp decomp).toContinuousLinearMap
  let B := toContinuousLinearMap V (T.restrict hV)
  let Ainv := toContinuousLinearMap U (↑A⁻¹ : End 𝕜 U)
  refine ⟨‖X‖, norm_nonneg X, fun k => ?_⟩
  let S := W.map (T ^ k)
  rw [Submodule.projectionGap_eq_max, max_eq_right
    (Submodule.directedProjectionGap_le_directedProjectionGap_of_rank_le U S (by
      rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank]
      exact_mod_cast (Submodule.finrank_map_le _ _).trans hdim))]
  refine (Submodule.directedProjectionGap_le_iff U S (by positivity)).2 fun u hu => ?_
  let y : U := (Ainv ^ k) ⟨u, hu⟩
  let w := (decomp y).1
  have hsum : (w : F) + (X y : F) = (y : F) := by
    simpa only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.inclusion_apply,
      add, LinearMap.coprod_apply, Submodule.subtype_apply, w, X,
      LinearMap.coe_toContinuousLinearMap', LinearMap.snd_apply] using
      congrArg Subtype.val (LinearMap.congr_fun hdecomp y)
  have hw : (w : F) = (y : F) - (X y : F) := eq_sub_of_add_eq hsum
  have hy : (T ^ k) (y : F) = u := by
    have hc : (T.restrict hU ^ k) y = ⟨u, hu⟩ := by
      have hy' : y = ((↑A⁻¹ : End 𝕜 U) ^ k) ⟨u, hu⟩ := by
        simp only [y, Ainv, ← map_pow]
        exact LinearMap.congr_fun (LinearMap.coe_toContinuousLinearMap _) _
      rw [← hA, hy', ← mul_apply_eq_comp, pow_mul_pow_eq_one k A.mul_inv, one_apply_eq_self]
    rw [pow_restrict k hU] at hc
    exact congrArg Subtype.val hc
  have hxy : (T ^ k) (X y : F) = ((B ^ k) (X y) : F) := by
    calc
      _ = ((T.restrict hV ^ k) (X y) : F) := by
        rw [pow_restrict k hV, LinearMap.coe_restrict_apply]
      _ = _ := congrArg (fun M : V →L[𝕜] V => (M (X y) : F))
        (map_pow (toContinuousLinearMap V) (T.restrict hV) k)
  have hTw : (T ^ k) (w : F) = u - ((B ^ k) (X y) : F) := by rw [hw, map_sub, hy, hxy]
  calc
    _ = Metric.infDist u S := by
      rw [Submodule.starProjection_orthogonal_val, ← dist_eq_norm, S.dist_starProjection_eq_infDist]
    _ ≤ dist u ((T ^ k) (w : F)) := Metric.infDist_le_dist_of_mem
      (Submodule.mem_map_of_mem w.property)
    _ = ‖(B ^ k) (X y)‖ := by rw [dist_eq_norm, hTw, sub_sub_cancel, Submodule.norm_coe]
    _ ≤ ‖B ^ k‖ * (‖X‖ * (‖Ainv ^ k‖ * ‖u‖)) :=
      (ContinuousLinearMap.le_opNorm _ _).trans <| by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans <|
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by ring

/-- Subspace iteration from a subspace `W` of the dominant dimension, disjoint from the
subdominant subspace, has projection gap bounded by `C * r ^ k` whenever the subdominant
eigenvalue moduli are strictly below `r * α`. Compare Saad (2011), Theorem 5.1. -/
theorem exists_projectionGap_map_pow_dominantSubspace_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : Module.End ℂ E)
    {α r : ℝ} (hα : 0 < α)
    (hr : ∀ μ, T.HasEigenvalue μ → ‖μ‖ < α → ‖μ‖ < r * α)
    (W : Submodule ℂ E) (hdim : Module.finrank ℂ W = Module.finrank ℂ (T.dominantSubspace α))
    (hW : Disjoint W (T.subdominantSubspace α)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      (W.map (T ^ k)).projectionGap (T.dominantSubspace α) ≤ C * r ^ k := by
  let U := T.dominantSubspace α
  let V := T.subdominantSubspace α
  have hU : Set.MapsTo T U U := mapsTo_dominantSubspace_of_comm (Commute.refl T) α
  have hV : Set.MapsTo T V V := mapsTo_subdominantSubspace_of_comm (Commute.refl T) α
  have hWV : IsCompl W V := (Submodule.isCompl_iff_disjoint W V
    (by rw [hdim, Submodule.finrank_add_eq_of_isCompl
      (T.isCompl_dominantSubspace_subdominantSubspace α)])).2 hW
  obtain ⟨A, hA⟩ := T.isUnit_restrict_dominantSubspace hα
  obtain ⟨D, hD, hgap⟩ :=
    T.exists_projectionGap_map_pow_le hU hV A hA (hWV.sup_eq_top.symm ▸ le_top) hdim.le
  rcases subsingleton_or_nontrivial V with hV₀ | hV₀
  · have hB (k : ℕ) : (toContinuousLinearMap V (T.restrict hV)) ^ k = 0 := Subsingleton.elim _ _
    exact ⟨0, le_rfl, fun k ↦ by simpa only [hB, norm_zero, zero_mul, mul_zero] using hgap k⟩
  -- Quantify over the invariance proof here and in `hlarge` below so that `rw` can
  -- replace the subspace in both the proof binder and the type of the restriction.
  have hsmall μ : ∀ {hv : ∀ x ∈ T.subdominantSubspace α, T x ∈ T.subdominantSubspace α},
      HasEigenvalue (T.restrict hv) μ → ‖μ‖ < r * α := by
    rw [subdominantSubspace_eq_iSup]
    exact fun {_} h ↦ let hs := h.of_restrict_biSup_maxGenEigenspace (s := {z | ‖z‖ < α})
      hr μ hs.1 hs.2
  obtain ⟨μ, hμ⟩ := exists_eigenvalue (T.restrict hV)
  obtain ⟨b, hb, hbr⟩ := ((finite_hasEigenvalue (T.restrict hV)).image (‖·‖)).insert 0
    |>.exists_between' (Set.finite_singleton (r * α)) <| by
      rintro _ (rfl | ⟨ν, hν, rfl⟩) _ rfl
      exacts [(norm_nonneg μ).trans_lt (hsmall μ hμ), hsmall ν hν]
  have hb₀ : 0 < b := hb 0 (.inl rfl)
  have ha : α⁻¹ < r / b := by
    rw [lt_div_iff₀ hb₀, inv_mul_eq_div, div_lt_iff₀ hα]
    exact hbr _ rfl
  obtain ⟨CB, hCB, hpowB⟩ := Module.End.exists_norm_pow_le_of_hasEigenvalue (T.restrict hV) hb₀.le
    fun ν hν ↦ hb _ (.inr ⟨ν, hν, rfl⟩)
  have ha₀ : 0 < r / b := (inv_pos.mpr hα).trans ha
  obtain ⟨CA, hCA, hpowA⟩ := Module.End.exists_norm_pow_le_of_hasEigenvalue
    (↑A⁻¹ : End ℂ U) ha₀.le fun ν hν ↦ by
      have he : HasEigenvalue (T.restrict hU) ν⁻¹ := by
        rw [← hA, hasEigenvalue_iff_mem_spectrum]
        exact spectrum.inv₀_mem (hasEigenvalue_iff_mem_spectrum.mp hν)
      have hlarge : ∀ {hu : ∀ x ∈ T.dominantSubspace α, T x ∈ T.dominantSubspace α},
          HasEigenvalue (T.restrict hu) ν⁻¹ → α ≤ ‖ν⁻¹‖ := by
        rw [dominantSubspace_eq_iSup]
        exact fun {_} h ↦ (h.of_restrict_biSup_maxGenEigenspace (s := {z | α ≤ ‖z‖})).2
      have hn := inv_anti₀ hα (hlarge he)
      rw [norm_inv, inv_inv] at hn
      exact hn.trans_lt ha
  refine ⟨D * (CB * CA), by positivity, fun k ↦ (hgap k).trans ?_⟩
  calc
    _ ≤ D * ((CB * b ^ k) * (CA * (r / b) ^ k)) := by
      gcongr <;> first | exact hpowB k | exact hpowA k
    _ = D * (CB * CA) * (b * (r / b)) ^ k := by rw [mul_pow]; ring
    _ = _ := by rw [mul_div_cancel₀ _ hb₀.ne']

end Module.End
