/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Gap
public import TauCeti.Analysis.Normed.Operator.DominantSubspace
import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Eigenspace.Decomposition

/-!
# Subspace iteration

`Module.End.exists_projectionGap_map_pow_le` bounds the projection gap by a constant independent
of the iteration count times the product of restriction power norms.
`Module.End.gelfandRadius_inv_restrict_dominantSubspace_le` and
`norm_pow_le_mul_pow_of_gelfandRadius_lt` then give the geometric gap bound
`Module.End.exists_projectionGap_map_pow_dominantSubspace_le`.-/

open scoped ENNReal

public section

namespace Module.End

/-- For invariant subspaces `U` and `V` with invertible restriction to `U`, suppose
`U ≤ W ⊔ V` and `dim W ≤ dim U`. The projection gap of the iterates of `W` to `U`
is bounded by a constant independent of the iteration count times the product of the
power norms of the restriction to `V` and the inverse restriction to `U`. -/
theorem exists_projectionGap_map_pow_le {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : Module.End 𝕜 F) {U V W : Submodule 𝕜 F}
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
  have hdim' : Module.finrank 𝕜 S ≤ Module.finrank 𝕜 U :=
    (Submodule.finrank_map_le _ _).trans hdim
  rw [Submodule.projectionGap_eq_max, max_eq_right
    (Submodule.directedProjectionGap_le_directedProjectionGap_of_finrank_le U S hdim')]
  refine (Submodule.directedProjectionGap_le_iff U S (by positivity)).2 fun u hu => ?_
  let y : U := (Ainv ^ k) ⟨u, hu⟩
  let w := (decomp y).1
  have hsum : (w : F) + (X y : F) = (y : F) :=
    congrArg Subtype.val (LinearMap.congr_fun hdecomp y)
  have hw : (w : F) = (y : F) - (X y : F) := eq_sub_of_add_eq hsum
  have hy : (T ^ k) (y : F) = u := by
    have hc : (T.restrict hU ^ k) y = ⟨u, hu⟩ := by
      rw [← hA]
      have hy' : y = ((↑A⁻¹ : End 𝕜 U) ^ k) ⟨u, hu⟩ := by
        exact DFunLike.congr_fun (map_pow (toContinuousLinearMap U) (↑A⁻¹ : End 𝕜 U) k).symm _
      rw [hy']
      have hcancel : A ^ k * A⁻¹ ^ k = 1 := pow_mul_pow_eq_one k (mul_inv_cancel A)
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one,
        mul_apply_eq_comp, one_apply_eq_self]
        using congrArg (fun B : (End 𝕜 U)ˣ => (B : End 𝕜 U) ⟨u, hu⟩) hcancel
    rw [pow_restrict k hU] at hc
    exact congrArg Subtype.val hc
  have hxy : (T ^ k) (X y : F) = ((B ^ k) (X y) : F) := by
    calc
      _ = ((T.restrict hV ^ k) (X y) : F) := by
        rw [pow_restrict k hV, LinearMap.coe_restrict_apply]
      _ = _ := congrArg (fun M : V →L[𝕜] V => (M (X y) : F))
        (map_pow (toContinuousLinearMap V) (T.restrict hV) k)
  have hTw : (T ^ k) (w : F) = u - ((B ^ k) (X y) : F) := by rw [hw, map_sub, hy, hxy]
  have hmem : (T ^ k) (w : F) ∈ S := Submodule.mem_map_of_mem w.property
  calc
    _ = Metric.infDist u S := by
      rw [Submodule.starProjection_orthogonal_val, ← dist_eq_norm, S.dist_starProjection_eq_infDist]
    _ ≤ dist u ((T ^ k) (w : F)) := Metric.infDist_le_dist_of_mem hmem
    _ = ‖(B ^ k) (X y)‖ := by rw [dist_eq_norm, hTw, sub_sub_cancel, Submodule.norm_coe]
    _ ≤ ‖B ^ k‖ * (‖X‖ * (‖Ainv ^ k‖ * ‖u‖)) :=
      (ContinuousLinearMap.le_opNorm _ _).trans <| by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans <|
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by ring

/-- Subspace iteration from a subspace `W` of the dominant dimension, disjoint from the
subdominant subspace, has projection gap bounded by `C * r ^ k` whenever the subdominant
eigenvalue moduli are strictly below `r * α`. See Saad, Theorem 5.1. -/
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
  have hU : ∀ x ∈ U, T x ∈ U := fun _ hx =>
    mapsTo_dominantSubspace_of_comm (Commute.refl T) α hx
  have hV : ∀ x ∈ V, T x ∈ V := fun _ hx =>
    mapsTo_subdominantSubspace_of_comm (Commute.refl T) α hx
  have hWV : IsCompl W V := (Submodule.isCompl_iff_disjoint W V
    (by rw [hdim, Submodule.finrank_add_eq_of_isCompl
      (T.isCompl_dominantSubspace_subdominantSubspace α)])).2 hW
  obtain ⟨A, hA⟩ := T.isUnit_restrict_dominantSubspace hα
  let B := toContinuousLinearMap V (T.restrict hV)
  let Ainv := toContinuousLinearMap U (↑A⁻¹ : End ℂ U)
  obtain ⟨D, hD, hgap⟩ :=
    T.exists_projectionGap_map_pow_le hU hV A hA (hWV.sup_eq_top.symm ▸ le_top) hdim.le
  rcases subsingleton_or_nontrivial V with hV₀ | hV₀
  · have hB (k : ℕ) : B ^ k = 0 := Subsingleton.elim _ _
    refine ⟨0, le_rfl, fun k => ?_⟩
    have hk : (W.map (T ^ k)).projectionGap U ≤ D * (‖B ^ k‖ * ‖Ainv ^ k‖) := hgap k
    simpa only [hB, norm_zero, zero_mul, mul_zero] using hk
  have hB : gelfandRadius B < r * α := by
    obtain ⟨μ, hμ, hnorm⟩ := spectrum.exists_eNorm_eq_spectralRadius B
    have he : HasEigenvalue (T.restrict hV) μ := by
      rwa [hasEigenvalue_iff_mem_spectrum,
        ← AlgEquiv.spectrum_eq (toContinuousLinearMap (𝕜 := ℂ) V)]
    have hmem : ∀ {hV : ∀ x ∈ T.subdominantSubspace α, T x ∈ T.subdominantSubspace α},
        HasEigenvalue (T.restrict hV) μ → T.HasEigenvalue μ ∧ ‖μ‖ < α := by
      rw [subdominantSubspace_eq_iSup]
      exact HasEigenvalue.of_restrict_biSup_maxGenEigenspace (f := T) (s := {z | ‖z‖ < α})
    obtain ⟨hμT, hμα⟩ := hmem he
    rw [spectrum.spectralRadius_eq_gelfandRadius, ← ofReal_norm] at hnorm
    have heq : ‖μ‖ = gelfandRadius B :=
      (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (gelfandRadius_nonneg _)).mp hnorm
    exact heq ▸ hr μ hμT hμα
  have hAi : gelfandRadius Ainv ≤ α⁻¹ :=
    T.gelfandRadius_inv_restrict_dominantSubspace_le hα A hA
  obtain ⟨b, hb, hbr⟩ := exists_between hB
  have hb₀ : 0 < b := (gelfandRadius_nonneg _).trans_lt hb
  have hrate : gelfandRadius Ainv < r / b := hAi.trans_lt <| by
    rw [lt_div_iff₀ hb₀, inv_mul_eq_div, div_lt_iff₀ hα]
    exact hbr
  obtain ⟨CB, hCB, hpowB⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt B hb
  obtain ⟨CA, hCA, hpowA⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Ainv hrate
  refine ⟨D * (CB * CA), by positivity, fun k => (hgap k).trans ?_⟩
  calc
    _ ≤ D * ((CB * b ^ k) * (CA * (r / b) ^ k)) := by gcongr; exacts [hpowB k, hpowA k]
    _ = D * (CB * CA) * (b * (r / b)) ^ k := by rw [mul_pow]; ring
    _ = _ := by rw [mul_div_cancel₀ _ hb₀.ne']

end Module.End
