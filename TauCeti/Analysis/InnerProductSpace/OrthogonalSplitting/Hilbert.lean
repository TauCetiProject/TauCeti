/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import TauCeti.Analysis.InnerProductSpace.OrthogonalSplitting.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Hilbert-space orthogonal kernel restrictions and right inverses

For a continuous linear map `T : E →L[𝕜] F` from a Hilbert space into a Banach space with closed
range, restricting `T` to `(ker T)ᗮ` gives a continuous linear equivalence onto `range T`
(`ContinuousLinearMap.orthogonalKerEquivRange`), and when `T` is surjective, onto `F`
(`ContinuousLinearMap.orthogonalKerEquiv`).

Inverting `ContinuousLinearMap.orthogonalKerEquiv` gives the canonical orthogonal right inverse
`ContinuousLinearMap.orthogonalRightInverse (.id 𝕜 H) g` of any surjective continuous linear map
`g : H →L[𝕜] F` from a Hilbert space onto a Banach space:

* `ContinuousLinearMap.orthogonalRightInverse_eq_comp_orthogonalKerEquiv_symm` and
  `ContinuousLinearMap.orthogonalRightInverse_apply`: `orthogonalRightInverse (.id 𝕜 H) g`
  equals `(ker g)ᗮ.subtypeL ∘L (g.orthogonalKerEquiv hg).symm`.
* `ContinuousLinearMap.isOrthogonalRightInverse_orthogonalRightInverse`,
  `ContinuousLinearMap.rightInverse_orthogonalRightInverse`,
  `ContinuousLinearMap.orthogonalRightInverse_comp_self`,
  `ContinuousLinearMap.range_orthogonalRightInverse`,
  `ContinuousLinearMap.eq_orthogonalRightInverse`: right-inverse, projection, range, and
  uniqueness properties.
* `ContinuousLinearMap.HasRightInverse.of_surjective_of_innerProductSpace`: every surjective
  continuous linear map from a Hilbert space onto a Banach space has a continuous linear right
  inverse.
* `ContinuousLinearMap.isClosed_range_of_forall_exists_mem_ker_norm_sub_le`: an operator out of a
  Hilbert space has closed range if every vector lies within `C ‖T x‖` of its kernel.
* `ContinuousLinearMap.exists_comp_eq_starProjection_orthogonal_ker`: a closed-range operator out
  of a Hilbert space has a bounded left inverse on the orthogonal complement of its kernel.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

section Restriction

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- The restriction of a closed-range operator to the orthogonal complement of its kernel is a
continuous linear equivalence onto its range. -/
noncomputable def orthogonalKerEquivRange (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ ≃L[𝕜]
      LinearMap.range (T : E →ₗ[𝕜] F) := by
  let K := LinearMap.ker (T : E →ₗ[𝕜] F)
  let R := LinearMap.range (T : E →ₗ[𝕜] F)
  letI : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  letI : CompleteSpace R := hT.completeSpace_coe
  exact (LinearMap.kerComplementEquivRange (T : E →ₗ[𝕜] F)
    K.isCompl_orthogonal.symm).toContinuousLinearEquivOfContinuous
      ((T.continuous.comp continuous_subtypeVal).subtype_mk _)

/-- The closed-range restriction equivalence acts by the original operator. -/
@[simp]
theorem orthogonalKerEquivRange_apply (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F))
    (x : (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ) :
    (orthogonalKerEquivRange T hT x : F) = T x := by
  let : CompleteSpace (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ :=
    (LinearMap.ker (T : E →ₗ[𝕜] F)).isClosed_orthogonal.completeSpace_coe
  let : CompleteSpace (LinearMap.range (T : E →ₗ[𝕜] F)) :=
    hT.completeSpace_coe
  let e := LinearMap.kerComplementEquivRange (T : E →ₗ[𝕜] F)
    (LinearMap.ker (T : E →ₗ[𝕜] F)).isCompl_orthogonal.symm
  let he : Continuous e :=
    (T.continuous.comp continuous_subtypeVal).subtype_mk _
  -- Expose the `LinearEquiv` underlying the continuous wrapper so its application lemma applies.
  change ((e.toContinuousLinearEquivOfContinuous he x :
    LinearMap.range (T : E →ₗ[𝕜] F)) : F) = T x
  rw [LinearEquiv.coeFn_toContinuousLinearEquivOfContinuous]
  exact LinearMap.kerComplementEquivRange_apply_coe _ _ x

/-- Applying a closed-range operator to the inverse of its orthogonal-kernel restriction
recovers the given range element. -/
@[simp]
theorem orthogonalKerEquivRange_symm_apply (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F))
    (y : LinearMap.range (T : E →ₗ[𝕜] F)) :
    T ((orthogonalKerEquivRange T hT).symm y) = (y : F) :=
  (orthogonalKerEquivRange_apply T hT _).symm.trans <|
    congr_arg Subtype.val ((orthogonalKerEquivRange T hT).apply_symm_apply y)

/-- The restriction of a surjective continuous linear map from a Hilbert space onto a Banach space
to the orthogonal complement of its kernel is a continuous linear equivalence onto the codomain. -/
noncomputable def orthogonalKerEquiv (g : E →L[𝕜] F) (hg : Function.Surjective g) :
    g.kerᗮ ≃L[𝕜] F :=
  have hrange : LinearMap.range (g : E →ₗ[𝕜] F) = ⊤ := LinearMap.range_eq_top.2 hg
  have hclo : IsClosed (LinearMap.range (g : E →ₗ[𝕜] F) : Set F) := by
    rw [hrange]
    exact isClosed_univ
  (g.orthogonalKerEquivRange hclo).trans
    ((ContinuousLinearEquiv.ofEq _ _ hrange).trans Submodule.topContEquiv)

/-- The surjective orthogonal-kernel restriction equivalence acts by the original operator. -/
@[simp]
theorem orthogonalKerEquiv_apply (g : E →L[𝕜] F) (hg : Function.Surjective g) (x : g.kerᗮ) :
    g.orthogonalKerEquiv hg x = g x :=
  g.orthogonalKerEquivRange_apply (by rw [LinearMap.range_eq_top.2 hg]; exact isClosed_univ) x

/-- Applying a surjective operator to the inverse of its orthogonal-kernel restriction recovers the
argument. -/
@[simp]
theorem orthogonalKerEquiv_symm_apply (g : E →L[𝕜] F) (hg : Function.Surjective g) (y : F) :
    g ((g.orthogonalKerEquiv hg).symm y) = y :=
  (g.orthogonalKerEquiv_apply hg _).symm.trans ((g.orthogonalKerEquiv hg).apply_symm_apply y)

omit [CompleteSpace F] in
/-- A continuous linear map out of a Hilbert space has closed range as soon as every vector lies
within `C ‖T x‖` of the kernel. -/
theorem isClosed_range_of_forall_exists_mem_ker_norm_sub_le
    (T : E →L[𝕜] F) {C : ℝ}
    (h : ∀ x, ∃ k ∈ LinearMap.ker (T : E →ₗ[𝕜] F), ‖x - k‖ ≤ C * ‖T x‖) :
    IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F) := by
  set K := LinearMap.ker (T : E →ₗ[𝕜] F)
  have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  -- On `(ker T)ᗮ` the distance to the kernel is the norm, so `T` is bounded below there.
  have hbound (x : Kᗮ) : ‖x‖ ≤ C.toNNReal * ‖(T ∘L Kᗮ.subtypeL) x‖ := by
    obtain ⟨k, hk, hxk⟩ := h x
    have hsq := norm_sub_sq (𝕜 := 𝕜) (x : E) k
    rw [Submodule.inner_left_of_mem_orthogonal hk x.property, map_zero, mul_zero, sub_zero] at hsq
    have hx : ‖(x : E)‖ ≤ ‖(x : E) - k‖ := by
      nlinarith [norm_nonneg (x : E), norm_nonneg k, norm_nonneg ((x : E) - k)]
    exact hx.trans (hxk.trans (mul_le_mul_of_nonneg_right C.le_coe_toNNReal (norm_nonneg _)))
  have hclosed := ((T ∘L Kᗮ.subtypeL).antilipschitz_of_bound hbound).isClosed_range
    (T ∘L Kᗮ.subtypeL).uniformContinuous
  -- `T` and its restriction to `(ker T)ᗮ` have the same range, since `T x = T (Πᗮ x)`.
  convert hclosed using 1
  ext y
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨Kᗮ.orthogonalProjectionOnto x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx⟩⟩
  rw [← hx, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    ← Submodule.starProjection_apply, ContinuousLinearMap.coe_coe]
  exact congr($(T.comp_starProjection_orthogonal_ker) x)

end Restriction

section HilbertCodomain

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- A closed-range operator has a bounded left inverse on the orthogonal complement of its kernel:
some `R` satisfies `R ∘ T = Πᗮ`, the orthogonal projection onto `(ker T)ᗮ`. -/
theorem exists_comp_eq_starProjection_orthogonal_ker (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    ∃ R : F →L[𝕜] E, R ∘L T = (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ.starProjection := by
  let K := LinearMap.ker (T : E →ₗ[𝕜] F)
  let range := LinearMap.range (T : E →ₗ[𝕜] F)
  have : CompleteSpace range := hT.completeSpace_coe
  refine ⟨Kᗮ.subtypeL ∘L (T.orthogonalKerEquivRange hT).symm.toContinuousLinearMap ∘L
    range.orthogonalProjectionOnto, ContinuousLinearMap.ext fun x ↦ ?_⟩
  -- `T x = T (Πᗮ x)`, since `T` vanishes on `ker T`.
  have hTx : T (Kᗮ.starProjection x) = T x := congr($(T.comp_starProjection_orthogonal_ker) x)
  have hx : (T.orthogonalKerEquivRange hT).symm ⟨T x, x, rfl⟩ = Kᗮ.orthogonalProjectionOnto x := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    ext
    rw [ContinuousLinearMap.orthogonalKerEquivRange_apply, ← Submodule.starProjection_apply, hTx]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [range.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T x, x, rfl⟩,
    ContinuousLinearEquiv.coe_coe, hx, Submodule.subtypeL_apply, Submodule.starProjection_apply]

end HilbertCodomain

section RightInverse

variable {𝕜 H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  (g : H →L[𝕜] F)

private noncomputable def rightInverseCandidate (hg : Function.Surjective g) : F →L[𝕜] H :=
  g.kerᗮ.subtypeL ∘L (g.orthogonalKerEquiv hg).symm.toContinuousLinearMap

private theorem isOrthogonalRightInverse_rightInverseCandidate (hg : Function.Surjective g) :
    IsOrthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g
      (rightInverseCandidate g hg) where
  rightInverse y := g.orthogonalKerEquiv_symm_apply hg y
  inner_eq_zero y k hk := by
    dsimp only [ContinuousLinearMap.id_apply]
    exact Submodule.inner_left_of_mem_orthogonal hk (Submodule.coe_mem _)

/-- For a surjective continuous linear map `g : H →L[𝕜] F` from a Hilbert space onto a Banach
space, `ContinuousLinearMap.orthogonalRightInverse (.id 𝕜 H) g` is a right inverse of `g` taking
values in `(ker g)ᗮ`. -/
theorem isOrthogonalRightInverse_orthogonalRightInverse (hg : Function.Surjective g) :
    IsOrthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g
      (orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g) :=
  (isOrthogonalRightInverse_rightInverseCandidate g
    hg).isOrthogonalRightInverse_orthogonalRightInverse

private theorem rightInverseCandidate_eq_orthogonalRightInverse (hg : Function.Surjective g) :
    rightInverseCandidate g hg = orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g :=
  (isOrthogonalRightInverse_rightInverseCandidate g hg).eq_orthogonalRightInverse
    Function.injective_id

/-- **Formula for the Hilbert-space orthogonal right inverse**: for a surjective continuous linear
map `g : H →L[𝕜] F` from a Hilbert space onto a Banach space,
`orthogonalRightInverse (.id 𝕜 H) g` factors through the inverse of `g.orthogonalKerEquiv hg`. -/
theorem orthogonalRightInverse_eq_comp_orthogonalKerEquiv_symm (hg : Function.Surjective g) :
    orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g =
      g.kerᗮ.subtypeL ∘L (g.orthogonalKerEquiv hg).symm.toContinuousLinearMap :=
  (rightInverseCandidate_eq_orthogonalRightInverse g hg).symm

/-- Pointwise evaluation formula for `orthogonalRightInverse (.id 𝕜 H) g`: apply the inverse of
`g.orthogonalKerEquiv hg` and coerce from `(ker g)ᗮ` to `H`. -/
theorem orthogonalRightInverse_apply (hg : Function.Surjective g) (y : F) :
    orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g y =
      ((g.orthogonalKerEquiv hg).symm y : H) :=
  DFunLike.congr_fun (g.orthogonalRightInverse_eq_comp_orthogonalKerEquiv_symm hg) y

/-- `orthogonalRightInverse (.id 𝕜 H) g` is a right inverse of `g`. -/
theorem rightInverse_orthogonalRightInverse (hg : Function.Surjective g) :
    Function.RightInverse (orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g) g :=
  (g.isOrthogonalRightInverse_orthogonalRightInverse hg).rightInverse

@[simp] theorem apply_orthogonalRightInverse (hg : Function.Surjective g) (y : F) :
    g (orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g y) = y :=
  g.rightInverse_orthogonalRightInverse hg y

@[simp] theorem self_comp_orthogonalRightInverse (hg : Function.Surjective g) :
    g ∘L orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g = ContinuousLinearMap.id 𝕜 F :=
  ContinuousLinearMap.ext (g.rightInverse_orthogonalRightInverse hg)

/-- Composing `orthogonalRightInverse (.id 𝕜 H) g` on the left of `g` recovers the orthogonal
projection onto `(ker g)ᗮ`. -/
@[simp] theorem orthogonalRightInverse_comp_self (hg : Function.Surjective g) :
    orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g ∘L g = g.kerᗮ.starProjection := by
  have : CompleteSpace g.ker := g.isClosed_ker.completeSpace_coe
  set e := g.orthogonalKerEquiv hg
  ext x
  have hx : e (g.kerᗮ.orthogonalProjectionOnto x) = g x := by
    rw [g.orthogonalKerEquiv_apply hg, Submodule.coe_orthogonalProjectionOnto_apply]
    exact DFunLike.congr_fun g.comp_starProjection_orthogonal_ker x
  have hsymm : e.symm (g x) = g.kerᗮ.orthogonalProjectionOnto x :=
    e.injective (by rw [e.apply_symm_apply, hx])
  simpa only [comp_apply, g.orthogonalRightInverse_apply hg, Submodule.starProjection_apply] using
    congrArg Subtype.val hsymm

/-- `orthogonalRightInverse (.id 𝕜 H) g` is injective, so its kernel is `⊥`. -/
@[simp] theorem ker_orthogonalRightInverse (hg : Function.Surjective g) :
    (orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g).ker = ⊥ :=
  LinearMap.ker_eq_bot.2 (g.rightInverse_orthogonalRightInverse hg).injective

/-- The range of `orthogonalRightInverse (.id 𝕜 H) g` is `(ker g)ᗮ`. -/
@[simp] theorem range_orthogonalRightInverse (hg : Function.Surjective g) :
    (orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g).range = g.kerᗮ := by
  rw [g.orthogonalRightInverse_eq_comp_orthogonalKerEquiv_symm hg, toLinearMap_comp,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    Submodule.toLinearMap_subtypeL, Submodule.range_subtype]

omit [CompleteSpace H] [CompleteSpace F] in
/-- **Uniqueness of the Hilbert-space orthogonal right inverse.** Any continuous linear right
inverse of `g` whose range is contained in `(ker g)ᗮ` equals
`orthogonalRightInverse (.id 𝕜 H) g`. -/
theorem eq_orthogonalRightInverse {R : F →L[𝕜] H}
    (hR : g ∘L R = ContinuousLinearMap.id 𝕜 F) (hrange : R.range ≤ g.kerᗮ) :
    R = orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g := by
  refine IsOrthogonalRightInverse.eq_orthogonalRightInverse (ι := ContinuousLinearMap.id 𝕜 H)
    Function.injective_id ⟨fun y ↦ DFunLike.congr_fun hR y, fun y k hk ↦ ?_⟩
  dsimp only [ContinuousLinearMap.id_apply]
  exact Submodule.inner_left_of_mem_orthogonal hk (hrange (LinearMap.mem_range_self _ y))

end RightInverse

/-- Every surjective continuous linear map from a Hilbert space onto a Banach space admits a
continuous linear right inverse. -/
theorem HasRightInverse.of_surjective_of_innerProductSpace {𝕜 H F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {g : H →L[𝕜] F} (hg : Function.Surjective g) : g.HasRightInverse :=
  ⟨orthogonalRightInverse (ContinuousLinearMap.id 𝕜 H) g,
    g.rightInverse_orthogonalRightInverse hg⟩

end ContinuousLinearMap
