/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Chart
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Topology.VectorBundle.Bilinear
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compatible almost complex structures with a prescribed Cayley coordinate near a closed set

Let `J` be an almost complex structure compatible with a two-form `σ` on `M`. The Cayley chart
parametrizes the compatible structures by the sections `η` of `End(TM)` which anticommute with `J`,
are skew-adjoint for `σ` and lie pointwise in the compatible Cayley ball
(`SymplecticForm.compatibleCayleyBall`): the structure with coordinate `η` is `(1 + η)⁻¹ J (1 + η)`.
The ball condition is open in the point
(`TauCeti.SmoothTwoForm.IsNondegenerate.isOpen_setOf_mem_compatibleCayleyBall`) and holds where
`η = 0`.

So let `η` be a section satisfying the two linear conditions, with no bound on its size, that
vanishes on a closed set `A`. Multiplying `η` by a cutoff equal to `1` near `A` gives a compatible
structure `J'` that near `A` has the Cayley coordinate `η`, agrees with `J` on `A`, and agrees with
`J` outside any given neighbourhood of `A`
(`TauCeti.SmoothTwoForm.Compatible.exists_compatible_one_add_mul_eq`). In particular the germ of
`J'` along `A`, to first order `J + 2 J η`, can be prescribed linearly.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Section 2.5
  (Proposition 2.5.13, the Cayley parametrization of the compatible linear complex structures).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {η : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}

omit [FiniteDimensional ℝ E] in
/-- For `C` anticommuting with `J` and skew-adjoint for `σ`, the difference
`σ(v, J v) - σ(C v, J C v)` is the diagonal `σ(v, J (1 - C²) v)` of a bilinear form. -/
private theorem neg_flat_comp_apply_self {hσ : σ.IsNondegenerate} {x : M}
    {C : TangentSpace I x →L[ℝ] TangentSpace I x}
    (hC : C.toLinearMap ∈
      (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x))
    (v : TangentSpace I x) :
    ((-σ).flat x).comp
        (J.toEndomorphism x - (J.toEndomorphism x).comp (C.comp C)) v v =
      hσ.symplecticFormAt x v (J.almostComplexStructureAt x v) -
        hσ.symplecticFormAt x (C v) (J.almostComplexStructureAt x (C v)) := by
  obtain ⟨hJ, hs⟩ := SymplecticForm.mem_compatibleTangentSpace.1 hC
  have h := hs v (J.almostComplexStructureAt x (C v))
  have hJ' := hJ (C v)
  simp only [ContinuousLinearMap.coe_coe, IsNondegenerate.symplecticFormAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h hJ' ⊢
  rw [hJ'] at h
  rw [ContinuousLinearMap.comp_apply, flat_apply, SmoothBundleForm.eval₂_neg,
    SmoothBundleForm.eval₂_swap, neg_neg]
  simp only [← flat_apply, ContinuousLinearMap.comp_apply, sub_apply, map_sub, map_neg] at h ⊢
  linarith

/-- **The Cayley ball condition is open.** For a smooth section `η` of the endomorphisms
anticommuting with `J` and skew-adjoint for `σ`, the points at which `η` lies in the compatible
Cayley ball of `σ` at `J` form an open set. -/
theorem IsNondegenerate.isOpen_setOf_mem_compatibleCayleyBall (hσ : σ.IsNondegenerate)
    (hη : ∀ x, (η x).toLinearMap ∈
      (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x)) :
    IsOpen {x | (η x).toLinearMap ∈
      (hσ.symplecticFormAt x).compatibleCayleyBall (J.almostComplexStructureAt x)} := by
  have hc := (-σ).contMDiff_flat.clm_bundle_comp (J.toEndomorphism.contMDiff.sub_section
    (J.toEndomorphism.contMDiff.clm_bundle_comp (η.contMDiff.clm_bundle_comp η.contMDiff)))
  convert (isOpen_setOf_forall_bilinear_bundle_apply_self_pos (F := E)
    (V := fun x : M ↦ TangentSpace I x)).preimage hc.continuous using 1
  ext x
  have hiff := neg_flat_comp_apply_self (hη x)
  have hJ := SymplecticForm.mem_compatibleTangentSpace.1 (hη x)
  refine Iff.trans ?_ (forall₂_congr fun v _ ↦ sub_pos.symm.trans (iff_of_eq
    (congrArg (0 < ·) (hiff v).symm)))
  refine ⟨fun h ↦ (SymplecticForm.mem_cayleyBall.1
    (SymplecticForm.mem_compatibleCayleyBall.1 h).1).2, fun h ↦
    SymplecticForm.mem_compatibleCayleyBall.2 ⟨SymplecticForm.mem_cayleyBall.2
      ⟨LinearMap.ext fun v ↦ ?_, h⟩, ?_⟩⟩
  · simpa using hJ.1 v
  · exact (SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint
      (SymplecticForm.compatibleTangentSpace_le_tangentSpace (hη x))).1 (hη x)

/-- **Compatible structures with a prescribed Cayley coordinate near a closed set.** Let `J` be
compatible with `σ`, and `η` a smooth section of the endomorphisms anticommuting with `J` and
skew-adjoint for `σ` that vanishes on a closed set `A`. Inside any open set `U` containing `A`, the
structure `J` can be changed to a structure `J'` compatible with `σ` that near `A` is the Cayley
parametrization `(1 + η)⁻¹ J (1 + η)`. -/
theorem Compatible.exists_compatible_one_add_mul_eq [T2Space M] [SigmaCompactSpace M]
    (h₀ : σ.Compatible J)
    (hη : ∀ x, (η x).toLinearMap ∈
      (h₀.isNondegenerate.symplecticFormAt x).compatibleTangentSpace
        (J.almostComplexStructureAt x))
    {A U : Set M} (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) (hηA : ∀ x ∈ A, η x = 0) :
    ∃ J' : SmoothAlmostComplexStructure I M, σ.Compatible J' ∧
      (∀ x ∉ U, J'.toEndomorphism x = J.toEndomorphism x) ∧
      (∀ x ∈ A, J'.toEndomorphism x = J.toEndomorphism x) ∧
      ∀ᶠ x in 𝓝ˢ A, (1 + η x) * J'.toEndomorphism x = J.toEndomorphism x * (1 + η x) := by
  have hσ := h₀.isNondegenerate
  have := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have htames (x : M) := (hσ.compatible_iff.mp h₀ x).tames
  -- A cutoff supported in the open set of points of `U` where `η` lies in the Cayley ball.
  set W : Set M := U ∩ {x | (η x).toLinearMap ∈
    (hσ.symplecticFormAt x).compatibleCayleyBall (J.almostComplexStructureAt x)}
  have hW : IsOpen W := hU.inter (hσ.isOpen_setOf_mem_compatibleCayleyBall hη)
  have hAW : A ⊆ W := fun x hx ↦ ⟨hAU hx, by
    rw [mem_ofPred_eq, hηA x hx]
    exact (htames x).zero_mem_compatibleCayleyBall⟩
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hA
    (hW.interior_eq.symm ▸ hAW)
  let ζ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ :=
    ⟨fun x ↦ χ x • η x, χ.contMDiff.smul_section η.contMDiff⟩
  have hζ (x : M) : (ζ x).toLinearMap ∈ (hσ.symplecticFormAt x).compatibleCayleyBall
      ((J.toContMDiff ⊤).almostComplexStructureAt x) := by
    rw [SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt]
    by_cases hx : x ∈ W
    · exact (htames x).balanced_compatibleCayleyBall.smul_mem
        (by rw [Real.norm_eq_abs, abs_of_nonneg (hχ x).1]; exact (hχ x).2) hx.2
    · have h : ζ x = 0 := by simp [ζ, hχ0 x hx]
      rw [h]
      exact (htames x).zero_mem_compatibleCayleyBall
  have hu (x : M) : IsUnit (1 + ζ x) :=
    ContMDiffAlmostComplexStructure.isUnit_one_add_of_mem_compatibleCayleyBall hσ (hζ x)
  have hval (x : M) : (((J.toContMDiff ⊤).cayleyParam ζ hu).toSmooth).toEndomorphism x =
      cayleyParam (J.toEndomorphism x) (ζ x) := by
    simp
  have hzero (x : M) (hx : ζ x = 0) : (((J.toContMDiff ⊤).cayleyParam ζ hu).toSmooth
      ).toEndomorphism x = J.toEndomorphism x := by
    rw [hval, hx, cayleyParam_zero]
  refine ⟨((J.toContMDiff ⊤).cayleyParam ζ hu).toSmooth, hσ.compatible_iff.mpr fun x ↦ ?_,
    fun x hx ↦ hzero x ?_, fun x hx ↦ hzero x ?_, ?_⟩
  · rw [← SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt _ (⊤ : ℕ∞),
      ContMDiffAlmostComplexStructure.toSmooth_toContMDiff]
    exact (ContMDiffAlmostComplexStructure.compatible_cayleyParam_iff hσ
      (hσ.compatible_toContMDiff h₀ ⊤ x)
      (ContMDiffAlmostComplexStructure.mul_eq_neg_mul_of_mem_compatibleCayleyBall hσ (hζ x))
      hu).2 (hζ x)
  · simp [ζ, hχ0 x fun h ↦ hx h.1]
  · simp [ζ, hηA x hx]
  · filter_upwards [hχ1] with x hx
    have h : ζ x = η x := by simp [ζ, hx]
    rw [hval, ← h]
    exact one_add_mul_cayleyParam (hu x)

end SmoothTwoForm

end TauCeti
