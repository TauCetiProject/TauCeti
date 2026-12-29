/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Topology
import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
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
(`TauCeti.SmoothTwoForm.IsNondegenerate.isOpen_setOf_mem_compatibleCayleyBall`), also for
endomorphisms along a map into `M`
(`TauCeti.SmoothTwoForm.IsNondegenerate.eventually_mem_compatibleCayleyBall`), and holds where
`η = 0`.

So let `η` be a section satisfying the two linear conditions, with no bound on its size, that
vanishes on a closed set `A`. Multiplying `η` by a cutoff equal to `1` near `A` gives a compatible
structure `J'` that near `A` has the Cayley coordinate `η`, agrees with `J` on `A`, and agrees with
`J` outside any given neighbourhood of `A`
(`TauCeti.SmoothTwoForm.Compatible.exists_compatible_one_add_mul_eq`). In particular the germ of
`J'` along `A`, to first order `J + 2 J η`, can be prescribed linearly.

The Cayley ball is balanced, so the same cutoff serves for all multiples `t η` with `-1 ≤ t ≤ 1`.
They give a family `J' t` that starts at `J` and is continuous for the `C^∞` topology
(`TauCeti.SmoothTwoForm.Compatible.exists_continuousOn_compatible_one_add_mul_eq`), so the change of
`J` can be made arbitrarily small.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Section 2.5
  (Proposition 2.5.13, the Cayley parametrization of the compatible linear complex structures).
-/

public section

noncomputable section

open Bundle Set Filter TopologicalSpace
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

/-- **The Cayley ball condition is open along a map.** Let `C q` be endomorphisms of the tangent
spaces at the points `f q`, anticommuting with `J` and skew-adjoint for `σ`. If `C` is continuous at
`q₀` and `C q₀` lies in the compatible Cayley ball of `σ` at `J`, then so does `C q` for all `q`
near `q₀`. -/
theorem IsNondegenerate.eventually_mem_compatibleCayleyBall (hσ : σ.IsNondegenerate) {X : Type*}
    [TopologicalSpace X] {f : X → M} {C : ∀ q, TangentSpace I (f q) →L[ℝ] TangentSpace I (f q)}
    {q₀ : X} (hC : ContinuousAt (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f q) (C q)) q₀)
    (hCt : ∀ q, (C q).toLinearMap ∈
      (hσ.symplecticFormAt (f q)).compatibleTangentSpace (J.almostComplexStructureAt (f q)))
    (h₀ : (C q₀).toLinearMap ∈
      (hσ.symplecticFormAt (f q₀)).compatibleCayleyBall (J.almostComplexStructureAt (f q₀))) :
    ∀ᶠ q in 𝓝 q₀, (C q).toLinearMap ∈
      (hσ.symplecticFormAt (f q)).compatibleCayleyBall (J.almostComplexStructureAt (f q)) := by
  -- On the total space of `End(TM)`, the ball is the positivity set of a smooth bilinear field.
  have hs : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] E)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : TotalSpace (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) ↦
        TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          p.proj p.snd) :=
    contMDiff_id
  have hp := contMDiff_proj (IB := I) (n := ∞) (F := E →L[ℝ] E)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
  have hJ := J.toEndomorphism.contMDiff.comp hp
  have hc := ContMDiff.clm_bundle_comp (F₃ := E →L[ℝ] ℝ)
    (V₃ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) ((-σ).contMDiff_flat.comp hp)
    (hJ.sub_sectionAlong (hJ.clm_bundle_comp (hs.clm_bundle_comp hs)))
  have hiff (q : X) : (C q).toLinearMap ∈
      (hσ.symplecticFormAt (f q)).compatibleCayleyBall (J.almostComplexStructureAt (f q)) ↔
        ∀ v : TangentSpace I (f q), v ≠ 0 → 0 < ((-σ).flat (f q)).comp
          (J.toEndomorphism (f q) - (J.toEndomorphism (f q)).comp ((C q).comp (C q))) v v := by
    have hJ := SymplecticForm.mem_compatibleTangentSpace.1 (hCt q)
    refine Iff.trans ?_ (forall₂_congr fun v _ ↦ sub_pos.symm.trans (iff_of_eq
      (congrArg (0 < ·) (neg_flat_comp_apply_self (hCt q) v).symm)))
    refine ⟨fun h ↦ (SymplecticForm.mem_cayleyBall.1
      (SymplecticForm.mem_compatibleCayleyBall.1 h).1).2, fun h ↦
      SymplecticForm.mem_compatibleCayleyBall.2 ⟨SymplecticForm.mem_cayleyBall.2
        ⟨LinearMap.ext fun v ↦ ?_, h⟩, ?_⟩⟩
    · simpa using hJ.1 v
    · exact (SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint
        (SymplecticForm.compatibleTangentSpace_le_tangentSpace (hCt q))).1 (hCt q)
  exact ((hc.continuous.continuousAt.comp hC).eventually
    ((isOpen_setOf_forall_bilinear_bundle_apply_self_pos (F := E)
      (V := fun x : M ↦ TangentSpace I x)).mem_nhds ((hiff q₀).1 h₀))).mono fun q hq ↦ (hiff q).2 hq

/-- **The Cayley ball condition is open.** For a smooth section `η` of the endomorphisms
anticommuting with `J` and skew-adjoint for `σ`, the points at which `η` lies in the compatible
Cayley ball of `σ` at `J` form an open set. -/
theorem IsNondegenerate.isOpen_setOf_mem_compatibleCayleyBall (hσ : σ.IsNondegenerate)
    (hη : ∀ x, (η x).toLinearMap ∈
      (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x)) :
    IsOpen {x | (η x).toLinearMap ∈
      (hσ.symplecticFormAt x).compatibleCayleyBall (J.almostComplexStructureAt x)} :=
  isOpen_iff_eventually.2 fun _ hx ↦
    hσ.eventually_mem_compatibleCayleyBall (f := id) η.contMDiff.continuous.continuousAt hη hx

/-- A smooth section `η` of the endomorphisms anticommuting with `J` and skew-adjoint for `σ` that
vanishes on a closed set `A` can be cut off outside a neighbourhood `V` of `A`, without changing it
near `A`, so that it lies in the compatible Cayley ball at every point. -/
private theorem Compatible.exists_contMDiffMap_smul_mem_compatibleCayleyBall [T2Space M]
    [SigmaCompactSpace M] (h₀ : σ.Compatible J)
    (hη : ∀ x, (η x).toLinearMap ∈
      (h₀.isNondegenerate.symplecticFormAt x).compatibleTangentSpace
        (J.almostComplexStructureAt x))
    {A V : Set M} (hA : IsClosed A) (hV : IsOpen V) (hAV : A ⊆ V) (hηA : ∀ x ∈ A, η x = 0) :
    ∃ χ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, (∀ᶠ x in 𝓝ˢ A, χ x = 1) ∧ (∀ x ∉ V, χ x = 0) ∧
      ∀ x, (χ x • η x).toLinearMap ∈ (h₀.isNondegenerate.symplecticFormAt x).compatibleCayleyBall
        (J.almostComplexStructureAt x) := by
  have hσ := h₀.isNondegenerate
  have := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have htames (x : M) := (hσ.compatible_iff.mp h₀ x).tames
  -- A cutoff supported in the open set of points of `V` where `η` lies in the Cayley ball.
  set W : Set M := V ∩ {x | (η x).toLinearMap ∈
    (hσ.symplecticFormAt x).compatibleCayleyBall (J.almostComplexStructureAt x)}
  have hW : IsOpen W := hV.inter (hσ.isOpen_setOf_mem_compatibleCayleyBall hη)
  have hAW : A ⊆ W := fun x hx ↦ ⟨hAV hx, by
    rw [mem_ofPred_eq, hηA x hx]
    exact (htames x).zero_mem_compatibleCayleyBall⟩
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hA
    (hW.interior_eq.symm ▸ hAW)
  refine ⟨χ, hχ1, fun x hx ↦ hχ0 x fun h ↦ hx h.1, fun x ↦ ?_⟩
  by_cases hx : x ∈ W
  · exact (htames x).balanced_compatibleCayleyBall.smul_mem
      (by rw [Real.norm_eq_abs, abs_of_nonneg (hχ x).1]; exact (hχ x).2) hx.2
  · rw [hχ0 x hx, zero_smul]
    exact (htames x).zero_mem_compatibleCayleyBall

/-- **Cayley segments of compatible structures.** If a smooth section `ζ` lies in the compatible
Cayley ball at every point, the structures `(1 + t ζ)⁻¹ J (1 + t ζ)`, for `-1 ≤ t ≤ 1`, are
compatible with `σ` and depend continuously on `t` for the `C^∞` topology. -/
private theorem Compatible.exists_continuous_compatible_eq_cayleyParam {ι : Type*}
    (e : ι → Trivialization (E →L[ℝ] E)
      (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
    [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : σ.Compatible J)
    (ζ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hζ : ∀ x, (ζ x).toLinearMap ∈ (h₀.isNondegenerate.symplecticFormAt x).compatibleCayleyBall
      (J.almostComplexStructureAt x)) :
    let _ := SmoothAlmostComplexStructure.frameTopology e U hU
    ∃ K : Icc (-1 : ℝ) 1 → SmoothAlmostComplexStructure I M, Continuous K ∧
      ∀ t, σ.Compatible (K t) ∧ ∀ x, IsUnit (1 + ((t : ℝ) • ζ) x) ∧
        (K t).toEndomorphism x = cayleyParam (J.toEndomorphism x) (((t : ℝ) • ζ) x) := by
  intro _
  have hσ := h₀.isNondegenerate
  have hball (t : Icc (-1 : ℝ) 1) (x : M) : (((t : ℝ) • ζ) x).toLinearMap ∈
      (hσ.symplecticFormAt x).compatibleCayleyBall
        ((J.toContMDiff ⊤).almostComplexStructureAt x) := by
    rw [SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt]
    exact (hσ.compatible_iff.mp h₀ x).tames.balanced_compatibleCayleyBall.smul_mem
      (by rw [Real.norm_eq_abs]; exact abs_le.2 t.property) (hζ x)
  -- The family is the compatible Cayley chart at `J` along the segment `t ↦ t ζ`.
  let C := (J.toContMDiff ⊤).compatibleCayleyEquiv hσ (hσ.compatible_toContMDiff h₀ ⊤)
  refine ⟨fun t ↦ (C ⟨(t : ℝ) • ζ, hball t⟩).val.toSmooth, ?_,
    fun t ↦ ⟨hσ.compatible_iff.mpr fun x ↦ ?_, fun x ↦
      ⟨ContMDiffAlmostComplexStructure.isUnit_one_add_of_mem_compatibleCayleyBall hσ (hball t x),
        by simp [C]⟩⟩⟩
  · let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := ⊤) e U hU
    have := ContMDiffSection.continuousSMul_frameTopology (I := I) (n := ∞) e U hU
    refine ((ContMDiffAlmostComplexStructure.isHomeomorph_smoothEquiv_frameTopology e U hU
      ).continuous.comp (continuous_subtypeVal.comp
        ((ContMDiffAlmostComplexStructure.isHomeomorph_compatibleCayleyEquiv_frameTopology e U hU
          hσ hcover _ (hσ.compatible_toContMDiff h₀ ⊤)).continuous.comp
          (Continuous.subtype_mk (f := fun t : Icc (-1 : ℝ) 1 ↦ (t : ℝ) • ζ)
            (continuous_subtypeVal.smul continuous_const) hball)))).congr fun t ↦ ?_
    simp only [Function.comp_apply, ContMDiffAlmostComplexStructure.smoothEquiv_apply, C]
  · rw [← SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt _ (⊤ : ℕ∞),
      ContMDiffAlmostComplexStructure.toSmooth_toContMDiff]
    exact (C ⟨(t : ℝ) • ζ, hball t⟩).property x

/-- **Families of compatible structures with prescribed Cayley coordinates near a closed set.** Let
`J` be compatible with `σ`, and `η` a smooth section of the endomorphisms anticommuting with `J` and
skew-adjoint for `σ` that vanishes on a closed set `A`. Inside any open set `V` containing `A`, the
structure `J` can be moved through a family `J' t` of structures compatible with `σ`, for
`-1 ≤ t ≤ 1`, that is continuous for the `C^∞` topology, starts at `J' 0 = J`, and near `A` is the
Cayley parametrization `(1 + t η)⁻¹ J (1 + t η)`. -/
theorem Compatible.exists_continuousOn_compatible_one_add_mul_eq [T2Space M] [SigmaCompactSpace M]
    {ι : Type*}
    (e : ι → Trivialization (E →L[ℝ] E)
      (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
    [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : σ.Compatible J)
    (hη : ∀ x, (η x).toLinearMap ∈
      (h₀.isNondegenerate.symplecticFormAt x).compatibleTangentSpace
        (J.almostComplexStructureAt x))
    {A V : Set M} (hA : IsClosed A) (hV : IsOpen V) (hAV : A ⊆ V) (hηA : ∀ x ∈ A, η x = 0) :
    let _ := SmoothAlmostComplexStructure.frameTopology e U hU
    ∃ J' : ℝ → SmoothAlmostComplexStructure I M, ContinuousOn J' (Icc (-1) 1) ∧ J' 0 = J ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, σ.Compatible (J' t) ∧
        (∀ x ∉ V, (J' t).toEndomorphism x = J.toEndomorphism x) ∧
        (∀ x ∈ A, (J' t).toEndomorphism x = J.toEndomorphism x) ∧
        ∀ᶠ x in 𝓝ˢ A, (1 + (t • η) x) * (J' t).toEndomorphism x =
          J.toEndomorphism x * (1 + (t • η) x) := by
  intro _
  obtain ⟨χ, hχ1, hχ0, hζ⟩ := h₀.exists_contMDiffMap_smul_mem_compatibleCayleyBall hη hA hV hAV hηA
  -- The family is the Cayley parametrization of the segment `t χ η`.
  let ζ : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ :=
    ⟨fun x ↦ χ x • η x, χ.contMDiff.smul_section η.contMDiff⟩
  obtain ⟨K, hK, hKσ⟩ := h₀.exists_continuous_compatible_eq_cayleyParam e U hU hcover ζ hζ
  have hzero (t : Icc (-1 : ℝ) 1) (x : M) (hx : ((t : ℝ) • ζ) x = 0) :
      (K t).toEndomorphism x = J.toEndomorphism x := by
    rw [((hKσ t).2 x).2, hx, cayleyParam_zero]
  refine ⟨IccExtend (by norm_num) K, (continuous_IccExtend_iff.2 hK).continuousOn, ?_,
    fun t ht ↦ ?_⟩
  · rw [IccExtend_of_mem _ _ (by simp)]
    exact SmoothAlmostComplexStructure.toEndomorphism_injective
      (ContMDiffSection.ext fun x ↦ hzero _ x (by simp))
  rw [IccExtend_of_mem _ _ ht]
  refine ⟨(hKσ _).1, fun x hx ↦ hzero _ x ?_, fun x hx ↦ hzero _ x ?_, ?_⟩
  · simp [ζ, hχ0 x hx]
  · simp [ζ, hηA x hx]
  · filter_upwards [hχ1] with x hx
    have h : (t • ζ) x = (t • η) x := by simp [ζ, hx]
    rw [((hKσ ⟨t, ht⟩).2 x).2, ← h]
    exact one_add_mul_cayleyParam ((hKσ ⟨t, ht⟩).2 x).1

/-- **Compatible structures with a prescribed Cayley coordinate near a closed set.** Let `J` be
compatible with `σ`, and `η` a smooth section of the endomorphisms anticommuting with `J` and
skew-adjoint for `σ` that vanishes on a closed set `A`. Inside any open set `V` containing `A`, the
structure `J` can be changed to a structure `J'` compatible with `σ` that near `A` is the Cayley
parametrization `(1 + η)⁻¹ J (1 + η)`. -/
theorem Compatible.exists_compatible_one_add_mul_eq [T2Space M] [SigmaCompactSpace M]
    (h₀ : σ.Compatible J)
    (hη : ∀ x, (η x).toLinearMap ∈
      (h₀.isNondegenerate.symplecticFormAt x).compatibleTangentSpace
        (J.almostComplexStructureAt x))
    {A V : Set M} (hA : IsClosed A) (hV : IsOpen V) (hAV : A ⊆ V) (hηA : ∀ x ∈ A, η x = 0) :
    ∃ J' : SmoothAlmostComplexStructure I M, σ.Compatible J' ∧
      (∀ x ∉ V, J'.toEndomorphism x = J.toEndomorphism x) ∧
      (∀ x ∈ A, J'.toEndomorphism x = J.toEndomorphism x) ∧
      ∀ᶠ x in 𝓝ˢ A, (1 + η x) * J'.toEndomorphism x = J.toEndomorphism x * (1 + η x) := by
  obtain ⟨e, _, U, hU, hcover⟩ := ContMDiffSection.exists_covering_frames (M := M) (E →L[ℝ] E)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
  obtain ⟨J', -, -, hJ'⟩ :=
    h₀.exists_continuousOn_compatible_one_add_mul_eq e U hU hcover hη hA hV hAV hηA
  exact ⟨J' 1, by simpa using hJ' 1 (by simp)⟩

end SmoothTwoForm

end TauCeti
