/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntersectionNumber.ImmersedTube
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Tube
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
import TauCeti.Geometry.Manifold.Complex.CoordinateDisc
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.VectorBundle.Section.Generic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.EulerClass

/-!
# The adjunction formula for immersed pseudoholomorphic curves

Let `N` be a closed connected four-manifold with an almost complex structure `J`, oriented by `J`,
and let `u : S → N` be a nonconstant immersed `J`-holomorphic curve from a closed connected Riemann
surface, in the class `A = u_*[S]`. The curve may have double points, the pairs `x ≠ y` with
`u x = u y`; suppose that there are finitely many. This file proves that

`A · A = ⟨c₁(N_u), [S]⟩ + ∑_{x ≠ y, u x = u y} index (x, y)`

(`TauCeti.intersectionForm_self_eq_evalFundamentalClass_firstChernClass_generalizedNormal_add_sum`),
where `N_u` is the normal bundle of `u` with its complex structure
(`TauCeti.generalizedNormalComplexStructure`) and the index is the local intersection index of the
two branches of `u`
(`TauCeti.HomologicalOrientation.intersectionIndex`). With `⟨c₁(N_u), [S]⟩ = c₁(u) - χ(S)` this is
the **adjunction formula**

`c₁(u) = χ(S) + A · A - 2 δ`, with `2 δ = ∑_{x ≠ y, u x = u y} index (x, y)`

(`TauCeti.curveChernNumber_eq_eulerChar_add_intersectionForm_sub_sum`). The sum is over ordered
pairs, so every unordered double point contributes two terms. The double points need not be
transverse. For an embedded curve the sum is empty, and the formula is that of
`TauCeti.EmbeddedPseudoholomorphicCurve.two_mul_genus_sub_two_eq`.

**The proof.** Choose a metric on `N` for which `J` is orthogonal. Its exponential map gives a tube
`Φ : N_u → N` (`TauCeti.generalizedNormalTube`), which is a local homeomorphism along the zero
section because `u` is an immersion. A framed chart of `Φ` over a coordinate disc of `S` has complex
linear partial derivatives at the origin, since the orthogonal splitting `T_u ⊕ N_u ≃ u^*TN` is
complex linear. So `Φ` preserves the complex orientations along the zero section
(`TauCeti.isOrientationPreservingAtZero_generalizedNormalTube`), and the self-intersection formula
for immersed surfaces with a tube
(`TauCeti.HomologicalOrientation.intersectionForm_self_eq_evalFundamentalClass_eulerClass_add_sum`)
applies. The Euler number of `N_u` with its complex orientation is its first Chern number.

## Main results

* `TauCeti.isOrientationPreservingAtZero_generalizedNormalTube`: the tube of a pseudoholomorphic
  curve preserves the complex orientations along the zero section.
* `TauCeti.intersectionForm_self_eq_evalFundamentalClass_firstChernClass_generalizedNormal_add_sum`:
  the self-intersection number of an immersed curve is its normal Chern number plus the sum of the
  indices of its ordered double points.
* `TauCeti.curveChernNumber_eq_eulerChar_add_intersectionForm_sub_sum`: the adjunction formula.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 and Appendix E (the adjunction formula for curves
  with double points).
* H. Whitney, *The self-intersections of a smooth n-manifold in 2n-space*, Ann. of Math. 45
  (1944), 220–246.
-/

public section

noncomputable section

open Bundle Module Set Topology AlgebraicTopology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure TauCeti.Manifold

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace E N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)

section Metric

variable [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)]

omit [T2Space S] in
/-- **The derivative of a framed chart of the tube.** Read the tube of `u` in the trivialization of
`N_u` at `φ 0`, along a map `φ : ℂ → S` differentiable at `0`. This framed chart is differentiable
at the origin. Its derivative along `ℂ × {0}` is that of `u ∘ φ`, and along the fibre it sends `ν`
to the orthogonal representative of the normal class with coordinate `ν`. -/
private theorem mfderiv_generalizedNormalTube_frame {φ : ℂ → S}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    let e := trivializationAt (Fin (finrank ℝ E - 2) → ℝ)
      (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) (φ 0)
    let τ : ℂ × (Fin (finrank ℝ E - 2) → ℝ) → N := fun q ↦
      generalizedNormalTube hJu hne ⟨φ q.1, e.symm (φ q.1) q.2⟩
    (∀ w, φ w ∈ e.baseSet) →
      MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (finrank ℝ E - 2) → ℝ)) I τ (0, 0) ∧
      (∀ w : ℂ, (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0 w : E) =
        mfderiv 𝓘(ℝ, ℂ) I u (φ 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0 w)) ∧
      ∀ ν, (mfderiv 𝓘(ℝ, Fin (finrank ℝ E - 2) → ℝ) I (fun z ↦ τ (0, z)) 0 ν : E) =
        generalizedTangentProdNormalEquiv hJu hne (φ 0) (0, e.symm (φ 0) ν) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  intro e τ hφe
  let := contMDiffVectorBundle_generalizedNormalPrebundle hJu hne
  let F := Fin (finrank ℝ E - 2) → ℝ
  let V : S → Type := fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x
  have hb : φ 0 ∈ e.baseSet := hφe 0
  let L : F ≃L[ℝ] V (φ 0) := (e.continuousLinearEquivAt ℝ (φ 0) hb).symm
  have he0 (w : ℂ) : e.symm (φ w) 0 = 0 := by
    rw [← e.coe_symmₗ (R := ℝ) (hφe w), map_zero]
  have hτ₁ : (fun y ↦ τ (y, 0)) = u ∘ φ := funext fun y ↦
    (congrArg (fun v ↦ generalizedNormalTube hJu hne ⟨φ y, v⟩) (he0 y)).trans
      (generalizedNormalTube_zeroSection hJu hne (φ y))
  refine ⟨?_, fun w ↦ ?_, fun ν ↦ ?_⟩
  · have hc : τ = generalizedNormalTube hJu hne ∘ e.toOpenPartialHomeomorph.symm ∘
        Prod.map φ id := funext fun q ↦
      congrArg (generalizedNormalTube hJu hne) (e.mk_symm (hφe q.1) q.2)
    rw [hc]
    refine MDifferentiableAt.comp (0, 0)
      ((contMDiff_generalizedNormalTube hJu hne).mdifferentiable (by simp) _) ?_
    refine MDifferentiableAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (0, 0) ?_
      (hφ.prodMap mdifferentiableAt_id)
    exact (e.contMDiffOn_symm (n := ∞).contMDiffAt
      (e.open_target.mem_nhds (e.mem_target.2 hb))).mdifferentiableAt (by simp)
  · rw [hτ₁]
    exact mfderiv_comp_apply 0 ((u.contMDiff _).mdifferentiableAt (by simp))
      hφ w
  · let B : F →L[ℝ] TangentSpace I (u (φ 0)) :=
      (generalizedTangentProdNormalEquiv hJu hne (φ 0)).toContinuousLinearMap.comp
        ((0 : F →L[ℝ] _).prod L.toContinuousLinearMap)
    have h := hasMFDerivAt_riemannianExp_comp_continuousLinearMap B (y := 0) (by simp)
    have hτ₂ : (fun z ↦ τ (0, z)) = fun z ↦ riemannianExp I N (u (φ 0)) (B z) := funext fun z ↦
      generalizedNormalTube_mk hJu hne (φ 0) (L z)
    rw [hτ₂]
    refine (congr($(h.mfderiv) ν)).trans ?_
    exact (DFunLike.congr_fun (mfderiv_congr_point (I := 𝓘(ℝ, TangentSpace I (u (φ 0))))
      (I' := I) (f := riemannianExp I N (u (φ 0))) (map_zero B)) (B ν)).trans
        (mfderiv_riemannianExp_apply_zero _ (B ν))

omit [T2Space S] in
/-- **A framed chart of the tube of a pseudoholomorphic curve preserves orientations.** Let `N` be
an almost complex four-manifold with a metric for which `J` is orthogonal at `u (φ 0)`, and let
`φ : ℂ → S` be pseudoholomorphic at `0`, with `φ` immersed at `0` and `u` at `φ 0`. Read the tube of
`u` in the trivialization of `N_u` at `φ 0`, along `φ`. This framed chart preserves orientations at
the origin, for the complex orientations of `ℂ`, of the fibre `N_u(φ 0)` and of `N`: at the origin
its two partial derivatives are complex linear. -/
private theorem isOrientationPreservingAt_generalizedNormalTube_frame (hE : finrank ℝ E = 4)
    (hF : finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2) (φ : ℂ → S)
    (hφ : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ S) φ 0)
    (hφinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0))
    (hJg : ∀ v w : TangentSpace I (u (φ 0)),
      inner ℝ (J.toEndomorphism (u (φ 0)) v) (J.toEndomorphism (u (φ 0)) w) = inner ℝ v w)
    (hx : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u (φ 0))) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    let e := trivializationAt (Fin (finrank ℝ E - 2) → ℝ)
      (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) (φ 0)
    (∀ w, φ w ∈ e.baseSet) → Manifold.Orientation.IsOrientationPreservingAt
      (((ofComplexManifold ℂ ℂ).orientation Complex.finrank_real_complex).prod
        (Manifold.Orientation.model (I := 𝓘(ℝ, Fin (finrank ℝ E - 2) → ℝ))
          (e.mapOrientation (Fin 2) (FiberBundle.mem_baseSet_trivializationAt' (φ 0))
            ((generalizedNormalComplexStructure hJu hne).orientation hF (φ 0))) (by simp [hF])))
      (J.orientation hE)
      (fun q : ℂ × (Fin (finrank ℝ E - 2) → ℝ) ↦
        generalizedNormalTube hJu hne ⟨φ q.1, e.symm (φ q.1) q.2⟩) (0, 0) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  intro e hφe
  let F := Fin (finrank ℝ E - 2) → ℝ
  let V : S → Type := fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x
  have hb : φ 0 ∈ e.baseSet := hφe 0
  let L : F ≃L[ℝ] V (φ 0) := (e.continuousLinearEquivAt ℝ (φ 0) hb).symm
  let τ : ℂ × F → N := fun q ↦ generalizedNormalTube hJu hne ⟨φ q.1, e.symm (φ q.1) q.2⟩
  let A := generalizedTangentProdNormalEquiv hJu hne (φ 0)
  obtain ⟨hτd, hd₁, hd₂⟩ : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) I τ (0, 0) ∧
      (∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ τ (y, 0)) 0 w =
        mfderiv 𝓘(ℝ, ℂ) I u (φ 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0 w)) ∧
      ∀ ν : F, mfderiv 𝓘(ℝ, F) I (fun z ↦ τ (0, z)) 0 ν = A (0, L ν) :=
    mfderiv_generalizedNormalTube_frame hJu hne hφ.mdifferentiableAt hφe
  have hτ0 : τ (0, 0) = u (φ 0) :=
    (congrArg (fun v ↦ generalizedNormalTube hJu hne ⟨φ 0, v⟩) (map_zero L)).trans
      (generalizedNormalTube_zeroSection hJu hne (φ 0))
  have hJτ (v : E) : J (τ (0, 0)) v = J (u (φ 0)) v := by rw [hτ0]
  -- The complex structure of the fibre `N_u(φ 0)`, read in the trivialization.
  let JNa := (generalizedNormalComplexStructure hJu hne).almostComplexStructureAt (φ 0)
  let K : AlmostComplexStructure F := JNa.transport L.symm.toLinearEquiv
  have hKo : K.orientation hF = e.mapOrientation (Fin 2) hb
      ((generalizedNormalComplexStructure hJu hne).orientation hF (φ 0)) := by
    have he : IsComplexLinearMap JNa K L.symm.toLinearEquiv.toLinearMap :=
      JNa.isComplexLinearMap_transport L.symm.toLinearEquiv
    rw [← AlmostComplexStructure.map_orientation he
        ((VectorBundle.finrank_eq ℝ F V (φ 0)).trans hF),
      ← (generalizedNormalComplexStructure hJu hne).orientation_apply hF (φ 0),
      Trivialization.mapOrientation_apply]
    -- `L⁻¹` is the linear equivalence of `e` at `φ 0`.
    rw [show L.symm.toLinearEquiv = e.linearEquivAt ℝ (φ 0) hb from
      LinearEquiv.ext fun v ↦ by simp [L]]
  have hK (ν : F) : L (K ν) = generalizedNormalComplexStructure hJu hne (φ 0) (L ν) := by
    simp [K, JNa]
  rw [← hKo]
  refine (ofComplexManifold ℂ ℂ).isOrientationPreservingAt_prod_model_orientation
    Complex.finrank_real_complex K hF (show finrank ℝ E = 2 + 2 by rw [hE]) (τ := τ)
    (fun w ↦ ?_) (fun ν ↦ ⟨0, ?_⟩) ((injective_iff_map_eq_zero _).2 fun (w : ℂ × F) hw ↦ ?_)
  · exact (hd₁ _).trans ((congrArg (mfderiv 𝓘(ℝ, ℂ) I u (φ 0)) (hφ.mfderiv_apply_commute w)).trans
      (((hJu.isPseudoholomorphicAt (φ 0)).mfderiv_apply_commute _).trans
        ((hJτ _).symm.trans (congrArg (J (τ (0, 0))) (hd₁ w).symm))))
  · have h := generalizedTangentProdNormalEquiv_apply_commute hJu hne (φ 0) hJg 0 (L ν)
    rw [map_zero] at h
    have h' : A (0, L (K ν)) = J (u (φ 0)) (A (0, L ν)) :=
      (congrArg (fun v ↦ A (0, v)) (hK ν)).trans h
    exact (map_zero _).trans (sub_eq_zero.2 ((hJτ _).trans ((congrArg (J (u (φ 0))) (hd₂ ν)).trans
      (h'.symm.trans (hd₂ (K ν)).symm)))).symm
  · have h := (mfderiv_prod_eq_add_apply (v := w) hτd).symm.trans hw
    obtain ⟨h₁, h₂⟩ := (mfderiv_apply_add_generalizedTangentProdNormalEquiv_eq_zero_iff hJu hne
      hx).1 ((congrArg₂ (· + · : E → E → E) (hd₁ w.1) (hd₂ w.2)).symm.trans h)
    exact Prod.ext ((map_eq_zero_iff _ hφinj).1 h₁) ((map_eq_zero_iff _ L.injective).1 h₂)

/-- **The tube of a pseudoholomorphic curve preserves the complex orientations along the zero
section.** Let `N` be a closed almost complex four-manifold with a metric for which `J` is
orthogonal at `u x`, and let `u : S → N` be a nonconstant pseudoholomorphic curve which is immersed
at `x`. Then the exponential tube of the generalized normal bundle of `u` preserves orientations at
the zero vector over `x`, for the complex orientations of `S`, `N_u` and `N`. -/
theorem isOrientationPreservingAtZero_generalizedNormalTube (hE : finrank ℝ E = 4)
    (hF : finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2) {x : S}
    (hJg : ∀ v w : TangentSpace I (u x),
      inner ℝ (J.toEndomorphism (u x) v) (J.toEndomorphism (u x) w) = inner ℝ v w)
    (hx : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    ((generalizedNormalComplexStructure hJu hne).orientation hF).IsOrientationPreservingAtZero
      (n := 1) hF (complexHomologicalOrientation S) Complex.finrank_real_complex
      ((J.orientation hE).toHomologicalOrientation hE)
      ⟨generalizedNormalTube hJu hne, (contMDiff_generalizedNormalTube hJu hne).continuous⟩ x := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := .restrictScalars ℝ (𝕜' := ℂ) inferInstance
  let F := Fin (finrank ℝ E - 2) → ℝ
  let V : S → Type := fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x
  let e := trivializationAt F V x
  let oN := (generalizedNormalComplexStructure hJu hne).orientation hF
  have hb : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨φ, hφ, hφ0, hφU, hφJ, hφinj⟩ := exists_isOpenEmbedding_isPseudoholomorphicAt_zero x
    (Filter.inter_mem (e.open_baseSet.mem_nhds hb)
      (oN.eventually_mapOrientation_eq (by simp [hF]) e hb))
  have hφe (w : ℂ) : φ w ∈ e.baseSet := (hφU ⟨w, rfl⟩).1
  let o₀ := e.mapOrientation (Fin 2) hb (oN x)
  let τ : C(ℂ × F, N) := ⟨fun q ↦ generalizedNormalTube hJu hne ⟨φ q.1, e.symm (φ q.1) q.2⟩,
    (contMDiff_generalizedNormalTube hJu hne).continuous.comp
      (e.continuousOn_symm.comp_continuous (φ.continuous.prodMap continuous_id)
        fun q ↦ ⟨hφe q.1, mem_univ _⟩)⟩
  refine (VectorBundleOrientation.isOrientationPreservingAtZero_iff ..).2 ⟨φ, hφ, e,
    inferInstance, o₀,
    (Manifold.Orientation.model (I := 𝓘(ℝ, F)) o₀ (by simp [F, hF])).toHomologicalOrientation hF,
    τ, hφ0, hφe, fun w hw ↦ (hφU ⟨w, rfl⟩).2 hw,
    Manifold.Orientation.toHomologicalOrientation_model_zero o₀ hF, fun w v ↦ rfl, ?_⟩
  subst hφ0
  have hτ := isOrientationPreservingAt_generalizedNormalTube_frame hJu hne hE hF φ hφJ hφinj hJg
    hx hφe
  rw [comap_complexHomologicalOrientation_of_isPseudoholomorphicAt hφ hφJ hφinj,
    ← toHomologicalOrientation_orientation_ofComplexManifold,
    ← Manifold.Orientation.toHomologicalOrientation_prod _ _
      (by rw [finrank_prod, Complex.finrank_real_complex, hF])]
  exact (Manifold.Orientation.localIndex_toHomologicalOrientation _ hE _ _ τ
    hτ.isInvertible_mfderiv).trans
      (Manifold.Orientation.orientationSign_of_isOrientationPreservingAt hτ)

end Metric

/-! ### The self-intersection and adjunction formulas -/

section Adjunction

variable [ConnectedSpace N] [CompactSpace S] [ChartedSpace (ℂ × ℂ) (S × S)]
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G)]
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- **The self-intersection of an immersed pseudoholomorphic curve.** Let `u : S → N` be a
nonconstant immersed closed pseudoholomorphic curve with finitely many ordered double points in a
closed connected almost complex four-manifold, oriented by its almost complex structure. The
self-intersection number of `u_*[S]` is the first Chern number of the normal bundle `N_u` plus the
sum of the intersection indices of `u` with itself at its ordered double points. -/
theorem intersectionForm_self_eq_evalFundamentalClass_firstChernClass_generalizedNormal_add_sum
    (hE : finrank ℝ E = 4)
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x))
    (hD : {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2}.Finite) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    let oS := complexHomologicalOrientation S
    let oN := (J.orientation hE).toHomologicalOrientation hE
    let f : C(S, N) := ⟨u, u.contMDiff.continuous⟩
    oN.intersectionForm hE rfl (oS.mapFundamentalClass Complex.finrank_real_complex f)
        (oS.mapFundamentalClass Complex.finrank_real_complex f) =
      (oS.evalFundamentalClass Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id S)
        (firstChernClass G (generalizedNormalComplexStructure hJu hne).Fiber)).down +
      ∑ q ∈ hD.toFinset, (oS.prod Complex.finrank_real_complex oS).intersectionIndex oN
        (f.comp .fst) (f.comp .snd) q := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := contMDiffVectorBundle_generalizedNormalPrebundle hJu hne
  intro oS oN f
  have hF : finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 := by simp [hE]
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := .restrictScalars ℝ (𝕜' := ℂ) inferInstance
  have : Orientable I N := ⟨⟨J.orientation rfl⟩⟩
  -- An auxiliary metric for which `J` is orthogonal gives the tube.
  obtain ⟨g, hg⟩ := J.exists_contMDiffRiemannianMetric_compatible (n := ⊤)
  let : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have := instIsContMDiffRiemannianBundle g
  obtain ⟨s, -, hs⟩ := exists_contMDiffSection_regular_finite_zero_of_finrank_eq (n := 1)
    (X := ℂ) (F := Fin (finrank ℝ E - 2) → ℝ)
    (V := fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)
    (Complex.finrank_real_complex.trans hF.symm)
  rw [(generalizedNormalComplexStructure hJu hne).firstChernClass_fiber_eq_eulerClass G hF]
  exact HomologicalOrientation.intersectionForm_self_eq_evalFundamentalClass_eulerClass_add_sum _ hF
    oS Complex.finrank_real_complex I oN hE f
    ⟨generalizedNormalTube hJu hne, (contMDiff_generalizedNormalTube hJu hne).continuous⟩
    (generalizedNormalTube_zeroSection hJu hne)
    (isLocalHomeomorphOn_generalizedNormalTube hJu hne himm)
    (fun x ↦ isOrientationPreservingAtZero_generalizedNormalTube hJu hne hE hF (hg (u x)) (himm x))
    s.contMDiff.continuous hs hD

include hJu in
/-- **The adjunction formula for immersed pseudoholomorphic curves.** Let `u : S → N` be an
immersed pseudoholomorphic curve from a nonempty closed connected Riemann surface, with finitely
many ordered double points, in the class `A` of a closed connected almost complex four-manifold,
oriented by its almost complex structure. Then `c₁(u) = χ(S) + A · A - 2 δ`, where `2 δ` is the sum
of the intersection indices of `u` with itself at its ordered double points. Being immersed, `u` is
not constant. -/
theorem curveChernNumber_eq_eulerChar_add_intersectionForm_sub_sum [Nonempty S]
    (hE : finrank ℝ E = 4)
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x))
    (hD : {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2}.Finite) :
    let oS := complexHomologicalOrientation S
    let oN := (J.orientation hE).toHomologicalOrientation hE
    let f : C(S, N) := ⟨u, u.contMDiff.continuous⟩
    curveChernNumber G' J u = eulerChar S +
      oN.intersectionForm hE rfl (oS.mapFundamentalClass Complex.finrank_real_complex f)
        (oS.mapFundamentalClass Complex.finrank_real_complex f) -
      ∑ q ∈ hD.toFinset, (oS.prod Complex.finrank_real_complex oS).intersectionIndex oN
        (f.comp .fst) (f.comp .snd) q := by
  intro oS oN f
  -- An immersion of a nonempty surface is not constant.
  have hne : ∃ x₁ x₂, u x₁ ≠ u x₂ := by
    obtain ⟨x⟩ := ‹Nonempty S›
    by_contra! h
    have hx := himm x
    rw [show (u : S → N) = fun _ ↦ u x from funext fun y ↦ h y x, mfderiv_const] at hx
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (hx (a₁ := (1 : ℂ)) (a₂ := (0 : ℂ)) rfl)
  have : Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp [hE]⟩
  have h := intersectionForm_self_eq_evalFundamentalClass_firstChernClass_generalizedNormal_add_sum
    hJu hne ℂ hE himm hD
  have hc :=
    evalFundamentalClass_firstChernClass_generalizedNormal_eq_curveChernNumber_sub_eulerChar
      hJu hne ℂ G' himm
  refine eq_sub_of_add_eq (Eq.trans ?_ (congrArg (eulerChar S + ·) h.symm))
  dsimp only
  rw [hc]
  ring

end Adjunction

end TauCeti
