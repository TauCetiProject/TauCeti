/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff.Topology
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Pulling back almost complex structures is continuous

A `Cʳ` diffeomorphism `h : M → N` pulls a `Cⁿ` almost complex structure `J` on `N` back to the
structure `(h^* J)_x = (dh_x)⁻¹ ∘ J_(h x) ∘ dh_x` on `M` when `n + 1 ≤ r`
(`TauCeti.ContMDiffAlmostComplexStructure.pullback`). This file proves that the pullback depends
continuously on `J` for the `Cⁿ` topologies of compact convergence of all derivatives up to
order `n` (`TauCeti.ContMDiffAlmostComplexStructure.frameTopology`), in a covering frame system
of `End(TN)` and any frame system of `End(TM)`, on manifolds with locally compact (in particular
finite-dimensional) models. For smooth structures and a smooth diffeomorphism this is the `C^∞`
topology, and pulling back along `h` is then a homeomorphism, with inverse the pullback along
`h⁻¹`. So the group of diffeomorphisms of `M` acts on the space of smooth almost complex structures
by homeomorphisms; this is the continuity of the action `J ↦ φ^* J` of symplectomorphisms on
compatible almost complex structures used to build the seam-compatible structures of a mapping
torus.

The statement is one about sections of the endomorphism bundles
(`ContMDiffSection.continuous_frameTopology_of_apply_eq_inverse_mfderiv_comp`). Read in the
frame of `End(TM)` at `x` and the frame of `End(TN)` at `h x`, the coefficients of
`(dh)⁻¹ ∘ S(h ·) ∘ dh` at `y` are `C(y) ∘ c(h y) ∘ B(y)`, where `c` are the coefficients of `S`
and `B(y)`, `C(y)` are the differentials of `h` at `y` and of `h⁻¹` at `h y` read in the tangent
charts at `x` and `h x`. These are `Cⁿ` on the overlap of the charts since `h` is `Cⁿ⁺¹`
(`ContMDiff.mfderiv_inTangentCoordinates`), so the coefficients of the pulled-back section are
obtained from those of `S` by composing with `h` and applying a fixed `Cⁿ` family of linear maps,
two continuous operations on the weak Whitney spaces of coefficients
(`ContMDiffMap.continuous_comp_manifoldWeakWhitney`, `ContMDiffMap.continuous_clmApplyLinearMap`).
The topology of a covering frame system of `End(TN)` does not depend on the frames
(`ContMDiffSection.frameTopology_eq_of_covers`), and that of the covering frames of `End(TM)` used
here is finer than that of any other frames (`ContMDiffSection.frameTopology_le_of_cover`), so
these frames may be used.

## Main results

* `ContMDiffSection.continuous_frameTopology_of_apply_eq_inverse_mfderiv_comp`: conjugating
  `Cⁿ` sections of `End(TN)` by the differential of a `Cⁿ⁺¹` diffeomorphism is continuous.
* `TauCeti.ContMDiffAlmostComplexStructure.continuous_pullback_frameTopology`: pulling back `Cⁿ`
  almost complex structures along a `Cⁿ⁺¹` diffeomorphism is continuous.
* `TauCeti.SmoothAlmostComplexStructure.continuous_pullback_frameTopology`,
  `TauCeti.SmoothAlmostComplexStructure.isHomeomorph_pullback_frameTopology`: pulling back smooth
  almost complex structures along a smooth diffeomorphism is a homeomorphism.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (the action of diffeomorphisms on spaces of
  almost complex structures).
* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1 (continuity of composition in the
  compact-open `Cⁿ` topologies).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {n r : ℕ∞} {ι κ : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  (e' : κ → Trivialization (E' →L[ℝ] E')
    (π (E' →L[ℝ] E') (fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)))
  [∀ j, MemTrivializationAtlas (e' j)]
  (U' : κ → Opens N) (hU' : ∀ j, (U' j : Set N) ⊆ (e' j).baseSet)

namespace ContMDiffSection

/-- Read in the tangent charts at `x` and `h x`, the conjugate `(dh_y)⁻¹ ∘ S ∘ dh_y` of an
endomorphism `S` of `T_(h y) N` is `C ∘ S' ∘ B`, where `S'` is `S` read in the chart at `h x` and
`B`, `C` are the differentials of `h` at `y` and of `h⁻¹` at `h y` read in these charts. -/
private theorem inCoordinates_inverse_mfderiv_comp (h : M ≃ₘ^r⟮I, I'⟯ N) (hr : (r : ℕ∞ω) ≠ 0)
    {x y : M} (hy : h y ∈ (trivializationAt E' (TangentSpace I') (h x)).baseSet)
    (S : TangentSpace I' (h y) →L[ℝ] TangentSpace I' (h y)) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x y x y
        ((mfderiv I I' h y).inverse ∘L S ∘L mfderiv I I' h y) =
      inTangentCoordinates I' I id h.symm (mfderiv I' I h.symm) (h x) (h y) ∘L
        ContinuousLinearMap.inCoordinates E' (TangentSpace I') E' (TangentSpace I')
          (h x) (h y) (h x) (h y) S ∘L
        inTangentCoordinates I I' id h (mfderiv I I' h) x y := by
  have hinv (w : TangentSpace I' (h y)) :
      (mfderiv I I' h y).inverse w = mfderiv I' I h.symm (h y) w := by
    conv_lhs => rw [← h.mfderiv_apply_mfderiv_symm_apply hr y w]
    exact (h.isInvertible_mfderiv hr).inverse_apply_self _
  ext v
  simp only [ContinuousLinearMap.comp_apply, inTangentCoordinates,
    ContinuousLinearMap.inCoordinates, id, Trivialization.symmL_continuousLinearMapAt _ hy, hinv,
    h.symm_apply_apply]
  -- The remaining base point `h⁻¹ (h y)` indexes the tangent space of the vector it acts on.
  rw [h.symm_apply_apply]

/-- The family `y ↦ (T ↦ C y ∘ T ∘ B y)` of linear maps `End(E') → End(E)`, where `B y` and `C y`
are the differentials of `h` at `y` and of `h⁻¹` at `h y` read in the tangent charts at `x` and
`h x`, is `Cⁿ` on the overlap of these charts when `h` is `Cⁿ⁺¹`. -/
private theorem contMDiffOn_compL_inTangentCoordinates (h : M ≃ₘ^r⟮I, I'⟯ N)
    (hnr : (n : ℕ∞ω) + 1 ≤ r) (x : M) :
    ContMDiffOn I 𝓘(ℝ, (E' →L[ℝ] E') →L[ℝ] (E →L[ℝ] E)) n
      (fun y ↦ (ContinuousLinearMap.compL ℝ E E' E
          (inTangentCoordinates I' I id h.symm (mfderiv I' I h.symm) (h x) (h y))).comp
        ((ContinuousLinearMap.compL ℝ E E' E').flip
          (inTangentCoordinates I I' id h (mfderiv I I' h) x y)))
      ((chartAt H x).source ∩ h ⁻¹' (chartAt H' (h x)).source) := by
  have hB := h.contMDiff.mfderiv_inTangentCoordinates (m := (n : ℕ∞ω)) hnr x
  have hC : ContMDiffOn I 𝓘(ℝ, E' →L[ℝ] E) n
      (fun y ↦ inTangentCoordinates I' I id h.symm (mfderiv I' I h.symm) (h x) (h y))
      ((chartAt H x).source ∩ h ⁻¹' (chartAt H' (h x)).source) := by
    refine (h.symm.contMDiff.mfderiv_inTangentCoordinates (m := (n : ℕ∞ω)) hnr
      (h x)).comp (h.contMDiff.of_le (le_self_add.trans hnr)).contMDiffOn fun y hy ↦ ?_
    simpa using And.symm hy
  exact ((ContinuousLinearMap.compL ℝ E E' E).contMDiff.comp_contMDiffOn hC).clm_comp
    ((ContinuousLinearMap.compL ℝ E E' E').flip.contMDiff.comp_contMDiffOn hB)

variable [LocallyCompactSpace E] [LocallyCompactSpace E']

/-- **Conjugating endomorphism sections by a differential is continuous.** Let `h : M → N` be a
`Cʳ` diffeomorphism with `n + 1 ≤ r`, on manifolds with locally compact models. If `t p` is the
`Cⁿ` section `x ↦ (dh_x)⁻¹ ∘ S p (h x) ∘ dh_x` of `End(TM)` for a family `S p` of `Cⁿ` sections of
`End(TN)` which is continuous for the compact derivative topology of a covering frame system, then
`t` is continuous for that of any frame system of `End(TM)`. -/
theorem continuous_frameTopology_of_apply_eq_inverse_mfderiv_comp
    (hcover' : ∀ y, ∃ j, y ∈ U' j) (h : M ≃ₘ^r⟮I, I'⟯ N) (hnr : n + 1 ≤ r)
    {P : Type*} [TopologicalSpace P]
    {s : P → Cₛ^n⟮I'; E' →L[ℝ] E', fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯}
    {t : P → Cₛ^n⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hst : ∀ p x, t p x = (mfderiv I I' h x).inverse ∘L s p (h x) ∘L mfderiv I I' h x) :
    let _ := frameTopology (I := I') (n := n) e' U' hU'
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous s → Continuous t := by
  have hnr' : (n : ℕ∞ω) + 1 ≤ r := by exact_mod_cast hnr
  have hr : (r : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le (by simp) hnr').ne'
  -- Read both topologies in the frames of the atlas trivializations. On `M` the frame at `x` is
  -- used on the part of its domain that `h` maps into the domain of the frame at `h x`.
  let eM (x : M) := trivializationAt (E →L[ℝ] E)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
  let UM (x : M) : Opens M := ⟨(chartAt H x).source ∩ h ⁻¹' (chartAt H' (h x)).source,
    (chartAt H x).open_source.inter ((chartAt H' (h x)).open_source.preimage h.continuous)⟩
  have hUM : ∀ x, (UM x : Set M) ⊆ (eM x).baseSet := fun x y hy ↦ by simpa [eM] using hy.1
  let eN (y : N) := trivializationAt (E' →L[ℝ] E')
    (fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) y
  let UN (y : N) : Opens N := ⟨(eN y).baseSet, (eN y).open_baseSet⟩
  rw [frameTopology_eq_of_covers e' U' hU' hcover' eN UN (fun _ ↦ subset_rfl)
    fun y ↦ ⟨y, mem_baseSet_trivializationAt _ _ _⟩]
  intro _ _ hs
  -- The frames at the points of `M` cover it, so their topology is finer than that of `e`.
  refine continuous_le_rng
    (frameTopology_le_of_cover eM UM hUM (fun x ↦ ⟨x, by simp [UM]⟩) e U hU) ?_
  let _ := frameTopology (I := I) (n := n) eM UM hUM
  refine (continuous_frameTopology_iff_frameCoordinates eM UM hUM).2 fun x ↦ ?_
  -- The coefficients of `t p` in the frame at `x` are those of `s p` in the frame at `h x`,
  -- composed with `h`, to which a fixed `Cⁿ` family `A` of linear maps is applied.
  let j : C^n⟮I, UM x; I', UN (h x)⟯ :=
    ⟨fun y ↦ ⟨h y, by simpa [UN, eN] using y.property.2⟩,
      (TauCeti.ContMDiff.subtypeVal_comp_iff (UN (h x)) _).mp
        ((h.contMDiff.of_le (le_self_add.trans hnr')).comp contMDiff_subtypeVal)⟩
  let A : C^n⟮I, UM x; 𝓘(ℝ, (E' →L[ℝ] E') →L[ℝ] (E →L[ℝ] E)), (E' →L[ℝ] E') →L[ℝ] (E →L[ℝ] E)⟯ :=
    ⟨_, (contMDiffOn_compL_inTangentCoordinates h hnr' x).comp_contMDiff contMDiff_subtypeVal
      fun y ↦ y.property⟩
  have key (p : P) : (eM x).frameCoordinates (hUM x) (t p) =
      ContMDiffMap.clmApplyLinearMap A
        (((eN (h x)).frameCoordinates (U := UN (h x)) subset_rfl (s p)).comp j) := by
    refine ContMDiffMap.ext fun y ↦ ?_
    have hy : h y ∈ (trivializationAt E' (TangentSpace I') (h x)).baseSet := by
      simpa using y.property.2
    simp only [Bundle.Trivialization.frameCoordinates_apply, ContMDiffMap.clmApplyLinearMap_apply,
      ContMDiffMap.comp_apply, eM, hom_trivializationAt_apply, hst,
      inCoordinates_inverse_mfderiv_comp h hr hy]
    ext v
    simp [A, j, eN, hom_trivializationAt_apply]
  exact ((ContMDiffMap.continuous_clmApplyLinearMap A).comp
    (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      (((continuous_frameCoordinates eN UN (fun _ ↦ subset_rfl) (h x)).comp hs).prodMk
        (continuous_const (y := j))))).congr fun p ↦ (key p).symm

end ContMDiffSection

namespace TauCeti

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

namespace ContMDiffAlmostComplexStructure

/-- **Pulling back `Cⁿ` almost complex structures is continuous.** For a `Cʳ` diffeomorphism
`h : M → N` with `n + 1 ≤ r`, the map `J ↦ h^* J` from the `Cⁿ` almost complex structures on `N`
to those on `M` is continuous for the `Cⁿ` topologies of a covering frame system of `End(TN)` and
any frame system of `End(TM)`. -/
theorem continuous_pullback_frameTopology (hcover' : ∀ y, ∃ j, y ∈ U' j)
    (h : M ≃ₘ^r⟮I, I'⟯ N) (hnr : n + 1 ≤ r) :
    let _ := frameTopology (n := n) e' U' hU'
    let _ := frameTopology (n := n) e U hU
    Continuous fun J : ContMDiffAlmostComplexStructure I' n N ↦ pullback h J hnr := by
  let _ := ContMDiffSection.frameTopology (I := I') (n := n) e' U' hU'
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  intro _ _
  refine (continuous_frameTopology_iff e U hU).2 <|
    ContMDiffSection.continuous_frameTopology_of_apply_eq_inverse_mfderiv_comp e U hU e' U' hU'
      hcover' h hnr (s := toEndomorphism) (fun J x ↦ ?_)
      (isEmbedding_toEndomorphism_frameTopology e' U' hU').continuous
  ext v
  exact pullback_apply h J hnr x v

end ContMDiffAlmostComplexStructure

namespace SmoothAlmostComplexStructure

/-- **Pulling back smooth almost complex structures is continuous.** For a smooth diffeomorphism
`h : M → N`, the map `J ↦ h^* J` from the smooth almost complex structures on `N` to those on `M`
is continuous for the `C^∞` topologies of a covering frame system of `End(TN)` and any frame system
of `End(TM)`. -/
theorem continuous_pullback_frameTopology (hcover' : ∀ y, ∃ j, y ∈ U' j)
    (h : M ≃ₘ⟮I, I'⟯ N) :
    let _ := frameTopology e' U' hU'
    let _ := frameTopology e U hU
    Continuous fun J : SmoothAlmostComplexStructure I' N ↦ J.pullback h := by
  let _ := ContMDiffSection.frameTopology (I := I') (n := ∞) e' U' hU'
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  intro _ _
  refine (continuous_frameTopology_iff e U hU).2 <|
    ContMDiffSection.continuous_frameTopology_of_apply_eq_inverse_mfderiv_comp (n := ⊤) (r := ⊤)
      e U hU e' U' hU' hcover' h (by simp) (s := toEndomorphism) (fun J x ↦ ?_)
      (isEmbedding_toEndomorphism_frameTopology e' U' hU').continuous
  ext v
  exact pullback_apply h J x v

/-- **Pulling back smooth almost complex structures is a homeomorphism.** For a smooth
diffeomorphism `h : M → N`, the map `J ↦ h^* J` is a homeomorphism from the smooth almost complex
structures on `N` to those on `M`, for the `C^∞` topologies of covering frame systems, with
inverse the pullback along `h⁻¹`. -/
theorem isHomeomorph_pullback_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    (hcover' : ∀ y, ∃ j, y ∈ U' j) (h : M ≃ₘ⟮I, I'⟯ N) :
    let _ := frameTopology e' U' hU'
    let _ := frameTopology e U hU
    IsHomeomorph fun J : SmoothAlmostComplexStructure I' N ↦ J.pullback h := by
  intro _ _
  exact (Homeomorph.mk (Equiv.mk (fun J : SmoothAlmostComplexStructure I' N ↦ J.pullback h)
      (fun J : SmoothAlmostComplexStructure I M ↦ J.pullback h.symm)
      (pullback_symm_pullback h) (pullback_pullback_symm h))
    (continuous_pullback_frameTopology e U hU e' U' hU' hcover' h)
    (continuous_pullback_frameTopology e' U' hU' e U hU hcover h.symm)).isHomeomorph

end SmoothAlmostComplexStructure

end TauCeti
