/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.Complexification
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# Complex interpolation of real Banach couples

Calderón's complex method needs complex scalars. For a compatible couple `(X₀, X₁)` of *real*
normed spaces, take a compatible couple `(Y₀, Y₁)` of complex normed spaces with real-linear maps
`J₀ : X₀ → Y₀`, `J₁ : X₁ → Y₁` that agree on the intersection. For any such data,
`TauCeti.CompatibleCouple.ComplexMethodSpace.realInterClosure` is the closure of the image of
`X₀ ∩ X₁` in `[Y₀, Y₁]_θ`, a real subspace with the inherited norm, complete when `Y₀` and `Y₁`
are. The image of `X₀ ∩ X₁` is dense in it, under the bundled canonical map
`TauCeti.CompatibleCouple.ComplexMethodSpace.interToRealInterClosure`.

When `J₀`, `J₁` are complexification inclusions, that is, `Y₀`, `Y₁` are complexifications of
`X₀`, `X₁` with `J₀`, `J₁` the inclusions as real parts, this closure is the complex interpolation
space of the real couple. This file shows that the construction is functorial for real operators
and does not depend on the choice of complexification beyond equivalence of norms:

* complex maps `S₀`, `S₁` of the complexified endpoints that restrict on `X₀ ∩ X₁` to real maps
  `T₀`, `T₁` (`S₀ ∘ J₀ = J₀' ∘ T₀` there) induce a real map of the real interpolation spaces
  (`TauCeti.CompatibleCouple.ComplexMethodSpace.realInterClosureMap`), of norm at most
  `‖S₀‖ ^ (1 - θ) ‖S₁‖ ^ θ`;
* two complexifications related by endpoint isomorphisms `e₀`, `e₁` give isomorphic real
  interpolation spaces (`TauCeti.CompatibleCouple.ComplexMethodSpace.realInterClosureEquiv`),
  with the norm of the isomorphism at most `‖e₀‖ ^ (1 - θ) ‖e₁‖ ^ θ` and that of its inverse at
  most `‖e₀⁻¹‖ ^ (1 - θ) ‖e₁⁻¹‖ ^ θ`. Here `e₀ ∘ J₀ = J₀'` on `X₀ ∩ X₁`, and `e₀`, `e₁` carry the
  intersection `Y₀ ∩ Y₁` into `Y₀' ∩ Y₁'` while `e₀⁻¹`, `e₁⁻¹` carry `Y₀' ∩ Y₁'` back into
  `Y₀ ∩ Y₁`. Changing the endpoint norms of a fixed complexified couple to equivalent ones supplies
  such maps by the identity, so equivalent endpoint norms give equivalent interpolation norms.

A canonical choice is the complexification `X_ℂ = X ⊕ i X` with its Taylor norm
`‖x + i y‖ = sup_φ ‖cos φ • x - sin φ • y‖`, inside the complexification of the real sum space
`X₀ + X₁` (`TauCeti.CompatibleCouple.complexify`, with real interpolation space
`TauCeti.CompatibleCouple.realComplexMethod`). Complexifying a real operator preserves its norm
for the Taylor norms, so real operators interpolate on these spaces with the exact constant
`‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ` (`TauCeti.CompatibleCouple.norm_realComplexMethodMap_le`), and the
interpolation inequality `‖x‖_θ ≤ ‖x‖_{X₀} ^ (1 - θ) ‖x‖_{X₁} ^ θ` holds on real elements of the
intersection (`TauCeti.CompatibleCouple.norm_interToRealComplexMethod_le_rpow_mul_rpow`).

## References

* A.-P. Calderón, *Intermediate spaces and interpolation, the complex method*, Studia Math. 24
  (1964), 113–190.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Appendix C.2 (complex interpolation of real Banach couples).
* G. A. Muñoz, Y. Sarantopoulos, A. Tonge, *Complexifications of real Banach spaces,
  polynomials and multilinear maps*, Studia Math. 134 (1999), 1–33.
-/

public noncomputable section

open Set

namespace TauCeti.CompatibleCouple

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {C : CompatibleCouple ℝ X₀ X₁ V}
  {Y₀ Y₁ W : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁]
  [NormedSpace ℂ Y₁] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  {D : CompatibleCouple ℂ Y₀ Y₁ W}

namespace ComplexMethodSpace

variable [ContinuousAdd W] [T1Space W]

/-! ### The real interpolation space -/

section RealInterClosure

variable (θ : ℝ) (J₀ : X₀ →L[ℝ] Y₀) (J₁ : X₁ →L[ℝ] Y₁)
  (hJ : ∀ x : C.inter, D.embed₀ (J₀ (C.interFst x)) = D.embed₁ (J₁ (C.interSnd x)))

/-- The closure in `[Y₀, Y₁]_θ` of the image of the real intersection `X₀ ∩ X₁` under `J₀`, `J₁`,
a real subspace with the inherited norm. When `J₀`, `J₁` are complexification inclusions, this is
the complex interpolation space of the real couple `(X₀, X₁)`. -/
def realInterClosure : Submodule ℝ (D.ComplexMethodSpace θ) :=
  (LinearMap.range (((ofInter θ).restrictScalars ℝ).comp (interOfReal J₀ J₁ hJ) :
    C.inter →ₗ[ℝ] D.ComplexMethodSpace θ)).topologicalClosure

theorem coe_realInterClosure :
    (realInterClosure θ J₀ J₁ hJ : Set (D.ComplexMethodSpace θ)) =
      closure (range fun x : C.inter ↦ ofInter θ (interOfReal J₀ J₁ hJ x)) := by
  rw [realInterClosure, Submodule.topologicalClosure_coe, LinearMap.coe_range,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_restrictScalars', Function.comp_def]

theorem ofInter_interOfReal_mem_realInterClosure (x : C.inter) :
    ofInter θ (interOfReal J₀ J₁ hJ x) ∈ realInterClosure θ J₀ J₁ hJ := by
  rw [← SetLike.mem_coe, coe_realInterClosure]
  exact subset_closure (mem_range_self x)

theorem isClosed_realInterClosure :
    IsClosed (realInterClosure θ J₀ J₁ hJ : Set (D.ComplexMethodSpace θ)) :=
  Submodule.isClosed_topologicalClosure _

instance [CompleteSpace Y₀] [CompleteSpace Y₁] : CompleteSpace (realInterClosure θ J₀ J₁ hJ) :=
  (isClosed_realInterClosure θ J₀ J₁ hJ).completeSpace_coe

/-- The real interpolation space is the smallest closed real subspace containing the image of
`X₀ ∩ X₁`. -/
theorem realInterClosure_le_iff {S : Submodule ℝ (D.ComplexMethodSpace θ)}
    (hS : IsClosed (S : Set (D.ComplexMethodSpace θ))) :
    realInterClosure θ J₀ J₁ hJ ≤ S ↔ ∀ x : C.inter, ofInter θ (interOfReal J₀ J₁ hJ x) ∈ S := by
  refine ⟨fun h x ↦ h (ofInter_interOfReal_mem_realInterClosure θ J₀ J₁ hJ x), fun h ↦ ?_⟩
  refine Submodule.topologicalClosure_minimal _ ?_ hS
  rintro _ ⟨x, rfl⟩
  exact h x

/-- The canonical map of the real intersection `X₀ ∩ X₁` into the real interpolation space:
`ofInter θ` applied to the image under `J₀`, `J₁`. -/
def interToRealInterClosure : C.inter →L[ℝ] realInterClosure θ J₀ J₁ hJ :=
  (((ofInter θ).restrictScalars ℝ) ∘L interOfReal J₀ J₁ hJ).codRestrict _ fun x ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    exact ofInter_interOfReal_mem_realInterClosure θ J₀ J₁ hJ x

@[simp]
theorem coe_interToRealInterClosure (x : C.inter) :
    (interToRealInterClosure θ J₀ J₁ hJ x : D.ComplexMethodSpace θ) =
      ofInter θ (interOfReal J₀ J₁ hJ x) := by
  rw [interToRealInterClosure, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']

/-- The image of `X₀ ∩ X₁` is dense in the real interpolation space. -/
theorem denseRange_interToRealInterClosure : DenseRange (interToRealInterClosure θ J₀ J₁ hJ) := by
  refine Topology.IsInducing.subtypeVal.dense_iff.2 fun u ↦ ?_
  simp only [← range_comp, Function.comp_def, coe_interToRealInterClosure]
  exact (coe_realInterClosure θ J₀ J₁ hJ).subset u.property

variable {θ J₀ J₁}

/-- **The interpolation inequality** on the real intersection:
`‖x‖_θ ≤ ‖J₀ x‖_{Y₀} ^ (1 - θ) ‖J₁ x‖_{Y₁} ^ θ` for `x ∈ X₀ ∩ X₁`. For `θ` outside `[0, 1]`
the left-hand side is zero. -/
theorem norm_interToRealInterClosure_le_rpow_mul_rpow (x : C.inter) :
    ‖interToRealInterClosure θ J₀ J₁ hJ x‖ ≤
      ‖J₀ (C.interFst x)‖ ^ (1 - θ) * ‖J₁ (C.interSnd x)‖ ^ θ := by
  rw [← Submodule.norm_coe, coe_interToRealInterClosure, ← interFst_interOfReal J₀ J₁ hJ,
    ← interSnd_interOfReal J₀ J₁ hJ]
  exact norm_ofInter_le_rpow_mul_rpow θ _

end RealInterClosure

/-! ### Functoriality -/

section Map

variable {X₀' X₁' V' : Type*} [NormedAddCommGroup X₀'] [NormedSpace ℝ X₀']
  [NormedAddCommGroup X₁'] [NormedSpace ℝ X₁'] [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V']
  {C' : CompatibleCouple ℝ X₀' X₁' V'}
  {Y₀' Y₁' W' : Type*} [NormedAddCommGroup Y₀'] [NormedSpace ℂ Y₀'] [NormedAddCommGroup Y₁']
  [NormedSpace ℂ Y₁'] [AddCommGroup W'] [Module ℂ W'] [TopologicalSpace W'] [ContinuousAdd W']
  [T1Space W'] {D' : CompatibleCouple ℂ Y₀' Y₁' W'} {θ : ℝ}
  {J₀ : X₀ →L[ℝ] Y₀} {J₁ : X₁ →L[ℝ] Y₁}
  {hJ : ∀ x : C.inter, D.embed₀ (J₀ (C.interFst x)) = D.embed₁ (J₁ (C.interSnd x))}
  {J₀' : X₀' →L[ℝ] Y₀'} {J₁' : X₁' →L[ℝ] Y₁'}
  {hJ' : ∀ x : C'.inter, D'.embed₀ (J₀' (C'.interFst x)) = D'.embed₁ (J₁' (C'.interSnd x))}
  (S₀ : Y₀ →L[ℂ] Y₀') (S₁ : Y₁ →L[ℂ] Y₁')
  (hS : ∀ y : D.inter, D'.fstToSum (S₀ (D.interFst y)) = D'.sndToSum (S₁ (D.interSnd y)))
  (T₀ : X₀ →L[ℝ] X₀') (T₁ : X₁ →L[ℝ] X₁')
  (hT : ∀ x : C.inter, C'.embed₀ (T₀ (C.interFst x)) = C'.embed₁ (T₁ (C.interSnd x)))
  (hST₀ : ∀ x : C.inter, S₀ (J₀ (C.interFst x)) = J₀' (T₀ (C.interFst x)))

include hT hST₀ in
/-- **Functoriality for real operators.** Let `S₀ : Y₀ → Y₀'`, `S₁ : Y₁ → Y₁'` be complex maps
of the complexified endpoints that agree on the intersection, and let `T₀ : X₀ → X₀'`,
`T₁ : X₁ → X₁'` be real maps that agree on the intersection, with `S₀ ∘ J₀ = J₀' ∘ T₀` on
`X₀ ∩ X₁`. The induced map `[Y₀, Y₁]_θ → [Y₀', Y₁']_θ` sends the real interpolation space into the
real interpolation space. (On `X₀ ∩ X₁` the identity `S₁ ∘ J₁ = J₁' ∘ T₁` then holds automatically,
since an element of an intersection is determined by its first coordinate.) -/
theorem map_mem_realInterClosure {u : D.ComplexMethodSpace θ}
    (hu : u ∈ realInterClosure θ J₀ J₁ hJ) :
    map θ S₀ S₁ hS u ∈ realInterClosure θ J₀' J₁' hJ' := by
  let f : D.ComplexMethodSpace θ →L[ℝ] D'.ComplexMethodSpace θ :=
    (map θ S₀ S₁ hS).restrictScalars ℝ
  -- `f` maps the generating range into the target generating range, hence closures to closures
  have hgen : (LinearMap.range (((ofInter θ).restrictScalars ℝ).comp (interOfReal J₀ J₁ hJ) :
      C.inter →ₗ[ℝ] D.ComplexMethodSpace θ)).map (f : _ →ₗ[ℝ] _) ≤
      LinearMap.range (((ofInter θ).restrictScalars ℝ).comp (interOfReal J₀' J₁' hJ') :
        C'.inter →ₗ[ℝ] D'.ComplexMethodSpace θ) := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    let x' : C'.inter := ⟨(T₀ (C.interFst x), T₁ (C.interSnd x)), C'.mem_inter_iff.2 (hT x)⟩
    refine ⟨x', ?_⟩
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', f]
    refine (map_ofInter S₀ S₁ hS ?_).symm
    rw [interFst_interOfReal, interFst_interOfReal, hST₀, interFst_apply]
  exact ((Submodule.topologicalClosure_map f _).trans
    (Submodule.topologicalClosure_mono hgen)) (Submodule.mem_map_of_mem hu)

variable (θ hJ hJ') in
/-- The real map of real interpolation spaces induced by complex endpoint maps `S₀`, `S₁` that
restrict on `X₀ ∩ X₁` to real maps `T₀`, `T₁`: the restriction of
`TauCeti.CompatibleCouple.ComplexMethodSpace.map`. Its norm is at most
`‖S₀‖ ^ (1 - θ) ‖S₁‖ ^ θ` (`norm_realInterClosureMap_le`). -/
def realInterClosureMap :
    realInterClosure θ J₀ J₁ hJ →L[ℝ] realInterClosure θ J₀' J₁' hJ' :=
  ((map θ S₀ S₁ hS).restrictScalars ℝ).restrict fun _ hu ↦ by
    rw [ContinuousLinearMap.coe_restrictScalars']
    exact map_mem_realInterClosure S₀ S₁ hS T₀ T₁ hT hST₀ hu

@[simp]
theorem coe_realInterClosureMap (u : realInterClosure θ J₀ J₁ hJ) :
    (realInterClosureMap θ hJ hJ' S₀ S₁ hS T₀ T₁ hT hST₀ u : D'.ComplexMethodSpace θ) =
      map θ S₀ S₁ hS u := by
  rw [realInterClosureMap, ContinuousLinearMap.coe_restrict_apply,
    ContinuousLinearMap.coe_restrictScalars']

/-- `realInterClosureMap` sends the image of `x ∈ X₀ ∩ X₁` under the canonical map
`interToRealInterClosure` to the image of any `x'` with first coordinate `T₀ x`. -/
theorem realInterClosureMap_interToRealInterClosure {x : C.inter}
    {x' : C'.inter} (hx : C'.interFst x' = T₀ (C.interFst x)) :
    realInterClosureMap θ hJ hJ' S₀ S₁ hS T₀ T₁ hT hST₀ (interToRealInterClosure θ J₀ J₁ hJ x) =
      interToRealInterClosure θ J₀' J₁' hJ' x' := by
  refine Subtype.ext ?_
  rw [coe_realInterClosureMap, coe_interToRealInterClosure, coe_interToRealInterClosure]
  refine map_ofInter S₀ S₁ hS ?_
  rw [interFst_interOfReal, interFst_interOfReal, hx, hST₀]

/-- The map of real interpolation spaces induced by `S₀`, `S₁` has norm at most
`‖S₀‖ ^ (1 - θ) ‖S₁‖ ^ θ`. -/
theorem norm_realInterClosureMap_le (u : realInterClosure θ J₀ J₁ hJ) :
    ‖realInterClosureMap θ hJ hJ' S₀ S₁ hS T₀ T₁ hT hST₀ u‖ ≤ ‖S₀‖ ^ (1 - θ) * ‖S₁‖ ^ θ * ‖u‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, coe_realInterClosureMap]
  exact (map θ S₀ S₁ hS).le_of_opNorm_le (opNorm_map_le_opNorm S₀ S₁ hS) u.val

/-- The operator norm form of `norm_realInterClosureMap_le`. -/
theorem opNorm_realInterClosureMap_le :
    ‖realInterClosureMap θ hJ hJ' S₀ S₁ hS T₀ T₁ hT hST₀‖ ≤ ‖S₀‖ ^ (1 - θ) * ‖S₁‖ ^ θ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_realInterClosureMap_le S₀ S₁ hS T₀ T₁ hT hST₀)

end Map

/-! ### Independence of the complexification -/

section Equiv

variable {Y₀' Y₁' W' : Type*} [NormedAddCommGroup Y₀'] [NormedSpace ℂ Y₀'] [NormedAddCommGroup Y₁']
  [NormedSpace ℂ Y₁'] [AddCommGroup W'] [Module ℂ W'] [TopologicalSpace W'] [ContinuousAdd W']
  [T1Space W'] {D' : CompatibleCouple ℂ Y₀' Y₁' W'} {θ : ℝ}
  {J₀ : X₀ →L[ℝ] Y₀} {J₁ : X₁ →L[ℝ] Y₁}
  {hJ : ∀ x : C.inter, D.embed₀ (J₀ (C.interFst x)) = D.embed₁ (J₁ (C.interSnd x))}
  {J₀' : X₀ →L[ℝ] Y₀'} {J₁' : X₁ →L[ℝ] Y₁'}
  {hJ' : ∀ x : C.inter, D'.embed₀ (J₀' (C.interFst x)) = D'.embed₁ (J₁' (C.interSnd x))}
  {e₀ : Y₀ ≃L[ℂ] Y₀'} {e₁ : Y₁ ≃L[ℂ] Y₁'}
  {h : ∀ x : D.inter, D'.fstToSum (e₀ (D.interFst x)) = D'.sndToSum (e₁ (D.interSnd x))}
  {hsymm : ∀ y : D'.inter,
    D.fstToSum (e₀.symm (D'.interFst y)) = D.sndToSum (e₁.symm (D'.interSnd y))}

/-- The endpoint isomorphisms `e₀`, `e₁` carry the real interpolation space for `J₀`, `J₁` into
the one for `J₀'`, `J₁'`, when `e₀ ∘ J₀ = J₀'` on `X₀ ∩ X₁`. -/
theorem mapEquiv_mem_realInterClosure
    (he₀ : ∀ x : C.inter, e₀ (J₀ (C.interFst x)) = J₀' (C.interFst x))
    {u : D.ComplexMethodSpace θ} (hu : u ∈ realInterClosure θ J₀ J₁ hJ) :
    mapEquiv θ e₀ e₁ h hsymm u ∈ realInterClosure θ J₀' J₁' hJ' := by
  rw [mapEquiv_apply]
  exact map_mem_realInterClosure (e₀ : Y₀ →L[ℂ] Y₀') (e₁ : Y₁ →L[ℂ] Y₁') h
    (ContinuousLinearMap.id ℝ X₀) (ContinuousLinearMap.id ℝ X₁) C.embed₀_interFst he₀ hu

/-- The inverse of the isomorphism induced by `e₀`, `e₁` carries the real interpolation space for
`J₀'`, `J₁'` into the one for `J₀`, `J₁`, when `e₀ ∘ J₀ = J₀'` on `X₀ ∩ X₁`. -/
theorem mapEquiv_symm_mem_realInterClosure
    (he₀ : ∀ x : C.inter, e₀ (J₀ (C.interFst x)) = J₀' (C.interFst x))
    {u : D'.ComplexMethodSpace θ} (hu : u ∈ realInterClosure θ J₀' J₁' hJ') :
    (mapEquiv θ e₀ e₁ h hsymm).symm u ∈ realInterClosure θ J₀ J₁ hJ := by
  rw [mapEquiv_symm_apply]
  exact map_mem_realInterClosure (e₀.symm : Y₀' →L[ℂ] Y₀) (e₁.symm : Y₁' →L[ℂ] Y₁) hsymm
    (ContinuousLinearMap.id ℝ X₀) (ContinuousLinearMap.id ℝ X₁) C.embed₀_interFst
    (fun x ↦ by rw [← he₀, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearMap.id_apply]) hu

variable (θ hJ hJ' e₀ e₁ h hsymm) in
/-- **Independence of the complexification.** Let `(Y₀, Y₁)` and `(Y₀', Y₁')` be two complex
couples with real maps `J₀`, `J₁` and `J₀'`, `J₁'` from the same real couple, related by endpoint
isomorphisms `e₀`, `e₁` such that `e₀ ∘ J₀ = J₀'` on `X₀ ∩ X₁`, `e₀`, `e₁` carry `Y₀ ∩ Y₁` into
`Y₀' ∩ Y₁'` (`h`), and `e₀⁻¹`, `e₁⁻¹` carry `Y₀' ∩ Y₁'` into `Y₀ ∩ Y₁` (`hsymm`). Then the real
interpolation spaces are isomorphic, by the restriction of `ComplexMethodSpace.mapEquiv`. Its norm
is bounded by `norm_realInterClosureEquiv_le`, and that of its inverse by
`norm_realInterClosureEquiv_symm_le`. -/
def realInterClosureEquiv (he₀ : ∀ x : C.inter, e₀ (J₀ (C.interFst x)) = J₀' (C.interFst x)) :
    realInterClosure θ J₀ J₁ hJ ≃L[ℝ] realInterClosure θ J₀' J₁' hJ' :=
  ContinuousLinearEquiv.ofSubmodules (.ofContinuousLinearMap
      ((mapEquiv θ e₀ e₁ h hsymm :
        D.ComplexMethodSpace θ →L[ℂ] D'.ComplexMethodSpace θ).restrictScalars ℝ)
      (((mapEquiv θ e₀ e₁ h hsymm).symm :
        D'.ComplexMethodSpace θ →L[ℂ] D.ComplexMethodSpace θ).restrictScalars ℝ)
      (ContinuousLinearMap.ext fun u ↦ (mapEquiv θ e₀ e₁ h hsymm).apply_symm_apply u)
      (ContinuousLinearMap.ext fun u ↦ (mapEquiv θ e₀ e₁ h hsymm).symm_apply_apply u))
    (realInterClosure θ J₀ J₁ hJ) (realInterClosure θ J₀' J₁' hJ') <| le_antisymm
      (Submodule.map_le_iff_le_comap.2 fun _ hu ↦ mapEquiv_mem_realInterClosure he₀ hu)
      fun u hu ↦ ⟨_, mapEquiv_symm_mem_realInterClosure he₀ hu,
        (mapEquiv θ e₀ e₁ h hsymm).apply_symm_apply u⟩

variable {he₀ : ∀ x : C.inter, e₀ (J₀ (C.interFst x)) = J₀' (C.interFst x)}

@[simp]
theorem coe_realInterClosureEquiv (u : realInterClosure θ J₀ J₁ hJ) :
    (realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀ u : D'.ComplexMethodSpace θ) =
      mapEquiv θ e₀ e₁ h hsymm u := by
  rw [realInterClosureEquiv, ContinuousLinearEquiv.ofSubmodules_apply,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe]

@[simp]
theorem coe_realInterClosureEquiv_symm (u : realInterClosure θ J₀' J₁' hJ') :
    ((realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀).symm u : D.ComplexMethodSpace θ) =
      (mapEquiv θ e₀ e₁ h hsymm).symm u := by
  rw [realInterClosureEquiv, ContinuousLinearEquiv.ofSubmodules_symm_apply,
    ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe]

/-- The isomorphism of real interpolation spaces is the map induced by `e₀`, `e₁`. -/
theorem realInterClosureEquiv_apply (u : realInterClosure θ J₀ J₁ hJ) :
    realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀ u =
      realInterClosureMap θ hJ hJ' (e₀ : Y₀ →L[ℂ] Y₀') (e₁ : Y₁ →L[ℂ] Y₁') h
        (ContinuousLinearMap.id ℝ X₀) (ContinuousLinearMap.id ℝ X₁) C.embed₀_interFst he₀ u :=
  Subtype.ext <| by
    rw [coe_realInterClosureEquiv, mapEquiv_apply]
    exact (coe_realInterClosureMap _ _ _ _ _ _ _ _).symm

/-- The inverse of the isomorphism of real interpolation spaces is the map induced by `e₀⁻¹`,
`e₁⁻¹`. -/
theorem realInterClosureEquiv_symm_apply (u : realInterClosure θ J₀' J₁' hJ') :
    (realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀).symm u =
      realInterClosureMap θ hJ' hJ (e₀.symm : Y₀' →L[ℂ] Y₀) (e₁.symm : Y₁' →L[ℂ] Y₁) hsymm
        (ContinuousLinearMap.id ℝ X₀) (ContinuousLinearMap.id ℝ X₁) C.embed₀_interFst
        (fun x ↦ by rw [← he₀, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply]) u :=
  Subtype.ext <| by
    rw [coe_realInterClosureEquiv_symm, mapEquiv_symm_apply]
    exact (coe_realInterClosureMap _ _ _ _ _ _ _ _).symm

/-- The isomorphism of real interpolation spaces sends the image of `x ∈ X₀ ∩ X₁` under the
canonical map `interToRealInterClosure` for `J₀`, `J₁` to its image under the one for `J₀'`,
`J₁'`. -/
@[simp]
theorem realInterClosureEquiv_interToRealInterClosure (x : C.inter) :
    realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀ (interToRealInterClosure θ J₀ J₁ hJ x) =
      interToRealInterClosure θ J₀' J₁' hJ' x := by
  rw [realInterClosureEquiv_apply]
  exact realInterClosureMap_interToRealInterClosure _ _ _ _ _ _ _ rfl

/-- The inverse isomorphism of real interpolation spaces sends the image of `x ∈ X₀ ∩ X₁` under
the canonical map `interToRealInterClosure` for `J₀'`, `J₁'` to its image under the one for `J₀`,
`J₁`. -/
@[simp]
theorem realInterClosureEquiv_symm_interToRealInterClosure (x : C.inter) :
    (realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀).symm
        (interToRealInterClosure θ J₀' J₁' hJ' x) =
      interToRealInterClosure θ J₀ J₁ hJ x := by
  rw [ContinuousLinearEquiv.symm_apply_eq, realInterClosureEquiv_interToRealInterClosure]

/-- The isomorphism of real interpolation spaces induced by endpoint isomorphisms `e₀`, `e₁` has
norm at most `‖e₀‖ ^ (1 - θ) ‖e₁‖ ^ θ`. -/
theorem norm_realInterClosureEquiv_le (u : realInterClosure θ J₀ J₁ hJ) :
    ‖realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀ u‖ ≤
      ‖(e₀ : Y₀ →L[ℂ] Y₀')‖ ^ (1 - θ) * ‖(e₁ : Y₁ →L[ℂ] Y₁')‖ ^ θ * ‖u‖ := by
  rw [realInterClosureEquiv_apply]
  exact norm_realInterClosureMap_le _ _ _ _ _ _ _ u

/-- The inverse of the isomorphism of real interpolation spaces induced by `e₀`, `e₁` has norm at
most `‖e₀⁻¹‖ ^ (1 - θ) ‖e₁⁻¹‖ ^ θ`. -/
theorem norm_realInterClosureEquiv_symm_le
    (u : realInterClosure θ J₀' J₁' hJ') :
    ‖(realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀).symm u‖ ≤
      ‖(e₀.symm : Y₀' →L[ℂ] Y₀)‖ ^ (1 - θ) * ‖(e₁.symm : Y₁' →L[ℂ] Y₁)‖ ^ θ * ‖u‖ := by
  rw [realInterClosureEquiv_symm_apply]
  exact norm_realInterClosureMap_le _ _ _ _ _ _ _ u

end Equiv

end ComplexMethodSpace

/-! ### The Taylor complexification -/

section Complexify

open ComplexMethodSpace

variable [ContinuousAdd V] [T1Space V] (C)

/-- The complex interpolation space `[X₀, X₁]_θ` of a real couple: the closure of `X₀ ∩ X₁` in
`[X₀_ℂ, X₁_ℂ]_θ` for the Taylor complexification `TauCeti.CompatibleCouple.complexify`, a real
Banach space when `X₀` and `X₁` are. By `ComplexMethodSpace.realInterClosureEquiv`, every other
complexification related to this one by endpoint isomorphisms that fix `X₀ ∩ X₁` and match the
complex intersections gives the same space up to equivalence of norms. -/
abbrev realComplexMethod (θ : ℝ) : Submodule ℝ (C.complexify.ComplexMethodSpace θ) :=
  realInterClosure θ (Complexification.ofRealLI X₀).toContinuousLinearMap
    (Complexification.ofRealLI X₁).toContinuousLinearMap C.complexify_embed₀_ofRealLI_interFst

/-- The canonical map of `X₀ ∩ X₁` into the complex interpolation space of the real couple (an
inclusion for `0 ≤ θ ≤ 1`), with dense range by
`ComplexMethodSpace.denseRange_interToRealInterClosure`. -/
abbrev interToRealComplexMethod (θ : ℝ) : C.inter →L[ℝ] C.realComplexMethod θ :=
  interToRealInterClosure θ _ _ C.complexify_embed₀_ofRealLI_interFst

variable {C}

/-- **The interpolation inequality** on the real intersection:
`‖x‖_θ ≤ ‖x‖_{X₀} ^ (1 - θ) ‖x‖_{X₁} ^ θ` for `x ∈ X₀ ∩ X₁`. For `θ` outside `[0, 1]` the
left-hand side is zero. -/
theorem norm_interToRealComplexMethod_le_rpow_mul_rpow {θ : ℝ} (x : C.inter) :
    ‖C.interToRealComplexMethod θ x‖ ≤ ‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ := by
  simpa using norm_interToRealInterClosure_le_rpow_mul_rpow
    C.complexify_embed₀_ofRealLI_interFst x

variable {X₀' X₁' V' : Type*} [NormedAddCommGroup X₀'] [NormedSpace ℝ X₀']
  [NormedAddCommGroup X₁'] [NormedSpace ℝ X₁'] [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V']
  [ContinuousAdd V'] [T1Space V'] {C' : CompatibleCouple ℝ X₀' X₁' V'}
  (T₀ : X₀ →L[ℝ] X₀') (T₁ : X₁ →L[ℝ] X₁')
  (hT : ∀ x : C.inter, C'.embed₀ (T₀ (C.interFst x)) = C'.embed₁ (T₁ (C.interSnd x)))

/-- Real maps `T₀ : X₀ → X₀'`, `T₁ : X₁ → X₁'` of real couples that agree on the intersection
induce a real map of the complex interpolation spaces: `ComplexMethodSpace.realInterClosureMap`
for their complexifications. -/
abbrev realComplexMethodMap (θ : ℝ) : C.realComplexMethod θ →L[ℝ] C'.realComplexMethod θ :=
  realInterClosureMap θ C.complexify_embed₀_ofRealLI_interFst
    C'.complexify_embed₀_ofRealLI_interFst T₀.complexify T₁.complexify
    (complexify_fstToSum_complexify_interFst T₀ T₁ hT) T₀ T₁ hT fun x ↦ by simp

/-- **Exact interpolation for real couples.** The map of complex interpolation spaces induced by
real maps `T₀`, `T₁` has norm at most `‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ`, with no loss in the passage to
complex scalars. -/
theorem norm_realComplexMethodMap_le {θ : ℝ} (u : C.realComplexMethod θ) :
    ‖realComplexMethodMap T₀ T₁ hT θ u‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ * ‖u‖ := by
  simpa only [ContinuousLinearMap.norm_complexify] using
    norm_realInterClosureMap_le T₀.complexify T₁.complexify
      (complexify_fstToSum_complexify_interFst T₀ T₁ hT) T₀ T₁ hT _ u

/-- The operator norm form of `norm_realComplexMethodMap_le`. -/
theorem opNorm_realComplexMethodMap_le (θ : ℝ) :
    ‖realComplexMethodMap T₀ T₁ hT θ‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ := by
  simpa only [ContinuousLinearMap.norm_complexify] using
    opNorm_realInterClosureMap_le T₀.complexify T₁.complexify
      (complexify_fstToSum_complexify_interFst T₀ T₁ hT) T₀ T₁ hT _

end Complexify

end TauCeti.CompatibleCouple
