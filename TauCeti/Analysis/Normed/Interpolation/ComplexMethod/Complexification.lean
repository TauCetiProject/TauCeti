/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
public import TauCeti.Analysis.Normed.Module.Complexification

/-!
# Complex interpolation of real Banach couples

Calderón's complex method needs complex scalars. For a compatible couple `(X₀, X₁)` of *real*
normed spaces one complexifies the endpoints: choose complex normed spaces `Y₀`, `Y₁` forming a
compatible couple, with real-linear maps `J₀ : X₀ → Y₀`, `J₁ : X₁ → Y₁` that agree on the
intersection, such as the inclusions of `X₀`, `X₁` as real parts. The real interpolation space is
then the closure of the image of `X₀ ∩ X₁` in `[Y₀, Y₁]_θ`, a real Banach space with the inherited
norm (`TauCeti.CompatibleCouple.ComplexMethodSpace.realInterClosure`).

This file shows that the construction is functorial for real operators and does not depend on the
choice of complexification beyond equivalence of norms:

* complex maps `S₀`, `S₁` of the complexified endpoints that restrict to real maps `T₀`, `T₁`
  (`S₀ ∘ J₀ = J₀' ∘ T₀`) send the real interpolation space into the real interpolation space of
  the target (`ComplexMethodSpace.map_mem_realInterClosure`);
* two complexifications related by endpoint isomorphisms `e₀`, `e₁` compatible with the real
  inclusions give isomorphic real interpolation spaces, with the norm of the isomorphism at most
  `‖e₀‖ ^ (1 - θ) ‖e₁‖ ^ θ` and that of its inverse at most `‖e₀⁻¹‖ ^ (1 - θ) ‖e₁⁻¹‖ ^ θ`
  (`ComplexMethodSpace.realInterClosureEquiv`). Equivalent choices of endpoint norms therefore
  give equivalent interpolation norms.

A canonical choice is the complexification `X_ℂ = X ⊕ i X` with its Taylor norm
`‖x + i y‖ = sup_φ ‖cos φ • x - sin φ • y‖`, inside the complexification of the real sum space
`X₀ + X₁` (`TauCeti.CompatibleCouple.complexify`, with real interpolation space
`TauCeti.CompatibleCouple.realComplexMethod`). Complexifying a real operator preserves its norm
for the Taylor norms, so real operators interpolate on these spaces with the exact constant
`‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ` (`TauCeti.CompatibleCouple.norm_realComplexMethodMap_le`), and the
interpolation inequality `‖x‖_θ ≤ ‖x‖_{X₀} ^ (1 - θ) ‖x‖_{X₁} ^ θ` holds on real elements of the
intersection (`TauCeti.CompatibleCouple.norm_ofInter_interOfReal_le_rpow_mul_rpow`).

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

/-! ### Real-linear maps into a complex couple -/

section InterOfReal

variable (J₀ : X₀ →L[ℝ] Y₀) (J₁ : X₁ →L[ℝ] Y₁)
  (hJ : ∀ x : C.inter, D.embed₀ (J₀ (C.interFst x)) = D.embed₁ (J₁ (C.interSnd x)))

/-- Real-linear maps `J₀ : X₀ → Y₀`, `J₁ : X₁ → Y₁` from the endpoints of a real couple to those
of a complex couple, agreeing on the intersection, map `X₀ ∩ X₁` real-linearly into `Y₀ ∩ Y₁`. -/
def interOfReal : C.inter →L[ℝ] D.inter where
  toFun x := ⟨(J₀ (C.interFst x), J₁ (C.interSnd x)), D.mem_inter_iff.2 (hJ x)⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp
  cont := by fun_prop

theorem interFst_interOfReal (x : C.inter) :
    D.interFst (interOfReal J₀ J₁ hJ x) = J₀ (C.interFst x) := by
  rw [interFst_apply]
  -- the first coordinate of the pair defining `interOfReal J₀ J₁ hJ x`
  rfl

theorem interSnd_interOfReal (x : C.inter) :
    D.interSnd (interOfReal J₀ J₁ hJ x) = J₁ (C.interSnd x) := by
  rw [interSnd_apply]
  -- the second coordinate of the pair defining `interOfReal J₀ J₁ hJ x`
  rfl

@[simp]
theorem coe_interOfReal (x : C.inter) :
    (interOfReal J₀ J₁ hJ x : Y₀ × Y₁) = (J₀ (x : X₀ × X₁).1, J₁ (x : X₀ × X₁).2) :=
  Prod.ext (by rw [← interFst_apply, interFst_interOfReal, interFst_apply])
    (by rw [← interSnd_apply, interSnd_interOfReal, interSnd_apply])

end InterOfReal

namespace ComplexMethodSpace

variable [ContinuousAdd W] [T1Space W]

/-! ### The real interpolation space -/

section RealInterClosure

variable (θ : ℝ) (J₀ : X₀ →L[ℝ] Y₀) (J₁ : X₁ →L[ℝ] Y₁)
  (hJ : ∀ x : C.inter, D.embed₀ (J₀ (C.interFst x)) = D.embed₁ (J₁ (C.interSnd x)))

/-- The complex interpolation space of a real couple `(X₀, X₁)`, computed in a complexification:
the closure in `[Y₀, Y₁]_θ` of the image of `X₀ ∩ X₁` under `J₀`, `J₁`, a real subspace with the
inherited norm. -/
def realInterClosure : Submodule ℝ (D.ComplexMethodSpace θ) :=
  (LinearMap.range (((ofInter θ).restrictScalars ℝ).comp (interOfReal J₀ J₁ hJ) :
    C.inter →ₗ[ℝ] D.ComplexMethodSpace θ)).topologicalClosure

theorem coe_realInterClosure :
    (realInterClosure θ J₀ J₁ hJ : Set (D.ComplexMethodSpace θ)) =
      closure (range fun x : C.inter ↦ ofInter θ (interOfReal J₀ J₁ hJ x)) :=
  (rfl)

theorem ofInter_interOfReal_mem_realInterClosure (x : C.inter) :
    ofInter θ (interOfReal J₀ J₁ hJ x) ∈ realInterClosure θ J₀ J₁ hJ :=
  Submodule.le_topologicalClosure _ ⟨x, rfl⟩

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

/-- The image of `X₀ ∩ X₁` is dense in the real interpolation space. -/
theorem denseRange_ofInter_interOfReal :
    DenseRange fun x : C.inter ↦ (⟨ofInter θ (interOfReal J₀ J₁ hJ x),
      ofInter_interOfReal_mem_realInterClosure θ J₀ J₁ hJ x⟩ : realInterClosure θ J₀ J₁ hJ) := by
  refine Topology.IsInducing.subtypeVal.dense_iff.2 fun u ↦ ?_
  rw [← range_comp]
  exact (coe_realInterClosure θ J₀ J₁ hJ).subset u.property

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

/-- **Functoriality for real operators.** Let `S₀ : Y₀ → Y₀'`, `S₁ : Y₁ → Y₁'` be complex maps
of the complexified endpoints that agree on the intersection, and let `T₀ : X₀ → X₀'`,
`T₁ : X₁ → X₁'` be real maps that agree on the intersection, with `S₀ ∘ J₀ = J₀' ∘ T₀`. The induced
map `[Y₀, Y₁]_θ → [Y₀', Y₁']_θ` sends the real interpolation space into the real interpolation
space. (On `X₀ ∩ X₁` the identity `S₁ ∘ J₁ = J₁' ∘ T₁` then holds automatically, since an element
of an intersection is determined by its first coordinate.) -/
theorem map_mem_realInterClosure (S₀ : Y₀ →L[ℂ] Y₀') (S₁ : Y₁ →L[ℂ] Y₁')
    (hS : ∀ y : D.inter, D'.fstToSum (S₀ (D.interFst y)) = D'.sndToSum (S₁ (D.interSnd y)))
    (T₀ : X₀ →L[ℝ] X₀') (T₁ : X₁ →L[ℝ] X₁')
    (hT : ∀ x : C.inter, C'.embed₀ (T₀ (C.interFst x)) = C'.embed₁ (T₁ (C.interSnd x)))
    (hST₀ : ∀ x, S₀ (J₀ x) = J₀' (T₀ x)) {u : D.ComplexMethodSpace θ}
    (hu : u ∈ realInterClosure θ J₀ J₁ hJ) :
    map θ S₀ S₁ hS u ∈ realInterClosure θ J₀' J₁' hJ' := by
  by_cases hθ : θ ∉ Icc 0 1
  · rw [eq_zero_of_notMem hθ (map θ S₀ S₁ hS u)]
    exact zero_mem _
  rw [not_not] at hθ
  let f : D.ComplexMethodSpace θ →L[ℝ] D'.ComplexMethodSpace θ :=
    (map θ S₀ S₁ hS).restrictScalars ℝ
  have hle : realInterClosure θ J₀ J₁ hJ ≤ (realInterClosure θ J₀' J₁' hJ').comap f.toLinearMap :=
    (realInterClosure_le_iff θ J₀ J₁ hJ
      ((isClosed_realInterClosure θ J₀' J₁' hJ').preimage f.continuous)).2 fun x ↦ by
      let x' : C'.inter :=
        ⟨(T₀ (C.interFst x), T₁ (C.interSnd x)), C'.mem_inter_iff.2 (hT x)⟩
      have h := map_ofInter S₀ S₁ hS hθ (x := interOfReal J₀ J₁ hJ x)
        (y := interOfReal J₀' J₁' hJ' x')
        (by rw [interFst_interOfReal, interFst_interOfReal, hST₀, interFst_apply])
      simp only [Submodule.mem_comap, ContinuousLinearMap.coe_coe, f,
        ContinuousLinearMap.coe_restrictScalars', h]
      exact ofInter_interOfReal_mem_realInterClosure θ J₀' J₁' hJ' x'
  exact hle hu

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
the one for `J₀' = e₀ ∘ J₀`, `J₁'`. -/
theorem mapEquiv_mem_realInterClosure (he₀ : ∀ x, e₀ (J₀ x) = J₀' x)
    {u : D.ComplexMethodSpace θ} (hu : u ∈ realInterClosure θ J₀ J₁ hJ) :
    mapEquiv θ e₀ e₁ h hsymm u ∈ realInterClosure θ J₀' J₁' hJ' := by
  rw [mapEquiv_apply]
  exact map_mem_realInterClosure (e₀ : Y₀ →L[ℂ] Y₀') (e₁ : Y₁ →L[ℂ] Y₁') h
    (ContinuousLinearMap.id ℝ X₀) (ContinuousLinearMap.id ℝ X₁) C.embed₀_interFst he₀ hu

/-- The inverse of the isomorphism induced by `e₀`, `e₁` carries the real interpolation space for
`J₀' = e₀ ∘ J₀`, `J₁'` into the one for `J₀`, `J₁`. -/
theorem mapEquiv_symm_mem_realInterClosure (he₀ : ∀ x, e₀ (J₀ x) = J₀' x)
    {u : D'.ComplexMethodSpace θ} (hu : u ∈ realInterClosure θ J₀' J₁' hJ') :
    (mapEquiv θ e₀ e₁ h hsymm).symm u ∈ realInterClosure θ J₀ J₁ hJ := by
  rw [mapEquiv_symm_apply]
  exact map_mem_realInterClosure (e₀.symm : Y₀' →L[ℂ] Y₀) (e₁.symm : Y₁' →L[ℂ] Y₁) hsymm
    (ContinuousLinearMap.id ℝ X₀) (ContinuousLinearMap.id ℝ X₁) C.embed₀_interFst
    (fun x ↦ by rw [← he₀, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearMap.id_apply]) hu

variable (θ hJ hJ' e₀ e₁ h hsymm) in
/-- **Independence of the complexification.** Two complexifications `(Y₀, Y₁)` and `(Y₀', Y₁')`
of the same real couple, related by endpoint isomorphisms `e₀`, `e₁` that agree on the
intersections and carry `J₀` to `J₀'`, give isomorphic real interpolation spaces. The
isomorphism is the restriction of `ComplexMethodSpace.mapEquiv`; its norm is bounded by
`norm_realInterClosureEquiv_le`, and that of its inverse by
`norm_realInterClosureEquiv_symm_le`. -/
def realInterClosureEquiv (he₀ : ∀ x, e₀ (J₀ x) = J₀' x) :
    realInterClosure θ J₀ J₁ hJ ≃L[ℝ] realInterClosure θ J₀' J₁' hJ' :=
  .ofContinuousLinearMap
    ((ContinuousLinearMap.restrictScalars ℝ
      (mapEquiv θ e₀ e₁ h hsymm : D.ComplexMethodSpace θ →L[ℂ] D'.ComplexMethodSpace θ) ∘L
        (realInterClosure θ J₀ J₁ hJ).subtypeL).codRestrict _
          fun u ↦ mapEquiv_mem_realInterClosure he₀ u.property)
    ((ContinuousLinearMap.restrictScalars ℝ
      ((mapEquiv θ e₀ e₁ h hsymm).symm : D'.ComplexMethodSpace θ →L[ℂ] D.ComplexMethodSpace θ) ∘L
        (realInterClosure θ J₀' J₁' hJ').subtypeL).codRestrict _
          fun u ↦ mapEquiv_symm_mem_realInterClosure he₀ u.property)
    (ContinuousLinearMap.ext fun u ↦
      Subtype.ext ((mapEquiv θ e₀ e₁ h hsymm).apply_symm_apply u.val))
    (ContinuousLinearMap.ext fun u ↦
      Subtype.ext ((mapEquiv θ e₀ e₁ h hsymm).symm_apply_apply u.val))

variable {he₀ : ∀ x, e₀ (J₀ x) = J₀' x}

@[simp]
theorem coe_realInterClosureEquiv (u : realInterClosure θ J₀ J₁ hJ) :
    (realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀ u : D'.ComplexMethodSpace θ) =
      mapEquiv θ e₀ e₁ h hsymm u := by
  rw [realInterClosureEquiv, ContinuousLinearEquiv.coe_ofContinuousLinearMap]
  -- the restriction of `mapEquiv` evaluated at `u`
  rfl

@[simp]
theorem coe_realInterClosureEquiv_symm (u : realInterClosure θ J₀' J₁' hJ') :
    ((realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀).symm u : D.ComplexMethodSpace θ) =
      (mapEquiv θ e₀ e₁ h hsymm).symm u := by
  rw [realInterClosureEquiv, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap]
  -- the restriction of the inverse of `mapEquiv` evaluated at `u`
  rfl

/-- The isomorphism of real interpolation spaces induced by endpoint isomorphisms `e₀`, `e₁` has
norm at most `‖e₀‖ ^ (1 - θ) ‖e₁‖ ^ θ`. -/
theorem norm_realInterClosureEquiv_le (hθ : θ ∈ Icc 0 1) (u : realInterClosure θ J₀ J₁ hJ) :
    ‖realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀ u‖ ≤
      ‖(e₀ : Y₀ →L[ℂ] Y₀')‖ ^ (1 - θ) * ‖(e₁ : Y₁ →L[ℂ] Y₁')‖ ^ θ * ‖u‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, coe_realInterClosureEquiv, mapEquiv_apply]
  exact (map θ _ _ h).le_of_opNorm_le (opNorm_map_le_opNorm _ _ h hθ) u.val

/-- The inverse of the isomorphism of real interpolation spaces induced by `e₀`, `e₁` has norm at
most `‖e₀⁻¹‖ ^ (1 - θ) ‖e₁⁻¹‖ ^ θ`. -/
theorem norm_realInterClosureEquiv_symm_le (hθ : θ ∈ Icc 0 1)
    (u : realInterClosure θ J₀' J₁' hJ') :
    ‖(realInterClosureEquiv θ hJ hJ' e₀ e₁ h hsymm he₀).symm u‖ ≤
      ‖(e₀.symm : Y₀' →L[ℂ] Y₀)‖ ^ (1 - θ) * ‖(e₁.symm : Y₁' →L[ℂ] Y₁)‖ ^ θ * ‖u‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, coe_realInterClosureEquiv_symm,
    mapEquiv_symm_apply]
  exact (map θ _ _ hsymm).le_of_opNorm_le (opNorm_map_le_opNorm _ _ hsymm hθ) u.val

end Equiv

end ComplexMethodSpace

/-! ### The Taylor complexification -/

section Complexify

open ComplexMethodSpace

variable [ContinuousAdd V] (C)

/-- The complexification of a real couple `(X₀, X₁)`: the couple of complexifications
`X₀_ℂ = X₀ ⊕ i X₀` and `X₁_ℂ`, with their Taylor norms, in the complexification of the sum space
`X₀ + X₁`. -/
def complexify : CompatibleCouple ℂ (Complexification X₀) (Complexification X₁)
    (Complexification C.SumSpace) where
  embed₀ := C.fstToSum.complexify
  embed₁ := C.sndToSum.complexify
  embed₀_injective := by
    rw [← ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_complexify,
      LinearMap.injective_complexify_iff]
    exact C.fstToSum_injective
  embed₁_injective := by
    rw [← ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_complexify,
      LinearMap.injective_complexify_iff]
    exact C.sndToSum_injective

@[simp]
theorem complexify_embed₀ : C.complexify.embed₀ = C.fstToSum.complexify :=
  (rfl)

@[simp]
theorem complexify_embed₁ : C.complexify.embed₁ = C.sndToSum.complexify :=
  (rfl)

variable {C} in
/-- A pair of elements of `X₀_ℂ` and `X₁_ℂ` lies in the intersection of the complexified couple
exactly when the pairs of their real parts and of their imaginary parts lie in `X₀ ∩ X₁`. -/
theorem mem_complexify_inter_iff {z : Complexification X₀ × Complexification X₁} :
    z ∈ C.complexify.inter ↔ (z.1.re, z.2.re) ∈ C.inter ∧ (z.1.im, z.2.im) ∈ C.inter := by
  simp only [mem_inter_iff, complexify_embed₀, complexify_embed₁, Complexification.ext_iff,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
    fstToSum_eq_sndToSum_iff]

/-- The real embeddings `X₀ → X₀_ℂ` and `X₁ → X₁_ℂ` agree on `X₀ ∩ X₁`. -/
theorem complexify_embed₀_ofRealLI_interFst (x : C.inter) :
    C.complexify.embed₀ ((Complexification.ofRealLI X₀).toContinuousLinearMap (C.interFst x)) =
      C.complexify.embed₁
        ((Complexification.ofRealLI X₁).toContinuousLinearMap (C.interSnd x)) := by
  simpa using congrArg Complexification.ofReal (C.fstToSum_interFst x)

variable [T1Space V]

/-- The complex interpolation space `[X₀, X₁]_θ` of a real couple: the closure of `X₀ ∩ X₁` in
`[X₀_ℂ, X₁_ℂ]_θ` for the Taylor complexification `TauCeti.CompatibleCouple.complexify`, a real
Banach space when `X₀` and `X₁` are. By `ComplexMethodSpace.realInterClosureEquiv`, every
complexification of the endpoints with equivalent norms gives the same space up to equivalence of
norms. -/
abbrev realComplexMethod (θ : ℝ) : Submodule ℝ (C.complexify.ComplexMethodSpace θ) :=
  realInterClosure θ (Complexification.ofRealLI X₀).toContinuousLinearMap
    (Complexification.ofRealLI X₁).toContinuousLinearMap C.complexify_embed₀_ofRealLI_interFst

variable {C}

/-- **The interpolation inequality** on the real intersection:
`‖x‖_θ ≤ ‖x‖_{X₀} ^ (1 - θ) ‖x‖_{X₁} ^ θ` for `x ∈ X₀ ∩ X₁` and `0 ≤ θ ≤ 1`. -/
theorem norm_ofInter_interOfReal_le_rpow_mul_rpow {θ : ℝ} (hθ : θ ∈ Icc 0 1) (x : C.inter) :
    ‖ofInter θ (interOfReal (D := C.complexify) (Complexification.ofRealLI X₀).toContinuousLinearMap
      (Complexification.ofRealLI X₁).toContinuousLinearMap C.complexify_embed₀_ofRealLI_interFst
        x)‖ ≤ ‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ := by
  have h := norm_ofInter_le_rpow_mul_rpow hθ
    (interOfReal _ _ C.complexify_embed₀_ofRealLI_interFst x)
  rwa [interFst_interOfReal, interSnd_interOfReal, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.norm_map, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.norm_map] at h

variable {X₀' X₁' V' : Type*} [NormedAddCommGroup X₀'] [NormedSpace ℝ X₀']
  [NormedAddCommGroup X₁'] [NormedSpace ℝ X₁'] [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V']
  [ContinuousAdd V'] [T1Space V'] {C' : CompatibleCouple ℝ X₀' X₁' V'}
  (T₀ : X₀ →L[ℝ] X₀') (T₁ : X₁ →L[ℝ] X₁')
  (hT : ∀ x : C.inter, C'.embed₀ (T₀ (C.interFst x)) = C'.embed₁ (T₁ (C.interSnd x)))

omit [T1Space V] [T1Space V'] in
include hT in
/-- Complexified real maps that agree on `X₀ ∩ X₁` agree on the intersection of the complexified
couple. -/
theorem complexify_fstToSum_complexify_interFst (y : C.complexify.inter) :
    C'.complexify.fstToSum (T₀.complexify (C.complexify.interFst y)) =
      C'.complexify.sndToSum (T₁.complexify (C.complexify.interSnd y)) := by
  obtain ⟨hre, him⟩ := mem_complexify_inter_iff.1 y.property
  rw [fstToSum_eq_sndToSum_iff]
  ext
  · simpa [fstToSum_eq_sndToSum_iff] using hT ⟨_, hre⟩
  · simpa [fstToSum_eq_sndToSum_iff] using hT ⟨_, him⟩

/-- Real maps `T₀ : X₀ → X₀'`, `T₁ : X₁ → X₁'` of real couples that agree on the intersection
induce a real map of the complex interpolation spaces, the restriction of the map induced by their
complexifications. -/
def realComplexMethodMap (θ : ℝ) : C.realComplexMethod θ →L[ℝ] C'.realComplexMethod θ :=
  ((map θ T₀.complexify T₁.complexify
      (complexify_fstToSum_complexify_interFst T₀ T₁ hT)).restrictScalars ℝ ∘L
    (C.realComplexMethod θ).subtypeL).codRestrict _ fun u ↦
      map_mem_realInterClosure T₀.complexify T₁.complexify
        (complexify_fstToSum_complexify_interFst T₀ T₁ hT) T₀ T₁ hT (fun x ↦ by simp) u.property

@[simp]
theorem coe_realComplexMethodMap {θ : ℝ} (u : C.realComplexMethod θ) :
    (realComplexMethodMap T₀ T₁ hT θ u : C'.complexify.ComplexMethodSpace θ) =
      map θ T₀.complexify T₁.complexify (complexify_fstToSum_complexify_interFst T₀ T₁ hT) u :=
  (rfl)

/-- **Exact interpolation for real couples.** The map of complex interpolation spaces induced by
real maps `T₀`, `T₁` has norm at most `‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ`, with no loss in the passage to
complex scalars. -/
theorem norm_realComplexMethodMap_le {θ : ℝ} (hθ : θ ∈ Icc 0 1) (u : C.realComplexMethod θ) :
    ‖realComplexMethodMap T₀ T₁ hT θ u‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ * ‖u‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, coe_realComplexMethodMap]
  have hS := complexify_fstToSum_complexify_interFst T₀ T₁ hT
  simpa only [ContinuousLinearMap.norm_complexify] using
    (map θ T₀.complexify T₁.complexify hS).le_of_opNorm_le
      (opNorm_map_le_opNorm T₀.complexify T₁.complexify hS hθ) u.val

/-- The operator norm form of `norm_realComplexMethodMap_le`. -/
theorem opNorm_realComplexMethodMap_le {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    ‖realComplexMethodMap T₀ T₁ hT θ‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_realComplexMethodMap_le T₀ T₁ hT hθ)

end Complexify

end TauCeti.CompatibleCouple
