/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.PlaneField
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.SymplecticOrientation
import TauCeti.Geometry.Manifold.VectorField.AddCircle
import TauCeti.Geometry.Symplectic.Plane

/-!
# The canonical `Spinᶜ` structure of a symplectic suspension

Let `φ` be a diffeomorphism of a surface `M` preserving a nondegenerate two-form `σ`, let `Y_φ` be
its mapping torus, with suspension vector field `T = ∂_t` and vertical plane field `V`, oriented by
`dt` followed by the symplectic orientation of `σ` (`TauCeti.SmoothMappingTorus.orientation`), and
let `X_φ = (ℝ / ℤ)_s × Y_φ` carry the block almost complex structure `J`
(`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`), which sends `∂_s` to `T` and acts
on vertical vectors by a family `K` of almost complex structures of `TM`. This file identifies the
canonical `Spinᶜ` structure of `J` with the `Spinᶜ` structure of the oriented plane field
`T^⊥ = V` of `Y_φ`, pulled back along `pr₂ : X_φ → Y_φ` and stabilized by the line `ℝ ∂_s`
(`TauCeti.SmoothMappingTorus.suspensionStabilizedPullbackPlaneFieldSpinCStructureEquiv`). The
`Spinᶜ` structures of `X_φ` relative to which Seiberg–Witten labels are pulled back from `Y_φ` are
the twists of this one; equality of the determinant lines alone would not identify them.

The metrics are those of the symplectic form `Ω = ds ∧ dt + σ_v`: `X_φ` carries a metric with
`g(u, w) = Ω(u, J w)`, and `Y_φ` the metric it induces on the slices `{s} × Y_φ`. Such metrics
exist when the family `K` does not depend on `s` and is compatible with `σ`. The identification is
the comparison `TauCeti.OrthonormalFrameBundle.stabilizedPullbackPlaneFieldSpinCStructureEquiv` of
an abstract rank-four bundle, applied to the tangent bundle of `X_φ`, the unit section `∂_s` and
the inclusion `w ↦ (0, w)` of `pr₂^* T Y_φ` (`TauCeti.SmoothMappingTorus.sliceInclusion`). Its
hypotheses are checked here.

* **Unit fields.** In the coordinates `(s, t, x)` the metric of `X_φ` is
  `g(a ∂_s + b ∂_t + v, a' ∂_s + b' ∂_t + v') = a a' + b b' + σ(v, K v')`
  (`TauCeti.SmoothMappingTorus.inner_tangentSpaceProdEquiv_symm_mk_of_inner_eq`). So `∂_s` and `T`
  are unit vectors, `∂_s` is orthogonal to `T Y_φ`, and the vectors orthogonal to `T` are the
  vertical ones.
* **The plane field.** For a positively oriented orthonormal frame `(T, f₁, f₂)` of `Y_φ`, the
  vectors `f₁ = v₁` and `f₂ = v₂` are vertical and orthonormal for `σ(·, K ·)`, and
  `σ(v₁, v₂) > 0` (`TauCeti.SmoothMappingTorus.pos_eval₂_of_basis_orientation`). In the plane `V`,
  this forces `K v₁ = v₂` (`TauCeti.SymplecticForm.apply_eq_of_apply_apply_eq_one`), so `J` turns
  the plane field positively: `J f₁ = f₂`
  (`TauCeti.SmoothMappingTorus.`
  `suspensionAlmostComplexStructure_tangentSpaceProdEquiv_symm_zero_eq`).

## Main definitions

* `TauCeti.SmoothMappingTorus.sliceInclusion`: the isometric inclusion `w ↦ (0, w)` of
  `pr₂^* T Y_φ` into `T X_φ`.
* `TauCeti.SmoothMappingTorus.suspensionStabilizedPullbackPlaneFieldSpinCStructureEquiv`: the
  equivalence of the stabilized pullback of the plane-field `Spinᶜ` structure of `Y_φ` with the
  canonical `Spinᶜ` structure of the block structure `J` on `X_φ`.

## Main results

* `TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure_tangentSpaceProdEquiv_symm_zero_eq`:
  `J` sends the second vector of a positively oriented orthonormal frame `(T, f₁, f₂)` of `Y_φ` to
  the third.
* `TauCeti.SmoothMappingTorus.`
  `suspensionStabilizedPullbackPlaneFieldSpinCStructureEquiv_toEquiv_inl`:
  the equivalence sends the point over an adapted frame `(T, f₁, f₂)` to the point over the unitary
  frame `(∂_s, T, f₁, f₂)`.

## References

* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255 (the canonical `Spinᶜ` structure of an oriented plane field and
  of an almost complex structure).
* C. H. Taubes, *The Seiberg–Witten invariants and 4-manifolds with essential tori*, Geometry &
  Topology 5 (2001), 441–519 (the symplectic suspension `S¹ × Y_φ`).
-/

public section

noncomputable section

open Bundle Function Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  {K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
  {hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 (K p).toLinearMap.toContinuousLinearMap)}
  {hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p}
  {ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
    mfderiv I I φ.symm p.2 (K p v) = K (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)}

/-! ### The orientation of a frame of the mapping torus -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Vertical vectors are linearly independent as soon as their images in the tangent space of the
mapping torus are. -/
private theorem linearIndependent_of_mfderiv_uncurry_mk (t : ℝ) (x : M)
    {v₁ v₂ : TangentSpace I x}
    (h : LinearIndependent ℝ
      ![mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v₁)),
        mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v₂))]) :
    LinearIndependent ℝ ![v₁, v₂] := by
  refine LinearIndependent.pair_iff.2 fun c d hcd ↦ LinearIndependent.pair_iff.1 h c d ?_
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace (𝓘(ℝ).prod I) (mk φ t x) :=
    (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)).toLinearMap ∘ₗ
      (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (t, x)).symm.toLinearMap ∘ₗ
        LinearMap.inr ℝ ℝ (TangentSpace I x)
  have hL := congrArg L hcd
  rw [map_add, map_smul, map_smul, map_zero] at hL
  exact hL

/-- Let `(∂_t, v₁, v₂)` be a basis of the tangent space of the mapping torus at `[t, x]`, with
`v₁` and `v₂` vertical, positively oriented for `dt` followed by the symplectic orientation of
`σ`. Then `σ(v₁, v₂) > 0`. -/
theorem pos_eval₂_of_basis_orientation (hσn : σ.IsNondegenerate) (hE : finrank ℝ E = 2)
    (t : ℝ) (x : M) {v₁ v₂ : TangentSpace I x}
    (b : Basis (Fin (1 + 2)) ℝ (TangentSpace (𝓘(ℝ).prod I) (mk φ t x)))
    (hb₀ : b 0 = mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((1 : ℝ), 0)))
    (hb₁ : b 1 = mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v₁)))
    (hb₂ : b 2 = mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v₂)))
    (hb : b.orientation = (orientation φ (hσn.orientation hE)
      (hσn.isOrientationPreservingAt_orientation hE hσn hE φ.contMDiff hσ)).orientationAt
        (mk φ t x)) :
    0 < σ.eval₂ x v₁ v₂ := by
  -- `v₁` and `v₂` are linearly independent, since their images `b 1` and `b 2` are.
  have hb₁₂ : LinearIndependent ℝ ![b 1, b 2] := by
    have h := b.linearIndependent.comp ![1, 2] fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    convert h using 1
    ext i
    fin_cases i <;> rfl
  have hli := linearIndependent_of_mfderiv_uncurry_mk t x (v₁ := v₁) (v₂ := v₂)
    (by rwa [← hb₁, ← hb₂])
  -- The basis `(∂_t, v₁, v₂)` of `ℝ × T_x M` is the product of `∂_t` with the basis `c = (v₁, v₂)`.
  let c := basisOfLinearIndependentOfCardEqFinrank hli
    (by rw [Fintype.card_fin]; exact hE.symm)
  have hc : ⇑c = ![v₁, v₂] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let B : Basis (Fin (1 + 2)) ℝ (ℝ × TangentSpace I x) :=
    ((Basis.singleton (Fin 1) ℝ).prod c).reindex finSumFinEquiv
  have e₀ : finSumFinEquiv.symm (0 : Fin (1 + 2)) = Sum.inl 0 := by decide
  have e₁ : finSumFinEquiv.symm (1 : Fin (1 + 2)) = Sum.inr 0 := by decide
  have e₂ : finSumFinEquiv.symm (2 : Fin (1 + 2)) = Sum.inr 1 := by decide
  have hB₀ : B 0 = ((1 : ℝ), (0 : TangentSpace I x)) := by
    simp [B, Basis.reindex_apply, e₀, Basis.prod_apply]
  have hB₁ : B 1 = ((0 : ℝ), v₁) := by
    simp [B, Basis.reindex_apply, e₁, Basis.prod_apply, hc]
  have hB₂ : B 2 = ((0 : ℝ), v₂) := by
    simp [B, Basis.reindex_apply, e₂, Basis.prod_apply, hc]
  rw [Manifold.tangentSpaceProdEquiv_symm_apply] at hb₀ hb₁ hb₂
  have hBb : ∀ i, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x) (B i) = b i := by
    intro i
    fin_cases i
    · exact (congrArg _ hB₀).trans hb₀.symm
    · exact (congrArg _ hB₁).trans hb₁.symm
    · exact (congrArg _ hB₂).trans hb₂.symm
  -- The differential preserves orientation, so `B` is positive for the product orientation.
  have hpres := isOrientationPreservingAt_uncurry_mk φ (hσn.orientation hE)
      (hσn.isOrientationPreservingAt_orientation hE hσn hE φ.contMDiff hσ) (t, x)
  have hBo := ((Manifold.Orientation.isOrientationPreservingAt_iff_of_basis (f := uncurry (mk φ))
    (x := (t, x)) B b hBb).1 hpres).2 hb
  rw [Manifold.Orientation.orientationAt_prod, Manifold.Orientation.orientationAt_real,
    SmoothTwoForm.IsNondegenerate.orientationAt_orientation] at hBo
  -- So `c` is positive for the symplectic orientation of `σ_x`, that is, `σ(v₁, v₂) > 0`.
  have hc' := (Orientation.prod_inj_right _ _ _).1
    ((Orientation.prod_basis_orientation (Basis.singleton (Fin 1) ℝ) c (finrank_self ℝ) hE).trans
      hBo)
  have h := ((hσn.symplecticFormAt x).basis_orientation_eq_orientation_iff hE c).1 hc'
  rwa [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, hc] at h

omit [FiniteDimensional ℝ E] in
/-- The circle direction `∂_s` is a continuous vector field on `(ℝ / ℤ) × Y_φ`. -/
theorem continuous_tangentSpaceProdEquiv_symm_one_zero :
    Continuous fun q : UnitAddCircle × SmoothMappingTorus φ ↦
      (⟨q, (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).symm
        ((1 : ℝ), 0)⟩ :
        TangentBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ)) :=
  ((Manifold.continuous_totalSpaceMk_tangentSpaceProdEquiv_symm_mk_zero (I := 𝓘(ℝ))
    (J := 𝓘(ℝ).prod I)).comp (Pullback.continuous_section_comp
      (AddCircle.contMDiff_timeVectorField (p := 1) (n := 0)).continuous continuous_fst)).congr
    fun q ↦ by rw [Function.comp_apply, AddCircle.timeVectorField_apply]

/-! ### The metric `Ω(·, J ·)` in coordinates -/

section Metric

variable [RiemannianBundle
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)]
  (hg : ∀ q u w, ⟪u, w⟫ =
    (suspensionForm φ σ hσ).eval₂ q u (suspensionAlmostComplexStructure φ hK hs ht q w))

include hg in
/-- **The metric `g = Ω(·, J ·)` in the coordinates `(s, t, x)`**:
`g(a ∂_s + b ∂_t + v, a' ∂_s + b' ∂_t + v') = a a' + b b' + σ(v, K v')`. -/
theorem inner_tangentSpaceProdEquiv_symm_mk_of_inner_eq (s t : ℝ) (x : M) (a a' b b' : ℝ)
    (v v' : TangentSpace I x) :
    ⟪(Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I)
          ((s : UnitAddCircle), mk φ t x)).symm
        (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))),
      (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I)
          ((s : UnitAddCircle), mk φ t x)).symm
        (a', mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b', v')))⟫ =
      a * a' + b * b' + σ.eval₂ x v (K ((s, t), x) v') := by
  rw [hg, suspensionAlmostComplexStructure_mk, eval₂_suspensionForm_mk]
  ring

include hg in
/-- For the metric `g = Ω(·, J ·)`, the circle direction `∂_s` is orthogonal to the tangent
vectors of `Y_φ`: `g(∂_s, a ∂_s + w) = a`. -/
theorem inner_tangentSpaceProdEquiv_symm_one_zero_of_inner_eq
    (q : UnitAddCircle × SmoothMappingTorus φ) (a : ℝ) (w : TangentSpace (𝓘(ℝ).prod I) q.2) :
    ⟪(Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).symm ((1 : ℝ), 0),
      (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).symm (a, w)⟫ = a := by
  obtain ⟨θ, y⟩ := q
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨⟨t, x⟩, rfl⟩ : ∃ p : ℝ × M, mk φ p.1 p.2 = y := uncurry_mk_surjective φ y
  obtain ⟨b, v, rfl⟩ := exists_mfderiv_uncurry_mk_eq φ t x w
  have h0 : (0 : TangentSpace (𝓘(ℝ).prod I) (mk φ t x)) =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), (0 : TangentSpace I x))) :=
    -- The pair `(0, 0)` is the zero of the product of the tangent spaces.
    ((congrArg _ (map_zero _)).trans (map_zero _)).symm
  dsimp only
  rw [h0, inner_tangentSpaceProdEquiv_symm_mk_of_inner_eq hg, SmoothBundleForm.eval₂_zero_left]
  ring

include hg in
/-- For the metric `g = Ω(·, J ·)`, the circle direction `∂_s` is a unit vector. -/
theorem norm_tangentSpaceProdEquiv_symm_one_zero_of_inner_eq
    (q : UnitAddCircle × SmoothMappingTorus φ) :
    ‖(Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).symm
      ((1 : ℝ), (0 : TangentSpace (𝓘(ℝ).prod I) q.2))‖ = 1 := by
  have h := inner_tangentSpaceProdEquiv_symm_one_zero_of_inner_eq hg q 1 0
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg ((Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).symm
    ((1 : ℝ), (0 : TangentSpace (𝓘(ℝ).prod I) q.2)))]

/-! ### The induced metric of the mapping torus -/

variable [RiemannianBundle (fun y : SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod I) y)]
  (hY : ∀ (q : UnitAddCircle × SmoothMappingTorus φ) (w w' : TangentSpace (𝓘(ℝ).prod I) q.2),
    ⟪w, w'⟫ =
      ⟪(Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).symm ((0 : ℝ), w),
        (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).symm ((0 : ℝ), w')⟫)

include hg hY in
/-- **The induced metric of `Y_φ` in the coordinates `(t, x)`**:
`g(b ∂_t + v, b' ∂_t + v') = b b' + σ(v, K v')`, for the structure `K` at any time `s`. -/
theorem inner_mfderiv_uncurry_mk_of_inner_eq (s t : ℝ) (x : M) (b b' : ℝ)
    (v v' : TangentSpace I x) :
    ⟪(mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)) :
          TangentSpace (𝓘(ℝ).prod I) (mk φ t x)),
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b', v'))⟫ =
      b * b' + σ.eval₂ x v (K ((s, t), x) v') :=
  (hY ((s : UnitAddCircle), mk φ t x) _ _).trans
    ((inner_tangentSpaceProdEquiv_symm_mk_of_inner_eq hg s t x 0 0 b b' v v').trans (by ring))

include hg hY in
/-- For the induced metric of `Y_φ`, the suspension vector field `T` is a unit vector field. -/
theorem norm_timeVectorField_of_inner_eq (y : SmoothMappingTorus φ) :
    ‖timeVectorField φ y‖ = 1 := by
  obtain ⟨⟨t, x⟩, rfl⟩ : ∃ p : ℝ × M, mk φ p.1 p.2 = y := uncurry_mk_surjective φ y
  have h := inner_mfderiv_uncurry_mk_of_inner_eq hg hY 0 t x 1 1 0 0
  have hT : timeVectorField φ (mk φ t x) =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((1 : ℝ), (0 : TangentSpace I x))) :=
    timeVectorField_mk φ t x
  dsimp only
  rw [SmoothBundleForm.eval₂_zero_left, add_zero, one_mul, ← hT] at h
  have h' : ‖timeVectorField φ (mk φ t x)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact h
  nlinarith [norm_nonneg (timeVectorField φ (mk φ t x))]

include hg hY in
/-- For the induced metric of `Y_φ`, a tangent vector orthogonal to the suspension vector field
`T` is vertical. -/
theorem exists_mfderiv_uncurry_mk_eq_of_inner_timeVectorField_eq_zero (t : ℝ) (x : M)
    (w : TangentSpace (𝓘(ℝ).prod I) (mk φ t x)) (hw : ⟪timeVectorField φ (mk φ t x), w⟫ = 0) :
    ∃ v : TangentSpace I x, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v)) = w := by
  obtain ⟨b, v, rfl⟩ := exists_mfderiv_uncurry_mk_eq φ t x w
  have hT : timeVectorField φ (mk φ t x) =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((1 : ℝ), (0 : TangentSpace I x))) :=
    timeVectorField_mk φ t x
  rw [hT] at hw
  have hb := (inner_mfderiv_uncurry_mk_of_inner_eq hg hY 0 t x 1 b 0 v).symm.trans hw
  rw [SmoothBundleForm.eval₂_zero_left, add_zero, one_mul] at hb
  exact ⟨v, by rw [hb]⟩

include hg hY in
/-- **The block structure turns the plane field positively.** Let `σ` be nondegenerate on a
surface. For a positively oriented orthonormal frame `(T, f₁, f₂)` of the mapping torus, for the
induced metric and the orientation `dt` followed by the symplectic orientation of `σ`, the block
structure sends `(0, f₁)` to `(0, f₂)`. -/
theorem suspensionAlmostComplexStructure_tangentSpaceProdEquiv_symm_zero_eq
    (hσn : σ.IsNondegenerate) (hE : finrank ℝ E = 2) (q : UnitAddCircle × SmoothMappingTorus φ)
    (f : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] TangentSpace (𝓘(ℝ).prod I) q.2)
    (h₀ : f (EuclideanSpace.single 0 1) = timeVectorField φ q.2)
    (ho : Orientation.map (Fin 3) f.toLinearEquiv
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation =
      (orientation φ (hσn.orientation hE)
        (hσn.isOrientationPreservingAt_orientation hE hσn hE φ.contMDiff hσ)).orientationAt q.2) :
    suspensionAlmostComplexStructure φ hK hs ht q
        ((Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).symm
          ((0 : ℝ), f (EuclideanSpace.single 1 1))) =
      (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).symm
        ((0 : ℝ), f (EuclideanSpace.single 2 1)) := by
  obtain ⟨θ, y⟩ := q
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨⟨t, x⟩, rfl⟩ : ∃ p : ℝ × M, mk φ p.1 p.2 = y := uncurry_mk_surjective φ y
  have hin (i j : Fin 3) : ⟪f (EuclideanSpace.single i 1), f (EuclideanSpace.single j 1)⟫ =
      if i = j then 1 else 0 := by
    rw [f.inner_map_map, EuclideanSpace.inner_single_left]
    by_cases h : i = j <;> simp [h]
  dsimp only at h₀
  -- `f e₁` and `f e₂` are orthogonal to `f e₀ = T`, so they are vertical.
  obtain ⟨v₁, hf₁⟩ := exists_mfderiv_uncurry_mk_eq_of_inner_timeVectorField_eq_zero hg hY t x _
    (by simpa [h₀] using hin 0 1)
  obtain ⟨v₂, hf₂⟩ := exists_mfderiv_uncurry_mk_eq_of_inner_timeVectorField_eq_zero hg hY t x _
    (by simpa [h₀] using hin 0 2)
  -- In the metric `σ(·, K ·)` of the fibre, `(v₁, v₂)` is orthonormal and positively oriented.
  have hc := inner_mfderiv_uncurry_mk_of_inner_eq hg hY s t x
  have h₁₁ := hin 1 1
  have h₁₂ := hin 1 2
  have h₂₂ := hin 2 2
  rw [← hf₁] at h₁₁
  rw [← hf₁, ← hf₂] at h₁₂
  rw [← hf₂] at h₂₂
  replace h₁₁ := (hc 0 0 v₁ v₁).symm.trans h₁₁
  replace h₁₂ := (hc 0 0 v₁ v₂).symm.trans h₁₂
  replace h₂₂ := (hc 0 0 v₂ v₂).symm.trans h₂₂
  simp only [zero_mul, zero_add, ↓reduceIte, Fin.reduceEq] at h₁₁ h₁₂ h₂₂
  have hT : timeVectorField φ (mk φ t x) =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((1 : ℝ), (0 : TangentSpace I x))) :=
    timeVectorField_mk φ t x
  have hpos := pos_eval₂_of_basis_orientation (hσ := hσ) hσn hE t x
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map f.toLinearEquiv)
    (by simpa [hT] using h₀) (by simpa using hf₁.symm) (by simpa using hf₂.symm)
    (by rw [Basis.orientation_map]; exact ho)
  have hKv := (hσn.symplecticFormAt x).apply_eq_of_apply_apply_eq_one (J := K ((s, t), x))
    (v₁ := v₁) (v₂ := v₂) hE
    (by rwa [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply])
    (by rwa [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply])
    (by rwa [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply])
    (by rwa [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply])
  -- `J` acts on the vertical vector `v₁` by `K`.
  dsimp only
  rw [← hf₁, ← hf₂]
  refine (suspensionAlmostComplexStructure_mk φ hK hs ht s t x 0 0 v₁).trans ?_
  rw [neg_zero, ← hKv]

/-! ### The slice inclusion -/

/-- The inclusion `w ↦ (0, w)` of the pulled-back tangent bundle `pr₂^* T Y_φ` into the tangent
bundle of `(ℝ / ℤ) × Y_φ`. It is a linear isometry when `Y_φ` carries the metric induced on the
slices `{s} × Y_φ`. -/
def sliceInclusion (q : UnitAddCircle × SmoothMappingTorus φ) :
    ((ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)) *ᵖ
      (TangentSpace (𝓘(ℝ).prod I))) q →ₗᵢ[ℝ] TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q :=
  ((Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).symm.toLinearMap ∘ₗ
    LinearMap.inr ℝ _ _).isometryOfInner fun w w' ↦ (hY q w w').symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp]
theorem sliceInclusion_apply (q : UnitAddCircle × SmoothMappingTorus φ)
    (w : ((ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)) *ᵖ
      (TangentSpace (𝓘(ℝ).prod I))) q) :
    sliceInclusion hY q w =
      (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).symm ((0 : ℝ), w) :=
  (rfl)

omit [FiniteDimensional ℝ E] in
/-- The slice inclusion is continuous on total spaces. -/
theorem continuous_sliceInclusion :
    Continuous fun w : TotalSpace (ℝ × E)
        ((ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)) *ᵖ
          (TangentSpace (𝓘(ℝ).prod I))) ↦
      (⟨w.proj, sliceInclusion hY w.proj w.snd⟩ :
        TangentBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ)) :=
  Manifold.continuous_totalSpaceMk_tangentSpaceProdEquiv_symm_zero_mk.congr fun w ↦ by
    rw [sliceInclusion_apply]
    rfl

include hg in
/-- The circle direction `∂_s` is orthogonal to the image of the slice inclusion. -/
theorem inner_tangentSpaceProdEquiv_symm_one_zero_sliceInclusion
    (q : UnitAddCircle × SmoothMappingTorus φ)
    (w : ((ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)) *ᵖ
      (TangentSpace (𝓘(ℝ).prod I))) q) :
    ⟪(Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).symm ((1 : ℝ), 0),
      sliceInclusion hY q w⟫ = 0 := by
  rw [sliceInclusion_apply]
  exact inner_tangentSpaceProdEquiv_symm_one_zero_of_inner_eq hg q 0 w

/-- The block structure sends the circle direction `∂_s` to the image of the suspension vector
field `T` under the slice inclusion. -/
theorem suspensionAlmostComplexStructure_tangentSpaceProdEquiv_symm_one_zero
    (q : UnitAddCircle × SmoothMappingTorus φ) :
    suspensionAlmostComplexStructure φ hK hs ht q
        ((Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).symm ((1 : ℝ), 0)) =
      sliceInclusion hY q (timeVectorField φ q.2) :=
  (suspensionAlmostComplexStructure_apply_symm_one_zero φ hK hs ht q).trans
    (sliceInclusion_apply hY q _).symm

include hg hY in
/-- The hypothesis on the plane field of the comparison of `Spinᶜ` structures: `J` sends the second
vector of a positively oriented orthonormal frame `(T, f₁, f₂)` of `pr₂^* T Y_φ` to the third,
through the slice inclusion. -/
theorem tangentLinearIsometryEquiv_sliceInclusion_of_orientation (hσn : σ.IsNondegenerate)
    (hE : finrank ℝ E = 2) (q : UnitAddCircle × SmoothMappingTorus φ)
    (f : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ]
      ((ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)) *ᵖ
        (TangentSpace (𝓘(ℝ).prod I))) q)
    (hf₀ : f (EuclideanSpace.single 0 1) = timeVectorField φ q.2)
    (ho : Orientation.map (Fin 3) f.toLinearEquiv
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation =
      (orientation φ (hσn.orientation hE) (hσn.isOrientationPreservingAt_orientation hE hσn hE
        φ.contMDiff hσ)).toVectorBundleOrientation.pullback ContinuousMap.snd q) :
    (suspensionAlmostComplexStructure φ hK hs ht).tangentLinearIsometryEquiv
        (SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq hg) q
        (sliceInclusion hY q (f (EuclideanSpace.single 1 1))) =
      sliceInclusion hY q (f (EuclideanSpace.single 2 1)) := by
  rw [SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply, sliceInclusion_apply,
    sliceInclusion_apply]
  rw [VectorBundleOrientation.pullback_apply,
    Manifold.Orientation.toVectorBundleOrientation_apply] at ho
  exact suspensionAlmostComplexStructure_tangentSpaceProdEquiv_symm_zero_eq hg hY hσn hE q f hf₀ ho

/-! ### The canonical `Spinᶜ` structure -/

variable [IsContinuousRiemannianBundle (ℝ × (ℝ × E))
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)]
  [IsContinuousRiemannianBundle (ℝ × E)
    (fun y : SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod I) y)]
  (hσn : σ.IsNondegenerate) (hE : finrank ℝ E = 2)
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace.basisFun (Fin 4) ℝ 0) = EuclideanSpace.basisFun (Fin 4) ℝ 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace.basisFun (Fin 4) ℝ 2) = EuclideanSpace.basisFun (Fin 4) ℝ 3)

/-- **The canonical `Spinᶜ` structure of a symplectic suspension is the stabilized pullback of the
`Spinᶜ` structure of the plane field of the mapping torus.** Let `σ` be nondegenerate on a surface,
let `X_φ = (ℝ / ℤ) × Y_φ` carry a metric with `g(u, w) = Ω(u, J w)` for the block structure `J`,
and let `Y_φ` carry the metric induced on the slices `{s} × Y_φ`. Then the canonical `Spinᶜ`
structure of `J`, for the model complex structure `J₀` with `J₀ e₀ = e₁` and `J₀ e₂ = e₃`, is
equivalent to the pullback along `pr₂ : X_φ → Y_φ` of the `Spinᶜ` structure of the oriented plane
field `T^⊥` of `Y_φ`, oriented by `dt` followed by the symplectic orientation of `σ`, stabilized by
the line `ℝ ∂_s` with `pr₂^* T Y_φ` included as the vectors `(0, w)`. -/
def suspensionStabilizedPullbackPlaneFieldSpinCStructureEquiv :=
  OrthonormalFrameBundle.stabilizedPullbackPlaneFieldSpinCStructureEquiv
    (Manifold.Orientation.toVectorBundleOrientation (orientation φ (hσn.orientation hE)
      (hσn.isOrientationPreservingAt_orientation hE hσn hE φ.contMDiff hσ)))
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
    (contMDiff_timeVectorField φ (n := 0)).continuous (norm_timeVectorField_of_inner_eq hg hY)
    (by rw [finrank_prod, finrank_self, hE]) ContinuousMap.snd
    (Pullback.continuous_section_comp (contMDiff_timeVectorField φ (n := 0)).continuous
      continuous_snd)
    (fun q ↦ norm_timeVectorField_of_inner_eq hg hY q.2) (fun _ ↦ rfl)
    ((suspensionAlmostComplexStructure φ hK hs ht).continuous_tangentLinearIsometryEquiv _)
    ((suspensionAlmostComplexStructure φ hK hs ht).tangentLinearIsometryEquiv_apply_apply _)
    hJ₀ (by rw [finrank_prod, finrank_prod, finrank_self, hE]) h₀ h₂
    (continuous_tangentSpaceProdEquiv_symm_one_zero (I := I) (φ := φ))
    (norm_tangentSpaceProdEquiv_symm_one_zero_of_inner_eq hg) (continuous_sliceInclusion hY)
    (inner_tangentSpaceProdEquiv_symm_one_zero_sliceInclusion hg hY)
    (fun q ↦ (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply _ _ _ _).trans
      (suspensionAlmostComplexStructure_tangentSpaceProdEquiv_symm_one_zero hY q))
    (tangentLinearIsometryEquiv_sliceInclusion_of_orientation hg hY hσn hE)

/-- The equivalence `suspensionStabilizedPullbackPlaneFieldSpinCStructureEquiv` sends the point
`[[p, 1], 1]`, for an adapted frame `p = (T, f₁, f₂)` of `pr₂^* T Y_φ` read as an adapted frame of
`T Y_φ`, to the point `[p', 1]` of the canonical `Spinᶜ` structure over the unitary frame
`p' = (∂_s, (0, T), (0, f₁), (0, f₂))`. -/
-- Not `@[simp]`, as for `stabilizedPullbackPlaneFieldSpinCStructureEquiv_toEquiv_inl`.
theorem suspensionStabilizedPullbackPlaneFieldSpinCStructureEquiv_toEquiv_inl
    (q : UnitAddCircle × SmoothMappingTorus φ)
    (p : (OrthonormalFrameBundle.planeFieldFrameLift
      (VectorBundleOrientation.pullback ContinuousMap.snd
        (Manifold.Orientation.toVectorBundleOrientation (orientation φ (hσn.orientation hE)
          (hσn.isOrientationPreservingAt_orientation hE hσn hE φ.contMDiff hσ))))
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
      (Pullback.continuous_section_comp (contMDiff_timeVectorField φ (n := 0)).continuous
        continuous_snd)
      (fun q ↦ norm_timeVectorField_of_inner_eq hg hY q.2)
      (by rw [finrank_prod, finrank_self, hE])).P q) :
    (suspensionStabilizedPullbackPlaneFieldSpinCStructureEquiv hg hY hσn hE hJ₀ h₀ h₂).toEquiv q
        (PrincipalBundle.Extend.inl
          (P := ((OrthonormalFrameBundle.planeFieldSpinCStructure
            (Manifold.Orientation.toVectorBundleOrientation (orientation φ (hσn.orientation hE)
              (hσn.isOrientationPreservingAt_orientation hE hσn hE φ.contMDiff hσ)))
            (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
            (contMDiff_timeVectorField φ (n := 0)).continuous
            (norm_timeVectorField_of_inner_eq hg hY)
            (by rw [finrank_prod, finrank_self, hE])).pullback ContinuousMap.snd).P)
          (b := q) (realCliffordSpinCFirstInclusion 3)
          (continuous_realCliffordSpinCFirstInclusion 3)
          (OrthonormalFrameBundle.planeFieldSpinCStructureInl
            (Manifold.Orientation.toVectorBundleOrientation (orientation φ (hσn.orientation hE)
              (hσn.isOrientationPreservingAt_orientation hE hσn hE φ.contMDiff hσ)))
            (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
            (contMDiff_timeVectorField φ (n := 0)).continuous
            (norm_timeVectorField_of_inner_eq hg hY) (by rw [finrank_prod, finrank_self, hE])
            ((OrthonormalFrameBundle.planeFieldFrameLiftPullbackEquiv
              (Manifold.Orientation.toVectorBundleOrientation (orientation φ (hσn.orientation hE)
                (hσn.isOrientationPreservingAt_orientation hE hσn hE φ.contMDiff hσ)))
              (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
              (contMDiff_timeVectorField φ (n := 0)).continuous
              (norm_timeVectorField_of_inner_eq hg hY) (by rw [finrank_prod, finrank_self, hE])
              ContinuousMap.snd
              (Pullback.continuous_section_comp (contMDiff_timeVectorField φ (n := 0)).continuous
                continuous_snd)
              (fun q ↦ norm_timeVectorField_of_inner_eq hg hY q.2) (fun _ ↦ rfl)).toEquiv q p))) =
      OrthonormalFrameBundle.canonicalSpinCStructureInl
        ((suspensionAlmostComplexStructure φ hK hs ht).continuous_tangentLinearIsometryEquiv
          (SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq hg))
        ((suspensionAlmostComplexStructure φ hK hs ht).tangentLinearIsometryEquiv_apply_apply _)
        hJ₀ (by rw [finrank_prod, finrank_prod, finrank_self, hE]) _ h₀ h₂
        (OrthonormalFrameBundle.stabilizedPlaneFieldUnitaryFrame
          (VectorBundleOrientation.pullback ContinuousMap.snd
            (Manifold.Orientation.toVectorBundleOrientation (orientation φ (hσn.orientation hE)
              (hσn.isOrientationPreservingAt_orientation hE hσn hE φ.contMDiff hσ))))
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
          (Pullback.continuous_section_comp (contMDiff_timeVectorField φ (n := 0)).continuous
            continuous_snd)
          (fun q ↦ norm_timeVectorField_of_inner_eq hg hY q.2)
          (by rw [finrank_prod, finrank_self, hE])
          ((suspensionAlmostComplexStructure φ hK hs ht).continuous_tangentLinearIsometryEquiv
            (SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq hg))
          ((suspensionAlmostComplexStructure φ hK hs ht).tangentLinearIsometryEquiv_apply_apply _)
          hJ₀ (by rw [finrank_prod, finrank_prod, finrank_self, hE]) h₀ h₂
          (norm_tangentSpaceProdEquiv_symm_one_zero_of_inner_eq hg)
          (inner_tangentSpaceProdEquiv_symm_one_zero_sliceInclusion hg hY)
          (fun q ↦ (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply _ _ _ _).trans
            (suspensionAlmostComplexStructure_tangentSpaceProdEquiv_symm_one_zero hY q))
          (tangentLinearIsometryEquiv_sliceInclusion_of_orientation hg hY hσn hE) p) :=
  OrthonormalFrameBundle.stabilizedPullbackPlaneFieldSpinCStructureEquiv_toEquiv_inl _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q p

end Metric

end SmoothMappingTorus

end TauCeti
