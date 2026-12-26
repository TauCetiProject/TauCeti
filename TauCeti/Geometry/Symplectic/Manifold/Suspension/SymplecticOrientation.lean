/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Orientation
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.AlmostComplex
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Basic
import TauCeti.Geometry.Symplectic.Plane

/-!
# The symplectic orientation of a symplectic suspension

Let `φ` be a symplectomorphism of a finite-dimensional symplectic manifold `(M, σ)`, let
`Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its smooth mapping torus and let
`X_φ = (ℝ / ℤ)_s × Y_φ` carry the symplectic form `Ω = ds ∧ dt + σ_v`
(`TauCeti.SmoothMappingTorus.suspensionForm`). Since `φ` preserves the symplectic orientation of
`σ`, the mapping torus carries the orientation `dt` followed by the symplectic orientation of the
fibre (`TauCeti.SmoothMappingTorus.orientation`). This file proves that the symplectic orientation
of `Ω` is the product of the positive orientation of the circle `(ℝ / ℤ)_s` with this orientation
of `Y_φ` (`TauCeti.SmoothMappingTorus.orientation_suspensionForm`). Informally, in the
coordinates `(s, t, x)` a basis `(∂_s, ∂_t, b)` is positive for `Ω` exactly when `b` is positive
for the symplectic orientation of `σ`: the orientation of `Ω` is `ds ∧ dt` followed by the fibre
symplectic orientation.

Consequently, when `σ` lives on a surface and `X_φ` carries the metric `g(u, w) = Ω(u, J w)` of a
block almost complex structure `J`
(`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`), the structure `J` is compatible
with the metric and with this product orientation
(`TauCeti.SmoothMappingTorus.isCompatibleOrientation_suspensionAlmostComplexStructure`).

The proof is pointwise linear algebra. In the coordinates `(s, t, x)` the form `Ω` is
`ds ∧ dt + σ` (`TauCeti.SmoothMappingTorus.eval₂_suspensionForm_mk`), the direct sum of the standard
symplectic form of the plane `ℝ²_(s,t)` with `σ`, reassociated. The symplectic orientation of a
direct sum is the product orientation (`TauCeti.SymplecticForm.orientation_prod`), that of the
standard plane is the orientation of `(∂_s, ∂_t)`
(`TauCeti.SymplecticForm.orientation_stdSymplecticForm_real`), and reassociating product
orientations only relabels the index (`Orientation.map_prodAssoc_prod`); together these give
`TauCeti.SymplecticForm.orientation_transport_prodAssoc_stdSymplecticForm_prod`.

## Main results

* `TauCeti.SmoothMappingTorus.isSymplectomorphism_prodCongr_mfderiv_mk`: in the coordinates
  `(s, t, x)`, the identity times the differential of `(t, x) ↦ [t, x]` is a symplectomorphism from
  the reassociated direct sum of `ds ∧ dt` and `σ_x` to `Ω`.
* `TauCeti.SmoothMappingTorus.orientation_suspensionForm`: the symplectic orientation of
  `Ω = ds ∧ dt + σ_v` is the product of the orientation of the circle and the orientation of the
  mapping torus given by `dt` and the symplectic orientation of `σ`.
* `TauCeti.SmoothMappingTorus.isCompatibleOrientation_suspensionAlmostComplexStructure`: for
  nondegenerate `σ` on a surface and the metric of `(Ω, J)`, the block structure `J` is compatible
  with the product orientation of `X_φ`.
* `TauCeti.SmoothMappingTorus.pos_eval₂_of_basis_orientation`: for nondegenerate `σ` on a
  surface, if `(∂_t, v₁, v₂)` with `v₁`, `v₂` vertical is a positively oriented basis of a tangent
  space of `Y_φ`, then `σ(v₁, v₂) > 0`.
* `TauCeti.SmoothMappingTorus.orientation_eq_prod_of_tames`: for nondegenerate `σ` on a surface,
  the orientation of `X_φ` by an almost complex structure tamed by `Ω` is this product orientation.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (the symplectic form `ds ∧ dt + ω_φ` on
  `S¹ × Y_φ`).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 2.1 (the orientation of a symplectic vector space).
-/

public section

noncomputable section

open Bundle Function Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  {m : ℕ}

omit [FiniteDimensional ℝ E] in
/-- In the coordinates `(s, t, x)`, let `D` be a linear equivalence whose underlying map is the
differential of `(t, x) ↦ [t, x]` at `(t, x)`. Then `id × D` is a symplectomorphism from the direct
sum of the standard symplectic plane `ds ∧ dt` with `σ_x`, reassociated, to `Ω = ds ∧ dt + σ_v` at
`(θ, [t, x])`. -/
theorem isSymplectomorphism_prodCongr_mfderiv_mk (hN : σ.IsNondegenerate) (θ : UnitAddCircle)
    (t : ℝ) (x : M)
    (D : TangentSpace (𝓘(ℝ).prod I) (t, x) ≃L[ℝ]
      TangentSpace (𝓘(ℝ).prod I) (uncurry (mk φ) (t, x)))
    (hD : (D : TangentSpace (𝓘(ℝ).prod I) (t, x) →L[ℝ]
      TangentSpace (𝓘(ℝ).prod I) (uncurry (mk φ) (t, x))) =
        mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)) :
    SymplecticForm.IsSymplectomorphism (((stdSymplecticForm (V := ℝ)).prod
      (hN.symplecticFormAt x)).transport (LinearEquiv.prodAssoc ℝ ℝ ℝ (TangentSpace I x)))
      (((isNondegenerate_suspensionForm_iff (hσ := hσ)).2 hN).symplecticFormAt
        (θ, mk φ t x))
      ((LinearEquiv.refl ℝ ℝ).prodCongr D.toLinearEquiv :
        (ℝ × (ℝ × TangentSpace I x)) ≃ₗ[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (θ, mk φ t x)) := by
  -- Name the map, so that the goal stays type correct when its tangent spaces are unfolded.
  let L : (ℝ × (ℝ × TangentSpace I x)) ≃ₗ[ℝ]
      TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (θ, mk φ t x) :=
    (LinearEquiv.refl ℝ ℝ).prodCongr D.toLinearEquiv
  change SymplecticForm.IsSymplectomorphism _ _ L
  rw [SymplecticForm.isSymplectomorphism_iff]
  rintro ⟨a, b, v⟩ ⟨a', b', v'⟩
  have h := eval₂_suspensionForm_mk (hσ := hσ) θ t x a a' b b' v v'
  rw [← hD, ContinuousLinearEquiv.coe_coe] at h
  -- `L (a, b, v)` is the vector `a ∂_s + b ∂_t + v` of `eval₂_suspensionForm_mk`.
  have hL (a b : ℝ) (v : TangentSpace I x) : L (a, b, v) = (Manifold.tangentSpaceProdEquiv _).symm
      (a, D ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))) := by
    rw [Manifold.tangentSpaceProdEquiv_symm_apply, Manifold.tangentSpaceProdEquiv_symm_apply]
    rfl
  rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, hL, hL, h]
  have hA (p : ℝ × (ℝ × TangentSpace I x)) :
      (LinearEquiv.prodAssoc ℝ ℝ ℝ (TangentSpace I x)).symm p = ((p.1, p.2.1), p.2.2) := rfl
  simp [stdSymplecticForm_apply, hA]
  ring

/-- **The symplectic orientation of a symplectic suspension.** For a symplectomorphism `φ` of
`(M, σ)`, the symplectic orientation of `Ω = ds ∧ dt + σ_v` on `(ℝ / ℤ)_s × Y_φ` is the product of
the positive orientation of the circle with the orientation of the mapping torus `Y_φ` given by
`dt` followed by the symplectic orientation of `σ`. -/
theorem orientation_suspensionForm (hN : σ.IsNondegenerate) (hm : finrank ℝ E = m) :
    ((isNondegenerate_suspensionForm_iff (hσ := hσ)).2 hN).orientation (k := 1 + (1 + m))
        (by rw [finrank_prod, finrank_prod, finrank_self, hm]) =
      (AddCircle.orientation 1).prod (orientation φ (hN.orientation hm)
        (hN.isOrientationPreservingAt_orientation hm hN hm φ.contMDiff hσ)) := by
  refine Manifold.Orientation.ext fun z ↦ ?_
  obtain ⟨θ, y⟩ := z
  obtain ⟨⟨t, x⟩, rfl⟩ : ∃ p : ℝ × M, mk φ p.1 p.2 = y := uncurry_mk_surjective φ y
  obtain ⟨D, hD, hDo⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mp
    (isOrientationPreservingAt_uncurry_mk φ (hN.orientation hm)
      (hN.isOrientationPreservingAt_orientation hm hN hm φ.contMDiff hσ) (t, x))
  have hL := isSymplectomorphism_prodCongr_mfderiv_mk (hσ := hσ) hN θ t x D hD
  -- The tangent spaces of `M` are its model space `E`, and `uncurry (mk φ) (t, x)` is `[t, x]`.
  have hm' : finrank ℝ (TangentSpace I x) = m := hm
  have hDo' : Orientation.map (Fin (1 + m)) D.toLinearEquiv
      ((Manifold.Orientation.real.prod (hN.orientation hm)).orientationAt (t, x)) =
        (orientation φ (hN.orientation hm)
          (hN.isOrientationPreservingAt_orientation hm hN hm φ.contMDiff hσ)).orientationAt
            (mk φ t x) :=
    hDo
  rw [SmoothTwoForm.IsNondegenerate.orientationAt_orientation,
    ← hL.map_orientation (by rw [finrank_prod, finrank_prod, finrank_self, hm']),
    SymplecticForm.orientation_transport_prodAssoc_stdSymplecticForm_prod _ hm',
    Manifold.Orientation.orientationAt_prod, AddCircle.orientationAt_orientation]
  dsimp only
  rw [← hDo', Manifold.Orientation.orientationAt_prod,
    Manifold.Orientation.orientationAt_real,
    SmoothTwoForm.IsNondegenerate.orientationAt_orientation]
  -- Both sides are now `∂_s` followed by the image under `D` of `∂_t` and the orientation of `σ`;
  -- they differ only in how the point `x = (t, x).2` and its tangent spaces are written.
  exact (Orientation.map_prod _ _ _ _ (LinearEquiv.refl ℝ ℝ) D.toLinearEquiv).trans
    (by rw [Orientation.map_refl]; rfl)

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

/-- **The orientation of a symplectic suspension by a tamed almost complex structure.** For a
surface map `φ` preserving a nondegenerate form `σ` and an almost complex structure `J` on
`X_φ = (ℝ / ℤ)_s × Y_φ` tamed by `Ω = ds ∧ dt + σ_v`, the orientation of `X_φ` by `J` is the
positive orientation of the circle followed by the orientation of `Y_φ` given by `dt` and the
symplectic orientation of `σ`. -/
theorem orientation_eq_prod_of_tames
    {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ)}
    (hJ : (suspensionForm φ σ hσ).Tames J) (hσn : σ.IsNondegenerate)
    (hW : finrank ℝ (ℝ × (ℝ × E)) = 4) :
    J.orientation hW = (AddCircle.orientation 1).prod
      (orientation φ (hσn.orientation (finrank_eq_two_of_finrank_prod_prod hW))
        (hσn.isOrientationPreservingAt_orientation (finrank_eq_two_of_finrank_prod_prod hW) hσn
          (finrank_eq_two_of_finrank_prod_prod hW) φ.contMDiff hσ)) :=
  (hJ.orientation_eq hW).symm.trans
    (orientation_suspensionForm hσn (finrank_eq_two_of_finrank_prod_prod hW))

section Metric

variable {K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
  {hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 (K p).toLinearMap.toContinuousLinearMap)}
  {hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p}
  {ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
    mfderiv I I φ.symm p.2 (K p v) = K (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)}
  [RiemannianBundle
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)]

/-- **The block structure is compatible with the product orientation.** Let `σ` be nondegenerate
on a surface and let the metric of `X_φ = (ℝ / ℤ) × Y_φ` be `g(u, w) = Ω(u, J w)` for the block
structure `J`. Then `J` is compatible with the metric and with the orientation of `X_φ` given by
the circle followed by the orientation of `Y_φ` (`dt`, then the symplectic orientation of `σ`),
which is the symplectic orientation of `Ω = ds ∧ dt + σ_v`. -/
theorem isCompatibleOrientation_suspensionAlmostComplexStructure (hσn : σ.IsNondegenerate)
    (hE : finrank ℝ E = 2)
    (hg : ∀ q u w, ⟪u, w⟫ =
      (suspensionForm φ σ hσ).eval₂ q u (suspensionAlmostComplexStructure φ hK hs ht q w)) :
    (suspensionAlmostComplexStructure φ hK hs ht).IsCompatibleOrientation
      ((AddCircle.orientation 1).prod (orientation φ (hσn.orientation hE)
        (hσn.isOrientationPreservingAt_orientation hE hσn hE φ.contMDiff hσ))) := by
  refine SmoothAlmostComplexStructure.isCompatibleOrientation_of_symplectic _
    ((isNondegenerate_suspensionForm_iff (hσ := hσ)).2 hσn) hg fun q ↦ ?_
  rw [← orientation_suspensionForm hσn hE,
    SmoothTwoForm.IsNondegenerate.orientationAt_orientation]

end Metric

end SmoothMappingTorus

end TauCeti
