/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OnePointSphereHomeomorph
public import TauCeti.Geometry.Manifold.PontryaginThom.Degree

/-!
# Changing the framing of a Pontryagin–Thom collapse

Let `τ : S × ℝᵏ → Q` be a tube around a compact core `S`, and let `A` be a linear automorphism of
`ℝᵏ`. Changing the framing by `A` gives the tube `(x, v) ↦ τ (x, A v)` around the same core
(`TauCeti.IsFramedTube.comp_prodUnitsHomeomorph`). Its Pontryagin–Thom collapse sends `τ (x, v)`
to `A⁻¹ v` instead of `v`, so it is the collapse of `τ` followed by the extension of `A⁻¹` to the
one-point compactification `OnePoint ℝᵏ`
(`TauCeti.pontryaginThomCollapse_comp_prodUnitsHomeomorph_const`). Read on the sphere
`Sᵏ ≅ OnePoint ℝᵏ`, the extension of a linear automorphism `A` is the homeomorphism
`ContinuousLinearEquiv.onePointSphereHomeomorph A s₀` of `Sᵏ`, and the collapse onto the sphere of
the reframed tube is the collapse of `τ` followed by the homeomorphism of `A⁻¹`
(`TauCeti.pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const`). Composing with that
homeomorphism multiplies degrees by `sign (det A)`
(`ContinuousLinearEquiv.degree_onePointSphereHomeomorph_comp`).

Hence the degree of the collapse along a map `σ : M → Q` from a compact oriented `k`-manifold,
the intersection number of `σ` with the framed core, depends on the framing only through its
orientation: changing the framing by `A` multiplies it by `sign (det A)`
(`TauCeti.degree_pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const`). In particular,
reversing one vector of the framing reverses the degree, and a change of framing preserving the
orientation of `ℝᵏ` leaves it unchanged. For instance, the collapse of a framed point of a
compact oriented `k`-manifold has degree `±1`
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_one_or_eq_neg_one`), and reversing one
vector of its framing exchanges the two signs.

## Main results

* `TauCeti.pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const`: the collapse onto the sphere
  of the tube reframed by `A` is the collapse of the original tube followed by the homeomorphism of
  `A⁻¹`.
* `TauCeti.degree_pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const`: changing the framing
  by `A` multiplies the degree of the collapse along a map by `sign (det A)`.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia,
  1965, §7.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Remark 9.2.4 (the orientation of
  a framed submanifold and of its normal bundle).
-/

public section

noncomputable section

open Metric OnePoint Set Topology

namespace TauCeti

variable {S Q : Type*} [TopologicalSpace S] [TopologicalSpace Q] {𝕜 V : Type*}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] {τ : S × V → Q}

omit [TopologicalSpace Q] in
/-- **Changing the framing by a linear automorphism `A` composes the collapse with `A⁻¹`.** The
Pontryagin–Thom collapse of the tube `(x, v) ↦ τ (x, A v)` is the collapse of `τ` followed by the
extension of `A⁻¹` to the one-point compactification of `V`. -/
theorem pontryaginThomCollapse_comp_prodUnitsHomeomorph_const (hτ : Function.Injective τ)
    (A : (V →L[𝕜] V)ˣ) :
    pontryaginThomCollapse (τ ∘ prodUnitsHomeomorph (fun _ : S ↦ A) continuous_const) =
      OnePoint.map (↑A⁻¹ : V →L[𝕜] V) ∘ pontryaginThomCollapse τ := by
  -- Pointwise `A⁻¹ (A v) = v`: the normal coordinate is `A⁻¹` of that of the reframed tube.
  have hsnd : (Prod.snd : S × V → V) =
      (⇑(↑A⁻¹ : V →L[𝕜] V) ∘ Prod.snd) ∘ prodUnitsHomeomorph (fun _ : S ↦ A) continuous_const := by
    ext ⟨x, v⟩
    simp [← mul_apply_eq_comp]
  rw [pontryaginThomCollapse_eq_onePointCollapse, hsnd,
    onePointCollapse_comp hτ (prodUnitsHomeomorph _ continuous_const).bijective,
    pontryaginThomCollapse_eq_onePointCollapse]
  exact (funext (map_onePointCollapse hτ _)).symm

variable {k : ℕ} [CompactSpace S] [T2Space Q] {τ : S × (Fin k → ℝ) → Q}

/-- **The collapse onto the sphere of a reframed tube.** The collapse onto `Sᵏ` of the tube
`(x, v) ↦ τ (x, A v)` is the collapse of `τ` followed by the homeomorphism of `Sᵏ` induced by
`A⁻¹`. -/
theorem pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const (hτ : IsOpenEmbedding τ)
    (A : ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ))ˣ) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    pontryaginThomSphereMap
        (hτ.comp (prodUnitsHomeomorph (fun _ : S ↦ A) continuous_const).isOpenEmbedding) s₀ =
      ((ContinuousLinearEquiv.unitsEquiv ℝ (Fin k → ℝ) A⁻¹).onePointSphereHomeomorph s₀ :
        C(_, _)).comp (pontryaginThomSphereMap hτ s₀) := by
  -- The automorphism `unitsEquiv A⁻¹` is the unit `A⁻¹` itself, as a function.
  have hA : ⇑(ContinuousLinearEquiv.unitsEquiv ℝ (Fin k → ℝ) A⁻¹) =
      ⇑(↑A⁻¹ : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) :=
    funext (ContinuousLinearEquiv.unitsEquiv_apply ℝ (Fin k → ℝ) A⁻¹)
  ext1 m
  simp only [ContinuousMap.comp_apply, coe_pontryaginThomSphereMap,
    ContinuousMap.coe_ofClass, Function.comp_apply,
    pontryaginThomCollapse_comp_prodUnitsHomeomorph_const hτ.injective,
    ContinuousLinearEquiv.onePointSphereHomeomorph_onePointHomeomorphSphere, hA]

/-- **The degree of the collapse depends on the framing only through its orientation.** Let
`τ : S × ℝᵏ → Q` be a tube around a compact core and `σ : M → Q` a map from a compact oriented
`k`-manifold. Changing the framing by a linear automorphism `A` of `ℝᵏ`, to the tube
`(x, v) ↦ τ (x, A v)`, multiplies the degree of the composite of `σ` with the collapse onto `Sᵏ`
by `sign (det A)`. -/
theorem degree_pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const {M E : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] (o : HomologicalOrientation M E k)
    (o' : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
      (EuclideanSpace ℝ (Fin k)) k)
    (hE : Module.finrank ℝ E = k) (hτ : IsOpenEmbedding τ) (A : ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ))ˣ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (σ : C(M, Q)) :
    o.degree o' hE ((pontryaginThomSphereMap
        (hτ.comp (prodUnitsHomeomorph (fun _ : S ↦ A) continuous_const).isOpenEmbedding) s₀).comp
        σ) =
      SignType.sign (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det *
        o.degree o' hE ((pontryaginThomSphereMap hτ s₀).comp σ) := by
  rw [pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const hτ A s₀, ContinuousMap.comp_assoc,
    ContinuousLinearEquiv.degree_onePointSphereHomeomorph_comp o' o hE _ _
      (map_continuous _).isProperMap]
  -- The determinant of `A⁻¹` is the inverse of that of `A`, of the same sign.
  have hA : ((ContinuousLinearEquiv.unitsEquiv ℝ (Fin k → ℝ) A⁻¹ : (Fin k → ℝ) ≃L[ℝ] _) :
      (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det = (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det⁻¹ := by
    -- In the group of continuous linear automorphisms, the inverse is `symm`.
    rw [map_inv]
    exact ContinuousLinearEquiv.det_coe_symm (ContinuousLinearEquiv.unitsEquiv ℝ (Fin k → ℝ) A)
  rw [hA]
  simp [sign_apply]

end TauCeti
