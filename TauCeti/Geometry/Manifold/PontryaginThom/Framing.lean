/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Geometry.Manifold.PontryaginThom.Degree
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue

/-!
# Changing the framing of a Pontryagin–Thom collapse

Let `τ : S × ℝᵏ → Q` be a tube around a compact core `S`, and let `A` be a linear automorphism of
`ℝᵏ`. Changing the framing by `A` gives the tube `(x, v) ↦ τ (x, A v)` around the same core
(`TauCeti.IsFramedTube.comp_prodUnitsHomeomorph`). Its Pontryagin–Thom collapse sends `τ (x, v)`
to `A⁻¹ v` instead of `v`, so it is the collapse of `τ` followed by the extension of `A⁻¹` to the
one-point compactification `OnePoint ℝᵏ`
(`TauCeti.pontryaginThomCollapse_comp_prodUnitsHomeomorph_const`). Read on the sphere
`Sᵏ ≅ OnePoint ℝᵏ`, the extension of a linear automorphism `A` is the homeomorphism
`ContinuousLinearEquiv.sphereHomeomorph A s₀` of `Sᵏ`, and the collapse onto the sphere of the
reframed tube is the collapse of `τ` followed by the homeomorphism of `A⁻¹`
(`TauCeti.pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const`).

The homeomorphism of `Sᵏ` induced by `A` has degree `sign (det A)`
(`ContinuousLinearEquiv.degree_sphereHomeomorph`), for any orientation of the sphere used on both
sides. Its only preimage of the image of the origin is that point, and around it the homeomorphism
reads in the chart `ℝᵏ ⊆ OnePoint ℝᵏ` as `A` itself, whose local index is the sign of its
determinant (`TauCeti.HomologicalOrientation.localIndex_eq_sign_det`). Since the degree is
multiplicative, composing any map into `Sᵏ` with this homeomorphism multiplies its degree by
`sign (det A)` (`ContinuousLinearEquiv.degree_sphereHomeomorph_comp`).

Hence the degree of the collapse along a map `σ : M → Q` from a compact oriented `k`-manifold,
the intersection number of `σ` with the framed core, depends on the framing only through its
orientation: changing the framing by `A` multiplies it by `sign (det A)`
(`TauCeti.degree_pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const`). In particular,
reversing one vector of the framing reverses the degree, and a change of framing preserving the
orientation of `ℝᵏ` leaves it unchanged. For instance, the collapse of a framed point of a
compact oriented `k`-manifold has degree `±1`
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_one_or_eq_neg_one`), and reversing one
vector of its framing exchanges the two signs.

## Main definitions

* `ContinuousLinearEquiv.sphereHomeomorph A s₀`: the homeomorphism of `Sᵏ = OnePoint ℝᵏ` induced
  by a linear automorphism `A` of `ℝᵏ`.

## Main results

* `ContinuousLinearEquiv.degree_sphereHomeomorph`: it has degree `sign (det A)`.
* `ContinuousLinearEquiv.degree_sphereHomeomorph_comp`: composing with it multiplies degrees by
  `sign (det A)`.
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

namespace ContinuousLinearEquiv

variable {k : ℕ}

/-- The **homeomorphism of the sphere induced by a linear automorphism** `A` of `ℝᵏ`: the extension
of `A` to the one-point compactification `OnePoint ℝᵏ`, read on the sphere `Sᵏ` through the
homeomorphism `TauCeti.onePointHomeomorphSphere k s₀` sending `∞` to `s₀`. It fixes `s₀`. -/
def sphereHomeomorph (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
  (TauCeti.onePointHomeomorphSphere k s₀).symm.trans
    (A.toHomeomorph.onePointCongr.trans (TauCeti.onePointHomeomorphSphere k s₀))

/-- Read through `OnePoint ℝᵏ ≃ₜ Sᵏ`, the homeomorphism of the sphere induced by `A` is the
extension of `A` to the one-point compactification. -/
@[simp]
theorem sphereHomeomorph_onePointHomeomorphSphere (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (x : OnePoint (Fin k → ℝ)) :
    A.sphereHomeomorph s₀ (TauCeti.onePointHomeomorphSphere k s₀ x) =
      TauCeti.onePointHomeomorphSphere k s₀ (OnePoint.map A x) := by
  simp [sphereHomeomorph]

/-- The homeomorphism of the sphere induced by `A` is the identity when `k = 0`: then `ℝᵏ` is a
point, and `A` is the identity. -/
private theorem sphereHomeomorph_of_fin_zero (A : (Fin 0 → ℝ) ≃L[ℝ] (Fin 0 → ℝ))
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :
    (A.sphereHomeomorph s₀ : C(sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)) = ContinuousMap.id _ := by
  ext1 y
  obtain ⟨x, rfl⟩ := (TauCeti.onePointHomeomorphSphere 0 s₀).surjective y
  -- On the point `ℝ⁰`, the automorphism `A` fixes every vector.
  have hA : (OnePoint.map A x : OnePoint (Fin 0 → ℝ)) = x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe v => simp [Subsingleton.elim (A v) v]
  simp [hA]

/-- The determinant of a linear automorphism of `ℝ⁰` is `1`. -/
private theorem det_coe_of_fin_zero (A : (Fin 0 → ℝ) ≃L[ℝ] (Fin 0 → ℝ)) :
    (A : (Fin 0 → ℝ) →L[ℝ] (Fin 0 → ℝ)).det = 1 :=
  LinearMap.det_eq_one_of_subsingleton _

variable (o : TauCeti.HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
  (EuclideanSpace ℝ (Fin k)) k)

/-- **The homeomorphism of the sphere induced by a linear automorphism `A` of `ℝᵏ` has degree
`sign (det A)`**, for any orientation of `Sᵏ` used on both sides. -/
theorem degree_sphereHomeomorph (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    o.degree o finrank_euclideanSpace_fin (A.sphereHomeomorph s₀ : C(_, _)) =
      SignType.sign (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) := ⟨s₀⟩
    rw [sphereHomeomorph_of_fin_zero, det_coe_of_fin_zero, o.degree_id, _root_.sign_one,
      SignType.coe_one]
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by rw [Fintype.card_fin]; omega)
  -- The chart `j : ℝᵏ → Sᵏ` of the complement of `s₀`, through `OnePoint ℝᵏ ≃ₜ Sᵏ`, in which the
  -- homeomorphism of `A` reads as `B`, the automorphism `A` of the Euclidean space `ℝᵏ`.
  set e := EuclideanSpace.equiv (Fin k) ℝ
  set j : EuclideanSpace ℝ (Fin k) → sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    fun z ↦ TauCeti.onePointHomeomorphSphere k s₀ (e z : OnePoint (Fin k → ℝ))
  have hj : IsOpenEmbedding j :=
    ((TauCeti.onePointHomeomorphSphere k s₀).isOpenEmbedding.comp isOpenEmbedding_coe).comp
      e.toHomeomorph.isOpenEmbedding
  set B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) := (e.trans A).trans e.symm
  have hBj (z : EuclideanSpace ℝ (Fin k)) : A.sphereHomeomorph s₀ (j z) = j (B z) := by
    simp [j, B]
  -- The only point sent to `j 0` is `j 0` itself.
  have hj0 : A.sphereHomeomorph s₀ (j 0) = j 0 := by rw [hBj, map_zero]
  have hfib : (A.sphereHomeomorph s₀ : C(_, _)) ⁻¹' {j 0} = {j 0} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, ContinuousMap.coe_ofClass]
    rw [← hj0, (A.sphereHomeomorph s₀).injective.eq_iff, hj0]
  -- The degree is the local index at `j 0`, which is computed in the chart `j`.
  rw [← o.localDegree_eq_degree o _ finrank_euclideanSpace_fin
      (A.sphereHomeomorph s₀).isProperMap (j 0),
    o.localDegree_eq_localIndex o _ finrank_euclideanSpace_fin _ hfib,
    ← o.localIndex_comap o finrank_euclideanSpace_fin hj hj
      (f := (B : C(EuclideanSpace ℝ (Fin k), EuclideanSpace ℝ (Fin k)))) (x := 0)
      (Filter.Eventually.of_forall hBj)]
  -- In the chart, the map is the linear automorphism `B`, conjugate to `A`.
  have hdet : (B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).det =
      (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det :=
    LinearMap.det_conj (A : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) e.symm.toLinearEquiv
  rw [← hdet]
  exact (o.comap hj).localIndex_eq_sign_det finrank_euclideanSpace_fin
    (B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).hasFDerivAt
    (LinearEquiv.isUnit_det' B.toLinearEquiv).ne_zero

/-- **Composing with the homeomorphism of the sphere induced by `A` multiplies degrees by
`sign (det A)`.** For a proper map `g : M → Sᵏ` from an oriented `k`-manifold, the degree of
`g` followed by the homeomorphism of `Sᵏ` induced by a linear automorphism `A` of `ℝᵏ` is
`sign (det A)` times the degree of `g`. -/
theorem degree_sphereHomeomorph_comp {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (o₀ : TauCeti.HomologicalOrientation M E k) (hE : Module.finrank ℝ E = k)
    (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    {g : C(M, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)} (hg : IsProperMap g) :
    o₀.degree o hE ((A.sphereHomeomorph s₀ : C(_, _)).comp g) =
      SignType.sign (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det * o₀.degree o hE g := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [sphereHomeomorph_of_fin_zero, ContinuousMap.id_comp, det_coe_of_fin_zero, _root_.sign_one,
      SignType.coe_one, one_mul]
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by rw [Fintype.card_fin]; omega)
  rw [o₀.degree_comp o o hE finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    (A.sphereHomeomorph s₀).isProperMap hg, degree_sphereHomeomorph o A s₀]

end ContinuousLinearEquiv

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
  ext1 m
  by_cases hm : m ∈ range τ
  · obtain ⟨⟨x, v⟩, rfl⟩ := hm
    rw [pontryaginThomCollapse_comp_prodUnitsHomeomorph_apply hτ, Function.comp_apply,
      pontryaginThomCollapse_apply hτ, map_some]
  · -- The reframed tube has the same image as `τ`.
    have hm' : m ∉ range (τ ∘ prodUnitsHomeomorph (fun _ : S ↦ A) continuous_const) := by
      rwa [range_comp, (prodUnitsHomeomorph _ continuous_const).surjective.range_eq, image_univ]
    rw [pontryaginThomCollapse_of_notMem_range hm', Function.comp_apply,
      pontryaginThomCollapse_of_notMem_range hm, map_infty]

variable {k : ℕ} [CompactSpace S] [T2Space Q] {τ : S × (Fin k → ℝ) → Q}

/-- **The collapse onto the sphere of a reframed tube.** The collapse onto `Sᵏ` of the tube
`(x, v) ↦ τ (x, A v)` is the collapse of `τ` followed by the homeomorphism of `Sᵏ` induced by
`A⁻¹`. -/
theorem pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const (hτ : IsOpenEmbedding τ)
    (A : ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ))ˣ) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    pontryaginThomSphereMap
        (hτ.comp (prodUnitsHomeomorph (fun _ : S ↦ A) continuous_const).isOpenEmbedding) s₀ =
      ((ContinuousLinearEquiv.unitsEquiv ℝ (Fin k → ℝ) A⁻¹).sphereHomeomorph s₀ : C(_, _)).comp
        (pontryaginThomSphereMap hτ s₀) := by
  -- The automorphism `unitsEquiv A⁻¹` is the unit `A⁻¹` itself, as a function.
  have hA : ⇑(ContinuousLinearEquiv.unitsEquiv ℝ (Fin k → ℝ) A⁻¹) =
      ⇑(↑A⁻¹ : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) :=
    funext (ContinuousLinearEquiv.unitsEquiv_apply ℝ (Fin k → ℝ) A⁻¹)
  ext1 m
  simp only [ContinuousMap.comp_apply, coe_pontryaginThomSphereMap,
    ContinuousMap.coe_ofClass, Function.comp_apply,
    pontryaginThomCollapse_comp_prodUnitsHomeomorph_const hτ.injective,
    ContinuousLinearEquiv.sphereHomeomorph_onePointHomeomorphSphere, hA]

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
    ContinuousLinearEquiv.degree_sphereHomeomorph_comp o' o hE _ _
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
