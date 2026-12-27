/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Isolating
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.LocalHomology.DirectionDegree
import TauCeti.AlgebraicTopology.Sphere.PointedMap
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Topology.Homotopy.Extension.Ball

/-!
# Removing zeros of total local degree zero

Let `f : E → E` be a continuous self-map of a Euclidean space of dimension at least three, without
zeros on the boundary sphere of a closed ball. The zeros of `f` in the ball can be removed by
changing `f` inside the ball only if they cancel algebraically, that is, if the local degree of `f`
at `0` on the open ball vanishes. This file proves that the condition is also sufficient
(`TauCeti.HomologicalOrientation.localDegree_restrict_ball_eq_zero_iff`): the local degree is the
degree of the direction map `f / ‖f‖` on the boundary sphere, a self-map of a sphere of dimension at
least two is null-homotopic exactly when its degree is zero (Hopf), and a null-homotopic map of the
boundary sphere extends over the ball.

If `f` has finitely many zeros in the ball, the condition is that their local indices sum to zero
(`TauCeti.HomologicalOrientation.sum_localIndex_eq_zero_iff`). For instance two nondegenerate zeros
at which the derivatives of `f` have determinants of opposite signs can be removed together.

## Main results

* `TauCeti.HomologicalOrientation.degree_eq_zero_iff_nullhomotopic`: a self-map of `Sⁿ⁺²` has degree
  zero exactly when it is null-homotopic.
* `TauCeti.HomologicalOrientation.localDegree_restrict_ball_eq_zero_iff`: a map without zeros on the
  boundary sphere of a ball agrees outside the open ball with a map without zeros on the closed ball
  exactly when its local degree at `0` on the open ball is zero.
* `TauCeti.HomologicalOrientation.sum_localIndex_eq_zero_iff`: the same criterion as a sum of local
  indices.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §6–7 (the index of a zero, and Hopf's theorem that maps to a sphere are classified by degree).
* H. Hopf, *Vektorfelder in `n`-dimensionalen Mannigfaltigkeiten*, Math. Ann. 96 (1927), 225–249.
-/

public section

noncomputable section

open Metric Module Set TopologicalSpace

namespace TauCeti

namespace HomologicalOrientation

variable {n : ℕ}

/-- **Hopf's theorem in degree zero.** A self-map of the sphere `Sⁿ⁺²` has degree zero exactly when
it is null-homotopic. -/
theorem degree_eq_zero_iff_nullhomotopic
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1)
      (EuclideanSpace ℝ (Fin (n + 2))) (n + 2))
    (u : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1)) :
    o.degree o finrank_euclideanSpace_fin u = 0 ↔ u.Nullhomotopic := by
  have := simplyConnectedSpace_sphere_euclideanSpace (n := n + 2) (by omega)
  have hconst (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1) :
      ContinuousMap.singularHomologyMap ℤ (n + 2)
        (ContinuousMap.const (sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1) y) = 0 :=
    congrArg ModuleCat.Hom.hom
      (singularHomologyFunctor_map_const_eq_zero (ModuleCat.of ℤ ℤ) y (by omega : n + 2 ≠ 0))
  -- By the Hurewicz theorem `u` is null-homotopic exactly when it is zero on homology.
  have hnull : u.Nullhomotopic ↔ ContinuousMap.singularHomologyMap ℤ (n + 2) u = 0 :=
    ⟨fun ⟨y, hy⟩ ↦ (ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ (n + 2) hy).trans
        (hconst y),
      fun h ↦ ⟨u (sphereNorthPole (n + 2)), (ContinuousMap.homotopicRel_of_singularHomologyMap_eq
        (fun k hk ↦ subsingleton_homotopyGroup_sphere_of_lt (n := n + 2) (by simp)
          (by simpa using hk) _) rfl (ContinuousMap.const_apply _ _)
        (h.trans (hconst _).symm)).homotopic⟩⟩
  rw [hnull]
  -- `u` acts on the integral homology `ℤ` of the sphere by multiplication by its degree.
  have hu := o.singularHomologyMap_eq_degree_smul finrank_euclideanSpace_fin u
  constructor
  · intro h
    ext x
    obtain ⟨y, rfl⟩ := (uliftIntHomologyIso (TopCat.of _) (n + 2)).toLinearEquiv.surjective x
    refine (homologyMap_apply_eq_zero_iff_uliftIntHomologyIso_hom (TopCat.ofHom u) (n + 2) y).1 ?_
    rw [h] at hu
    exact (hu y).trans (zero_smul ℤ _)
  · intro h
    have h₀ := (homologyMap_apply_eq_zero_iff_uliftIntHomologyIso_hom (TopCat.ofHom u) (n + 2)
      (o.fundamentalClass finrank_euclideanSpace_fin)).2 (LinearMap.congr_fun h _)
    refine (o.fundamentalClassEquiv finrank_euclideanSpace_fin).injective ?_
    rw [fundamentalClassEquiv_apply, map_zero]
    exact (hu _).symm.trans h₀

/-- The space `ℝⁿ⁺³`. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 2 + 1))

/-- A nowhere zero modification: given an extension `G` over the closed unit ball of the direction
map of `f` on the sphere of radius `r` about `p`, the map `f` can be changed inside the ball to a
map without zeros there. -/
private theorem exists_ne_zero_of_extension {f : C(𝔼, 𝔼)} {p : 𝔼} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ sphere p r, f z ≠ 0) (G : C(closedBall (0 : 𝔼) 1, sphere (0 : 𝔼) 1))
    (hG : ∀ v : sphere (0 : 𝔼) 1, (G ⟨v, sphere_subset_closedBall v.property⟩ : 𝔼) =
      NormedSpace.normalize (f (p + r • (v : 𝔼)))) :
    ∃ g : C(𝔼, 𝔼), (∀ z ∈ closedBall p r, g z ≠ 0) ∧ ∀ z ∉ ball p r, g z = f z := by
  -- On the closed ball take `G`, scaled by a positive function equal to `‖f‖` on the sphere.
  let π : C(𝔼, closedBall (0 : 𝔼) 1) :=
    ⟨fun z ↦ ⟨centeredRadialRetraction 0 1 (r⁻¹ • (z - p)),
      centeredRadialRetraction_mem_closedBall zero_le_one _⟩,
      ((lipschitzWith_centeredRadialRetraction zero_le_one).continuous.comp
        (by fun_prop)).subtype_mk _⟩
  let A : C(𝔼, 𝔼) := ⟨fun z ↦ (‖f z‖ + (r - dist z p)) • (G (π z) : 𝔼), by fun_prop⟩
  have hA (z : 𝔼) (hz : dist z p = r) : A z = f z := by
    have hv : r⁻¹ • (z - p) ∈ sphere (0 : 𝔼) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, ← dist_eq_norm, hz, Real.norm_of_nonneg
        (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
    have hπ : π z = ⟨r⁻¹ • (z - p), sphere_subset_closedBall hv⟩ :=
      Subtype.ext (centeredRadialRetraction_of_mem_closedBall (sphere_subset_closedBall hv))
    have hGz := hG ⟨_, hv⟩
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel] at hGz
    simp only [A, ContinuousMap.coe_mk, hπ, hGz, hz, sub_self, add_zero]
    exact NormedSpace.norm_smul_normalize _
  refine ⟨⟨fun z ↦ if dist z p ≤ r then A z else f z, A.continuous.if_le f.continuous
    (by fun_prop) continuous_const hA⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hz' : dist z p ≤ r := hz
    have hpos : 0 < ‖f z‖ + (r - dist z p) := by
      rcases hz'.eq_or_lt with h | h
      · simpa [h] using hf z h
      · linarith [norm_nonneg (f z)]
    simpa [hz', A, hpos.ne'] using ne_zero_of_mem_unit_sphere (G (π z))
  · rcases (le_of_not_gt fun h ↦ hz h : r ≤ dist z p).eq_or_lt with h | h
    · simpa [h.symm] using hA z h.symm
    · simp [not_le.2 h]

/-- The dimension is written `n + 3` here, as in the classification of maps of spheres. -/
private theorem localDegree_restrict_ball_eq_zero_iff_aux
    (o : HomologicalOrientation 𝔼 𝔼 (n + 2 + 1))
    {f : C(𝔼, 𝔼)} {p : 𝔼} {r : ℝ} (hr : 0 < r) (hf : ∀ z ∈ sphere p r, f z ≠ 0) :
    (o.comap (⟨ball p r, isOpen_ball⟩ : Opens 𝔼).isOpenEmbedding').localDegree o
        finrank_euclideanSpace_fin (f.restrict (⟨ball p r, isOpen_ball⟩ : Opens 𝔼)) 0 = 0 ↔
      ∃ g : C(𝔼, 𝔼), (∀ z ∈ closedBall p r, g z ≠ 0) ∧ ∀ z ∉ ball p r, g z = f z := by
  have := simplyConnectedSpace_sphere_euclideanSpace (n := n + 2) (by omega)
  have : Fact (finrank ℝ 𝔼 = n + 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨oS⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := sphere (0 : 𝔼) 1) (E := EuclideanSpace ℝ (Fin (n + 2))) finrank_euclideanSpace_fin
  -- The radial retraction `ρ` onto the closed ball moves all zeros of `f ∘ ρ` into the open ball.
  let ρ : C(𝔼, 𝔼) := ⟨centeredRadialRetraction p r,
    (lipschitzWith_centeredRadialRetraction hr.le).continuous⟩
  have hρ (z : 𝔼) (hz : z ∈ closedBall p r) : ρ z = z :=
    centeredRadialRetraction_of_mem_closedBall hz
  have hρs (z : 𝔼) (hz : r ≤ dist z p) : ρ z ∈ sphere p r := by
    rw [mem_sphere]
    exact (dist_centeredRadialRetraction hr.le z).trans (min_eq_right hz)
  have hv (v : sphere (0 : 𝔼) 1) : p + r • (v : 𝔼) ∈ sphere p r := by
    simp [norm_smul, abs_of_pos hr]
  let u : C(sphere (0 : 𝔼) 1, sphere (0 : 𝔼) 1) :=
    normalizeToSphere (fun v ↦ f (p + r • (v : 𝔼))) (by fun_prop) fun v ↦ hf _ (hv v)
  -- So the local degree on the ball is the degree of the direction map `u` on the boundary.
  have key : (o.comap (⟨ball p r, isOpen_ball⟩ : Opens 𝔼).isOpenEmbedding').localDegree o
      finrank_euclideanSpace_fin (f.restrict (⟨ball p r, isOpen_ball⟩ : Opens 𝔼)) 0 =
        oS.degree oS finrank_euclideanSpace_fin u := by
    have hres : f.restrict (⟨ball p r, isOpen_ball⟩ : Opens 𝔼) =
        (f.comp ρ).restrict (⟨ball p r, isOpen_ball⟩ : Opens 𝔼) := by
      ext1 z
      exact congrArg f (hρ z (ball_subset_closedBall z.property)).symm
    rw [hres, o.localDegree_restrict_eq_localDegree o _ finrank_euclideanSpace_fin fun z hz ↦ ?_]
    · refine o.localDegree_eq_degree_of_forall_sphere_eq oS hr
        (fun z hz ↦ hf (ρ z) (hρs z (by rwa [dist_eq_norm]))) fun v ↦ ?_
      rw [ContinuousMap.comp_apply, hρ _ (sphere_subset_closedBall (hv v))]
      exact coe_normalizeToSphere_apply _ _ _ v
    · by_contra h
      exact hf (ρ z) (hρs z (le_of_not_gt fun hlt ↦ h hlt)) hz
  rw [key, oS.degree_eq_zero_iff_nullhomotopic,
    ContinuousMap.nullhomotopic_iff_exists_extension_closedBall]
  constructor
  · rintro ⟨G, hG⟩
    exact exists_ne_zero_of_extension hr hf G fun v ↦
      (congrArg Subtype.val (hG v)).trans (coe_normalizeToSphere_apply _ _ _ v)
  · rintro ⟨g, hg, hgf⟩
    -- The direction map of `g` extends `u` over the ball.
    have hv' (v : closedBall (0 : 𝔼) 1) : p + r • (v : 𝔼) ∈ closedBall p r := by
      have := mem_closedBall_zero_iff.1 v.property
      simpa [norm_smul, abs_of_pos hr] using mul_le_of_le_one_right hr.le this
    refine ⟨normalizeToSphere (fun v ↦ g (p + r • (v : 𝔼))) (by fun_prop) fun v ↦ hg _ (hv' v),
      fun v ↦ Subtype.ext ?_⟩
    have h : g (p + r • (v : 𝔼)) = f (p + r • (v : 𝔼)) := hgf _ fun h ↦ (mem_ball.1 h).ne (hv v)
    simp only [u, coe_normalizeToSphere_apply, h]

/-- **Zeros of total local degree zero can be removed.** Let `f` be a continuous self-map of a
Euclidean space of dimension at least three, without zeros on the boundary sphere of the ball of
radius `r > 0` about `p`. Then the local degree of `f` at `0` on the open ball vanishes exactly when
some continuous map agrees with `f` outside the open ball and has no zeros on the closed ball. -/
theorem localDegree_restrict_ball_eq_zero_iff {d : ℕ} (hd : 3 ≤ d)
    (o : HomologicalOrientation (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) d)
    {f : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (hf : ∀ z ∈ sphere p r, f z ≠ 0) :
    (o.comap (⟨ball p r, isOpen_ball⟩ : Opens _).isOpenEmbedding').localDegree o
        finrank_euclideanSpace_fin (f.restrict (⟨ball p r, isOpen_ball⟩ : Opens _)) 0 = 0 ↔
      ∃ g : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)),
        (∀ z ∈ closedBall p r, g z ≠ 0) ∧ ∀ z ∉ ball p r, g z = f z := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 + 1 := ⟨d - 3, by omega⟩
  exact o.localDegree_restrict_ball_eq_zero_iff_aux hr hf

/-- **Zeros whose local indices cancel can be removed.** Let `f` be a continuous self-map of a
Euclidean space of dimension at least three, without zeros on the boundary sphere of the ball of
radius `r > 0` about `p` and with finitely many zeros in the open ball. Then the local indices of
these zeros sum to zero exactly when some continuous map agrees with `f` outside the open ball and
has no zeros on the closed ball. -/
theorem sum_localIndex_eq_zero_iff {d : ℕ} (hd : 3 ≤ d)
    (o : HomologicalOrientation (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) d)
    {f : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (hf : ∀ z ∈ sphere p r, f z ≠ 0)
    (hfin : (f ⁻¹' {0} ∩ ball p r).Finite) :
    ∑ z ∈ hfin.toFinset, o.localIndex o f z = 0 ↔
      ∃ g : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)),
        (∀ z ∈ closedBall p r, g z ≠ 0) ∧ ∀ z ∉ ball p r, g z = f z := by
  rw [← o.localDegree_restrict_ball_eq_zero_iff hd hr hf]
  exact iff_of_eq (congrArg (· = 0) (o.localDegree_restrict_eq_sum_localIndex o
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    (U := (⟨ball p r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d)))) hfin).symm)

end HomologicalOrientation

end TauCeti
