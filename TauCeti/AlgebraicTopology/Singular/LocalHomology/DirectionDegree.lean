/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Topology.Homotopy.PuncturedStarConvex

/-!
# The local degree at an isolated zero is the degree of the boundary direction map

Let `E` be a real inner product space of dimension `n + 1 ≥ 2`, oriented by a homological
orientation `o` used on source and target, and let `f : E → E` be continuous with no zero outside
the open ball of radius `r > 0` about `p`. The fibre of `f` over `0` is then compact, so `f` has a
homological local degree at `0` (`TauCeti.HomologicalOrientation.localDegree`). On the other hand
the values of `f` on the boundary sphere of the ball give the **direction map**
`u : Sⁿ → Sⁿ`, `u v = f (p + r v) / ‖f (p + r v)‖`, of the unit sphere `Sⁿ` of `E`, which has a
degree (`TauCeti.HomologicalOrientation.degree`) for every orientation of `Sⁿ` used on source and
target. These agree
(`TauCeti.HomologicalOrientation.localDegree_eq_degree_of_forall_sphere_eq`):

`localDegree f 0 = deg u`.

So in every dimension at least two the local degree is read off on any sphere enclosing the
zero set as the degree of the direction of `f` there. Neither side depends on the orientations,
since the same orientation is used on source and target. In dimension two this is the winding
number of the boundary loop (`TauCeti.HomologicalOrientation.localDegree_eq_degree_toBasedLoop`).
The unit sphere of a one-dimensional space is disconnected, and there the local degree is read off
from the two ends instead (`ContinuousMap.two_mul_fixedPointIndex_eq_sign_sub_sign` for the
fixed-point index).

## Proof

The map `f` is deformed through maps whose zeros stay in a bounded set, along which the local
degree is constant (`TauCeti.HomologicalOrientation.localDegree_eq_of_homotopy_of_norm_le`), to the
cone over its direction map
(`TauCeti.HomologicalOrientation.localDegree_eq_localDegree_sphereCone`):

1. precomposing with the radial retraction onto the closed ball pushes the values of `f` outside
   the ball onto its boundary sphere;
2. outside the ball this map is a positive multiple of the cone `z ↦ ‖z - p‖ u((z - p) / ‖z - p‖)`
   over the direction map (`TauCeti.HomologicalOrientation.localDegree_eq_of_eq_smul`);
3. translating the vertex of the cone from `p` to `0`.

The cone `C` over `u` with vertex `0` maps `E ∖ {0}` to itself, and radial projection onto the
unit sphere carries it to `u`. The local homology `Hₙ₊₁(E, E ∖ {0})` is identified with
`Hₙ(Sⁿ)` by the connecting morphism of the pair and radial projection
(`TauCeti.singularHomologyComplSingletonIso`), and by naturality of the connecting morphism this
identification carries the action of `C` on local homology to the action of `u` on `Hₙ(Sⁿ)`, which
is multiplication by the degree of `u`
(`TauCeti.HomologicalOrientation.singularHomologyMap_eq_degree_smul`). So `C` acts on the local
homology at `0` by the degree of `u`, and its local degree at its only zero is the degree of `u`.

## Main results

* `TauCeti.HomologicalOrientation.localDegree_eq_degree_of_forall_sphere_eq`: the local degree at
  `0` of a map without zeros outside a ball is the degree of its direction map on the boundary
  sphere.
* `TauCeti.HomologicalOrientation.localDegree_eq_localDegree_sphereCone`: in any
  finite-dimensional real normed space, a map without zeros outside a ball has the same local degree
  at `0` as the cone over its direction map on the boundary sphere.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter IV, §5 and Chapter VIII, §4
  (the degree of maps of spheres and the local degree).
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §6 (the index of an isolated zero as the degree of the direction map on a small sphere).
-/

public section

noncomputable section

open CategoryTheory Metric Module Set Topology
open scoped unitInterval

namespace TauCeti

namespace HomologicalOrientation

/-! ### Deforming a map to the cone over its direction map -/

section Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- **A map is deformed to the cone over its direction map.** Let `f : E → E` be continuous with no
zero at distance at least `r > 0` from `p`, let `u` be its direction map on the sphere of radius `r`
about `p`, `v ↦ f (p + r v) / ‖f (p + r v)‖`, and let `C` be the cone `z ↦ ‖z‖ u(z / ‖z‖)` over
`u` (`TauCeti.sphereCone`). Then `f` and `C` have the same local degree at `0`. -/
theorem localDegree_eq_localDegree_sphereCone (o : HomologicalOrientation E E n)
    (hE : finrank ℝ E = n) {f : C(E, E)} {p : E} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z, r ≤ ‖z - p‖ → f z ≠ 0) {u : sphere (0 : E) 1 → sphere (0 : E) 1}
    (hu : ∀ v, (u v : E) = NormedSpace.normalize (f (p + r • (v : E))))
    {C : C(E, E)} (hC : ⇑C = sphereCone fun v ↦ (u v : E)) :
    o.localDegree o hE f 0 = o.localDegree o hE C 0 := by
  rcases subsingleton_or_nontrivial E with _ | _
  · obtain rfl : f = C := ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _
    rfl
  obtain ⟨e⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hπ : Continuous (centeredRadialRetraction p r) :=
    (lipschitzWith_centeredRadialRetraction hr.le).continuous
  -- Pushing the points outside the ball radially onto its boundary sphere keeps them outside the
  -- open ball, where `f` has no zero.
  let f₁ : C(E, E) := f.comp ⟨centeredRadialRetraction p r, hπ⟩
  let H₁ : f.Homotopy f₁ :=
    { toFun q := f (q.2 + (q.1 : ℝ) • (centeredRadialRetraction p r q.2 - q.2))
      continuous_toFun := f.continuous.comp (by fun_prop)
      map_zero_left z := by simp
      map_one_left z := by simp [f₁] }
  -- The cone over `u` with vertex `p`, and its translation to the cone with vertex `0`.
  let Cp : C(E, E) := C.comp ⟨fun z ↦ z - p, by fun_prop⟩
  let H₃ : Cp.Homotopy C :=
    { toFun q := C (q.2 - (1 - (q.1 : ℝ)) • p)
      continuous_toFun := C.continuous.comp (by fun_prop)
      map_zero_left z := by simp [Cp]
      map_one_left z := by simp }
  calc o.localDegree o hE f 0 = o.localDegree o hE f₁ 0 :=
        o.localDegree_eq_of_homotopy_of_norm_le o hE hE H₁ (‖p‖ + r) fun ⟨t, z⟩ htz ↦
          not_lt.1 fun hz ↦ hf _ (le_norm_add_smul_centeredRadialRetraction_sub
            (by linarith [norm_sub_norm_le z p]) t.property.1 t.property.2) htz
    _ = o.localDegree o hE Cp 0 := by
        refine o.localDegree_eq_of_eq_smul o hE hE (‖p‖ + r) fun z hz ↦ ?_
        -- Outside the ball, `f₁` is a positive multiple of the cone with vertex `p`.
        have hw : r < ‖z - p‖ := by linarith [norm_sub_norm_le z p]
        have hw0 : z - p ≠ 0 := norm_pos_iff.1 (hr.trans hw)
        set d := sphereDirection e (z - p)
        have hπz : centeredRadialRetraction p r z = p + r • (d : E) := by
          rw [centeredRadialRetraction_of_le_dist (by rw [dist_eq_norm]; exact hw.le),
            dist_eq_norm, coe_sphereDirection_of_ne_zero e hw0, NormedSpace.normalize, smul_smul,
            div_eq_mul_inv]
        have hne : f (p + r • (d : E)) ≠ 0 := hf _ (by
          simp [norm_smul, abs_of_pos hr, norm_eq_of_mem_sphere d])
        refine ⟨by simpa [f₁, hπz] using hne, ‖z - p‖ * ‖f (p + r • (d : E))‖⁻¹,
          mul_pos (hr.trans hw) (inv_pos.2 (norm_pos_iff.2 hne)), ?_⟩
        simp only [Cp, f₁, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hC,
          sphereCone_eq_norm_smul_sphereDirection e, hu, hπz,
          NormedSpace.normalize, smul_smul, d]
    _ = o.localDegree o hE C 0 :=
        o.localDegree_eq_of_homotopy_of_norm_le o hE hE H₃ ‖p‖ fun ⟨t, z⟩ htz ↦ by
          have hz : z = (1 - (t : ℝ)) • p := sub_eq_zero.1 <|
            (sphereCone_eq_zero_iff fun v ↦ norm_eq_of_mem_sphere (u v)).1 (hC ▸ htz)
          rw [hz, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.property.2)]
          exact mul_le_of_le_one_left (norm_nonneg p) (by linarith [t.property.1])

end Normed

/-! ### Cones over maps of the unit sphere -/

section Sphere

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cone `z ↦ ‖z‖ u(z / ‖z‖)` over a map `u` of the unit sphere (`TauCeti.sphereCone`), as a
continuous map. -/
private def cone (u : C(sphere (0 : E) 1, sphere (0 : E) 1)) : C(E, E) :=
  ⟨sphereCone fun v ↦ (u v : E), continuous_sphereCone (continuous_subtypeVal.comp u.continuous)
    (c := 1) fun v ↦ (norm_eq_of_mem_sphere (u v)).le⟩

private theorem cone_apply (u : C(sphere (0 : E) 1, sphere (0 : E) 1)) (e : sphere (0 : E) 1)
    (z : E) : cone u z = ‖z‖ • (u (sphereDirection e z) : E) :=
  sphereCone_eq_norm_smul_sphereDirection e z

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- Radial projection onto the unit sphere carries the cone over `u` to `u`. -/
private theorem snd_ofSubsetMap_cone_comp_complSingletonHomotopyEquivSphere
    (u : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (h : cone u ⁻¹' {0} ⊆ {0}) :
    TopPair.Hom.snd (TopPair.ofSubsetMap (X := TopCat.of E) (Y := TopCat.of E)
        (TopCat.ofHom (cone u)) (B := {0}ᶜ) (B' := {0}ᶜ)
        ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h))) ≫
      TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E)).toFun =
      TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E)).toFun ≫ TopCat.ofHom u := by
  ext z
  -- The subspace of `TopPair.ofSubset` is the subtype only after unfolding the pair.
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  refine (coe_complSingletonHomotopyEquivSphere_apply 0 _).trans ?_
  erw [TopPair.ofSubsetMap_snd_apply]
  have hz : (z.val : E) ≠ 0 := z.property
  -- Any point of the sphere serves as the value of `sphereDirection` at the origin.
  set e := (complSingletonHomotopyEquivSphere (0 : E)).toFun z
  have hρ : (complSingletonHomotopyEquivSphere (0 : E)).toFun z = sphereDirection e (z.val : E) :=
    Subtype.ext ((coe_complSingletonHomotopyEquivSphere_apply 0 z).trans (by
      rw [coe_sphereDirection_of_ne_zero e hz, sub_zero, NormedSpace.normalize]))
  simp only [TopCat.hom_ofHom, sub_zero, cone_apply u e, norm_smul, norm_norm,
    norm_eq_of_mem_sphere, mul_one, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz), one_smul]
  exact congrArg (fun v ↦ (u v : E)) hρ.symm

/-- The cone over `u` acts on the local homology `Hₙ₊₁(E, E ∖ {0}; ℤ)` by multiplication by the
degree of `u`: read through the connecting morphism and radial projection, it is the action of `u`
on `Hₙ(Sⁿ; ℤ)`. -/
private theorem localHomologyMap_cone [NeZero n]
    (oS : HomologicalOrientation (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin n)) n)
    (u : C(sphere (0 : E) 1, sphere (0 : E) 1)) (h : cone u ⁻¹' {0} ⊆ {0}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (cone u) h (n + 1) =
      oS.degree oS finrank_euclideanSpace_fin u • 𝟙 _ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  have := connectedSpace_sphere (E := E) (m + 1)
  have := Module.finite_of_finrank_eq_succ (Fact.out : finrank ℝ E = m + 1 + 1)
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let e := singularHomologyComplSingletonIso R (OpenPartialHomeomorph.refl E)
    (OpenPartialHomeomorph.mem_refl_source (0 : E)) (m + 1)
  have key : localHomologyMap R (cone u) h (m + 1 + 1) ≫ e.hom =
      e.hom ≫ (reducedSingularHomologyFunctor R (m + 1)).map (TopCat.ofHom u) := by
    simp only [e, singularHomologyComplSingletonIso_hom,
      singularHomologyComplSingletonIsoOfChart_refl, Iso.refl_hom]
    -- The identity chart sends `0` to `0` only after unfolding, so the composites are
    -- type-correct only up to that unfolding.
    erw [Category.id_comp, Category.assoc, localHomologyMap_def,
      ← TopPair.reducedSingularHomologyδ_naturality_assoc]
    congr 1
    erw [← Functor.map_comp, snd_ofSubsetMap_cone_comp_complSingletonHomotopyEquivSphere u h,
      Functor.map_comp]
    rfl
  -- In positive degree, reduced homology is singular homology, on which `u` acts by its degree.
  have hdeg : (reducedSingularHomologyFunctor R (m + 1)).map (TopCat.ofHom u) =
      oS.degree oS finrank_euclideanSpace_fin u • 𝟙 _ := by
    have hu : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj R).map
        (TopCat.ofHom u) = oS.degree oS finrank_euclideanSpace_fin u • 𝟙 _ := by
      ext γ
      exact oS.singularHomologyMap_eq_degree_smul finrank_euclideanSpace_fin u γ
    rw [← cancel_mono ((reducedSingularHomologyι R (m + 1)).app _),
      (reducedSingularHomologyι R (m + 1)).naturality, hu, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]
  rw [← cancel_mono e.hom, key, hdeg, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

/-- The cone over `u`, which vanishes only at `0`, has local degree at `0` the degree of `u`. -/
private theorem localDegree_cone [NeZero n] [FiniteDimensional ℝ E]
    (o : HomologicalOrientation E E (n + 1))
    (oS : HomologicalOrientation (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin n)) n)
    (u : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
    o.localDegree o Fact.out (cone u) 0 = oS.degree oS finrank_euclideanSpace_fin u := by
  have hC : cone u ⁻¹' {0} = {0} := by
    ext z
    exact sphereCone_eq_zero_iff fun v ↦ norm_eq_of_mem_sphere (u v)
  rw [localDegree_eq_iff o o Fact.out Fact.out _ (by rw [hC]; exact isCompact_singleton)]
  -- The fibre over `0` is `{0}`, along which the fundamental class is the local orientation.
  suffices ∀ (S : Set E) (_ : S = {0}) (h : cone u ⁻¹' {0} ⊆ S) (hc : IsCompact S),
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (cone u) h (n + 1)
        (o.fundamentalClassOn Fact.out hc) = oS.degree oS finrank_euclideanSpace_fin u • (o 0).val
    from this _ hC _ _
  rintro S rfl h hc
  rw [fundamentalClassOn_singleton, localHomologyMap_cone oS u h]
  simp

/-- **The local degree at `0` is the degree of the boundary direction map.** Let `E` be a real
inner product space of dimension `n + 1 ≥ 2`, let `f : E → E` be continuous with no zero at
distance at least `r > 0` from `p`, and let `u : Sⁿ → Sⁿ` be its direction map on the sphere of
radius `r` about `p`, `v ↦ f (p + r v) / ‖f (p + r v)‖`. Then the local degree of `f` at `0`, for
any orientation of `E` used on source and target, is the degree of `u`, for any orientation of the
unit sphere used on source and target. -/
theorem localDegree_eq_degree_of_forall_sphere_eq [NeZero n] [FiniteDimensional ℝ E]
    (o : HomologicalOrientation E E (n + 1))
    (oS : HomologicalOrientation (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin n)) n)
    {f : C(E, E)} {p : E} {r : ℝ} (hr : 0 < r) (hf : ∀ z, r ≤ ‖z - p‖ → f z ≠ 0)
    {u : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    (hu : ∀ v : sphere (0 : E) 1, (u v : E) = NormedSpace.normalize (f (p + r • (v : E)))) :
    o.localDegree o Fact.out f 0 = oS.degree oS finrank_euclideanSpace_fin u :=
  (o.localDegree_eq_localDegree_sphereCone Fact.out hr hf (u := u) hu rfl).trans
    (localDegree_cone o oS u)

end Sphere

end HomologicalOrientation

end TauCeti
