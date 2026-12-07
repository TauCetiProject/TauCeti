/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.BaseChange

import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.MooreReplacement

/-!
# Brown's theorem over the path component of the base point

Let `M` be a Brown model at a point `b` of a space `B` (`TauCeti.BrownModel`) and `p : E → B` a
map. Brown's theorem says that the fibration comparison

`Ψ_M : C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m → C_*(E')`,

from the twisted complex of `M` with coefficients in the DG local system of `p` to the chains on the
total space of the Moore-path replacement of `p`, is a quasi-isomorphism. It is known for a
Hurewicz fibration over a path-connected base (in the namespace `TauCeti.BrownModel`,
`quasiIso_fibrationComparisonCochainMap_of_isHurewiczFibration`).
A Brown model only sees the path component of its base point: its loops and its paths from `b`
stay there. This file proves Brown's theorem with no connectivity hypothesis on `B`, for every map
whose range lies in the path component of `b`
(`TauCeti.BrownModel.quasiIso_fibrationComparisonCochainMap_of_mem_pathComponent`,
`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_mem_pathComponent`).

The proof moves Brown's theorem from the path component `B₀` of `b` to `B`. The space `B₀` is path
connected and contains the range of `p`, so `p` corestricts to a map `p₀ : E → B₀`, a Hurewicz
fibration when `p` is one (`TauCeti.IsHurewiczFibration.codRestrict`), with the same fibre over
`b`. Brown's theorem holds for `p₀` and every Brown model of `B₀`. The Moore loop map of the
inclusion `ι : B₀ → B` at `b` is a weak homotopy equivalence
(`TauCeti.MooreLoopSpace.isWeakHomotopyEquivalence_map_subtypeVal`), although `ι` is not one when
`B` is not path connected. So the push-forward along `ι` of a Brown model of `B₀` is a Brown model
of `B` at `b` (`TauCeti.BrownModel.map`), and Brown's theorem transfers to it along the square
`p = ι ∘ p₀` (in the namespace `TauCeti.BrownModel`,
`exists_coefficientDifferential_eq_and_fibrationComparison_map_add_eq`), then to `M`, since any two
Brown models at `b` are homologous
(`exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_brownModel`).

For a base that is not path connected, this is Brown's theorem one path component at a time, with a
Brown model at a base point of each component. For an arbitrary map `p : E → B`, every point of the
fibre `F'_b` lies over the path component of `b`, so `F'_b` is also the fibre of the restriction of
`p` to the part `p ⁻¹' pathComponent b` of the total space over that component. Hence the twisted
complex of a Brown model at `b`, with coefficients in the DG local system of `p`, computes the
homology of that part (`TauCeti.BrownModel.fibrationHomologyIsoPreimagePathComponent`), and the
isomorphism is induced by the fibration comparison of `p` itself
(`TauCeti.BrownModel.fibrationHomologyIsoPreimagePathComponent_hom_comp_homologyMap`).

## Main results

In the namespace `TauCeti.BrownModel`:

* `exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_mem_pathComponent`,
  `quasiIso_fibrationComparisonCochainMap_of_mem_pathComponent`: Brown's theorem for a Hurewicz
  fibration whose range lies in the path component of the base point.
* `quasiIso_projFibrationComparisonCochainMap_of_mem_pathComponent`: for every map whose range lies
  in the path component of the base point, the fibration comparison to the chains on the total
  space is a quasi-isomorphism, so Brown's theorem in homology
  (`TauCeti.BrownModel.fibrationHomologyIso`) holds for it.
* `fibrationHomologyIsoPreimagePathComponent`: for every map `p : E → B`, the homology of the
  twisted complex of a Brown model at `b` with coefficients in the DG local system of `p` is the
  homology of `p ⁻¹' pathComponent b`.
* `fibrationHomologyIsoPreimagePathComponent_hom_comp_homologyMap`: read in `E`, that isomorphism is
  induced by the fibration comparison of `p` followed by the projection `E' → E`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (Theorem 7.2.1).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory HomologicalComplex MooreReplacement

namespace BrownModel

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {b : B}
  {H : Type*} {R : Type} [CommRing R]

/-- **Brown's theorem over the path component of the base point.** Let `p : E → B` be a Hurewicz
fibration whose range lies in the path component of `b`, and `M` a Brown model at `b`; the base `B`
need not be path connected. The fibration comparison of `M` is a quasi-isomorphism: every relative
cycle `(u, v)`, with `D u = 0` and `Ψ_M u = ∂ v`, is a relative boundary `(D u', Ψ_M u' + ∂ v')`. -/
theorem exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_mem_pathComponent
    {P : Type*} {ind : P → ℤ} (M : BrownModel B b H R P ind) {p : C(E, B)}
    (hp : IsHurewiczFibration.{0} p)
    (hpb : ∀ e, p e ∈ pathComponent b)
    (u : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
    (v : cubicalChainModule (MooreReplacement p) H R)
    (hu : M.cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0)
    (hv : M.fibrationComparison p u = cubicalChainModuleDifferential (MooreReplacement p) H R v) :
    ∃ u' v', M.cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' = u ∧
      M.fibrationComparison p u' + cubicalChainModuleDifferential (MooreReplacement p) H R v' =
        v := by
  -- The path component `B₀` of `b` is path connected, it contains the range of `p`, and the Moore
  -- loop map of its inclusion `ι : B₀ → B` is a weak homotopy equivalence.
  have : PathConnectedSpace (pathComponent b) :=
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent
  let b₀ : pathComponent b := ⟨b, mem_pathComponent_self b⟩
  let ι : C(pathComponent b, B) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hι : (MooreLoopSpace.map ι (rfl : ι b₀ = b)).toContinuousMap.IsWeakHomotopyEquivalence :=
    MooreLoopSpace.isWeakHomotopyEquivalence_map_subtypeVal subset_rfl rfl
  -- The corestriction `p₀ : E → B₀` of `p`, a Hurewicz fibration with the same fibre over `b`.
  have hp₀ : IsHurewiczFibration.{0} (Set.codRestrict p _ hpb) := hp.codRestrict hpb
  let p₀ : C(E, pathComponent b) := ⟨Set.codRestrict p _ hpb, hp₀.continuous⟩
  have hsq : p.comp (ContinuousMap.id E) = ι.comp p₀ := rfl
  let e : ContinuousMap.HomotopyEquiv {x // p₀ x = b₀} {x // p x = b} :=
    (Homeomorph.subtype (p := fun x ↦ p₀ x = b₀) (q := fun x ↦ p x = b) (Homeomorph.refl E)
      fun _ ↦ Subtype.ext_iff).toHomotopyEquiv
  -- Brown's theorem for a Brown model of `B₀` and `p₀` transfers to its push-forward along `ι`, a
  -- Brown model of `B` at `b`, and from there to `M`.
  obtain ⟨P₀, ind₀, ⟨M₀⟩⟩ := nonempty_brownModel H R b₀
  refine M.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_brownModel
    (M₀.map ι rfl hι) (fun u v hu hv ↦ ?_) u v hu hv
  exact M₀.exists_coefficientDifferential_eq_and_fibrationComparison_map_add_eq ι rfl hι
    (ContinuousMap.id E) hsq
    (isQuasiIso_fibrationLocalSystemSquareMap hp₀ hp _ ι hsq rfl e fun _ ↦ rfl)
    (Homeomorph.refl E).isWeakHomotopyEquivalence
    (M₀.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_isHurewiczFibration
      hp₀) u v hu hv

/-- **Brown's theorem over the path component of the base point, as a quasi-isomorphism.** For a
Hurewicz fibration `p : E → B` whose range lies in the path component of `b` and every Brown model
`M` at `b`, the fibration comparison is a quasi-isomorphism from the twisted complex of `M` with
coefficients in the DG local system `C_*(F'_b)` of `p` to the chains on the total space `E'` of the
Moore-path replacement. -/
theorem quasiIso_fibrationComparisonCochainMap_of_mem_pathComponent
    {P : Type} {ind : P → ℤ} (M : BrownModel B b H R P ind) {p : C(E, B)}
    (hp : IsHurewiczFibration.{0} p)
    (hpb : ∀ e, p e ∈ pathComponent b) :
    QuasiIso (M.fibrationComparisonCochainMap p) :=
  (M.quasiIso_fibrationComparisonCochainMap_iff p).2 fun u w hu hw ↦
    M.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_mem_pathComponent hp hpb
      u w hu hw

/-- **Brown's theorem over the path component of the base point, to the chains on `E`.** For every
map `p : E → B` whose range lies in the path component of `b` and every Brown model `M` at `b`, the
fibration comparison followed by the projection `E' → E` is a quasi-isomorphism from the twisted
complex of `M` with coefficients in the DG local system `C_*(F'_b)` of `p` to the chains on `E`. No
fibration hypothesis on `p` and no connectivity hypothesis on `B` are needed. So Brown's theorem in
homology, `TauCeti.BrownModel.fibrationHomologyIso`, holds for `p`. -/
theorem quasiIso_projFibrationComparisonCochainMap_of_mem_pathComponent
    {P : Type} {ind : P → ℤ} (M : BrownModel B b H R P ind) {p : C(E, B)}
    (hpb : ∀ e, p e ∈ pathComponent b) :
    QuasiIso (M.projFibrationComparisonCochainMap p) := by
  have := M.cocycle.quasiIso_coefficientCochainComplexMap _ _ M.wellFounded
    (isQuasiIso_fibrationLocalSystemMap_incl R p b)
  have := quasiIso_normalizedCubicalChainComplex_map_proj R p
  -- The end point of the Moore-path replacement `p'` of `p` is joined to the image under `p` of the
  -- point, so `p'` is a Hurewicz fibration with range in the path component of `b`.
  have hp'b (x : MooreReplacement p) : endpoint p x ∈ pathComponent b :=
    (hpb (proj p x)).trans ⟨(homotopic_comp_proj_endpoint p).some.evalAt x⟩
  have := M.quasiIso_fibrationComparisonCochainMap_of_mem_pathComponent
    (isHurewiczFibration_endpoint.{0} p) hp'b
  have := quasiIso_normalizedCubicalChainComplex_map_proj R (endpoint p)
  rw [projFibrationComparisonCochainMap_eq_comp_endpoint,
    ← fibrationComparisonCochainMap_comp_extendMap]
  infer_instance

/-! ### The part of the total space over the path component -/

section Preimage

variable (p : C(E, B))

/-- The inclusion into `E` of the part `p ⁻¹' pathComponent b` of the total space over the path
component of `b`. -/
private abbrev preimageIncl : C(p ⁻¹' pathComponent b, E) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

/-- A point of the fibre `F'_b` of `p` lies over the path component of `b`: its Moore path joins its
image under `p` to `b`. -/
private theorem mem_pathComponent_point (x : Fiber p b) : p x.val.point ∈ pathComponent b := by
  have h : Joined x.val.path.source x.val.path.target := ⟨x.val.path.toPath⟩
  rw [source_path, Fiber.target_path_val] at h
  exact mem_pathComponent_iff.2 h.symm

/-- A point of the fibre `F'_b` of `p` lies over the path component of `b`, so `F'_b` is the fibre
of the restriction of `p` to the part of `E` over that component: the map of fibres induced by the
inclusion is a homeomorphism. -/
private def fiberPreimageHomeomorph :
    Fiber (p.comp (preimageIncl p (b := b))) b ≃ₜ Fiber p b where
  toFun := Fiber.map (preimageIncl p (b := b)) rfl
  invFun x := Fiber.mk' (MooreReplacement.mk ⟨x.val.point, mem_pathComponent_point p x⟩ x.val.path
    (source_path _)) (by rw [path_mk]; exact Fiber.target_path_val x)
  left_inv _ := Fiber.ext (MooreReplacement.ext (Subtype.ext (by simp)) (by simp))
  right_inv _ := Fiber.ext (MooreReplacement.ext (by simp) (by simp))
  continuous_toFun := (Fiber.map (preimageIncl p (b := b)) rfl).continuous
  continuous_invFun := by fun_prop

/-- The restriction of `p` to the part of `E` over the path component of `b` has a DG local system
at `b` quasi-isomorphic to that of `p`, by the inclusion. -/
private theorem quasiIso_coefficientCochainComplexMap_preimageIncl {P : Type} {ind : P → ℤ}
    (M : BrownModel B b H R P ind) :
    QuasiIso (M.cocycle.coefficientCochainComplexMap _ _
      (fibrationLocalSystemMap R (b := b) (p' := p) (preimageIncl p (b := b)) rfl)) :=
  M.cocycle.quasiIso_coefficientCochainComplexMap _ _ M.wellFounded
    (isQuasiIso_of_apply_eq (G' := MooreLoopSpace B b) R _
      (fiberPreimageHomeomorph p (b := b)).toHomotopyEquiv
      fun x ↦ fibrationLocalSystemMap_apply R _ rfl x)

/-- The restriction of `p` to the part of `E` over the path component of `b` satisfies Brown's
theorem. -/
private theorem quasiIso_projFibrationComparisonCochainMap_preimageIncl {P : Type}
    {ind : P → ℤ} (M : BrownModel B b H R P ind) :
    QuasiIso (M.projFibrationComparisonCochainMap (p.comp (preimageIncl p (b := b)))) :=
  M.quasiIso_projFibrationComparisonCochainMap_of_mem_pathComponent fun e ↦ e.property

variable {P : Type} {ind : P → ℤ} (M : BrownModel B b H R P ind)

/-- **Brown's theorem over a path component of an arbitrary base.** For every map `p : E → B` and
every Brown model `M` at `b`, the homology in degree `-n` of the twisted complex of `M` with
coefficients in the DG local system `C_*(F'_b)` of `p` is the cubical singular homology `H_n` of
the part `p ⁻¹' pathComponent b` of the total space over the path component of `b`. Neither `B`
nor `E` need be path connected. Through the inclusion of that part into `E`, it is induced by the
fibration comparison of `p` followed by the projection `E' → E`
(`TauCeti.BrownModel.fibrationHomologyIsoPreimagePathComponent_hom_comp_homologyMap`). -/
def fibrationHomologyIsoPreimagePathComponent (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of (p ⁻¹' pathComponent b))).homology n :=
  have := quasiIso_coefficientCochainComplexMap_preimageIncl p (b := b) M
  have := quasiIso_projFibrationComparisonCochainMap_preimageIncl p (b := b) M
  (isoOfQuasiIsoAt (M.cocycle.coefficientCochainComplexMap _ _
    (fibrationLocalSystemMap R (b := b) (p' := p) (preimageIncl p (b := b)) rfl)) (-n)).symm ≪≫
      M.fibrationHomologyIso (p.comp (preimageIncl p (b := b))) n

/-- **The isomorphism of Brown's theorem over a path component, read in `E`.** Followed by the map
in homology induced by the inclusion of `p ⁻¹' pathComponent b` into `E`, the isomorphism
`TauCeti.BrownModel.fibrationHomologyIsoPreimagePathComponent` is the map induced by the fibration
comparison of `p` followed by the projection `E' → E`. -/
theorem fibrationHomologyIsoPreimagePathComponent_hom_comp_homologyMap (n : ℕ) :
    (M.fibrationHomologyIsoPreimagePathComponent p n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map
          (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(p ⁻¹' pathComponent b, E)))) n =
      homologyMap (M.projFibrationComparisonCochainMap p) (-n) ≫
        (((normalizedCubicalChainComplex R).obj (TopCat.of E)).extendHomologyIso
          ComplexShape.embeddingDownNat rfl).hom := by
  have := quasiIso_coefficientCochainComplexMap_preimageIncl p (b := b) M
  have := quasiIso_projFibrationComparisonCochainMap_preimageIncl p (b := b) M
  -- The fibration comparisons of `p` and of its restriction are natural in the inclusion.
  have hnat := M.coefficientCochainComplexMap_comp_projFibrationComparisonCochainMap
    (preimageIncl p (b := b)) (p'' := p) rfl
  rw [fibrationHomologyIsoPreimagePathComponent, Iso.trans_hom, Iso.symm_hom,
    fibrationHomologyIso_hom, Category.assoc, Category.assoc, ← extendHomologyIso_hom_naturality]
  -- The index `ComplexShape.embeddingDownNat.f n` of the naturality square is `-n` by definition.
  erw [← homologyMap_comp_assoc]
  rw [← hnat, homologyMap_comp_assoc, isoOfQuasiIsoAt_inv_hom_id_assoc]

end Preimage

end BrownModel

end TauCeti
