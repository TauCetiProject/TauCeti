/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.BaseChange

/-!
# Brown's theorem over a path component of an arbitrary base

Let `M` be a Brown model at a point `b` of a space `B` (`TauCeti.BrownModel`) and `p : E → B` a
map. Brown's theorem says that the fibration comparison followed by the projection `E' → E`,

`C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m → C_*(E') → C_*(E)`,

from the twisted complex of `M` with coefficients in the DG local system of `p` to the chains on
`E`, is a quasi-isomorphism. A Brown model only sees the path component of its base point, and
Brown's theorem holds with no connectivity hypothesis on `B` for every map whose range lies in the
path component of `b`
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_mem_pathComponent`).

For a base that is not path connected, this is Brown's theorem one path component at a time, with a
Brown model at a base point of each component. For an arbitrary map `p : E → B`, every point of the
fibre `F'_b` lies over the path component of `b`, so `F'_b` is also the fibre of the restriction of
`p` to the part `p ⁻¹' pathComponent b` of the total space over that component
(`TauCeti.MooreReplacement.Fiber.preimagePathComponentHomeomorph`). Hence the twisted complex of a
Brown model at `b`, with coefficients in the DG local system of `p`, computes the homology of that
part (`TauCeti.BrownModel.fibrationHomologyIsoPreimagePathComponent`), and the isomorphism is
induced by the fibration comparison of `p` itself
(`TauCeti.BrownModel.fibrationHomologyIsoPreimagePathComponent_hom_comp_homologyMap`). Neither `B`
nor `E` need be path connected.

## Main results

In the namespace `TauCeti.BrownModel`:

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

section Preimage

variable (p : C(E, B))

/-- The inclusion into `E` of the part `p ⁻¹' pathComponent b` of the total space over the path
component of `b`. -/
private abbrev preimageIncl : C(p ⁻¹' pathComponent b, E) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

/-- The restriction of `p` to the part of `E` over the path component of `b` has a DG local system
at `b` quasi-isomorphic to that of `p`, by the inclusion. -/
private theorem quasiIso_coefficientCochainComplexMap_preimageIncl {P : Type} {ind : P → ℤ}
    (M : BrownModel B b H R P ind) :
    QuasiIso (M.cocycle.coefficientCochainComplexMap _ _
      (fibrationLocalSystemMap R (b := b) (p' := p) (preimageIncl p (b := b)) rfl)) :=
  M.cocycle.quasiIso_coefficientCochainComplexMap _ _ M.wellFounded
    (isQuasiIso_of_apply_eq (G' := MooreLoopSpace B b) R _
      (Fiber.preimagePathComponentHomeomorph p b).toHomotopyEquiv fun x ↦
        (fibrationLocalSystemMap_apply R _ rfl x).trans
          (by rw [← Fiber.toContinuousMap_preimagePathComponentHomeomorph]; rfl))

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
