/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.QuasiIso
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Independence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Transport
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.HomotopyInvariance
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.MooreReplacement
-- The coefficient complex is a graded cochain complex and the fibration comparison a graded
-- cochain map followed by the cubical identification; the proofs of this file compare cochain maps
-- built on that description, which stays hidden from consumers.
import all TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Coefficients
import all TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence

/-!
# Brown's theorem in homology

Let `p : E → B` be a continuous map, `b` a point of `B` and `M` a Brown model at `b`
(`TauCeti.BrownModel`). Its fibration comparison (`TauCeti.BrownModel.fibrationComparison`)

`Ψ : C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m → C_*(E')`,  `σ ⊗ x ↦ append_*(σ × g(x))`,

goes from the twisted complex of `M` with coefficients in the DG local system `C_*(F'_b)` of `p`
(`TauCeti.fibrationLocalSystem`) to the chains on the total space `E'` of the Moore-path
replacement of `p`. As a cochain map (`TauCeti.BrownModel.fibrationComparisonCochainMap`) it is a
quasi-isomorphism exactly when every relative cycle is a relative boundary, the element-wise form
in which Brown's theorem is proved
(`TauCeti.BrownModel.quasiIso_fibrationComparisonCochainMap_iff`). So when `B` contains a CW
complex `C` containing the path component of `b` and the end points of `E'`, it is a
quasi-isomorphism (`TauCeti.BrownModel.quasiIso_fibrationComparisonCochainMap`).

Followed by the projection `E' → E`, a homotopy inverse of the inclusion
(`TauCeti.MooreReplacement.homotopyEquiv`), the comparison becomes a cochain map to the chains on
`E` itself (`TauCeti.BrownModel.projFibrationComparisonCochainMap`). Both forms are natural in
maps `h : E → E''` over `B`: on coefficients `h` acts through the map of DG local systems
`TauCeti.fibrationLocalSystemMap`, and on chains by push-forward, along the induced map
`TauCeti.MooreReplacement.mapOver h hh` of replacements
(`TauCeti.BrownModel.coefficientCochainComplexMap_comp_fibrationComparisonCochainMap`) or along
`h` itself
(`TauCeti.BrownModel.coefficientCochainComplexMap_comp_projFibrationComparisonCochainMap`).
Applied to the inclusion `E → E'`, it factors the comparison of `p` through that of the endpoint
map `E' → B` (`TauCeti.BrownModel.projFibrationComparisonCochainMap_eq_comp_endpoint`). In
homology it gives the fibration theorem of Barraud, Damian, Humilière and Oancea for a Brown model,

`H^{-n}(C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m) ≅ H_n(E)`

(`TauCeti.BrownModel.fibrationHomologyIso`) whenever this comparison is a quasi-isomorphism, for
instance over a CW base, with the homology of the chains on `E` in degree `n` on the right, natural
in maps over `B`
(`TauCeti.BrownModel.homologyMap_coefficientCochainComplexMap_fibrationHomologyIso_hom`): the map
of DG local systems induced by `h` corresponds to the map `h_*` of total spaces. The right-hand
side is cubical singular homology, which `TauCeti.singularCubicalHomologyIso` identifies with
singular homology. No fibration hypothesis on `p` is needed.

When `p` has a transitive Moore lifting function `Φ`, transport `C_*(F'_b) → C_*(F)_Φ` onto the
chains on the fibre `F = p⁻¹(b)` is a quasi-isomorphism of DG local systems
(`TauCeti.isQuasiIso_transportLocalSystemHom`), and the twisted complex of a Brown model, being
semi-free, carries it to a quasi-isomorphism. So the homology of `B` with coefficients in
`C_*(F)_Φ` is the homology of `E` too (`TauCeti.BrownModel.liftingHomologyIso`).

Brown's theorem does not depend on the phantom parameter of the model: if the comparison of `M` to
the chains on `E` is a quasi-isomorphism, so is that of `M` moved to another phantom parameter
(`TauCeti.BrownModel.changePhantom`), and the two models give the same isomorphism
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_changePhantom`,
`TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq_changePhantom`).

## Main definitions

* `TauCeti.BrownModel.projFibrationComparisonCochainMap`: the fibration comparison followed by the
  projection `E' → E`, as a cochain map to the reindexed normalized cubical chains of `E`.
* `TauCeti.BrownModel.fibrationHomologyIso`: when the comparison to the chains on `E` is a
  quasi-isomorphism, the isomorphism from the homology of `B` with coefficients in `C_*(F'_b)`,
  computed by `M`, to the homology of `E`.
* `TauCeti.BrownModel.liftingHomologyIso`: the same with coefficients in `C_*(F)_Φ`, for a
  transitive lifting function `Φ`.
* `TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq`: the isomorphism
  `TauCeti.BrownModel.fibrationHomologyIso` for a cocycle equal to that of the model.

## Main results

* `TauCeti.BrownModel.quasiIso_fibrationComparisonCochainMap_iff`: the fibration comparison is a
  quasi-isomorphism exactly when every relative cycle is a relative boundary.
* `TauCeti.BrownModel.quasiIso_fibrationComparisonCochainMap`,
  `TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap`: for a CW base, both comparisons
  are quasi-isomorphisms.
* `TauCeti.BrownModel.coefficientCochainComplexMap_comp_fibrationComparisonCochainMap`: naturality
  of the fibration comparison in maps over `B`.
* `TauCeti.BrownModel.homologyMap_coefficientCochainComplexMap_fibrationHomologyIso_hom`:
  naturality of the homology isomorphism in maps over `B`, and
  `TauCeti.BrownModel.homologyMap_coefficientCochainComplexMap_fibrationHomologyIsoOfCocycleEq_hom`
  for a cocycle equal to that of the model.
* `TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_changePhantom` and
  `TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq_changePhantom`: Brown's theorem and its
  isomorphism do not depend on the phantom parameter.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (Theorem 7.2.1).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Set Topology Topology.RelCWComplex

namespace TauCeti

open MooreReplacement

namespace BrownModel

universe u

section Comparison

variable {E E'' B : Type u} [TopologicalSpace E] [TopologicalSpace E''] [TopologicalSpace B]
  {b : B} {H : Type*} {R : Type u} [CommRing R] {P : Type u} {ind : P → ℤ}

/-- **The fibration comparison is a quasi-isomorphism exactly when Brown's theorem holds on
elements**: the cochain map `TauCeti.BrownModel.fibrationComparisonCochainMap` is a
quasi-isomorphism exactly when every relative cycle `(u, w)` of the fibration comparison, with
`D u = 0` and `Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. -/
theorem quasiIso_fibrationComparisonCochainMap_iff (M : BrownModel B b H R P ind) (p : C(E, B)) :
    QuasiIso (M.fibrationComparisonCochainMap p) ↔
      ∀ u w, M.cocycle.coefficientDifferential
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0 →
        M.fibrationComparison p u = cubicalChainModuleDifferential (MooreReplacement p) H R w →
        ∃ u' w', M.cocycle.coefficientDifferential
            (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' = u ∧
          M.fibrationComparison p u' +
            cubicalChainModuleDifferential (MooreReplacement p) H R w' = w :=
  -- The coefficient complex is a graded cochain complex only up to unfolding, which `rw` does
  -- not see through; the term-mode `Iff.trans` elaborates up to definitional unfolding.
  (quasiIso_iff_comp_right _ _).trans (quasiIso_gradedCochainComplexHom_iff_forall_exists _ _ _)

/-- The fibration comparison followed by the push-forward along the projection `E' → E` raises no
degree. -/
private theorem isHomogeneous_proj_fibrationComparison (M : BrownModel B b H R P ind)
    (p : C(E, B)) :
    LinearMap.IsHomogeneous
      (cubicalChainModuleLinearMap (G := H) (G' := H) R (proj p) ∘ₗ M.fibrationComparison p)
      (rowFiniteTotalGrading (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R) ind)
      (cubicalChainModuleGrading E H R) 0 := by
  simpa only [add_zero] using
    (cubicalChainModuleLinearMap_isHomogeneous (proj p)).comp
      (M.isHomogeneous_fibrationComparison p)

/-- The fibration comparison followed by the push-forward along the projection `E' → E`, as a
cochain map to the graded cochain complex of the cubical chain module of `E`. -/
private def projFibrationComparisonGradedHom (M : BrownModel B b H R P ind) (p : C(E, B)) :
    M.cocycle.coefficientCochainComplex
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) ⟶
      cubicalChainModuleCochainComplex E H R :=
  gradedCochainComplexHom (cubicalChainModuleLinearMap (G := H) (G' := H) R (proj p) ∘ₗ
      M.fibrationComparison p) (isHomogeneous_proj_fibrationComparison M p)
      (fun _ f ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, cubicalChainModuleDifferential_linearMap,
          M.fibrationComparison_coefficientDifferential])

/-- **The fibration comparison to the chains on `E`**: the fibration comparison of a Brown model
`M`, from the twisted complex of `M` with coefficients in the DG local system `C_*(F'_b)` of `p`,
followed by the push-forward along the projection `E' → E` from the total space of the Moore-path
replacement of `p`, as a cochain map to the normalized cubical chain complex of `E` reindexed as a
cochain complex in nonpositive degrees. -/
def projFibrationComparisonCochainMap (M : BrownModel B b H R P ind) (p : C(E, B)) :
    M.cocycle.coefficientCochainComplex
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of E)).extend
        ComplexShape.embeddingDownNat :=
  projFibrationComparisonGradedHom M p ≫ (cubicalChainModuleCochainComplexIso E H R).hom

/-- The cochain map `TauCeti.BrownModel.projFibrationComparisonCochainMap` sends a coefficient
vector of total degree `-n` to the push-forward along `E' → E` of its image under the fibration
comparison, a chain of dimension `n`. -/
theorem projFibrationComparisonCochainMap_f_apply (M : BrownModel B b H R P ind) (p : C(E, B))
    {n : ℕ} {i : ℤ} (h : ComplexShape.embeddingDownNat.f n = i)
    (x : (M.cocycle.coefficientCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).X i) :
    cubicalChainModuleLof E H R n
      ((((normalizedCubicalChainComplex R).obj (TopCat.of E)).extendXIso
        ComplexShape.embeddingDownNat h).hom
          (((M.projFibrationComparisonCochainMap p).f i).hom x)) =
      cubicalChainModuleLinearMap R (proj p)
        (M.fibrationComparison p (M.cocycle.coefficientCochainComplexXEquiv _ i x)) :=
  (cubicalChainModuleCochainComplexIso_hom_f_apply h _).trans
    (gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ i x)

/-- The cochain map `TauCeti.BrownModel.projFibrationComparisonCochainMap` is the fibration
comparison to the chains on `E'` followed by the map of chain complexes induced by the projection
`E' → E`. -/
theorem fibrationComparisonCochainMap_comp_extendMap (M : BrownModel B b H R P ind)
    (p : C(E, B)) :
    M.fibrationComparisonCochainMap p ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom (proj p)))
          ComplexShape.embeddingDownNat =
      M.projFibrationComparisonCochainMap p := by
  -- Move the projection across the cubical identification, then compose the graded cochain maps.
  -- The graded cochain complexes only appear after unfolding, which `rw` does not see through.
  have hproj := cubicalChainModuleCochainComplexHom_comp_cubicalChainModuleCochainComplexIso_hom
    (G := H) (G' := H) (R := R) (proj p)
  exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hproj.symm).trans <|
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (gradedCochainComplexHom_comp _ _ _ _ _ _).symm)

/-- **Naturality of the fibration comparison in maps over `B`.** Let `h : E → E''` be a map over
`B`, from `p` to `p''`. The comparison of `p''` on the coefficients pushed forward along the induced
map of DG local systems `TauCeti.fibrationLocalSystemMap` is the comparison of `p` followed by the
map of chain complexes induced by the map `TauCeti.MooreReplacement.mapOver h hh` of the total
spaces of the Moore-path replacements. -/
theorem coefficientCochainComplexMap_comp_fibrationComparisonCochainMap
    (M : BrownModel B b H R P ind) {p : C(E, B)} {p'' : C(E'', B)} (h : C(E, E''))
    (hh : p''.comp h = p) :
    M.cocycle.coefficientCochainComplexMap _ _ (fibrationLocalSystemMap R h hh) ≫
        M.fibrationComparisonCochainMap p'' =
      M.fibrationComparisonCochainMap p ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom (mapOver h hh)))
          ComplexShape.embeddingDownNat := by
  have key : M.cocycle.coefficientCochainComplexMap _ _ (fibrationLocalSystemMap R h hh) ≫
      gradedCochainComplexHom (M.fibrationComparison p'') (M.isHomogeneous_fibrationComparison p'')
        (fun _ f ↦ (M.fibrationComparison_coefficientDifferential p'' f).symm) =
        gradedCochainComplexHom (M.fibrationComparison p) (M.isHomogeneous_fibrationComparison p)
            (fun _ f ↦ (M.fibrationComparison_coefficientDifferential p f).symm) ≫
          cubicalChainModuleCochainComplexHom (G := H) (G' := H) R (mapOver h hh) := by
    -- Both sides are graded cochain maps of composite linear maps, which agree by the
    -- naturality of the comparison on elements.
    refine (gradedCochainComplexHom_comp _ _ _ _ _ _).symm.trans (Eq.trans ?_
      (gradedCochainComplexHom_comp _ _ _ _ _ _))
    congr 1
    refine LinearMap.ext fun u ↦ ?_
    simp only [LinearMap.comp_apply]
    rw [← M.fibrationComparison_mapRange h hh u]
    congr 1
    ext x : 1
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      LinearMap.restrictScalars_apply]
    exact fibrationLocalSystemMap_apply R h hh (u x)
  exact ((reassoc_of% key) _).trans ((congrArg (_ ≫ ·)
    (cubicalChainModuleCochainComplexHom_comp_cubicalChainModuleCochainComplexIso_hom _)).trans
      (Category.assoc _ _ _).symm)

/-- **Naturality of the fibration comparison to the chains on `E` in maps over `B`.** Let
`h : E → E''` be a map over `B`, from `p` to `p''`. The comparison of `p''` on the coefficients
pushed forward along the induced map of DG local systems `TauCeti.fibrationLocalSystemMap` is the
comparison of `p` followed by the map of chain complexes induced by `h`. -/
theorem coefficientCochainComplexMap_comp_projFibrationComparisonCochainMap
    (M : BrownModel B b H R P ind) {p : C(E, B)} {p'' : C(E'', B)} (h : C(E, E''))
    (hh : p''.comp h = p) :
    M.cocycle.coefficientCochainComplexMap _ _ (fibrationLocalSystemMap R h hh) ≫
        M.projFibrationComparisonCochainMap p'' =
      M.projFibrationComparisonCochainMap p ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom h))
          ComplexShape.embeddingDownNat := by
  rw [← fibrationComparisonCochainMap_comp_extendMap,
    ← fibrationComparisonCochainMap_comp_extendMap,
    reassoc_of% (M.coefficientCochainComplexMap_comp_fibrationComparisonCochainMap h hh),
    Category.assoc, ← extendMap_comp, ← extendMap_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← TopCat.ofHom_comp, ← TopCat.ofHom_comp, proj_comp_mapOver]

/-- **The fibration comparison of a map through that of its Moore-path replacement.** For every map
`p : E → B` and Brown model `M`, the fibration comparison of `p` to the chains on `E` is the map of
twisted complexes induced by the inclusion `E → E'` into the Moore-path replacement, followed by the
fibration comparison of the endpoint map `p' : E' → B` and the projection `E' → E`. -/
theorem projFibrationComparisonCochainMap_eq_comp_endpoint (M : BrownModel B b H R P ind)
    (p : C(E, B)) :
    M.projFibrationComparisonCochainMap p =
      M.cocycle.coefficientCochainComplexMap _ _
          (fibrationLocalSystemMap R (b := b) (incl p) (endpoint_comp_incl p)) ≫
        M.projFibrationComparisonCochainMap (endpoint p) ≫
          extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom (proj p)))
            ComplexShape.embeddingDownNat := by
  rw [reassoc_of% M.coefficientCochainComplexMap_comp_projFibrationComparisonCochainMap
    (incl p) (endpoint_comp_incl p)]
  simp [← extendMap_comp, ← CategoryTheory.Functor.map_comp, ← TopCat.ofHom_comp, proj_comp_incl]

/-- **Brown's theorem in homology**, the fibration theorem of Barraud, Damian, Humilière and
Oancea for a Brown model. Let `p : E → B` be a map and `M` a Brown model at `b` whose fibration
comparison followed by the projection `E' → E` is a quasi-isomorphism, as it is when a CW complex
`C ⊆ B` contains the path component of `b` and the end points of the Moore-path replacement of `p`
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap`) and when `B` is path connected
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace`). The
homology in degree `-n` of the twisted complex of `M` with coefficients in the DG local system
`C_*(F'_b)` of `p`, the homology of `B` with coefficients in `C_*(F'_b)`, is isomorphic to the
cubical singular homology `H_n(E)` of the total space, through that comparison. -/
def fibrationHomologyIso (M : BrownModel B b H R P ind) (p : C(E, B))
    [QuasiIso (M.projFibrationComparisonCochainMap p)] (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of E)).homology n :=
  isoOfQuasiIsoAt (M.projFibrationComparisonCochainMap p) (-n) ≪≫
    ((normalizedCubicalChainComplex R).obj (TopCat.of E)).extendHomologyIso
      ComplexShape.embeddingDownNat rfl

/-- The isomorphism `TauCeti.BrownModel.fibrationHomologyIso` is induced by the fibration
comparison to the chains on `E`, followed by the identification of the homology of the reindexed
chain complex. -/
@[simp]
theorem fibrationHomologyIso_hom (M : BrownModel B b H R P ind) (p : C(E, B))
    [QuasiIso (M.projFibrationComparisonCochainMap p)] (n : ℕ) :
    (M.fibrationHomologyIso p n).hom =
      homologyMap (M.projFibrationComparisonCochainMap p) (-n) ≫
        (((normalizedCubicalChainComplex R).obj (TopCat.of E)).extendHomologyIso
          ComplexShape.embeddingDownNat rfl).hom :=
  (rfl)

/-- **Naturality of Brown's theorem in maps over `B`.** Let `h : E → E''` be a map over `B`, from
`p` to `p''`, whose fibration comparisons to the chains on the total spaces are
quasi-isomorphisms. Under the isomorphisms `TauCeti.BrownModel.fibrationHomologyIso`, the map in
homology induced by the map of DG local systems `TauCeti.fibrationLocalSystemMap` of `h` is the
map `h_*` in the homology of the total spaces. -/
@[reassoc]
theorem homologyMap_coefficientCochainComplexMap_fibrationHomologyIso_hom
    (M : BrownModel B b H R P ind) {p : C(E, B)} {p'' : C(E'', B)} (h : C(E, E''))
    (hh : p''.comp h = p) [QuasiIso (M.projFibrationComparisonCochainMap p)]
    [QuasiIso (M.projFibrationComparisonCochainMap p'')] (n : ℕ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _ (fibrationLocalSystemMap R h hh))
        (-n) ≫ (M.fibrationHomologyIso p'' n).hom =
      (M.fibrationHomologyIso p n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom h)) n := by
  rw [fibrationHomologyIso_hom, fibrationHomologyIso_hom, ← homologyMap_comp_assoc,
    coefficientCochainComplexMap_comp_projFibrationComparisonCochainMap, homologyMap_comp_assoc,
    extendHomologyIso_hom_naturality, Category.assoc]

end Comparison

/-! ### Brown's theorem for a cocycle equal to that of the model -/

section CocycleEq

variable {Z W B : Type u} [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace B]
  {b : B} {H : Type*} {R : Type u} [CommRing R] {P : Type u} {ind : P → ℤ} {p : C(Z, B)}
  {q : C(W, B)}
  {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
    (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
    P ind}
  {M : BrownModel B b H R P ind} (hm : M.cocycle = m)

/-- **Brown's isomorphism for a cocycle equal to that of the model**: for a Brown model `M` whose
cocycle is `m`, the homology in degree `-n` of the twisted complex of `m` with coefficients in the
DG local system `C_*(F'_p)` of `p : Z → B` is the homology `H_n(Z)` of the total space. It is
`TauCeti.BrownModel.fibrationHomologyIso`, transported along the equation `M.cocycle = m`. -/
def fibrationHomologyIsoOfCocycleEq (p : C(Z, B))
    [QuasiIso (M.projFibrationComparisonCochainMap p)] (n : ℕ) :
    (m.coefficientCochainComplex (fibrationLocalSystem R p b).isDGRightModule).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).homology n :=
  eqToIso (by rw [hm]) ≪≫ M.fibrationHomologyIso p n

/-- For the cocycle of the model itself, the isomorphism is that of Brown's theorem. -/
@[simp]
theorem fibrationHomologyIsoOfCocycleEq_rfl (p : C(Z, B))
    [QuasiIso (M.projFibrationComparisonCochainMap p)] (n : ℕ) :
    fibrationHomologyIsoOfCocycleEq (M := M) rfl p n = M.fibrationHomologyIso p n := by
  simp [fibrationHomologyIsoOfCocycleEq]

/-- Brown's isomorphism for a cocycle equal to that of the model is that of the copy of the model
with this cocycle (`TauCeti.BrownModel.copy`). -/
theorem fibrationHomologyIso_copy (p : C(Z, B)) [QuasiIso (M.projFibrationComparisonCochainMap p)]
    [QuasiIso ((M.copy m hm).projFibrationComparisonCochainMap p)] (n : ℕ) :
    (M.copy m hm).fibrationHomologyIso p n = fibrationHomologyIsoOfCocycleEq hm p n := by
  subst hm
  rw [fibrationHomologyIsoOfCocycleEq_rfl]
  -- `M.copy M.cocycle rfl` is `M` by eta for structures (`TauCeti.BrownModel.copy_eq`), and the two
  -- `QuasiIso` instances, which are proofs, then agree.
  rfl

/-- **Naturality of Brown's isomorphism in maps over `B`**, for a cocycle equal to that of the
model: the map induced in homology by the morphism of DG local systems of a map `l : Z → W` over `B`
is `l_*` on the total spaces. -/
@[reassoc]
theorem homologyMap_coefficientCochainComplexMap_fibrationHomologyIsoOfCocycleEq_hom
    (l : C(Z, W)) (hl : q.comp l = p) [QuasiIso (M.projFibrationComparisonCochainMap p)]
    [QuasiIso (M.projFibrationComparisonCochainMap q)] (n : ℕ) :
    homologyMap (m.coefficientCochainComplexMap _ _ (fibrationLocalSystemMap R l hl)) (-n) ≫
        (fibrationHomologyIsoOfCocycleEq hm q n).hom =
      (fibrationHomologyIsoOfCocycleEq hm p n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom l)) n := by
  subst hm
  rw [fibrationHomologyIsoOfCocycleEq_rfl, fibrationHomologyIsoOfCocycleEq_rfl]
  exact M.homologyMap_coefficientCochainComplexMap_fibrationHomologyIso_hom l hl n

end CocycleEq

/-! ### Changing the phantom parameter -/

section ChangePhantom

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {b : B} {H H' : Type*}
  {R : Type u} [CommRing R] {P : Type u} {ind : P → ℤ}

variable {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
    (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
    P ind}

/-- `TauCeti.BrownModel.fibrationComparison_changePhantom` for the copies of the two models with
the cocycle `m`, whose twisted complexes are the same. -/
private theorem fibrationComparison_copy_changePhantom (M : BrownModel B b H' R P ind)
    (hM : M.cocycle = m) (hM' : (M.changePhantom H).cocycle = m) (p : C(E, B))
    (u : P →₀ cubicalChainModule (MooreReplacement.Fiber p b) (MooreLoopSpace B b) R) :
    ((M.changePhantom H).copy m hM').fibrationComparison p u =
      cubicalChainModulePhantomEquiv (MooreReplacement p) H' H R
        ((M.copy m hM).fibrationComparison p u) := by
  rw [copy_eq, copy_eq, fibrationComparison_changePhantom]

/-- The fibration comparison to the chains on `E` does not change when the Brown model is moved to
another phantom parameter. Both models are copied to the cocycle `m`, so that the two cochain maps
have the same source. -/
private theorem projFibrationComparisonCochainMap_copy_changePhantom
    (M : BrownModel B b H' R P ind) (hM : M.cocycle = m) (hM' : (M.changePhantom H).cocycle = m)
    (p : C(E, B)) :
    ((M.changePhantom H).copy m hM').projFibrationComparisonCochainMap p =
      (M.copy m hM).projFibrationComparisonCochainMap p := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  by_cases hi : ∃ n, ComplexShape.embeddingDownNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    refine (ModuleCat.mono_iff_injective (((normalizedCubicalChainComplex R).obj
      (TopCat.of E)).extendXIso ComplexShape.embeddingDownNat hn).hom).1 inferInstance
        (cubicalChainModuleLof_injective (G := H) n ?_)
    -- Both sides are push-forwards of the fibration comparisons, which differ by the change of
    -- phantom monoid.
    refine (projFibrationComparisonCochainMap_f_apply _ p hn x).trans <| Eq.trans ?_ <|
      (congrArg (cubicalChainModulePhantomEquiv E H' H R)
        (projFibrationComparisonCochainMap_f_apply (M.copy m hM) p hn x).symm).trans
          (cubicalChainModulePhantomEquiv_lof _)
    rw [fibrationComparison_copy_changePhantom M hM hM', cubicalChainModulePhantomEquiv_apply,
      cubicalChainModuleLinearMap_linearMap, cubicalChainModulePhantomEquiv_apply,
      cubicalChainModuleLinearMap_linearMap, ContinuousMap.comp_id, ContinuousMap.id_comp]
    -- The two sides differ only in the cocycles `((M.changePhantom H).copy m hM').cocycle` and
    -- `(M.copy m hM).cocycle` of the equivalences applied to `x`, both `m` by unfolding `copy`
    -- (`TauCeti.BrownModel.copy_cocycle`). The type of `x` mentions the first one, so
    -- `copy_cocycle` cannot be rewritten in the goal.
    rfl
  · exact (isZero_extend_X _ _ i fun n h ↦ hi ⟨n, h⟩).eq_of_tgt _ _

/-- **Brown's theorem survives a change of phantom parameter**: if the fibration comparison of a
Brown model `M` to the chains on the total space of `p : E → B` is a quasi-isomorphism, so is that
of `M` moved to any other phantom parameter (`TauCeti.BrownModel.changePhantom`). -/
theorem quasiIso_projFibrationComparisonCochainMap_changePhantom (M : BrownModel B b H' R P ind)
    (p : C(E, B)) [QuasiIso (M.projFibrationComparisonCochainMap p)] :
    QuasiIso ((M.changePhantom H).projFibrationComparisonCochainMap p) := by
  have : QuasiIso (((M.changePhantom H).copy M.cocycle
      (changePhantom_cocycle M)).projFibrationComparisonCochainMap p) := by
    rw [projFibrationComparisonCochainMap_copy_changePhantom M rfl]
    -- The copy of `M` with its own cocycle is `M` up to unfolding.
    exact ‹QuasiIso (M.projFibrationComparisonCochainMap p)›
  rwa [copy_eq] at this

/-- **Brown's isomorphism does not depend on the phantom parameter**: a Brown model `M` with cocycle
`m` and the model moved to another phantom parameter (`TauCeti.BrownModel.changePhantom`) give the
same isomorphism from the homology of the twisted complex of `m` with coefficients in `C_*(F'_p)` to
the homology of `E`. -/
theorem fibrationHomologyIsoOfCocycleEq_changePhantom (M : BrownModel B b H' R P ind)
    (hM : M.cocycle = m) (hM' : (M.changePhantom H).cocycle = m) (p : C(E, B))
    [QuasiIso (M.projFibrationComparisonCochainMap p)]
    [QuasiIso ((M.changePhantom H).projFibrationComparisonCochainMap p)] (n : ℕ) :
    fibrationHomologyIsoOfCocycleEq hM' p n = fibrationHomologyIsoOfCocycleEq hM p n := by
  have : QuasiIso ((M.copy m hM).projFibrationComparisonCochainMap p) := by
    rw [copy_eq]
    infer_instance
  have : QuasiIso (((M.changePhantom H).copy m hM').projFibrationComparisonCochainMap p) := by
    rw [copy_eq]
    infer_instance
  rw [← fibrationHomologyIso_copy hM', ← fibrationHomologyIso_copy hM]
  exact Iso.ext <| by
    rw [fibrationHomologyIso_hom, fibrationHomologyIso_hom,
      projFibrationComparisonCochainMap_copy_changePhantom M hM hM']
    -- The two sides differ only in the source object of the composite, the homology of the twisted
    -- complex of `((M.changePhantom H).copy m hM').cocycle` or of `(M.copy m hM).cocycle`, both `m`
    -- by unfolding `copy` (`TauCeti.BrownModel.copy_cocycle`). The type of the equation mentions
    -- the first one, so `copy_cocycle` cannot be rewritten in the goal.
    rfl

end ChangePhantom

/-! ### Brown models over a CW complex -/

section CW

variable {E E'' B : Type u} [TopologicalSpace E] [TopologicalSpace E''] [TopologicalSpace B]
  [T2Space B] {b : B} {C : Set B} [CWComplex C] {H : Type*} {R : Type u} [CommRing R] {P : Type u}
  {ind : P → ℤ} (M : BrownModel B b H R P ind)
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)

include τ hC in
/-- **Brown's theorem as a quasi-isomorphism.** Let `C ⊆ B` be a CW complex containing the path
component of `b`, and `p : E → B` a map whose Moore-path replacement has its end points in `C`.
For every Brown model `M` at `b`, the fibration comparison is a quasi-isomorphism from the twisted
complex of `M` with coefficients in the DG local system `C_*(F'_b)` of `p` to the chains on the
total space `E'` of the Moore-path replacement. -/
theorem quasiIso_fibrationComparisonCochainMap {p : C(E, B)} (hpC : range (endpoint p) ⊆ C) :
    QuasiIso (M.fibrationComparisonCochainMap p) :=
  (M.quasiIso_fibrationComparisonCochainMap_iff p).2 fun u w hu hw ↦
    M.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq τ hC hpC u w hu hw

include τ hC in
/-- **Brown's theorem to the chains on `E`.** Let `C ⊆ B` be a CW complex containing the path
component of `b`, and `p : E → B` a map whose Moore-path replacement has its end points in `C`.
For every Brown model `M` at `b`, the fibration comparison followed by the projection `E' → E` is
a quasi-isomorphism from the twisted complex of `M` with coefficients in `C_*(F'_b)` to the chains
on `E`. -/
theorem quasiIso_projFibrationComparisonCochainMap {p : C(E, B)}
    (hpC : range (endpoint p) ⊆ C) :
    QuasiIso (M.projFibrationComparisonCochainMap p) := by
  have := M.quasiIso_fibrationComparisonCochainMap τ hC hpC
  have := quasiIso_normalizedCubicalChainComplex_map_proj R p
  rw [← fibrationComparisonCochainMap_comp_extendMap]
  infer_instance

/-- **Brown's theorem for a transitive lifting function.** Let `C ⊆ B` be a CW complex containing
the path component of `b`, `p : E → B` a map whose Moore-path replacement has its end points in
`C`, and `Φ` a transitive Moore lifting function for `p`. For every Brown model `M` at `b`, the
homology in degree `-n` of the twisted complex of `M` with coefficients in the DG local system
`C_*(F)_Φ` of `Φ` on the fibre `F = p⁻¹(b)` is isomorphic to the cubical singular homology `H_n(E)`
of the total space. It is `TauCeti.BrownModel.fibrationHomologyIso` composed with the inverse of
the map induced by transport `C_*(F'_b) → C_*(F)_Φ`, a quasi-isomorphism of DG local systems. -/
def liftingHomologyIso {p : C(E, B)} {Φ : MooreLiftingFunction p} (hΦ : Φ.IsTransitive)
    (hpC : range (endpoint p) ⊆ C) (n : ℕ) :
    letI := hΦ.mulAction b
    letI := hΦ.continuousSMul b
    (M.cocycle.coefficientCochainComplex
        (liftingLocalSystem (R := R) hΦ b).isDGRightModule).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of E)).homology n :=
  letI := hΦ.mulAction b
  letI := hΦ.continuousSMul b
  haveI := M.cocycle.quasiIso_coefficientCochainComplexMap _ _ M.wellFounded
    (isQuasiIso_transportLocalSystemHom (R := R) hΦ b)
  haveI := M.quasiIso_projFibrationComparisonCochainMap τ hC hpC
  (isoOfQuasiIsoAt (M.cocycle.coefficientCochainComplexMap _ _ (transportLocalSystemHom hΦ b))
    (-n)).symm ≪≫ M.fibrationHomologyIso p n

/-- The isomorphism `TauCeti.BrownModel.liftingHomologyIso` for a transitive lifting function `Φ`
is compatible with `TauCeti.BrownModel.fibrationHomologyIso` along the map in homology induced by
transport `C_*(F'_b) → C_*(F)_Φ`. -/
@[reassoc (attr := simp)]
theorem homologyMap_coefficientCochainComplexMap_liftingHomologyIso_hom {p : C(E, B)}
    {Φ : MooreLiftingFunction p} (hΦ : Φ.IsTransitive) (hpC : range (endpoint p) ⊆ C) (n : ℕ) :
    letI := hΦ.mulAction b
    letI := hΦ.continuousSMul b
    haveI := M.quasiIso_projFibrationComparisonCochainMap τ hC hpC
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _ (transportLocalSystemHom hΦ b)) (-n) ≫
        (M.liftingHomologyIso τ hC hΦ hpC n).hom =
      (M.fibrationHomologyIso p n).hom := by
  simp [liftingHomologyIso]

end CW

end BrownModel

end TauCeti
