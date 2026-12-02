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
`E` itself (`TauCeti.BrownModel.projFibrationComparisonCochainMap`). This form is natural in maps
`h : E → E''` over `B`: on coefficients `h` acts through the map of DG local systems
`TauCeti.fibrationLocalSystemMap`, and on chains by push-forward
(`TauCeti.BrownModel.coefficientCochainComplexMap_comp_projFibrationComparisonCochainMap`). In
homology it gives the fibration theorem of Barraud, Damian, Humilière and Oancea for a Brown model,

`H^{-n}(C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m) ≅ H_n(E)`

(`TauCeti.BrownModel.fibrationHomologyIso`), with the homology of the chains on `E` in degree `n`
on the right, natural in maps over `B`
(`TauCeti.BrownModel.homologyMap_coefficientCochainComplexMap_fibrationHomologyIso_hom`): the map
of DG local systems induced by `h` corresponds to the map `h_*` of total spaces. The right-hand
side is cubical singular homology, which `TauCeti.singularCubicalHomologyIso` identifies with
singular homology. No fibration hypothesis on `p` is needed.

When `p` has a transitive Moore lifting function `Φ`, transport `C_*(F'_b) → C_*(F)_Φ` onto the
chains on the fibre `F = p⁻¹(b)` is a quasi-isomorphism of DG local systems
(`TauCeti.isQuasiIso_transportLocalSystemHom`), and the twisted complex of a Brown model, being
semi-free, carries it to a quasi-isomorphism. So the homology of `B` with coefficients in
`C_*(F)_Φ` is the homology of `E` too (`TauCeti.BrownModel.liftingHomologyIso`).

## Main definitions

* `TauCeti.BrownModel.projFibrationComparisonCochainMap`: the fibration comparison followed by the
  projection `E' → E`, as a cochain map to the reindexed normalized cubical chains of `E`.
* `TauCeti.BrownModel.fibrationHomologyIso`: for a CW base, the isomorphism from the homology of
  `B` with coefficients in `C_*(F'_b)`, computed by `M`, to the homology of `E`.
* `TauCeti.BrownModel.liftingHomologyIso`: the same with coefficients in `C_*(F)_Φ`, for a
  transitive lifting function `Φ`.

## Main results

* `TauCeti.BrownModel.quasiIso_fibrationComparisonCochainMap_iff`: the fibration comparison is a
  quasi-isomorphism exactly when every relative cycle is a relative boundary.
* `TauCeti.BrownModel.quasiIso_fibrationComparisonCochainMap`,
  `TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap`: for a CW base, both comparisons
  are quasi-isomorphisms.
* `TauCeti.BrownModel.homologyMap_coefficientCochainComplexMap_fibrationHomologyIso_hom`:
  naturality of the homology isomorphism in maps over `B`.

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
            cubicalChainModuleDifferential (MooreReplacement p) H R w' = w := by
  have hD := M.cocycle.isHomogeneous_coefficientDifferential
    (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
  have hd := cubicalChainModuleDifferential_isHomogeneous (MooreReplacement p) H R
  have hΨ := M.isHomogeneous_fibrationComparison (H := H) p
  -- The coefficient complex is a graded cochain complex only up to unfolding, which `rw` does
  -- not see through; the term-mode `Iff.trans` elaborates up to definitional unfolding.
  refine ((quasiIso_iff_comp_right _ _).trans (quasiIso_gradedCochainComplexHom_iff _ _ _)).trans
    ⟨?_, ?_⟩
  · -- A relative cycle splits into homogeneous relative cycles, which are relative boundaries.
    intro h u w hu hw
    obtain ⟨u', w', -, hu', huw'⟩ := exists_relative_boundary_of_forall_homogeneous
      (A := ⊥) (S := ⊥) (T := ⊤) hD hd hΨ
      (fun _ _ hx ↦ by simp [(Submodule.mem_bot R).1 hx])
      (fun _ _ hx ↦ by simp [(Submodule.mem_bot R).1 hx])
      (fun _ _ _ ↦ Submodule.mem_top)
      (fun i x hx y hy hdx _ hxy ↦ by
        obtain ⟨u, -, v, -, hu, huv⟩ := h (i - 1) x y (by rwa [sub_add_cancel]) hy
          ((Submodule.mem_bot R).1 hdx) (sub_eq_zero.1 ((Submodule.mem_bot R).1 hxy))
        exact ⟨u, v, Submodule.mem_top, by simp [hu], by simp [huv]⟩)
      (x := u) (y := w) ((Submodule.mem_bot R).2 hu) Submodule.mem_top (by simp [hw])
    exact ⟨u', w', by simpa [sub_eq_zero] using hu', by simpa [sub_eq_zero] using huw'⟩
  · -- The homogeneous components of a relative boundary in the right degrees still work.
    intro h n x y hx hy hdx hxy
    obtain ⟨u, v, hu, huv⟩ := h x y hdx hxy
    refine ⟨_, SetLike.coe_mem (DirectSum.decompose (rowFiniteTotalGrading
        (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R) ind) u n), _,
      SetLike.coe_mem (DirectSum.decompose (cubicalChainModuleGrading (MooreReplacement p) H R) v
        (n - 1)), ?_, ?_⟩
    · rw [hD.map_decompose, hu, DirectSum.decompose_of_mem_same _ hx]
    · have hdec := congrArg (fun z ↦ (DirectSum.decompose
        (cubicalChainModuleGrading (MooreReplacement p) H R) z n :
          cubicalChainModule (MooreReplacement p) H R)) huv
      simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
        DirectSum.decompose_of_mem_same _ hy] at hdec
      rw [hΨ.map_decompose, add_zero, ← hdec, decompose_cubicalChainModuleDifferential]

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
  have key : M.cocycle.coefficientCochainComplexMap _ _ (fibrationLocalSystemMap R h hh) ≫
      projFibrationComparisonGradedHom M p'' =
        projFibrationComparisonGradedHom M p ≫
          cubicalChainModuleCochainComplexHom (G := H) (G' := H) R h := by
    -- Both sides are graded cochain maps of composite linear maps, which agree by the
    -- naturality of the comparison on elements.
    refine (gradedCochainComplexHom_comp _ _ _ _ _ _).symm.trans (Eq.trans ?_
      (gradedCochainComplexHom_comp _ _ _ _ _ _))
    congr 1
    refine LinearMap.ext fun u ↦ ?_
    simp only [LinearMap.comp_apply]
    rw [← cubicalChainModuleLinearMap_proj_fibrationComparison_mapRange M h hh u]
    congr 2
    ext x : 1
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      LinearMap.restrictScalars_apply]
    exact fibrationLocalSystemMap_apply R h hh (u x)
  exact ((reassoc_of% key) _).trans ((congrArg (_ ≫ ·)
    (cubicalChainModuleCochainComplexHom_comp_cubicalChainModuleCochainComplexIso_hom h)).trans
      (Category.assoc _ _ _).symm)

end Comparison

/-! ### Brown models over a CW complex -/

section CW

variable {E E'' B : Type} [TopologicalSpace E] [TopologicalSpace E''] [TopologicalSpace B]
  [T2Space B] {b : B} {C : Set B} [CWComplex C] {H : Type*} {R : Type} [CommRing R] {P : Type}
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
  have hproj : (homotopyEquiv p).symm.toFun = proj p :=
    ContinuousMap.ext fun x ↦ congrFun (coe_homotopyEquiv_symm p) x
  have := (homotopyEquiv p).symm.quasiIso_normalizedCubicalChainComplex_map (k := R)
  rw [hproj] at this
  rw [← fibrationComparisonCochainMap_comp_extendMap]
  infer_instance

include τ hC in
/-- **Brown's theorem in homology**, the fibration theorem of Barraud, Damian, Humilière and
Oancea for a Brown model. Let `C ⊆ B` be a CW complex containing the path component of `b`, and
`p : E → B` a map whose Moore-path replacement has its end points in `C`, for instance any map
when `C = B` is path connected. For every Brown model `M` at `b`, the homology in degree `-n` of
the twisted complex of `M` with coefficients in the DG local system `C_*(F'_b)` of `p`, the
homology of `B` with coefficients in `C_*(F'_b)`, is isomorphic to the cubical singular homology
`H_n(E)` of the total space, through the fibration comparison followed by the projection
`E' → E`. -/
def fibrationHomologyIso {p : C(E, B)} (hpC : range (endpoint p) ⊆ C) (n : ℕ) :
    (M.cocycle.coefficientCochainComplex
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of E)).homology n :=
  haveI := M.quasiIso_projFibrationComparisonCochainMap τ hC hpC
  isoOfQuasiIsoAt (M.projFibrationComparisonCochainMap p) (-n) ≪≫
    ((normalizedCubicalChainComplex R).obj (TopCat.of E)).extendHomologyIso
      ComplexShape.embeddingDownNat rfl

/-- The isomorphism `TauCeti.BrownModel.fibrationHomologyIso` is induced by the fibration
comparison to the chains on `E`, followed by the identification of the homology of the reindexed
chain complex. -/
@[simp]
theorem fibrationHomologyIso_hom {p : C(E, B)} (hpC : range (endpoint p) ⊆ C) (n : ℕ) :
    (M.fibrationHomologyIso τ hC hpC n).hom =
      homologyMap (M.projFibrationComparisonCochainMap p) (-n) ≫
        (((normalizedCubicalChainComplex R).obj (TopCat.of E)).extendHomologyIso
          ComplexShape.embeddingDownNat rfl).hom :=
  (rfl)

/-- **Naturality of Brown's theorem in maps over `B`.** Let `h : E → E''` be a map over `B`, from
`p` to `p''`, both of whose Moore-path replacements have their end points in `C`. Under the
isomorphisms `TauCeti.BrownModel.fibrationHomologyIso`, the map in homology induced by the map of
DG local systems `TauCeti.fibrationLocalSystemMap` of `h` is the map `h_*` in the homology of the
total spaces. -/
@[reassoc]
theorem homologyMap_coefficientCochainComplexMap_fibrationHomologyIso_hom {p : C(E, B)}
    {p'' : C(E'', B)} (h : C(E, E'')) (hh : p''.comp h = p) (hpC : range (endpoint p) ⊆ C)
    (hpC'' : range (endpoint p'') ⊆ C) (n : ℕ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _ (fibrationLocalSystemMap R h hh))
        (-n) ≫ (M.fibrationHomologyIso τ hC hpC'' n).hom =
      (M.fibrationHomologyIso τ hC hpC n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom h)) n := by
  rw [fibrationHomologyIso_hom, fibrationHomologyIso_hom, ← homologyMap_comp_assoc,
    coefficientCochainComplexMap_comp_projFibrationComparisonCochainMap, homologyMap_comp_assoc,
    extendHomologyIso_hom_naturality, Category.assoc]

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
  (isoOfQuasiIsoAt (M.cocycle.coefficientCochainComplexMap _ _ (transportLocalSystemHom hΦ b))
    (-n)).symm ≪≫ M.fibrationHomologyIso τ hC hpC n

/-- The isomorphism `TauCeti.BrownModel.liftingHomologyIso` for a transitive lifting function `Φ`
is compatible with `TauCeti.BrownModel.fibrationHomologyIso` along the map in homology induced by
transport `C_*(F'_b) → C_*(F)_Φ`. -/
@[reassoc]
theorem homologyMap_coefficientCochainComplexMap_liftingHomologyIso_hom {p : C(E, B)}
    {Φ : MooreLiftingFunction p} (hΦ : Φ.IsTransitive) (hpC : range (endpoint p) ⊆ C) (n : ℕ) :
    letI := hΦ.mulAction b
    letI := hΦ.continuousSMul b
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _ (transportLocalSystemHom hΦ b)) (-n) ≫
        (M.liftingHomologyIso τ hC hΦ hpC n).hom =
      (M.fibrationHomologyIso τ hC hpC n).hom := by
  simp [liftingHomologyIso]

end CW

end BrownModel

end TauCeti
