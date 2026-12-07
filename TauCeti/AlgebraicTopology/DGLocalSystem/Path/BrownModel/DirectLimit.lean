/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Pullback
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
public import TauCeti.AlgebraicTopology.Singular.Fibration.CompactApproximation
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence

/-!
# Brown's fibration theorem as a direct limit over approximations

Let `F₀ → F₁ → ⋯` be a sequence of path-connected spaces with maps `fₙ : Fₙ → Fₙ₊₁`, `d` a cocone
with apex `X`, with legs `dₙ : Fₙ → X`, and `q : E → X` any map. Pull the DG local system
`C_*(F'_q)` of `q` (`TauCeti.fibrationLocalSystem`) back to each stage, and compute the homology
`H(Fₙ; dₙ^* C_*(F'_q))` of the stage with these coefficients by a Brown model `Mₙ`
(`TauCeti.BrownModel`). A continuation cocycle `νₙ` lifting `fₙ` from `Mₙ` to `Mₙ₊₁` has a direct
map `H(Fₙ; fₙ^* dₙ₊₁^* C_*(F'_q)) → H(Fₙ₊₁; dₙ₊₁^* C_*(F'_q))`, and since `dₙ = dₙ₊₁ ∘ fₙ` these
direct maps form a direct system (`TauCeti.BrownModel.pullbackDirectSystem`).

Brown's theorem identifies each stage with the homology of the homotopy pullback,
`H(Fₙ; dₙ^* C_*(F'_q)) ≅ H_k(Fₙ ×_X E'_q)` (`TauCeti.BrownModel.pullbackFibrationHomologyIso`),
where `E'_q → X` is the Moore-path replacement of `q`. Under these identifications the direct maps
are the maps `(y, e) ↦ (fₙ y, e)` of base changes
(`TauCeti.BrownModel.homologyMap_directMap_pullbackFibrationHomologyIso_hom`, for any stage map
`φ` and any map `ψ` to `X`). Following them by `Fₙ ×_X E'_q → E'_q → E` gives a cocone over the
direct system with apex `H_k(E)` (`TauCeti.BrownModel.pullbackDirectSystemCocone`).

When the stages are `T1` and embedded in their colimit, and the map `colim Fₙ → X` induced by `d`
is a weak homotopy equivalence (as it is for the closed broken geodesics approximating a free loop
space), this cocone is a colimit (`TauCeti.BrownModel.isColimitPullbackDirectSystemCocone`):

`colimₙ H(Fₙ; dₙ^* C_*(F'_q)) ≅ H_k(E)`.

The homology of the base changes of the Hurewicz fibration `E'_q → X` is the colimit of their
homologies (`TauCeti.isColimitMapCoconeSingularHomologyPullbackOfIsColimit`), and the projection
`E'_q → E` is a homotopy equivalence. Brown models of path-connected stages and continuation
cocycles lifting the stage maps always exist, so the statement also holds for some choice of them
(`TauCeti.BrownModel.exists_isColimit_pullbackDirectSystemCocone`). This is the direct-limit form
of the fibration theorem of Barraud, Damian, Humilière and Oancea, read in Brown's model of each
stage instead of its Morse model.

## Main definitions

* `TauCeti.BrownModel.pullbackDirectSystem`: the direct system of the homologies of the stages with
  pulled-back coefficients, along direct maps.
* `TauCeti.BrownModel.pullbackDirectSystemCocone`: its cocone over the homology of the total space.

## Main results

* `TauCeti.BrownModel.homologyMap_directMap_pullbackFibrationHomologyIso_hom`: a direct map with
  pulled-back coefficients is the map of homotopy pullbacks.
* `TauCeti.BrownModel.isColimitPullbackDirectSystemCocone`: the homology of the total space is the
  colimit of the direct system.
* `TauCeti.BrownModel.exists_isColimit_pullbackDirectSystemCocone`: the same with chosen Brown
  models and continuation cocycles.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §13.2 (Proposition 13.2.3).
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory Limits HomologicalComplex MooreReplacement Topology

namespace BrownModel

section Transition

variable {E B B' X : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace X] [PathConnectedSpace B] [PathConnectedSpace B'] {b : B} {b' : B'} {x : X}
  {H : Type*} {R : Type} [CommRing R] {P Q : Type} {ind : P → ℤ} {indQ : Q → ℤ}
  (M : BrownModel B b H R P ind) (N : BrownModel B' b' H R Q indQ) {φ : C(B, B')} {hφ : φ b = b'}

omit [PathConnectedSpace B] in
/-- Coefficient maps of a Brown model compose, in homology. -/
@[reassoc]
private theorem homologyMap_coefficientCochainComplexMap_comp
    {𝓐 𝓑 𝓒 : DGLocalSystem.{0} B b R} (a : 𝓐 ⟶ 𝓑) (c : 𝓑 ⟶ 𝓒) (i : ℤ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _ (a ≫ c)) i =
      homologyMap (M.cocycle.coefficientCochainComplexMap _ _ a) i ≫
        homologyMap (M.cocycle.coefficientCochainComplexMap _ _ c) i := by
  rw [DGRightModuleCat.comp_eq_comp, RowFiniteTwistingCocycle.coefficientCochainComplexMap_comp,
    homologyMap_comp]

omit [PathConnectedSpace B] [PathConnectedSpace B'] in
/-- The direct map is natural in the coefficients, in homology. -/
@[reassoc]
private theorem homologyMap_pullback_map_directMap
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hφ)) N.cocycle)
    {𝓖 𝓗 : DGLocalSystem.{0} B' b' R} (g : 𝓖 ⟶ 𝓗) (i : ℤ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullback R φ hφ).map g)) i ≫ homologyMap (ν.directMap 𝓗) i =
      homologyMap (ν.directMap 𝓖) i ≫
        homologyMap (N.cocycle.coefficientCochainComplexMap _ _ g) i := by
  rw [← homologyMap_comp, ← homologyMap_comp,
    RowFiniteContinuationCocycle.coefficientCochainComplexMap_pullback_map_comp_directMap]

/-- The transition lemma `TauCeti.BrownModel.homologyMap_directMap_pullbackFibrationHomologyIso_hom`
for the Moore-path replacement `q' : E'_q → X` itself, through the quasi-isomorphisms of DG local
systems of its base changes. -/
private theorem homologyMap_directMap_fibrationHomologyIso_pullbackFst_hom
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hφ)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
          ((M.cocycle.map (loopChainMap R φ hφ)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hφ) (M.comparison x) -
        Finsupp.linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x))
    (ψ : C(B', X)) (hψ : ψ b' = x) (hχ : (ψ.comp φ) b = x) (q : C(E, X))
    (h : TopCat.of {y : B × MooreReplacement q // (ψ.comp φ) y.1 = endpoint q y.2} ⟶
      TopCat.of {y : B' × MooreReplacement q // ψ y.1 = endpoint q y.2})
    (hsq : (TopCat.pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q))).hom.comp h.hom =
      φ.comp (TopCat.pullbackFst (TopCat.ofHom (ψ.comp φ)) (TopCat.ofHom (endpoint q))).hom)
    (hh : h ≫ TopCat.pullbackSnd (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q)) =
      TopCat.pullbackSnd (TopCat.ofHom (ψ.comp φ)) (TopCat.ofHom (endpoint q))) (n : ℕ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackComp R ψ φ hψ hφ).hom.app
          (fibrationLocalSystem R (endpoint q) x))) (-n) ≫
      homologyMap (ν.directMap ((DGLocalSystem.pullback R ψ hψ).obj
        (fibrationLocalSystem R (endpoint q) x))) (-n) ≫
        (isoOfQuasiIsoAt (N.cocycle.coefficientCochainComplexMap _ _
          (fibrationLocalSystemPullbackSndMap R (endpoint q) ψ hψ)) (-n)).inv ≫
          (N.fibrationHomologyIso
            (TopCat.pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q))).hom n).hom =
      (isoOfQuasiIsoAt (M.cocycle.coefficientCochainComplexMap _ _
          (fibrationLocalSystemPullbackSndMap R (endpoint q) (ψ.comp φ) hχ)) (-n)).inv ≫
        (M.fibrationHomologyIso
          (TopCat.pullbackFst (TopCat.ofHom (ψ.comp φ)) (TopCat.ofHom (endpoint q))).hom n).hom ≫
          homologyMap ((normalizedCubicalChainComplex R).map h) n := by
  -- Paste the base-change squares, move the direct map across the base change along `ψ`, and
  -- read the direct map of the square of `h` as the map of total spaces.
  rw [Iso.eq_inv_comp, isoOfQuasiIsoAt_hom, ← homologyMap_comp_assoc,
    ← RowFiniteTwistingCocycle.coefficientCochainComplexMap_comp, ← DGRightModuleCat.comp_eq_comp,
    fibrationLocalSystemPullbackSndMap_comp_pullbackComp_hom_app R (endpoint q) ψ φ hψ hφ hχ h
      hsq hh, homologyMap_coefficientCochainComplexMap_comp, Category.assoc,
    homologyMap_pullback_map_directMap_assoc, isoOfQuasiIsoAt_hom_inv_id_assoc,
    fibrationHomologyIso_hom, fibrationHomologyIso_hom, ← homologyMap_comp_assoc,
    ← homologyMap_comp_assoc, ← RowFiniteContinuationCocycle.fibrationDirectMap_eq_comp_directMap,
    homologyMap_fibrationDirectMap_comp_projFibrationComparisonCochainMap M N ν hk_mem hk,
    homologyMap_comp_assoc]
  -- The source of `h` is the base change only up to unfolding the coercion of `TopCat.ofHom`,
  -- which `rw` and `simp` do not see through.
  exact congrArg (_ ≫ ·) (extendHomologyIso_hom_naturality
    ((normalizedCubicalChainComplex R).map h) ComplexShape.embeddingDownNat rfl)

/-- **Direct maps between stages are maps of homotopy pullbacks.** Let `φ : B → B'` be a map of
path-connected spaces, `ψ : B' → X` and `χ = ψ ∘ φ` maps to a space `X`, `q : E → X` any map, `M`
and `N` Brown models at `b` and `b'`, and `ν` a continuation cocycle lifting `φ` with its homotopy
`k`, as given by `TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`. Under the
isomorphisms `H(B; χ^* C_*(F'_q)) ≅ H_n(B ×_X E'_q)` and `H(B'; ψ^* C_*(F'_q)) ≅ H_n(B' ×_X E'_q)`
(`TauCeti.BrownModel.pullbackFibrationHomologyIso`), the direct map `φ_*` with coefficients in
`ψ^* C_*(F'_q)`, read through `χ^* = φ^* ψ^*`, is the map induced by the map
`h : B ×_X E'_q → B' ×_X E'_q`, `(y, e) ↦ (φ y, e)`, of base changes of the Moore-path
replacement `E'_q → X`. -/
@[reassoc]
theorem homologyMap_directMap_pullbackFibrationHomologyIso_hom
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hφ)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
          ((M.cocycle.map (loopChainMap R φ hφ)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hφ) (M.comparison x) -
        Finsupp.linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x))
    (ψ : C(B', X)) (hψ : ψ b' = x) (χ : C(B, X)) (hχ : χ b = x) (hψφ : ψ.comp φ = χ)
    (q : C(E, X))
    (h : TopCat.of {y : B × MooreReplacement q // χ y.1 = endpoint q y.2} ⟶
      TopCat.of {y : B' × MooreReplacement q // ψ y.1 = endpoint q y.2})
    (hh₁ : h ≫ TopCat.pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q)) =
      TopCat.pullbackFst (TopCat.ofHom χ) (TopCat.ofHom (endpoint q)) ≫ TopCat.ofHom φ)
    (hh₂ : h ≫ TopCat.pullbackSnd (TopCat.ofHom ψ) (TopCat.ofHom (endpoint q)) =
      TopCat.pullbackSnd (TopCat.ofHom χ) (TopCat.ofHom (endpoint q))) (n : ℕ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackCompOfEq R ψ φ χ hψ hφ hχ hψφ).hom.app
          (fibrationLocalSystem R q x))) (-n) ≫
      homologyMap (ν.directMap ((DGLocalSystem.pullback R ψ hψ).obj
        (fibrationLocalSystem R q x))) (-n) ≫
        (N.pullbackFibrationHomologyIso ψ hψ q n).hom =
      (M.pullbackFibrationHomologyIso χ hχ q n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map h) n := by
  subst hψφ
  set e := DGLocalSystem.pullbackComp R ψ φ hψ hφ
  set ι := fibrationLocalSystemMap R (b := x) (incl q) (endpoint_comp_incl q)
  -- Move the inclusion of `q` into its Moore-path replacement across the direct map and `e`.
  have hnat : e.hom.app (fibrationLocalSystem R q x) ≫
      (DGLocalSystem.pullback R φ hφ).map ((DGLocalSystem.pullback R ψ hψ).map ι) =
      (DGLocalSystem.pullback R (ψ.comp φ) hχ).map ι ≫
        e.hom.app (fibrationLocalSystem R (endpoint q) x) :=
    (e.hom.naturality ι).symm
  rw [DGLocalSystem.pullbackCompOfEq_rfl, pullbackFibrationHomologyIso_hom,
    pullbackFibrationHomologyIso_hom, ← homologyMap_pullback_map_directMap_assoc,
    ← homologyMap_coefficientCochainComplexMap_comp_assoc, hnat,
    homologyMap_coefficientCochainComplexMap_comp, Category.assoc,
    homologyMap_directMap_fibrationHomologyIso_pullbackFst_hom M N ν hk_mem hk ψ hψ hχ q h
      (congrArg TopCat.Hom.hom hh₁) hh₂ n]
  -- both sides now agree up to the local abbreviation `ι`
  simp only [Category.assoc]
  rfl

end Transition

section DirectLimit

variable {E : Type} [TopologicalSpace E] {F : ℕ ⥤ TopCat.{0}}
  (d : Cocone F) (q : C(E, d.pt)) {x : d.pt} {b : ∀ n, F.obj n}
  (hb : ∀ n, F.map (homOfLE (n.le_add_right 1)) (b n) = b (n + 1))
  (hx : ∀ n, d.ι.app n (b n) = x) {H : Type*} (R : Type) [CommRing R] {P : ℕ → Type}
  {ind : ∀ n, P n → ℤ} (M : ∀ n, BrownModel (F.obj n) (b n) H R (P n) (ind n))
  (ν : ∀ n, RowFiniteContinuationCocycle
    ((M n).cocycle.map (loopChainMap R (F.map (homOfLE (n.le_add_right 1))).hom (hb n)))
    (M (n + 1)).cocycle) (k : ℕ)

/-- The transition map `H(Fₙ; dₙ^* C_*(F'_q)) → H(Fₙ₊₁; dₙ₊₁^* C_*(F'_q))`, in degree `-k`, of the
direct system of the homologies of the stages `Fₙ` with coefficients pulled back along the legs
`dₙ` of a cocone: the direct map of the continuation cocycle `νₙ` lifting the stage map
`fₙ : Fₙ → Fₙ₊₁`, read through `dₙ = dₙ₊₁ ∘ fₙ`. -/
def pullbackDirectSystemMap (n : ℕ) :
    ((M n).cocycle.coefficientCochainComplex ((DGLocalSystem.pullback R (d.ι.app n).hom (hx n)).obj
      (fibrationLocalSystem R q x)).isDGRightModule).homology (-k) ⟶
    ((M (n + 1)).cocycle.coefficientCochainComplex ((DGLocalSystem.pullback R
      (d.ι.app (n + 1)).hom (hx (n + 1))).obj
        (fibrationLocalSystem R q x)).isDGRightModule).homology (-k) :=
  homologyMap ((M n).cocycle.coefficientCochainComplexMap _ _
      ((DGLocalSystem.pullbackCompOfEq R (d.ι.app (n + 1)).hom
        (F.map (homOfLE (n.le_add_right 1))).hom (d.ι.app n).hom (hx (n + 1)) (hb n) (hx n)
        (congrArg TopCat.Hom.hom (d.w _))).hom.app (fibrationLocalSystem R q x))) (-k) ≫
    homologyMap ((ν n).directMap ((DGLocalSystem.pullback R (d.ι.app (n + 1)).hom
      (hx (n + 1))).obj (fibrationLocalSystem R q x))) (-k)

/-- The transition map `TauCeti.BrownModel.pullbackDirectSystemMap` is the coefficient map of
`TauCeti.DGLocalSystem.pullbackCompOfEq` followed by the direct map of `νₙ`. The definition is not
exposed, so this is how it is unfolded. -/
theorem pullbackDirectSystemMap_def (n : ℕ) :
    pullbackDirectSystemMap d q hb hx R M ν k n =
      homologyMap ((M n).cocycle.coefficientCochainComplexMap _ _
          ((DGLocalSystem.pullbackCompOfEq R (d.ι.app (n + 1)).hom
            (F.map (homOfLE (n.le_add_right 1))).hom (d.ι.app n).hom (hx (n + 1)) (hb n) (hx n)
            (congrArg TopCat.Hom.hom (d.w _))).hom.app (fibrationLocalSystem R q x))) (-k) ≫
        homologyMap ((ν n).directMap ((DGLocalSystem.pullback R (d.ι.app (n + 1)).hom
          (hx (n + 1))).obj (fibrationLocalSystem R q x))) (-k) := by
  rw [pullbackDirectSystemMap]

/-- The **direct system of Brown models of the stages**: the homologies in degree `-k` of the
stages `Fₙ` of a sequence of path-connected spaces, with coefficients in the pullbacks
`dₙ^* C_*(F'_q)` of the DG local system of `q : E → X` along the legs of a cocone `d` with apex `X`,
computed by Brown models `Mₙ`, along the direct maps of continuation cocycles lifting the stage
maps (`TauCeti.BrownModel.pullbackDirectSystemMap`). Its objects and successor maps are read off
definitionally, as for `CategoryTheory.Functor.ofSequence`. -/
@[expose] def pullbackDirectSystem : ℕ ⥤ ModuleCat R :=
  Functor.ofSequence (pullbackDirectSystemMap d q hb hx R M ν k)

/-- The objects of the direct system are the homologies of the stages. -/
@[simp]
theorem pullbackDirectSystem_obj (n : ℕ) :
    (pullbackDirectSystem d q hb hx R M ν k).obj n =
      ((M n).cocycle.coefficientCochainComplex ((DGLocalSystem.pullback R (d.ι.app n).hom
        (hx n)).obj (fibrationLocalSystem R q x)).isDGRightModule).homology (-k) :=
  (rfl)

/-- The successor maps of the direct system are the transition maps. -/
@[simp]
theorem pullbackDirectSystem_map_homOfLE_succ (n : ℕ) :
    (pullbackDirectSystem d q hb hx R M ν k).map (homOfLE (n.le_add_right 1)) =
      pullbackDirectSystemMap d q hb hx R M ν k n :=
  Functor.ofSequence_map_homOfLE_succ _ n

variable [∀ n, PathConnectedSpace (F.obj n)]
  (hν : ∀ n, ∃ c : P n → cubicalChainModule (MoorePathFrom (F.obj (n + 1)) (b (n + 1))) H R,
    (∀ y, c y ∈ cubicalChainModuleGrading (MoorePathFrom (F.obj (n + 1)) (b (n + 1))) H R
      (-ind n y - 1)) ∧
    ∀ y, cubicalChainModuleDifferential (MoorePathFrom (F.obj (n + 1)) (b (n + 1))) H R (c y) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra (F.obj (n + 1)) (b (n + 1)) R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace (F.obj (n + 1)) (b (n + 1))) R) c
          (((M n).cocycle.map
            (loopChainMap R (F.map (homOfLE (n.le_add_right 1))).hom (hb n))).m y) =
      cubicalChainModuleLinearMap R
          (MoorePathFrom.map (F.map (homOfLE (n.le_add_right 1))).hom (hb n))
          ((M n).comparison y) -
        Finsupp.linearCombination (loopChainAlgebra (F.obj (n + 1)) (b (n + 1)) R)
          (M (n + 1)).comparison ((ν n).ν y))

/-- The map `H(Fₙ; dₙ^* C_*(F'_q)) → H_k(E)` of the cocone
`TauCeti.BrownModel.pullbackDirectSystemCocone`: Brown's theorem
`H(Fₙ; dₙ^* C_*(F'_q)) ≅ H_k(Fₙ ×_X E'_q)` (`TauCeti.BrownModel.pullbackFibrationHomologyIso`),
followed by the map induced by `Fₙ ×_X E'_q → E'_q → E`. -/
def pullbackDirectSystemCoconeι (n : ℕ) :
    ((M n).cocycle.coefficientCochainComplex ((DGLocalSystem.pullback R (d.ι.app n).hom (hx n)).obj
      (fibrationLocalSystem R q x)).isDGRightModule).homology (-k) ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of E)).homology k :=
  ((M n).pullbackFibrationHomologyIso (d.ι.app n).hom (hx n) q k).hom ≫
    homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom ((proj q).comp
      (TopCat.pullbackSnd (TopCat.ofHom (d.ι.app n).hom) (TopCat.ofHom (endpoint q))).hom))) k

/-- The map `TauCeti.BrownModel.pullbackDirectSystemCoconeι` is Brown's isomorphism followed by the
map of total spaces. The definition is not exposed, so this is how it is unfolded. -/
theorem pullbackDirectSystemCoconeι_def (n : ℕ) :
    pullbackDirectSystemCoconeι d q hx R M k n =
      ((M n).pullbackFibrationHomologyIso (d.ι.app n).hom (hx n) q k).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom ((proj q).comp
          (TopCat.pullbackSnd (TopCat.ofHom (d.ι.app n).hom)
            (TopCat.ofHom (endpoint q))).hom))) k := by
  rw [pullbackDirectSystemCoconeι]

include hν in
/-- The transition maps of `TauCeti.BrownModel.pullbackDirectSystem` are compatible with the maps
`TauCeti.BrownModel.pullbackDirectSystemCoconeι` to the homology of the total space. -/
@[reassoc]
theorem pullbackDirectSystemMap_comp_pullbackDirectSystemCoconeι (n : ℕ) :
    pullbackDirectSystemMap d q hb hx R M ν k n ≫
        pullbackDirectSystemCoconeι d q hx R M k (n + 1) =
      pullbackDirectSystemCoconeι d q hx R M k n := by
  obtain ⟨c, hc_mem, hc⟩ := hν n
  rw [pullbackDirectSystemMap, pullbackDirectSystemCoconeι, pullbackDirectSystemCoconeι,
    Category.assoc]
  -- The base changes along the legs are those of `Cocone.pullbackFunctor` only up to unfolding
  -- the coercions of `TopCat.ofHom`, so the transition lemma is applied up to defeq.
  refine (homologyMap_directMap_pullbackFibrationHomologyIso_hom_assoc (M n) (M (n + 1)) (ν n)
    hc_mem hc _ (hx (n + 1)) _ (hx n) _ q
    ((d.pullbackFunctor (TopCat.ofHom (endpoint q))).map (homOfLE (n.le_add_right 1)))
    (CommSq.pullbackMapOfCompEq_comp_pullbackFst _ _ _)
    ((CommSq.pullbackMapOfCompEq_comp_pullbackSnd _ _ _).trans (Category.comp_id _)) k _).trans ?_
  -- The map of base changes commutes with the projections to `E'_q`, hence to `E`.
  have hm : (d.pullbackFunctor (TopCat.ofHom (endpoint q))).map (homOfLE (n.le_add_right 1)) ≫
      TopCat.ofHom ((proj q).comp (TopCat.pullbackSnd (TopCat.ofHom (d.ι.app (n + 1)).hom)
        (TopCat.ofHom (endpoint q))).hom) =
      TopCat.ofHom ((proj q).comp (TopCat.pullbackSnd (TopCat.ofHom (d.ι.app n).hom)
        (TopCat.ofHom (endpoint q))).hom) :=
    congrArg (· ≫ TopCat.ofHom (proj q))
      ((CommSq.pullbackMapOfCompEq_comp_pullbackSnd _ _ _).trans (Category.comp_id _))
  exact congrArg (_ ≫ ·) ((homologyMap_comp _ _ _).symm.trans (congrArg (homologyMap · k)
    (((normalizedCubicalChainComplex R).map_comp _ _).symm.trans (congrArg _ hm))))

include hν in
/-- The cocone of the direct system `TauCeti.BrownModel.pullbackDirectSystem` over the homology
`H_k(E)` of the total space, with the maps `TauCeti.BrownModel.pullbackDirectSystemCoconeι` given by
Brown's theorem on each stage. Its apex and maps are read off definitionally
(`TauCeti.BrownModel.pullbackDirectSystemCocone_pt`,
`TauCeti.BrownModel.pullbackDirectSystemCocone_ι_app`). -/
@[expose] def pullbackDirectSystemCocone : Cocone (pullbackDirectSystem d q hb hx R M ν k) where
  pt := ((normalizedCubicalChainComplex R).obj (TopCat.of E)).homology k
  ι := NatTrans.ofSequence (pullbackDirectSystemCoconeι d q hx R M k) fun n ↦ by
    rw [pullbackDirectSystem_map_homOfLE_succ]
    exact (pullbackDirectSystemMap_comp_pullbackDirectSystemCoconeι d q hb hx R M ν k hν n).trans
      (Category.comp_id _).symm

/-- The apex of the cocone is the homology of the total space. -/
@[simp]
theorem pullbackDirectSystemCocone_pt :
    (pullbackDirectSystemCocone d q hb hx R M ν k hν).pt =
      ((normalizedCubicalChainComplex R).obj (TopCat.of E)).homology k :=
  (rfl)

/-- The maps of the cocone are `TauCeti.BrownModel.pullbackDirectSystemCoconeι`. -/
@[simp]
theorem pullbackDirectSystemCocone_ι_app (n : ℕ) :
    (pullbackDirectSystemCocone d q hb hx R M ν k hν).ι.app n =
      pullbackDirectSystemCoconeι d q hx R M k n :=
  (rfl)

/-- **The direct-limit form of Brown's fibration theorem.** Let `Fₙ` be a sequence of
path-connected `T1` spaces with embedded stages, `c` its colimit and `d` a cocone with apex `X`
whose induced map `colim Fₙ → X` is a weak homotopy equivalence, as for the finite-dimensional
approximations of a free loop space by broken geodesics. Let `q : E → X` be any map, `Mₙ` Brown
models of the stages and `νₙ` continuation cocycles lifting the stage maps, with their homotopies.
Then `H_k(E)` is the colimit of the homologies `H(Fₙ; dₙ^* C_*(F'_q))` in degree `-k` along the
direct maps of the `νₙ`, through Brown's theorem on each stage. -/
def isColimitPullbackDirectSystemCocone {c : Cocone F} (hc : IsColimit c)
    [∀ n, T1Space (F.obj n)] (hι : ∀ n, IsEmbedding (c.ι.app n))
    (hd : (hc.desc d).hom.IsWeakHomotopyEquivalence) :
    IsColimit (pullbackDirectSystemCocone d q hb hx R M ν k hν) := by
  -- The cubical homologies of the base changes of the Moore-path replacement `E'_q → X` along the
  -- legs have colimit `H_k(E'_q)`, by the singular statement and the cubical comparison.
  have hE := (IsColimit.mapCoconeEquiv (singularCubicalHomologyNatIso R k))
    (isColimitMapCoconeSingularHomologyPullbackOfIsColimit (ModuleCat.of R R) k hc d hι hd
      (p := TopCat.ofHom (endpoint q)) (IsHurewiczFibration.mem_serreFibrations
        (p := TopCat.ofHom (endpoint q)) (isHurewiczFibration_endpoint.{0} q)))
  -- Brown's theorem on the stages is an isomorphism from the direct system to these homologies.
  let α : pullbackDirectSystem d q hb hx R M ν k ⟶
      d.pullbackFunctor (TopCat.ofHom (endpoint q)) ⋙
        normalizedCubicalChainComplex R ⋙ HomologicalComplex.homologyFunctor _ _ k :=
    NatTrans.ofSequence
      (fun n ↦ ((M n).pullbackFibrationHomologyIso (d.ι.app n).hom (hx n) q k).hom) fun n ↦ by
        obtain ⟨c, hc_mem, hc⟩ := hν n
        rw [pullbackDirectSystem_map_homOfLE_succ, pullbackDirectSystemMap]
        exact (Category.assoc _ _ _).trans (homologyMap_directMap_pullbackFibrationHomologyIso_hom
          (M n) (M (n + 1)) (ν n) hc_mem hc _ (hx (n + 1)) _ (hx n) _ q _
          (CommSq.pullbackMapOfCompEq_comp_pullbackFst _ _ _)
          ((CommSq.pullbackMapOfCompEq_comp_pullbackSnd _ _ _).trans (Category.comp_id _)) k)
  have : ∀ n, IsIso (α.app n) := fun n ↦
    inferInstanceAs (IsIso ((M n).pullbackFibrationHomologyIso (d.ι.app n).hom (hx n) q k).hom)
  have : IsIso α := NatIso.isIso_of_isIso_app α
  have hK := (IsColimit.precomposeHomEquiv (asIso α) _).symm hE
  -- The projection `E'_q → E` is a homotopy equivalence, so it induces an isomorphism on homology.
  have : QuasiIsoAt ((normalizedCubicalChainComplex R).map (TopCat.ofHom (proj q))) k :=
    ((isWeakHomotopyEquivalence_proj q).quasiIso_normalizedCubicalChainComplex_map R).quasiIsoAt k
  refine IsColimit.ofIsoColimit hK (Cocone.ext
    (isoOfQuasiIsoAt ((normalizedCubicalChainComplex R).map (TopCat.ofHom (proj q))) k)
    fun n ↦ ?_)
  -- The leg of the precomposed cocone is Brown's isomorphism followed by the projection
  -- `Fₙ ×_X E'_q → E'_q`; composing with `E'_q → E` gives the leg of the cocone.
  rw [pullbackDirectSystemCocone_ι_app, pullbackDirectSystemCoconeι]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((homologyMap_comp _ _ _).symm.trans
    (congrArg (homologyMap · k) ((normalizedCubicalChainComplex R).map_comp _ _).symm)))

/-- **The direct-limit form of Brown's fibration theorem, with chosen models.** In the setting of
`TauCeti.BrownModel.isColimitPullbackDirectSystemCocone`, Brown models of the path-connected stages
and continuation cocycles lifting the stage maps, with their homotopies, exist, and for any such
choice `H_k(E)` is the colimit of the homologies `H(Fₙ; dₙ^* C_*(F'_q))` in degree `-k`. -/
theorem exists_isColimit_pullbackDirectSystemCocone {c : Cocone F} (hc : IsColimit c)
    [∀ n, T1Space (F.obj n)]
    (hι : ∀ n, IsEmbedding (c.ι.app n)) (hd : (hc.desc d).hom.IsWeakHomotopyEquivalence)
    (H : Type*) :
    ∃ (P : ℕ → Type) (ind : ∀ n, P n → ℤ) (M : ∀ n, BrownModel (F.obj n) (b n) H R (P n) (ind n))
      (ν : ∀ n, RowFiniteContinuationCocycle
        ((M n).cocycle.map (loopChainMap R (F.map (homOfLE (n.le_add_right 1))).hom (hb n)))
        (M (n + 1)).cocycle)
      (hν : ∀ n, ∃ c : P n → cubicalChainModule (MoorePathFrom (F.obj (n + 1)) (b (n + 1))) H R,
        (∀ y, c y ∈ cubicalChainModuleGrading (MoorePathFrom (F.obj (n + 1)) (b (n + 1))) H R
          (-ind n y - 1)) ∧
        ∀ y, cubicalChainModuleDifferential (MoorePathFrom (F.obj (n + 1)) (b (n + 1))) H R (c y) +
            rowFiniteSignedMap (R := R) (A := loopChainAlgebra (F.obj (n + 1)) (b (n + 1)) R)
              (𝒜 := cubicalChainGrading (MooreLoopSpace (F.obj (n + 1)) (b (n + 1))) R) c
              (((M n).cocycle.map
                (loopChainMap R (F.map (homOfLE (n.le_add_right 1))).hom (hb n))).m y) =
          cubicalChainModuleLinearMap R
              (MoorePathFrom.map (F.map (homOfLE (n.le_add_right 1))).hom (hb n))
              ((M n).comparison y) -
            Finsupp.linearCombination (loopChainAlgebra (F.obj (n + 1)) (b (n + 1)) R)
              (M (n + 1)).comparison ((ν n).ν y)),
      Nonempty (IsColimit (pullbackDirectSystemCocone d q hb hx R M ν k hν)) := by
  choose P ind hM using fun n ↦ nonempty_brownModel H R (b n)
  let M n := (hM n).some
  choose ν κ hκ_mem hκ using fun n ↦ exists_rowFiniteContinuationCocycle_map_homotopy (M n)
    (M (n + 1)) (F.map (homOfLE (n.le_add_right 1))).hom (hb n)
  exact ⟨P, ind, M, ν, fun n ↦ ⟨κ n, hκ_mem n, hκ n⟩,
    ⟨isColimitPullbackDirectSystemCocone d q hb hx R M ν k _ hc hι hd⟩⟩

end DirectLimit

end BrownModel

end TauCeti
