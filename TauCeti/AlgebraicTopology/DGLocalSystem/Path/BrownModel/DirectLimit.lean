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

* `TauCeti.BrownModel.pullbackDirectSystemMap_comp_pullbackFibrationHomologyIso_hom`: Brown's
  isomorphisms carry the transition maps to the maps of base changes.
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

include hν in
/-- **Brown's isomorphisms are natural along the direct system.** The transition map
`TauCeti.BrownModel.pullbackDirectSystemMap` followed by Brown's isomorphism
`H(Fₙ₊₁; dₙ₊₁^* C_*(F'_q)) ≅ H_k(Fₙ₊₁ ×_X E'_q)` is Brown's isomorphism at `Fₙ` followed by the map
`Fₙ ×_X E'_q → Fₙ₊₁ ×_X E'_q` of base changes. -/
@[reassoc]
theorem pullbackDirectSystemMap_comp_pullbackFibrationHomologyIso_hom (n : ℕ) :
    pullbackDirectSystemMap d q hb hx R M ν k n ≫
        ((M (n + 1)).pullbackFibrationHomologyIso (d.ι.app (n + 1)).hom (hx (n + 1)) q k).hom =
      ((M n).pullbackFibrationHomologyIso (d.ι.app n).hom (hx n) q k).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map
          ((d.pullbackFunctor (TopCat.ofHom (endpoint q))).map (homOfLE (n.le_add_right 1))))
          k := by
  obtain ⟨c, hc_mem, hc⟩ := hν n
  rw [pullbackDirectSystemMap, Category.assoc]
  -- The base changes along the legs are those of `Cocone.pullbackFunctor` only up to unfolding
  -- the coercions of `TopCat.ofHom`, so the transition lemma is applied up to defeq.
  exact homologyMap_directMap_pullbackFibrationHomologyIso_hom (M n) (M (n + 1)) (ν n) hc_mem hc _
    (hx (n + 1)) _ (hx n) _ q _ (CommSq.pullbackMapOfCompEq_comp_pullbackFst _ _ _)
    ((CommSq.pullbackMapOfCompEq_comp_pullbackSnd _ _ _).trans (Category.comp_id _)) k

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
  -- The map of base changes commutes with the projections to `E'_q`, hence to `E`.
  have hm : (d.pullbackFunctor (TopCat.ofHom (endpoint q))).map (homOfLE (n.le_add_right 1)) ≫
      TopCat.ofHom ((proj q).comp (TopCat.pullbackSnd (TopCat.ofHom (d.ι.app (n + 1)).hom)
        (TopCat.ofHom (endpoint q))).hom) =
      TopCat.ofHom ((proj q).comp (TopCat.pullbackSnd (TopCat.ofHom (d.ι.app n).hom)
        (TopCat.ofHom (endpoint q))).hom) :=
    congrArg (· ≫ TopCat.ofHom (proj q))
      ((CommSq.pullbackMapOfCompEq_comp_pullbackSnd _ _ _).trans (Category.comp_id _))
  rw [pullbackDirectSystemCoconeι, pullbackDirectSystemCoconeι,
    pullbackDirectSystemMap_comp_pullbackFibrationHomologyIso_hom_assoc d q hb hx R M ν k hν n,
    ← hm]
  -- Split the map of total spaces by functoriality of `H_k`. The base changes along the legs are
  -- those of `Cocone.pullbackFunctor` only up to unfolding, so `rw` cannot do this step.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((normalizedCubicalChainComplex R ⋙ homologyFunctor _ _ k).map_comp _ _).symm)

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
whose induced map `colim Fₙ → X` is a weak homotopy equivalence. Let `q : E → X` be any map, `Mₙ`
Brown models of the stages and `νₙ` continuation cocycles lifting the stage maps, with their
homotopies.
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
        rw [pullbackDirectSystem_map_homOfLE_succ]
        exact pullbackDirectSystemMap_comp_pullbackFibrationHomologyIso_hom d q hb hx R M ν k hν n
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
  rw [pullbackDirectSystemCocone_ι_app, pullbackDirectSystemCoconeι, TopCat.ofHom_comp,
    Functor.map_comp, homologyMap_comp]
  simp only [Cocone.precompose_obj_ι, NatTrans.comp_app, asIso_hom, Functor.mapCocone_ι_app,
    Cocone.pullback_ι_app, isoOfQuasiIsoAt_hom]
  -- What remains is associativity up to two unfoldings that `rw` and `simp` cannot perform, since
  -- the type of the base change depends on them: `α.app n` is Brown's isomorphism
  -- (`NatTrans.ofSequence_app`), and `H_k` of `TopCat.pullbackSnd (d.ι.app n) _` is
  -- `homologyMap` of `TopCat.pullbackSnd (TopCat.ofHom (d.ι.app n).hom) _`
  -- (`Functor.comp_map`, `TopCat.ofHom_hom`).
  exact Category.assoc _ _ _

/-- **The direct-limit form of Brown's fibration theorem, with chosen models.** In the setting of
`TauCeti.BrownModel.isColimitPullbackDirectSystemCocone`, there exist Brown models of the
path-connected stages and continuation cocycles lifting the stage maps, with their homotopies, for
which `TauCeti.BrownModel.pullbackDirectSystemCocone` is a colimit: `H_k(E)` is the colimit of the
homologies `H(Fₙ; dₙ^* C_*(F'_q))` in degree `-k`. That the cocone is a colimit for every such
choice is `TauCeti.BrownModel.isColimitPullbackDirectSystemCocone`. -/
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
