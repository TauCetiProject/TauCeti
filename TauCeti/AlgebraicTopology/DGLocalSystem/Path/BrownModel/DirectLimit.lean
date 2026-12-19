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

Let `F₀ → F₁ → ⋯` be a sequence of spaces with maps `fₙ : Fₙ → Fₙ₊₁` and base points `bₙ ∈ Fₙ`
with `fₙ bₙ = bₙ₊₁`, `d` a cocone with apex `X`, with legs `dₙ : Fₙ → X`, and `q : E → X` any map.
Pull the DG local system `C_*(F'_q)` of `q` (`TauCeti.fibrationLocalSystem`) back to each stage, and
compute the homology `H(Fₙ; dₙ^* C_*(F'_q))` of the stage with these coefficients by a Brown model
`Mₙ` at `bₙ` (`TauCeti.BrownModel`). A continuation cocycle `νₙ` lifting `fₙ` from `Mₙ` to `Mₙ₊₁`
has a direct map `H(Fₙ; fₙ^* dₙ₊₁^* C_*(F'_q)) → H(Fₙ₊₁; dₙ₊₁^* C_*(F'_q))`, and since
`dₙ = dₙ₊₁ ∘ fₙ` these direct maps form a direct system
(`TauCeti.BrownModel.pullbackDirectSystem`).

The stages need not be path connected: a Brown model at `bₙ` only sees the path component of `bₙ`.
Brown's theorem over that path component identifies each stage with the homology of the part of
the homotopy pullback `Fₙ ×_X E'_q` over the path component of `bₙ`
(`TauCeti.BrownModel.pullbackFibrationHomologyIsoPreimagePathComponent`), where `E'_q → X` is the
Moore-path replacement of `q`. Under these identifications the direct maps are the restrictions of
the maps `(y, e) ↦ (fₙ y, e)` of base changes to these parts
(`TauCeti.pathComponentPullbackFunctor`; in the namespace `TauCeti.BrownModel`,
`pullbackDirectSystemMap_comp_pullbackFibrationHomologyIsoPreimagePathComponent_hom`).
Following them by the projections to `E'_q` and by `E'_q → E` gives a cocone over the direct system
with apex `H_k(E)` (`TauCeti.BrownModel.pullbackDirectSystemCocone`).

When the stages are `T1` and embedded in their colimit, the map `colim Fₙ → X` induced by `d` is a
weak homotopy equivalence and `X` is path connected (as for the parts of the distance cuts whose
closed broken geodesics are contractible, approximating the contractible free loops of a
manifold), this cocone is a colimit (`TauCeti.BrownModel.isColimitPullbackDirectSystemCocone`):

`colimₙ H(Fₙ; dₙ^* C_*(F'_q)) ≅ H_k(E)`.

The homology of the Hurewicz fibration `E'_q → X` is the colimit of the homologies of the parts of
its base changes over the path components of the base points
(`TauCeti.isColimitMapCoconeSingularHomologyPathComponentPullbackCocone`): since `X`, hence the
colimit, is path connected, every point of a stage is joined to the base point in some later stage.
The projection `E'_q → E` is a homotopy equivalence. Brown models of the stages and continuation
cocycles lifting the stage maps always exist, so the statement also holds for some choice of them
(`TauCeti.BrownModel.exists_isColimit_pullbackDirectSystemCocone`). This is the direct-limit form
of the fibration theorem of Barraud, Damian, Humilière and Oancea, read in Brown's model of each
stage instead of its Morse model.

## Main definitions

* `TauCeti.BrownModel.pullbackDirectSystem`: the direct system of the homologies of the stages with
  pulled-back coefficients, along direct maps.
* `TauCeti.BrownModel.pullbackDirectSystemCocone`: its cocone over the homology of the total space.

## Main results

* `pullbackDirectSystemMap_comp_pullbackFibrationHomologyIsoPreimagePathComponent_hom`, in the
  namespace `TauCeti.BrownModel`: Brown's isomorphisms carry the transition maps to the maps of
  base changes, restricted to the parts over the path components of the base points.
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
stages `Fₙ` of a sequence of spaces, with coefficients in the pullbacks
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

variable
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
`H(Fₙ₊₁; dₙ₊₁^* C_*(F'_q)) ≅ H_k(Fₙ₊₁ ×_X E'_q)` over the path component of `bₙ₊₁` is Brown's
isomorphism at `Fₙ` followed by the map of base changes `Fₙ ×_X E'_q → Fₙ₊₁ ×_X E'_q`, restricted to
the parts over the path components of the base points
(`TauCeti.pathComponentPullbackFunctor`). -/
@[reassoc]
theorem pullbackDirectSystemMap_comp_pullbackFibrationHomologyIsoPreimagePathComponent_hom
    (n : ℕ) :
    pullbackDirectSystemMap d q hb hx R M ν k n ≫
        ((M (n + 1)).pullbackFibrationHomologyIsoPreimagePathComponent (d.ι.app (n + 1)).hom
          (hx (n + 1)) q k).hom =
      ((M n).pullbackFibrationHomologyIsoPreimagePathComponent (d.ι.app n).hom (hx n) q k).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map
          ((pathComponentPullbackFunctor d (TopCat.ofHom (endpoint q)) hb).map
            (homOfLE (n.le_add_right 1)))) k := by
  obtain ⟨c, hc_mem, hc⟩ := hν n
  rw [pullbackDirectSystemMap, Category.assoc]
  -- The base changes along the legs are those of `Cocone.pullbackFunctor` only up to unfolding
  -- the coercions of `TopCat.ofHom`, so the transition lemma is applied up to defeq.
  exact homologyMap_directMap_pullbackFibrationHomologyIsoPreimagePathComponent_hom (M n)
    (M (n + 1)) (ν n) hc_mem hc _ (hx (n + 1)) _ (hx n) _ q _
    (CommSq.pullbackMapOfCompEq_comp_pullbackFst _ _ _)
    ((CommSq.pullbackMapOfCompEq_comp_pullbackSnd _ _ _).trans (Category.comp_id _)) _
    (coe_pathComponentPullbackFunctor_map_homOfLE_succ_apply d _ hb n) k

/-- The map `H(Fₙ; dₙ^* C_*(F'_q)) → H_k(E)` of the cocone
`TauCeti.BrownModel.pullbackDirectSystemCocone`: Brown's theorem over the path component of `bₙ`,
`H(Fₙ; dₙ^* C_*(F'_q)) ≅ H_k(Fₙ ×_X E'_q |_{path component of bₙ})`
(`TauCeti.BrownModel.pullbackFibrationHomologyIsoPreimagePathComponent`), followed by the map
induced by the projection of that part to `E'_q`, then by `E'_q → E`. -/
def pullbackDirectSystemCoconeι (n : ℕ) :
    ((M n).cocycle.coefficientCochainComplex ((DGLocalSystem.pullback R (d.ι.app n).hom (hx n)).obj
      (fibrationLocalSystem R q x)).isDGRightModule).homology (-k) ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of E)).homology k :=
  ((M n).pullbackFibrationHomologyIsoPreimagePathComponent (d.ι.app n).hom (hx n) q k).hom ≫
    homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom ((proj q).comp
      ⟨fun z : (TopCat.pullbackFst (TopCat.ofHom (d.ι.app n).hom)
        (TopCat.ofHom (endpoint q))).hom ⁻¹' pathComponent (b n) ↦ z.val.val.snd, by fun_prop⟩))) k

/-- The map `TauCeti.BrownModel.pullbackDirectSystemCoconeι` is Brown's isomorphism over the path
component of the base point followed by the map of total spaces. The definition is not exposed, so
this is how it is unfolded. -/
theorem pullbackDirectSystemCoconeι_def (n : ℕ) :
    pullbackDirectSystemCoconeι d q hx R M k n =
      ((M n).pullbackFibrationHomologyIsoPreimagePathComponent (d.ι.app n).hom (hx n) q k).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom ((proj q).comp
          ⟨fun z : (TopCat.pullbackFst (TopCat.ofHom (d.ι.app n).hom)
            (TopCat.ofHom (endpoint q))).hom ⁻¹' pathComponent (b n) ↦ z.val.val.snd,
            by fun_prop⟩))) k := by
  rw [pullbackDirectSystemCoconeι]

include hν in
/-- The transition maps of `TauCeti.BrownModel.pullbackDirectSystem` are compatible with the maps
`TauCeti.BrownModel.pullbackDirectSystemCoconeι` to the homology of the total space. -/
@[reassoc]
theorem pullbackDirectSystemMap_comp_pullbackDirectSystemCoconeι (n : ℕ) :
    pullbackDirectSystemMap d q hb hx R M ν k n ≫
        pullbackDirectSystemCoconeι d q hx R M k (n + 1) =
      pullbackDirectSystemCoconeι d q hx R M k n := by
  -- The restricted map of base changes commutes with the projections to `E'_q`, hence to `E`.
  have hm : (pathComponentPullbackFunctor d (TopCat.ofHom (endpoint q)) hb).map
      (homOfLE (n.le_add_right 1)) ≫ TopCat.ofHom ((proj q).comp
        ⟨fun z : (TopCat.pullbackFst (TopCat.ofHom (d.ι.app (n + 1)).hom)
          (TopCat.ofHom (endpoint q))).hom ⁻¹' pathComponent (b (n + 1)) ↦ z.val.val.snd,
          by fun_prop⟩) =
      TopCat.ofHom ((proj q).comp
        ⟨fun z : (TopCat.pullbackFst (TopCat.ofHom (d.ι.app n).hom)
          (TopCat.ofHom (endpoint q))).hom ⁻¹' pathComponent (b n) ↦ z.val.val.snd,
          by fun_prop⟩) := by
    ext z
    exact congrArg (proj q) (ConcreteCategory.congr_hom
      ((pathComponentPullbackCocone d (TopCat.ofHom (endpoint q)) hb).w
        (homOfLE (n.le_add_right 1))) z)
  rw [pullbackDirectSystemCoconeι, pullbackDirectSystemCoconeι,
    pullbackDirectSystemMap_comp_pullbackFibrationHomologyIsoPreimagePathComponent_hom_assoc d q hb
      hx R M ν k hν n, ← hm]
  -- Split the map of total spaces by functoriality of `H_k`. The parts over the path components
  -- are those of `TauCeti.pathComponentPullbackFunctor` only up to unfolding, so `rw` cannot do
  -- this step.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((normalizedCubicalChainComplex R ⋙ homologyFunctor _ _ k).map_comp _ _).symm)

include hν in
/-- The cocone of the direct system `TauCeti.BrownModel.pullbackDirectSystem` over the homology
`H_k(E)` of the total space, with the maps `TauCeti.BrownModel.pullbackDirectSystemCoconeι` given by
Brown's theorem on each stage, over the path component of its base point. Its apex and maps are
read off definitionally (`TauCeti.BrownModel.pullbackDirectSystemCocone_pt`,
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

/-- **The direct-limit form of Brown's fibration theorem.** Let `Fₙ` be a sequence of `T1` spaces
with embedded stages, `c` its colimit and `d` a cocone with path-connected apex `X` whose induced
map `colim Fₙ → X` is a weak homotopy equivalence. Let `q : E → X` be any map, `Mₙ` Brown models of
the stages at base points `bₙ` compatible with the maps of the sequence, and `νₙ` continuation
cocycles lifting the stage maps, with their homotopies. Then `H_k(E)` is the colimit of the
homologies `H(Fₙ; dₙ^* C_*(F'_q))` in degree `-k` along the direct maps of the `νₙ`, through Brown's
theorem on each stage. The stages need not be path connected: a Brown model at `bₙ` sees only the
path component of `bₙ`, and the colimit of these path components is all of `colim Fₙ`. -/
def isColimitPullbackDirectSystemCocone {c : Cocone F} (hc : IsColimit c)
    [∀ n, T1Space (F.obj n)] (hι : ∀ n, IsEmbedding (c.ι.app n))
    (hd : (hc.desc d).hom.IsWeakHomotopyEquivalence) [PathConnectedSpace d.pt] :
    IsColimit (pullbackDirectSystemCocone d q hb hx R M ν k hν) := by
  -- The cubical homologies of the parts over the path components of the base points of the base
  -- changes of the Moore-path replacement `E'_q → X` along the legs have colimit `H_k(E'_q)`, by
  -- the singular statement and the cubical comparison.
  have hE := (IsColimit.mapCoconeEquiv (singularCubicalHomologyNatIso R k))
    (isColimitMapCoconeSingularHomologyPathComponentPullbackCocone (ModuleCat.of R R) k d hb hc hι
      hd (p := TopCat.ofHom (endpoint q)) (IsHurewiczFibration.mem_serreFibrations
        (p := TopCat.ofHom (endpoint q)) (isHurewiczFibration_endpoint.{0} q)))
  -- Brown's theorem on the stages is an isomorphism from the direct system to these homologies.
  let α : pullbackDirectSystem d q hb hx R M ν k ⟶
      pathComponentPullbackFunctor d (TopCat.ofHom (endpoint q)) hb ⋙
        normalizedCubicalChainComplex R ⋙ HomologicalComplex.homologyFunctor _ _ k :=
    NatTrans.ofSequence (fun n ↦ ((M n).pullbackFibrationHomologyIsoPreimagePathComponent
        (d.ι.app n).hom (hx n) q k).hom) fun n ↦ by
      rw [pullbackDirectSystem_map_homOfLE_succ]
      exact pullbackDirectSystemMap_comp_pullbackFibrationHomologyIsoPreimagePathComponent_hom d q
        hb hx R M ν k hν n
  have : ∀ n, IsIso (α.app n) := fun n ↦
    inferInstanceAs (IsIso ((M n).pullbackFibrationHomologyIsoPreimagePathComponent
      (d.ι.app n).hom (hx n) q k).hom)
  have : IsIso α := NatIso.isIso_of_isIso_app α
  have hK := (IsColimit.precomposeHomEquiv (asIso α) _).symm hE
  -- The projection `E'_q → E` is a homotopy equivalence, so it induces an isomorphism on homology.
  have : QuasiIsoAt ((normalizedCubicalChainComplex R).map (TopCat.ofHom (proj q))) k :=
    ((isWeakHomotopyEquivalence_proj q).quasiIso_normalizedCubicalChainComplex_map R).quasiIsoAt k
  refine IsColimit.ofIsoColimit hK (Cocone.ext
    (isoOfQuasiIsoAt ((normalizedCubicalChainComplex R).map (TopCat.ofHom (proj q))) k)
    fun n ↦ ?_)
  -- The leg of the precomposed cocone is Brown's isomorphism followed by the projection of the
  -- part over the path component to `E'_q`; composing with `E'_q → E` gives the leg of the cocone.
  rw [pullbackDirectSystemCocone_ι_app, pullbackDirectSystemCoconeι, TopCat.ofHom_comp,
    Functor.map_comp, homologyMap_comp]
  simp only [Cocone.precompose_obj_ι, NatTrans.comp_app, asIso_hom, Functor.mapCocone_ι_app,
    isoOfQuasiIsoAt_hom]
  -- What remains is associativity up to two unfoldings that `rw` and `simp` cannot perform, since
  -- the type of the part over the path component depends on them: `α.app n` is Brown's
  -- isomorphism and the leg of `TauCeti.pathComponentPullbackCocone` is the projection
  -- (`NatTrans.ofSequence_app`).
  exact Category.assoc _ _ _

/-- **The direct-limit form of Brown's fibration theorem, with chosen models.** In the setting of
`TauCeti.BrownModel.isColimitPullbackDirectSystemCocone`, there exist Brown models of the
stages and continuation cocycles lifting the stage maps, with their homotopies, for
which `TauCeti.BrownModel.pullbackDirectSystemCocone` is a colimit: `H_k(E)` is the colimit of the
homologies `H(Fₙ; dₙ^* C_*(F'_q))` in degree `-k`. That the cocone is a colimit for every such
choice is `TauCeti.BrownModel.isColimitPullbackDirectSystemCocone`. -/
theorem exists_isColimit_pullbackDirectSystemCocone {c : Cocone F} (hc : IsColimit c)
    [∀ n, T1Space (F.obj n)]
    (hι : ∀ n, IsEmbedding (c.ι.app n)) (hd : (hc.desc d).hom.IsWeakHomotopyEquivalence)
    [PathConnectedSpace d.pt] (H : Type*) :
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
