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
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Brown's fibration theorem as a direct limit over approximations

Let `F₀ → F₁ → ⋯` be a sequence of spaces with maps `fₙ : Fₙ → Fₙ₊₁` and base points `bₙ` carried
to one another, `d` a cocone with apex `X`, with legs `dₙ : Fₙ → X`, and `q : E → X` any map. Pull
the DG local system `C_*(F'_q)` of `q` (`TauCeti.fibrationLocalSystem`) back to each stage, and
compute the homology `H(Fₙ; dₙ^* C_*(F'_q))` of the stage with these coefficients by a Brown model
`Mₙ` at `bₙ` (`TauCeti.BrownModel`). A continuation cocycle `νₙ` lifting `fₙ` from `Mₙ` to `Mₙ₊₁`
has a direct map `H(Fₙ; fₙ^* dₙ₊₁^* C_*(F'_q)) → H(Fₙ₊₁; dₙ₊₁^* C_*(F'_q))`, and since
`dₙ = dₙ₊₁ ∘ fₙ` these direct maps form a direct system
(`TauCeti.BrownModel.pullbackDirectSystem`).

The fibration comparison maps each stage to the homology of the homotopy pullback,
`H(Fₙ; dₙ^* C_*(F'_q)) → H_k(Fₙ ×_X E'_q)`
(`TauCeti.BrownModel.pullbackFibrationComparisonHomologyMap`), where `E'_q → X` is the Moore-path
replacement of `q`. These comparisons carry the direct maps to the maps `(y, e) ↦ (fₙ y, e)` of
base changes
(`TauCeti.BrownModel.pullbackDirectSystemMap_comp_pullbackFibrationComparisonHomologyMap`), and
Brown's isomorphisms onto the parts over the path components of the base points carry them to the
restrictions of these maps
(`BrownModel.pullbackDirectSystemMap_comp_pullbackFibrationHomologyIsoPreimagePathComponent_hom`).
Following them by `Fₙ ×_X E'_q → E'_q → E` gives a cocone over the direct system with apex `H_k(E)`
(`TauCeti.BrownModel.pullbackDirectSystemCocone`).

When the stages are `T1` and embedded in their colimit, the map `colim Fₙ → X` induced by `d` is a
weak homotopy equivalence (as it is for the closed broken geodesics approximating a free loop
space) and `X` is path connected, this cocone is a colimit
(`TauCeti.BrownModel.isColimitPullbackDirectSystemCocone`):

`colimₙ H(Fₙ; dₙ^* C_*(F'_q)) ≅ H_k(E)`.

The stages need not be path connected, as the distance cuts approximating the contractible free
loops are not. A Brown model at `bₙ` only sees the path component of `bₙ`: through Brown's theorem
over that path component (`TauCeti.BrownModel.pullbackFibrationHomologyIsoPreimagePathComponent`),
the fibration comparison is an isomorphism onto the homology of the part of `Fₙ ×_X E'_q` over the
path component of `bₙ`, which is a direct summand. The homology of the base changes is the colimit
of their homologies (`TauCeti.isColimitMapCoconeSingularHomologyPullbackOfIsColimit`), and these
parts exhaust it along the sequence: a point of a stage is joined to the base point in the colimit,
which is path connected, hence in a later stage, as the colimit approximates itself on compact
sets (`TauCeti.TopCat.isCoherentCompactApprox_of_isColimit`),
and every homology class of a base change comes from the parts of its points joined to the base
point at one later stage
(`TauCeti.exists_homologyMap_normalizedCubicalChainComplex_map_subtypeVal_eq`). A subdiagram
exhausting a directed diagram of modules has the same colimit
(`TauCeti.ModuleCat.isColimitPrecomposeOfInjective`), and the projection `E'_q → E` is a homotopy
equivalence.

Brown models of the stages and continuation cocycles lifting the stage maps always exist, so the
statement also holds for some choice of them
(`TauCeti.BrownModel.exists_isColimit_pullbackDirectSystemCocone`). This is the direct-limit form
of the fibration theorem of Barraud, Damian, Humilière and Oancea, read in Brown's model of each
stage instead of its Morse model.

## Main definitions

* `TauCeti.BrownModel.pullbackDirectSystem`: the direct system of the homologies of the stages with
  pulled-back coefficients, along direct maps.
* `TauCeti.BrownModel.pullbackDirectSystemCocone`: its cocone over the homology of the total space.

## Main results

* `TauCeti.BrownModel.pullbackDirectSystemMap_comp_pullbackFibrationComparisonHomologyMap`: the
  fibration comparisons carry the transition maps to the maps of base changes.
* `BrownModel.pullbackDirectSystemMap_comp_pullbackFibrationHomologyIsoPreimagePathComponent_hom`:
  Brown's isomorphisms over the path components of the base points carry the transition maps to
  the restrictions of the maps of base changes.
* `TauCeti.BrownModel.isColimitPullbackDirectSystemCocone`: over a path-connected apex, the
  homology of the total space is the colimit of the direct system.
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
stages `Fₙ` of a sequence of spaces, with coefficients in the pullbacks `dₙ^* C_*(F'_q)` of the DG
local system of `q : E → X` along the legs of a cocone `d` with apex `X`, computed by Brown models
`Mₙ` at base points `bₙ` carried to one another, along the direct maps of continuation cocycles
lifting the stage maps (`TauCeti.BrownModel.pullbackDirectSystemMap`). Its objects and successor
maps are read off definitionally, as for `CategoryTheory.Functor.ofSequence`. -/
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
/-- **The fibration comparisons are natural along the direct system.** The transition map
`TauCeti.BrownModel.pullbackDirectSystemMap` followed by the fibration comparison
`H(Fₙ₊₁; dₙ₊₁^* C_*(F'_q)) → H_k(Fₙ₊₁ ×_X E'_q)`
(`TauCeti.BrownModel.pullbackFibrationComparisonHomologyMap`) is the fibration comparison at `Fₙ`
followed by the map `Fₙ ×_X E'_q → Fₙ₊₁ ×_X E'_q` of base changes. No stage need be path
connected. -/
@[reassoc]
theorem pullbackDirectSystemMap_comp_pullbackFibrationComparisonHomologyMap (n : ℕ) :
    pullbackDirectSystemMap d q hb hx R M ν k n ≫
        (M (n + 1)).pullbackFibrationComparisonHomologyMap (d.ι.app (n + 1)).hom (hx (n + 1)) q
          k =
      (M n).pullbackFibrationComparisonHomologyMap (d.ι.app n).hom (hx n) q k ≫
        homologyMap ((normalizedCubicalChainComplex R).map
          ((d.pullbackFunctor (TopCat.ofHom (endpoint q))).map (homOfLE (n.le_add_right 1))))
          k := by
  obtain ⟨c, hc_mem, hc⟩ := hν n
  rw [pullbackDirectSystemMap, Category.assoc]
  -- The base changes along the legs are those of `Cocone.pullbackFunctor` only up to unfolding
  -- the coercions of `TopCat.ofHom`, so the transition lemma is applied up to defeq.
  exact homologyMap_directMap_pullbackFibrationComparisonHomologyMap (M n) (M (n + 1)) (ν n)
    hc_mem hc _ (hx (n + 1)) _ (hx n) _ q _ (CommSq.pullbackMapOfCompEq_comp_pullbackFst _ _ _)
    ((CommSq.pullbackMapOfCompEq_comp_pullbackSnd _ _ _).trans (Category.comp_id _)) k

include hν in
/-- **Brown's isomorphisms over path components are natural along the direct system.** The
transition map `TauCeti.BrownModel.pullbackDirectSystemMap` followed by Brown's isomorphism
`H(Fₙ₊₁; dₙ₊₁^* C_*(F'_q)) ≅ H_k(P_{n+1})` onto the part `P_{n+1}` of `Fₙ₊₁ ×_X E'_q` over the path
component of `b (n + 1)` (`TauCeti.BrownModel.pullbackFibrationHomologyIsoPreimagePathComponent`)
is Brown's isomorphism at `Fₙ` followed by the restriction `Pₙ → P_{n+1}` of the map of base
changes (`CategoryTheory.Limits.Cocone.pullbackPathComponentMap`). The stages need not be path
connected. -/
@[reassoc]
theorem pullbackDirectSystemMap_comp_pullbackFibrationHomologyIsoPreimagePathComponent_hom
    (n : ℕ) :
    pullbackDirectSystemMap d q hb hx R M ν k n ≫
        ((M (n + 1)).pullbackFibrationHomologyIsoPreimagePathComponent (d.ι.app (n + 1)).hom
          (hx (n + 1)) q k).hom =
      ((M n).pullbackFibrationHomologyIsoPreimagePathComponent (d.ι.app n).hom (hx n) q k).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map
          (d.pullbackPathComponentMap (TopCat.ofHom (endpoint q)) hb n)) k := by
  obtain ⟨c, hc_mem, hc⟩ := hν n
  rw [pullbackDirectSystemMap, Category.assoc]
  -- The parts of the base changes along the legs are those of
  -- `Cocone.pullbackPathComponentFunctor` only up to unfolding the coercions of `TopCat.ofHom`, so
  -- the transition lemma is applied up to defeq.
  exact homologyMap_directMap_pullbackFibrationHomologyIsoPreimagePathComponent_hom (M n)
    (M (n + 1)) (ν n) hc_mem hc _ (hx (n + 1)) _ (hx n) _ q _
    (CommSq.pullbackMapOfCompEq_comp_pullbackFst _ _ _)
    ((CommSq.pullbackMapOfCompEq_comp_pullbackSnd _ _ _).trans (Category.comp_id _))
    (d.pullbackPathComponentMap (TopCat.ofHom (endpoint q)) hb n).hom
    (Cocone.coe_pullbackPathComponentMap_apply _ _ hb n) k

/-- The map `H(Fₙ; dₙ^* C_*(F'_q)) → H_k(E)` of the cocone
`TauCeti.BrownModel.pullbackDirectSystemCocone`: the fibration comparison
`H(Fₙ; dₙ^* C_*(F'_q)) → H_k(Fₙ ×_X E'_q)`
(`TauCeti.BrownModel.pullbackFibrationComparisonHomologyMap`), followed by the map induced by
`Fₙ ×_X E'_q → E'_q → E`. When `Fₙ` is path connected the comparison is the isomorphism of Brown's
theorem, `TauCeti.BrownModel.pullbackFibrationHomologyIso`. -/
def pullbackDirectSystemCoconeι (n : ℕ) :
    ((M n).cocycle.coefficientCochainComplex ((DGLocalSystem.pullback R (d.ι.app n).hom (hx n)).obj
      (fibrationLocalSystem R q x)).isDGRightModule).homology (-k) ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of E)).homology k :=
  (M n).pullbackFibrationComparisonHomologyMap (d.ι.app n).hom (hx n) q k ≫
    homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom ((proj q).comp
      (TopCat.pullbackSnd (TopCat.ofHom (d.ι.app n).hom) (TopCat.ofHom (endpoint q))).hom))) k

/-- The map `TauCeti.BrownModel.pullbackDirectSystemCoconeι` is the fibration comparison followed by
the map of total spaces. The definition is not exposed, so this is how it is unfolded. -/
theorem pullbackDirectSystemCoconeι_def (n : ℕ) :
    pullbackDirectSystemCoconeι d q hx R M k n =
      (M n).pullbackFibrationComparisonHomologyMap (d.ι.app n).hom (hx n) q k ≫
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
    pullbackDirectSystemMap_comp_pullbackFibrationComparisonHomologyMap_assoc d q hb hx R M ν k
      hν n, ← hm]
  -- Split the map of total spaces by functoriality of `H_k`. The base changes along the legs are
  -- those of `Cocone.pullbackFunctor` only up to unfolding, so `rw` cannot do this step.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((normalizedCubicalChainComplex R ⋙ homologyFunctor _ _ k).map_comp _ _).symm)

include hν in
/-- The cocone of the direct system `TauCeti.BrownModel.pullbackDirectSystem` over the homology
`H_k(E)` of the total space, with the maps `TauCeti.BrownModel.pullbackDirectSystemCoconeι` given by
the fibration comparison on each stage. Its apex and maps are read off definitionally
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

include hb in
/-- Over a path-connected apex, the cubical homology of a base change `Fₙ ×_X E'_q` is exhausted,
along the sequence, by the parts over the path components of the base points: every class of
`H_k(Fₙ ×_X E'_q)` is carried, at a later stage `Fₘ`, into the homology of the part of
`Fₘ ×_X E'_q` over the path component of `bₘ`. -/
private theorem exists_homologyMap_pullbackFunctor_map_eq {c : Cocone F} (hc : IsColimit c)
    [∀ n, T1Space (F.obj n)] (hι : ∀ n, IsEmbedding (c.ι.app n))
    (hd : (hc.desc d).hom.IsWeakHomotopyEquivalence) [PathConnectedSpace d.pt] (n : ℕ)
    (z : ((normalizedCubicalChainComplex R).obj
      ((d.pullbackFunctor (TopCat.ofHom (endpoint q))).obj n)).homology k) :
    ∃ (m : ℕ) (hnm : n ≤ m) (w : ((normalizedCubicalChainComplex R).obj (TopCat.of
        ((TopCat.pullbackFst (TopCat.ofHom (d.ι.app m).hom) (TopCat.ofHom (endpoint q))).hom ⁻¹'
          pathComponent (b m)))).homology k),
      homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtypeVal⟩ :
            C((TopCat.pullbackFst (TopCat.ofHom (d.ι.app m).hom)
                (TopCat.ofHom (endpoint q))).hom ⁻¹' pathComponent (b m),
              {y : F.obj m × MooreReplacement q // (d.ι.app m).hom y.1 = endpoint q y.2})))) k w =
        homologyMap ((normalizedCubicalChainComplex R).map
          ((d.pullbackFunctor (TopCat.ofHom (endpoint q))).map (homOfLE hnm))) k z := by
  -- Every point of a stage is joined to the base point at a later stage, since the colimit is
  -- path connected and a path in it lies in a single stage.
  have hconn (y : F.obj n) : ∃ l, F.map (homOfLE (n.le_add_right l)) y ∈ pathComponent (b (n + l))
      := by
    obtain ⟨m, hnm, hm⟩ := exists_map_homOfLE_comp_homotopic_map_homOfLE_comp
      (TopCat.isCoherentCompactApprox_of_isColimit hc hι).exists_comp_ι_app_homotopic_map
      (ψ₀ := ContinuousMap.const Unit y) (ψ₁ := ContinuousMap.const Unit (b n)) (by
        rw [ContinuousMap.comp_const, ContinuousMap.comp_const, ContinuousMap.homotopic_const_iff]
        exact hd.joined_iff.1 (PathConnectedSpace.joined _ _))
    rw [ContinuousMap.comp_const, ContinuousMap.comp_const, ContinuousMap.homotopic_const_iff]
      at hm
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [TopCat.map_homOfLE_apply_eq_of_succ hb hnm] at hm
    exact ⟨l, mem_pathComponent_iff.2 hm.symm⟩
  -- The parts `Sₗ` of `Fₙ ×_X E'_q` whose points are joined to the base point at the stage
  -- `n + l` increase with `l`, are unions of path components and cover `Fₙ ×_X E'_q`.
  let S (l : ℕ) : Set ((d.pullbackFunctor (TopCat.ofHom (endpoint q))).obj n) :=
    {p | F.map (homOfLE (n.le_add_right l)) p.val.1 ∈ pathComponent (b (n + l))}
  have hS : Monotone S := fun l l' hll' p hp ↦ by
    have hle : n + l ≤ n + l' := Nat.add_le_add_left hll' n
    have : F.map (homOfLE (n.le_add_right l')) p.val.1 =
        F.map (homOfLE hle) (F.map (homOfLE (n.le_add_right l)) p.val.1) := by
      rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, homOfLE_comp]
    simp only [S, Set.mem_ofPred_eq] at hp ⊢
    rw [this, ← TopCat.map_homOfLE_apply_eq_of_succ hb hle]
    exact (Joined.map (mem_pathComponent_iff.1 hp) (F.map (homOfLE hle)).hom.continuous)
  have hjoined (l : ℕ) ⦃p p'⦄ (hpp' : Joined p p') (hp : p ∈ S l) : p' ∈ S l :=
    Joined.mem_pathComponent (hpp'.map ((F.map (homOfLE (n.le_add_right l))).hom.continuous.comp
      (continuous_fst.comp continuous_subtypeVal))) hp
  obtain ⟨l, w, hw⟩ := exists_homologyMap_normalizedCubicalChainComplex_map_subtypeVal_eq R hS
    hjoined (fun p ↦ hconn p.val.1) k z
  -- The map of base changes carries `Sₗ` into the part over the path component of `bₙ₊ₗ`.
  let r : C(S l, (TopCat.pullbackFst (TopCat.ofHom (d.ι.app (n + l)).hom)
      (TopCat.ofHom (endpoint q))).hom ⁻¹' pathComponent (b (n + l))) :=
    ⟨fun p ↦ ⟨(d.pullbackFunctor (TopCat.ofHom (endpoint q))).map (homOfLE (n.le_add_right l))
        p.val,
        (congrArg (· ∈ pathComponent (b (n + l))) (congrArg Prod.fst
          (Cocone.coe_pullbackFunctor_map_apply d (TopCat.ofHom (endpoint q))
            (homOfLE (n.le_add_right l)) p.val))).mpr p.property⟩,
      ((d.pullbackFunctor (TopCat.ofHom (endpoint q))).map
        (homOfLE (n.le_add_right l))).hom.continuous.comp continuous_subtypeVal |>.subtype_mk _⟩
  have hr : TopCat.ofHom r ≫ TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
      C((TopCat.pullbackFst (TopCat.ofHom (d.ι.app (n + l)).hom)
          (TopCat.ofHom (endpoint q))).hom ⁻¹' pathComponent (b (n + l)),
        {y : F.obj (n + l) × MooreReplacement q // (d.ι.app (n + l)).hom y.1 = endpoint q y.2})) =
      TopCat.ofHom (ContinuousMap.subtypeVal (S l)) ≫
        (d.pullbackFunctor (TopCat.ofHom (endpoint q))).map (homOfLE (n.le_add_right l)) :=
    TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl)
  refine ⟨n + l, n.le_add_right l,
    homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom r)) k w, ?_⟩
  rw [← hw, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← homologyMap_comp,
    ← homologyMap_comp, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact congrArg (fun f ↦ homologyMap ((normalizedCubicalChainComplex R).map f) k w) hr

include hν in
/-- **The direct-limit form of Brown's fibration theorem.** Let `Fₙ` be a sequence of `T1` spaces
with embedded stages, `c` its colimit and `d` a cocone with path-connected apex `X` whose induced
map `colim Fₙ → X` is a weak homotopy equivalence; the stages need not be path connected. Let
`q : E → X` be any map, `Mₙ` Brown models at points `bₙ` of the stages carried to one another by
the stage maps, and `νₙ` continuation cocycles lifting the stage maps, with their homotopies. Then
`H_k(E)` is the colimit of the homologies `H(Fₙ; dₙ^* C_*(F'_q))` in degree `-k` along the direct
maps of the `νₙ`, through the fibration comparison on each stage, although each stage contributes
only the part of `Fₙ ×_X E'_q` over the path component of `bₙ`. -/
def isColimitPullbackDirectSystemCocone {c : Cocone F} (hc : IsColimit c)
    [∀ n, T1Space (F.obj n)] (hι : ∀ n, IsEmbedding (c.ι.app n))
    (hd : (hc.desc d).hom.IsWeakHomotopyEquivalence) [PathConnectedSpace d.pt] :
    IsColimit (pullbackDirectSystemCocone d q hb hx R M ν k hν) := by
  -- The cubical homologies of the base changes of the Moore-path replacement `E'_q → X` along the
  -- legs have colimit `H_k(E'_q)`, by the singular statement and the cubical comparison.
  have hE := (IsColimit.mapCoconeEquiv (singularCubicalHomologyNatIso R k))
    (isColimitMapCoconeSingularHomologyPullbackOfIsColimit (ModuleCat.of R R) k hc d hι hd
      (p := TopCat.ofHom (endpoint q)) (IsHurewiczFibration.mem_serreFibrations
        (p := TopCat.ofHom (endpoint q)) (isHurewiczFibration_endpoint.{0} q)))
  -- The fibration comparisons on the stages form a morphism from the direct system to these
  -- homologies.
  let β : pullbackDirectSystem d q hb hx R M ν k ⟶
      d.pullbackFunctor (TopCat.ofHom (endpoint q)) ⋙
        normalizedCubicalChainComplex R ⋙ HomologicalComplex.homologyFunctor _ _ k :=
    NatTrans.ofSequence
      (fun n ↦ (M n).pullbackFibrationComparisonHomologyMap (d.ι.app n).hom (hx n) q k) fun n ↦ by
        rw [pullbackDirectSystem_map_homOfLE_succ]
        exact pullbackDirectSystemMap_comp_pullbackFibrationComparisonHomologyMap d q hb hx R M ν
          k hν n
  -- Each comparison is injective
  -- (`TauCeti.BrownModel.mono_pullbackFibrationComparisonHomologyMap`).
  have hinj (n : ℕ) : Function.Injective (β.app n).hom :=
    (ModuleCat.mono_iff_injective (f := (M n).pullbackFibrationComparisonHomologyMap
      (d.ι.app n).hom (hx n) q k)).1 inferInstance
  -- Every class of a base change lands in the range of a comparison further along.
  have hrange (n : ℕ) (z : (d.pullbackFunctor (TopCat.ofHom (endpoint q)) ⋙
      normalizedCubicalChainComplex R ⋙ HomologicalComplex.homologyFunctor _ _ k).obj n) :
      ∃ (m : ℕ) (hnm : n ≤ m), ((d.pullbackFunctor (TopCat.ofHom (endpoint q)) ⋙
        normalizedCubicalChainComplex R ⋙ HomologicalComplex.homologyFunctor _ _ k).map
          (homOfLE hnm)).hom z ∈ LinearMap.range (β.app m).hom := by
    obtain ⟨m, hnm, w, hw⟩ := exists_homologyMap_pullbackFunctor_map_eq d q hb R k hc hι hd n z
    refine ⟨m, hnm,
      ((M m).pullbackFibrationHomologyIsoPreimagePathComponent (d.ι.app m).hom (hx m) q k).inv w,
      ?_⟩
    have h := ConcreteCategory.congr_hom
      ((M m).pullbackFibrationHomologyIsoPreimagePathComponent_hom_comp_homologyMap
        (d.ι.app m).hom (hx m) q k)
      (((M m).pullbackFibrationHomologyIsoPreimagePathComponent (d.ι.app m).hom (hx m) q k).inv w)
    rw [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply, hw] at h
    exact h.symm
  have hK := TauCeti.ModuleCat.isColimitPrecomposeOfInjective β hE hinj hrange
  -- The projection `E'_q → E` is a homotopy equivalence, so it induces an isomorphism on homology.
  have : QuasiIsoAt ((normalizedCubicalChainComplex R).map (TopCat.ofHom (proj q))) k :=
    ((isWeakHomotopyEquivalence_proj q).quasiIso_normalizedCubicalChainComplex_map R).quasiIsoAt k
  refine IsColimit.ofIsoColimit hK (Cocone.ext
    (isoOfQuasiIsoAt ((normalizedCubicalChainComplex R).map (TopCat.ofHom (proj q))) k)
    fun n ↦ ?_)
  -- The leg of the precomposed cocone is the comparison followed by the projection
  -- `Fₙ ×_X E'_q → E'_q`; composing with `E'_q → E` gives the leg of the cocone.
  rw [pullbackDirectSystemCocone_ι_app, pullbackDirectSystemCoconeι, TopCat.ofHom_comp,
    Functor.map_comp, homologyMap_comp]
  simp only [Cocone.precompose_obj_ι, NatTrans.comp_app, Functor.mapCocone_ι_app,
    Cocone.pullback_ι_app, isoOfQuasiIsoAt_hom]
  -- What remains is associativity up to two unfoldings that `rw` and `simp` cannot perform, since
  -- the type of the base change depends on them: `β.app n` is the comparison
  -- (`NatTrans.ofSequence_app`), and `H_k` of `TopCat.pullbackSnd (d.ι.app n) _` is
  -- `homologyMap` of `TopCat.pullbackSnd (TopCat.ofHom (d.ι.app n).hom) _`
  -- (`Functor.comp_map`, `TopCat.ofHom_hom`).
  exact Category.assoc _ _ _

/-- **The direct-limit form of Brown's fibration theorem, with chosen models.** In the setting of
`TauCeti.BrownModel.isColimitPullbackDirectSystemCocone`, there exist Brown models of the
stages at the base points and continuation cocycles lifting the stage maps, with their homotopies,
for which `TauCeti.BrownModel.pullbackDirectSystemCocone` is a colimit: `H_k(E)` is the colimit of
the homologies `H(Fₙ; dₙ^* C_*(F'_q))` in degree `-k`. That the cocone is a colimit for every such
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
