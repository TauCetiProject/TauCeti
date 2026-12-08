/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Augmentation
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Map
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.QuasiIso
public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.SemifreeModel
public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ConnectedMap
public import TauCeti.Topology.CWComplex.Abstract.Classical
public import TauCeti.Topology.PathSpace.Moore.From.Map

/-!
# Brown models along weak homotopy equivalences

Let `M` be a Brown model at a point `b` of a space `B` (`TauCeti.BrownModel`): a semi-free
row-finite twisting cocycle `m` over the chains `C_*(Ω_b B)` on the Moore loops at `b`, on
generators `P`, with a quasi-isomorphism `K_m → C_*(P_b B)` of left modules onto the chains on the
Moore paths from `b`, the generator `x` going to a chain `g(x)`. A map `φ : B → B'` with
`φ b = b'` induces the morphism `C_*(Ωφ)` of chain algebras of Moore loops
(`TauCeti.loopChainMap`) and the map `P_b B → P_{b'} B'` of based path spaces
(`TauCeti.MoorePathFrom.map`). Pushing `M` forward along them gives the cocycle `C_*(Ωφ) ∘ m` on the
same generators, the generator `x` going to `φ_* g(x)`; pushing chains forward along
`P_b B → P_{b'} B'` is semilinear over `C_*(Ωφ)`
(`TauCeti.cubicalChainModuleLinearMap_moorePathFromMap_linearCombination`), also for the
Koszul-signed extensions of families of chains, through which homotopies given on generators act
(`TauCeti.cubicalChainModuleLinearMap_moorePathFromMap_rowFiniteSignedMap`).

When the Moore loop map `Ωφ : Ω_b B → Ω_{b'} B'` is a weak homotopy equivalence, for instance when
`φ` itself is one (`ContinuousMap.IsWeakHomotopyEquivalence.mooreLoopSpaceMap`), this is a Brown
model at `b'` (`TauCeti.BrownModel.map`). Its comparison is a quasi-isomorphism by two out of
three (`TauCeti.exists_differential_eq_and_add_eq_of_comp`):

* the coefficientwise map `K_m → K_{C_*(Ωφ) ∘ m}` is a quasi-isomorphism. Since `m` is semi-free,
  its free module is K-flat
  (`TauCeti.RowFiniteTwistingCocycle.exists_coefficientDifferential_eq_of_forall_exists`), and
  `C_*(Ωφ)` is a quasi-isomorphism of right modules over `C_*(Ω_b B)`
  (`TauCeti.isQuasiIso_toRestrictScalars_loopChainMap`), because `Ωφ` is a weak homotopy
  equivalence and so induces a quasi-isomorphism of cubical chains (in the namespace
  `ContinuousMap.IsWeakHomotopyEquivalence`,
  `exists_cubicalChainDifferential_eq_and_cubicalChainSumMap_add_eq`);
* its composite with the comparison of the pushed-forward model is the comparison of `M` followed
  by `φ_*`, a map between the chains of the contractible based path spaces, and both are
  quasi-isomorphisms.

Every path-connected space `B : Type` has a Brown model at each of its points, over every ring
`R : Type` (`TauCeti.nonempty_brownModel`): the CW approximation `W → B`
(`TauCeti.cwApproximationMap`) is a weak homotopy equivalence from a CW complex, Brown's model of
`W` (`TauCeti.brownModel`) has one generator for each cell of `W`, and its push-forward is a Brown
model of `B`. So the twisted
complexes of Brown models, which compute the homology with coefficients in DG local systems and
the derived tensor product with the ground ring
(`TauCeti.BrownModel.nonempty_localizedFunctor_iso_derivedTensor`), exist over every
path-connected base `B : Type`, such as a closed connected manifold, not only over CW complexes.

## Main definitions

* `TauCeti.BrownModel.map M φ hb hφ`: the push-forward of a Brown model along a map whose Moore loop
  map is a weak homotopy equivalence.

## Main results

* `TauCeti.nonempty_brownModel`: every path-connected space `B : Type` has a Brown model at each
  point.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3--4 and §7.1.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Proposition 4.13 (CW approximation).
-/

public section

noncomputable section

open Finsupp

universe u

namespace TauCeti

/-! ### Brown models along maps -/

section SignedMap

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {b : B} {b' : B'} {H : Type*}
  {R : Type u} [CommRing R]

/-- **Pushing chains forward along `φ` intertwines the signed extensions**: the push-forward along
`P_b B → P_{b'} B'` of the signed extension of a family `k` of chains is the signed extension of
the pushed-forward family, with the coefficients mapped by `C_*(Ωφ)`. -/
theorem cubicalChainModuleLinearMap_moorePathFromMap_rowFiniteSignedMap {P : Type*}
    (φ : C(B, B')) (hb : φ b = b') (k : P → cubicalChainModule (MoorePathFrom B b) H R)
    (u : P →₀ loopChainAlgebra B b R) :
    cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ hb)
        (rowFiniteSignedMap (R := R) (A := loopChainAlgebra B b R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R) k u) =
      rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R)
        (fun x ↦ cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (k x))
        (Finsupp.mapRange (loopChainMap R φ hb) (map_zero _) u) := by
  refine DFunLike.congr_fun (Finsupp.addHom_ext_of_decomposition
    (cubicalChainGrading (MooreLoopSpace B b) R)
    (φ := (cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ hb)).toAddMonoidHom.comp
      (rowFiniteSignedMap (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R) k).toAddMonoidHom)
    (ψ := (rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R)
        fun x ↦ cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (k x)).toAddMonoidHom.comp
      (Finsupp.mapRange.addMonoidHom (loopChainMap R φ hb : _ →+ _))) fun x q c hc ↦ ?_) u
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
    Finsupp.mapRange.addMonoidHom_apply, AddMonoidHom.coe_ofClass]
  rw [rowFiniteSignedMap_single k x hc, Finsupp.mapRange_single,
    rowFiniteSignedMap_single _ x (Graded.map_mem (loopChainMap R φ hb) hc), map_zsmul_unit,
    cubicalChainModuleLinearMap_moorePathFromMap_smul]

end SignedMap

namespace BrownModel

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {b : B} {b' : B'} {H : Type*}
  {R : Type u} [CommRing R] {P : Type*} {ind : P → ℤ}

/-- The comparison of the push-forward of a Brown model along `φ` commutes with the differentials:
it sends the row of a generator to the boundary of its image. -/
theorem linearCombination_map_m (M : BrownModel B b H R P ind) (φ : C(B, B'))
    (hb : φ b = b') (x : P) :
    linearCombination (loopChainAlgebra B' b' R)
        (fun y ↦ cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ hb) (M.comparison y))
        ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleDifferential (MoorePathFrom B' b') H R
        (cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x)) := by
  rw [RowFiniteTwistingCocycle.map_m,
    ← cubicalChainModuleLinearMap_moorePathFromMap_linearCombination,
    M.linearCombination_comparison_m, cubicalChainModuleDifferential_linearMap]

/-- **The coefficientwise image under `C_*(Ωφ)` is a quasi-isomorphism of free modules**, on
elements, when `Ωφ` is a weak homotopy equivalence: the free module of the semi-free cocycle `m` is
K-flat, and `C_*(Ωφ)` is a quasi-isomorphism of right modules over the loop chains at `b`. -/
private theorem exists_rowFiniteTwistedDifferential_eq_and_mapRange_add_eq
    (M : BrownModel B b H R P ind) (φ : C(B, B')) (hb : φ b = b')
    (hφ : (MooreLoopSpace.map φ hb).toContinuousMap.IsWeakHomotopyEquivalence)
    (u : P →₀ loopChainAlgebra B b R) (w : P →₀ loopChainAlgebra B' b' R)
    (hu : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
      (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m u = 0)
    (huw : mapRange (loopChainMap R φ hb) (map_zero _) u =
      rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B' b' R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R)
        (d := cubicalChainDifferential (MooreLoopSpace B' b') R)
        (M.cocycle.map (loopChainMap R φ hb)).m w) :
    ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
        (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m u' = u ∧
      mapRange (loopChainMap R φ hb) (map_zero _) u' +
        rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R)
          (d := cubicalChainDifferential (MooreLoopSpace B' b') R)
          (M.cocycle.map (loopChainMap R φ hb)).m w' = w := by
  -- Read the free modules as the twisted complexes of `m` with coefficients in `C_*(Ω_b B)` and in
  -- `f^* C_*(Ω_{b'} B')`, through the coordinatewise identification `e` of `P →₀ f^* C_*(Ω B')`
  -- with `P →₀ C_*(Ω B')`.
  set e := mapRange.linearEquiv (α := P) (DGRightModule.RestrictScalars.linearEquiv
    (loopChainMap R φ hb) (loopChainAlgebra B' b' R)) with he_def
  have hD (v : P →₀ DGRightModule.RestrictScalars (loopChainMap R φ hb)
      (loopChainAlgebra B' b' R)) :
      e (M.cocycle.coefficientDifferential
          ((loopChain_isDGAlgebra B' b' R).isDGRightModule.restrictScalars
            (loopChainMap R φ hb)) v) =
        rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R)
          (d := cubicalChainDifferential (MooreLoopSpace B' b') R)
          (M.cocycle.map (loopChainMap R φ hb)).m (e v) := by
    rw [he_def,
      RowFiniteTwistingCocycle.mapRange_linearEquiv_coefficientDifferential_restrictScalars
        (hM := (loopChain_isDGAlgebra B' b' R).isDGRightModule),
      RowFiniteTwistingCocycle.coefficientDifferential_isDGRightModule]
  -- Under `e`, the coefficientwise image under `f` as a module map is `mapRange f`.
  have he (v : P →₀ loopChainAlgebra B b R) :
      e (mapRange.linearMap
          ((loopChainMap R φ hb).toRestrictScalars.toLinearMap.restrictScalars R) v) =
        mapRange (loopChainMap R φ hb) (map_zero _) v :=
    Finsupp.ext fun x ↦ by simp [e]
  obtain ⟨u', v, hu', huv⟩ := M.cocycle.exists_coefficientDifferential_eq_of_forall_exists
    (loopChain_isDGAlgebra B b R).isDGRightModule
    ((loopChain_isDGAlgebra B' b' R).isDGRightModule.restrictScalars
      (loopChainMap R φ hb))
    M.wellFounded (loopChainMap R φ hb).toRestrictScalars
    ((DGRightModuleHom.isQuasiIso_iff_forall_exists _).1
      (isQuasiIso_toRestrictScalars_loopChainMap R φ hb hφ)) (g := u) (k := e.symm w)
    (by rw [RowFiniteTwistingCocycle.coefficientDifferential_isDGRightModule]; exact hu)
    (e.injective (by
      rw [hD, LinearEquiv.apply_symm_apply, ← huw]
      exact he u))
  rw [RowFiniteTwistingCocycle.coefficientDifferential_isDGRightModule] at hu'
  refine ⟨u', e v, hu', ?_⟩
  have huv := congrArg e huv
  rw [map_add, hD, LinearEquiv.apply_symm_apply] at huv
  exact (congrArg (· + _) (he u')).symm.trans huv

/-- The comparison of a Brown model followed by the push-forward along `P_b B → P_{b'} B'` is a
quasi-isomorphism, on elements: the comparison is one, and so is the push-forward, a map between
the chains of contractible spaces. -/
private theorem exists_differential_eq_and_moorePathFromMap_linearCombination_add_eq
    (M : BrownModel B b H R P ind) (φ : C(B, B')) (hb : φ b = b')
    (u : P →₀ loopChainAlgebra B b R) (w : cubicalChainModule (MoorePathFrom B' b') H R)
    (hu : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
      (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m u = 0)
    (huw : cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb)
        (linearCombination (loopChainAlgebra B b R) M.comparison u) =
      cubicalChainModuleDifferential (MoorePathFrom B' b') H R w) :
    ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
        (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m u' = u ∧
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb)
          (linearCombination (loopChainAlgebra B b R) M.comparison u') +
        cubicalChainModuleDifferential (MoorePathFrom B' b') H R w' = w :=
  exists_differential_eq_and_comp_add_eq
    (g := (linearCombination (loopChainAlgebra B b R) M.comparison).restrictScalars R)
    M.linearCombination_differential
    (fun c ↦ (cubicalChainModuleDifferential_linearMap _ c).symm)
    M.exists_differential_eq_and_linearCombination_add_eq
    (fun _ _ hc hcz ↦ exists_differential_eq_and_add_eq_of_augmentation
      (fun x ↦ (cubicalChainModuleDifferential_linearMap _ x).symm)
      (cubicalChainModuleAugmentation_linearMap _) cubicalChainModuleAugmentation_differential
      (cubicalChainModuleDifferential_cubicalChainModulePoint (MoorePathFrom.refl B b))
      (cubicalChainModuleAugmentation_cubicalChainModulePoint _)
      exists_pathFromChainDifferential_eq_of_augmentation_eq_zero
      exists_pathFromChainDifferential_eq_of_augmentation_eq_zero hc hcz)
    u w hu huw

/-- **The comparison of the push-forward of a Brown model is a quasi-isomorphism**, on elements,
when `Ωφ` is a weak homotopy equivalence. -/
private theorem exists_differential_eq_and_linearCombination_map_add_eq
    (M : BrownModel B b H R P ind) (φ : C(B, B')) (hb : φ b = b')
    (hφ : (MooreLoopSpace.map φ hb).toContinuousMap.IsWeakHomotopyEquivalence)
    (u : P →₀ loopChainAlgebra B' b' R) (w : cubicalChainModule (MoorePathFrom B' b') H R)
    (hu : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B' b' R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R)
      (d := cubicalChainDifferential (MooreLoopSpace B' b') R)
      (M.cocycle.map (loopChainMap R φ hb)).m u = 0)
    (hw : linearCombination (loopChainAlgebra B' b' R)
        (fun x ↦ cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ hb) (M.comparison x))
        u =
      cubicalChainModuleDifferential (MoorePathFrom B' b') H R w) :
    ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B' b' R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R)
        (d := cubicalChainDifferential (MooreLoopSpace B' b') R)
        (M.cocycle.map (loopChainMap R φ hb)).m u' = u ∧
      linearCombination (loopChainAlgebra B' b' R)
          (fun x ↦ cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ hb)
            (M.comparison x)) u' +
        cubicalChainModuleDifferential (MoorePathFrom B' b') H R w' = w := by
  have hm : (M.cocycle.map (loopChainMap R φ hb)).m =
      fun x ↦ mapRange (loopChainMap R φ hb) (map_zero _) (M.cocycle.m x) :=
    funext (RowFiniteTwistingCocycle.map_m _ _)
  have hg (v : P →₀ loopChainAlgebra B b R) :
      mapRange.linearMap (AlgHom.ofClass (loopChainMap R φ hb)).toLinearMap v =
        mapRange (loopChainMap R φ hb) (map_zero _) v := by
    ext
    simp
  -- Factor through the coefficientwise image `K_m → K_{f ∘ m}`, a quasi-isomorphism; the composite
  -- is the comparison of `M` followed by `φ_*`.
  refine exists_differential_eq_and_add_eq_of_comp
    (dK := rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
      (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m)
    (g := mapRange.linearMap (AlgHom.ofClass (loopChainMap R φ hb)).toLinearMap)
    (f := (linearCombination (loopChainAlgebra B' b' R)
      (fun x ↦ cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ hb)
        (M.comparison x))).restrictScalars R)
    (fun v ↦ by
      rw [hm]
      exact mapRange_rowFiniteTwistedDifferential (loopChainMap R φ hb) M.cocycle.m v)
    (linearCombination_rowFiniteTwistedDifferential (pathFromChain_isDGLeftModule B' b' H R)
      _ (M.linearCombination_map_m φ hb))
    (fun v z hv hvz ↦ by
      obtain ⟨v', z', hv', hvz'⟩ := M.exists_rowFiniteTwistedDifferential_eq_and_mapRange_add_eq φ
        hb hφ v z hv ((hg v).symm.trans hvz)
      exact ⟨v', z', hv', (congrArg (· + _) (hg v')).trans hvz'⟩)
    (fun v z hv hvz ↦ ?_) u w hu hw
  simp only [LinearMap.restrictScalars_apply, hg] at hvz ⊢
  rw [← cubicalChainModuleLinearMap_moorePathFromMap_linearCombination] at hvz
  simp only [← cubicalChainModuleLinearMap_moorePathFromMap_linearCombination]
  exact M.exists_differential_eq_and_moorePathFromMap_linearCombination_add_eq φ hb v z hv hvz

/-- **The push-forward of a Brown model along a map** `φ : B → B'` whose Moore loop map
`Ωφ : Ω_b B → Ω_{b'} B'` is a weak homotopy equivalence, for instance a weak homotopy equivalence
`φ` (`ContinuousMap.IsWeakHomotopyEquivalence.mooreLoopSpaceMap`). Its cocycle is the image of the
cocycle of `M` under `C_*(Ωφ)` (`TauCeti.BrownModel.map_cocycle`), on the same generators, and the
generator `x` goes to the push-forward along `P_b B → P_{b'} B'` of its image in `M`
(`TauCeti.BrownModel.map_comparison`). -/
def map (M : BrownModel B b H R P ind) (φ : C(B, B')) (hb : φ b = b')
    (hφ : (MooreLoopSpace.map φ hb).toContinuousMap.IsWeakHomotopyEquivalence) :
    BrownModel B' b' H R P ind where
  cocycle := M.cocycle.map (loopChainMap R φ hb)
  wellFounded := Subrelation.wf (fun h ↦ M.cocycle.support_map_m_subset _ _ h) M.wellFounded
  comparison x := cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x)
  comparison_mem x := cubicalChainModuleLinearMap_mem _ (M.comparison_mem x)
  linearCombination_comparison_m := M.linearCombination_map_m φ hb
  exists_differential_eq_and_linearCombination_add_eq :=
    M.exists_differential_eq_and_linearCombination_map_add_eq φ hb hφ

/-- The cocycle of the push-forward is the image of the cocycle under `C_*(Ωφ)`. -/
@[simp]
theorem map_cocycle (M : BrownModel B b H R P ind) (φ : C(B, B')) (hb : φ b = b')
    (hφ : (MooreLoopSpace.map φ hb).toContinuousMap.IsWeakHomotopyEquivalence) :
    (M.map φ hb hφ).cocycle = M.cocycle.map (loopChainMap R φ hb) :=
  (rfl)

/-- A generator of the push-forward goes to the push-forward of its image. -/
@[simp]
theorem map_comparison (M : BrownModel B b H R P ind) (φ : C(B, B')) (hb : φ b = b')
    (hφ : (MooreLoopSpace.map φ hb).toContinuousMap.IsWeakHomotopyEquivalence) (x : P) :
    (M.map φ hb hφ).comparison x =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) :=
  (rfl)

end BrownModel

/-! ### Brown models of path-connected spaces -/

variable {B : Type} [TopologicalSpace B] [PathConnectedSpace B] (H : Type*) (R : Type) [CommRing R]

/-- **Every path-connected space `B : Type` has a Brown model** at each of its points, over every
ring `R : Type`. These are the universes of Brown's model of a CW complex (`TauCeti.brownModel`). -/
theorem nonempty_brownModel (b : B) :
    ∃ (P : Type) (ind : P → ℤ), Nonempty (BrownModel B b H R P ind) := by
  -- The push-forward of Brown's model of the CW approximation, with one generator for each cell of
  -- the CW approximation, of index the dimension of the cell.
  set X := TopCat.of B
  let φ : C(cwApproximation X b, B) := (cwApproximationMap X b).hom
  let := (cwApproximationCWComplex X b).toCWComplex
  have hb : φ (cwApproximationBasepoint X b) = b := cwApproximationMap_cwApproximationBasepoint X b
  exact ⟨_, _, ⟨(brownModel H R
    (fun n j ↦ (nonempty_moorePathBetween_iff.2 (PathConnectedSpace.joined _ _)).some)
    (Set.subset_univ _)).map φ hb
      ((isWeakHomotopyEquivalence_cwApproximationMap X b).mooreLoopSpaceMap hb)⟩⟩

end TauCeti
