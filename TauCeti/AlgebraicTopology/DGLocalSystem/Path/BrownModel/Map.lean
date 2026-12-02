/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Augmentation
public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Regular
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Map
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.QuasiIso
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.SemifreeModel
public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ConnectedMap
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.WeakHomotopyEquivalence
public import TauCeti.Topology.CWComplex.Abstract.Classical
public import TauCeti.Topology.PathSpace.Moore.From.Map

/-!
# Brown models along weak homotopy equivalences

Let `M` be a Brown model at a point `b` of a space `B` (`TauCeti.BrownModel`): a semi-free
row-finite twisting cocycle `m` over the chains `C_*(Ω_b B)` on the Moore loops at `b`, on
generators `P`, with a quasi-isomorphism `K_m → C_*(P_b B)` of left modules onto the chains on the
Moore paths from `b`, the generator `x` going to a chain `g(x)`. A map `φ : B → B'` induces the
morphism `C_*(Ωφ)` of chain algebras of Moore loops (`TauCeti.loopChainMap`) and the map
`P_b B → P_{φ b} B'` of based path spaces (`TauCeti.MoorePathFrom.map`). Pushing `M` forward along
them gives the cocycle `C_*(Ωφ) ∘ m` on the same generators, the generator `x` going to `φ_* g(x)`.

When the Moore loop map `Ωφ : Ω_b B → Ω_{φ b} B'` is a weak homotopy equivalence, for instance when
`φ` itself is one (`ContinuousMap.IsWeakHomotopyEquivalence.mooreLoopSpaceMap`), this is a Brown
model at `φ b` (`TauCeti.BrownModel.map`). Its comparison is a quasi-isomorphism by two out of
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

Every path-connected space `B` has a Brown model at each of its points
(`TauCeti.nonempty_brownModel`): the CW approximation `W → B` (`TauCeti.cwApproximationMap`) is a
weak homotopy equivalence from a CW complex, Brown's model of `W` (`TauCeti.brownModel`) has one
generator for each cell of `W`, and its push-forward is a Brown model of `B`. So the twisted
complexes of Brown models, which compute the homology with coefficients in DG local systems and
the derived tensor product with the ground ring
(`TauCeti.BrownModel.nonempty_localizedFunctor_iso_derivedTensor`), exist over every
path-connected base, such as a closed connected manifold, not only over CW complexes.

## Main definitions

* `TauCeti.BrownModel.map M φ hφ`: the push-forward of a Brown model along a map whose Moore loop
  map is a weak homotopy equivalence.

## Main results

* `TauCeti.isQuasiIso_toRestrictScalars_loopChainMap`: `C_*(Ωφ)` is a quasi-isomorphism of right
  modules over the loop chains at `b` when `Ωφ` is a weak homotopy equivalence.
* `TauCeti.cubicalChainModuleLinearMap_moorePathFromMap_linearCombination`: pushing the images of
  the generators forward along `φ` is compatible with `C_*(Ωφ)` on the coefficients.
* `TauCeti.nonempty_brownModel`: every path-connected space has a Brown model at each point.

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

/-! ### The chains on the based path space along a map -/

section PathChain

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B'] {b : B} {H : Type*}
  {R : Type*} [CommRing R]

/-- Pushing chains on the based path space forward along `φ` is semilinear over `C_*(Ωφ)`. -/
theorem cubicalChainModuleLinearMap_moorePathFromMap_smul (φ : C(B, B'))
    (a : loopChainAlgebra B b R) (c : cubicalChainModule (MoorePathFrom B b) H R) :
    cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ) (a • c) =
      loopChainMap R φ (b := b) rfl a • cubicalChainModuleLinearMap R (MoorePathFrom.map φ) c := by
  rw [loopChainMap_apply]
  exact cubicalChainModuleLinearMap_smul_map _ _ (MoorePathFrom.map_smul φ) a c

/-- **Pushing the images of the generators forward along `φ`**: the push-forward of a linear
combination of chains on the based path space is the linear combination of their push-forwards,
with the coefficients mapped by `C_*(Ωφ)`. -/
theorem cubicalChainModuleLinearMap_moorePathFromMap_linearCombination {P : Type*} (φ : C(B, B'))
    (c : P → cubicalChainModule (MoorePathFrom B b) H R) (u : P →₀ loopChainAlgebra B b R) :
    cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ)
        (linearCombination (loopChainAlgebra B b R) c u) =
      linearCombination (loopChainAlgebra B' (φ b) R)
        (fun x ↦ cubicalChainModuleLinearMap R (MoorePathFrom.map φ) (c x))
        (mapRange (loopChainMap R φ (b := b) rfl) (map_zero _) u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => rw [map_add, map_add, hu, hu', mapRange_add (map_add _), map_add]
  | single x a =>
    rw [linearCombination_single, cubicalChainModuleLinearMap_moorePathFromMap_smul,
      mapRange_single, linearCombination_single]

end PathChain

/-! ### The loop chains along a map -/

/- Instance search does not find that the loop chains at `b` act on the loop chains at `φ b`,
restricted along `C_*(Ωφ)`, by maps of degree zero; the general instance
`TauCeti.gradedSMul_restrictScalarsGrading` is supplied for them here. -/
local instance {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {b : B} {R : Type u}
    [CommRing R] (φ : C(B, B')) :
    SetLike.GradedSMul
      (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace B b) R)).opposite.piece
      (IsDGRightModule.restrictScalarsGrading
        (ℳ := cubicalChainGrading (MooreLoopSpace B' (φ b)) R) (loopChainMap R φ (b := b) rfl)) :=
  gradedSMul_restrictScalarsGrading (ℳ := cubicalChainGrading (MooreLoopSpace B' (φ b)) R)
    (loopChainMap R φ (b := b) rfl)

section LoopChain

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {b : B} (R : Type u)
  [CommRing R]

/-- **`C_*(Ωφ)` is a quasi-isomorphism of right modules over the loop chains at `b`** when the Moore
loop map `Ωφ : Ω_b B → Ω_{φ b} B'` is a weak homotopy equivalence: from the loop chains at `b`
acting on themselves to the loop chains at `φ b` restricted along `C_*(Ωφ)`. -/
theorem isQuasiIso_toRestrictScalars_loopChainMap (φ : C(B, B'))
    (hφ : (MooreLoopSpace.map φ (x := b) rfl).toContinuousMap.IsWeakHomotopyEquivalence) :
    (loopChainMap R φ (b := b) rfl).toRestrictScalars.IsQuasiIso := by
  refine (DGRightModuleHom.isQuasiIso_iff_forall_exists _).2 fun c v hc hcv ↦ ?_
  have hcv := congrArg DGRightModule.RestrictScalars.val hcv
  rw [DGAlgHom.val_toRestrictScalars, IsDGRightModule.val_restrictScalarsDifferential,
    loopChainMap_apply] at hcv
  obtain ⟨c', v', hc', hv'⟩ :=
    hφ.exists_cubicalChainDifferential_eq_and_cubicalChainSumMap_add_eq hc hcv
  refine ⟨c', DGRightModule.RestrictScalars.mk v', hc', DGRightModule.RestrictScalars.ext ?_⟩
  rw [DGRightModule.RestrictScalars.val_add, DGAlgHom.val_toRestrictScalars,
    IsDGRightModule.val_restrictScalarsDifferential, loopChainMap_apply]
  exact hv'

end LoopChain

/-! ### Brown models along maps -/

namespace BrownModel

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {b : B} {H : Type*}
  {R : Type u} [CommRing R] {P : Type*} {ind : P → ℤ}

/-- The comparison of the push-forward of a Brown model along `φ` commutes with the differentials:
it sends the row of a generator to the boundary of its image. -/
private theorem linearCombination_map_m (M : BrownModel B b H R P ind) (φ : C(B, B')) (x : P) :
    linearCombination (loopChainAlgebra B' (φ b) R)
        (fun y ↦ cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ) (M.comparison y))
        ((M.cocycle.map (loopChainMap R φ (b := b) rfl)).m x) =
      cubicalChainModuleDifferential (MoorePathFrom B' (φ b)) H R
        (cubicalChainModuleLinearMap R (MoorePathFrom.map φ) (M.comparison x)) := by
  rw [RowFiniteTwistingCocycle.map_m,
    ← cubicalChainModuleLinearMap_moorePathFromMap_linearCombination,
    M.linearCombination_comparison_m, cubicalChainModuleDifferential_linearMap]

/-- **The coefficientwise image under `C_*(Ωφ)` is a quasi-isomorphism of free modules**, on
elements, when `Ωφ` is a weak homotopy equivalence: the free module of the semi-free cocycle `m` is
K-flat, and `C_*(Ωφ)` is a quasi-isomorphism of right modules over the loop chains at `b`. -/
private theorem exists_rowFiniteTwistedDifferential_eq_and_mapRange_add_eq
    (M : BrownModel B b H R P ind) (φ : C(B, B'))
    (hφ : (MooreLoopSpace.map φ (x := b) rfl).toContinuousMap.IsWeakHomotopyEquivalence)
    (u : P →₀ loopChainAlgebra B b R) (w : P →₀ loopChainAlgebra B' (φ b) R)
    (hu : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
      (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m u = 0)
    (huw : mapRange (loopChainMap R φ (b := b) rfl) (map_zero _) u =
      rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B' (φ b) R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B' (φ b)) R)
        (d := cubicalChainDifferential (MooreLoopSpace B' (φ b)) R)
        (M.cocycle.map (loopChainMap R φ (b := b) rfl)).m w) :
    ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
        (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m u' = u ∧
      mapRange (loopChainMap R φ (b := b) rfl) (map_zero _) u' +
        rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B' (φ b) R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' (φ b)) R)
          (d := cubicalChainDifferential (MooreLoopSpace B' (φ b)) R)
          (M.cocycle.map (loopChainMap R φ (b := b) rfl)).m w' = w := by
  -- Read the free modules as the twisted complexes of `m` with coefficients in `C_*(Ω_b B)` and in
  -- `f^* C_*(Ω_{φ b} B')`, through the coordinatewise identification `e` of `P →₀ f^* C_*(Ω B')`
  -- with `P →₀ C_*(Ω B')`.
  set e := mapRange.linearEquiv (α := P) (DGRightModule.RestrictScalars.linearEquiv
    (loopChainMap R φ (b := b) rfl) (loopChainAlgebra B' (φ b) R)) with he_def
  have hD (v : P →₀ DGRightModule.RestrictScalars (loopChainMap R φ (b := b) rfl)
      (loopChainAlgebra B' (φ b) R)) :
      e (M.cocycle.coefficientDifferential
          ((loopChain_isDGAlgebra B' (φ b) R).isDGRightModule.restrictScalars
            (loopChainMap R φ (b := b) rfl)) v) =
        rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B' (φ b) R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' (φ b)) R)
          (d := cubicalChainDifferential (MooreLoopSpace B' (φ b)) R)
          (M.cocycle.map (loopChainMap R φ (b := b) rfl)).m (e v) := by
    rw [he_def,
      RowFiniteTwistingCocycle.mapRange_linearEquiv_coefficientDifferential_restrictScalars
        (hM := (loopChain_isDGAlgebra B' (φ b) R).isDGRightModule),
      RowFiniteTwistingCocycle.coefficientDifferential_isDGRightModule]
  obtain ⟨u', v, hu', huv⟩ := M.cocycle.exists_coefficientDifferential_eq_of_forall_exists
    (loopChain_isDGAlgebra B b R).isDGRightModule
    ((loopChain_isDGAlgebra B' (φ b) R).isDGRightModule.restrictScalars
      (loopChainMap R φ (b := b) rfl))
    M.wellFounded (loopChainMap R φ (b := b) rfl).toRestrictScalars
    ((DGRightModuleHom.isQuasiIso_iff_forall_exists _).1
      (isQuasiIso_toRestrictScalars_loopChainMap R φ hφ)) (g := u) (k := e.symm w)
    (by rw [RowFiniteTwistingCocycle.coefficientDifferential_isDGRightModule]; exact hu)
    (e.injective (by
      rw [hD, LinearEquiv.apply_symm_apply, ← huw]
      exact Finsupp.ext fun x ↦ by simp [e]))
  rw [RowFiniteTwistingCocycle.coefficientDifferential_isDGRightModule] at hu'
  refine ⟨u', e v, hu', ?_⟩
  have huv := congrArg e huv
  rw [map_add, hD, LinearEquiv.apply_symm_apply] at huv
  exact (congrArg (· + _) (Finsupp.ext fun x ↦ by simp [e])).trans huv

/-- The comparison of a Brown model followed by the push-forward along `P_b B → P_{φ b} B'` is a
quasi-isomorphism, on elements: the comparison is one, and so is the push-forward, a map between
the chains of contractible spaces. -/
private theorem exists_differential_eq_and_moorePathFromMap_linearCombination_add_eq
    (M : BrownModel B b H R P ind) (φ : C(B, B')) (u : P →₀ loopChainAlgebra B b R)
    (w : cubicalChainModule (MoorePathFrom B' (φ b)) H R)
    (hu : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
      (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m u = 0)
    (huw : cubicalChainModuleLinearMap R (MoorePathFrom.map φ)
        (linearCombination (loopChainAlgebra B b R) M.comparison u) =
      cubicalChainModuleDifferential (MoorePathFrom B' (φ b)) H R w) :
    ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
        (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m u' = u ∧
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ)
          (linearCombination (loopChainAlgebra B b R) M.comparison u') +
        cubicalChainModuleDifferential (MoorePathFrom B' (φ b)) H R w' = w :=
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
    (M : BrownModel B b H R P ind) (φ : C(B, B'))
    (hφ : (MooreLoopSpace.map φ (x := b) rfl).toContinuousMap.IsWeakHomotopyEquivalence)
    (u : P →₀ loopChainAlgebra B' (φ b) R) (w : cubicalChainModule (MoorePathFrom B' (φ b)) H R)
    (hu : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B' (φ b) R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B' (φ b)) R)
      (d := cubicalChainDifferential (MooreLoopSpace B' (φ b)) R)
      (M.cocycle.map (loopChainMap R φ (b := b) rfl)).m u = 0)
    (hw : linearCombination (loopChainAlgebra B' (φ b) R)
        (fun x ↦ cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ) (M.comparison x))
        u =
      cubicalChainModuleDifferential (MoorePathFrom B' (φ b)) H R w) :
    ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B' (φ b) R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B' (φ b)) R)
        (d := cubicalChainDifferential (MooreLoopSpace B' (φ b)) R)
        (M.cocycle.map (loopChainMap R φ (b := b) rfl)).m u' = u ∧
      linearCombination (loopChainAlgebra B' (φ b) R)
          (fun x ↦ cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ)
            (M.comparison x)) u' +
        cubicalChainModuleDifferential (MoorePathFrom B' (φ b)) H R w' = w := by
  have hm : (M.cocycle.map (loopChainMap R φ (b := b) rfl)).m =
      fun x ↦ mapRange (loopChainMap R φ (b := b) rfl) (map_zero _) (M.cocycle.m x) :=
    funext (RowFiniteTwistingCocycle.map_m _ _)
  have hg (v : P →₀ loopChainAlgebra B b R) :
      mapRange.linearMap (AlgHom.ofClass (loopChainMap R φ (b := b) rfl)).toLinearMap v =
        mapRange (loopChainMap R φ (b := b) rfl) (map_zero _) v :=
    Finsupp.ext fun _ ↦ rfl
  -- Factor through the coefficientwise image `K_m → K_{f ∘ m}`, a quasi-isomorphism; the composite
  -- is the comparison of `M` followed by `φ_*`.
  refine exists_differential_eq_and_add_eq_of_comp
    (dK := rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
      (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m)
    (g := mapRange.linearMap (AlgHom.ofClass (loopChainMap R φ (b := b) rfl)).toLinearMap)
    (f := (linearCombination (loopChainAlgebra B' (φ b) R)
      (fun x ↦ cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ)
        (M.comparison x))).restrictScalars R)
    (fun v ↦ by
      rw [hm]
      exact mapRange_rowFiniteTwistedDifferential (loopChainMap R φ (b := b) rfl) M.cocycle.m v)
    (linearCombination_rowFiniteTwistedDifferential (pathFromChain_isDGLeftModule B' (φ b) H R)
      _ (M.linearCombination_map_m φ))
    (fun v z hv hvz ↦ by
      obtain ⟨v', z', hv', hvz'⟩ := M.exists_rowFiniteTwistedDifferential_eq_and_mapRange_add_eq φ
        hφ v z hv ((hg v).symm.trans hvz)
      exact ⟨v', z', hv', (congrArg (· + _) (hg v')).trans hvz'⟩)
    (fun v z hv hvz ↦ ?_) u w hu hw
  simp only [LinearMap.restrictScalars_apply, hg] at hvz ⊢
  rw [← cubicalChainModuleLinearMap_moorePathFromMap_linearCombination] at hvz
  simp only [← cubicalChainModuleLinearMap_moorePathFromMap_linearCombination]
  exact M.exists_differential_eq_and_moorePathFromMap_linearCombination_add_eq φ v z hv hvz

/-- **The push-forward of a Brown model along a map** `φ : B → B'` whose Moore loop map
`Ωφ : Ω_b B → Ω_{φ b} B'` is a weak homotopy equivalence, for instance a weak homotopy equivalence
`φ` (`ContinuousMap.IsWeakHomotopyEquivalence.mooreLoopSpaceMap`). Its cocycle is the image of the
cocycle of `M` under `C_*(Ωφ)` (`TauCeti.BrownModel.map_cocycle`), on the same generators, and the
generator `x` goes to the push-forward along `P_b B → P_{φ b} B'` of its image in `M`
(`TauCeti.BrownModel.map_comparison`). -/
def map (M : BrownModel B b H R P ind) (φ : C(B, B'))
    (hφ : (MooreLoopSpace.map φ (x := b) rfl).toContinuousMap.IsWeakHomotopyEquivalence) :
    BrownModel B' (φ b) H R P ind where
  cocycle := M.cocycle.map (loopChainMap R φ (b := b) rfl)
  wellFounded := Subrelation.wf (fun h ↦ M.cocycle.support_map_m_subset _ _ h) M.wellFounded
  comparison x := cubicalChainModuleLinearMap R (MoorePathFrom.map φ) (M.comparison x)
  comparison_mem x := cubicalChainModuleLinearMap_mem _ (M.comparison_mem x)
  linearCombination_comparison_m := M.linearCombination_map_m φ
  exists_differential_eq_and_linearCombination_add_eq :=
    M.exists_differential_eq_and_linearCombination_map_add_eq φ hφ

/-- The cocycle of the push-forward is the image of the cocycle under `C_*(Ωφ)`. -/
@[simp]
theorem map_cocycle (M : BrownModel B b H R P ind) (φ : C(B, B'))
    (hφ : (MooreLoopSpace.map φ (x := b) rfl).toContinuousMap.IsWeakHomotopyEquivalence) :
    (M.map φ hφ).cocycle = M.cocycle.map (loopChainMap R φ (b := b) rfl) :=
  (rfl)

/-- A generator of the push-forward goes to the push-forward of its image. -/
@[simp]
theorem map_comparison (M : BrownModel B b H R P ind) (φ : C(B, B'))
    (hφ : (MooreLoopSpace.map φ (x := b) rfl).toContinuousMap.IsWeakHomotopyEquivalence) (x : P) :
    (M.map φ hφ).comparison x =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ) (M.comparison x) :=
  (rfl)

end BrownModel

/-! ### Brown models of path-connected spaces -/

variable {B : Type} [TopologicalSpace B] [PathConnectedSpace B] (H : Type*) (R : Type) [CommRing R]

/-- **Every path-connected space has a Brown model** at each of its points: the push-forward of
Brown's model of its CW approximation, with one generator for each cell of the CW approximation, of
index the dimension of the cell. -/
theorem nonempty_brownModel (b : B) :
    ∃ (P : Type) (ind : P → ℤ), Nonempty (BrownModel B b H R P ind) := by
  set X := TopCat.of B
  let φ : C(cwApproximation X b, B) := (cwApproximationMap X b).hom
  let := (cwApproximationCWComplex X b).toCWComplex
  have hφ := (isWeakHomotopyEquivalence_cwApproximationMap X b).mooreLoopSpaceMap
    (x := cwApproximationBasepoint X b) rfl
  have M := (brownModel H R
    (fun n j ↦ (nonempty_moorePathBetween_iff.2 (PathConnectedSpace.joined _ _)).some)
    (Set.subset_univ _)).map φ hφ
  rw [show φ (cwApproximationBasepoint X b) = b from
    cwApproximationMap_cwApproximationBasepoint X b] at M
  exact ⟨_, _, ⟨M⟩⟩

end TauCeti
