/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.BaseChange
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Homology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Map
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SMul
-- The coefficient complexes are graded cochain complexes, and the fibration comparison to the
-- chains on `E` a graded cochain map followed by the cubical identification; the homotopy of this
-- file is built on that description, which stays hidden from consumers. The map of fibres of a
-- square is `fibrationLocalSystemSquareMap`, read through the restriction-of-scalars functor as a
-- morphism into the unbundled restriction of scalars.
import all TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Functor
import all TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Coefficients
import all TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Homology

/-!
# Direct maps of Brown models and maps of total spaces

Let `φ : B → B'` be a map with `φ b = b'`, and `M`, `N` Brown models at `b` and `b'`
(`TauCeti.BrownModel`): semi-free twisting cocycles `m_M` over the chains `C_*(Ω_b B)` on the Moore
loops at `b` and `m_N` over `C_*(Ω_{b'} B')`, with quasi-isomorphisms `g_M : K_{m_M} → C_*(P_b B)`
and `g_N : K_{m_N} → C_*(P_{b'} B')` onto the chains on the Moore paths from the base points. The
generators of `M` pushed forward along `P_b B → P_{b'} B'` solve the cocycle equation of the image
cocycle `C_*(Ωφ) ∘ m_M` (`TauCeti.BrownModel.linearCombination_map_m`). Since `m_M` is semi-free
and `g_N` a quasi-isomorphism, this solution lifts along `g_N` up to homotopy: there are a
continuation cocycle `ν` from `C_*(Ωφ) ∘ m_M` to `m_N` and a homotopy `k`, of degree `-1` and given
on the generators, from `g_N ∘ ν` to `φ_* g_M`
(`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`). This is the chain-level
form of the direct map `φ_*` of homology with DG coefficients.

Let `p' ∘ h = φ ∘ p` be a commutative square of maps `p : E → B` and `p' : E' → B'`. The map of
fibres `(e, γ) ↦ (h e, φ ∘ γ)` of the Moore-path replacements
(`TauCeti.MooreReplacement.Fiber.squareMap`) intertwines the actions of the loops through `Ωφ`, so
pushing coefficients forward along it carries the twisted differential of `m_M` with coefficients in
the DG local system `C_*(F'_p)` of `p` to that of `C_*(Ωφ) ∘ m_M` with coefficients in
`C_*(F'_{p'})` (`TauCeti.RowFiniteTwistingCocycle.coefficientDifferential_map_mapRange_squareMap`).
Followed by the coefficient map of `ν`, it is the **direct map of the square**
(`TauCeti.RowFiniteContinuationCocycle.fibrationDirectMap`), a cochain map from the twisted complex
computing the homology of `B` with coefficients in `C_*(F'_p)` to the one computing the homology of
`B'` with coefficients in `C_*(F'_{p'})`.

The main result is that direct maps correspond to maps of total spaces. Compose each side with the
fibration comparison of its Brown model to the chains on the total space
(`TauCeti.BrownModel.projFibrationComparisonCochainMap`). Then the direct map followed by the
comparison of `N` is chain homotopic to the comparison of `M` followed by `h_*`: pairing the
coefficients with the homotopy `k` along appending paths gives the homotopy. So the two induce the
same maps in homology
(`TauCeti.BrownModel.homologyMap_fibrationDirectMap_comp_projFibrationComparisonCochainMap`), and
under the isomorphisms of Brown's theorem `TauCeti.BrownModel.fibrationHomologyIso` the direct map
is `h_* : H_n(E) → H_n(E')`
(`TauCeti.BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom`). This extends the
naturality of Brown's theorem in maps over `B`
(`TauCeti.BrownModel.homologyMap_coefficientCochainComplexMap_fibrationHomologyIso_hom`) from maps
over the identity of `B` to commutative squares over an arbitrary based map.

The direct map with coefficients in an arbitrary DG local system `𝓕` on `(B', b')`
(`TauCeti.RowFiniteContinuationCocycle.directMap`) goes from the twisted complex of `m_M` with
coefficients in the pullback `φ^* 𝓕` to that of `m_N` with coefficients in `𝓕`: it identifies the
first with the twisted complex of the image cocycle `C_*(Ωφ) ∘ m_M` with coefficients in `𝓕` and
applies the continuation map of `ν`. It is natural in `𝓕`
(`TauCeti.RowFiniteContinuationCocycle.coefficientCochainComplexMap_pullback_map_comp_directMap`),
and the direct map of a square is the push-forward of coefficients along the map of fibres followed
by the direct map with coefficients in `C_*(F'_{p'})`
(`TauCeti.RowFiniteContinuationCocycle.fibrationDirectMap_eq_comp_directMap`).

When the Moore loop map `Ωφ` is a weak homotopy equivalence, for instance when `φ` is one, the
push-forward of `M` along `φ` is a Brown model at `b'` (`TauCeti.BrownModel.map`), and `ν` is a
continuation cocycle compatible up to homotopy with the comparisons of two Brown models at `b'`. So
`ν` is part of a homology of cocycles, and the direct map is a homotopy equivalence for every DG
local system `𝓕` (`TauCeti.BrownModel.exists_homotopyEquiv_hom_eq_directMap`), in particular a
quasi-isomorphism (`TauCeti.BrownModel.quasiIso_directMap`): homology with coefficients in DG
local systems is invariant under weak homotopy equivalences of the base.

## Main definitions

* `TauCeti.BrownModel.IsLift`: a continuation cocycle between Brown models lifts a based map,
  compatibly with their comparisons up to homotopy.
* `TauCeti.RowFiniteContinuationCocycle.fibrationDirectMap`: the direct map of a commutative square
  along a continuation cocycle, on the twisted complexes with coefficients in the DG local systems
  of the two vertical maps.
* `TauCeti.RowFiniteContinuationCocycle.directMap`: the direct map along a continuation cocycle with
  coefficients in a DG local system on the target and its pullback on the source.

## Main results

* `TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`: a based map lifts to a
  continuation cocycle between Brown models, compatibly with their comparisons up to homotopy.
* `TauCeti.RowFiniteTwistingCocycle.coefficientDifferential_map_mapRange_squareMap`: pushing
  coefficients forward along the map of fibres of a square commutes with the twisted differentials.
* `TauCeti.BrownModel.homologyMap_fibrationDirectMap_comp_projFibrationComparisonCochainMap`: the
  direct map followed by the fibration comparison is the fibration comparison followed by `h_*`, in
  homology.
* `TauCeti.BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom`: **direct maps
  correspond to maps of total spaces** under Brown's theorem.
* `TauCeti.BrownModel.exists_homotopyEquiv_hom_eq_directMap`,
  `TauCeti.BrownModel.quasiIso_directMap`: the direct map along a weak homotopy equivalence is a
  homotopy equivalence, hence a quasi-isomorphism, for every DG local system.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 and Proposition 13.2.5.
-/

public section

noncomputable section

open Finsupp CategoryTheory HomologicalComplex

namespace TauCeti

open MooreReplacement

universe u uM

-- Instance search does not find the graded action of the loop chains at `b` on the restriction of
-- scalars of `C_*(F'_{p'})` along `C_*(Ωφ)`: it fails to unify the general instance for restricted
-- modules with this goal. So the general instance is supplied from
-- `gradedSMul_restrictScalarsGrading`.
local instance {E' B B' : Type u} [TopologicalSpace E'] [TopologicalSpace B] [TopologicalSpace B']
    {b : B} {b' : B'} {R : Type u} [CommRing R] {p' : C(E', B')} (φ : C(B, B')) (hb : φ b = b') :
    SetLike.GradedSMul
      (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace B b) R)).opposite.piece
      (IsDGRightModule.restrictScalarsGrading
        (ℳ := cubicalChainModuleGrading (Fiber p' b') (MooreLoopSpace B' b') R)
        (loopChainMap R φ hb)) :=
  gradedSMul_restrictScalarsGrading
    (ℳ := cubicalChainModuleGrading (Fiber p' b') (MooreLoopSpace B' b') R) (loopChainMap R φ hb)

namespace BrownModel

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {b : B} {b' : B'} {H : Type*}
  {R : Type u} [CommRing R] {P Q : Type u} {ind : P → ℤ} {indQ : Q → ℤ}

/-- **A based map lifts to a continuation cocycle between Brown models.** For Brown models `M` at
`b` and `N` at `b'` and a map `φ : B → B'` with `φ b = b'`, there are a continuation cocycle `ν`
from the image `C_*(Ωφ) ∘ m_M` of the cocycle of `M` to the cocycle of `N`, and a family `k` of
chains on the Moore paths from `b'`, of degree `-1` and given on the generators, with
`∂ k_x + ∑_y (-1)^{|m_{x,y}|} φ_*(m_{x,y}) · k_y = φ_* g_M(x) - g_N(ν x)`: up to the homotopy `k`,
`ν` lifts the push-forward of the comparison of `M` along the comparison of `N`. -/
theorem exists_rowFiniteContinuationCocycle_map_homotopy (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) (φ : C(B, B')) (hb : φ b = b') :
    ∃ (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
      (k : P → cubicalChainModule (MoorePathFrom B' b') H R),
      (∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1)) ∧
      ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
          rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
            ((M.cocycle.map (loopChainMap R φ hb)).m x) =
        cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
          linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x) :=
  exists_rowFiniteContinuationCocycle_homotopy
    (Subrelation.wf (fun h ↦ M.cocycle.support_map_m_subset _ _ h) M.wellFounded)
    (pathFromChain_isDGLeftModule B' b' H R)
    (fun x ↦ cubicalChainModuleLinearMap_mem _ (M.comparison_mem x)) N.comparison_mem
    (M.linearCombination_map_m φ hb) N.exists_differential_eq_and_linearCombination_add_eq

/-- **A continuation cocycle lifts a map.** For Brown models `M` at `b` and `N` at `b'` and a map
`φ : B → B'` with `φ b = b'`, a continuation cocycle `ν` from the image `C_*(Ωφ) ∘ m_M` of the
cocycle of `M` to the cocycle of `N` lifts `φ` if the map of free modules it defines commutes with
the push-forward `φ_*` of paths, through the comparisons `g_M` and `g_N`, up to a homotopy `k`: for
every generator `x`, `∂ k_x + ∑_y (-1)^{|m_{x,y}|} φ_*(m_{x,y}) · k_y = φ_* g_M(x) - g_N(ν x)`. The
direct map of such a `ν` is the direct map `φ_*` on homology with DG coefficients. -/
def IsLift (M : BrownModel B b H R P ind) (N : BrownModel B' b' H R Q indQ) {φ : C(B, B')}
    {hb : φ b = b'}
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle) : Prop :=
  ∃ k : P → cubicalChainModule (MoorePathFrom B' b') H R,
    (∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1)) ∧
    ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x)

/-- The defining property of a lift: a homotopy `k` between the two composites with the
comparisons. -/
theorem isLift_iff {M : BrownModel B b H R P ind} {N : BrownModel B' b' H R Q indQ} {φ : C(B, B')}
    {hb : φ b = b'}
    {ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle} :
    M.IsLift N ν ↔ ∃ k : P → cubicalChainModule (MoorePathFrom B' b') H R,
      (∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1)) ∧
      ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
          rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
            ((M.cocycle.map (loopChainMap R φ hb)).m x) =
        cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
          linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x) :=
  .rfl

/-- **Every based map lifts to a continuation cocycle between Brown models**:
`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`, in terms of
`TauCeti.BrownModel.IsLift`. -/
theorem exists_isLift (M : BrownModel B b H R P ind) (N : BrownModel B' b' H R Q indQ)
    (φ : C(B, B')) (hb : φ b = b') :
    ∃ ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle,
      M.IsLift N ν :=
  M.exists_rowFiniteContinuationCocycle_map_homotopy N φ hb

end BrownModel

section SquareMap

variable {E E' B B' : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  [TopologicalSpace B'] {b : B} {b' : B'} {R : Type u} [CommRing R]
  {P : Type u} {ind : P → ℤ}

/-- The morphism `fibrationLocalSystemSquareMap` of DG local systems induced by a commutative square
`p' ∘ h = φ ∘ p`, as a morphism of DG right modules from `C_*(F'_p)` to the restriction of scalars
of `C_*(F'_{p'})` along `C_*(Ωφ)`, the form the coefficient maps of twisted complexes take. -/
private def squareMapDGRightModuleHom {p : C(E, B)} {p' : C(E', B')} (h : C(E, E'))
    (φ : C(B, B')) (hsq : p'.comp h = φ.comp p) (hb : φ b = b') :
    DGRightModuleHom (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
      ((cubicalChainModule_isDGRightModule (Fiber p' b') (MooreLoopSpace B' b') R).restrictScalars
        (loopChainMap R φ hb)) :=
  fibrationLocalSystemSquareMap R h φ hsq hb

/-- Pushing coefficients forward along `squareMapDGRightModuleHom` and forgetting the restriction
of scalars is pushing them forward along the map of fibres. -/
private theorem mapRange_linearEquiv_mapRange_squareMapDGRightModuleHom {p : C(E, B)}
    {p' : C(E', B')} (h : C(E, E')) (φ : C(B, B')) (hsq : p'.comp h = φ.comp p) (hb : φ b = b')
    (u : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
    mapRange.linearEquiv (DGRightModule.RestrictScalars.linearEquiv (loopChainMap R φ hb) _)
        (mapRange.linearMap
          ((squareMapDGRightModuleHom h φ hsq hb).toLinearMap.restrictScalars R) u) =
      mapRange.linearMap (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)) u := by
  ext x
  exact restrictScalarsEquiv_fibrationLocalSystemSquareMap_apply R h φ hsq hb (u x)

namespace RowFiniteTwistingCocycle

/-- **Pushing coefficients along the map of fibres of a square commutes with the twisted
differentials.** For a commutative square `p' ∘ h = φ ∘ p` with `φ b = b'` and a twisting cocycle
`m` over the loop chains at `b`, pushing every coefficient forward along the map of fibres
`(e, γ) ↦ (h e, φ ∘ γ)` sends the twisted differential of `m` with coefficients in `C_*(F'_p)` to
the twisted differential of the image cocycle `C_*(Ωφ) ∘ m` with coefficients in `C_*(F'_{p'})`. -/
theorem coefficientDifferential_map_mapRange_squareMap
    (m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
      (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
      P ind)
    {p : C(E, B)} {p' : C(E', B')} (h : C(E, E')) (φ : C(B, B')) (hsq : p'.comp h = φ.comp p)
    (hb : φ b = b') (u : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
    (m.map (loopChainMap R φ hb)).coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p' b') (MooreLoopSpace B' b') R)
        (mapRange.linearMap (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)) u) =
      mapRange.linearMap (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb))
        (m.coefficientDifferential
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u) := by
  -- The map of fibres is a DG-module morphism into the restriction of scalars along `C_*(Ωφ)`,
  -- whose twisted complex with `m` is that of the image cocycle.
  have hd := congrArg
    (mapRange.linearEquiv (DGRightModule.RestrictScalars.linearEquiv (loopChainMap R φ hb) _))
    (m.coefficientDifferential_mapRange _ _ (squareMapDGRightModuleHom h φ hsq hb) u)
  rwa [mapRange_linearEquiv_coefficientDifferential_restrictScalars,
    mapRange_linearEquiv_mapRange_squareMapDGRightModuleHom,
    mapRange_linearEquiv_mapRange_squareMapDGRightModuleHom] at hd

end RowFiniteTwistingCocycle

end SquareMap

namespace RowFiniteContinuationCocycle

variable {E E' B B' : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  [TopologicalSpace B'] {b : B} {b' : B'} {R : Type u} [CommRing R]
  {P Q : Type u} {ind : P → ℤ} {indQ : Q → ℤ}
  {mP : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
    (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
    P ind}
  {mQ : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B' b' R)
    (cubicalChainGrading (MooreLoopSpace B' b') R)
    (cubicalChainDifferential (MooreLoopSpace B' b') R) Q indQ}
  {φ : C(B, B')} {hb : φ b = b'} {p : C(E, B)} {p' : C(E', B')}

/-- The coefficient map of `ν` after pushing the coefficients forward along the map of fibres of a
commutative square preserves the total degree. -/
private theorem isHomogeneous_coefficientMap_comp_mapRange_squareMap
    (ν : RowFiniteContinuationCocycle (mP.map (loopChainMap R φ hb)) mQ) (h : C(E, E'))
    (hsq : p'.comp h = φ.comp p) :
    LinearMap.IsHomogeneous (ν.coefficientMap ∘ₗ
        mapRange.linearMap (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)))
      (rowFiniteTotalGrading (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R) ind)
      (rowFiniteTotalGrading (cubicalChainModuleGrading (Fiber p' b') (MooreLoopSpace B' b') R)
        indQ) 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hu ↦ by
    have hsqu := (mapRange_linearEquiv_mem_rowFiniteTotalGrading_iff (loopChainMap R φ hb)).2
      ((squareMapDGRightModuleHom h φ hsq hb).mapRange_mem_rowFiniteTotalGrading hu)
    rw [mapRange_linearEquiv_mapRange_squareMapDGRightModuleHom] at hsqu
    simpa only [add_zero, LinearMap.comp_apply] using ν.coefficientMap_mem_totalGrading hsqu

/-- The **direct map of a commutative square** `p' ∘ h = φ ∘ p` with `φ b = b'`, along a
continuation cocycle `ν` from the image `C_*(Ωφ) ∘ mP` of a twisting cocycle over the loop chains
at `b` to a twisting cocycle `mQ` over the loop chains at `b'`. It is the cochain map from the
twisted complex of `mP` with coefficients in the DG local system `C_*(F'_p)` of `p` to the twisted
complex of `mQ` with coefficients in the DG local system `C_*(F'_{p'})` of `p'` that pushes each
coefficient forward along the map of fibres `(e, γ) ↦ (h e, φ ∘ γ)` and then applies the
coefficient map of `ν`. -/
def fibrationDirectMap (ν : RowFiniteContinuationCocycle (mP.map (loopChainMap R φ hb)) mQ)
    (h : C(E, E')) (hsq : p'.comp h = φ.comp p) :
    mP.coefficientCochainComplex
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) ⟶
      mQ.coefficientCochainComplex
        (cubicalChainModule_isDGRightModule (Fiber p' b') (MooreLoopSpace B' b') R) :=
  mP.coefficientCochainComplexMap _ _ (squareMapDGRightModuleHom h φ hsq hb) ≫
    (mP.coefficientCochainComplexRestrictScalarsIso (loopChainMap R φ hb) _).hom ≫
      ν.continuationHom _

/-- The components of the direct map of a commutative square push each coefficient forward along
the map of fibres and then apply the coefficient map of `ν`. -/
@[simp]
theorem fibrationDirectMap_f_apply
    (ν : RowFiniteContinuationCocycle (mP.map (loopChainMap R φ hb)) mQ) (h : C(E, E'))
    (hsq : p'.comp h = φ.comp p) (n : ℤ)
    (x : (mP.coefficientCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).X n) :
    (mQ.coefficientCochainComplexXEquiv _ n (((ν.fibrationDirectMap h hsq).f n).hom x) :
        Q →₀ cubicalChainModule (Fiber p' b') (MooreLoopSpace B' b') R) =
      ν.coefficientMap (mapRange.linearMap
        (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb))
        (mP.coefficientCochainComplexXEquiv _ n x :
          P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)) := by
  rw [fibrationDirectMap, comp_f, comp_f, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, continuationHom_f_apply,
    RowFiniteTwistingCocycle.coefficientCochainComplexXEquiv_restrictScalarsIso_hom_f_apply,
    RowFiniteTwistingCocycle.coefficientCochainComplexXEquiv_coefficientCochainComplexMap_f_apply,
    mapRange_linearEquiv_mapRange_squareMapDGRightModuleHom]

/-- The direct map of a commutative square is the graded cochain map of the coefficient map of `ν`
after pushing the coefficients forward along the map of fibres. -/
private theorem fibrationDirectMap_eq_gradedCochainComplexHom
    (ν : RowFiniteContinuationCocycle (mP.map (loopChainMap R φ hb)) mQ) (h : C(E, E'))
    (hsq : p'.comp h = φ.comp p) :
    ν.fibrationDirectMap h hsq = gradedCochainComplexHom (ν.coefficientMap ∘ₗ
        mapRange.linearMap (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)))
      (ν.isHomogeneous_coefficientMap_comp_mapRange_squareMap h hsq) fun _ u ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, ν.coefficientMap_differential,
          mP.coefficientDifferential_map_mapRange_squareMap] :=
  gradedCochainComplex_hom_ext fun n x ↦ by
    rw [gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply]
    exact ν.fibrationDirectMap_f_apply h hsq n x

/-- The **direct map** `φ_*` with coefficients in a DG local system `𝓕` on `(B', b')`, along a
continuation cocycle `ν` from the image `C_*(Ωφ) ∘ mP` of a twisting cocycle over the loop chains
at `b` to a twisting cocycle `mQ` over the loop chains at `b'`. It is the cochain map from the
twisted complex of `mP` with coefficients in the pullback `φ^* 𝓕` to the twisted complex of `mQ`
with coefficients in `𝓕`: the identification of the twisted complex of a restricted module with
that of the image cocycle, followed by the continuation map of `ν`. For the DG local system of a
map `p'`, the direct map of a commutative square is the push-forward of coefficients along the map
of fibres followed by this map
(`TauCeti.RowFiniteContinuationCocycle.fibrationDirectMap_eq_comp_directMap`). -/
def directMap (ν : RowFiniteContinuationCocycle (mP.map (loopChainMap R φ hb)) mQ)
    (𝓕 : DGLocalSystem.{uM} B' b' R) :
    mP.coefficientCochainComplex ((DGLocalSystem.pullback R φ hb).obj 𝓕).isDGRightModule ⟶
      mQ.coefficientCochainComplex 𝓕.isDGRightModule :=
  (mP.coefficientCochainComplexRestrictScalarsIso (loopChainMap R φ hb) 𝓕.isDGRightModule).hom ≫
    ν.continuationHom 𝓕.isDGRightModule

/-- The components of the direct map with coefficients in `𝓕` apply the coefficient map of `ν` to
the coefficient vectors, read in `𝓕`. -/
@[simp]
theorem directMap_f_apply (ν : RowFiniteContinuationCocycle (mP.map (loopChainMap R φ hb)) mQ)
    (𝓕 : DGLocalSystem.{uM} B' b' R) (n : ℤ)
    (x : (mP.coefficientCochainComplex
      ((DGLocalSystem.pullback R φ hb).obj 𝓕).isDGRightModule).X n) :
    (mQ.coefficientCochainComplexXEquiv _ n (((ν.directMap 𝓕).f n).hom x) : Q →₀ 𝓕) =
      ν.coefficientMap (mapRange.linearEquiv
        (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R φ hb) 𝓕)
        (mP.coefficientCochainComplexXEquiv _ n x)) :=
  (ν.continuationHom_f_apply _ n _).trans (congrArg ν.coefficientMap
    (mP.coefficientCochainComplexXEquiv_restrictScalarsIso_hom_f_apply (loopChainMap R φ hb)
      𝓕.isDGRightModule n x))

/-- **Naturality of the direct map in the coefficients**: for a morphism `g : 𝓕 ⟶ 𝓖` of DG local
systems on `(B', b')`, the direct map commutes with the coefficient maps of `φ^* g` and of `g`. -/
@[reassoc]
theorem coefficientCochainComplexMap_pullback_map_comp_directMap
    (ν : RowFiniteContinuationCocycle (mP.map (loopChainMap R φ hb)) mQ)
    {𝓕 𝓖 : DGLocalSystem.{uM} B' b' R} (g : 𝓕 ⟶ 𝓖) :
    mP.coefficientCochainComplexMap _ _ ((DGLocalSystem.pullback R φ hb).map g) ≫
        ν.directMap 𝓖 =
      ν.directMap 𝓕 ≫ mQ.coefficientCochainComplexMap _ _ g :=
  (mP.coefficientCochainComplexMap_restrictScalars_comp_restrictScalarsIso_hom_assoc
      (loopChainMap R φ hb) 𝓕.isDGRightModule 𝓖.isDGRightModule g _).trans
    (congrArg (_ ≫ ·) (ν.coefficientCochainComplexMap_comp_continuationHom _ _ g))

/-- **Naturality of the direct map in the coefficients, in homology**: for a morphism `g : 𝓕 ⟶ 𝓖`
of DG local systems on `(B', b')`, the direct map commutes in homology with the coefficient maps of
`φ^* g` and of `g`. -/
@[reassoc]
theorem homologyMap_coefficientCochainComplexMap_pullback_map_comp_directMap
    (ν : RowFiniteContinuationCocycle (mP.map (loopChainMap R φ hb)) mQ)
    {𝓕 𝓖 : DGLocalSystem.{uM} B' b' R} (g : 𝓕 ⟶ 𝓖) (i : ℤ) :
    homologyMap (mP.coefficientCochainComplexMap _ _ ((DGLocalSystem.pullback R φ hb).map g)) i ≫
        homologyMap (ν.directMap 𝓖) i =
      homologyMap (ν.directMap 𝓕) i ≫ homologyMap (mQ.coefficientCochainComplexMap _ _ g) i := by
  rw [← homologyMap_comp, ← homologyMap_comp,
    coefficientCochainComplexMap_pullback_map_comp_directMap]

/-- The direct map along `r • ν` is `r` times the direct map along `ν`. -/
@[simp]
theorem directMap_smul (r : R)
    (ν : RowFiniteContinuationCocycle (mP.map (loopChainMap R φ hb)) mQ)
    (𝓕 : DGLocalSystem.{uM} B' b' R) :
    (r • ν).directMap 𝓕 = r • ν.directMap 𝓕 := by
  rw [directMap, directMap, continuationHom_smul]
  exact Linear.comp_smul (R := R) _ _ _ _ _ _

/-- **Joined continuation cocycles have homotopic direct maps.** A parametrized cocycle from `ν₀`
to `ν₁` gives a chain homotopy between the direct maps along `ν₀` and `ν₁`, for every DG local
system `𝓕` on `(B', b')`: the direct maps are the continuation maps of `ν₀` and `ν₁` after a
common isomorphism. -/
theorem _root_.TauCeti.RowFiniteParametrizedCocycle.nonempty_homotopy_directMap
    {ν₀ ν₁ : RowFiniteContinuationCocycle (mP.map (loopChainMap R φ hb)) mQ}
    (η : RowFiniteParametrizedCocycle ν₀ ν₁) (𝓕 : DGLocalSystem.{uM} B' b' R) :
    Nonempty (Homotopy (ν₀.directMap 𝓕) (ν₁.directMap 𝓕)) :=
  ⟨((η.homotopy 𝓕.isDGRightModule).compLeft _).symm⟩

/-- **The direct map of a square through the direct map of its coefficients.** For a commutative
square `p' ∘ h = φ ∘ p`, pushing coefficients forward along the morphism
`C_*(F'_p) → φ^* C_*(F'_{p'})` of DG local systems induced by the square
(`TauCeti.fibrationLocalSystemSquareMap`) and then applying the direct map with coefficients in
`C_*(F'_{p'})` is the direct map of the square. -/
theorem fibrationDirectMap_eq_comp_directMap
    (ν : RowFiniteContinuationCocycle (mP.map (loopChainMap R φ hb)) mQ) (h : C(E, E'))
    (hsq : p'.comp h = φ.comp p) :
    ν.fibrationDirectMap h hsq =
      mP.coefficientCochainComplexMap _ _ (fibrationLocalSystemSquareMap R h φ hsq hb) ≫
        ν.directMap (fibrationLocalSystem R p' b') :=
  -- `squareMapDGRightModuleHom` is defined as `fibrationLocalSystemSquareMap`, and the last two
  -- factors of `fibrationDirectMap` are the definition of `directMap`.
  (rfl)

end RowFiniteContinuationCocycle

namespace BrownModel

variable {E E' B B' : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  [TopologicalSpace B'] {b : B} {b' : B'} {H : Type*} {R : Type u} [CommRing R]
  {P Q : Type u} {ind : P → ℤ} {indQ : Q → ℤ} {φ : C(B, B')} {hb : φ b = b'}
  {p : C(E, B)} {p' : C(E', B')}

/-- The homotopy between the two sides of the square: pairing the coefficients pushed forward
along the map of fibres, after the Koszul sign, with the homotopy `k`, followed by the projection
to `E'`. -/
private def directHomotopy (hb : φ b = b') (k : P → cubicalChainModule (MoorePathFrom B' b') H R)
    (h : C(E, E')) (hsq : p'.comp h = φ.comp p) :
    (P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) →ₗ[R]
      cubicalChainModule E' H R :=
  cubicalChainModuleLinearMap R (proj p') ∘ₗ
    coefficientPairing k (Fiber.appendFromMap p' b') ∘ₗ
      mapRange.linearMap ((InternalGrading.ofDecomposition
        (cubicalChainModuleGrading (Fiber p' b') (MooreLoopSpace B' b') R)).koszulTwist 1) ∘ₗ
        mapRange.linearMap (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb))

/-- The homotopy `directHomotopy` lowers the degree by one. -/
private theorem isHomogeneous_directHomotopy {k : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (h : C(E, E')) (hsq : p'.comp h = φ.comp p) :
    LinearMap.IsHomogeneous (directHomotopy hb k h hsq)
      (rowFiniteTotalGrading (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R) ind)
      (cubicalChainModuleGrading E' H R) (-1) :=
  LinearMap.isHomogeneous_def.mpr fun n u hu ↦ by
    rw [directHomotopy, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    refine cubicalChainModuleLinearMap_mem _ ?_
    set v := mapRange.linearMap ((InternalGrading.ofDecomposition
        (cubicalChainModuleGrading (Fiber p' b') (MooreLoopSpace B' b') R)).koszulTwist 1)
      (mapRange.linearMap (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)) u)
    have hv (x : P) :
        v x ∈ cubicalChainModuleGrading (Fiber p' b') (MooreLoopSpace B' b') R (n + ind x) := by
      simpa [v] using InternalGrading.koszulTwist_mem_ofDecomposition _
        (cubicalChainModuleLinearMap_mem _ ((mem_rowFiniteTotalGrading_iff _ _).1 hu x)) 1
    simpa only [← sub_eq_add_neg] using coefficientPairing_mem_cubicalChainModuleGrading (j := -1)
      (fun x ↦ by simpa only [sub_eq_add_neg] using hk x) _
      ((mem_rowFiniteTotalGrading_iff _ _).2 hv)

/-- The two sides of the square agree up to the homotopy `directHomotopy`, on elements:
`h_* proj_* Ψ_M u = ∂ K u + K (D u) + proj'_* Ψ_N (ν (sq_* u))`. -/
private theorem fibrationComparison_eq_directHomotopy (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ)
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x))
    (h : C(E, E')) (hsq : p'.comp h = φ.comp p)
    (u : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
    cubicalChainModuleLinearMap R h
        (cubicalChainModuleLinearMap (G' := H) R (proj p) (M.fibrationComparison p u)) =
      cubicalChainModuleDifferential E' H R (directHomotopy hb k h hsq u) +
        directHomotopy hb k h hsq (M.cocycle.coefficientDifferential
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u) +
        cubicalChainModuleLinearMap (G' := H) R (proj p')
          (N.fibrationComparison p' (ν.coefficientMap (mapRange.linearMap
            (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)) u))) := by
  -- Pair the coefficients pushed forward along the map of fibres with the two solutions
  -- `φ_* g_M` and `g_N ∘ ν` of the cocycle equation of `C_*(Ωφ) ∘ m_M`, homotopic through `k`.
  have hpair := coefficientPairing_sub_coefficientPairing (M.cocycle.map (loopChainMap R φ hb))
    (c := cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) ∘ M.comparison) hk
    Fiber.appendFromMap_op_smul
    (mapRange.linearMap (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)) u)
  rw [M.cocycle.coefficientDifferential_map_mapRange_squareMap,
    ← coefficientPairing_coefficientMap ν _ Fiber.appendFromMap_op_smul,
    coefficientPairing_cubicalChainModuleLinearMap_comp,
    coefficientPairing_mapRange_cubicalChainModuleLinearMap] at hpair
  -- Project to `E'`: appending `φ ∘ δ` to the image of `(e, γ)` and projecting is `h e`.
  have hmap : (proj p').comp (((Fiber.appendFromMap p' b').comp
      ((ContinuousMap.id (Fiber p' b')).prodMap (MoorePathFrom.map φ hb))).comp
        ((Fiber.squareMap h φ hsq hb).prodMap (ContinuousMap.id (MoorePathFrom B b)))) =
      h.comp ((proj p).comp (Fiber.appendFromMap p b)) :=
    ContinuousMap.ext fun q ↦ by simp
  have hproj := congrArg (cubicalChainModuleLinearMap (G' := H) R (proj p')) hpair
  simp only [map_sub, map_add, ← cubicalChainModuleDifferential_linearMap,
    cubicalChainModuleLinearMap_coefficientPairing, hmap] at hproj
  rw [fibrationComparison_def, fibrationComparison_def, directHomotopy]
  simp only [LinearMap.comp_apply, cubicalChainModuleLinearMap_coefficientPairing]
  rw [← hproj]
  abel

/-- The direct map of a square followed by the fibration comparison of `N` to the chains on `E'` is
the graded cochain map of the composite linear map, followed by the cubical identification. -/
private theorem exists_fibrationDirectMap_comp_projFibrationComparisonCochainMap_eq
    (N : BrownModel B' b' H R Q indQ) {mP : RowFiniteTwistingCocycle (R := R)
      (A := loopChainAlgebra B b R) (cubicalChainGrading (MooreLoopSpace B b) R)
      (cubicalChainDifferential (MooreLoopSpace B b) R) P ind}
    (ν : RowFiniteContinuationCocycle (mP.map (loopChainMap R φ hb)) N.cocycle) (h : C(E, E'))
    (hsq : p'.comp h = φ.comp p) :
    ∃ hL hcommL, ν.fibrationDirectMap h hsq ≫ N.projFibrationComparisonCochainMap p' =
      gradedCochainComplexHom
        ((cubicalChainModuleLinearMap (G := H) (G' := H) R (proj p') ∘ₗ
          N.fibrationComparison p') ∘ₗ (ν.coefficientMap ∘ₗ mapRange.linearMap
            (cubicalChainModuleLinearMap R (Fiber.squareMap h φ hsq hb)))) hL hcommL ≫
        (cubicalChainModuleCochainComplexIso E' H R).hom := by
  refine ⟨?_, fun _ u ↦ ?_, ?_⟩
  · simpa only [add_zero] using (N.isHomogeneous_proj_fibrationComparison p').comp
      (ν.isHomogeneous_coefficientMap_comp_mapRange_squareMap h hsq)
  · simp only [LinearMap.comp_apply]
    rw [cubicalChainModuleDifferential_linearMap, ← N.fibrationComparison_coefficientDifferential,
      ν.coefficientMap_differential, mP.coefficientDifferential_map_mapRange_squareMap]
  · rw [projFibrationComparisonCochainMap, ← Category.assoc,
      ν.fibrationDirectMap_eq_gradedCochainComplexHom]
    exact congrArg (· ≫ _) (gradedCochainComplexHom_comp _ _ _ _ _ _).symm

/-- The fibration comparison of `M` to the chains on `E` followed by `h_*` is the graded cochain map
of the composite linear map, followed by the cubical identification. -/
private theorem exists_projFibrationComparisonCochainMap_comp_extendMap_eq
    (M : BrownModel B b H R P ind) (h : C(E, E')) :
    ∃ hL' hcommL', M.projFibrationComparisonCochainMap p ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom h))
          ComplexShape.embeddingDownNat =
      gradedCochainComplexHom (cubicalChainModuleLinearMap (G := H) (G' := H) R h ∘ₗ
          (cubicalChainModuleLinearMap (G := H) (G' := H) R (proj p) ∘ₗ M.fibrationComparison p))
        hL' hcommL' ≫ (cubicalChainModuleCochainComplexIso E' H R).hom := by
  refine ⟨?_, fun _ u ↦ ?_, ?_⟩
  · simpa only [add_zero] using (cubicalChainModuleLinearMap_isHomogeneous h).comp
      (M.isHomogeneous_proj_fibrationComparison p)
  · simp only [LinearMap.comp_apply]
    rw [cubicalChainModuleDifferential_linearMap, cubicalChainModuleDifferential_linearMap,
      ← M.fibrationComparison_coefficientDifferential]
  · rw [projFibrationComparisonCochainMap, Category.assoc,
      ← cubicalChainModuleCochainComplexHom_comp_cubicalChainModuleCochainComplexIso_hom,
      ← Category.assoc]
    exact congrArg (· ≫ _) (gradedCochainComplexHom_comp _ _ _ _ _ _).symm

/-- **The direct map of a commutative square corresponds to the map of total spaces.** Let `M`
and `N` be Brown models at `b` and `b'`, `φ : B → B'` a map with `φ b = b'`, and `ν` a continuation
cocycle from `C_*(Ωφ) ∘ m_M` to `m_N` lifting `φ_* g_M` along `g_N` up to a homotopy `k`, as given
by `TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`. For a commutative
square `p' ∘ h = φ ∘ p`, the direct map of the square followed by the fibration comparison of `N`
to the chains on `E'` and the fibration comparison of `M` to the chains on `E` followed by `h_*`
induce the same maps in homology. -/
theorem homologyMap_fibrationDirectMap_comp_projFibrationComparisonCochainMap
    (M : BrownModel B b H R P ind) (N : BrownModel B' b' H R Q indQ)
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x))
    (h : C(E, E')) (hsq : p'.comp h = φ.comp p) (i : ℤ) :
    homologyMap (ν.fibrationDirectMap h hsq ≫ N.projFibrationComparisonCochainMap p') i =
      homologyMap (M.projFibrationComparisonCochainMap p ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom h))
          ComplexShape.embeddingDownNat) i := by
  -- Both sides are graded cochain maps of linear maps followed by the cubical identification of
  -- the chains on `E'`; the linear maps are homotopic through `directHomotopy`.
  obtain ⟨hL, hcommL, e₁⟩ :=
    exists_fibrationDirectMap_comp_projFibrationComparisonCochainMap_eq N ν h hsq
  obtain ⟨hL', hcommL', e₂⟩ := exists_projFibrationComparisonCochainMap_comp_extendMap_eq M h
  rw [e₁, e₂]
  exact (((gradedCochainComplexHomotopy hL' hL hcommL' hcommL _
    (isHomogeneous_directHomotopy hk_mem h hsq) fun _ u ↦
      fibrationComparison_eq_directHomotopy M N ν hk h hsq u).compRight _).homologyMap_eq i).symm

end BrownModel

/-! ### Direct maps and Brown's theorem -/

namespace BrownModel

variable {E E' B B' : Type} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  [TopologicalSpace B'] {b : B} {b' : B'} {H : Type*} {R : Type} [CommRing R] {P Q : Type}
  {ind : P → ℤ} {indQ : Q → ℤ} {φ : C(B, B')} {hb : φ b = b'} {p : C(E, B)} {p' : C(E', B')}

/-- **Direct maps correspond to maps of total spaces.** Let `M` and `N` be Brown models at `b` and
`b'`, and `p' ∘ h = φ ∘ p` a commutative square with `φ b = b'` whose fibration comparisons to the
chains on the total spaces are quasi-isomorphisms, for instance over CW bases
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap`). For a continuation cocycle `ν`
from `C_*(Ωφ) ∘ m_M` to `m_N` lifting `φ_* g_M` along `g_N` up to a homotopy `k`, as given by
`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`, the direct map of the square,
from the homology of `B` with coefficients in `C_*(F'_p)` to the homology of `B'` with coefficients
in `C_*(F'_{p'})`, is the map `h_* : H_n(E) → H_n(E')` under the isomorphisms of Brown's theorem
`TauCeti.BrownModel.fibrationHomologyIso`. -/
@[reassoc]
theorem homologyMap_fibrationDirectMap_fibrationHomologyIso_hom (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ)
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x))
    (h : C(E, E')) (hsq : p'.comp h = φ.comp p)
    [QuasiIso (M.projFibrationComparisonCochainMap p)]
    [QuasiIso (N.projFibrationComparisonCochainMap p')] (n : ℕ) :
    homologyMap (ν.fibrationDirectMap h hsq) (-n) ≫ (N.fibrationHomologyIso p' n).hom =
      (M.fibrationHomologyIso p n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom h)) n := by
  rw [fibrationHomologyIso_hom, fibrationHomologyIso_hom, ← homologyMap_comp_assoc,
    homologyMap_fibrationDirectMap_comp_projFibrationComparisonCochainMap M N ν hk_mem hk h hsq,
    homologyMap_comp_assoc, extendHomologyIso_hom_naturality, Category.assoc]

end BrownModel

/-! ### Direct maps along weak homotopy equivalences -/

namespace BrownModel

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {b : B} {b' : B'} {H : Type*}
  {R : Type u} [CommRing R] {P Q : Type u} {ind : P → ℤ} {indQ : Q → ℤ} {φ : C(B, B')}
  {hb : φ b = b'}

/-- **A direct map along a weak homotopy equivalence is a homotopy equivalence, for every DG local
system.** Let `M` and `N` be Brown models at `b` and `b'`, and `φ : B → B'` a map with `φ b = b'`
whose Moore loop map `Ωφ` is a weak homotopy equivalence, for instance a weak homotopy equivalence
`φ` (`ContinuousMap.IsWeakHomotopyEquivalence.mooreLoopSpaceMap`). For a continuation cocycle `ν`
from `C_*(Ωφ) ∘ m_M` to `m_N` lifting `φ_* g_M` along `g_N` up to a homotopy `k`, as given by
`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`, the direct map
`φ_* : H(B; φ^* 𝓕) → H(B'; 𝓕)` is induced by a homotopy equivalence of twisted complexes, for
every DG local system `𝓕` on `(B', b')`. -/
theorem exists_homotopyEquiv_hom_eq_directMap (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ)
    (hφ : (MooreLoopSpace.map φ hb).toContinuousMap.IsWeakHomotopyEquivalence)
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x))
    (𝓕 : DGLocalSystem.{uM} B' b' R) :
    ∃ e : HomotopyEquiv
        (M.cocycle.coefficientCochainComplex
          ((DGLocalSystem.pullback R φ hb).obj 𝓕).isDGRightModule)
        (N.cocycle.coefficientCochainComplex 𝓕.isDGRightModule),
      e.hom = ν.directMap 𝓕 := by
  -- The push-forward of `M` is a Brown model at `b'`, with cocycle `C_*(Ωφ) ∘ m_M` and comparison
  -- `φ_* g_M`, so `ν` is compatible with the comparisons of two Brown models at `b'`.
  have hE := (M.map φ hb hφ).exists_rowFiniteHomologous_ν_eq_of_homotopy N
  rw [map_cocycle] at hE
  simp only [map_comparison] at hE
  obtain ⟨E, rfl⟩ := hE ν hk_mem hk
  refine ⟨(HomotopyEquiv.ofIso (M.cocycle.coefficientCochainComplexRestrictScalarsIso
    (loopChainMap R φ hb) 𝓕.isDGRightModule)).trans (E.homotopyEquiv 𝓕.isDGRightModule), ?_⟩
  rw [HomotopyEquiv.trans_hom, RowFiniteHomologous.homotopyEquiv_hom]
  -- The direct map is defined as this composite.
  rfl

/-- **A direct map along a weak homotopy equivalence is a quasi-isomorphism, for every DG local
system.** For Brown models `M` and `N` at `b` and `b'`, a map `φ : B → B'` with `φ b = b'` whose
Moore loop map is a weak homotopy equivalence, and a continuation cocycle `ν` lifting `φ_* g_M`
along `g_N` up to a homotopy `k`, the direct map `φ_* : H(B; φ^* 𝓕) → H(B'; 𝓕)` is an isomorphism
for every DG local system `𝓕` on `(B', b')`. -/
theorem quasiIso_directMap (M : BrownModel B b H R P ind) (N : BrownModel B' b' H R Q indQ)
    (hφ : (MooreLoopSpace.map φ hb).toContinuousMap.IsWeakHomotopyEquivalence)
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x))
    (𝓕 : DGLocalSystem.{uM} B' b' R) :
    QuasiIso (ν.directMap 𝓕) := by
  obtain ⟨e, he⟩ := M.exists_homotopyEquiv_hom_eq_directMap N hφ ν hk_mem hk 𝓕
  rw [← he]
  infer_instance

end BrownModel

end TauCeti
