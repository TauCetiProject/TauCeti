/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.PointInclusion
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing
public import TauCeti.Topology.PathSpace.Moore.Replacement.Pullback.Point

/-!
# The path fibration of a point as a resolution of the pulled-back path fibration

Let `θ : D → B` be a map and `b` a point of `B`. The chains on the pullback `θ^* P_b B` of the based
path fibration form a DG left module over the chain algebra `C_*(Ω_b B)`. Let `m` be a twisting
cocycle with values in this algebra, and `g x` a family of chains on `θ^* P_b B` indexed by its
generators. The map from the free left module twisted by `m`

`K_m → C_*(θ^* P_b B)`, `∑ a_x · x ↦ ∑ a_x · g x`

is an instance of the pairings of coefficient vectors with the chains `g x`
(`TauCeti.coefficientPairing`), by which a fibration theorem computes the homology of the homotopy
pullback of `θ` with a map `p : E → B`. It is the pairing for `p` the inclusion of `b`: the DG local
system of this inclusion is the regular one, `C_*(Ω_b B)`, and its homotopy pullback with `θ` is
`θ^* P_b B`. So the fibration theorem for this single `p` says that `K_m` is a semi-free resolution
of `C_*(θ^* P_b B)`, in the elementwise form used by the lifting theorems for semi-free modules:
every relative cycle of the map is a relative boundary.

## Main results

* `TauCeti.exists_differential_eq_and_linearCombination_add_eq_of_coefficientPairing`: the map out
  of `K_m` is a quasi-isomorphism if the coefficient pairing for the inclusion of `b` is.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
-/

public section

noncomputable section

open CategoryTheory Finsupp MulOpposite

namespace TauCeti

universe u

open MooreReplacement

variable {D : Type*} {B : Type u} [TopologicalSpace D] [TopologicalSpace B] {θ : C(D, B)} {b : B}
  {H : Type*} {R : Type*} [CommRing R] {P : Type*} {ind : P → ℤ}

/-- The chains on the Moore loops at `b`, read as chains on the fibre over `b` of the Moore-path
replacement of the inclusion of `b`: the inverse of
`TauCeti.fibrationLocalSystemSubtypeValSelfIso`, as an `R`-linear equivalence on coefficient
vectors. -/
private def fiberVector : (P →₀ loopChainAlgebra B b R) ≃ₗ[R]
    P →₀ cubicalChainModule (Fiber (ContinuousMap.subtypeVal ({b} : Set B)) b)
      (MooreLoopSpace B b) R :=
  mapRange.linearEquiv (DGRightModuleCat.forgetToModuleCat.mapIso
    (fibrationLocalSystemSubtypeValSelfIso R b).symm).toLinearEquiv

/-- `TauCeti.fiberVector` applies the inverse of `TauCeti.fibrationLocalSystemSubtypeValSelfIso`
to each coefficient. -/
private theorem fiberVector_apply (c : P →₀ loopChainAlgebra B b R) :
    fiberVector c = mapRange.linearMap
      ((fibrationLocalSystemSubtypeValSelfIso R b).inv.toLinearMap.restrictScalars R) c :=
  -- `fiberVector` is `mapRange.linearEquiv` of the inverse isomorphism, read through
  -- `forgetToModuleCat.mapIso`, `Iso.symm` and `toLinearEquiv`, all of which unfold to the
  -- `R`-linear map underlying the inverse.
  (rfl)

/-- `TauCeti.fiberVector` on an elementary vector. -/
private theorem fiberVector_single (x : P) (a : loopChainAlgebra B b R) :
    fiberVector (single x a) = single x (cubicalChainModuleLinearMap R
      ((Fiber.homeomorphPathsBetween b b).symm.toContinuousMap.comp
        (MoorePathBetween.loopHomeomorph b).toContinuousMap)
      ((cubicalChainModuleEquiv (MooreLoopSpace B b) (MooreLoopSpace B b) R).symm a)) := by
  rw [fiberVector_apply, mapRange.linearMap_apply, mapRange_single]
  exact congrArg _ (fibrationLocalSystemSubtypeValSelfIso_inv_apply R b a)

/-- The identification of the coefficients carries the twisted differential of the free left module
to the differential on coefficient vectors. -/
private theorem coefficientDifferential_fiberVector
    (m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
      (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
      P ind) (c : P →₀ loopChainAlgebra B b R) :
    m.coefficientDifferential (cubicalChainModule_isDGRightModule
        (Fiber (ContinuousMap.subtypeVal ({b} : Set B)) b) (MooreLoopSpace B b) R)
        (fiberVector c) =
      fiberVector (rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
        (d := cubicalChainDifferential (MooreLoopSpace B b) R) m.m c) := by
  rw [← m.coefficientDifferential_isDGRightModule (hA := loopChain_isDGAlgebra B b R),
    fiberVector_apply, fiberVector_apply]
  exact m.coefficientDifferential_mapRange _ _ (fibrationLocalSystemSubtypeValSelfIso R b).inv c

/-- The identification of the coefficients carries linear combinations of the chains `g x` to the
pairing with them. -/
private theorem coefficientPairing_fiberVector
    (g : P → cubicalChainModule (MoorePathPullback θ b) H R) (c : P →₀ loopChainAlgebra B b R) :
    cubicalChainModuleLinearMap R
        (MooreReplacementPullback.homeomorphMoorePathPullback θ b).toContinuousMap
        (coefficientPairing g
          (MooreReplacementPullback.appendFromMap (ContinuousMap.subtypeVal {b}) θ b)
          (fiberVector c)) =
      linearCombination (loopChainAlgebra B b R) g c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, hc, hc']
  | single x a =>
    have ha := cubicalChainModuleEquiv_smul_eq_cubicalChainPairing
      ((cubicalChainModuleEquiv (MooreLoopSpace B b) (MooreLoopSpace B b) R).symm a) (g x)
    rw [LinearEquiv.apply_symm_apply] at ha
    rw [linearCombination_single, ha, fiberVector_single, coefficientPairing_single,
      cubicalChainPairing_cubicalChainModuleLinearMap_left,
      cubicalChainModuleLinearMap_cubicalChainPairing]
    exact congrArg (cubicalChainPairing _ H R · _ (g x)) <| ContinuousMap.ext fun z ↦
      (MooreReplacementPullback.homeomorphMoorePathPullback_appendFromMap z.1 z.2).trans
        (leftActMap_apply _ _ z).symm

/-- **A twisted free left module resolves the pulled-back path fibration.** Let `m` be a twisting
cocycle over the chains on the Moore loops at `b`, and `g x` chains on the pullback along `θ` of the
based path fibration `P_b B → B`. Suppose that pairing coefficient vectors with the `g x`, for the
inclusion of `b`, is a quasi-isomorphism: every relative cycle `(u, w)` is a relative boundary. Then
so is the map `∑ a_x · x ↦ ∑ a_x · g x` out of the free left module twisted by `m`. -/
theorem exists_differential_eq_and_linearCombination_add_eq_of_coefficientPairing
    (m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
      (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
      P ind)
    {g : P → cubicalChainModule (MoorePathPullback θ b) H R}
    (h : ∀ u w, m.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber (ContinuousMap.subtypeVal ({b} : Set B)) b)
          (MooreLoopSpace B b) R) u = 0 →
      coefficientPairing g
          (MooreReplacementPullback.appendFromMap (ContinuousMap.subtypeVal {b}) θ b) u =
        cubicalChainModuleDifferential _ H R w →
      ∃ u' w', m.coefficientDifferential
          (cubicalChainModule_isDGRightModule (Fiber (ContinuousMap.subtypeVal ({b} : Set B)) b)
            (MooreLoopSpace B b) R) u' = u ∧
        coefficientPairing g
            (MooreReplacementPullback.appendFromMap (ContinuousMap.subtypeVal {b}) θ b) u' +
          cubicalChainModuleDifferential _ H R w' = w)
    (c : P →₀ loopChainAlgebra B b R) (w : cubicalChainModule (MoorePathPullback θ b) H R)
    (hc : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
      (d := cubicalChainDifferential (MooreLoopSpace B b) R) m.m c = 0)
    (hw : linearCombination (loopChainAlgebra B b R) g c =
      cubicalChainModuleDifferential (MoorePathPullback θ b) H R w) :
    ∃ c' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
        (d := cubicalChainDifferential (MooreLoopSpace B b) R) m.m c' = c ∧
      linearCombination (loopChainAlgebra B b R) g c' +
        cubicalChainModuleDifferential (MoorePathPullback θ b) H R w' = w := by
  set q := MooreReplacementPullback.homeomorphMoorePathPullback θ b
  have hq₁ : q.symm.toContinuousMap.comp q.toContinuousMap = .id _ :=
    ContinuousMap.ext q.symm_apply_apply
  have hq₂ : q.toContinuousMap.comp q.symm.toContinuousMap = .id _ :=
    ContinuousMap.ext q.apply_symm_apply
  obtain ⟨u', w', hu', hw'⟩ := h (fiberVector c)
    (cubicalChainModuleLinearMap R q.symm.toContinuousMap w)
    (by rw [coefficientDifferential_fiberVector, hc, map_zero])
    (by rw [cubicalChainModuleDifferential_linearMap, ← hw, ← coefficientPairing_fiberVector,
      cubicalChainModuleLinearMap_linearMap_of_comp_eq_id hq₁])
  obtain ⟨c', rfl⟩ := fiberVector.surjective u'
  refine ⟨c', cubicalChainModuleLinearMap R q.toContinuousMap w', fiberVector.injective ?_, ?_⟩
  · rw [← coefficientDifferential_fiberVector, hu']
  · rw [← coefficientPairing_fiberVector, cubicalChainModuleDifferential_linearMap, ← map_add, hw',
      cubicalChainModuleLinearMap_linearMap_of_comp_eq_id hq₂]

end TauCeti
