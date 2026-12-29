/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Equivalence
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing.CochainMap

-- The coefficient pairing cochain map is a graded cochain map followed by the cubical
-- identification, and continuation maps are graded cochain maps; the proofs below use these forms.
import all TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Equivalence
import all TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Coefficients
import all TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing.CochainMap

/-!
# Homotopic solutions of the cocycle equation give the same pairing in homology

Let `m` be a row-finite twisting cocycle over the cubical chains of a topological monoid `G`, and
let `c x` and `c' x` be two families of chains of a space `Y` with a left action of `G`, both
solving the cocycle equation `∑_y m_{x,y} · c_y = ∂ c_x`. Pairing with them along a balanced map
`f : X × Y → Z` gives two cochain maps from the twisted complex of `m` with coefficients in the
chains of `X` to the chains of `Z` (`TauCeti.coefficientPairingCochainMap`). A homotopy between the
two solutions, a family of chains `k x` with
`∂ k_x + ∑_y (-1)^{|m_{x,y}|} m_{x,y} · k_y = c_x - c'_x`, makes these cochain maps homotopic
(`TauCeti.coefficientPairing_sub_coefficientPairing`), so they agree in homology
(`TauCeti.homologyMap_coefficientPairingCochainMap_eq`).

A solution `c'` over a second cocycle `m'` and a continuation cocycle `ν` from `m` to `m'` give the
solution `x ↦ ∑_y ν_{x,y} · c'_y` over `m`, whose pairing is the continuation map of `ν` followed by
the pairing with `c'`
(`TauCeti.continuationHom_comp_coefficientPairingCochainMap`). So if this solution is homotopic to a
solution `c`, the pairing with `c` agrees in homology with the continuation map followed by the
pairing with `c'` (`TauCeti.homologyMap_continuationHom_comp_coefficientPairingCochainMap_eq`).

## Main results

* `TauCeti.homologyMap_coefficientPairingCochainMap_eq`: homotopic solutions of the cocycle equation
  have pairings inducing the same maps in homology.
* `TauCeti.RowFiniteContinuationCocycle.linearCombination_linearCombination_ν`: a continuation
  cocycle pulls solutions of the cocycle equation back.
* `TauCeti.continuationHom_comp_coefficientPairingCochainMap`: a continuation map followed by the
  pairing.
* `TauCeti.homologyMap_continuationHom_comp_coefficientPairingCochainMap_eq`: the same up to a
  homotopy of solutions, in homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 2 and §7.1.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex MulOpposite

namespace TauCeti

universe u

variable {G K : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G] {X : Type u}
  [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] {Z : Type u} [TopologicalSpace Z]
  [MulAction Gᵐᵒᵖ X] [ContinuousSMul Gᵐᵒᵖ X] [MulAction G Y] [ContinuousSMul G Y]
  {R : Type u} [CommRing R] {P Q : Type u} {ind : P → ℤ} {indQ : Q → ℤ}
  {m : RowFiniteTwistingCocycle (R := R) (A := normalizedCubicalChainAlgebra G R)
    (cubicalChainGrading G R) (cubicalChainDifferential G R) P ind}
  {m' : RowFiniteTwistingCocycle (R := R) (A := normalizedCubicalChainAlgebra G R)
    (cubicalChainGrading G R) (cubicalChainDifferential G R) Q indQ}
  {f : C(X × Y, Z)}

/-- **Homotopic solutions of the cocycle equation have the same pairing in homology.** Let `c` and
`c'` be two families of chains of `Y` solving the cocycle equation of `m`, joined by chains `k x` of
degree `-ind x - 1` with `∂ k_x + ∑_y (-1)^{|m_{x,y}|} m_{x,y} · k_y = c_x - c'_x`. Then the
pairings with `c` and with `c'` along a balanced map `f` induce the same maps in homology. -/
theorem homologyMap_coefficientPairingCochainMap_eq {c c' k : P → cubicalChainModule Y K R}
    (hdeg : ∀ x, c x ∈ cubicalChainModuleGrading Y K R (-ind x))
    (hc : ∀ x, Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) c (m.m x) =
      cubicalChainModuleDifferential Y K R (c x))
    (hdeg' : ∀ x, c' x ∈ cubicalChainModuleGrading Y K R (-ind x))
    (hc' : ∀ x, Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) c' (m.m x) =
      cubicalChainModuleDifferential Y K R (c' x))
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading Y K R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential Y K R (k x) +
        rowFiniteSignedMap (R := R) (A := normalizedCubicalChainAlgebra G R)
          (𝒜 := cubicalChainGrading G R) k (m.m x) = c x - c' x)
    (hf : ∀ (g : G) (x : X) (y : Y), f (op g • x, y) = f (x, g • y)) (i : ℤ) :
    homologyMap (coefficientPairingCochainMap m hdeg hc hf) i =
      homologyMap (coefficientPairingCochainMap m hdeg' hc' hf) i := by
  -- The homotopy pairs with `k`, after the Koszul sign on the coefficients.
  let L : (P →₀ cubicalChainModule X G R) →ₗ[R] cubicalChainModule Z K R :=
    coefficientPairing k f ∘ₗ Finsupp.mapRange.linearMap
      ((InternalGrading.ofDecomposition (cubicalChainModuleGrading X G R)).koszulTwist 1)
  have hL : LinearMap.IsHomogeneous L
      (rowFiniteTotalGrading (cubicalChainModuleGrading X G R) ind)
      (cubicalChainModuleGrading Z K R) (-1) := LinearMap.isHomogeneous_def.mpr fun n u hu ↦ by
    have hu' (x : P) := InternalGrading.koszulTwist_mem_ofDecomposition _
      ((mem_rowFiniteTotalGrading_iff _ _).1 hu x) 1
    simpa only [L, LinearMap.comp_apply, ← sub_eq_add_neg] using
      coefficientPairing_mem_cubicalChainModuleGrading (j := -1)
        (fun x ↦ by simpa only [sub_eq_add_neg] using hk_mem x) f
        ((mem_rowFiniteTotalGrading_iff _ _).2 fun x ↦ by simpa using hu' x)
  refine Homotopy.homologyMap_eq (Homotopy.compRight (gradedCochainComplexHomotopy
    (isHomogeneous_coefficientPairing hdeg f) (isHomogeneous_coefficientPairing hdeg' f)
    (fun _ u ↦ (coefficientPairing_coefficientDifferential m hc hf u).symm)
    (fun _ u ↦ (coefficientPairing_coefficientDifferential m hc' hf u).symm) L hL
    fun _ u ↦ ?_) _) i
  exact sub_eq_iff_eq_add.1 (coefficientPairing_sub_coefficientPairing m hk hf u)

namespace RowFiniteContinuationCocycle

/-- Combining chains of degree `-ind` with the rows of a continuation cocycle gives chains of degree
`-ind`. -/
theorem linearCombination_ν_mem_cubicalChainModuleGrading (ν : RowFiniteContinuationCocycle m m')
    {c : Q → cubicalChainModule Y K R}
    (hdeg : ∀ x, c x ∈ cubicalChainModuleGrading Y K R (-indQ x)) (x : P) :
    Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) c (ν.ν x) ∈
      cubicalChainModuleGrading Y K R (-ind x) :=
  linearCombination_mem_of_mem_rowFiniteTotalGrading hdeg (ν.ν_mem_rowFiniteTotalGrading x)

/-- **Continuation cocycles pull solutions of the cocycle equation back**: let `ν` be a continuation
cocycle from `m` to `m'` and `c` a solution of the cocycle equation of `m'`. The combinations
`x ↦ ∑_y ν_{x,y} · c_y` solve the cocycle equation of `m`. -/
theorem linearCombination_linearCombination_ν (ν : RowFiniteContinuationCocycle m m')
    {c : Q → cubicalChainModule Y K R}
    (hc : ∀ x, Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) c (m'.m x) =
      cubicalChainModuleDifferential Y K R (c x)) (x : P) :
    Finsupp.linearCombination (normalizedCubicalChainAlgebra G R)
        (fun y ↦ Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) c (ν.ν y)) (m.m x) =
      cubicalChainModuleDifferential Y K R
        (Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) c (ν.ν x)) := by
  rw [← linearCombination_rowFiniteTwistedDifferential (cubicalChainModule_isDGLeftModule G Y K R)
    m'.m hc, ν.continuation, Finsupp.linearCombination_linearCombination]

end RowFiniteContinuationCocycle

/-- **A continuation map followed by a pairing.** Let `ν` be a continuation cocycle from `m` to `m'`
and `c` a solution of the cocycle equation of `m'`. The continuation map of `ν` with coefficients in
the chains of `X`, followed by the pairing with `c`, is the pairing with the solution
`x ↦ ∑_y ν_{x,y} · c_y` of the cocycle equation of `m`. -/
theorem continuationHom_comp_coefficientPairingCochainMap (ν : RowFiniteContinuationCocycle m m')
    {c : Q → cubicalChainModule Y K R}
    (hdeg : ∀ x, c x ∈ cubicalChainModuleGrading Y K R (-indQ x))
    (hc : ∀ x, Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) c (m'.m x) =
      cubicalChainModuleDifferential Y K R (c x))
    (hf : ∀ (g : G) (x : X) (y : Y), f (op g • x, y) = f (x, g • y)) :
    ν.continuationHom (cubicalChainModule_isDGRightModule X G R) ≫
        coefficientPairingCochainMap m' hdeg hc hf =
      coefficientPairingCochainMap m (ν.linearCombination_ν_mem_cubicalChainModuleGrading hdeg)
        (ν.linearCombination_linearCombination_ν hc) hf := by
  rw [coefficientPairingCochainMap, coefficientPairingCochainMap, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  unfold coefficientPairingGradedHom
  refine (gradedCochainComplexHom_comp _ _ _ _ _ _).symm.trans ?_
  congr 1
  exact LinearMap.ext fun u ↦ coefficientPairing_coefficientMap ν c hf u

/-- **A continuation map followed by a pairing, up to homotopy.** Let `ν` be a continuation cocycle
from `m` to `m'`, and let `c` and `c'` be solutions of the cocycle equations of `m` and `m'`. If `c`
is homotopic to the solution `x ↦ ∑_y ν_{x,y} · c'_y`, the pairing with `c` and the continuation map
of `ν` followed by the pairing with `c'` induce the same maps in homology. -/
theorem homologyMap_continuationHom_comp_coefficientPairingCochainMap_eq
    (ν : RowFiniteContinuationCocycle m m') {c k : P → cubicalChainModule Y K R}
    {c' : Q → cubicalChainModule Y K R}
    (hdeg : ∀ x, c x ∈ cubicalChainModuleGrading Y K R (-ind x))
    (hc : ∀ x, Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) c (m.m x) =
      cubicalChainModuleDifferential Y K R (c x))
    (hdeg' : ∀ x, c' x ∈ cubicalChainModuleGrading Y K R (-indQ x))
    (hc' : ∀ x, Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) c' (m'.m x) =
      cubicalChainModuleDifferential Y K R (c' x))
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading Y K R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential Y K R (k x) +
        rowFiniteSignedMap (R := R) (A := normalizedCubicalChainAlgebra G R)
          (𝒜 := cubicalChainGrading G R) k (m.m x) =
      c x - Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) c' (ν.ν x))
    (hf : ∀ (g : G) (x : X) (y : Y), f (op g • x, y) = f (x, g • y)) (i : ℤ) :
    homologyMap (ν.continuationHom (cubicalChainModule_isDGRightModule X G R) ≫
        coefficientPairingCochainMap m' hdeg' hc' hf) i =
      homologyMap (coefficientPairingCochainMap m hdeg hc hf) i := by
  rw [continuationHom_comp_coefficientPairingCochainMap]
  exact (homologyMap_coefficientPairingCochainMap_eq hdeg hc _ _ hk_mem hk hf i).symm

end TauCeti
