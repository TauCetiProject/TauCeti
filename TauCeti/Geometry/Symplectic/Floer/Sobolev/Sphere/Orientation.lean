/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Sphere
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Continuation.Path

/-!
# Orientation transport for the linearized operator on the sphere along paths of data and maps

Let `u` be a `C³` map of the plane `ℝ × ℝ ≅ ℂ` into a finite-dimensional symplectic inner product
space `(V, ω)`, read as a map of the Riemann sphere minus the point at infinity, and let
`D_u : W^{1,2} → L²` be the realization on the round sphere
(`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the weight
`TauCeti.Floer.sphereWeight`) of the linearized Floer operator of Floer data `(J, K_s, K_t)` which
are a fixed structure `J₀` and the zero perturbation near the point at infinity. When `J` is
compatible with `ω` along `u`, `D_u` is Fredholm
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_sphereWeight_of_eq_base`), so it
has a determinant line `det (ker D_u) ⊗ (det (coker D_u))^*`. Such Floer problems on a closed
domain are those of the comparison between the pair-of-pants product and the quantum product, on
the sphere with three poles (`TauCeti.Floer.cappedComparisonPerturbation`), and orienting their
moduli spaces starts from orientations of these determinant lines, compared for different choices
of the data.

Along a path `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of such data, jointly `C¹` in the parameter along `u`
(with `C²` Hamiltonians), the operators depend continuously on `μ`
(`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_sphereWeight_family`), so
orientations of their determinant lines are transported along the path
(`TauCeti.detLineOrientationTransport`). This file proves, in the namespace
`TauCeti.SymplecticForm`, that the transport depends only on the endpoints of the path
(`detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_congr`): for two such
paths on `[[a, b]]` with the same structure `J₀` at infinity, agreeing at `a` and at `b`, the
transports from `a` to `b` along the two paths agree, once the determinant lines of the equal
operators at `a` and at `b` are identified. In particular transport around a loop of data is
trivial (`detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_eq_map`), so the
determinant lines are orientable over every loop of data on the sphere with a fixed structure at
infinity. These are the sphere counterparts of the statements for cylinders
(`detLineOrientationTransport_floerSobolevOperator_congr`), for the PSS plane
(`detLineOrientationTransport_floerConformalSobolevOperator_pssPlane_congr`) and for the pair of
pants (`detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_congr`).

The proof joins the two paths by a homotopy of data relative to the endpoints. At `(σ, μ)` its
almost complex structures run along the path of Cayley coordinates, relative to a structure
compatible with `ω`, from those of the first path at `μ` to those of the second
(`TauCeti.Floer.pathAlmostComplex`), and its Hamiltonians along the segment between them
(`TauCeti.Floer.pathHamiltonian`), `C³` jointly in `(σ, μ)` along `u` where both paths are
(`TauCeti.Floer.contDiffAt_pathAlmostComplex_comp_prodAssoc`,
`TauCeti.Floer.contDiffAt_pathHamiltonian_comp_prodAssoc`). Near infinity both paths are `J₀` and
the zero perturbation, hence so is the homotopy, and along `u` its structures stay compatible with
`ω`. So every member of the homotopy is Fredholm, the members depend continuously on `(σ, μ)`, and
orientation transport is invariant under such a homotopy
(`TauCeti.detLineOrientationTransport_eq_of_homotopy_of_eq`).

A moduli space of maps of the sphere varies the map as well as the data, so orientations must also
be transported along paths of maps. Let `d_i` be families of maps, jointly `C⁵` in `(μ, z)` and
vanishing near the point at infinity, on `‖w‖ ≥ R₀`, and consider the paths of maps
`μ ↦ u + d_i(μ, ·)`. Transport along paths of data and maps with the same data and the same maps at
the endpoints again depends only on the endpoints
(`detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_fun_add_congr`), and
transport around a loop of data and maps is trivial
(`detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_fun_add_eq_map`). Moving
the map is moving the data
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right`): the operator
along `u + d(μ, ·)` is that along `u` of the data read at the target point moved by `d(μ, z)`, with
`K_t` corrected by `-ω(∂t d(μ, z), ·)`. These moved data are `C³` along `u`, with `C⁴`
Hamiltonians, because `d` is `C⁵`, and they are `J₀` and the zero perturbation beyond the radius
`R₀ + 1`, where `d` vanishes with its derivative. So the two paths of operators are paths of
operators along `u` for the moved paths of data, and transport along paths of operators which agree
on the interval of transport agrees
(`TauCeti.detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn`).

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_congr`: orientation
  transport of the determinant lines of the sphere operator along a path of data with a fixed
  structure at infinity depends only on the data at the endpoints.
* `detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_eq_map`: orientation
  transport around a loop of such data is trivial.
* `detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_fun_add_congr`:
  orientation transport of the determinant lines of the sphere operator along a path of data and
  maps with a fixed structure at infinity depends only on the data and the maps at the endpoints.
* `detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_fun_add_eq_map`:
  orientation transport around a loop of such data and maps is trivial.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on orienting the determinant lines of the linearized
  Floer operators through the contractibility of the spaces of data.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  Floer problems on the sphere comparing the pair-of-pants and quantum products.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Topology

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The operators on the sphere along the homotopy between two paths of data with the same
structure `J₀` and zero perturbation near infinity, `(σ, μ) ↦ D_u` of the data at `σ` on the path
between the data of the two paths at `μ`, are continuous in `(σ, μ)` and Fredholm, for `σ ∈ [0, 1]`
and `μ ∈ [[a, b]]`. -/
private theorem continuousOn_and_isFredholm_path_homotopy (ω : SymplecticForm V)
    {J₀ Jc : AlmostComplexStructure V} (h₀ : ω.Compatible Jc)
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {T₁ T₂ : ℝ} {u : ℝ × ℝ → V} {a b : ℝ}
    (hJ₀₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₁ ≤ ‖z‖ → ∀ y, J₁ (μ, z) y = J₀)
    (hKs₀₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₁ ≤ ‖z‖ → ∀ y, Ks₁ (μ, z) y = 0)
    (hKt₀₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₁ ≤ ‖z‖ → ∀ y, Kt₁ (μ, z) y = 0)
    (hJ₀₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₂ ≤ ‖z‖ → ∀ y, J₂ (μ, z) y = J₀)
    (hKs₀₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₂ ≤ ‖z‖ → ∀ y, Ks₂ (μ, z) y = 0)
    (hKt₀₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₂ ≤ ‖z‖ → ∀ y, Kt₂ (μ, z) y = 0)
    (hJ₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hJ₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Ks₁) ((μ, z), u z))
    (hKt₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Kt₁) ((μ, z), u z))
    (hKs₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Ks₂) ((μ, z), u z))
    (hKt₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Kt₂) ((μ, z), u z))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hc₁ : ∀ μ ∈ uIcc a b, ∀ z, ω.Compatible (J₁ (μ, z) (u z)))
    (hc₂ : ∀ μ ∈ uIcc a b, ∀ z, ω.Compatible (J₂ (μ, z) (u z))) (hu : ContDiff ℝ 3 u) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦
        (pathAlmostComplex h₀ hJt₁ hJt₂ (p.1, (p.2, z)) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ pathHamiltonian Ks₁ Ks₂ (p.1, (p.2, z)))
      (fun z ↦ pathHamiltonian Kt₁ Kt₂ (p.1, (p.2, z))) u) (uIcc 0 1 ×ˢ uIcc a b) ∧
    ∀ p ∈ uIcc 0 1 ×ˢ uIcc a b, (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦
        (pathAlmostComplex h₀ hJt₁ hJt₂ (p.1, (p.2, z)) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ pathHamiltonian Ks₁ Ks₂ (p.1, (p.2, z)))
      (fun z ↦ pathHamiltonian Kt₁ Kt₂ (p.1, (p.2, z))) u).IsFredholm := by
  have hT₁T : T₁ ≤ max T₁ T₂ := le_max_left _ _
  have hT₂T : T₂ ≤ max T₁ T₂ := le_max_right _ _
  -- Beyond `max T₁ T₂` every member `p = (σ, μ)` of the homotopy is `J₀` and the zero
  -- perturbation.
  have hJT (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) (z : ℝ × ℝ) (hz : max T₁ T₂ ≤ ‖z‖) (y : V) :
      pathAlmostComplex h₀ hJt₁ hJt₂ (p.1, (p.2, z)) y = J₀ := by
    rw [pathAlmostComplex_of_eq h₀ p.1 ((hJ₀₁ p.2 hp z (hT₁T.trans hz) y).trans
      (hJ₀₂ p.2 hp z (hT₂T.trans hz) y).symm), hJ₀₁ p.2 hp z (hT₁T.trans hz) y]
  have hKT {K₁ K₂ : ℝ × (ℝ × ℝ) → V → ℝ}
      (h₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₁ ≤ ‖z‖ → ∀ y, K₁ (μ, z) y = 0)
      (h₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₂ ≤ ‖z‖ → ∀ y, K₂ (μ, z) y = 0) (p : ℝ × ℝ)
      (hp : p.2 ∈ uIcc a b) (z : ℝ × ℝ) (hz : max T₁ T₂ ≤ ‖z‖) (y : V) :
      pathHamiltonian K₁ K₂ (p.1, (p.2, z)) y = 0 := by
    rw [pathHamiltonian_of_eq p.1 (funext fun y ↦ (h₁ p.2 hp z (hT₁T.trans hz) y).trans
      (h₂ p.2 hp z (hT₂T.trans hz) y).symm), h₁ p.2 hp z (hT₁T.trans hz) y]
  -- Every member of the homotopy is `C³` (with `C⁴` Hamiltonians) jointly in `(σ, μ)` along `u`.
  have hreg (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) (z : ℝ × ℝ) :=
    And.intro (contDiffAt_pathAlmostComplex_comp_prodAssoc (μ := p.1) h₀ hJt₁ hJt₂
      (hJ₁ p.2 hp z) (hJ₂ p.2 hp z))
      (And.intro (contDiffAt_pathHamiltonian_comp_prodAssoc (μ := p.1) (hKs₁ p.2 hp z)
        (hKs₂ p.2 hp z))
        (contDiffAt_pathHamiltonian_comp_prodAssoc (μ := p.1) (hKt₁ p.2 hp z) (hKt₂ p.2 hp z)))
  refine ⟨ω.continuousOn_floerConformalSobolevOperator_sphereWeight_family
      (s := uIcc (0 : ℝ) 1 ×ˢ uIcc a b)
      (J := fun r ↦ pathAlmostComplex h₀ hJt₁ hJt₂ (r.1.1, (r.1.2, r.2)))
      (Ks := fun r ↦ pathHamiltonian Ks₁ Ks₂ (r.1.1, (r.1.2, r.2)))
      (Kt := fun r ↦ pathHamiltonian Kt₁ Kt₂ (r.1.1, (r.1.2, r.2)))
      (fun p hp ↦ hJT p hp.2) (fun p hp ↦ hKT hKs₀₁ hKs₀₂ p hp.2)
      (fun p hp ↦ hKT hKt₀₁ hKt₀₂ p hp.2) (fun p hp z ↦ (hreg p hp.2 z).1.of_le (by norm_num))
      (fun p hp z ↦ (hreg p hp.2 z).2.1.of_le (by norm_num))
      (fun p hp z ↦ (hreg p hp.2 z).2.2.of_le (by norm_num)) (hu.of_le (by norm_num)),
    fun p hp ↦ ω.isFredholm_floerConformalSobolevOperator_sphereWeight_of_eq_base
      (hJT p hp.2) (hKT hKs₀₁ hKs₀₂ p hp.2) (hKT hKt₀₁ hKt₀₂ p hp.2)
      (fun z ↦ (hreg p hp.2 z).1.comp_prodMap_prodMk_right)
      (fun z ↦ (hreg p hp.2 z).2.1.comp_prodMap_prodMk_right)
      (fun z ↦ (hreg p hp.2 z).2.2.comp_prodMap_prodMk_right) hu
      (fun z ↦ compatible_pathAlmostComplex h₀ (p := (p.1, (p.2, z))) (hc₁ p.2 hp.2 z)
        (hc₂ p.2 hp.2 z))⟩

/-- **Orientation transport for the sphere operator depends only on the endpoints of the path of
data.** Let `u` be a `C³` map of the plane `ℝ × ℝ ≅ ℂ` into a finite-dimensional symplectic inner
product space `(V, ω)`, and let `μ ↦ (J_{i,μ}, K_{s,i,μ}, K_{t,i,μ})`, `i = 1, 2`, be two paths of
Floer data on the plane with `ω`-tame almost complex structures such that for `μ ∈ [[a, b]]` the
data are the fixed structure `J₀` and the zero perturbation on `‖w‖ ≥ T_i`, a neighbourhood of the
point at infinity of the sphere, are `C³` (with `C⁴` Hamiltonians) jointly in the parameter, the
domain point and the target point along the graph of `u`, and are compatible with `ω` along `u`.
Suppose the two paths have the same data at `μ = a` and at `μ = b`, and that their operators `D_u`
from `W^{1,2}` of the sphere to `L²` are continuous in `μ` and Fredholm on `[[a, b]]`, as
orientation transport requires; these hold by
`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_sphereWeight_family` and
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_sphereWeight_of_eq_base`. Then
transporting an orientation of the determinant line of `D_u` for the data at `a` to `b` along the
first path, and along the second path, gives the same orientation of the determinant line of `D_u`
for the data at `b`, once the determinant lines of the equal operators of the two paths at `a`
and at `b` are identified by `LinearMap.detLineCongrOfEq`. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_congr
    (ω : SymplecticForm V) {J₀ : AlmostComplexStructure V}
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {T₁ T₂ : ℝ} {u : ℝ × ℝ → V} {a b : ℝ}
    (hJ₀₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₁ ≤ ‖z‖ → ∀ y, J₁ (μ, z) y = J₀)
    (hKs₀₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₁ ≤ ‖z‖ → ∀ y, Ks₁ (μ, z) y = 0)
    (hKt₀₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₁ ≤ ‖z‖ → ∀ y, Kt₁ (μ, z) y = 0)
    (hJ₀₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₂ ≤ ‖z‖ → ∀ y, J₂ (μ, z) y = J₀)
    (hKs₀₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₂ ≤ ‖z‖ → ∀ y, Ks₂ (μ, z) y = 0)
    (hKt₀₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₂ ≤ ‖z‖ → ∀ y, Kt₂ (μ, z) y = 0)
    (hJ₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hJ₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Ks₁) ((μ, z), u z))
    (hKt₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Kt₁) ((μ, z), u z))
    (hKs₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Ks₂) ((μ, z), u z))
    (hKt₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Kt₂) ((μ, z), u z))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hc₁ : ∀ μ ∈ uIcc a b, ∀ z, ω.Compatible (J₁ (μ, z) (u z)))
    (hc₂ : ∀ μ ∈ uIcc a b, ∀ z, ω.Compatible (J₂ (μ, z) (u z))) (hu : ContDiff ℝ 3 u)
    (hJa : ∀ w, J₁ (a, w) = J₂ (a, w)) (hKsa : ∀ w, Ks₁ (a, w) = Ks₂ (a, w))
    (hKta : ∀ w, Kt₁ (a, w) = Kt₂ (a, w)) (hJb : ∀ w, J₁ (b, w) = J₂ (b, w))
    (hKsb : ∀ w, Ks₁ (b, w) = Ks₂ (b, w)) (hKtb : ∀ w, Kt₁ (b, w) = Kt₂ (b, w))
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) u) (uIcc a b))
    (hFr₁ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) u).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) u) (uIcc a b))
    (hFr₂ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) u).IsFredholm) :
    detLineOrientationTransport a b hT₂ hFr₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb])) ∘
        detLineOrientationTransport a b hT₁ hFr₁ := by
  funext o
  -- The homotopy is taken in Cayley coordinates relative to a structure compatible with `ω`.
  have h₀ := hc₁ a left_mem_uIcc 0
  obtain ⟨hHc, hHF⟩ := continuousOn_and_isFredholm_path_homotopy ω h₀ hJ₀₁ hKs₀₁ hKt₀₁ hJ₀₂
    hKs₀₂ hKt₀₂ hJ₁ hJ₂ hKs₁ hKt₁ hKs₂ hKt₂ hJt₁ hJt₂ hc₁ hc₂ hu
  refine detLineOrientationTransport_eq_of_homotopy_of_eq (s₀ := 0) (s₁ := 1) hHc hHF ?_ ?_ ?_ ?_
    hT₁ hFr₁ hT₂ hFr₂ _ _ o
  · exact fun μ ↦ by simp only [pathAlmostComplex_zero, pathHamiltonian_zero]
  · exact fun μ ↦ by simp only [pathAlmostComplex_one, pathHamiltonian_one]
  · exact fun σ _ ↦ by simp only [pathAlmostComplex_of_eq h₀ _ (congrFun (hJa _) _),
      pathHamiltonian_of_eq _ (hKsa _), pathHamiltonian_of_eq _ (hKta _)]
  · exact fun σ _ ↦ by simp only [pathAlmostComplex_of_eq h₀ _ (congrFun (hJb _) _),
      pathHamiltonian_of_eq _ (hKsb _), pathHamiltonian_of_eq _ (hKtb _)]

/-- **Orientation transport around a loop of data on the sphere is trivial.** Under the hypotheses
of `detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_congr` on a single path
`μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of data on the sphere with a fixed structure at infinity and the
same data at `μ = a` and at `μ = b`, transporting an orientation of the determinant line of `D_u`
from `a` to `b` along the path is the identification of the determinant lines of the equal
operators at `a` and at `b`. So the determinant lines of the sphere operator are
orientable over every loop of data with a fixed structure at infinity. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_eq_map
    (ω : SymplecticForm V) {J₀ : AlmostComplexStructure V}
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ} {T : ℝ}
    {u : ℝ × ℝ → V} {a b : ℝ}
    (hJ₀ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, J (μ, z) y = J₀)
    (hKs₀ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Ks (μ, z) y = 0)
    (hKt₀ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Kt (μ, z) y = 0)
    (hJ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Ks) ((μ, z), u z))
    (hKt : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Kt) ((μ, z), u z))
    (hJt : ∀ p y, ω.Tames (J p y)) (hc : ∀ μ ∈ uIcc a b, ∀ z, ω.Compatible (J (μ, z) (u z)))
    (hu : ContDiff ℝ 3 u) (hJab : ∀ w, J (a, w) = J (b, w)) (hKsab : ∀ w, Ks (a, w) = Ks (b, w))
    (hKtab : ∀ w, Kt (a, w) = Kt (b, w))
    (hT : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) u) (uIcc a b))
    (hFr : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) u).IsFredholm) :
    ∀ o, detLineOrientationTransport a b hT hFr o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hKsab, hKtab])) o := by
  intro o
  have ha : a ∈ uIcc a b := left_mem_uIcc
  -- Compare the path with the constant path at the data at `a`, along which transport is the
  -- identity: its operator at `μ` is that at `a`.
  have hconst (μ : ℝ) :
      ω.floerConformalSobolevOperator univ sphereWeight
          (fun z y ↦ (J (a, (μ, z).2) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a, (μ, z).2)) (fun z ↦ Kt (a, (μ, z).2)) u =
        ω.floerConformalSobolevOperator univ sphereWeight
          (fun z y ↦ (J (a, z) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a, z)) (fun z ↦ Kt (a, z)) u := by
    simp only
  have hg : ContDiff ℝ ⊤ fun p : (ℝ × (ℝ × ℝ)) × V ↦ ((a, p.1.2), p.2) :=
    (contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd
  -- The constant path's data at `(μ, z)` are the data at `(a, z)` composed with the map `g` of
  -- `hg`. The empty ascriptions `(e :)` elaborate each composite `F ∘ g` on its own first; the
  -- result then matches the required map `((μ, z), y) ↦ F ((a, z), y)` because `Function.comp`
  -- unfolds definitionally.
  have key := detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_congr ω
    (J₂ := fun p ↦ J (a, p.2)) (Ks₂ := fun p ↦ Ks (a, p.2)) (Kt₂ := fun p ↦ Kt (a, p.2))
    hJ₀ hKs₀ hKt₀ (fun _ _ ↦ hJ₀ a ha) (fun _ _ ↦ hKs₀ a ha) (fun _ _ ↦ hKt₀ a ha) hJ
    (fun μ _ z ↦ ((hJ a ha z).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :)) hKs hKt
    (fun μ _ z ↦ ((hKs a ha z).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :))
    (fun μ _ z ↦ ((hKt a ha z).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :))
    hJt (fun p ↦ hJt (a, p.2)) hc (fun _ _ ↦ hc a ha) hu (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun w ↦ (hJab w).symm) (fun w ↦ (hKsab w).symm) (fun w ↦ (hKtab w).symm) hT hFr
    (continuousOn_const.congr fun μ _ ↦ hconst μ) (fun μ _ ↦ by rw [hconst μ]; exact hFr a ha)
  exact detLineOrientationTransport_eq_map_of_comp_eq_of_forall_eq hT _ _ _
    (fun μ _ ↦ (hconst μ).trans (hconst a).symm) _ _ key o

/-! ### Paths of data and maps -/

/-- **Moving the maps of a path on the sphere is moving its data.** Let
`μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` be a path of data on the plane which are `J₀` and the zero
perturbation on `‖w‖ ≥ T`, and `d` a family of maps, jointly `C⁵`, with every `d(μ, ·)` vanishing
on `‖w‖ ≥ R₀`. Along `u`, the data read at the target point moved by `d(μ, z)`, with `K_t`
corrected by `-ω(∂t d(μ, z), ·)`, have the operators of the original data along `u + d(μ, ·)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right`). They are `J₀`
and the zero perturbation on `‖w‖ ≥ max T (R₀ + 1)`, and they are as regular along `u` as the
original data along `u + d(μ, ·)`: these are the hypotheses of
`detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_congr` on the moved path.
The remaining one, compatibility of the moved structures along `u`, is compatibility of the
original structures along `u + d(μ, ·)`. -/
private theorem sphere_moved (ω : SymplecticForm V) {J₀ : AlmostComplexStructure V}
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ} {T : ℝ}
    {u : ℝ × ℝ → V} {d : ℝ × (ℝ × ℝ) → V} {R₀ : ℝ} {I : Set ℝ}
    (hJ₀ : ∀ μ ∈ I, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, J (μ, z) y = J₀)
    (hKs₀ : ∀ μ ∈ I, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Ks (μ, z) y = 0)
    (hKt₀ : ∀ μ ∈ I, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Kt (μ, z) y = 0)
    (hd : ∀ μ ∈ I, ∀ z, ContDiffAt ℝ 5 d (μ, z))
    (hd₀ : ∀ μ ∈ I, ∀ z : ℝ × ℝ, R₀ ≤ ‖z‖ → d (μ, z) = 0)
    (hJ : ∀ μ ∈ I, ∀ z, ContDiffAt ℝ 3
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d (μ, z)))
    (hKs : ∀ μ ∈ I, ∀ z, ContDiffAt ℝ 4 (uncurry Ks) ((μ, z), u z + d (μ, z)))
    (hKt : ∀ μ ∈ I, ∀ z, ContDiffAt ℝ 4 (uncurry Kt) ((μ, z), u z + d (μ, z)))
    (hu : ContDiff ℝ 3 u) :
    (∀ μ ∈ I, ∀ z : ℝ × ℝ, max T (R₀ + 1) ≤ ‖z‖ → ∀ y, J (μ, z) (y + d (μ, z)) = J₀) ∧
    (∀ μ ∈ I, ∀ z : ℝ × ℝ, max T (R₀ + 1) ≤ ‖z‖ → ∀ y, Ks (μ, z) (y + d (μ, z)) = 0) ∧
    (∀ μ ∈ I, ∀ z : ℝ × ℝ, max T (R₀ + 1) ≤ ‖z‖ → ∀ y,
      Kt (μ, z) (y + d (μ, z)) - ω (fderiv ℝ (fun w ↦ d (μ, w)) z stdComplexLineImag) y = 0) ∧
    (∀ μ ∈ I, ∀ z, ContDiffAt ℝ 3
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 (p.2 + d p.1)).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z)) ∧
    (∀ μ ∈ I, ∀ z, ContDiffAt ℝ 4 (fun p : (ℝ × (ℝ × ℝ)) × V ↦ Ks p.1 (p.2 + d p.1))
      ((μ, z), u z)) ∧
    (∀ μ ∈ I, ∀ z, ContDiffAt ℝ 4 (fun p : (ℝ × (ℝ × ℝ)) × V ↦
      Kt p.1 (p.2 + d p.1) - ω (fderiv ℝ (fun w ↦ d (p.1.1, w)) p.1.2 stdComplexLineImag) p.2)
        ((μ, z), u z)) ∧
    (∀ μ ∈ I, ω.floerConformalSobolevOperator univ sphereWeight
        (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) (fun w ↦ u w + d (μ, w)) =
      ω.floerConformalSobolevOperator univ sphereWeight
        (fun z y ↦ (J (μ, z) (y + d (μ, z))).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ Ks (μ, z) (y + d (μ, z)))
        (fun z y ↦ Kt (μ, z) (y + d (μ, z)) -
          ω (fderiv ℝ (fun w ↦ d (μ, w)) z stdComplexLineImag) y) u) := by
  -- On `‖z‖ ≥ max T (R₀ + 1)` the map `d(μ, ·)` vanishes near `z`, with its derivative, and the
  -- original data are `J₀` and the zero perturbation.
  have hfar (μ : ℝ) (hμ : μ ∈ I) (z : ℝ × ℝ) (hz : max T (R₀ + 1) ≤ ‖z‖) :
      d (μ, z) = 0 ∧ fderiv ℝ (fun w ↦ d (μ, w)) z = 0 := by
    have hev : (fun w ↦ d (μ, w)) =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show R₀ < ‖z‖ by linarith [le_max_right T (R₀ + 1)])] with w hw using hd₀ μ hμ w hw.le
    exact ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq]; simp⟩
  have hT (z : ℝ × ℝ) (hz : max T (R₀ + 1) ≤ ‖z‖) : T ≤ ‖z‖ := (le_max_left _ _).trans hz
  refine ⟨fun μ hμ z hz y ↦ ?_, fun μ hμ z hz y ↦ ?_, fun μ hμ z hz y ↦ ?_, fun μ hμ z ↦ ?_,
    fun μ hμ z ↦ ?_, fun μ hμ z ↦ ?_, fun μ hμ ↦ ?_⟩
  · simp [(hfar μ hμ z hz).1, hJ₀ μ hμ z (hT z hz)]
  · simp [(hfar μ hμ z hz).1, hKs₀ μ hμ z (hT z hz)]
  · simp [hfar μ hμ z hz, hKt₀ μ hμ z (hT z hz)]
  · exact ContDiffAt.comp_prodMk_add (g := fun p : (ℝ × (ℝ × ℝ)) × V ↦
      (J p.1 p.2).toLinearMap.toContinuousLinearMap) (hJ μ hμ z) ((hd μ hμ z).of_le (by norm_num))
  · exact ContDiffAt.comp_prodMk_add (g := uncurry Ks) (hKs μ hμ z)
      ((hd μ hμ z).of_le (by norm_num))
  · -- The correction `-ω(∂t d(μ, z), y)` is `C⁴` because `d` is `C⁵`.
    exact (ContDiffAt.comp_prodMk_add (g := uncurry Kt) (hKt μ hμ z)
      ((hd μ hμ z).of_le (by norm_num))).sub
      (ω.contDiffAt_apply_clm_apply stdComplexLineImag (u z)
        ((hd μ hμ z).fderiv_slice (m := 4) (by norm_num)))
  · -- Along `u + d(μ, ·)` the operator is that of the moved data along `u`.
    have hKtd (z : ℝ × ℝ) : ∀ᶠ y in 𝓝 (u z + d (μ, z)), DifferentiableAt ℝ (Kt (μ, z)) y :=
      (((hKt μ hμ z).comp (u z + d (μ, z)) (contDiffAt_const.prodMk contDiffAt_id)).eventually
        (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    exact ω.floerConformalSobolevOperator_fun_add_eq_comp_add_right MeasurableSet.univ _
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z))
      (fun z _ ↦ (hu.differentiable (by norm_num)).differentiableAt)
      (fun z _ ↦ (((hd μ hμ z).comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by norm_num))) fun z _ ↦ hKtd z

/-- **Orientation transport for the sphere operator depends only on the endpoints of the path of
data and maps.** Let `u` be a `C³` map of the plane `ℝ × ℝ ≅ ℂ` into a finite-dimensional
symplectic inner product space `(V, ω)`, and let `μ ↦ (J_{i,μ}, K_{s,i,μ}, K_{t,i,μ})`, `i = 1, 2`,
be two paths of Floer data on the plane with `ω`-tame almost complex structures which for
`μ ∈ [[a, b]]` are the fixed structure `J₀` and the zero perturbation on `‖w‖ ≥ T_i`, a
neighbourhood of the point at infinity of the sphere. Let `d_i` be two families of maps, jointly
`C⁵` in `(μ, z)` on `[[a, b]] × ℂ`, with every `d_i(μ, ·)` vanishing on `‖w‖ ≥ R₀`, and consider
the paths of maps `u + d_i(μ, ·)`. Suppose that along them the data are `C³` (with `C⁴`
Hamiltonians) jointly in the parameter, the domain point and the target point, and compatible with
`ω`, that the two paths have the same data and the same maps at `μ = a` and at `μ = b`, and that the
operators `D_{u + d_i(μ, ·)}` from `W^{1,2}` of the sphere to `L²` are continuous in `μ` and
Fredholm on `[[a, b]]`. Then transporting an orientation of the determinant line of the operator at
`a` to `b` along the first path, and along the second path, gives the same orientation of the
determinant line of the operator at `b`, once the determinant lines of the equal operators of the
two paths at `a` and at `b` are identified by `LinearMap.detLineCongrOfEq`.

Moving the map is moving the data
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right`): along
`u + d(μ, ·)` the operator is that along `u` of the data read at the target point moved by
`d(μ, z)`, with `K_t` corrected by `-ω(∂t d(μ, z), ·)`. So this is
`detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_congr` along `u` for the
two moved paths of data. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_fun_add_congr
    (ω : SymplecticForm V) {J₀ : AlmostComplexStructure V}
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {T₁ T₂ : ℝ} {u : ℝ × ℝ → V}
    {d₁ d₂ : ℝ × (ℝ × ℝ) → V} {R₀ a b : ℝ}
    (hJ₀₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₁ ≤ ‖z‖ → ∀ y, J₁ (μ, z) y = J₀)
    (hKs₀₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₁ ≤ ‖z‖ → ∀ y, Ks₁ (μ, z) y = 0)
    (hKt₀₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₁ ≤ ‖z‖ → ∀ y, Kt₁ (μ, z) y = 0)
    (hJ₀₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₂ ≤ ‖z‖ → ∀ y, J₂ (μ, z) y = J₀)
    (hKs₀₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₂ ≤ ‖z‖ → ∀ y, Ks₂ (μ, z) y = 0)
    (hKt₀₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T₂ ≤ ‖z‖ → ∀ y, Kt₂ (μ, z) y = 0)
    (hd₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 5 d₁ (μ, z))
    (hd₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 5 d₂ (μ, z))
    (hd₁₀ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, R₀ ≤ ‖z‖ → d₁ (μ, z) = 0)
    (hd₂₀ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, R₀ ≤ ‖z‖ → d₂ (μ, z) = 0)
    (hJ₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d₁ (μ, z)))
    (hJ₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d₂ (μ, z)))
    (hKs₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Ks₁) ((μ, z), u z + d₁ (μ, z)))
    (hKt₁ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Kt₁) ((μ, z), u z + d₁ (μ, z)))
    (hKs₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Ks₂) ((μ, z), u z + d₂ (μ, z)))
    (hKt₂ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Kt₂) ((μ, z), u z + d₂ (μ, z)))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hc₁ : ∀ μ ∈ uIcc a b, ∀ z, ω.Compatible (J₁ (μ, z) (u z + d₁ (μ, z))))
    (hc₂ : ∀ μ ∈ uIcc a b, ∀ z, ω.Compatible (J₂ (μ, z) (u z + d₂ (μ, z))))
    (hu : ContDiff ℝ 3 u)
    (hJa : ∀ w, J₁ (a, w) = J₂ (a, w)) (hKsa : ∀ w, Ks₁ (a, w) = Ks₂ (a, w))
    (hKta : ∀ w, Kt₁ (a, w) = Kt₂ (a, w)) (hda : ∀ w, d₁ (a, w) = d₂ (a, w))
    (hJb : ∀ w, J₁ (b, w) = J₂ (b, w)) (hKsb : ∀ w, Ks₁ (b, w) = Ks₂ (b, w))
    (hKtb : ∀ w, Kt₁ (b, w) = Kt₂ (b, w)) (hdb : ∀ w, d₁ (b, w) = d₂ (b, w))
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) fun w ↦ u w + d₁ (μ, w)) (uIcc a b))
    (hFr₁ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) fun w ↦ u w + d₁ (μ, w)).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) fun w ↦ u w + d₂ (μ, w)) (uIcc a b))
    (hFr₂ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) fun w ↦ u w + d₂ (μ, w)).IsFredholm) :
    detLineOrientationTransport a b hT₂ hFr₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta, hda])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb, hdb])) ∘
        detLineOrientationTransport a b hT₁ hFr₁ := by
  obtain ⟨hJ₀₁', hKs₀₁', hKt₀₁', hJ₁', hKs₁', hKt₁', heq₁⟩ :=
    sphere_moved ω hJ₀₁ hKs₀₁ hKt₀₁ hd₁ hd₁₀ hJ₁ hKs₁ hKt₁ hu
  obtain ⟨hJ₀₂', hKs₀₂', hKt₀₂', hJ₂', hKs₂', hKt₂', heq₂⟩ :=
    sphere_moved ω hJ₀₂ hKs₀₂ hKt₀₂ hd₂ hd₂₀ hJ₂ hKs₂ hKt₂ hu
  -- Along `u`, transport along the two moved paths of data agrees.
  have key := detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_congr ω
    (J₁ := fun p y ↦ J₁ p (y + d₁ p)) (J₂ := fun p y ↦ J₂ p (y + d₂ p))
    (Ks₁ := fun p y ↦ Ks₁ p (y + d₁ p)) (Ks₂ := fun p y ↦ Ks₂ p (y + d₂ p))
    (Kt₁ := fun p y ↦
      Kt₁ p (y + d₁ p) - ω (fderiv ℝ (fun w ↦ d₁ (p.1, w)) p.2 stdComplexLineImag) y)
    (Kt₂ := fun p y ↦
      Kt₂ p (y + d₂ p) - ω (fderiv ℝ (fun w ↦ d₂ (p.1, w)) p.2 stdComplexLineImag) y)
    hJ₀₁' hKs₀₁' hKt₀₁' hJ₀₂' hKs₀₂' hKt₀₂' hJ₁' hJ₂' hKs₁' hKt₁' hKs₂' hKt₂'
    (fun p y ↦ hJt₁ p _) (fun p y ↦ hJt₂ p _) hc₁ hc₂ hu
    (fun w ↦ by simp only [hJa, hda]) (fun w ↦ by simp only [hKsa, hda])
    (fun w ↦ by simp only [hKta, hda]) (fun w ↦ by simp only [hJb, hdb])
    (fun w ↦ by simp only [hKsb, hdb]) (fun w ↦ by simp only [hKtb, hdb])
    (hT₁.congr fun μ hμ ↦ (heq₁ μ hμ).symm) (fun μ hμ ↦ heq₁ μ hμ ▸ hFr₁ μ hμ)
    (hT₂.congr fun μ hμ ↦ (heq₂ μ hμ).symm) (fun μ hμ ↦ heq₂ μ hμ ▸ hFr₂ μ hμ)
  -- Transport along each path of maps is transport along its moved path of data.
  funext o
  have h₂ := detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn heq₂ hT₂ hFr₂
    (hT₂.congr fun μ hμ ↦ (heq₂ μ hμ).symm) (fun μ hμ ↦ heq₂ μ hμ ▸ hFr₂ μ hμ)
    (Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta, hda])) o)
  have h₁ := congrFun key (Module.Ray.map
    (LinearMap.detLineCongrOfEq (congrArg _ (heq₁ a left_mem_uIcc))) o)
  rw [Function.comp_apply, Function.comp_apply,
    detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn heq₁ hT₁ hFr₁] at h₁
  simp only [LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq] at h₁ h₂
  rw [h₂] at h₁
  apply (Module.Ray.map (LinearMap.detLineCongrOfEq (congrArg _ (heq₂ b right_mem_uIcc)))).injective
  simp only [Function.comp_apply, h₁, LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq]

/-- **Orientation transport around a loop of data and maps on the sphere is trivial.** Under the
hypotheses of `detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_fun_add_congr`
on a single path of data `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` and maps `μ ↦ u + d(μ, ·)`, with the same
data and the same map at `μ = a` and at `μ = b`, transporting an orientation of the determinant
line of the operator at `a` to `b` along the path is the identification of the determinant lines
of the equal operators at `a` and at `b`. So the determinant lines of the sphere operator are
orientable over every loop of data and maps with a fixed structure at infinity. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_fun_add_eq_map
    (ω : SymplecticForm V) {J₀ : AlmostComplexStructure V}
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ} {T : ℝ}
    {u : ℝ × ℝ → V} {d : ℝ × (ℝ × ℝ) → V} {R₀ a b : ℝ}
    (hJ₀ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, J (μ, z) y = J₀)
    (hKs₀ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Ks (μ, z) y = 0)
    (hKt₀ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Kt (μ, z) y = 0)
    (hd : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 5 d (μ, z))
    (hd₀ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, R₀ ≤ ‖z‖ → d (μ, z) = 0)
    (hJ : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 3
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d (μ, z)))
    (hKs : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Ks) ((μ, z), u z + d (μ, z)))
    (hKt : ∀ μ ∈ uIcc a b, ∀ z, ContDiffAt ℝ 4 (uncurry Kt) ((μ, z), u z + d (μ, z)))
    (hJt : ∀ p y, ω.Tames (J p y))
    (hc : ∀ μ ∈ uIcc a b, ∀ z, ω.Compatible (J (μ, z) (u z + d (μ, z))))
    (hu : ContDiff ℝ 3 u) (hJab : ∀ w, J (a, w) = J (b, w)) (hKsab : ∀ w, Ks (a, w) = Ks (b, w))
    (hKtab : ∀ w, Kt (a, w) = Kt (b, w)) (hdab : ∀ w, d (a, w) = d (b, w))
    (hT : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) fun w ↦ u w + d (μ, w)) (uIcc a b))
    (hFr : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) fun w ↦ u w + d (μ, w)).IsFredholm) :
    ∀ o, detLineOrientationTransport a b hT hFr o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hKsab, hKtab, hdab])) o := by
  intro o
  have ha : a ∈ uIcc a b := left_mem_uIcc
  -- Compare the path with the constant path at the data and the map at `a`, along which
  -- transport is the identity: its operator at `μ` is that at `a`.
  have hconst (μ : ℝ) :
      ω.floerConformalSobolevOperator univ sphereWeight
          (fun z y ↦ (J (a, (μ, z).2) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a, (μ, z).2)) (fun z ↦ Kt (a, (μ, z).2)) (fun w ↦ u w + d (a, (μ, w).2)) =
        ω.floerConformalSobolevOperator univ sphereWeight
          (fun z y ↦ (J (a, z) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a, z)) (fun z ↦ Kt (a, z)) fun w ↦ u w + d (a, w) := by
    simp only
  have hg : ContDiff ℝ ⊤ fun p : ℝ × (ℝ × ℝ) ↦ (a, p.2) := contDiff_const.prodMk contDiff_snd
  have hg' : ContDiff ℝ ⊤ fun p : (ℝ × (ℝ × ℝ)) × V ↦ ((a, p.1.2), p.2) :=
    (contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd
  -- The constant path's data and map at `(μ, z)` are those at `(a, z)` composed with the maps `g`
  -- and `g'` of `hg` and `hg'`. The empty ascriptions `(e :)` elaborate each composite `F ∘ g` on
  -- its own first; the result then matches the required map because `Function.comp` unfolds
  -- definitionally.
  have key := detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_fun_add_congr
    ω (J₂ := fun p ↦ J (a, p.2)) (Ks₂ := fun p ↦ Ks (a, p.2)) (Kt₂ := fun p ↦ Kt (a, p.2))
    (d₂ := fun p ↦ d (a, p.2)) hJ₀ hKs₀ hKt₀ (fun _ _ ↦ hJ₀ a ha) (fun _ _ ↦ hKs₀ a ha)
    (fun _ _ ↦ hKt₀ a ha) hd (fun μ _ z ↦ ((hd a ha z).comp (μ, z) (hg.of_le le_top).contDiffAt :))
    hd₀ (fun _ _ ↦ hd₀ a ha) hJ
    (fun μ _ z ↦ ((hJ a ha z).comp ((μ, z), u z + d (a, z)) (hg'.of_le le_top).contDiffAt :))
    hKs hKt
    (fun μ _ z ↦ ((hKs a ha z).comp ((μ, z), u z + d (a, z)) (hg'.of_le le_top).contDiffAt :))
    (fun μ _ z ↦ ((hKt a ha z).comp ((μ, z), u z + d (a, z)) (hg'.of_le le_top).contDiffAt :))
    hJt (fun p ↦ hJt (a, p.2)) hc (fun _ _ ↦ hc a ha) hu (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun w ↦ (hJab w).symm) (fun w ↦ (hKsab w).symm)
    (fun w ↦ (hKtab w).symm) (fun w ↦ (hdab w).symm) hT hFr
    (continuousOn_const.congr fun μ _ ↦ hconst μ) (fun μ _ ↦ by rw [hconst μ]; exact hFr a ha)
  exact detLineOrientationTransport_eq_map_of_comp_eq_of_forall_eq hT hFr _ _
    (fun μ _ ↦ (hconst μ).trans (hconst a).symm) _ _ key o

end TauCeti.SymplecticForm
