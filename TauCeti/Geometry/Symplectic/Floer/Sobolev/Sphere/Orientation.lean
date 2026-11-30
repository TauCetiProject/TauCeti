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
# Orientation transport for the linearized operator on the sphere along paths of data

Let `u` be a `C³` map of the plane `ℝ × ℝ ≅ ℂ`, the Riemann sphere minus its point at infinity,
into a finite-dimensional symplectic inner product space `(V, ω)`, and let
`D_u : W^{1,2} → L²` be the realization on the Sobolev space of the round metric of the sphere
(`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the weight
`TauCeti.Floer.sphereWeight`) of the linearized Floer operator of Floer data `(J, K_s, K_t)` which
are a fixed structure `J₀` and the zero perturbation on `‖w‖ ≥ T`, a neighbourhood of the point at
infinity. When `J` is compatible with `ω` along `u`, `D_u` is Fredholm
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_sphereWeight_of_eq_base`), so it
has a determinant line `det (ker D_u) ⊗ (det (coker D_u))^*`. These are the operators of the closed
three-pole spheres comparing the pair-of-pants product with the quantum product. Orienting their
moduli spaces starts from orientations of these lines, and the orientations must be compared for
different choices of the data over the sphere.

Along a path `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of such data with the same structure `J₀` at infinity,
jointly `C³` in the parameter along `u` (with `C⁴` Hamiltonians), the operators depend continuously
on `μ` (`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_sphereWeight_family`),
so orientations of their determinant lines are transported along the path
(`TauCeti.detLineOrientationTransport`). This file proves, in the namespace
`TauCeti.SymplecticForm`, that the transport depends only on the endpoints of the path
(`detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_congr`): for two such
paths on `[[a, b]]`, agreeing at `a` and at `b`, the transports from `a` to `b` along the two paths
agree, once the determinant lines of the equal operators at `a` and at `b` are identified. In
particular transport around a loop of data is trivial
(`detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_eq_map`), so the
determinant lines are orientable over every loop of data on the sphere with a fixed structure at
infinity. These are the sphere counterparts of the statements for cylinders
(`TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_congr`), PSS planes and
pairs of pants.

The proof joins the two paths by a homotopy of data relative to the endpoints. At `(σ, μ)` its
almost complex structures run along the path of Cayley coordinates, relative to `J₀`, from those of
the first path at `μ` to those of the second (`TauCeti.Floer.pathAlmostComplex`), and its
Hamiltonians along the segment between them (`TauCeti.Floer.pathHamiltonian`). On `‖w‖ ≥ T` both
paths are `J₀` and the zero perturbation, hence so is the homotopy, and along `u` its structures
stay compatible with `ω`. So every member of the homotopy is Fredholm, and the members depend
continuously on `(σ, μ)`. Orientation transport is invariant under such a homotopy
(`TauCeti.detLineOrientationTransport_eq_of_homotopy_of_eq`).

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_congr`: orientation
  transport of the determinant lines of the operator on the sphere along a path of data with a
  fixed structure at infinity depends only on the data at the endpoints.
* `detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_eq_map`: orientation
  transport around a loop of such data is trivial.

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

open Set Function

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {J₀ : AlmostComplexStructure V} {u : ℝ × ℝ → V}

/-- The path of data between two paths of data `(J_i(μ), K_{s,i}(μ), K_{t,i}(μ))`, `i = 1, 2`, read
as a family in the parameter `(σ, μ)`, is `Cⁿ` (with `Cᵐ` Hamiltonians) wherever both paths are. -/
private theorem contDiffAt_pathAlmostComplex_pathHamiltonian_homotopy {n m : ℕ∞}
    {ω : SymplecticForm V} (h₀ : ω.Compatible J₀)
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} (hJt₁ : ∀ p y, ω.Tames (J₁ p y))
    (hJt₂ : ∀ p y, ω.Tames (J₂ p y)) {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {p z : ℝ × ℝ} {y : V}
    (hJ₁ : ContDiffAt ℝ n
      (fun r : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ r.1 r.2).toLinearMap.toContinuousLinearMap) ((p.2, z), y))
    (hJ₂ : ContDiffAt ℝ n
      (fun r : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ r.1 r.2).toLinearMap.toContinuousLinearMap) ((p.2, z), y))
    (hKs₁ : ContDiffAt ℝ m (uncurry Ks₁) ((p.2, z), y))
    (hKs₂ : ContDiffAt ℝ m (uncurry Ks₂) ((p.2, z), y))
    (hKt₁ : ContDiffAt ℝ m (uncurry Kt₁) ((p.2, z), y))
    (hKt₂ : ContDiffAt ℝ m (uncurry Kt₂) ((p.2, z), y)) :
    ContDiffAt ℝ n (fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × V ↦ (pathAlmostComplex h₀ hJt₁ hJt₂
      (r.1.1.1, (r.1.1.2, r.1.2)) r.2).toLinearMap.toContinuousLinearMap) ((p, z), y) ∧
    ContDiffAt ℝ m (uncurry fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦
      pathHamiltonian Ks₁ Ks₂ (r.1.1, (r.1.2, r.2))) ((p, z), y) ∧
    ContDiffAt ℝ m (uncurry fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦
      pathHamiltonian Kt₁ Kt₂ (r.1.1, (r.1.2, r.2))) ((p, z), y) := by
  -- Each is the corresponding path, a function of `((σ, (μ, z)), y)`, after reassociation. The
  -- empty ascriptions `(e :)` elaborate each composite `F ∘ g`, with `g` the map of `hg`, on its
  -- own first; the result then matches the stated reassociated map because `Function.comp`
  -- unfolds definitionally.
  have hg : ContDiffAt ℝ ⊤ (fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × V ↦
      ((r.1.1.1, (r.1.1.2, r.1.2)), r.2)) ((p, z), y) :=
    ((contDiff_fst.fst.fst.prodMk (contDiff_fst.fst.snd.prodMk contDiff_fst.snd)).prodMk
      contDiff_snd).contDiffAt
  exact ⟨((contDiffAt_pathAlmostComplex h₀ hJt₁ hJt₂ (p := (p.1, (p.2, z))) hJ₁ hJ₂).comp
      ((p, z), y) (hg.of_le le_top) :),
    ((contDiffAt_pathHamiltonian (p := (p.1, (p.2, z))) hKs₁ hKs₂).comp ((p, z), y)
      (hg.of_le le_top) :),
    ((contDiffAt_pathHamiltonian (p := (p.1, (p.2, z))) hKt₁ hKt₂).comp ((p, z), y)
      (hg.of_le le_top) :)⟩

/-- The operators on the sphere along the homotopy of data between two paths of data with the
structure `J₀` and the zero perturbation on `‖w‖ ≥ T` are continuous in `(σ, μ)`, and Fredholm,
over the parameter rectangle `[[0, 1]] ×ˢ [[a, b]]`. -/
private theorem continuousOn_and_isFredholm_sphereWeight_homotopy (ω : SymplecticForm V)
    (h₀ : ω.Compatible J₀) {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {T a b : ℝ}
    (hJ₀₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, J₁ (μ, z) y = J₀)
    (hKs₀₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Ks₁ (μ, z) y = 0)
    (hKt₀₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Kt₁ (μ, z) y = 0)
    (hJ₀₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, J₂ (μ, z) y = J₀)
    (hKs₀₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Ks₂ (μ, z) y = 0)
    (hKt₀₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Kt₂ (μ, z) y = 0)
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
  -- On `‖w‖ ≥ T` both paths are `J₀` and the zero perturbation, hence so is every member of the
  -- homotopy.
  have hJμ (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) (z : ℝ × ℝ) (hz : T ≤ ‖z‖) (y : V) :
      pathAlmostComplex h₀ hJt₁ hJt₂ (p.1, (p.2, z)) y = J₀ := by
    rw [pathAlmostComplex_of_eq h₀ p.1 ((hJ₀₁ p.2 hp z hz y).trans (hJ₀₂ p.2 hp z hz y).symm),
      hJ₀₁ p.2 hp z hz y]
  have hKμ {K₁ K₂ : ℝ × (ℝ × ℝ) → V → ℝ}
      (h₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, K₁ (μ, z) y = 0)
      (h₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, K₂ (μ, z) y = 0) (p : ℝ × ℝ)
      (hp : p.2 ∈ uIcc a b) (z : ℝ × ℝ) (hz : T ≤ ‖z‖) (y : V) :
      pathHamiltonian K₁ K₂ (p.1, (p.2, z)) y = 0 := by
    rw [pathHamiltonian_of_eq p.1
      (funext fun y ↦ (h₁ p.2 hp z hz y).trans (h₂ p.2 hp z hz y).symm), h₁ p.2 hp z hz y]
  -- The homotopy is `C³` (with `C⁴` Hamiltonians) jointly in `(σ, μ)` and along `u`.
  have hH (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) (z : ℝ × ℝ) :=
    contDiffAt_pathAlmostComplex_pathHamiltonian_homotopy h₀ hJt₁ hJt₂ (hJ₁ p.2 hp z)
      (hJ₂ p.2 hp z) (hKs₁ p.2 hp z) (hKs₂ p.2 hp z) (hKt₁ p.2 hp z) (hKt₂ p.2 hp z)
  refine ⟨continuousOn_floerConformalSobolevOperator_sphereWeight_family ω (T := T)
      (s := uIcc 0 1 ×ˢ uIcc a b)
      (J := fun r ↦ pathAlmostComplex h₀ hJt₁ hJt₂ (r.1.1, (r.1.2, r.2)))
      (Ks := fun r ↦ pathHamiltonian Ks₁ Ks₂ (r.1.1, (r.1.2, r.2)))
      (Kt := fun r ↦ pathHamiltonian Kt₁ Kt₂ (r.1.1, (r.1.2, r.2)))
      (fun p hp ↦ hJμ p hp.2) (fun p hp ↦ hKμ hKs₀₁ hKs₀₂ p hp.2)
      (fun p hp ↦ hKμ hKt₀₁ hKt₀₂ p hp.2) (fun p hp z ↦ (hH p hp.2 z).1.of_le (by norm_num))
      (fun p hp z ↦ (hH p hp.2 z).2.1.of_le (by norm_num))
      (fun p hp z ↦ (hH p hp.2 z).2.2.of_le (by norm_num)) (hu.of_le (by norm_num)),
    fun p hp ↦ ?_⟩
  -- Along `u` every member of the homotopy is compatible with `ω`.
  exact ω.isFredholm_floerConformalSobolevOperator_sphereWeight_of_eq_base (hJμ p hp.2)
    (hKμ hKs₀₁ hKs₀₂ p hp.2) (hKμ hKt₀₁ hKt₀₂ p hp.2)
    (fun z ↦ (hH p hp.2 z).1.comp_prodMap_prodMk_right)
    (fun z ↦ (hH p hp.2 z).2.1.comp_prodMap_prodMk_right)
    (fun z ↦ (hH p hp.2 z).2.2.comp_prodMap_prodMk_right) hu
    fun z ↦ compatible_pathAlmostComplex h₀ (p := (p.1, (p.2, z))) (hc₁ p.2 hp.2 z) (hc₂ p.2 hp.2 z)

/-- **Orientation transport on the sphere depends only on the endpoints of the path of data.** Let
`u` be a `C³` map of the plane `ℝ × ℝ ≅ ℂ` into a finite-dimensional symplectic inner product
space `(V, ω)`. Let `μ ↦ (J_{i,μ}, K_{s,i,μ}, K_{t,i,μ})`, `i = 1, 2`, be two paths of Floer data
on the plane with `ω`-tame almost complex structures such that for `μ ∈ [[a, b]]` the data are the
fixed structure `J₀` and the zero perturbation on `‖w‖ ≥ T`, a neighbourhood of the point at
infinity of the sphere, are `C³` (with `C⁴` Hamiltonians) jointly in the parameter, the domain
point and the target point along the graph of `u`, and are compatible with `ω` along `u`. Suppose
the two paths have the same data at `μ = a` and at `μ = b`, and that their operators `D_u` from
`W^{1,2}` of the sphere to `L²` are continuous in `μ` and Fredholm on `[[a, b]]`, as orientation
transport requires; these hold by
`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_sphereWeight_family` and
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_sphereWeight_of_eq_base`. Then
transporting an orientation of the determinant line of `D_u` for the data at `a` to `b` along the
first path, and along the second path, gives the same orientation of the determinant line of `D_u`
for the data at `b`, once the determinant lines of the equal operators of the two paths at `a` and
at `b` are identified by `LinearMap.detLineCongrOfEq`. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_congr
    (ω : SymplecticForm V) {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {T a b : ℝ}
    (hJ₀₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, J₁ (μ, z) y = J₀)
    (hKs₀₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Ks₁ (μ, z) y = 0)
    (hKt₀₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Kt₁ (μ, z) y = 0)
    (hJ₀₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, J₂ (μ, z) y = J₀)
    (hKs₀₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Ks₂ (μ, z) y = 0)
    (hKt₀₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, T ≤ ‖z‖ → ∀ y, Kt₂ (μ, z) y = 0)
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
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks₁ (μ, z))
      (fun z ↦ Kt₁ (μ, z)) u) (uIcc a b))
    (hFr₁ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks₁ (μ, z))
      (fun z ↦ Kt₁ (μ, z)) u).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks₂ (μ, z))
      (fun z ↦ Kt₂ (μ, z)) u) (uIcc a b))
    (hFr₂ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks₂ (μ, z))
      (fun z ↦ Kt₂ (μ, z)) u).IsFredholm) :
    detLineOrientationTransport a b hT₂ hFr₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb])) ∘
        detLineOrientationTransport a b hT₁ hFr₁ := by
  funext o
  -- The structure `J₀` at infinity is compatible with `ω`: it is `J₁(a, w)` at a far point `w`,
  -- along `u`. The homotopy is taken in Cayley coordinates relative to it.
  have hfar : T ≤ ‖((T, 0) : ℝ × ℝ)‖ := by simp [le_abs_self]
  have h₀ : ω.Compatible J₀ := by
    simpa [hJ₀₁ a left_mem_uIcc _ hfar] using hc₁ a left_mem_uIcc (T, 0)
  -- The homotopy from the first path (`σ = 0`) to the second (`σ = 1`): at `(σ, μ)`, the path of
  -- data between the two paths at `μ`, taken at `σ`.
  obtain ⟨hHc, hHF⟩ := continuousOn_and_isFredholm_sphereWeight_homotopy ω h₀ hJ₀₁ hKs₀₁ hKt₀₁
    hJ₀₂ hKs₀₂ hKt₀₂ hJ₁ hJ₂ hKs₁ hKt₁ hKs₂ hKt₂ hJt₁ hJt₂ hc₁ hc₂ hu
  refine detLineOrientationTransport_eq_of_homotopy_of_eq (s₀ := 0) (s₁ := 1) hHc hHF ?_ ?_ ?_ ?_
    hT₁ hFr₁ hT₂ hFr₂ _ _ o
  · exact fun μ ↦ by simp only [pathAlmostComplex_zero, pathHamiltonian_zero]
  · exact fun μ ↦ by simp only [pathAlmostComplex_one, pathHamiltonian_one]
  · exact fun σ _ ↦ by simp only [pathAlmostComplex_of_eq h₀ _ (congrFun (hJa _) _),
      pathHamiltonian_of_eq _ (hKsa _), pathHamiltonian_of_eq _ (hKta _)]
  · exact fun σ _ ↦ by simp only [pathAlmostComplex_of_eq h₀ _ (congrFun (hJb _) _),
      pathHamiltonian_of_eq _ (hKsb _), pathHamiltonian_of_eq _ (hKtb _)]

/-- **Orientation transport on the sphere around a loop of data is trivial.** Under the hypotheses
of `detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_congr` on a single
path `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of data with the structure `J₀` and the zero perturbation near
infinity and the same data at `μ = a` and at `μ = b`, transporting an orientation of the
determinant line of `D_u` from `a` to `b` along the path is the identification of the determinant
lines of the equal operators at `a` and at `b`. So the determinant lines of the operator on the
sphere are orientable over every loop of data with a fixed structure at infinity. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_sphereWeight_eq_map
    (ω : SymplecticForm V) {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ} {T a b : ℝ}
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
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (μ, z))
      (fun z ↦ Kt (μ, z)) u) (uIcc a b))
    (hFr : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator univ sphereWeight
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (μ, z))
      (fun z ↦ Kt (μ, z)) u).IsFredholm) :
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
    (J₂ := fun p ↦ J (a, p.2)) (Ks₂ := fun p ↦ Ks (a, p.2)) (Kt₂ := fun p ↦ Kt (a, p.2)) hJ₀ hKs₀
    hKt₀ (fun _ _ ↦ hJ₀ a ha) (fun _ _ ↦ hKs₀ a ha) (fun _ _ ↦ hKt₀ a ha) hJ
    (fun μ _ z ↦ ((hJ a ha z).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :)) hKs hKt
    (fun μ _ z ↦ ((hKs a ha z).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :))
    (fun μ _ z ↦ ((hKt a ha z).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :))
    hJt (fun p ↦ hJt (a, p.2)) hc (fun _ _ ↦ hc a ha) hu (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun w ↦ (hJab w).symm) (fun w ↦ (hKsab w).symm) (fun w ↦ (hKtab w).symm) hT hFr
    (continuousOn_const.congr fun μ _ ↦ hconst μ) (fun μ _ ↦ by rw [hconst μ]; exact hFr a ha)
  exact detLineOrientationTransport_eq_map_of_comp_eq_of_forall_eq hT _ _ _
    (fun μ _ ↦ (hconst μ).trans (hconst a).symm) _ _ key o

end TauCeti.SymplecticForm
