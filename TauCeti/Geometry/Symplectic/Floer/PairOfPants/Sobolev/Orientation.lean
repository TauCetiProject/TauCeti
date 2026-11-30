/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Invariance
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Continuation.Path

/-!
# Orientation transport for the pair-of-pants operator along paths of data and maps

Let `u` be a `C¹` map on the pair of pants `S = ℂ ∖ {0, 1}` into a finite-dimensional symplectic
inner product space `(V, ω)`, converging along the three ends to nondegenerate one-periodic orbits
`x_q` of the end Hamiltonians, and let `D_u : W^{1,2}_0(S, V) → L²(S, V)` be the realization
(`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the cylindrical weight) of the
linearized Floer operator of Floer data `(J, K_s, K_t)` on `S` which, far out on every end `q`, are
the end data: a `C¹` family `J_q(t)` of almost complex structures and the pair-of-pants
perturbation of the period-one Hamiltonians `H_q`. When `D_u` is Fredholm it has a determinant line
`det (ker D_u) ⊗ (det (coker D_u))^*`, and orienting the moduli spaces of pairs of pants, hence
counting them with signs, starts from orientations of these lines. They must be compared for
different choices of the data over the core of `S`.

Along a path `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of such data with fixed end data, jointly `C¹` in the
parameter (with `C²` Hamiltonians), the operators depend continuously on `μ`, so orientations of
their determinant lines are transported along the path (`TauCeti.detLineOrientationTransport`).
This file proves, in the namespace `TauCeti.SymplecticForm`, that the transport depends only on
the endpoints of the path
(`detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_congr`): for two such
paths on `[[a, b]]` with the same end data, agreeing at `a` and at `b`, the transports from `a` to
`b` along the two paths agree, once the determinant lines of the equal operators at `a` and at `b`
are identified. In particular transport around a loop of data is trivial
(`detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_eq_map`), so the
determinant lines are orientable over every loop of pair-of-pants data with fixed end data. So
whenever two choices of data over the core are joined by such a path, the orientation of one
determinant line that transport assigns to an orientation of the other does not depend on the path
chosen. This is the pair-of-pants counterpart of the statement for cylinders
(`TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_congr`).

The proof joins the two paths by a homotopy of data relative to the endpoints. At `(σ, μ)` its
almost complex structures run along the path of Cayley coordinates, relative to a structure
compatible with `ω`, from those of the first path at `μ` to those of the second
(`TauCeti.Floer.pathAlmostComplex`), and its Hamiltonians along the segment between them
(`TauCeti.Floer.pathHamiltonian`). Far out on the ends both paths are the end data, hence so is the
homotopy, and along `u` its structures stay compatible with `ω`. So every member of the homotopy is
Fredholm, by the invariance of the Fredholm property under a change of the data over the core
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_data`), and
the members depend continuously on `(σ, μ)`, as a family of data with fixed end data
(`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_pairOfPants_family`).
Orientation transport is invariant under such a homotopy
(`TauCeti.detLineOrientationTransport_eq_of_homotopy_of_eq`).

The moduli spaces of pairs of pants vary the map as well as the data, so orientations must also
be transported along paths of maps. Let `d_i` be families of maps, jointly `C³` in `(μ, z)` and
vanishing far out on the ends, and consider the paths of maps `μ ↦ u + d_i(μ, ·)`, which need not
solve the Floer equation over the core. Transport along paths of data and maps with the same data
and the same maps at the endpoints again depends only on the endpoints
(`detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_map_congr`), and transport
around a loop of data and maps is trivial
(`detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_map_eq_map`). Moving the map
is moving the data
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right`): the operator
along `u + d(μ, ·)` is that along `u` of the data read at the target point moved by `d(μ, z)`, with
`K_t` corrected by `-ω(∂t d(μ, z), ·)`. These moved data are as regular along `u` as the original
data along `u + d(μ, ·)`, because `d` is `C³`, and they are the original data far out on the ends,
where `d` vanishes. So the two paths of operators are paths of operators along
`u` for the moved paths of data, and transport along paths of operators which agree on the
interval of transport agrees (`TauCeti.detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn`).

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_congr`: orientation
  transport of the determinant lines of the pair-of-pants operator along a path of data with fixed
  end data depends only on the data at the endpoints.
* `detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_eq_map`: orientation
  transport around a loop of pair-of-pants data with fixed end data is trivial.
* `detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_map_congr`: orientation
  transport of the determinant lines of the pair-of-pants operator along a path of data and maps
  with fixed end data depends only on the data and the maps at the endpoints.
* `detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_map_eq_map`: orientation
  transport around a loop of pair-of-pants data and maps with fixed end data is trivial.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on orienting the determinant lines of the linearized
  Floer operators through the contractibility of the spaces of data with fixed asymptotics.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory and orientations of the pair-of-pants operator.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The path of data between two families of data `(J_i(μ), K_{s,i}(μ), K_{t,i}(μ))`, read as a
family in the parameter `(σ, μ)`, is `C¹` (with `C²` Hamiltonians) wherever both families are. -/
private theorem contDiffAt_path {J₀ : AlmostComplexStructure V} {ω : SymplecticForm V}
    (h₀ : ω.Compatible J₀) {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {p : ℝ × ℝ} {z : ℝ × ℝ} {y : V}
    (hJ₁ : ContDiffAt ℝ 1
      (fun r : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ r.1 r.2).toLinearMap.toContinuousLinearMap) ((p.2, z), y))
    (hJ₂ : ContDiffAt ℝ 1
      (fun r : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ r.1 r.2).toLinearMap.toContinuousLinearMap) ((p.2, z), y))
    (hKs₁ : ContDiffAt ℝ 2 (uncurry Ks₁) ((p.2, z), y))
    (hKs₂ : ContDiffAt ℝ 2 (uncurry Ks₂) ((p.2, z), y))
    (hKt₁ : ContDiffAt ℝ 2 (uncurry Kt₁) ((p.2, z), y))
    (hKt₂ : ContDiffAt ℝ 2 (uncurry Kt₂) ((p.2, z), y)) :
    ContDiffAt ℝ 1 (fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × V ↦ (pathAlmostComplex h₀ hJt₁ hJt₂
      (r.1.1.1, (r.1.1.2, r.1.2)) r.2).toLinearMap.toContinuousLinearMap) ((p, z), y) ∧
    ContDiffAt ℝ 2 (uncurry fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦
      pathHamiltonian Ks₁ Ks₂ (r.1.1, (r.1.2, r.2))) ((p, z), y) ∧
    ContDiffAt ℝ 2 (uncurry fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦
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

/-- **Orientation transport for the pair-of-pants operator depends only on the endpoints of the
path of data.** Let `H_q` be jointly `C²` period-one Hamiltonians on the three ends of
`S = ℂ ∖ {0, 1}`, on a finite-dimensional symplectic inner product space `(V, ω)`, and `J_q(t)` a
`C¹` family of almost complex structures for each end `q`. Let `u` be a `C¹` map on `S` whose loops
in each end chart converge uniformly to a nondegenerate one-periodic orbit `x_q` of the end-chart
Hamiltonian `H'_q(t, x) = ±H_q(±t, x)`, along which `J_q` is compatible with `ω`, with slice defects
tending uniformly to zero.

Let `μ ↦ (J_{i,μ}, K_{s,i,μ}, K_{t,i,μ})`, `i = 1, 2`, be two paths of Floer data on `S` with
`ω`-tame almost complex structures such that for `μ ∈ [[a, b]]` the data are `C¹` (with `C²`
Hamiltonians) jointly in the parameter, the domain point and the target point along the graph of
`u`, are compatible with `ω` along `u`, and are the end data beyond the height `R_i` of every end,
where `u` solves the Floer equation of the first path. Suppose the two paths have the same data at
`μ = a` and at `μ = b`, and that their operators `D_u` are continuous in `μ` and Fredholm on
`[[a, b]]`, as orientation transport requires; the continuity holds by
`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_pairOfPants_family`. Then
transporting an orientation of the determinant line of `D_u` for the data at `a` to `b` along the
first path, and along the second path, gives the same orientation of the determinant line of `D_u`
for the data at `b`, once the determinant lines of the equal operators of the two paths at `a`
and at `b` are identified by `LinearMap.detLineCongrOfEq`. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_congr
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {R₁ R₂ : ℝ} {u : ℝ × ℝ → V} {a b : ℝ}
    (hJeq₁ : ∀ μ ∈ uIcc a b, ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 →
      J₁ (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hJeq₂ : ∀ μ ∈ uIcc a b, ∀ q (ζ : ℝ × ℝ), R₂ ≤ ζ.1 →
      J₂ (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hK₁ : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks₁ (μ, z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt₁ (μ, z) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK₂ : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₂ ≤ (positiveEndCoord q z).1 →
      Ks₂ (μ, z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt₂ (μ, z) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hJ₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hJ₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Ks₁) ((μ, z), u z))
    (hKt₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Kt₁) ((μ, z), u z))
    (hKs₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Ks₂) ((μ, z), u z))
    (hKt₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Kt₂) ((μ, z), u z))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hc₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J₁ (μ, z) (u z)))
    (hc₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J₂ (μ, z) (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF₁ : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₁ (μ, z) (u z))
        (ω.perturbedFDeriv (fun w ↦ Ks₁ (μ, w)) (fun w ↦ Kt₁ (μ, w)) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hJa : ∀ w, J₁ (a, w) = J₂ (a, w)) (hKsa : ∀ w, Ks₁ (a, w) = Ks₂ (a, w))
    (hKta : ∀ w, Kt₁ (a, w) = Kt₂ (a, w)) (hJb : ∀ w, J₁ (b, w) = J₂ (b, w))
    (hKsb : ∀ w, Ks₁ (b, w) = Ks₂ (b, w)) (hKtb : ∀ w, Kt₁ (b, w) = Kt₂ (b, w))
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) u) (uIcc a b))
    (hFr₁ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) u).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) u) (uIcc a b))
    (hFr₂ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) u).IsFredholm) :
    detLineOrientationTransport a b hT₂ hFr₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb])) ∘
        detLineOrientationTransport a b hT₁ hFr₁ := by
  funext o
  obtain ⟨R, hR₁, hR₂, hR⟩ : ∃ R, R₁ ≤ R ∧ R₂ ≤ R ∧ 0 < R := ⟨max (max R₁ R₂) 1,
    le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _), by positivity⟩
  -- The homotopy is taken in Cayley coordinates relative to a structure compatible with `ω`.
  have h₀ := hc₁ a left_mem_uIcc (2, 0)
    (by norm_num [mem_thricePuncturedSphereReal_iff, Complex.ext_iff])
  -- Every member `p = (σ, μ)` of the homotopy is the end data beyond `R`, and regular along `u`.
  have hdata (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) :=
    pathAlmostComplex_pathHamiltonian_eq_pairOfPants_endData ω h₀ (ι := fun w ↦ (p.2, w)) hJt₁
      hJt₂ (Ks := Ks₁) (Kt := Kt₁) (Ks' := Ks₂) (Kt' := Kt₂) hR₁ hR₂ hR (hJeq₁ p.2 hp)
      (hJeq₂ p.2 hp) (hK₁ p.2 hp) (hK₂ p.2 hp) (hF₁ p.2 hp) p.1
  have hreg (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    contDiffAt_path h₀ hJt₁ hJt₂ (p := p) (hJ₁ p.2 hp z hz) (hJ₂ p.2 hp z hz) (hKs₁ p.2 hp z hz)
      (hKs₂ p.2 hp z hz) (hKt₁ p.2 hp z hz) (hKt₂ p.2 hp z hz)
  refine detLineOrientationTransport_eq_of_homotopy_of_eq (s₀ := 0) (s₁ := 1)
    (H := fun p ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦
        (pathAlmostComplex h₀ hJt₁ hJt₂ (p.1, (p.2, z)) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ pathHamiltonian Ks₁ Ks₂ (p.1, (p.2, z)))
      (fun z ↦ pathHamiltonian Kt₁ Kt₂ (p.1, (p.2, z))) u)
    ?_ ?_ ?_ ?_ ?_ ?_ hT₁ hFr₁ hT₂ hFr₂ _ _ o
  · exact ω.continuousOn_floerConformalSobolevOperator_pairOfPants_family hH hHs
      (fun q ↦ continuous_iff_continuousAt.2 (fun t ↦ (hx q t).continuousAt) |>.continuousOn) hJe
      (s := uIcc (0 : ℝ) 1 ×ˢ uIcc a b)
      (J := fun r ↦ pathAlmostComplex h₀ hJt₁ hJt₂ (r.1.1, (r.1.2, r.2)))
      (Ks := fun r ↦ pathHamiltonian Ks₁ Ks₂ (r.1.1, (r.1.2, r.2)))
      (Kt := fun r ↦ pathHamiltonian Kt₁ Kt₂ (r.1.1, (r.1.2, r.2)))
      (fun p hp ↦ (hdata p hp.2).1) (fun p hp ↦ (hdata p hp.2).2.1)
      (fun p hp z hz ↦ (hreg p hp.2 z hz).1) (fun p hp z hz ↦ (hreg p hp.2 z hz).2.1)
      (fun p hp z hz ↦ (hreg p hp.2 z hz).2.2) hu (fun p hp ↦ (hdata p hp.2).2.2) hux hδ
  -- Each member differs from the data of the first path at `μ` only over the core of `S`.
  · exact fun p hp ↦ (isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_data ω hH hHs hX
      hx hnd hJe hJex (J := fun z ↦ J₁ (p.2, z))
      (J' := fun z ↦ pathAlmostComplex h₀ hJt₁ hJt₂ (p.1, (p.2, z))) (hJeq₁ p.2 hp.2)
      (hdata p hp.2).1 (hK₁ p.2 hp.2) (hdata p hp.2).2.1
      (fun z hz ↦ (hJ₁ p.2 hp.2 z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hreg p hp.2 z hz).1.comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKs₁ p.2 hp.2 z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKt₁ p.2 hp.2 z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hreg p hp.2 z hz).2.1.comp_prodMap_prodMk_right)
      (fun z hz ↦ (hreg p hp.2 z hz).2.2.comp_prodMap_prodMk_right)
      (fun _ y ↦ hJt₁ _ y) (fun _ y ↦ tames_pathAlmostComplex h₀ _ y) (hc₁ p.2 hp.2)
      (fun z hz ↦ compatible_pathAlmostComplex h₀ (hc₁ p.2 hp.2 z hz) (hc₂ p.2 hp.2 z hz)) hu
      (hF₁ p.2 hp.2) hux hδ).1 (hFr₁ p.2 hp.2)
  · exact fun μ ↦ by simp only [pathAlmostComplex_zero, pathHamiltonian_zero]
  · exact fun μ ↦ by simp only [pathAlmostComplex_one, pathHamiltonian_one]
  · exact fun σ _ ↦ by simp only [pathAlmostComplex_of_eq h₀ _ (congrFun (hJa _) _),
      pathHamiltonian_of_eq _ (hKsa _), pathHamiltonian_of_eq _ (hKta _)]
  · exact fun σ _ ↦ by simp only [pathAlmostComplex_of_eq h₀ _ (congrFun (hJb _) _),
      pathHamiltonian_of_eq _ (hKsb _), pathHamiltonian_of_eq _ (hKtb _)]

/-- **Orientation transport around a loop of pair-of-pants data is trivial.** Under the
hypotheses of
`TauCeti.SymplecticForm.detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_congr`
on a single path `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of pair-of-pants data with fixed end data and the
same data at `μ = a` and at `μ = b`, transporting an orientation of the determinant line of `D_u`
from `a` to `b` along the path is the identification of the determinant lines of the equal operators
at `a` and at `b`. So the determinant lines of the pair-of-pants operator are orientable over every
loop of data with fixed end data. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_eq_map
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ} {R₁ : ℝ}
    {u : ℝ × ℝ → V} {a b : ℝ}
    (hJeq : ∀ μ ∈ uIcc a b, ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hK : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks (μ, z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (μ, z) = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hJ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Ks) ((μ, z), u z))
    (hKt : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Kt) ((μ, z), u z))
    (hJt : ∀ p y, ω.Tames (J p y))
    (hc : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J (μ, z) (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (μ, z) (u z))
        (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hJab : ∀ w, J (a, w) = J (b, w)) (hKsab : ∀ w, Ks (a, w) = Ks (b, w))
    (hKtab : ∀ w, Kt (a, w) = Kt (b, w))
    (hT : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) u) (uIcc a b))
    (hFr : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) u).IsFredholm) :
    ∀ o, detLineOrientationTransport a b hT hFr o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hKsab, hKtab])) o := by
  intro o
  have ha : a ∈ uIcc a b := left_mem_uIcc
  -- Compare the path with the constant path at the data at `a`, along which transport is the
  -- identity: its operator at `μ` is that at `a`.
  have hconst (μ : ℝ) :
      ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J (a, (μ, z).2) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a, (μ, z).2)) (fun z ↦ Kt (a, (μ, z).2)) u =
        ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J (a, z) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a, z)) (fun z ↦ Kt (a, z)) u := by
    simp only
  have hg : ContDiff ℝ ⊤ fun p : (ℝ × (ℝ × ℝ)) × V ↦ ((a, p.1.2), p.2) :=
    (contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd
  -- The constant path's data at `(μ, z)` are the data at `(a, z)` composed with the map `g` of
  -- `hg`. The empty ascriptions `(e :)` elaborate each composite `F ∘ g` on its own first; the
  -- result then matches the required map `((μ, z), y) ↦ F ((a, z), y)` because `Function.comp`
  -- unfolds definitionally.
  have key := detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_congr ω hH
    hHs hX hx hnd hJe hJex (J₂ := fun p ↦ J (a, p.2)) (Ks₂ := fun p ↦ Ks (a, p.2))
    (Kt₂ := fun p ↦ Kt (a, p.2)) hJeq (fun _ _ ↦ hJeq a ha) hK (fun _ _ ↦ hK a ha) hJ
    (fun μ _ z hz ↦ ((hJ a ha z hz).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :)) hKs hKt
    (fun μ _ z hz ↦ ((hKs a ha z hz).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :))
    (fun μ _ z hz ↦ ((hKt a ha z hz).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :))
    hJt (fun p ↦ hJt (a, p.2)) hc (fun _ _ ↦ hc a ha) hu hF hux hδ (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun w ↦ (hJab w).symm) (fun w ↦ (hKsab w).symm) (fun w ↦ (hKtab w).symm) hT hFr
    (continuousOn_const.congr fun μ _ ↦ hconst μ) (fun μ _ ↦ by rw [hconst μ]; exact hFr a ha)
  have := congrFun key o
  rw [Function.comp_apply, Function.comp_apply, detLineOrientationTransport_eq_map_of_forall_eq _ _
    fun μ _ ↦ (hconst μ).trans (hconst a).symm] at this
  rw [← (Equiv.symm_apply_eq _).2 this, Module.Ray.map_symm, LinearMap.detLineCongrOfEq_symm]
  simp only [LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq]

/-! ### Paths of data and maps -/

/-- The almost complex structures of a path of data read at the target point moved by a family
`d` of maps: `(μ, z, y) ↦ J (μ, z) (y + d (μ, z))`. -/
private def movedAlmostComplex (J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V)
    (d : ℝ × (ℝ × ℝ) → V) : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V :=
  fun p y ↦ J p (y + d p)

/-- The `ds`-Hamiltonians of a path of data read at the target point moved by a family `d` of
maps. -/
private def movedHamiltonian (K : ℝ × (ℝ × ℝ) → V → ℝ) (d : ℝ × (ℝ × ℝ) → V) :
    ℝ × (ℝ × ℝ) → V → ℝ :=
  fun p y ↦ K p (y + d p)

/-- The `dt`-Hamiltonians of a path of data read at the target point moved by a family `d` of
maps, corrected by the linear function `-ω(∂t d(μ, z), ·)`. -/
private def movedTimeHamiltonian (ω : SymplecticForm V) (K : ℝ × (ℝ × ℝ) → V → ℝ)
    (d : ℝ × (ℝ × ℝ) → V) : ℝ × (ℝ × ℝ) → V → ℝ :=
  fun p y ↦ K p (y + d p) - ω (fderiv ℝ (fun w ↦ d (p.1, w)) p.2 stdComplexLineImag) y

/-- **Moving the maps of a path is moving its data.** Let `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` be a path
of pair-of-pants data and `d` a family of maps, jointly `C³`, with every `d(μ, ·)` vanishing beyond
the height `R₀` of every end. Along `u`, the data read at the target point moved by `d(μ, z)`, with
`K_t` corrected by `-ω(∂t d(μ, z), ·)`, have the operators of the original data along
`u + d(μ, ·)` (`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right`).
They are the original data beyond the height `max R₁ (max R₀ 0 + 1)` of every end, and they are
as regular and as compatible along `u` as the original data along `u + d(μ, ·)`: these are the
hypotheses of `detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_congr` on the
moved path, except the Floer equation on the ends. -/
private theorem pairOfPants_moved (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ} {R₁ : ℝ}
    {u : ℝ × ℝ → V} {d : ℝ × (ℝ × ℝ) → V} {R₀ : ℝ} {I : Set ℝ}
    (hJeq : ∀ μ ∈ I, ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hK : ∀ μ ∈ I, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks (μ, z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (μ, z) = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hd : ∀ μ ∈ I, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 d (μ, z))
    (hd₀ : ∀ μ ∈ I, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₀ ≤ (positiveEndCoord q z).1 →
      d (μ, z) = 0)
    (hJ : ∀ μ ∈ I, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d (μ, z)))
    (hKs : ∀ μ ∈ I, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Ks) ((μ, z), u z + d (μ, z)))
    (hKt : ∀ μ ∈ I, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Kt) ((μ, z), u z + d (μ, z)))
    (hc : ∀ μ ∈ I, ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J (μ, z) (u z + d (μ, z))))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z) :
    (∀ μ ∈ I, ∀ q, ∀ z ∈ thricePuncturedSphereReal,
      max R₁ (max R₀ 0 + 1) ≤ (positiveEndCoord q z).1 →
      movedAlmostComplex J d (μ, z) = J (μ, z) ∧ movedHamiltonian Ks d (μ, z) = Ks (μ, z) ∧
        movedTimeHamiltonian ω Kt d (μ, z) = Kt (μ, z)) ∧
    (∀ μ ∈ I, ∀ q (ζ : ℝ × ℝ), max R₁ (max R₀ 0 + 1) ≤ ζ.1 →
      movedAlmostComplex J d (μ, positiveEndChart q ζ) = Je q ζ.2) ∧
    (∀ μ ∈ I, ∀ q, ∀ z ∈ thricePuncturedSphereReal,
      max R₁ (max R₀ 0 + 1) ≤ (positiveEndCoord q z).1 →
      movedHamiltonian Ks d (μ, z) =
          (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        movedTimeHamiltonian ω Kt d (μ, z) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) ∧
    (∀ μ ∈ I, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦
        (movedAlmostComplex J d p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z)) ∧
    (∀ μ ∈ I, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry (movedHamiltonian Ks d)) ((μ, z), u z)) ∧
    (∀ μ ∈ I, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry (movedTimeHamiltonian ω Kt d)) ((μ, z), u z)) ∧
    (∀ μ ∈ I, ∀ z ∈ thricePuncturedSphereReal,
      ω.Compatible (movedAlmostComplex J d (μ, z) (u z))) ∧
    (∀ μ ∈ I, ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) (fun w ↦ u w + d (μ, w)) =
      ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (movedAlmostComplex J d (μ, z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ movedHamiltonian Ks d (μ, z)) (fun z ↦ movedTimeHamiltonian ω Kt d (μ, z)) u) := by
  set R₁' := max R₁ (max R₀ 0 + 1)
  -- Beyond the height `R₁'` of an end, `d(μ, ·)` vanishes near `z`, with its derivative: there
  -- the moved data are the original data.
  have hdata (μ : ℝ) (hμ : μ ∈ I) (q : Puncture) (z : ℝ × ℝ)
      (hz : z ∈ thricePuncturedSphereReal) (hzR : R₁' ≤ (positiveEndCoord q z).1) :
      movedAlmostComplex J d (μ, z) = J (μ, z) ∧ movedHamiltonian Ks d (μ, z) = Ks (μ, z) ∧
        movedTimeHamiltonian ω Kt d (μ, z) = Kt (μ, z) := by
    have hR : R₀ < (positiveEndCoord q z).1 := by
      linarith [le_max_left R₀ 0, le_max_right R₁ (max R₀ 0 + 1)]
    have hev : (fun w ↦ d (μ, w)) =ᶠ[𝓝 z] 0 := by
      filter_upwards [isOpen_thricePuncturedSphereReal.mem_nhds hz,
        (continuousAt_fst_positiveEndCoord q (ne_endCenter
          (mem_thricePuncturedSphereReal_iff.1 hz) q)).eventually (lt_mem_nhds hR)] with w hw hwR
      exact hd₀ μ hμ q w hw hwR.le
    have hd₁ : fderiv ℝ (fun w ↦ d (μ, w)) z = 0 := by rw [hev.fderiv_eq]; simp
    have hd₂ : d (μ, z) = 0 := hev.eq_of_nhds
    refine ⟨funext fun y ↦ ?_, funext fun y ↦ ?_, funext fun y ↦ ?_⟩ <;>
      simp [movedAlmostComplex, movedHamiltonian, movedTimeHamiltonian, hd₁, hd₂]
  refine ⟨hdata, fun μ hμ q ζ hζ ↦ ?_, fun μ hμ q z hz hzR ↦ ?_, fun μ hμ z hz ↦ ?_,
    fun μ hμ z hz ↦ ?_, fun μ hμ z hz ↦ ?_, fun μ hμ z hz ↦ hc μ hμ z hz, fun μ hμ ↦ ?_⟩
  · have hpos : 0 < ζ.1 := by linarith [le_max_right R₀ 0, le_max_right R₁ (max R₀ 0 + 1)]
    rw [(hdata μ hμ q _ (positiveEndChart_mem_thricePuncturedSphereReal hpos)
      (by rwa [fst_positiveEndCoord_positiveEndChart])).1,
      hJeq μ hμ q ζ ((le_max_left _ _).trans hζ)]
  · rw [(hdata μ hμ q z hz hzR).2.1, (hdata μ hμ q z hz hzR).2.2]
    exact hK μ hμ q z hz ((le_max_left _ _).trans hzR)
  · exact ContDiffAt.comp_prodMk_add (g := fun p : (ℝ × (ℝ × ℝ)) × V ↦
      (J p.1 p.2).toLinearMap.toContinuousLinearMap) (hJ μ hμ z hz)
      ((hd μ hμ z hz).of_le (by norm_num))
  · exact ContDiffAt.comp_prodMk_add (g := uncurry Ks) (hKs μ hμ z hz)
      ((hd μ hμ z hz).of_le (by norm_num))
  · have hdt : ContDiffAt ℝ 2 ((fun p : ℝ × (ℝ × ℝ) ↦
        fderiv ℝ (fun w ↦ d (p.1, w)) p.2 stdComplexLineImag) ∘ Prod.fst) ((μ, z), u z) :=
      (((hd μ hμ z hz).fderiv_slice (m := 2) (by norm_num)).clm_apply contDiffAt_const).comp
        ((μ, z), u z) contDiffAt_fst
    exact (ContDiffAt.comp_prodMk_add (g := uncurry Kt) (hKt μ hμ z hz)
      ((hd μ hμ z hz).of_le (by norm_num))).sub (ω.contDiffAt_apply_comp hdt contDiffAt_snd)
  · -- Along `u + d(μ, ·)` the operator is that of the moved data along `u`.
    have hKtd (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
        ∀ᶠ y in 𝓝 (u z + d (μ, z)), DifferentiableAt ℝ (Kt (μ, z)) y :=
      (((hKt μ hμ z hz).comp (u z + d (μ, z))
        (contDiffAt_const.prodMk contDiffAt_id)).eventually (by simp)).mono
        fun y hy ↦ hy.differentiableAt (by norm_num)
    exact ω.floerConformalSobolevOperator_fun_add_eq_comp_add_right
      isOpen_thricePuncturedSphereReal.measurableSet _ (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z))
      (fun z hz ↦ (hu z hz).differentiableAt one_ne_zero)
      (fun z hz ↦ (((hd μ hμ z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by norm_num))) hKtd

/-- Where the data of a path read at the moved target point are the original data, a map solving
the Floer equation of the original data solves that of the moved data. -/
private theorem isComplexLinearMap_moved {ω : SymplecticForm V}
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ} {R₁ R : ℝ}
    {u : ℝ × ℝ → V} {d : ℝ × (ℝ × ℝ) → V} {I : Set ℝ} (hR : R₁ ≤ R)
    (hdata : ∀ μ ∈ I, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      movedAlmostComplex J d (μ, z) = J (μ, z) ∧ movedHamiltonian Ks d (μ, z) = Ks (μ, z) ∧
        movedTimeHamiltonian ω Kt d (μ, z) = Kt (μ, z))
    (hF : ∀ μ ∈ I, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (μ, z) (u z))
        (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u z : ℝ × ℝ →ₗ[ℝ] V))
    (μ : ℝ) (hμ : μ ∈ I) (q : Puncture) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
    (hzR : R ≤ (positiveEndCoord q z).1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (movedAlmostComplex J d (μ, z) (u z))
      (ω.perturbedFDeriv (fun w ↦ movedHamiltonian Ks d (μ, w))
        (fun w ↦ movedTimeHamiltonian ω Kt d (μ, w)) u z : ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨hJ', hKs', hKt'⟩ := hdata μ hμ q z hz hzR
  have hP : ω.perturbedFDeriv (fun w ↦ movedHamiltonian Ks d (μ, w))
      (fun w ↦ movedTimeHamiltonian ω Kt d (μ, w)) u z =
      ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u z :=
    ContinuousLinearMap.ext fun v ↦ by simp only [perturbedFDeriv_apply, hKs', hKt']
  rw [hJ', hP]
  exact hF μ hμ q z hz (hR.trans hzR)

/-- **Orientation transport for the pair-of-pants operator depends only on the endpoints of the
path of data and maps.** Let `H_q`, `J_q(t)`, `u` and the orbits `x_q` be as in
`detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_congr`, and let
`μ ↦ (J_{i,μ}, K_{s,i,μ}, K_{t,i,μ})`, `i = 1, 2`, be two paths of Floer data on `S = ℂ ∖ {0, 1}`
with `ω`-tame almost complex structures, equal to the end data beyond the height `R_i` of every
end, where `u` solves the Floer equation of the first path. Let `d_i` be two
families of maps, jointly `C³` in `(μ, z)` on `[[a, b]] × S`, with every `d_i(μ, ·)` vanishing
beyond the height `R₀` of every end, and consider the paths of maps `u + d_i(μ, ·)`, which need not
solve the Floer equation over the core. Suppose that along them the data are `C¹` (with `C²`
Hamiltonians) jointly in the parameter, the domain point and the target point, and compatible
with `ω`, that the two paths have the same data and the same maps at `μ = a` and at `μ = b`, and
that the operators `D_{u + d_i(μ, ·)}` of the paths are continuous in `μ` and Fredholm on
`[[a, b]]`. Then transporting an orientation of the determinant line of the operator at `a` to `b`
along the first path, and along the second path, gives the same orientation of the determinant
line of the operator at `b`, once the determinant lines of the equal operators of the two paths
at `a` and at `b` are identified by `LinearMap.detLineCongrOfEq`.

Moving the map is moving the data
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right`): along
`u + d(μ, ·)` the operator is that along `u` of the data read at the target point moved by
`d(μ, z)`, with `K_t` corrected by `-ω(∂t d(μ, z), ·)`. So this is the statement along `u` for
the two moved paths of data. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_map_congr
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {R₁ R₂ : ℝ} {u : ℝ × ℝ → V}
    {d₁ d₂ : ℝ × (ℝ × ℝ) → V} {R₀ a b : ℝ}
    (hJeq₁ : ∀ μ ∈ uIcc a b, ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 →
      J₁ (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hJeq₂ : ∀ μ ∈ uIcc a b, ∀ q (ζ : ℝ × ℝ), R₂ ≤ ζ.1 →
      J₂ (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hK₁ : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks₁ (μ, z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt₁ (μ, z) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK₂ : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₂ ≤ (positiveEndCoord q z).1 →
      Ks₂ (μ, z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt₂ (μ, z) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hd₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 d₁ (μ, z))
    (hd₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 d₂ (μ, z))
    (hd₁₀ : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal,
      R₀ ≤ (positiveEndCoord q z).1 → d₁ (μ, z) = 0)
    (hd₂₀ : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal,
      R₀ ≤ (positiveEndCoord q z).1 → d₂ (μ, z) = 0)
    (hJ₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d₁ (μ, z)))
    (hJ₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d₂ (μ, z)))
    (hKs₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Ks₁) ((μ, z), u z + d₁ (μ, z)))
    (hKt₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Kt₁) ((μ, z), u z + d₁ (μ, z)))
    (hKs₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Ks₂) ((μ, z), u z + d₂ (μ, z)))
    (hKt₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Kt₂) ((μ, z), u z + d₂ (μ, z)))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hc₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ω.Compatible (J₁ (μ, z) (u z + d₁ (μ, z))))
    (hc₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ω.Compatible (J₂ (μ, z) (u z + d₂ (μ, z))))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF₁ : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₁ (μ, z) (u z))
        (ω.perturbedFDeriv (fun w ↦ Ks₁ (μ, w)) (fun w ↦ Kt₁ (μ, w)) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hJa : ∀ w, J₁ (a, w) = J₂ (a, w)) (hKsa : ∀ w, Ks₁ (a, w) = Ks₂ (a, w))
    (hKta : ∀ w, Kt₁ (a, w) = Kt₂ (a, w)) (hda : ∀ w, d₁ (a, w) = d₂ (a, w))
    (hJb : ∀ w, J₁ (b, w) = J₂ (b, w)) (hKsb : ∀ w, Ks₁ (b, w) = Ks₂ (b, w))
    (hKtb : ∀ w, Kt₁ (b, w) = Kt₂ (b, w)) (hdb : ∀ w, d₁ (b, w) = d₂ (b, w))
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) fun w ↦ u w + d₁ (μ, w)) (uIcc a b))
    (hFr₁ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) fun w ↦ u w + d₁ (μ, w)).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) fun w ↦ u w + d₂ (μ, w)) (uIcc a b))
    (hFr₂ : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) fun w ↦ u w + d₂ (μ, w)).IsFredholm) :
    detLineOrientationTransport a b hT₂ hFr₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta, hda])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb, hdb])) ∘
        detLineOrientationTransport a b hT₁ hFr₁ := by
  obtain ⟨hdata₁, hJeq₁', hK₁', hJ₁', hKs₁', hKt₁', hc₁', heq₁⟩ :=
    pairOfPants_moved ω hJeq₁ hK₁ hd₁ hd₁₀ hJ₁ hKs₁ hKt₁ hc₁ hu
  obtain ⟨-, hJeq₂', hK₂', hJ₂', hKs₂', hKt₂', hc₂', heq₂⟩ :=
    pairOfPants_moved ω hJeq₂ hK₂ hd₂ hd₂₀ hJ₂ hKs₂ hKt₂ hc₂ hu
  -- Along `u`, transport along the two moved paths of data agrees.
  have key := detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_congr ω hH hHs
    hX hx hnd hJe hJex hJeq₁' hJeq₂' hK₁' hK₂' hJ₁' hJ₂' hKs₁' hKt₁' hKs₂' hKt₂'
    (fun p y ↦ hJt₁ p _) (fun p y ↦ hJt₂ p _) hc₁' hc₂' hu
    (isComplexLinearMap_moved (le_max_left _ _) hdata₁ hF₁) hux hδ
    (fun w ↦ by unfold movedAlmostComplex; simp only [hJa, hda])
    (fun w ↦ by unfold movedHamiltonian; simp only [hKsa, hda])
    (fun w ↦ by unfold movedTimeHamiltonian; simp only [hKta, hda])
    (fun w ↦ by unfold movedAlmostComplex; simp only [hJb, hdb])
    (fun w ↦ by unfold movedHamiltonian; simp only [hKsb, hdb])
    (fun w ↦ by unfold movedTimeHamiltonian; simp only [hKtb, hdb])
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

/-- **Orientation transport around a loop of pair-of-pants data and maps is trivial.** Under the
hypotheses of `detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_map_congr` on
a single path of data `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` and maps `μ ↦ u + d(μ, ·)`, with the same
data and the same map at `μ = a` and at `μ = b`, transporting an orientation of the determinant
line of the operator at `a` to `b` along the path is the identification of the determinant lines
of the equal operators at `a` and at `b`. So the determinant lines of the pair-of-pants operator
are orientable over every loop of data and maps with fixed end data. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_map_eq_map
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ} {R₁ : ℝ}
    {u : ℝ × ℝ → V} {d : ℝ × (ℝ × ℝ) → V} {R₀ a b : ℝ}
    (hJeq : ∀ μ ∈ uIcc a b, ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hK : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks (μ, z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (μ, z) = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hd : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 d (μ, z))
    (hd₀ : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal,
      R₀ ≤ (positiveEndCoord q z).1 → d (μ, z) = 0)
    (hJ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d (μ, z)))
    (hKs : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Ks) ((μ, z), u z + d (μ, z)))
    (hKt : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Kt) ((μ, z), u z + d (μ, z)))
    (hJt : ∀ p y, ω.Tames (J p y))
    (hc : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ω.Compatible (J (μ, z) (u z + d (μ, z))))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF : ∀ μ ∈ uIcc a b, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (μ, z) (u z))
        (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hJab : ∀ w, J (a, w) = J (b, w)) (hKsab : ∀ w, Ks (a, w) = Ks (b, w))
    (hKtab : ∀ w, Kt (a, w) = Kt (b, w)) (hdab : ∀ w, d (a, w) = d (b, w))
    (hT : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) fun w ↦ u w + d (μ, w)) (uIcc a b))
    (hFr : ∀ μ ∈ uIcc a b, (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) fun w ↦ u w + d (μ, w)).IsFredholm) :
    ∀ o, detLineOrientationTransport a b hT hFr o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hKsab, hKtab, hdab])) o := by
  intro o
  have ha : a ∈ uIcc a b := left_mem_uIcc
  -- Compare the path with the constant path at the data and the map at `a`, along which
  -- transport is the identity. Its data and map at `(μ, z)` are those at `(a, z)` composed with the
  -- maps `g` and `g'`; the empty ascriptions `(e :)` elaborate each composite `F ∘ g` on its own
  -- first, and the result then matches the required map because `Function.comp` unfolds
  -- definitionally.
  have hconst (μ : ℝ) :
      ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J (a, (μ, z).2) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a, (μ, z).2)) (fun z ↦ Kt (a, (μ, z).2)) (fun w ↦ u w + d (a, (μ, w).2)) =
        ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J (a, z) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a, z)) (fun z ↦ Kt (a, z)) fun w ↦ u w + d (a, w) := by
    simp only
  have hg : ContDiff ℝ ⊤ fun p : ℝ × (ℝ × ℝ) ↦ (a, p.2) := contDiff_const.prodMk contDiff_snd
  have hg' : ContDiff ℝ ⊤ fun p : (ℝ × (ℝ × ℝ)) × V ↦ ((a, p.1.2), p.2) :=
    (contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd
  have key := detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_map_congr ω hH
    hHs hX hx hnd hJe hJex (J₂ := fun p ↦ J (a, p.2)) (Ks₂ := fun p ↦ Ks (a, p.2))
    (Kt₂ := fun p ↦ Kt (a, p.2)) (d₂ := fun p ↦ d (a, p.2)) hJeq (fun _ _ ↦ hJeq a ha) hK
    (fun _ _ ↦ hK a ha) hd
    (fun μ _ z hz ↦ ((hd a ha z hz).comp (μ, z) (hg.of_le le_top).contDiffAt :)) hd₀
    (fun _ _ ↦ hd₀ a ha) hJ
    (fun μ _ z hz ↦
      ((hJ a ha z hz).comp ((μ, z), u z + d (a, z)) (hg'.of_le le_top).contDiffAt :)) hKs hKt
    (fun μ _ z hz ↦
      ((hKs a ha z hz).comp ((μ, z), u z + d (a, z)) (hg'.of_le le_top).contDiffAt :))
    (fun μ _ z hz ↦
      ((hKt a ha z hz).comp ((μ, z), u z + d (a, z)) (hg'.of_le le_top).contDiffAt :))
    hJt (fun p ↦ hJt (a, p.2)) hc (fun _ _ ↦ hc a ha) hu hF hux hδ (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun w ↦ (hJab w).symm) (fun w ↦ (hKsab w).symm)
    (fun w ↦ (hKtab w).symm) (fun w ↦ (hdab w).symm) hT hFr
    (continuousOn_const.congr fun μ _ ↦ hconst μ) (fun μ _ ↦ by rw [hconst μ]; exact hFr a ha)
  exact detLineOrientationTransport_eq_map_of_comp_eq_of_forall_eq hT hFr _ _
    (fun μ _ ↦ (hconst μ).trans (hconst a).symm) _ _ key o

end TauCeti.SymplecticForm
