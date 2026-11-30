/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Orientation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Invariance
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Continuation.Path

/-!
# Orientation transport for the pair-of-pants operator along paths of data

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

Pair-of-pants data are the data of the input-exchange family whose output end is recentred at
`c = 0`, so both results are the case `c = 0` of the statements for a recentred output end
(`detLineOrientationTransport_floerConformalSobolevOperator_recentered_congr`,
`detLineOrientationTransport_floerConformalSobolevOperator_recentered_eq_map`).
Their proof joins the two paths by a homotopy of data relative to the endpoints, along the path of
Cayley coordinates (`TauCeti.Floer.pathAlmostComplex`) and the segment of Hamiltonians
(`TauCeti.Floer.pathHamiltonian`); orientation transport is invariant under such a homotopy
(`TauCeti.detLineOrientationTransport_eq_of_homotopy_of_eq`).

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_congr`: orientation
  transport of the determinant lines of the pair-of-pants operator along a path of data with fixed
  end data depends only on the data at the endpoints.
* `detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_eq_map`: orientation
  transport around a loop of pair-of-pants data with fixed end data is trivial.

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

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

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
  -- The end data are recentred at `c = 0`, read beyond positive heights, where the output end lies
  -- in `S`.
  have hmem {R : ℝ} {z : ℝ × ℝ} (hz : max R 1 ≤ (positiveEndCoord inf z).1) :
      z ∈ thricePuncturedSphereReal := by
    have hz₀ := one_pos.trans_le ((le_max_right _ _).trans hz)
    rw [← positiveEndChart_positiveEndCoord_of_pos hz₀]
    exact positiveEndChart_mem_thricePuncturedSphereReal hz₀
  have hR {R w : ℝ} (hw : max R 1 ≤ w) : R ≤ w := (le_max_left _ _).trans hw
  exact detLineOrientationTransport_floerConformalSobolevOperator_recentered_congr ω hH hHs
    (c := 0) le_rfl zero_le_one hX hx hnd hJe hJex (R₁ := max R₁ 1) (R₂ := max R₂ 1)
    (hJeq₁ := fun μ hμ q _ ζ hζ ↦ hJeq₁ μ hμ q ζ (hR hζ))
    (hJeq_inf₁ := fun μ hμ ζ hζ ↦ by
      simpa only [Prod.mk_zero_zero, add_zero] using hJeq₁ μ hμ inf ζ (hR hζ))
    (hK₁ := fun μ hμ q _ z hz hzR ↦ hK₁ μ hμ q z hz (hR hzR))
    (hK_inf₁ := fun μ hμ z hzR ↦ by
      simpa only [Prod.mk_zero_zero, add_zero] using hK₁ μ hμ inf z (hmem hzR) (hR hzR))
    (hJeq₂ := fun μ hμ q _ ζ hζ ↦ hJeq₂ μ hμ q ζ (hR hζ))
    (hJeq_inf₂ := fun μ hμ ζ hζ ↦ by
      simpa only [Prod.mk_zero_zero, add_zero] using hJeq₂ μ hμ inf ζ (hR hζ))
    (hK₂ := fun μ hμ q _ z hz hzR ↦ hK₂ μ hμ q z hz (hR hzR))
    (hK_inf₂ := fun μ hμ z hzR ↦ by
      simpa only [Prod.mk_zero_zero, add_zero] using hK₂ μ hμ inf z (hmem hzR) (hR hzR))
    (hF₁ := fun μ hμ q _ z hz hzR ↦ hF₁ μ hμ q z hz (hR hzR))
    (hF_inf₁ := fun μ hμ z hzR ↦ by
      simpa only [Prod.mk_zero_zero, add_zero] using hF₁ μ hμ inf z (hmem hzR) (hR hzR))
    (hux := fun q _ ↦ hux q) (hux_inf := by simpa only [Prod.mk_zero_zero, add_zero] using hux inf)
    (hδ := fun q _ ↦ hδ q)
    (hδ_inf := by simpa only [Prod.mk_zero_zero, add_zero, Function.comp_def] using hδ inf)
    hJ₁ hKs₁ hKt₁ hJ₂ hKs₂ hKt₂ hJt₁ hJt₂ hc₁ hc₂ hu hJa hKsa hKta hJb hKsb hKtb hT₁ hFr₁ hT₂ hFr₂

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
  -- The end data are recentred at `c = 0`, read beyond positive heights, where the output end lies
  -- in `S`.
  have hmem {R : ℝ} {z : ℝ × ℝ} (hz : max R 1 ≤ (positiveEndCoord inf z).1) :
      z ∈ thricePuncturedSphereReal := by
    have hz₀ := one_pos.trans_le ((le_max_right _ _).trans hz)
    rw [← positiveEndChart_positiveEndCoord_of_pos hz₀]
    exact positiveEndChart_mem_thricePuncturedSphereReal hz₀
  have hR {R w : ℝ} (hw : max R 1 ≤ w) : R ≤ w := (le_max_left _ _).trans hw
  exact detLineOrientationTransport_floerConformalSobolevOperator_recentered_eq_map ω hH hHs
    (c := 0) le_rfl zero_le_one hX hx hnd hJe hJex (R₁ := max R₁ 1)
    (hJeq := fun μ hμ q _ ζ hζ ↦ hJeq μ hμ q ζ (hR hζ))
    (hJeq_inf := fun μ hμ ζ hζ ↦ by
      simpa only [Prod.mk_zero_zero, add_zero] using hJeq μ hμ inf ζ (hR hζ))
    (hK := fun μ hμ q _ z hz hzR ↦ hK μ hμ q z hz (hR hzR))
    (hK_inf := fun μ hμ z hzR ↦ by
      simpa only [Prod.mk_zero_zero, add_zero] using hK μ hμ inf z (hmem hzR) (hR hzR))
    (hF := fun μ hμ q _ z hz hzR ↦ hF μ hμ q z hz (hR hzR))
    (hF_inf := fun μ hμ z hzR ↦ by
      simpa only [Prod.mk_zero_zero, add_zero] using hF μ hμ inf z (hmem hzR) (hR hzR))
    (hux := fun q _ ↦ hux q) (hux_inf := by simpa only [Prod.mk_zero_zero, add_zero] using hux inf)
    (hδ := fun q _ ↦ hδ q)
    (hδ_inf := by simpa only [Prod.mk_zero_zero, add_zero, Function.comp_def] using hδ inf)
    hJ hKs hKt hJt hc hu hJab hKsab hKtab hT hFr

end TauCeti.SymplecticForm
