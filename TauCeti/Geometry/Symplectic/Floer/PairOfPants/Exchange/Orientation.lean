/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Invariance
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Orientation transport for the operator with a recentred output end along paths of data

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on the pair of pants
`S = ℂ ∖ {0, 1}`: each member is the pair-of-pants datum far out on the two input ends, and on the
output end it is the pair-of-pants datum translated by `c`, in the end chart `c + φ'_∞` recentred
at `c`. Let `u` be a `C¹` map on `S` into a finite-dimensional symplectic inner product space
`(V, ω)`, converging along these end charts to nondegenerate one-periodic orbits `x_q`, and let
`D_u : W^{1,2}_0(S, V) → L²(S, V)` be the realization
(`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the cylindrical weight) of the
linearized Floer operator of Floer data `(J, K_s, K_t)` on `S` which are, far out on the ends, such
end data. When `D_u` is Fredholm it has a determinant line, and orienting the moduli spaces of the
input-exchange family, hence counting them with signs, starts from orientations of these lines.
They must be compared for different choices of the data over the core of `S`.

Along a path `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of such data with fixed end data, jointly `C¹` in the
parameter (with `C²` Hamiltonians), the operators depend continuously on `μ`
(`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_recentered_family`), so
orientations of their determinant lines are transported along the path
(`TauCeti.detLineOrientationTransport`). This file proves, in the namespace
`TauCeti.SymplecticForm`, that the transport depends only on the endpoints of the path
(`detLineOrientationTransport_floerConformalSobolevOperator_recentered_congr`): for two such paths
on `[[a, b]]` with the same end data, agreeing at `a` and at `b`, the transports from `a` to `b`
along the two paths agree, once the determinant lines of the equal operators at `a` and at `b` are
identified. In particular transport around a loop of data is trivial
(`detLineOrientationTransport_floerConformalSobolevOperator_recentered_eq_map`), so the
determinant lines are orientable over every loop of data with fixed recentred end data. With
`c = 0` the data are pair-of-pants data far out on every end, and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Orientation` derives the pair-of-pants
statements as this case.

The two paths are joined by a homotopy of data relative to
the endpoints, whose almost complex structures at `(σ, μ)` run along the path of Cayley
coordinates (`TauCeti.Floer.pathAlmostComplex`) from those of the first path at `μ` to those of the
second, and whose Hamiltonians run along the segment between them
(`TauCeti.Floer.pathHamiltonian`). Far out on the ends every member of the homotopy is the end
data (`TauCeti.SymplecticForm.pathAlmostComplex_eq_recentered_endData`,
`TauCeti.SymplecticForm.pathHamiltonian_eq_recentered_endData`), so every
member is Fredholm, by the invariance of the Fredholm property under a change of the data over the
core (`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_recentered_data`),
and the members depend continuously on `(σ, μ)`. Orientation transport is invariant under such a
homotopy (`TauCeti.detLineOrientationTransport_eq_of_homotopy_of_eq`).

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on orienting the determinant lines of the linearized
  Floer operators through the contractibility of the spaces of data with fixed asymptotics.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory and orientations of the pair-of-pants operator and its
  graded commutativity.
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

/-- **Orientation transport for the operator with a recentred output end depends only on the
endpoints of the path of data.** Let `H_q` be jointly `C²` period-one Hamiltonians on the three
ends of `S = ℂ ∖ {0, 1}`, on a finite-dimensional symplectic inner product space `(V, ω)`, let
`0 ≤ c ≤ 1`, and let `J_q(t)` be a `C¹` family of almost complex structures for each end `q`. Let
`u` be a `C¹` map on `S` whose loops in the positive end charts `φ'_q` of the input ends and in the
end chart `c + φ'_∞` recentred at `c` of the output end converge uniformly to a nondegenerate
one-periodic orbit `x_q` of the end-chart Hamiltonian `TauCeti.Floer.positiveEndHamiltonian`,
along which `J_q` is compatible with `ω`, with slice defects tending uniformly to zero.

Let `μ ↦ (J_{i,μ}, K_{s,i,μ}, K_{t,i,μ})`, `i = 1, 2`, be two paths of Floer data on `S` with
`ω`-tame almost complex structures such that for `μ ∈ [[a, b]]` the data are `C¹` (with `C²`
Hamiltonians) jointly in the parameter, the domain point and the target point along the graph of
`u`, are compatible with `ω` along `u`, and are the end data beyond the height `R_i` of every end:
on the input ends the structures `J_q(t)` and the pair-of-pants perturbation of `H` in the charts
`φ'_q`, and on the output end the same in the recentred chart `c + φ'_∞`; there `u` solves the
Floer equation of the first path. Suppose the two paths have the same data at `μ = a` and at
`μ = b`, and that their operators `D_u` are continuous in `μ` and Fredholm on `[[a, b]]`, as
orientation transport requires; the continuity holds by
`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_recentered_family`. Then
transporting an orientation of the determinant line of `D_u` for the data at `a` to `b` along the
first path, and along the second path, gives the same orientation of the determinant line of
`D_u` for the data at `b`, once the determinant lines of the equal operators of the two paths at
`a` and at `b` are identified by `LinearMap.detLineCongrOfEq`. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_recentered_congr
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {L : Puncture → ℝ≥0}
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
    (hJeq₁ : ∀ μ ∈ uIcc a b, ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J₁ (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf₁ : ∀ μ ∈ uIcc a b, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J₁ (μ, positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hK₁ : ∀ μ ∈ uIcc a b, ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal,
      R₁ ≤ (positiveEndCoord q z).1 →
      Ks₁ (μ, z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt₁ (μ, z) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks₁ (μ, z + (c, 0)) =
          (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt₁ (μ, z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hJeq₂ : ∀ μ ∈ uIcc a b, ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₂ ≤ ζ.1 →
      J₂ (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf₂ : ∀ μ ∈ uIcc a b, ∀ ζ : ℝ × ℝ, R₂ ≤ ζ.1 →
      J₂ (μ, positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hK₂ : ∀ μ ∈ uIcc a b, ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal,
      R₂ ≤ (positiveEndCoord q z).1 →
      Ks₂ (μ, z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt₂ (μ, z) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf₂ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, R₂ ≤ (positiveEndCoord inf z).1 →
      Ks₂ (μ, z + (c, 0)) =
          (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt₂ (μ, z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hJ₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Ks₁) ((μ, z), u z))
    (hKt₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Kt₁) ((μ, z), u z))
    (hJ₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Ks₂) ((μ, z), u z))
    (hKt₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Kt₂) ((μ, z), u z))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hcomp₁ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J₁ (μ, z) (u z)))
    (hcomp₂ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J₂ (μ, z) (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF₁ : ∀ μ ∈ uIcc a b, ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal,
      R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₁ (μ, z) (u z))
        (ω.perturbedFDeriv (fun w ↦ Ks₁ (μ, w)) (fun w ↦ Kt₁ (μ, w)) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf₁ : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₁ (μ, z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv (fun w ↦ Ks₁ (μ, w)) (fun w ↦ Kt₁ (μ, w)) u (z + (c, 0)) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, q ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : ∀ q, q ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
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
  have h₀ := hcomp₁ a left_mem_uIcc (2, 0)
    (by norm_num [mem_thricePuncturedSphereReal_iff, Complex.ext_iff])
  -- Every member `p = (σ, μ)` of the homotopy is the end data beyond `R`, and regular along `u`.
  have hJend (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) :=
    pathAlmostComplex_eq_recentered_endData h₀ (ι := fun w ↦ (p.2, w)) hJt₁ hJt₂ hR₁ hR₂
      (hJeq₁ p.2 hp) (hJeq_inf₁ p.2 hp) (hJeq₂ p.2 hp) (hJeq_inf₂ p.2 hp) p.1
  have hKend (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) :=
    pathHamiltonian_eq_recentered_endData (ι := fun w ↦ (p.2, w)) (Ks := Ks₁) (Kt := Kt₁)
      (Ks' := Ks₂) (Kt' := Kt₂) hR₁ hR₂ (hK₁ p.2 hp) (hK_inf₁ p.2 hp) (hK₂ p.2 hp)
      (hK_inf₂ p.2 hp) p.1
  have hFend (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) :=
    isComplexLinearMap_pathAlmostComplex_perturbedFDeriv_of_recentered_endData ω h₀
      (ι := fun w ↦ (p.2, w)) hJt₁ hJt₂ (Ks := Ks₁) (Kt := Kt₁) (Ks' := Ks₂) (Kt' := Kt₂) hR₁ hR₂
      hR (hJeq₁ p.2 hp) (hJeq_inf₁ p.2 hp) (hJeq₂ p.2 hp) (hJeq_inf₂ p.2 hp) (hK₁ p.2 hp)
      (hK_inf₁ p.2 hp) (hK₂ p.2 hp) (hK_inf₂ p.2 hp) (hF₁ p.2 hp) (hF_inf₁ p.2 hp) p.1
  have hreg (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a b) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    And.intro (contDiffAt_pathAlmostComplex_comp_prodAssoc (μ := p.1) h₀ hJt₁ hJt₂
      (hJ₁ p.2 hp z hz) (hJ₂ p.2 hp z hz))
      (And.intro (contDiffAt_pathHamiltonian_comp_prodAssoc (μ := p.1) (hKs₁ p.2 hp z hz)
        (hKs₂ p.2 hp z hz))
        (contDiffAt_pathHamiltonian_comp_prodAssoc (μ := p.1) (hKt₁ p.2 hp z hz)
          (hKt₂ p.2 hp z hz)))
  refine detLineOrientationTransport_eq_of_homotopy_of_eq (s₀ := 0) (s₁ := 1)
    (H := fun p ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦
        (pathAlmostComplex h₀ hJt₁ hJt₂ (p.1, (p.2, z)) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ pathHamiltonian Ks₁ Ks₂ (p.1, (p.2, z)))
      (fun z ↦ pathHamiltonian Kt₁ Kt₂ (p.1, (p.2, z))) u)
    ?_ ?_ ?_ ?_ ?_ ?_ hT₁ hFr₁ hT₂ hFr₂ _ _ o
  · exact ω.continuousOn_floerConformalSobolevOperator_recentered_family hH hHs
      (abs_le.2 ⟨by linarith, hc₁⟩)
      (fun q ↦ continuous_iff_continuousAt.2 (fun t ↦ (hx q t).continuousAt) |>.continuousOn) hJe
      (s := uIcc (0 : ℝ) 1 ×ˢ uIcc a b)
      (J := fun r ↦ pathAlmostComplex h₀ hJt₁ hJt₂ (r.1.1, (r.1.2, r.2)))
      (Ks := fun r ↦ pathHamiltonian Ks₁ Ks₂ (r.1.1, (r.1.2, r.2)))
      (Kt := fun r ↦ pathHamiltonian Kt₁ Kt₂ (r.1.1, (r.1.2, r.2)))
      (fun p hp ↦ (hJend p hp.2).1) (fun p hp ↦ (hJend p hp.2).2)
      (fun p hp ↦ (hKend p hp.2).1) (fun p hp ↦ (hKend p hp.2).2)
      (fun p hp z hz ↦ (hreg p hp.2 z hz).1) (fun p hp z hz ↦ (hreg p hp.2 z hz).2.1)
      (fun p hp z hz ↦ (hreg p hp.2 z hz).2.2) hu (fun p hp ↦ (hFend p hp.2).1)
      (fun p hp ↦ (hFend p hp.2).2) hux hux_inf hδ hδ_inf
  -- Each member differs from the data of the first path at `μ` only over the core of `S`.
  · exact fun p hp ↦ (isFredholm_floerConformalSobolevOperator_iff_of_recentered_data ω hH hHs hc₀
      hc₁ hX hx hnd hJe hJex (J := fun z ↦ J₁ (p.2, z))
      (J' := fun z ↦ pathAlmostComplex h₀ hJt₁ hJt₂ (p.1, (p.2, z))) (hJeq₁ p.2 hp.2)
      (hJeq_inf₁ p.2 hp.2) (hJend p hp.2).1 (hJend p hp.2).2 (hK₁ p.2 hp.2) (hK_inf₁ p.2 hp.2)
      (hKend p hp.2).1 (hKend p hp.2).2
      (fun z hz ↦ (hJ₁ p.2 hp.2 z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hreg p hp.2 z hz).1.comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKs₁ p.2 hp.2 z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKt₁ p.2 hp.2 z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hreg p hp.2 z hz).2.1.comp_prodMap_prodMk_right)
      (fun z hz ↦ (hreg p hp.2 z hz).2.2.comp_prodMap_prodMk_right)
      (fun _ y ↦ hJt₁ _ y) (fun _ y ↦ tames_pathAlmostComplex h₀ _ y) (hcomp₁ p.2 hp.2)
      (fun z hz ↦ compatible_pathAlmostComplex h₀ (hcomp₁ p.2 hp.2 z hz) (hcomp₂ p.2 hp.2 z hz)) hu
      (hF₁ p.2 hp.2) (hF_inf₁ p.2 hp.2) hux hux_inf hδ hδ_inf).1 (hFr₁ p.2 hp.2)
  · exact fun μ ↦ by simp only [pathAlmostComplex_zero, pathHamiltonian_zero]
  · exact fun μ ↦ by simp only [pathAlmostComplex_one, pathHamiltonian_one]
  · exact fun σ _ ↦ by simp only [pathAlmostComplex_of_eq h₀ _ (congrFun (hJa _) _),
      pathHamiltonian_of_eq _ (hKsa _), pathHamiltonian_of_eq _ (hKta _)]
  · exact fun σ _ ↦ by simp only [pathAlmostComplex_of_eq h₀ _ (congrFun (hJb _) _),
      pathHamiltonian_of_eq _ (hKsb _), pathHamiltonian_of_eq _ (hKtb _)]

/-- **Orientation transport around a loop of data with a recentred output end is trivial.** Under
the hypotheses of
`TauCeti.SymplecticForm.detLineOrientationTransport_floerConformalSobolevOperator_recentered_congr`
on a single path `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of data with fixed recentred end data and the same
data at `μ = a` and at `μ = b`, transporting an orientation of the determinant line of `D_u` from
`a` to `b` along the path is the identification of the determinant lines of the equal operators at
`a` and at `b`. So the determinant lines of the linearized operator with a recentred output end
are orientable over every loop of data with fixed end data. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_recentered_eq_map
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {L : Puncture → ℝ≥0}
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
    (hJeq : ∀ μ ∈ uIcc a b, ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ μ ∈ uIcc a b, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J (μ, positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hK : ∀ μ ∈ uIcc a b, ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal,
      R₁ ≤ (positiveEndCoord q z).1 →
      Ks (μ, z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (μ, z) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (μ, z + (c, 0)) =
          (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (μ, z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hJ : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Ks) ((μ, z), u z))
    (hKt : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal,
      ContDiffAt ℝ 2 (uncurry Kt) ((μ, z), u z))
    (hJt : ∀ p y, ω.Tames (J p y))
    (hc : ∀ μ ∈ uIcc a b, ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J (μ, z) (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF : ∀ μ ∈ uIcc a b, ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal,
      R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (μ, z) (u z))
        (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ μ ∈ uIcc a b, ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (μ, z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u (z + (c, 0)) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, q ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : ∀ q, q ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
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
  have key := detLineOrientationTransport_floerConformalSobolevOperator_recentered_congr ω hH
    hHs hc₀ hc₁ hX hx hnd hJe hJex (J₂ := fun p ↦ J (a, p.2)) (Ks₂ := fun p ↦ Ks (a, p.2))
    (Kt₂ := fun p ↦ Kt (a, p.2)) hJeq hJeq_inf hK hK_inf (fun _ _ ↦ hJeq a ha)
    (fun _ _ ↦ hJeq_inf a ha) (fun _ _ ↦ hK a ha) (fun _ _ ↦ hK_inf a ha) hJ hKs hKt
    (fun μ _ z hz ↦ ((hJ a ha z hz).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :))
    (fun μ _ z hz ↦ ((hKs a ha z hz).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :))
    (fun μ _ z hz ↦ ((hKt a ha z hz).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :))
    hJt (fun p ↦ hJt (a, p.2)) hc (fun _ _ ↦ hc a ha) hu hF hF_inf hux hux_inf hδ hδ_inf
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun w ↦ (hJab w).symm) (fun w ↦ (hKsab w).symm)
    (fun w ↦ (hKtab w).symm) hT hFr (continuousOn_const.congr fun μ _ ↦ hconst μ)
    (fun μ _ ↦ by rw [hconst μ]; exact hFr a ha)
  have := congrFun key o
  rw [Function.comp_apply, Function.comp_apply, detLineOrientationTransport_eq_map_of_forall_eq _ _
    fun μ _ ↦ (hconst μ).trans (hconst a).symm] at this
  rw [← (Equiv.symm_apply_eq _).2 this, Module.Ray.map_symm, LinearMap.detLineCongrOfEq_symm]
  simp only [LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq]

end TauCeti.SymplecticForm
