/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Path
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.SemiFredholm
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Invariance
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# The Fredholm property and index of the pair-of-pants operator do not depend on the core data

Let `u` be a `C¹` map on the pair of pants `S = ℂ ∖ {0, 1}` into a finite-dimensional symplectic
inner product space `(V, ω)`, and let `(J, K_s, K_t)` and `(J', K'_s, K'_t)` be two sets of Floer
data on `S` which agree far out on the ends: beyond some height of every end `q`, read in the
positive end chart `φ'_q`, both are a `C¹` family `J_q(t)` of almost complex structures, compatible
along the limit orbits `x_q`, together with the pair-of-pants perturbation of the same period-one
Hamiltonians `H_q`, and `u` solves the Floer equation there and converges to nondegenerate
one-periodic orbits `x_q` of the end-chart Hamiltonians `H'_q` along the ends. Over the compact
core of `S` the two sets of data are arbitrary: `ω`-tame almost complex structures, compatible with
`ω` along the graph of `u`, and `C¹` (with `C²` Hamiltonians) along it. This file proves that the
realizations `D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operators of the two sets of
data (`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the cylindrical weight) are
Fredholm together
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_data`), and
then have the same index
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pairOfPants_data`).

The same holds for the map over the core. Let `u'` be a map equal to `u` far out on the ends, with
`u' - u` of class `C³` on `S`, along which the data are regular and `J` is compatible with `ω`; it
need not solve the Floer equation over the core. Then `D_{u'}` is Fredholm exactly when `D_u` is
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_map`), and
then with the same index
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pairOfPants_map`). So the
Fredholm property and the index of the pair-of-pants operator only depend on the data and the map
on the ends, and they may be computed for any convenient choice of both over the core.

This is the pair-of-pants counterpart of the invariance under the data for cylinders
(`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical_data`). It is the case `c = 0`
of the invariance for data whose output end is recentred at `c`
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_recentered_data`,
`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_recentered_data`), whose proof
joins the two sets of data by the path of data `(J_μ, K_{s,μ}, K_{t,μ})`, `0 ≤ μ ≤ 1`, whose almost
complex structures run along the path of Cayley coordinates relative to a fixed compatible structure
(`TauCeti.Floer.pathAlmostComplex`) and whose Hamiltonians run along the segment
(`TauCeti.Floer.pathHamiltonian`). Along a path of data with fixed end data the operators form a
continuous path of operators with finite-dimensional kernel and closed range, along which the
Fredholm property and the index are constant. For data with the pair-of-pants end data in every end
chart `φ'_q`, this file also records the two steps of that argument, again as the cases `c = 0` of
their recentred versions. The continuity holds along every family of data with fixed end data,
parametrized by a subset of a normed space, that is jointly `C¹` (with `C²` Hamiltonians) along the
graph of `u`, where `u` solves the Floer equation of every member on the ends and its loops converge
uniformly along them, with slice defects tending to zero
(`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_pairOfPants_family`). Far out
on the ends every member of the path of data is the end data
(`TauCeti.SymplecticForm.pathAlmostComplex_pathHamiltonian_eq_pairOfPants_endData`).

Moving the map is moving the data. With `d = u' - u`, the operator along `u'` is the operator along
`u` of the data `J(z, y + d(z))`, `K_s(z, y + d(z))` and `K_t(z, y + d(z)) - ω(∂t d(z), y)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right`): the target
point is moved by `d(z)`, and the linear correction of `K_t`, whose Hamiltonian vector field is
`-∂t d(z)`, keeps the slice defect `∂t u - X_{K_t}(u)` of the moved map. These data are as regular
along `u` as the original data along `u'`, the correction being `C²` because `d` is `C³`, and they
are the original data wherever `d` vanishes near `z`, in particular far out on the ends. So the
invariance under the data gives the invariance under the map.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm index of `∂s + J ∂t + S(s, t)`, which depends
  only on the asymptotic operators.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants operator.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Metric Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Far out on the ends, the path of data between two sets of pair-of-pants data with the same
end data is that end data.** Let `(J, K_s, K_t)` and `(J', K'_s, K'_t)` be data on a space `Z`, read
on `S` along a map `ι : ℝ × ℝ → Z`, for instance the identity or the slice `w ↦ (μ, w)` of a family
of data. If beyond the heights `R₁` and `R₁'` of every end the data read along `ι` are the end data,
a `C¹` family `J_q(t)` in the positive end chart `φ'_q` and the pair-of-pants perturbation of `H`,
then beyond every positive height `R ≥ R₁, R₁'` so is every member `σ` of the path of data between
them (`TauCeti.Floer.pathAlmostComplex`, `TauCeti.Floer.pathHamiltonian`), read along `ι`, and `u`
solves its Floer equation there when it solves that of `(J, K_s, K_t)`. -/
theorem pathAlmostComplex_pathHamiltonian_eq_pairOfPants_endData {J₀ : AlmostComplexStructure V}
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) {H : Puncture → ℝ → V → ℝ}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {Z : Type*} {ι : ℝ × ℝ → Z}
    {J J' : Z → V → AlmostComplexStructure V} (hJt : ∀ z y, ω.Tames (J z y))
    (hJt' : ∀ z y, ω.Tames (J' z y)) {Ks Kt Ks' Kt' : Z → V → ℝ} {R₁ R₁' R : ℝ}
    (hR₁ : R₁ ≤ R) (hR₁' : R₁' ≤ R) (hR : 0 < R) {u : ℝ × ℝ → V}
    (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (ι (positiveEndChart q ζ)) = Je q ζ.2)
    (hJeq' : ∀ q (ζ : ℝ × ℝ), R₁' ≤ ζ.1 → J' (ι (positiveEndChart q ζ)) = Je q ζ.2)
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks (ι z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (ι z) = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK' : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁' ≤ (positiveEndCoord q z).1 →
      Ks' (ι z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' (ι z) = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (ι z) (u z))
        (ω.perturbedFDeriv (fun w ↦ Ks (ι w)) (fun w ↦ Kt (ι w)) u z : ℝ × ℝ →ₗ[ℝ] V))
    (σ : ℝ) :
    (∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 →
      pathAlmostComplex h₀ hJt hJt' (σ, ι (positiveEndChart q ζ)) = Je q ζ.2) ∧
    (∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      pathHamiltonian Ks Ks' (σ, ι z) =
          (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        pathHamiltonian Kt Kt' (σ, ι z) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) ∧
    (∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (pathAlmostComplex h₀ hJt hJt' (σ, ι z) (u z))
        (ω.perturbedFDeriv (fun w ↦ pathHamiltonian Ks Ks' (σ, ι w))
          (fun w ↦ pathHamiltonian Kt Kt' (σ, ι w)) u z : ℝ × ℝ →ₗ[ℝ] V)) := by
  -- This is the output end recentred at `c = 0`, read beyond the positive height `R`, where the
  -- points of the output end lie on `S`.
  have hS {z : ℝ × ℝ} (hzR : R ≤ (positiveEndCoord inf z).1) : z ∈ thricePuncturedSphereReal :=
    mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord (hR.trans_le hzR)
  obtain ⟨hJin, hJout, hKin, hKout, hFin, hFout⟩ :=
    pathAlmostComplex_pathHamiltonian_eq_recentered_endData ω h₀ (c := 0) hJt hJt' le_rfl le_rfl hR
      (fun q _ ζ hζ ↦ hJeq q ζ (hR₁.trans hζ))
      (fun ζ hζ ↦ by simpa only [Prod.mk_zero_zero, add_zero] using hJeq inf ζ (hR₁.trans hζ))
      (fun q _ ζ hζ ↦ hJeq' q ζ (hR₁'.trans hζ))
      (fun ζ hζ ↦ by simpa only [Prod.mk_zero_zero, add_zero] using hJeq' inf ζ (hR₁'.trans hζ))
      (fun q _ z hz hzR ↦ hK q z hz (hR₁.trans hzR))
      (fun z hzR ↦ by
        simpa only [Prod.mk_zero_zero, add_zero] using hK inf z (hS hzR) (hR₁.trans hzR))
      (fun q _ z hz hzR ↦ hK' q z hz (hR₁'.trans hzR))
      (fun z hzR ↦ by
        simpa only [Prod.mk_zero_zero, add_zero] using hK' inf z (hS hzR) (hR₁'.trans hzR))
      (fun q _ z hz hzR ↦ hF q z hz (hR₁.trans hzR))
      (fun z hzR ↦ by
        simpa only [Prod.mk_zero_zero, add_zero] using hF inf z (hS hzR) (hR₁.trans hzR)) σ
  simp only [Prod.mk_zero_zero, add_zero] at hJout hKout hFout
  refine ⟨fun q ζ hζ ↦ ?_, fun q z hz hzR ↦ ?_, fun q z hz hzR ↦ ?_⟩ <;>
    obtain rfl | hq := eq_or_ne q inf
  exacts [hJout ζ hζ, hJin q hq ζ hζ, hKout z hzR, hKin q hq z hz hzR, hFout z hzR,
    hFin q hq z hz hzR]

/-- **Continuity of the pair-of-pants operators along a family of data with fixed end data.** Let
`(J_p, K_{s,p}, K_{t,p})`, for `p` in a subset `s` of a normed space `P`, be a family of Floer data
on `S` which beyond the height `R` of every end are the same end data: in the positive end chart
`φ'_q` the structures are a `C¹` family `J_q(t)` and the perturbation is the pair-of-pants
perturbation of period-one Hamiltonians `H_q`. Suppose that the data are `C¹` (with `C²`
Hamiltonians) jointly in the parameter, the domain point and the target point along the graph of a
map `u` which is `C¹` on `S`, at every parameter of `s`, and that beyond the height `R` the map `u`
solves the Floer equation of every member, its loops in each end chart converging uniformly to a
loop `x_q`, continuous on `[0, 1]`, with slice defects tending uniformly to zero. Then the
realizations `D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operators of the members
depend continuously on `p ∈ s` in the operator norm. -/
theorem continuousOn_floerConformalSobolevOperator_pairOfPants_family (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {x : Puncture → ℝ → V}
    (hx : ∀ q, ContinuousOn (x q) (Icc 0 1)) {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : P × (ℝ × ℝ) → V → ℝ} {R : ℝ}
    (hJeq : ∀ p ∈ s, ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (p, positiveEndChart q ζ) = Je q ζ.2)
    (hK : ∀ p ∈ s, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks (p, z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (p, z) = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ p ∈ s, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun q : (P × (ℝ × ℝ)) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) ((p, z), u z))
    (hKs : ∀ p ∈ s, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) ((p, z), u z))
    (hKt : ∀ p ∈ s, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) ((p, z), u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF : ∀ p ∈ s, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p, z) (u z))
        (ω.perturbedFDeriv (fun w ↦ Ks (p, w)) (fun w ↦ Kt (p, w)) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1)) :
    ContinuousOn (fun p ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (p, z)) (fun z ↦ Kt (p, z)) u) s := by
  -- This is the output end recentred at `c = 0`, read beyond the positive height `max R 1`, where
  -- the points of the output end lie on `S`.
  have hS {z : ℝ × ℝ} (hzR : max R 1 ≤ (positiveEndCoord inf z).1) :
      z ∈ thricePuncturedSphereReal ∧ R ≤ (positiveEndCoord inf z).1 :=
    ⟨mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord
      (zero_lt_one.trans_le ((le_max_right R 1).trans hzR)), (le_max_left R 1).trans hzR⟩
  exact ω.continuousOn_floerConformalSobolevOperator_of_recentered_family hH hHs (c := 0)
    (by rw [abs_zero]; exact zero_le_one) hx hJe (R := max R 1)
    (fun p hp q _ ζ hζ ↦ hJeq p hp q ζ ((le_max_left R 1).trans hζ))
    (fun p hp ζ hζ ↦ by
      simpa only [Prod.mk_zero_zero, add_zero] using hJeq p hp inf ζ ((le_max_left R 1).trans hζ))
    (fun p hp q _ z hz hzR ↦ hK p hp q z hz ((le_max_left R 1).trans hzR))
    (fun p hp z hzR ↦ by
      simpa only [Prod.mk_zero_zero, add_zero] using hK p hp inf z (hS hzR).1 (hS hzR).2)
    hJ hKs hKt hu (fun p hp q _ z hz hzR ↦ hF p hp q z hz ((le_max_left R 1).trans hzR))
    (fun p hp z hzR ↦ by
      simpa only [Prod.mk_zero_zero, add_zero] using hF p hp inf z (hS hzR).1 (hS hzR).2)
    (fun q _ ↦ hux q) (by simpa only [Prod.mk_zero_zero, add_zero] using hux inf)
    (fun q _ ↦ hδ q) (by simpa only [Prod.mk_zero_zero, add_zero, comp_def] using hδ inf)

/-- The Fredholm property and the index of the pair-of-pants operator pass between two sets of data
with the same end data: this is the case `c = 0` of the invariance for data whose output end is
recentred at `c`. -/
private theorem isFredholm_iff_and_index_eq_of_pairOfPants_data (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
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
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ R₁' : ℝ}
    (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq' : ∀ q (ζ : ℝ × ℝ), R₁' ≤ ζ.1 → J' (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK' : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁' ≤ (positiveEndCoord q z).1 →
      Ks' z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKs' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks') (z, u z))
    (hKt' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt') (z, u z))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJ't : ∀ z y, ω.Tames (J' z y))
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hc' : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J' z (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1)) :
    ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ↔
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).IsFredholm) ∧
    ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm →
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).index =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index) := by
  -- This is the output end recentred at `c = 0`, read beyond the positive heights `max R₁ 1` and
  -- `max R₁' 1`, where the points of the output end lie on `S`.
  have hS {R : ℝ} {z : ℝ × ℝ} (hzR : max R 1 ≤ (positiveEndCoord inf z).1) :
      z ∈ thricePuncturedSphereReal ∧ R ≤ (positiveEndCoord inf z).1 :=
    ⟨mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord
      (zero_lt_one.trans_le ((le_max_right R 1).trans hzR)), (le_max_left R 1).trans hzR⟩
  have hJ₀ : ∀ ζ : ℝ × ℝ, max R₁ 1 ≤ ζ.1 → J (positiveEndChart inf ζ + (0, 0)) = Je inf ζ.2 :=
    fun ζ hζ ↦ by
      simpa only [Prod.mk_zero_zero, add_zero] using hJeq inf ζ ((le_max_left _ _).trans hζ)
  have hJ₀' : ∀ ζ : ℝ × ℝ, max R₁' 1 ≤ ζ.1 → J' (positiveEndChart inf ζ + (0, 0)) = Je inf ζ.2 :=
    fun ζ hζ ↦ by
      simpa only [Prod.mk_zero_zero, add_zero] using hJeq' inf ζ ((le_max_left _ _).trans hζ)
  have hK₀ : ∀ z : ℝ × ℝ, max R₁ 1 ≤ (positiveEndCoord inf z).1 →
      Ks (z + (0, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (0, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I :=
    fun z hzR ↦ by simpa only [Prod.mk_zero_zero, add_zero] using hK inf z (hS hzR).1 (hS hzR).2
  have hK₀' : ∀ z : ℝ × ℝ, max R₁' 1 ≤ (positiveEndCoord inf z).1 →
      Ks' (z + (0, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' (z + (0, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I :=
    fun z hzR ↦ by simpa only [Prod.mk_zero_zero, add_zero] using hK' inf z (hS hzR).1 (hS hzR).2
  have hF₀ : ∀ z : ℝ × ℝ, max R₁ 1 ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (0, 0)) (u (z + (0, 0))))
        (ω.perturbedFDeriv Ks Kt u (z + (0, 0)) : ℝ × ℝ →ₗ[ℝ] V) :=
    fun z hzR ↦ by simpa only [Prod.mk_zero_zero, add_zero] using hF inf z (hS hzR).1 (hS hzR).2
  have hux₀ : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (0, 0))) (x inf)
      atTop (Icc 0 1) := by simpa only [Prod.mk_zero_zero, add_zero] using hux inf
  have hδ₀ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (0, 0))) (s, t)) 0 atTop (Icc 0 1) := by
    simpa only [Prod.mk_zero_zero, add_zero, comp_def] using hδ inf
  have hJin (q : Puncture) (_ : q ≠ inf) (ζ : ℝ × ℝ) (hζ : max R₁ 1 ≤ ζ.1) :=
    hJeq q ζ ((le_max_left _ _).trans hζ)
  have hJin' (q : Puncture) (_ : q ≠ inf) (ζ : ℝ × ℝ) (hζ : max R₁' 1 ≤ ζ.1) :=
    hJeq' q ζ ((le_max_left _ _).trans hζ)
  have hKin (q : Puncture) (_ : q ≠ inf) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hzR : max R₁ 1 ≤ (positiveEndCoord q z).1) := hK q z hz ((le_max_left _ _).trans hzR)
  have hKin' (q : Puncture) (_ : q ≠ inf) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hzR : max R₁' 1 ≤ (positiveEndCoord q z).1) := hK' q z hz ((le_max_left _ _).trans hzR)
  have hFin (q : Puncture) (_ : q ≠ inf) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hzR : max R₁ 1 ≤ (positiveEndCoord q z).1) := hF q z hz ((le_max_left _ _).trans hzR)
  exact ⟨isFredholm_floerConformalSobolevOperator_iff_of_recentered_data ω hH hHs le_rfl
    zero_le_one hX hx hnd hJe hJex hJin hJ₀ hJin' hJ₀' hKin hK₀ hKin' hK₀' hJ hJ' hKs hKt hKs' hKt'
    hJt hJ't hc hc' hu hFin hF₀ (fun q _ ↦ hux q) hux₀ (fun q _ ↦ hδ q) hδ₀,
    index_floerConformalSobolevOperator_eq_of_recentered_data ω hH hHs le_rfl zero_le_one hX hx
      hnd hJe hJex hJin hJ₀ hJin' hJ₀' hKin hK₀ hKin' hK₀' hJ hJ' hKs hKt hKs' hKt' hJt hJ't hc
      hc' hu hFin hF₀ (fun q _ ↦ hux q) hux₀ (fun q _ ↦ hδ q) hδ₀⟩

/-- **The Fredholm property of the pair-of-pants operator does not depend on the data over the
core.** Let `H_q` be jointly `C²` period-one Hamiltonians on the three ends of `S = ℂ ∖ {0, 1}`, on
a finite-dimensional symplectic inner product space `(V, ω)`, and `J_q(t)` a `C¹` family of almost
complex structures for each end `q`. Let `(J, K_s, K_t)` and `(J', K'_s, K'_t)` be Floer data on `S`
with `ω`-tame almost complex structures, `C¹` (with `C²` Hamiltonians) along the graph of a map `u`
which is `C¹` on `S`, and `ω`-compatible along it. Suppose that beyond the heights `R₁` and `R₁'` of
every end both sets of data are the end data: in the positive end chart `φ'_q` the structures are
`J_q(t)` and the perturbation is the pair-of-pants perturbation of `H`. Suppose also that beyond the
height `R₁` the map `u` solves the Floer equation, and that its loops in each end chart converge
uniformly to a nondegenerate one-periodic orbit `x_q` of the end-chart Hamiltonian
`H'_q(t, x) = ±H_q(±t, x)` (`TauCeti.Floer.positiveEndHamiltonian`), along which `J_q` is
compatible, with slice defects tending uniformly to zero. Then the realization
`D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operator of the first data is Fredholm if
and only if that of the second data is. -/
theorem isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_data (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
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
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ R₁' : ℝ}
    (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq' : ∀ q (ζ : ℝ × ℝ), R₁' ≤ ζ.1 → J' (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK' : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁' ≤ (positiveEndCoord q z).1 →
      Ks' z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKs' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks') (z, u z))
    (hKt' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt') (z, u z))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJ't : ∀ z y, ω.Tames (J' z y))
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hc' : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J' z (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ↔
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).IsFredholm :=
  (isFredholm_iff_and_index_eq_of_pairOfPants_data ω hH hHs hX hx hnd hJe hJex hJeq hJeq' hK hK' hJ
    hJ' hKs hKt hKs' hKt' hJt hJ't hc hc' hu hF hux hδ).1

/-- **The index of the pair-of-pants operator does not depend on the data over the core.** Under
the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_data`, if the
realization `D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operator of the first data is
Fredholm, then that of the second data has the same index. -/
theorem index_floerConformalSobolevOperator_eq_of_pairOfPants_data (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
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
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ R₁' : ℝ}
    (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq' : ∀ q (ζ : ℝ × ℝ), R₁' ≤ ζ.1 → J' (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK' : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁' ≤ (positiveEndCoord q z).1 →
      Ks' z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKs' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks') (z, u z))
    (hKt' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt') (z, u z))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJ't : ∀ z y, ω.Tames (J' z y))
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hc' : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J' z (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (h : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).index =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index :=
  (isFredholm_iff_and_index_eq_of_pairOfPants_data ω hH hHs hX hx hnd hJe hJex hJeq hJeq' hK hK' hJ
    hJ' hKs hKt hKs' hKt' hJt hJ't hc hc' hu hF hux hδ).2 h

end TauCeti.SymplecticForm

/-! ### Changing the map over the core -/

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- If two maps agree on `S` beyond the height `R₀` of every end, their difference and its
derivative vanish at every point of `S` beyond the height `R₀` of some end. -/
private theorem sub_eq_zero_and_fderiv_sub_eq_zero_of_lt_fst_positiveEndCoord
    {u u' : ℝ × ℝ → V} {R₀ : ℝ}
    (huu' : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₀ ≤ (positiveEndCoord q z).1 → u' z = u z)
    {q : Puncture} {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hR : R₀ < (positiveEndCoord q z).1) :
    u' z - u z = 0 ∧ fderiv ℝ (fun w ↦ u' w - u w) z = 0 := by
  have hc := continuousAt_fst_positiveEndCoord q
    (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)
  have hev : (fun w ↦ u' w - u w) =ᶠ[𝓝 z] 0 := by
    filter_upwards [isOpen_thricePuncturedSphereReal.mem_nhds hz, hc.eventually (lt_mem_nhds hR)]
      with w hw hwR
    simp [huu' q w hw hwR.le]
  exact ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq]; simp⟩

/-- For a `C³` map `d`, the linear functions `ω(∂t d(z), ·)` form a `C²` function of `(z, y)`. -/
private theorem contDiffAt_apply_fderiv_stdComplexLineImag (ω : SymplecticForm V)
    {d : ℝ × ℝ → V} {z : ℝ × ℝ} (y : V) (hd : ContDiffAt ℝ 3 d z) :
    ContDiffAt ℝ 2 (fun p : (ℝ × ℝ) × V ↦ ω (fderiv ℝ d p.1 stdComplexLineImag) p.2) (z, y) := by
  have hdt : ContDiffAt ℝ 2 ((fun w ↦ fderiv ℝ d w stdComplexLineImag) ∘ Prod.fst) (z, y) :=
    (((hd.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).comp (z, y)
      contDiffAt_fst)
  exact ω.contDiffAt_apply_comp hdt contDiffAt_snd

/-- Along a map `u'` with `u' - u` of class `C³` on `S`, the pair-of-pants operator is the operator
along `u` of the data read at the target point moved by `u' - u`, with `K_t` corrected by
`-ω(∂t (u' - u), ·)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right`). -/
private theorem floerConformalSobolevOperator_pairOfPants_eq_of_sub (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u u' : ℝ × ℝ → V}
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hd : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 (fun w ↦ u' w - u w) z)
    (hKt' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u' z)) :
    ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u' =
      ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z (y + (u' z - u z))).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ Ks z (y + (u' z - u z)))
        (fun z y ↦ Kt z (y + (u' z - u z)) -
          ω (fderiv ℝ (fun w ↦ u' w - u w) z stdComplexLineImag) y) u := by
  have hud (z : ℝ × ℝ) : u z + (u' z - u z) = u' z := add_sub_cancel _ _
  have hKtd (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      ∀ᶠ y in 𝓝 (u z + (u' z - u z)), DifferentiableAt ℝ (Kt z) y := by
    have h : ContDiffAt ℝ 2 (Kt z) (u z + (u' z - u z)) := by
      rw [hud]; exact (hKt' z hz).comp (u' z) (contDiffAt_const.prodMk contDiffAt_id)
    exact (h.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  conv_lhs => rw [show u' = fun w ↦ u w + (u' w - u w) from funext fun w ↦ (hud w).symm]
  exact ω.floerConformalSobolevOperator_fun_add_eq_comp_add_right
    isOpen_thricePuncturedSphereReal.measurableSet _ Ks Kt
    (fun z hz ↦ (hu z hz).differentiableAt one_ne_zero)
    (fun z hz ↦ (hd z hz).differentiableAt (by norm_num)) hKtd

/-- The Fredholm property and the index of the pair-of-pants operator along `u'` and along `u`
agree, for maps `u` and `u'` equal on the ends. This is
`isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_data` and
`index_floerConformalSobolevOperator_eq_of_pairOfPants_data` for the data read at the moved target
point `y + d(z)`, `d = u' - u`, with `K_t` corrected by `-ω(∂t d(z), ·)`: along `u` these data have
the operator of the original data along `u'`
(`floerConformalSobolevOperator_fun_add_eq_comp_add_right`), and they agree with the original data
where `d` vanishes near `z`, in particular far out on the ends. -/
private theorem isFredholm_iff_and_index_eq_of_pairOfPants_map (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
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
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u u' : ℝ × ℝ → V} {R₀ : ℝ}
    (huu' : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₀ ≤ (positiveEndCoord q z).1 → u' z = u z)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u' z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKs' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u' z))
    (hKt' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u' z))
    (hJt : ∀ z y, ω.Tames (J z y))
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hc' : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u' z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hd : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 (fun w ↦ u' w - u w) z)
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1)) :
    ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u').IsFredholm ↔
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm) ∧
    ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm →
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u').index =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index) := by
  set d : ℝ × ℝ → V := fun w ↦ u' w - u w
  have hud (z : ℝ × ℝ) : u z + d z = u' z := by simp [d]
  -- The data read at the moved target point `y + d(z)`, with `K_t` corrected.
  set J' : ℝ × ℝ → V → AlmostComplexStructure V := fun w y ↦ J w (y + d w)
  set Ks' : ℝ × ℝ → V → ℝ := fun w y ↦ Ks w (y + d w)
  set Kt' : ℝ × ℝ → V → ℝ :=
    fun w y ↦ Kt w (y + d w) - ω (fderiv ℝ d w stdComplexLineImag) y
  -- Beyond the height `R₁'` of an end `d` vanishes near `z`: the new data are the original ones.
  set R₁' := max R₁ (max R₀ 0 + 1)
  have hdata (q : Puncture) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hzR : R₁' ≤ (positiveEndCoord q z).1) : J' z = J z ∧ Ks' z = Ks z ∧ Kt' z = Kt z := by
    obtain ⟨hd₀, hd₁⟩ :=
      sub_eq_zero_and_fderiv_sub_eq_zero_of_lt_fst_positiveEndCoord (q := q) huu' hz
      (by linarith [le_max_left R₀ 0, le_max_right R₁ (max R₀ 0 + 1)])
    refine ⟨funext fun y ↦ ?_, funext fun y ↦ ?_, funext fun y ↦ ?_⟩ <;>
      simp [J', Ks', Kt', d, hd₀, hd₁]
  have hJeq' (q : Puncture) (ζ : ℝ × ℝ) (hζ : R₁' ≤ ζ.1) :
      J' (positiveEndChart q ζ) = Je q ζ.2 := by
    have hpos : 0 < ζ.1 := by linarith [le_max_right R₀ 0, le_max_right R₁ (max R₀ 0 + 1)]
    rw [(hdata q _ (positiveEndChart_mem_thricePuncturedSphereReal hpos)
      (by rwa [fst_positiveEndCoord_positiveEndChart])).1,
      hJeq q ζ ((le_max_left _ _).trans hζ)]
  have hK' (q : Puncture) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hzR : R₁' ≤ (positiveEndCoord q z).1) :
      Ks' z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' z =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I := by
    rw [(hdata q z hz hzR).2.1, (hdata q z hz hzR).2.2]
    exact hK q z hz ((le_max_left _ _).trans hzR)
  -- The new data are as regular along `u` as the original data along `u'`.
  have hJ'' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z) :=
    ContDiffAt.comp_prodMk_add (by rw [hud]; exact hJ' z hz) ((hd z hz).of_le (by norm_num))
  have hKs'' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      ContDiffAt ℝ 2 (uncurry Ks') (z, u z) :=
    ContDiffAt.comp_prodMk_add (by rw [hud]; exact hKs' z hz) ((hd z hz).of_le (by norm_num))
  have hKt'' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      ContDiffAt ℝ 2 (uncurry Kt') (z, u z) :=
    (ContDiffAt.comp_prodMk_add (by rw [hud]; exact hKt' z hz) ((hd z hz).of_le (by norm_num))).sub
      (contDiffAt_apply_fderiv_stdComplexLineImag ω (u z) (hd z hz))
  have hc'' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : ω.Compatible (J' z (u z)) := by
    simpa only [J', hud] using hc' z hz
  -- Along `u` the new data have the operator of the original data along `u'`.
  rw [floerConformalSobolevOperator_pairOfPants_eq_of_sub ω hu hd hKt']
  exact ⟨(isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_data ω hH hHs hX hx hnd hJe
      hJex hJeq hJeq' hK hK' hJ hJ'' hKs hKt hKs'' hKt'' hJt (fun z y ↦ hJt z (y + d z)) hc hc''
      hu hF hux hδ).symm,
    index_floerConformalSobolevOperator_eq_of_pairOfPants_data ω hH hHs hX hx hnd hJe hJex hJeq
      hJeq' hK hK' hJ hJ'' hKs hKt hKs'' hKt'' hJt (fun z y ↦ hJt z (y + d z)) hc hc'' hu hF hux
      hδ⟩


/-- **The Fredholm property of the pair-of-pants operator does not depend on the map over the
core.** Let `u` satisfy the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_data` for the
Floer data `(J, K_s, K_t)`: far out on the ends the data are the end data, `u` solves the Floer
equation there and converges to nondegenerate orbits. Let `u'` be a map equal to `u` on `S` beyond
the height `R₀` of every end, with `u' - u` of class `C³` on `S`, along which `J` is `C¹` and
compatible with `ω` and the Hamiltonians are `C²`. The map `u'` need not solve the Floer equation
over the core. Then the realization `D_{u'} : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer
operator along `u'` is Fredholm if and only if `D_u` is. -/
theorem isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_map (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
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
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u u' : ℝ × ℝ → V} {R₀ : ℝ}
    (huu' : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₀ ≤ (positiveEndCoord q z).1 → u' z = u z)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u' z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKs' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u' z))
    (hKt' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u' z))
    (hJt : ∀ z y, ω.Tames (J z y))
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hc' : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u' z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hd : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 (fun w ↦ u' w - u w) z)
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u').IsFredholm ↔
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm :=
  (isFredholm_iff_and_index_eq_of_pairOfPants_map ω hH hHs hX hx hnd hJe hJex hJeq hK huu' hJ
    hJ' hKs hKt hKs' hKt' hJt hc hc' hu hd hF hux hδ).1

/-- **The index of the pair-of-pants operator does not depend on the map over the core.** Under
the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_map`, if the
realization `D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operator along `u` is
Fredholm, then the realization `D_{u'}` along any map `u'` equal to `u` on the ends has the same
index. -/
theorem index_floerConformalSobolevOperator_eq_of_pairOfPants_map (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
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
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u u' : ℝ × ℝ → V} {R₀ : ℝ}
    (huu' : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₀ ≤ (positiveEndCoord q z).1 → u' z = u z)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u' z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKs' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u' z))
    (hKt' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u' z))
    (hJt : ∀ z y, ω.Tames (J z y))
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hc' : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u' z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hd : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 (fun w ↦ u' w - u w) z)
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (h : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u').index =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index :=
  (isFredholm_iff_and_index_eq_of_pairOfPants_map ω hH hHs hX hx hnd hJe hJex hJeq hK huu' hJ
    hJ' hKs hKt hKs' hKt' hJt hc hc' hu hd hF hux hδ).2 h

end TauCeti.SymplecticForm
