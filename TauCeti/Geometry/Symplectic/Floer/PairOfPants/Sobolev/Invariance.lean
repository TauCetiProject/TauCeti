/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Invariance
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.SemiFredholm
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
on the ends, and they may be computed for any convenient choice of both over the core. Moving the
map is moving the data: along `u + d` the operator is that along `u` of the data read at the
target point moved by `d`, with `K_t` corrected by `-ω(∂t d, ·)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_pairOfPants_fun_add_eq_comp_add_right`).
Where `d` vanishes far out on the ends, so does its derivative
(`TauCeti.Floer.eq_zero_and_fderiv_eq_zero_of_lt_fst_positiveEndCoord`), and there the
moved data are the original ones; for `d` of class `C³` the correction is of class `C²`
(`TauCeti.SymplecticForm.contDiffAt_apply_clm_apply`).

This is the pair-of-pants counterpart of the invariance under the data for cylinders
(`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical_data`). Pair-of-pants data
are the data of the input-exchange family whose output end is recentred at `c = 0`, so the
invariance under the data is the case `c = 0` of the invariance for a recentred output end
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_recentered_data`,
`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_recentered_data`). The two sets
of data are joined by the path of data `(J_μ, K_{s,μ}, K_{t,μ})`, `0 ≤ μ ≤ 1`, whose almost complex
structures run along the path of Cayley coordinates relative to a fixed compatible structure
(`TauCeti.Floer.pathAlmostComplex`) and whose Hamiltonians run along the segment
(`TauCeti.Floer.pathHamiltonian`); every member of the path is the end data on the ends, so its
operator has finite-dimensional kernel and closed range, and along this continuous path of
operators the Fredholm property and the index are constant
(`ContinuousOn.isFredholm_of_isPreconnected`, `ContinuousOn.index_eq_of_isPreconnected`).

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
        (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).IsFredholm := by
  -- The end data are recentred at `c = 0`, read beyond the positive heights `max R₁ 1` and
  -- `max R₁' 1`.
  obtain ⟨hJeq, hJeq_inf⟩ := forall_positiveEndChart_eq_recentered_zero hJeq
  obtain ⟨hJeq', hJeq_inf'⟩ := forall_positiveEndChart_eq_recentered_zero hJeq'
  obtain ⟨hK, hK_inf⟩ := forall_eq_and_eq_recentered_zero hK
  obtain ⟨hK', hK_inf'⟩ := forall_eq_and_eq_recentered_zero hK'
  obtain ⟨hF, hF_inf⟩ := forall_positiveEndCoord_recentered_zero hF
  obtain ⟨hux, hux_inf⟩ := tendstoUniformlyOn_positiveEndChart_recentered_zero hux
  obtain ⟨hδ, hδ_inf⟩ := tendstoUniformlyOn_sliceDefect_recentered_zero hδ
  exact isFredholm_floerConformalSobolevOperator_iff_of_recentered_data ω hH hHs (c := 0) le_rfl
    zero_le_one hX hx hnd hJe hJex hJeq hJeq_inf hJeq' hJeq_inf' hK hK_inf hK' hK_inf' hJ hJ' hKs
    hKt hKs' hKt' hJt hJ't hc hc' hu hF hF_inf hux hux_inf hδ hδ_inf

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
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index := by
  -- The end data are recentred at `c = 0`, read beyond the positive heights `max R₁ 1` and
  -- `max R₁' 1`.
  obtain ⟨hJeq, hJeq_inf⟩ := forall_positiveEndChart_eq_recentered_zero hJeq
  obtain ⟨hJeq', hJeq_inf'⟩ := forall_positiveEndChart_eq_recentered_zero hJeq'
  obtain ⟨hK, hK_inf⟩ := forall_eq_and_eq_recentered_zero hK
  obtain ⟨hK', hK_inf'⟩ := forall_eq_and_eq_recentered_zero hK'
  obtain ⟨hF, hF_inf⟩ := forall_positiveEndCoord_recentered_zero hF
  obtain ⟨hux, hux_inf⟩ := tendstoUniformlyOn_positiveEndChart_recentered_zero hux
  obtain ⟨hδ, hδ_inf⟩ := tendstoUniformlyOn_sliceDefect_recentered_zero hδ
  exact index_floerConformalSobolevOperator_eq_of_recentered_data ω hH hHs (c := 0) le_rfl
    zero_le_one hX hx hnd hJe hJex hJeq hJeq_inf hJeq' hJeq_inf' hK hK_inf hK' hK_inf' hJ hJ' hKs
    hKt hKs' hKt' hJt hJ't hc hc' hu hF hF_inf hux hux_inf hδ hδ_inf h

end TauCeti.SymplecticForm

/-! ### Changing the map over the core -/

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Along a map `u + d` with `u` and `d` differentiable on `S`, the pair-of-pants operator is the
operator along `u` of the data read at the target point moved by `d`, with `K_t` corrected by
`-ω(∂t d, ·)`. This is
`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right` for `C²`
Hamiltonians `K_t`. -/
theorem floerConformalSobolevOperator_pairOfPants_fun_add_eq_comp_add_right
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u d : ℝ × ℝ → V} (hu : ∀ z ∈ thricePuncturedSphereReal, DifferentiableAt ℝ u z)
    (hd : ∀ z ∈ thricePuncturedSphereReal, DifferentiableAt ℝ d z)
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z + d z)) :
    ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (fun w ↦ u w + d w) =
      ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z (y + d z)).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ Ks z (y + d z))
        (fun z y ↦ Kt z (y + d z) - ω (fderiv ℝ d z stdComplexLineImag) y) u := by
  have hKtd (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      ∀ᶠ y in 𝓝 (u z + d z), DifferentiableAt ℝ (Kt z) y :=
    (((hKt z hz).comp (u z + d z) (contDiffAt_const.prodMk contDiffAt_id)).eventually
      (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  exact ω.floerConformalSobolevOperator_fun_add_eq_comp_add_right
    isOpen_thricePuncturedSphereReal.measurableSet _ Ks Kt hu hd hKtd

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
  set Kt' : ℝ × ℝ → V → ℝ := fun w y ↦ Kt w (y + d w) - ω (fderiv ℝ d w stdComplexLineImag) y
  -- Beyond the height `R₁'` of an end `d` vanishes near `z`: the new data are the original ones.
  set R₁' := max R₁ (max R₀ 0 + 1)
  have hdata (q : Puncture) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hzR : R₁' ≤ (positiveEndCoord q z).1) : J' z = J z ∧ Ks' z = Ks z ∧ Kt' z = Kt z := by
    obtain ⟨hd₀, hd₁⟩ := eq_zero_and_fderiv_eq_zero_of_lt_fst_positiveEndCoord (d := d) (q := q)
      (fun q z hz hzR ↦ sub_eq_zero.2 (huu' q z hz hzR)) hz
      (by linarith [le_max_left R₀ 0, le_max_right R₁ (max R₀ 0 + 1)])
    refine ⟨funext fun y ↦ ?_, funext fun y ↦ ?_, funext fun y ↦ ?_⟩ <;>
      simp [J', Ks', Kt', d, hd₀, hd₁]
  have hJeq' (q : Puncture) (ζ : ℝ × ℝ) (hζ : R₁' ≤ ζ.1) :
      J' (positiveEndChart q ζ) = Je q ζ.2 := by
    have hpos : 0 < ζ.1 := by linarith [le_max_right R₀ 0, le_max_right R₁ (max R₀ 0 + 1)]
    rw [(hdata q _ (positiveEndChart_mem_thricePuncturedSphereReal hpos)
      (by rwa [fst_positiveEndCoord_positiveEndChart])).1, hJeq q ζ ((le_max_left _ _).trans hζ)]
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
      (ω.contDiffAt_apply_clm_apply stdComplexLineImag _ ((hd z hz).fderiv_right (by norm_num)))
  have hc'' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : ω.Compatible (J' z (u z)) := by
    simpa only [J', hud] using hc' z hz
  -- Along `u` the new data have the operator of the original data along `u'`.
  rw [← funext hud, floerConformalSobolevOperator_pairOfPants_fun_add_eq_comp_add_right ω (J := J)
    (Ks := Ks) (fun z hz ↦ (hu z hz).differentiableAt one_ne_zero)
    (fun z hz ↦ (hd z hz).differentiableAt (by norm_num)) fun z hz ↦ by rw [hud]; exact hKt' z hz]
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
