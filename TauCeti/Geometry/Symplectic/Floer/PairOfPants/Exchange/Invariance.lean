/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Invariance
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Fredholm.SemiFredholm
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output

/-!
# The index of the linearized operator with a recentred output end does not depend on the core data

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on the pair of pants
`S = ℂ ∖ {0, 1}`. Each member is the pair-of-pants datum far out on the two input ends, and on the
output end it is the pair-of-pants datum translated by `c`: it is `H_∞(t) dt` in the end chart
`c + φ'_∞` recentred at `c`. Let `u` be a `C¹` map on `S` into a finite-dimensional symplectic
inner product space `(V, ω)`, and let `(J, K_s, K_t)` and `(J', K'_s, K'_t)` be two sets of Floer
data on `S` which agree far out on the ends in this sense: beyond some height of every input end,
in the positive end chart `φ'_q`, and beyond some height of the output end, in the recentred chart
`c + φ'_∞`, both are a `C¹` family `J_q(t)` of almost complex structures, compatible along the
limit orbits `x_q`, together with the pair-of-pants perturbation of the same period-one
Hamiltonians `H_q`; there `u` solves the Floer equation and converges to nondegenerate one-periodic
orbits `x_q` of the end-chart Hamiltonians. Over the compact core of `S` the two sets of data are
arbitrary: `ω`-tame almost complex structures, compatible with `ω` along the graph of `u`, and
`C¹` (with `C²` Hamiltonians) along it.

This file proves, in the namespace `TauCeti.SymplecticForm`, that the realizations
`D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operators of the two sets of data
(`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the cylindrical weight) are Fredholm
together (`isFredholm_floerConformalSobolevOperator_iff_of_recentered_data`), and then have the
same index (`index_floerConformalSobolevOperator_eq_of_recentered_data`). So the index of a member
of the input-exchange family only depends on its data on the ends, and it may be computed for any
convenient choice of the data over the core. With `c = 0` the data are pair-of-pants data far out
on every end, the case treated in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Invariance`.

The proof is that of the pair of pants. The two sets of data are joined by the path of data
(`TauCeti.Floer.pathAlmostComplex`, `TauCeti.Floer.pathHamiltonian`), whose members are, far out
on every end, the end data
(`pathAlmostComplex_pathHamiltonian_eq_recentered_endData`). So each member has finite-dimensional
kernel and closed range
(`TauCeti.SymplecticForm.finiteDimensional_ker_floerConformalSobolevOperator_of_recentered`,
`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_of_recentered`). Off a large
truncation of `S` every point lies far out on an input end or on the recentred output end
(`TauCeti.Floer.exists_positiveEndChart_eq_or_positiveEndChart_inf_add_eq_of_notMem_truncation`),
where the members agree; so along every family of data with fixed recentred end data, jointly
`C¹` in the parameter, the operators depend continuously on the parameter
(`continuousOn_floerConformalSobolevOperator_recentered_family`, an application of
`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_family`). Along such a
continuous path of semi-Fredholm operators the Fredholm property and the index are constant
(`ContinuousOn.isFredholm_of_isPreconnected`, `ContinuousOn.index_eq_of_isPreconnected`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm index of `∂s + J ∂t + S(s, t)`, which depends
  only on the asymptotic operators.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product and its graded
  commutativity.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Far out on the ends, the path of data between two sets of data with the same recentred end
data is that end data.** Let `(J, K_s, K_t)` and `(J', K'_s, K'_t)` be data on a space `Z`, read on
`S` along a map `ι : ℝ × ℝ → Z`, for instance the identity or the slice `w ↦ (μ, w)` of a family of
data. Suppose that beyond the heights `R₁` and `R₁'` both are the end data: on the input ends, in
the positive end charts `φ'_q`, a `C¹` family `J_q(t)` and the pair-of-pants perturbation of `H`,
and on the output end the same, translated by `c`, in the recentred chart `c + φ'_∞`. Then beyond
every positive height `R ≥ R₁, R₁'` so is every member `σ` of the path of data between them
(`TauCeti.Floer.pathAlmostComplex`, `TauCeti.Floer.pathHamiltonian`), read along `ι`, and `u` solves
its Floer equation there when it solves that of `(J, K_s, K_t)`. -/
theorem pathAlmostComplex_pathHamiltonian_eq_recentered_endData {J₀ : AlmostComplexStructure V}
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) {H : Puncture → ℝ → V → ℝ} {c : ℝ}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {Z : Type*} {ι : ℝ × ℝ → Z}
    {J J' : Z → V → AlmostComplexStructure V} (hJt : ∀ z y, ω.Tames (J z y))
    (hJt' : ∀ z y, ω.Tames (J' z y)) {Ks Kt Ks' Kt' : Z → V → ℝ} {R₁ R₁' R : ℝ}
    (hR₁ : R₁ ≤ R) (hR₁' : R₁' ≤ R) (hR : 0 < R) {u : ℝ × ℝ → V}
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (ι (positiveEndChart q ζ)) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (ι (positiveEndChart inf ζ + (c, 0))) = Je inf ζ.2)
    (hJeq' : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (ι (positiveEndChart q ζ)) = Je q ζ.2)
    (hJeq_inf' : ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (ι (positiveEndChart inf ζ + (c, 0))) = Je inf ζ.2)
    (hK : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks (ι z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (ι z) = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (ι (z + (c, 0))) =
          (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (ι (z + (c, 0))) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK' : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁' ≤ (positiveEndCoord q z).1 →
      Ks' (ι z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' (ι z) = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf' : ∀ z : ℝ × ℝ, R₁' ≤ (positiveEndCoord inf z).1 →
      Ks' (ι (z + (c, 0))) =
          (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' (ι (z + (c, 0))) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (ι z) (u z))
        (ω.perturbedFDeriv (fun w ↦ Ks (ι w)) (fun w ↦ Kt (ι w)) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (ι (z + (c, 0))) (u (z + (c, 0))))
        (ω.perturbedFDeriv (fun w ↦ Ks (ι w)) (fun w ↦ Kt (ι w)) u (z + (c, 0)) :
          ℝ × ℝ →ₗ[ℝ] V))
    (σ : ℝ) :
    (∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R ≤ ζ.1 →
      pathAlmostComplex h₀ hJt hJt' (σ, ι (positiveEndChart q ζ)) = Je q ζ.2) ∧
    (∀ ζ : ℝ × ℝ, R ≤ ζ.1 →
      pathAlmostComplex h₀ hJt hJt' (σ, ι (positiveEndChart inf ζ + (c, 0))) = Je inf ζ.2) ∧
    (∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      pathHamiltonian Ks Ks' (σ, ι z) =
          (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        pathHamiltonian Kt Kt' (σ, ι z) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) ∧
    (∀ z : ℝ × ℝ, R ≤ (positiveEndCoord inf z).1 →
      pathHamiltonian Ks Ks' (σ, ι (z + (c, 0))) =
          (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        pathHamiltonian Kt Kt' (σ, ι (z + (c, 0))) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) ∧
    (∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (pathAlmostComplex h₀ hJt hJt' (σ, ι z) (u z))
        (ω.perturbedFDeriv (fun w ↦ pathHamiltonian Ks Ks' (σ, ι w))
          (fun w ↦ pathHamiltonian Kt Kt' (σ, ι w)) u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
    (∀ z : ℝ × ℝ, R ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (pathAlmostComplex h₀ hJt hJt' (σ, ι (z + (c, 0))) (u (z + (c, 0))))
        (ω.perturbedFDeriv (fun w ↦ pathHamiltonian Ks Ks' (σ, ι w))
          (fun w ↦ pathHamiltonian Kt Kt' (σ, ι w)) u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V)) := by
  -- Where both sets of data agree, every member of the path is their common value.
  have hpath {w : ℝ × ℝ} (hJw : J (ι w) = J' (ι w)) (hsw : Ks (ι w) = Ks' (ι w))
      (htw : Kt (ι w) = Kt' (ι w)) :
      pathAlmostComplex h₀ hJt hJt' (σ, ι w) = J (ι w) ∧
        pathHamiltonian Ks Ks' (σ, ι w) = Ks (ι w) ∧
          pathHamiltonian Kt Kt' (σ, ι w) = Kt (ι w) :=
    ⟨funext fun y ↦ pathAlmostComplex_of_eq h₀ σ (congrFun hJw y), pathHamiltonian_of_eq σ hsw,
      pathHamiltonian_of_eq σ htw⟩
  -- Beyond the height `R` of an input end both sets of data are the end data.
  have hin {q : Puncture} (hq : q ≠ inf) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
      (hzR : R ≤ (positiveEndCoord q z).1) :
      pathAlmostComplex h₀ hJt hJt' (σ, ι z) = J (ι z) ∧
        pathHamiltonian Ks Ks' (σ, ι z) = Ks (ι z) ∧
          pathHamiltonian Kt Kt' (σ, ι z) = Kt (ι z) := by
    have hzc := positiveEndChart_positiveEndCoord_of_pos (hR.trans_le hzR)
    obtain ⟨hs, ht⟩ := hK q hq z hz (hR₁.trans hzR)
    obtain ⟨hs', ht'⟩ := hK' q hq z hz (hR₁'.trans hzR)
    refine hpath ?_ (hs.trans hs'.symm) (ht.trans ht'.symm)
    rw [← hzc, hJeq q hq _ (hR₁.trans hzR), hJeq' q hq _ (hR₁'.trans hzR)]
  -- Beyond the height `R` of the recentred output end both sets of data are the end data.
  have hout {z : ℝ × ℝ} (hzR : R ≤ (positiveEndCoord inf z).1) :
      pathAlmostComplex h₀ hJt hJt' (σ, ι (z + (c, 0))) = J (ι (z + (c, 0))) ∧
        pathHamiltonian Ks Ks' (σ, ι (z + (c, 0))) = Ks (ι (z + (c, 0))) ∧
          pathHamiltonian Kt Kt' (σ, ι (z + (c, 0))) = Kt (ι (z + (c, 0))) := by
    have hzc := positiveEndChart_positiveEndCoord_of_pos (hR.trans_le hzR)
    obtain ⟨hs, ht⟩ := hK_inf z (hR₁.trans hzR)
    obtain ⟨hs', ht'⟩ := hK_inf' z (hR₁'.trans hzR)
    refine hpath ?_ (hs.trans hs'.symm) (ht.trans ht'.symm)
    rw [← hzc, hJeq_inf _ (hR₁.trans hzR), hJeq_inf' _ (hR₁'.trans hzR)]
  refine ⟨fun q hq ζ hζ ↦ ?_, fun ζ hζ ↦ ?_, fun q hq z hz hzR ↦ ?_, fun z hzR ↦ ?_,
    fun q hq z hz hzR ↦ ?_, fun z hzR ↦ ?_⟩
  · rw [← hJeq q hq ζ (hR₁.trans hζ)]
    exact funext fun y ↦ pathAlmostComplex_of_eq h₀ σ
      (by rw [hJeq q hq ζ (hR₁.trans hζ), hJeq' q hq ζ (hR₁'.trans hζ)])
  · rw [← hJeq_inf ζ (hR₁.trans hζ)]
    exact funext fun y ↦ pathAlmostComplex_of_eq h₀ σ
      (by rw [hJeq_inf ζ (hR₁.trans hζ), hJeq_inf' ζ (hR₁'.trans hζ)])
  · rw [(hin hq hz hzR).2.1, (hin hq hz hzR).2.2]
    exact hK q hq z hz (hR₁.trans hzR)
  · rw [(hout hzR).2.1, (hout hzR).2.2]
    exact hK_inf z (hR₁.trans hzR)
  · obtain ⟨hJz, hs, ht⟩ := hin hq hz hzR
    rw [hJz, ω.perturbedFDeriv_congr u (Ks' := fun w ↦ Ks (ι w)) (Kt' := fun w ↦ Kt (ι w)) hs ht]
    exact hF q hq z hz (hR₁.trans hzR)
  · obtain ⟨hJz, hs, ht⟩ := hout hzR
    rw [hJz, ω.perturbedFDeriv_congr u (Ks' := fun w ↦ Ks (ι w)) (Kt' := fun w ↦ Kt (ι w)) hs ht]
    exact hF_inf z (hR₁.trans hzR)

/-- **Continuity of the operators along a family of data with fixed recentred end data.** Let
`(J_p, K_{s,p}, K_{t,p})`, for `p` in a subset `s` of a normed space `P`, be a family of Floer data
on `S` which beyond the height `R` of every end are the same end data: on the input ends, in the
positive end charts `φ'_q`, a `C¹` family `J_q(t)` and the pair-of-pants perturbation of period-one
Hamiltonians `H_q`, and on the output end the same, translated by `c` with `|c| ≤ 1`, in the
recentred chart `c + φ'_∞`. Suppose that the data are `C¹` (with `C²` Hamiltonians) jointly in the
parameter, the domain point and the target point along the graph of a map `u` which is `C¹` on
`S`, at every parameter of `s`, and that beyond the height `R` the map `u` solves the Floer
equation of every member, its loops in these end charts converging uniformly to loops `x_q`,
continuous on `[0, 1]`, with slice defects tending uniformly to zero. Then the realizations
`D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operators of the members depend
continuously on `p ∈ s` in the operator norm. -/
theorem continuousOn_floerConformalSobolevOperator_recentered_family (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {c : ℝ} (hc : |c| ≤ 1) {x : Puncture → ℝ → V}
    (hx : ∀ q, ContinuousOn (x q) (Icc 0 1)) {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : P × (ℝ × ℝ) → V → ℝ} {R : ℝ}
    (hJeq : ∀ p ∈ s, ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R ≤ ζ.1 →
      J (p, positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ p ∈ s, ∀ ζ : ℝ × ℝ, R ≤ ζ.1 →
      J (p, positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hK : ∀ p ∈ s, ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks (p, z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (p, z) = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf : ∀ p ∈ s, ∀ z : ℝ × ℝ, R ≤ (positiveEndCoord inf z).1 →
      Ks (p, z + (c, 0)) =
          (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (p, z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ p ∈ s, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun q : (P × (ℝ × ℝ)) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) ((p, z), u z))
    (hKs : ∀ p ∈ s, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) ((p, z), u z))
    (hKt : ∀ p ∈ s, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) ((p, z), u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF : ∀ p ∈ s, ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p, z) (u z))
        (ω.perturbedFDeriv (fun w ↦ Ks (p, w)) (fun w ↦ Kt (p, w)) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ p ∈ s, ∀ z : ℝ × ℝ, R ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p, z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv (fun w ↦ Ks (p, w)) (fun w ↦ Kt (p, w)) u (z + (c, 0)) :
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
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1)) :
    ContinuousOn (fun p ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (p, z)) (fun z ↦ Kt (p, z)) u) s := by
  -- The data change only over the compact truncation `S_{max R 0 + 1}`, a subset of `S`.
  have hR := preimage_truncation_subset_thricePuncturedSphereReal (max R 0 + 1)
  refine ω.continuousOn_floerConformalSobolevOperator_family
    isOpen_thricePuncturedSphereReal.measurableSet (isCompact_preimage_truncation (max R 0 + 1))
    (J := fun p y ↦ (J p y).toLinearMap.toContinuousLinearMap)
    (fun p hp z hz ↦ hJ p hp z (hR hz)) (fun p hp z hz ↦ hKs p hp z (hR hz))
    (fun p hp z hz ↦ hKt p hp z (hR hz)) (fun z hz ↦ hu z (hR hz))
    (fun z hz ↦ isWeight_cylindricalWeight.continuousOn.continuousAt
      (isOpen_thricePuncturedSphereReal.mem_nhds (hR hz)))
    (fun z hz ↦ isWeight_cylindricalWeight.pos _ (hR hz))
    (fun p hp p' hp' z hz hzK ↦ ?_) fun p hp ↦ ?_
  -- Off the truncation `S_{max R 0 + 1}` every member is the end data.
  · rcases exists_positiveEndChart_eq_or_positiveEndChart_inf_add_eq_of_notMem_truncation hc
      (le_max_right R 0) hz hzK with ⟨q, hq, ζ, hζ, rfl⟩ | ⟨ζ, hζ, rfl⟩
    · have hRζ : R ≤ ζ.1 := (le_max_left R 0).trans hζ.le
      have hRz : R ≤ (positiveEndCoord q (positiveEndChart q ζ)).1 := by
        rwa [fst_positiveEndCoord_positiveEndChart]
      obtain ⟨hs, ht⟩ := hK p hp q hq _ hz hRz
      obtain ⟨hs', ht'⟩ := hK p' hp' q hq _ hz hRz
      exact ⟨by rw [hJeq p hp q hq ζ hRζ, hJeq p' hp' q hq ζ hRζ], hs.trans hs'.symm,
        ht.trans ht'.symm⟩
    · have hRζ : R ≤ ζ.1 := (le_max_left R 0).trans hζ.le
      have hRz : R ≤ (positiveEndCoord inf (positiveEndChart inf ζ)).1 := by
        rwa [fst_positiveEndCoord_positiveEndChart]
      obtain ⟨hs, ht⟩ := hK_inf p hp _ hRz
      obtain ⟨hs', ht'⟩ := hK_inf p' hp' _ hRz
      exact ⟨by rw [hJeq_inf p hp ζ hRζ, hJeq_inf p' hp' ζ hRζ], hs.trans hs'.symm,
        ht.trans ht'.symm⟩
  · exact ω.memLp_floerConformalJetCoeff_of_recentered hH hHs hc hx hJe
      (J := fun z ↦ J (p, z)) (hJeq p hp) (hJeq_inf p hp) (hK p hp) (hK_inf p hp)
      (fun z hz ↦ (hJ p hp z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKs p hp z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKt p hp z hz).comp_prodMap_prodMk_right) hu (hF p hp) (hF_inf p hp) hux
      hux_inf hδ hδ_inf

/-- **The Fredholm property and the index along a family of data with a recentred output end.**
Let `(J_μ, K_{s,μ}, K_{t,μ})` be a family of Floer data on `S`, `C¹` (with `C²` Hamiltonians)
jointly in the parameter `μ`, the domain point and the target point along the graph of `u`,
compatible with `ω` along `u`, all equal to the same recentred end data beyond the height `R` of
every end, along which `u` solves the Floer equation and converges to nondegenerate orbits. If the
operator of the data at `μ = 0` is Fredholm, then so is the operator of the data at `μ = 1`, with
the same index. -/
private theorem isFredholm_and_index_eq_of_recentered_family (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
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
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ} {R : ℝ}
    (hJeq : ∀ μ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → J (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ μ (ζ : ℝ × ℝ), R ≤ ζ.1 → J (μ, positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hK : ∀ μ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks (μ, z) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (μ, z) = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf : ∀ μ (z : ℝ × ℝ), R ≤ (positiveEndCoord inf z).1 →
      Ks (μ, z + (c, 0)) =
          (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (μ, z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ μ, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs : ∀ μ, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) ((μ, z), u z))
    (hKt : ∀ μ, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) ((μ, z), u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hc : ∀ μ, ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J (μ, z) (u z)))
    (hF : ∀ μ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (μ, z) (u z))
        (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ μ (z : ℝ × ℝ), R ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (μ, z + (c, 0)) (u (z + (c, 0))))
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
    (h : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J (0, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (0, z))
        (fun z ↦ Kt (0, z)) u).IsFredholm) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J (1, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (1, z))
        (fun z ↦ Kt (1, z)) u).IsFredholm ∧
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J (1, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (1, z))
        (fun z ↦ Kt (1, z)) u).index =
        (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J (0, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (0, z))
        (fun z ↦ Kt (0, z)) u).index := by
  set S := thricePuncturedSphereReal
  -- The data at a fixed `μ` are regular along `u`: each is a slice of the family.
  have hJμ (μ : ℝ) (z : ℝ × ℝ) (hz : z ∈ S) : ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J (μ, p.1) p.2).toLinearMap.toContinuousLinearMap) (z, u z) :=
    (hJ μ z hz).comp_prodMap_prodMk_right
  have hKsμ (μ : ℝ) (z : ℝ × ℝ) (hz : z ∈ S) :
      ContDiffAt ℝ 2 (uncurry fun w ↦ Ks (μ, w)) (z, u z) :=
    (hKs μ z hz).comp_prodMap_prodMk_right
  have hKtμ (μ : ℝ) (z : ℝ × ℝ) (hz : z ∈ S) :
      ContDiffAt ℝ 2 (uncurry fun w ↦ Kt (μ, w)) (z, u z) :=
    (hKt μ z hz).comp_prodMap_prodMk_right
  -- The operators of the family.
  set T : ℝ → H1 V S cylindricalWeight →L[ℝ] Lp V 2 (volume.restrict S) := fun μ ↦
    ω.floerConformalSobolevOperator S cylindricalWeight
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (μ, z))
      (fun z ↦ Kt (μ, z)) u
  have hker (μ : ℝ) (_ : μ ∈ Icc (0 : ℝ) 1) : FiniteDimensional ℝ (T μ).ker :=
    ω.finiteDimensional_ker_floerConformalSobolevOperator_of_recentered hH hHs hc₀ hc₁ hX hx hnd
      hJe hJex (hJeq μ) (hJeq_inf μ) (hK μ) (hK_inf μ) (hJμ μ) (hKsμ μ) (hKtμ μ) hu (hc μ) (hF μ)
      (hF_inf μ) hux hux_inf hδ hδ_inf
  have hrange (μ : ℝ) (_ : μ ∈ Icc (0 : ℝ) 1) :
      IsClosed ((T μ).range : Set (Lp V 2 (volume.restrict S))) :=
    ω.isClosed_range_floerConformalSobolevOperator_of_recentered hH hHs hc₀ hc₁ hX hx hnd
      hJe hJex (hJeq μ) (hJeq_inf μ) (hK μ) (hK_inf μ) (hJμ μ) (hKsμ μ) (hKtμ μ) hu (hc μ) (hF μ)
      (hF_inf μ) hux hux_inf hδ hδ_inf
  have hT : ContinuousOn T (Icc 0 1) :=
    ω.continuousOn_floerConformalSobolevOperator_recentered_family hH hHs
      (abs_le.2 ⟨by linarith, hc₁⟩)
      (fun q ↦ continuous_iff_continuousAt.2 (fun t ↦ (hx q t).continuousAt) |>.continuousOn) hJe
      (fun μ _ ↦ hJeq μ) (fun μ _ ↦ hJeq_inf μ) (fun μ _ ↦ hK μ) (fun μ _ ↦ hK_inf μ)
      (fun μ _ ↦ hJ μ) (fun μ _ ↦ hKs μ) (fun μ _ ↦ hKt μ) hu (fun μ _ ↦ hF μ)
      (fun μ _ ↦ hF_inf μ) hux hux_inf hδ hδ_inf
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hFred (μ : ℝ) (hμ : μ ∈ Icc (0 : ℝ) 1) : (T μ).IsFredholm :=
    hT.isFredholm_of_isPreconnected hker hrange isPreconnected_Icc h0 h hμ
  exact ⟨hFred 1 h1, hT.index_eq_of_isPreconnected hFred isPreconnected_Icc h1 h0⟩

/-- The Fredholm property and the index pass from the data `(J, K_s, K_t)` to the data
`(J', K'_s, K'_t)` with the same recentred end data, along the path of data joining them. -/
private theorem isFredholm_and_index_eq_of_recentered_data (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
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
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ R₁' : ℝ}
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hJeq' : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf' : ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK' : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁' ≤ (positiveEndCoord q z).1 →
      Ks' z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf' : ∀ z : ℝ × ℝ, R₁' ≤ (positiveEndCoord inf z).1 →
      Ks' (z + (c, 0)) =
          (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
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
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv Ks Kt u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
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
    (h : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).IsFredholm ∧
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).index =
        (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index := by
  set S := thricePuncturedSphereReal
  set R := max (max R₁ R₁') 1
  have hR₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR₁' : R₁' ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  -- The path of data from `(J, K_s, K_t)` at `μ = 0` to `(J', K'_s, K'_t)` at `μ = 1`, in
  -- Cayley coordinates relative to a structure compatible with `ω`.
  have h₀ := hc (2, 0) (by norm_num [S, mem_thricePuncturedSphereReal_iff, Complex.ext_iff])
  -- Beyond the height `R` of an end, every member of the path is the end data.
  have hend := pathAlmostComplex_pathHamiltonian_eq_recentered_endData ω h₀ (ι := fun z ↦ z)
    hJt hJ't hR₁ hR₁' (zero_lt_one.trans_le (le_max_right _ _)) hJeq hJeq_inf hJeq' hJeq_inf' hK
    hK_inf hK' hK_inf' hF hF_inf
  have key := isFredholm_and_index_eq_of_recentered_family ω hH hHs hc₀ hc₁ hX hx hnd hJe hJex
    (J := pathAlmostComplex h₀ hJt hJ't) (Ks := pathHamiltonian Ks Ks')
    (Kt := pathHamiltonian Kt Kt') (R := R) (fun μ ↦ (hend μ).1) (fun μ ↦ (hend μ).2.1)
    (fun μ ↦ (hend μ).2.2.1) (fun μ ↦ (hend μ).2.2.2.1)
    (fun μ z hz ↦ contDiffAt_pathAlmostComplex h₀ hJt hJ't (p := (μ, z)) (hJ z hz) (hJ' z hz))
    (fun μ z hz ↦ contDiffAt_pathHamiltonian (p := (μ, z)) (hKs z hz) (hKs' z hz))
    (fun μ z hz ↦ contDiffAt_pathHamiltonian (p := (μ, z)) (hKt z hz) (hKt' z hz)) hu
    (fun μ z hz ↦ compatible_pathAlmostComplex h₀ (hc z hz) (hc' z hz))
    (fun μ ↦ (hend μ).2.2.2.2.1) (fun μ ↦ (hend μ).2.2.2.2.2) hux hux_inf hδ hδ_inf
    (by simpa only [pathAlmostComplex_zero, pathHamiltonian_zero] using h)
  simpa only [pathAlmostComplex_zero, pathAlmostComplex_one, pathHamiltonian_zero,
    pathHamiltonian_one] using key

/-- **The Fredholm property of the linearized operator with a recentred output end does not depend
on the data over the core.** Let `H_q` be jointly `C²` period-one Hamiltonians on the three ends of
`S = ℂ ∖ {0, 1}`, on a finite-dimensional symplectic inner product space `(V, ω)`, let
`0 ≤ c ≤ 1`, and let `J_q(t)` be a `C¹` family of almost complex structures for each end `q`. Let
`(J, K_s, K_t)` and `(J', K'_s, K'_t)` be Floer data on `S` with `ω`-tame almost complex
structures, `C¹` (with `C²` Hamiltonians) along the graph of a map `u` which is `C¹` on `S`, and
`ω`-compatible along it. Suppose that beyond the heights `R₁` and `R₁'` both sets of data are the
end data: on the input ends, in the positive end charts `φ'_q`, the structures `J_q(t)` and the
pair-of-pants perturbation of `H`, and on the output end the same, translated by `c`, in the end
chart `c + φ'_∞` recentred at `c`. The members of the input-exchange family
`TauCeti.Floer.exchangePerturbation` are such data. Suppose also that beyond the height `R₁` the
map `u` solves the Floer equation, and that its loops in these end charts converge uniformly to a
nondegenerate one-periodic orbit `x_q` of the end-chart Hamiltonian
`TauCeti.Floer.positiveEndHamiltonian`, along which `J_q` is compatible, with slice defects tending
uniformly to zero. Then the realization `D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer
operator of the first data is Fredholm if and only if that of the second data is. -/
theorem isFredholm_floerConformalSobolevOperator_iff_of_recentered_data (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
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
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ R₁' : ℝ}
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hJeq' : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf' : ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK' : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁' ≤ (positiveEndCoord q z).1 →
      Ks' z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf' : ∀ z : ℝ × ℝ, R₁' ≤ (positiveEndCoord inf z).1 →
      Ks' (z + (c, 0)) =
          (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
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
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv Ks Kt u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, q ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : ∀ q, q ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ↔
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).IsFredholm := by
  refine ⟨fun h ↦ (isFredholm_and_index_eq_of_recentered_data ω hH hHs hc₀ hc₁ hX hx hnd hJe
    hJex hJeq hJeq_inf hJeq' hJeq_inf' hK hK_inf hK' hK_inf' hJ hJ' hKs hKt hKs' hKt' hJt hJ't hc
    hc' hu hF hF_inf hux hux_inf hδ hδ_inf h).1, fun h ↦ ?_⟩
  -- Beyond the height `max R₁ R₁'` of an end the two sets of data agree, so `u` solves the
  -- Floer equation of the second data there.
  have hmax : 0 < max (max R₁ R₁') 1 := zero_lt_one.trans_le (le_max_right _ _)
  set R := max (max R₁ R₁') 1
  have hR₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR₁' : R₁' ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hF' : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' z (u z))
        (ω.perturbedFDeriv Ks' Kt' u z : ℝ × ℝ →ₗ[ℝ] V) := fun q hq z hz hzR ↦ by
    have hzc := positiveEndChart_positiveEndCoord_of_pos (hmax.trans_le hzR)
    obtain ⟨hs, ht⟩ := hK q hq z hz (hR₁.trans hzR)
    obtain ⟨hs', ht'⟩ := hK' q hq z hz (hR₁'.trans hzR)
    have hJz : J' z = J z := by
      rw [← hzc, hJeq q hq _ (hR₁.trans hzR), hJeq' q hq _ (hR₁'.trans hzR)]
    rw [hJz, ω.perturbedFDeriv_congr u (hs'.trans hs.symm) (ht'.trans ht.symm)]
    exact hF q hq z hz (hR₁.trans hzR)
  have hF_inf' : ∀ z : ℝ × ℝ, R ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv Ks' Kt' u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V) := fun z hzR ↦ by
    have hzc := positiveEndChart_positiveEndCoord_of_pos (hmax.trans_le hzR)
    obtain ⟨hs, ht⟩ := hK_inf z (hR₁.trans hzR)
    obtain ⟨hs', ht'⟩ := hK_inf' z (hR₁'.trans hzR)
    have hJz : J' (z + (c, 0)) = J (z + (c, 0)) := by
      rw [← hzc, hJeq_inf _ (hR₁.trans hzR), hJeq_inf' _ (hR₁'.trans hzR)]
    rw [hJz, ω.perturbedFDeriv_congr u (hs'.trans hs.symm) (ht'.trans ht.symm)]
    exact hF_inf z (hR₁.trans hzR)
  exact (isFredholm_and_index_eq_of_recentered_data ω hH hHs hc₀ hc₁ hX hx hnd hJe hJex
    (fun q hq ζ hζ ↦ hJeq' q hq ζ (hR₁'.trans hζ)) (fun ζ hζ ↦ hJeq_inf' ζ (hR₁'.trans hζ)) hJeq
    hJeq_inf (fun q hq z hz hzR ↦ hK' q hq z hz (hR₁'.trans hzR))
    (fun z hzR ↦ hK_inf' z (hR₁'.trans hzR)) hK hK_inf hJ' hJ hKs' hKt' hKs hKt hJ't hJt hc' hc hu
    hF' hF_inf' hux hux_inf hδ hδ_inf h).1

/-- **The index of the linearized operator with a recentred output end does not depend on the data
over the core.** Under the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_recentered_data`, if the
realization `D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operator of the first data is
Fredholm, then that of the second data has the same index. In particular the index of the
linearized operator of a member `TauCeti.Floer.exchangePerturbation H c` of the input-exchange
family depends only on its end data. -/
theorem index_floerConformalSobolevOperator_eq_of_recentered_data (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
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
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ R₁' : ℝ}
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hJeq' : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf' : ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK' : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁' ≤ (positiveEndCoord q z).1 →
      Ks' z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf' : ∀ z : ℝ × ℝ, R₁' ≤ (positiveEndCoord inf z).1 →
      Ks' (z + (c, 0)) =
          (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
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
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv Ks Kt u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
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
    (h : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).index =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index :=
  (isFredholm_and_index_eq_of_recentered_data ω hH hHs hc₀ hc₁ hX hx hnd hJe hJex hJeq hJeq_inf
    hJeq' hJeq_inf' hK hK_inf hK' hK_inf' hJ hJ' hKs hKt hKs' hKt' hJt hJ't hc hc' hu hF hF_inf hux
    hux_inf hδ hδ_inf h).2

end TauCeti.SymplecticForm
