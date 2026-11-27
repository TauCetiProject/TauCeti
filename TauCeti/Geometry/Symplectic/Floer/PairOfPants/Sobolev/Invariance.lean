/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Path
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Family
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
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pairOfPants_data`). So the
Fredholm property and the index of the pair-of-pants operator only depend on the data on the ends,
and they may be computed for any convenient choice of the data over the core.

This is the pair-of-pants counterpart of the invariance under the data for cylinders
(`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical_data`), and the proof follows
the same route. The two sets of data are joined by the path of data `(J_μ, K_{s,μ}, K_{t,μ})`,
`0 ≤ μ ≤ 1`, whose almost complex structures run along the path of Cayley coordinates relative to a
fixed compatible structure (`TauCeti.Floer.pathAlmostComplex`) and whose Hamiltonians run
along the segment (`TauCeti.Floer.pathHamiltonian`). Every `J_μ` is compatible along
`u`, and where the two sets of data agree, in particular on the ends, so does every member of the
path. Far out on the ends every member of the path of data is the end data
(`TauCeti.SymplecticForm.pathAlmostComplex_pathHamiltonian_eq_pairOfPants_endData`). So the path is
a family of data with fixed end Hamiltonians, along which the Fredholm property and the index are
constant (`isFredholm_floerConformalSobolevOperator_and_index_eq_of_pairOfPants_family` in the
namespace `TauCeti.SymplecticForm`).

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

omit [FiniteDimensional ℝ V] in
/-- Two sets of data equal to the same end data `J_q(t)` beyond the heights `R₁` and `R₁'` of the
ends agree at every point of `S` beyond the height `max R₁ R₁'` of some end. -/
private theorem eq_of_max_le_fst_positiveEndCoord {J J' : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ R₁' : ℝ}
    (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq' : ∀ q (ζ : ℝ × ℝ), R₁' ≤ ζ.1 → J' (positiveEndChart q ζ) = Je q ζ.2)
    {q : Puncture} {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hR : max R₁ R₁' ≤ (positiveEndCoord q z).1) : J z = J' z := by
  rw [← positiveEndChart_positiveEndCoord q
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q),
    hJeq q _ ((le_max_left _ _).trans hR), hJeq' q _ ((le_max_right _ _).trans hR)]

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
  -- Beyond the height `R` both sets of data are the end data, hence so is the path between them.
  have hend {q : Puncture} {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
      (hzR : R ≤ (positiveEndCoord q z).1) :
      pathAlmostComplex h₀ hJt hJt' (σ, ι z) = J (ι z) ∧
        pathHamiltonian Ks Ks' (σ, ι z) = Ks (ι z) ∧
          pathHamiltonian Kt Kt' (σ, ι z) = Kt (ι z) := by
    have hJz := eq_of_max_le_fst_positiveEndCoord (J := fun w ↦ J (ι w)) (J' := fun w ↦ J' (ι w))
      hJeq hJeq' hz ((max_le hR₁ hR₁').trans hzR)
    obtain ⟨hs, ht⟩ := hK q z hz (hR₁.trans hzR)
    obtain ⟨hs', ht'⟩ := hK' q z hz (hR₁'.trans hzR)
    exact ⟨funext fun y ↦ pathAlmostComplex_of_eq h₀ σ (congrFun hJz y),
      pathHamiltonian_of_eq σ (hs.trans hs'.symm), pathHamiltonian_of_eq σ (ht.trans ht'.symm)⟩
  refine ⟨fun q ζ hζ ↦ ?_, fun q z hz hzR ↦ ?_, fun q z hz hzR ↦ ?_⟩
  · have hz := positiveEndChart_mem_thricePuncturedSphereReal (q := q) (hR.trans_le hζ)
    rw [(hend hz (by rw [fst_positiveEndCoord_positiveEndChart]; exact hζ)).1,
      hJeq q ζ (hR₁.trans hζ)]
  · rw [(hend hz hzR).2.1, (hend hz hzR).2.2]
    exact hK q z hz (hR₁.trans hzR)
  · obtain ⟨hJz, hs, ht⟩ := hend hz hzR
    rw [hJz, ω.perturbedFDeriv_congr u (Ks' := fun w ↦ Ks (ι w)) (Kt' := fun w ↦ Kt (ι w)) hs ht]
    exact hF q z hz (hR₁.trans hzR)

/-- The Fredholm property and the index pass from the data `(J, K_s, K_t)` to the data
`(J', K'_s, K'_t)` with the same end data, along the path of data joining them. -/
private theorem isFredholm_and_index_eq_of_pairOfPants_data (ω : SymplecticForm V)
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
  have hend := pathAlmostComplex_pathHamiltonian_eq_pairOfPants_endData ω h₀ (ι := fun z ↦ z)
    hJt hJ't hR₁ hR₁'
    (zero_lt_one.trans_le (le_max_right _ _)) hJeq hJeq' hK hK' hF
  -- The path is a family of data whose end Hamiltonians do not move.
  have key := isFredholm_floerConformalSobolevOperator_and_index_eq_of_pairOfPants_family ω
    isPreconnected_univ (mem_univ 0) (mem_univ 1) (H := fun _ ↦ H) (fun _ _ ↦ hH)
    (fun q ↦ (hHs q).comp contDiff_snd) (fun _ _ ↦ hX) (fun _ _ ↦ hx) (fun _ _ ↦ hnd) hJe hJex
    (J := pathAlmostComplex h₀ hJt hJ't) (Ks := pathHamiltonian Ks Ks')
    (Kt := pathHamiltonian Kt Kt') (R := R) (fun μ _ ↦ (hend μ).1) (fun μ _ ↦ (hend μ).2.1)
    (fun μ _ z hz ↦ contDiffAt_pathAlmostComplex h₀ hJt hJ't (p := (μ, z)) (hJ z hz) (hJ' z hz))
    (fun μ _ z hz ↦ contDiffAt_pathHamiltonian (p := (μ, z)) (hKs z hz) (hKs' z hz))
    (fun μ _ z hz ↦ contDiffAt_pathHamiltonian (p := (μ, z)) (hKt z hz) (hKt' z hz)) hu
    (fun μ _ z hz ↦ compatible_pathAlmostComplex h₀ (hc z hz) (hc' z hz))
    (fun μ _ ↦ (hend μ).2.2) hux hδ
    (by simpa only [pathAlmostComplex_zero, pathHamiltonian_zero] using h)
  simpa only [pathAlmostComplex_zero, pathAlmostComplex_one, pathHamiltonian_zero,
    pathHamiltonian_one] using key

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
  refine ⟨fun h ↦ (isFredholm_and_index_eq_of_pairOfPants_data ω hH hHs hX hx hnd hJe hJex hJeq
    hJeq' hK hK' hJ hJ' hKs hKt hKs' hKt' hJt hJ't hc hc' hu hF hux hδ h).1, fun h ↦ ?_⟩
  -- Beyond the height `max R₁ R₁'` of an end the two sets of data agree, so `u` solves the
  -- Floer equation of the second data there.
  have hF' : ∀ q, ∀ z ∈ thricePuncturedSphereReal, max R₁ R₁' ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' z (u z))
        (ω.perturbedFDeriv Ks' Kt' u z : ℝ × ℝ →ₗ[ℝ] V) := fun q z hz hzR ↦ by
    obtain ⟨hs, ht⟩ := hK q z hz ((le_max_left _ _).trans hzR)
    obtain ⟨hs', ht'⟩ := hK' q z hz ((le_max_right _ _).trans hzR)
    rw [← eq_of_max_le_fst_positiveEndCoord hJeq hJeq' hz hzR,
      ω.perturbedFDeriv_congr u (hs'.trans hs.symm) (ht'.trans ht.symm)]
    exact hF q z hz ((le_max_left _ _).trans hzR)
  exact (isFredholm_and_index_eq_of_pairOfPants_data ω hH hHs hX hx hnd hJe hJex
    (fun q ζ hζ ↦ hJeq' q ζ ((le_max_right _ _).trans hζ)) hJeq
    (fun q z hz hzR ↦ hK' q z hz ((le_max_right _ _).trans hzR)) hK hJ' hJ hKs' hKt' hKs hKt hJ't
    hJt hc' hc hu hF' hux hδ h).1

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
  (isFredholm_and_index_eq_of_pairOfPants_data ω hH hHs hX hx hnd hJe hJex hJeq hJeq' hK hK' hJ hJ'
    hKs hKt hKs' hKt' hJt hJ't hc hc' hu hF hux hδ h).2

end TauCeti.SymplecticForm
