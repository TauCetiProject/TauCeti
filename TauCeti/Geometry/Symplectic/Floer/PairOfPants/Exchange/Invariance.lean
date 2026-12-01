/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Path
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Fredholm.SemiFredholm
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output

/-!
# The index of the operator with a recentred output end does not depend on the core data or map

The input-exchange family `K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on the pair
of pants `S = ℂ ∖ {0, 1}` is the pair-of-pants datum far out on the two input ends, and on the
output end it is the pair-of-pants datum translated by `c`: it is `H_∞(t) dt` in the end chart
`c + φ'_∞` recentred at `c`. Let `u` be a `C¹` map on `S` into a finite-dimensional symplectic inner
product space `(V, ω)`, and let `(J, K_s, K_t)` and `(J', K'_s, K'_t)` be two sets of Floer data on
`S` with the same such end data beyond some height of every end: in the positive end charts `φ'_q`
of the input ends and in the recentred chart `c + φ'_∞` of the output end, both are a `C¹` family
`J_q(t)` of almost complex structures, compatible along the limit orbits `x_q`, together with the
pair-of-pants perturbation of the same period-one Hamiltonians `H_q` (translated by `c` on the
output end). Suppose that `u` solves the Floer equation of the first data there and converges, in
these end charts, to nondegenerate one-periodic orbits `x_q`. Over the compact core of `S` the two
sets of data are arbitrary: `ω`-tame almost complex structures, compatible with `ω` along the graph
of `u`, and `C¹` (with `C²` Hamiltonians) along it.

This file proves that the realizations `D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer
operators of the two sets of data (`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the
cylindrical weight) are Fredholm together
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_recentered_data`), and then
have the same index
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_recentered_data`). So the index
of the linearized operator along a member of the input-exchange family only depends on the data on
the ends, and it may be computed for any convenient choice of the data over the core. For a complex
inner product space whose symplectic form is `Im ⟪·, ·⟫`, under the stronger regularity hypotheses
of `TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_recentered` (`C³`
Hamiltonians, periodic orbits `x_q`, and `J_q` of class `C²` in `t` along `x_q`), these operators
are Fredholm.

The same holds for the map over the core. Let `u'` be a map equal to `u` beyond some height of the
input ends and of the recentred output end, with `u' - u` of class `C³` on `S`, along which the
data are regular and `J` is compatible with `ω`; it need not solve the Floer equation over the
core. Then `D_{u'}` is Fredholm exactly when `D_u` is
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_recentered_map`), and
then with the same index
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_recentered_map`). So the
Fredholm property and the index along a member of the input-exchange family only depend on the
data and the map on the ends.

For `c = 0` these are the invariance of the pair-of-pants operator under the data and the map over
the core (`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pairOfPants_data`,
`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pairOfPants_map`), which are
derived from them. The two sets of data are joined by the path of data `(J_μ, K_{s,μ}, K_{t,μ})`,
`0 ≤ μ ≤ 1`, whose almost complex structures run along the path of Cayley coordinates relative to a
fixed compatible structure (`TauCeti.Floer.pathAlmostComplex`) and whose Hamiltonians run along the
segment (`TauCeti.Floer.pathHamiltonian`). Where the two sets of data agree, in particular far out
on the ends, so does every member of the path, so every member has the same end data, and its
operator has finite-dimensional kernel and closed range
(`TauCeti.SymplecticForm.finiteDimensional_ker_floerConformalSobolevOperator_of_recentered`,
`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_of_recentered`). A point of
`S` outside the truncation `S_{T+1}` lies beyond the height `T` of an input end or of the recentred
output end
(`exists_lt_fst_positiveEndCoord_or_eq_positiveEndChart_inf_add_of_notMem_truncation`),
so the members agree outside a compact truncation, and their operators depend continuously on `μ`
(`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_family`). Along a continuous
path of operators with finite-dimensional kernel and closed range the Fredholm property and the
index are constant (`ContinuousOn.isFredholm_of_isPreconnected`,
`ContinuousOn.index_eq_of_isPreconnected`).

The two steps of this argument hold more generally. The continuity holds along every family of data
with fixed end data, parametrized by a subset of a normed space, that is jointly `C¹` (with `C²`
Hamiltonians) along the graph of `u`, where `u` solves the Floer equation of every member on the
ends and its loops converge uniformly along them, with slice defects tending to zero
(`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_of_recentered_family`). Far out
on the ends every member of the path of data between two sets of data read along any map
`ι : ℝ × ℝ → Z` is the end data
(`TauCeti.SymplecticForm.pathAlmostComplex_pathHamiltonian_eq_recentered_endData`). For `c = 0`
these are the corresponding steps for the pair-of-pants data: a pair-of-pants hypothesis beyond the
height `R` of every end gives the matching hypotheses at `c = 0` beyond the height `max R 1`
(`TauCeti.Floer.forall_positiveEndChart_eq_recentered_zero`,
`TauCeti.Floer.forall_eq_and_eq_recentered_zero`,
`TauCeti.Floer.forall_positiveEndCoord_recentered_zero`,
`TauCeti.Floer.tendstoUniformlyOn_positiveEndChart_recentered_zero`,
`TauCeti.Floer.tendstoUniformlyOn_sliceDefect_recentered_zero`).

Moving the map is moving the data. With `d = u' - u`, the operator along `u'` is the operator along
`u` of the data `J(z, y + d(z))`, `K_s(z, y + d(z))` and `K_t(z, y + d(z)) - ω(∂t d(z), y)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_pairOfPants_fun_add_eq_comp_add_right`):
the target point is moved by `d(z)`, and the linear correction of `K_t`, whose Hamiltonian vector
field is `-∂t d(z)`, keeps the slice defect `∂t u - X_{K_t}(u)` of the moved map. These data are as
regular along `u` as the original data along `u'`, the correction being `C²` because `d` is `C³`
(`TauCeti.SymplecticForm.contDiffAt_apply_clm_apply`). Where `d` vanishes beyond some height of an
input end or of the recentred output end, so does its derivative
(`TauCeti.Floer.eq_zero_and_fderiv_eq_zero_of_lt_fst_positiveEndCoord`,
`TauCeti.Floer.eq_zero_and_fderiv_eq_zero_of_lt_fst_positiveEndCoord_inf_add`), and there the
moved data are the original ones; so the invariance under the data gives the invariance under the
map.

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
open scoped ENNReal NNReal Manifold

/-! ### Pair-of-pants end hypotheses are recentred end hypotheses at `c = 0`

A hypothesis on all three ends beyond the height `R` gives the matching hypotheses of the
input-exchange family at `c = 0` beyond the positive height `max R 1`: on the input ends, and on
the output end read in the end chart `φ'_∞ + (0, 0)`. -/

namespace TauCeti.Floer

/-- A function on the plane equal to end data `g_q(t)` beyond the height `R` of every positive end
chart `φ'_q` is equal to them beyond the height `max R 1` on the input ends and on the output end
read in the end chart `φ'_∞ + (0, 0)` recentred at `0`. -/
theorem forall_positiveEndChart_eq_recentered_zero {β : Type*} {f : ℝ × ℝ → β}
    {g : Puncture → ℝ → β} {R : ℝ}
    (h : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → f (positiveEndChart q ζ) = g q ζ.2) :
    (∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, max R 1 ≤ ζ.1 → f (positiveEndChart q ζ) = g q ζ.2) ∧
      ∀ ζ : ℝ × ℝ, max R 1 ≤ ζ.1 → f (positiveEndChart inf ζ + (0, 0)) = g inf ζ.2 :=
  ⟨fun q _ ζ hζ ↦ h q ζ (le_of_max_le_left hζ), fun ζ hζ ↦ by
    simpa only [Prod.mk_zero_zero, add_zero] using h inf ζ (le_of_max_le_left hζ)⟩

/-- A property of the points of `S` beyond the height `R` of every end holds beyond the height
`max R 1` on the input ends and, on the output end, at every point `z + (0, 0)` with `z` beyond the
height `max R 1`; such a point `z` lies in `S`. -/
theorem forall_positiveEndCoord_recentered_zero {P : ℝ × ℝ → Prop} {R : ℝ}
    (h : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 → P z) :
    (∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, max R 1 ≤ (positiveEndCoord q z).1 → P z) ∧
      ∀ z : ℝ × ℝ, max R 1 ≤ (positiveEndCoord inf z).1 → P (z + (0, 0)) :=
  ⟨fun q _ z hz hzR ↦ h q z hz (le_of_max_le_left hzR), fun z hzR ↦ by
    simpa only [Prod.mk_zero_zero, add_zero] using h inf z
      (mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord
        (one_pos.trans_le (le_of_max_le_right hzR)))
      (le_of_max_le_left hzR)⟩

/-- Two functions on the plane equal to the functions `Φ_s`, `Φ_t` at the points of `S` beyond the
height `R` of every end are equal to them beyond the height `max R 1` on the input ends and, on the
output end, at `z + (0, 0)` equal to them at every `z` beyond the height `max R 1`. -/
theorem forall_eq_and_eq_recentered_zero {β : Type*} {Ks Kt Φs Φt : ℝ × ℝ → β} {R : ℝ}
    (h : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = Φs z ∧ Kt z = Φt z) :
    (∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, max R 1 ≤ (positiveEndCoord q z).1 →
      Ks z = Φs z ∧ Kt z = Φt z) ∧
      ∀ z : ℝ × ℝ, max R 1 ≤ (positiveEndCoord inf z).1 →
        Ks (z + (0, 0)) = Φs z ∧ Kt (z + (0, 0)) = Φt z := by
  refine ⟨(forall_positiveEndCoord_recentered_zero h).1, fun z hzR ↦ ?_⟩
  simpa only [Prod.mk_zero_zero, add_zero] using (forall_positiveEndCoord_recentered_zero h).2 z hzR

/-- If the loops of a map in the positive end chart `φ'_q` of every end converge uniformly to `x_q`,
then so do they on the input ends and, on the output end, in the end chart `φ'_∞ + (0, 0)`. -/
theorem tendstoUniformlyOn_positiveEndChart_recentered_zero {β : Type*} [UniformSpace β]
    {u : ℝ × ℝ → β} {x : Puncture → ℝ → β}
    (h : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1)) :
    (∀ q, q ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop (Icc 0 1)) ∧
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (0, 0))) (x inf) atTop
        (Icc 0 1) :=
  ⟨fun q _ ↦ h q, by simpa only [Prod.mk_zero_zero, add_zero] using h inf⟩

/-- If the slice defects of a map read in the positive end chart `φ'_q` of every end, for vector
fields `X_q`, tend uniformly to zero, then so do they on the input ends and, on the output end, read
in the end chart `φ'_∞ + (0, 0)`. -/
theorem tendstoUniformlyOn_sliceDefect_recentered_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {X : Puncture → ℝ → V → V} {u : ℝ × ℝ → V}
    (h : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect (X q) (u ∘ positiveEndChart q) (s, t)) 0
      atTop (Icc 0 1)) :
    (∀ q, q ≠ inf → TendstoUniformlyOn
      (fun s t ↦ sliceDefect (X q) (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1)) ∧
      TendstoUniformlyOn (fun s t ↦ sliceDefect (X inf)
        (fun ζ ↦ u (positiveEndChart inf ζ + (0, 0))) (s, t)) 0 atTop (Icc 0 1) :=
  ⟨fun q _ ↦ h q, by simpa only [Prod.mk_zero_zero, add_zero, Function.comp_def] using h inf⟩

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Beyond a positive height `R ≥ R₁, R₁'` of an input end, and of the output end recentred at
`c`, two sets of data that are the same end data beyond the heights `R₁` and `R₁'` agree. -/
private theorem eq_of_recentered_endData {c : ℝ} {H : Puncture → ℝ → V → ℝ}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ R₁' R : ℝ} (hR₁ : R₁ ≤ R)
    (hR₁' : R₁' ≤ R) (hR : 0 < R)
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hJeq' : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq'_inf : ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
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
    (hK'_inf : ∀ z : ℝ × ℝ, R₁' ≤ (positiveEndCoord inf z).1 →
      Ks' (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) :
    (∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      J z = J' z ∧ Ks z = Ks' z ∧ Kt z = Kt' z) ∧
    ∀ z : ℝ × ℝ, R ≤ (positiveEndCoord inf z).1 →
      J (z + (c, 0)) = J' (z + (c, 0)) ∧ Ks (z + (c, 0)) = Ks' (z + (c, 0)) ∧
        Kt (z + (c, 0)) = Kt' (z + (c, 0)) := by
  -- Beyond a positive height of an end `q`, a point is that point of the end chart `φ'_q`.
  have hchart {q : Puncture} {z : ℝ × ℝ} (hzR : R ≤ (positiveEndCoord q z).1) :=
    positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord (hR.trans_le hzR)
  refine ⟨fun q hq z hz hzR ↦ ?_, fun z hzR ↦ ?_⟩
  · obtain ⟨hs, ht⟩ := hK q hq z hz (hR₁.trans hzR)
    obtain ⟨hs', ht'⟩ := hK' q hq z hz (hR₁'.trans hzR)
    refine ⟨?_, hs.trans hs'.symm, ht.trans ht'.symm⟩
    rw [← hchart hzR, hJeq q hq _ (hR₁.trans hzR), hJeq' q hq _ (hR₁'.trans hzR)]
  · obtain ⟨hs, ht⟩ := hK_inf z (hR₁.trans hzR)
    obtain ⟨hs', ht'⟩ := hK'_inf z (hR₁'.trans hzR)
    refine ⟨?_, hs.trans hs'.symm, ht.trans ht'.symm⟩
    rw [← hchart hzR, hJeq_inf _ (hR₁.trans hzR), hJeq'_inf _ (hR₁'.trans hzR)]

/-- **Far out on the ends, the path of data between two sets of data with the same end data, the
output end recentred at `c`, is that end data.** Let `(J, K_s, K_t)` and `(J', K'_s, K'_t)` be data
on a space `Z`, read on `S` along a map `ι : ℝ × ℝ → Z`, for instance the identity or the slice
`w ↦ (p, w)` of a family of data. If beyond the heights `R₁` and `R₁'` of every end the data read
along `ι` are the end data, a `C¹` family `J_q(t)` in the positive end charts `φ'_q` of the input
ends and in the end chart `c + φ'_∞` of the output end recentred at `c`, together with the
pair-of-pants perturbation of `H` (translated by `c` on the output end), then beyond every positive
height `R ≥ R₁, R₁'` so is every member `σ` of the path of data between them
(`TauCeti.Floer.pathAlmostComplex`, `TauCeti.Floer.pathHamiltonian`), read along `ι`, and `u`
solves its Floer equation there when it solves that of `(J, K_s, K_t)`. -/
theorem pathAlmostComplex_pathHamiltonian_eq_recentered_endData
    {J₀ : AlmostComplexStructure V} (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) {c : ℝ}
    {H : Puncture → ℝ → V → ℝ} {Je : Puncture → ℝ → V → AlmostComplexStructure V} {Z : Type*}
    {ι : ℝ × ℝ → Z} {J J' : Z → V → AlmostComplexStructure V} (hJt : ∀ z y, ω.Tames (J z y))
    (hJt' : ∀ z y, ω.Tames (J' z y)) {Ks Kt Ks' Kt' : Z → V → ℝ} {R₁ R₁' R : ℝ}
    (hR₁ : R₁ ≤ R) (hR₁' : R₁' ≤ R) (hR : 0 < R) {u : ℝ × ℝ → V}
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (ι (positiveEndChart q ζ)) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (ι (positiveEndChart inf ζ + (c, 0))) = Je inf ζ.2)
    (hJeq' : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (ι (positiveEndChart q ζ)) = Je q ζ.2)
    (hJeq'_inf : ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 →
      J' (ι (positiveEndChart inf ζ + (c, 0))) = Je inf ζ.2)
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
    (hK'_inf : ∀ z : ℝ × ℝ, R₁' ≤ (positiveEndCoord inf z).1 →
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
    ∀ z : ℝ × ℝ, R ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (pathAlmostComplex h₀ hJt hJt' (σ, ι (z + (c, 0))) (u (z + (c, 0))))
        (ω.perturbedFDeriv (fun w ↦ pathHamiltonian Ks Ks' (σ, ι w))
          (fun w ↦ pathHamiltonian Kt Kt' (σ, ι w)) u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V) := by
  -- Beyond the height `R` both sets of data are the end data, hence so is the path between them.
  obtain ⟨hin, hout⟩ := eq_of_recentered_endData (J := fun w ↦ J (ι w)) (J' := fun w ↦ J' (ι w))
    (Ks := fun w ↦ Ks (ι w)) (Kt := fun w ↦ Kt (ι w)) (Ks' := fun w ↦ Ks' (ι w))
    (Kt' := fun w ↦ Kt' (ι w)) hR₁ hR₁' hR hJeq hJeq_inf hJeq' hJeq'_inf hK hK_inf hK' hK'_inf
  have hpath {w : Z} (hw : J w = J' w ∧ Ks w = Ks' w ∧ Kt w = Kt' w) :
      pathAlmostComplex h₀ hJt hJt' (σ, w) = J w ∧ pathHamiltonian Ks Ks' (σ, w) = Ks w ∧
        pathHamiltonian Kt Kt' (σ, w) = Kt w :=
    ⟨pathAlmostComplex_eq_of_eqOn h₀ (Set.eqOn_singleton.2 hw.1) σ rfl,
      pathHamiltonian_of_eq σ hw.2.1, pathHamiltonian_of_eq σ hw.2.2⟩
  refine ⟨fun q hq ζ hζ ↦ ?_, fun ζ hζ ↦ ?_, fun q hq z hz hzR ↦ ?_, fun z hzR ↦ ?_,
    fun q hq z hz hzR ↦ ?_, fun z hzR ↦ ?_⟩
  · have hzR : R ≤ (positiveEndCoord q (positiveEndChart q ζ)).1 := by
      rwa [fst_positiveEndCoord_positiveEndChart]
    rw [(hpath (hin q hq _ (positiveEndChart_mem_thricePuncturedSphereReal (hR.trans_le hζ))
      hzR)).1, hJeq q hq ζ (hR₁.trans hζ)]
  · have hzR : R ≤ (positiveEndCoord inf (positiveEndChart inf ζ)).1 := by
      rwa [fst_positiveEndCoord_positiveEndChart]
    rw [(hpath (hout _ hzR)).1, hJeq_inf ζ (hR₁.trans hζ)]
  · rw [(hpath (hin q hq z hz hzR)).2.1, (hpath (hin q hq z hz hzR)).2.2]
    exact hK q hq z hz (hR₁.trans hzR)
  · rw [(hpath (hout z hzR)).2.1, (hpath (hout z hzR)).2.2]
    exact hK_inf z (hR₁.trans hzR)
  · obtain ⟨hJz, hsz, htz⟩ := hpath (hin q hq z hz hzR)
    rw [hJz, ω.perturbedFDeriv_congr u (Ks' := fun w ↦ Ks (ι w)) (Kt' := fun w ↦ Kt (ι w)) hsz htz]
    exact hF q hq z hz (hR₁.trans hzR)
  · obtain ⟨hJz, hsz, htz⟩ := hpath (hout z hzR)
    rw [hJz, ω.perturbedFDeriv_congr u (Ks' := fun w ↦ Ks (ι w)) (Kt' := fun w ↦ Kt (ι w)) hsz htz]
    exact hF_inf z (hR₁.trans hzR)

/-- **Continuity of the operators along a family of data with a recentred output end.** Let
`(J_p, K_{s,p}, K_{t,p})`, for `p` in a subset `s` of a normed space `P`, be a family of Floer data
on `S`, `C¹` (with `C²` Hamiltonians) jointly in the parameter, the domain point and the target
point along the graph of a map `u` which is `C¹` on `S`, at every parameter of `s`, all equal to the
same end data beyond the height `R` of every end, read on the output end in the chart `c + φ'_∞`
recentred at `c`, `|c| ≤ 1`. Suppose that `u` solves the Floer equation of every member there, and
that its loops in these end charts converge uniformly to loops `x_q`, continuous on `[0, 1]`, with
slice defects tending uniformly to zero. Then the realizations `D_u : W^{1,2}_0(S, V) → L²(S, V)`
of the linearized Floer operators of the members depend continuously on `p ∈ s` in the operator
norm. -/
theorem continuousOn_floerConformalSobolevOperator_of_recentered_family
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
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
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p, z + (c, 0)) (u (z + (c, 0))))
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
  -- The data change only over the compact truncation `S_{T+1}`, `T = max R 1`, a subset of `S`.
  have hS := preimage_truncation_subset_thricePuncturedSphereReal (max R 1 + 1)
  refine ω.continuousOn_floerConformalSobolevOperator_family
    isOpen_thricePuncturedSphereReal.measurableSet (isCompact_preimage_truncation (max R 1 + 1))
    (J := fun p y ↦ (J p y).toLinearMap.toContinuousLinearMap)
    (fun p hp z hz ↦ hJ p hp z (hS hz)) (fun p hp z hz ↦ hKs p hp z (hS hz))
    (fun p hp z hz ↦ hKt p hp z (hS hz)) (fun z hz ↦ hu z (hS hz))
    (fun z hz ↦ isWeight_cylindricalWeight.continuousOn.continuousAt
      (isOpen_thricePuncturedSphereReal.mem_nhds (hS hz)))
    (fun z hz ↦ isWeight_cylindricalWeight.pos _ (hS hz)) (fun p hp p' hp' z hz hzR ↦ ?_)
    fun p hp ↦ ω.memLp_floerConformalJetCoeff_of_recentered hH hHs hc hx hJe (hJeq p hp)
      (hJeq_inf p hp) (hK p hp) (hK_inf p hp) (fun z hz ↦ (hJ p hp z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKs p hp z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKt p hp z hz).comp_prodMap_prodMk_right) hu (hF p hp) (hF_inf p hp) hux
      hux_inf hδ hδ_inf
  -- Off the truncation every member is the end data.
  obtain ⟨hin, hout⟩ := eq_of_recentered_endData (J := fun w ↦ J (p, w))
    (J' := fun w ↦ J (p', w)) (Ks := fun w ↦ Ks (p, w)) (Kt := fun w ↦ Kt (p, w))
    (Ks' := fun w ↦ Ks (p', w)) (Kt' := fun w ↦ Kt (p', w)) (le_max_left R 1)
    (le_max_left R 1) (zero_lt_one.trans_le (le_max_right R 1)) (hJeq p hp) (hJeq_inf p hp)
    (hJeq p' hp') (hJeq_inf p' hp') (hK p hp) (hK_inf p hp) (hK p' hp') (hK_inf p' hp')
  obtain ⟨hJz, hsz, htz⟩ : J (p, z) = J (p', z) ∧ Ks (p, z) = Ks (p', z) ∧
      Kt (p, z) = Kt (p', z) := by
    rcases exists_lt_fst_positiveEndCoord_or_eq_positiveEndChart_inf_add_of_notMem_truncation
      hc (zero_le_one.trans (le_max_right R 1)) hz hzR with ⟨q, hq, hzq⟩ | ⟨ζ, hζ, rfl⟩
    · exact hin q hq z hz hzq.le
    · exact hout _ (by rw [fst_positiveEndCoord_positiveEndChart]; exact hζ.le)
  exact ⟨by simp only [hJz], hsz, htz⟩

/-- **The Fredholm property and the index along a family of data with a recentred output end.**
Let `(J_μ, K_{s,μ}, K_{t,μ})` be a family of Floer data on `S`, `C¹` (with `C²` Hamiltonians)
jointly in the parameter `μ`, the domain point and the target point along the graph of `u`,
compatible with `ω` along `u`, all equal to the same end data beyond the height `R` of every end,
read on the output end in the chart recentred at `c`, along which `u` solves the Floer equation and
converges to nondegenerate orbits. If the operator of the data at `μ = 0` is Fredholm, then so is
the operator of the data at `μ = 1`, with the same index. -/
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
  have hcabs : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  -- Each member is regular along `u`: it is a slice of the family.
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
    ω.continuousOn_floerConformalSobolevOperator_of_recentered_family hH hHs hcabs
      (fun q ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt).continuousOn) hJe
      (fun μ _ ↦ hJeq μ) (fun μ _ ↦ hJeq_inf μ) (fun μ _ ↦ hK μ) (fun μ _ ↦ hK_inf μ)
      (fun μ _ ↦ hJ μ) (fun μ _ ↦ hKs μ) (fun μ _ ↦ hKt μ) hu (fun μ _ ↦ hF μ)
      (fun μ _ ↦ hF_inf μ) hux hux_inf hδ hδ_inf
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hFred (μ : ℝ) (hμ : μ ∈ Icc (0 : ℝ) 1) : (T μ).IsFredholm :=
    hT.isFredholm_of_isPreconnected hker hrange isPreconnected_Icc h0 h hμ
  exact ⟨hFred 1 h1, hT.index_eq_of_isPreconnected hFred isPreconnected_Icc h1 h0⟩

/-- The Fredholm property and the index pass from the data `(J, K_s, K_t)` to the data
`(J', K'_s, K'_t)` with the same end data, the output end recentred at `c`, along the path of data
joining them. -/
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
    (hJeq'_inf : ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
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
    (hK'_inf : ∀ z : ℝ × ℝ, R₁' ≤ (positiveEndCoord inf z).1 →
      Ks' (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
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
  set R := max (max R₁ R₁') 1
  have hR₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  -- Beyond the height `R` of an input end, and of the recentred output end, the two sets of data
  -- agree, so every member of the path between them is the end data there.
  -- The path of data from `(J, K_s, K_t)` at `μ = 0` to `(J', K'_s, K'_t)` at `μ = 1`, in
  -- Cayley coordinates relative to a structure compatible with `ω`.
  have h₀ := hc (2, 0) (by norm_num [mem_thricePuncturedSphereReal_iff, Complex.ext_iff])
  -- Beyond the height `R` of every end, every member of the path is the end data.
  have hend := pathAlmostComplex_pathHamiltonian_eq_recentered_endData ω h₀ (ι := fun z ↦ z) hJt
    hJ't hR₁ ((le_max_right _ _).trans (le_max_left _ _)) hR hJeq hJeq_inf hJeq' hJeq'_inf hK
    hK_inf hK' hK'_inf hF hF_inf
  have key := isFredholm_and_index_eq_of_recentered_family ω hH hHs hc₀ hc₁ hX hx hnd hJe hJex
    (J := pathAlmostComplex h₀ hJt hJ't) (Ks := pathHamiltonian Ks Ks')
    (Kt := pathHamiltonian Kt Kt') (R := R) (fun μ ↦ (hend μ).1) (fun μ ↦ (hend μ).2.1)
    (fun μ ↦ (hend μ).2.2.1) (fun μ ↦ (hend μ).2.2.2.1)
    (fun μ z hz ↦ contDiffAt_pathAlmostComplex h₀ hJt hJ't (p := (μ, z)) (hJ z hz) (hJ' z hz))
    (fun μ z hz ↦ contDiffAt_pathHamiltonian (p := (μ, z)) (hKs z hz) (hKs' z hz))
    (fun μ z hz ↦ contDiffAt_pathHamiltonian (p := (μ, z)) (hKt z hz) (hKt' z hz)) hu
    (fun μ z hz ↦ compatible_pathAlmostComplex h₀ (hc z hz) (hc' z hz))
    (fun μ ↦ (hend μ).2.2.2.2.1) (fun μ ↦ (hend μ).2.2.2.2.2)
    hux hux_inf hδ hδ_inf (by simpa only [pathAlmostComplex_zero, pathHamiltonian_zero] using h)
  simpa only [pathAlmostComplex_zero, pathAlmostComplex_one, pathHamiltonian_zero,
    pathHamiltonian_one] using key

/-- **The Fredholm property of the operator with a recentred output end does not depend on the
data over the core.** Let `H_q` be jointly `C²` period-one Hamiltonians on the three ends of
`S = ℂ ∖ {0, 1}`, on a finite-dimensional symplectic inner product space `(V, ω)`, let `J_q(t)` be a
`C¹` family of almost complex structures for each end `q`, and let `0 ≤ c ≤ 1`. Let `(J, K_s, K_t)`
and `(J', K'_s, K'_t)` be Floer data on `S` with `ω`-tame almost complex structures, `C¹` (with `C²`
Hamiltonians) along the graph of a map `u` which is `C¹` on `S`, and `ω`-compatible along it.
Suppose that beyond the heights `R₁` and `R₁'` of every end both sets of data are the end data: in
the positive end charts `φ'_q` of the input ends and in the end chart `c + φ'_∞` of the output end
recentred at `c`, the structures are `J_q(t)` and the perturbation is the pair-of-pants
perturbation of `H` (translated by `c` on the output end). Suppose also that beyond the height `R₁`
the map `u` solves the Floer equation of the first data, and that its loops in these end charts
converge uniformly to nondegenerate one-periodic orbits `x_q` of the end-chart Hamiltonians
`H'_q(t, x) = ±H_q(±t, x)` (`TauCeti.Floer.positiveEndHamiltonian`), along which `J_q` is
compatible, with slice defects tending uniformly to zero. Then the realization
`D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operator of the first data is Fredholm if
and only if that of the second data is. The members of the input-exchange family
`TauCeti.Floer.exchangePerturbation` are such data. -/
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
    (hJeq'_inf : ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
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
    (hK'_inf : ∀ z : ℝ × ℝ, R₁' ≤ (positiveEndCoord inf z).1 →
      Ks' (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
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
  refine ⟨fun h ↦ (isFredholm_and_index_eq_of_recentered_data ω hH hHs hc₀ hc₁ hX hx hnd hJe hJex
    hJeq hJeq_inf hJeq' hJeq'_inf hK hK_inf hK' hK'_inf hJ hJ' hKs hKt hKs' hKt' hJt hJ't hc hc' hu
    hF hF_inf hux hux_inf hδ hδ_inf h).1, fun h ↦ ?_⟩
  -- Beyond the height `R` of every end, `u` solves the Floer equation of the member `μ = 1` of the
  -- path of data, which is the second data.
  set R := max (max R₁ R₁') 1
  have hR₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR₁' : R₁' ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have h₀ := hc (2, 0) (by norm_num [mem_thricePuncturedSphereReal_iff, Complex.ext_iff])
  obtain ⟨-, -, -, -, hF', hF'_inf⟩ := pathAlmostComplex_pathHamiltonian_eq_recentered_endData ω
    h₀ (ι := fun z ↦ z) hJt hJ't hR₁ hR₁' (zero_lt_one.trans_le (le_max_right _ _)) hJeq
    hJeq_inf hJeq' hJeq'_inf hK hK_inf hK' hK'_inf hF hF_inf 1
  simp only [pathAlmostComplex_one, pathHamiltonian_one] at hF' hF'_inf
  exact (isFredholm_and_index_eq_of_recentered_data ω hH hHs hc₀ hc₁ hX hx hnd hJe hJex
    (fun q hq ζ hζ ↦ hJeq' q hq ζ (hR₁'.trans hζ)) (fun ζ hζ ↦ hJeq'_inf ζ (hR₁'.trans hζ)) hJeq
    hJeq_inf (fun q hq z hz hzR ↦ hK' q hq z hz (hR₁'.trans hzR))
    (fun z hzR ↦ hK'_inf z (hR₁'.trans hzR)) hK hK_inf hJ' hJ hKs' hKt' hKs hKt hJ't hJt hc' hc hu
    hF' hF'_inf hux hux_inf hδ hδ_inf h).1

/-- **The index of the operator with a recentred output end does not depend on the data over the
core.** Under the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_recentered_data`, if the
realization `D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operator of the first data is
Fredholm, then that of the second data has the same index. -/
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
    (hJeq'_inf : ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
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
    (hK'_inf : ∀ z : ℝ × ℝ, R₁' ≤ (positiveEndCoord inf z).1 →
      Ks' (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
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
    hJeq' hJeq'_inf hK hK_inf hK' hK'_inf hJ hJ' hKs hKt hKs' hKt' hJt hJ't hc hc' hu hF hF_inf hux
    hux_inf hδ hδ_inf h).2

/-! ### Changing the map over the core -/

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
      ∀ᶠ y in nhds (u z + d z), DifferentiableAt ℝ (Kt z) y :=
    (((hKt z hz).comp (u z + d z) (contDiffAt_const.prodMk contDiffAt_id)).eventually
      (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  exact ω.floerConformalSobolevOperator_fun_add_eq_comp_add_right
    isOpen_thricePuncturedSphereReal.measurableSet _ Ks Kt hu hd hKtd

omit [FiniteDimensional ℝ V] in
/-- Let `d` vanish beyond the height `R₀` of the input ends and of the output end recentred at `c`.
Beyond the height `max R₁ (max R₀ 0 + 1)` of these ends, the data `J'`, `K'_s`, `K'_t` read at the
target point moved by `d`, with `K_t` corrected by `-ω(∂t d, ·)`, are the end data which `J`, `K_s`,
`K_t` are beyond the height `R₁`: there `d` vanishes near the point, with its derivative. -/
private theorem moved_eq_recentered_endData (ω : SymplecticForm V) {c : ℝ}
    {H : Puncture → ℝ → V → ℝ} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {d : ℝ × ℝ → V} {J' : ℝ × ℝ → V → AlmostComplexStructure V} {Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hJ' : ∀ w y, J' w y = J w (y + d w)) (hKs' : ∀ w y, Ks' w y = Ks w (y + d w))
    (hKt' : ∀ w y, Kt' w y = Kt w (y + d w) - ω (fderiv ℝ d w stdComplexLineImag) y) {R₀ : ℝ}
    (hd₀ : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₀ ≤ (positiveEndCoord q z).1 →
      d z = 0)
    (hd₀_inf : ∀ z : ℝ × ℝ, R₀ ≤ (positiveEndCoord inf z).1 → d (z + (c, 0)) = 0) :
    (∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, max R₁ (max R₀ 0 + 1) ≤ ζ.1 →
      J' (positiveEndChart q ζ) = Je q ζ.2) ∧
    (∀ ζ : ℝ × ℝ, max R₁ (max R₀ 0 + 1) ≤ ζ.1 →
      J' (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2) ∧
    (∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal,
      max R₁ (max R₀ 0 + 1) ≤ (positiveEndCoord q z).1 →
        Ks' z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
          Kt' z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) ∧
    ∀ z : ℝ × ℝ, max R₁ (max R₀ 0 + 1) ≤ (positiveEndCoord inf z).1 →
      Ks' (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I := by
  -- Where `d` vanishes with its derivative, the new data are the original ones.
  have hdata {z : ℝ × ℝ} (hdz : d z = 0 ∧ fderiv ℝ d z = 0) :
      J' z = J z ∧ Ks' z = Ks z ∧ Kt' z = Kt z := by
    refine ⟨funext fun y ↦ ?_, funext fun y ↦ ?_, funext fun y ↦ ?_⟩ <;>
      simp [hJ', hKs', hKt', hdz.1, hdz.2]
  set R₁' := max R₁ (max R₀ 0 + 1)
  have hR₁ : R₁ ≤ R₁' := le_max_left _ _
  have hR₀ : max R₀ 0 + 1 ≤ R₁' := le_max_right _ _
  have hdata_in (q : Puncture) (hq : q ≠ inf) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hzR : R₁' ≤ (positiveEndCoord q z).1) : J' z = J z ∧ Ks' z = Ks z ∧ Kt' z = Kt z :=
    hdata (eq_zero_and_fderiv_eq_zero_of_lt_fst_positiveEndCoord (hd₀ q hq) hz
      (by linarith [le_max_left R₀ 0]))
  have hdata_inf (z : ℝ × ℝ) (hzR : R₁' ≤ (positiveEndCoord inf z).1) :
      J' (z + (c, 0)) = J (z + (c, 0)) ∧ Ks' (z + (c, 0)) = Ks (z + (c, 0)) ∧
        Kt' (z + (c, 0)) = Kt (z + (c, 0)) :=
    hdata (eq_zero_and_fderiv_eq_zero_of_lt_fst_positiveEndCoord_inf_add hd₀_inf
      (by linarith [le_max_right R₀ 0]) (by linarith [le_max_left R₀ 0]))
  refine ⟨fun q hq ζ hζ ↦ ?_, fun ζ hζ ↦ ?_, fun q hq z hz hzR ↦ ?_, fun z hzR ↦ ?_⟩
  · have hpos : 0 < ζ.1 := by linarith [le_max_right R₀ 0]
    rw [(hdata_in q hq _ (positiveEndChart_mem_thricePuncturedSphereReal hpos)
      (by rwa [fst_positiveEndCoord_positiveEndChart])).1, hJeq q hq ζ (hR₁.trans hζ)]
  · rw [(hdata_inf _ (by rwa [fst_positiveEndCoord_positiveEndChart])).1,
      hJeq_inf ζ (hR₁.trans hζ)]
  · rw [(hdata_in q hq z hz hzR).2.1, (hdata_in q hq z hz hzR).2.2]
    exact hK q hq z hz (hR₁.trans hzR)
  · rw [(hdata_inf z hzR).2.1, (hdata_inf z hzR).2.2]
    exact hK_inf z (hR₁.trans hzR)

/-- The Fredholm property and the index of the operator with a recentred output end along `u'` and
along `u` agree, for maps `u` and `u'` equal on the input ends and on the recentred output end. This
is `isFredholm_floerConformalSobolevOperator_iff_of_recentered_data` and
`index_floerConformalSobolevOperator_eq_of_recentered_data` for the data read at the moved target
point `y + d(z)`, `d = u' - u`, with `K_t` corrected by `-ω(∂t d(z), ·)`: along `u` these data have
the operator of the original data along `u'`
(`floerConformalSobolevOperator_pairOfPants_fun_add_eq_comp_add_right`), and they agree with the
original data where `d` vanishes near `z`, in particular far out on the ends. -/
private theorem isFredholm_iff_and_index_eq_of_recentered_map
    (ω : SymplecticForm V)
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
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u u' : ℝ × ℝ → V} {R₀ : ℝ}
    (huu' : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₀ ≤ (positiveEndCoord q z).1 →
      u' z = u z)
    (huu'_inf : ∀ z : ℝ × ℝ, R₀ ≤ (positiveEndCoord inf z).1 → u' (z + (c, 0)) = u (z + (c, 0)))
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
  -- Far out on the input ends and on the recentred output end the new data are the end data.
  obtain ⟨hJeq', hJeq'_inf, hK', hK'_inf⟩ := moved_eq_recentered_endData ω hJeq hJeq_inf hK
    hK_inf (J' := J') (Ks' := Ks') (Kt' := Kt') (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun q hq z hz hzR ↦ sub_eq_zero.2 (huu' q hq z hz hzR))
    (fun z hzR ↦ sub_eq_zero.2 (huu'_inf z hzR))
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
  exact ⟨(isFredholm_floerConformalSobolevOperator_iff_of_recentered_data ω hH hHs hc₀ hc₁ hX hx
      hnd hJe hJex hJeq hJeq_inf hJeq' hJeq'_inf hK hK_inf hK' hK'_inf hJ hJ'' hKs hKt hKs'' hKt''
      hJt (fun z y ↦ hJt z (y + d z)) hc hc'' hu hF hF_inf hux hux_inf hδ hδ_inf).symm,
    index_floerConformalSobolevOperator_eq_of_recentered_data ω hH hHs hc₀ hc₁ hX hx hnd hJe hJex
      hJeq hJeq_inf hJeq' hJeq'_inf hK hK_inf hK' hK'_inf hJ hJ'' hKs hKt hKs'' hKt'' hJt
      (fun z y ↦ hJt z (y + d z)) hc hc'' hu hF hF_inf hux hux_inf hδ hδ_inf⟩

/-- **The Fredholm property of the operator with a recentred output end does not depend on the map
over the core.** Let `0 ≤ c ≤ 1`, and let `u` satisfy the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_recentered_data` for the
Floer data `(J, K_s, K_t)`: beyond the height `R₁` of the input ends and of the output end recentred
at `c` the data are the end data, `u` solves the Floer equation there and converges to
nondegenerate orbits. Let `u'` be a map equal to `u` on `S` beyond the height `R₀` of the input ends
and of the output end recentred at `c`, with `u' - u` of class `C³` on `S`, along which `J` is `C¹`
and compatible with `ω` and the Hamiltonians are `C²`. The map `u'` need not solve the Floer
equation over the core. Then the realization `D_{u'} : W^{1,2}_0(S, V) → L²(S, V)` of the
linearized Floer operator along `u'` is Fredholm if and only if `D_u` is. The members of the
input-exchange family `TauCeti.Floer.exchangePerturbation` are such data. -/
theorem isFredholm_floerConformalSobolevOperator_iff_of_recentered_map
    (ω : SymplecticForm V)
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
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u u' : ℝ × ℝ → V} {R₀ : ℝ}
    (huu' : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₀ ≤ (positiveEndCoord q z).1 →
      u' z = u z)
    (huu'_inf : ∀ z : ℝ × ℝ, R₀ ≤ (positiveEndCoord inf z).1 → u' (z + (c, 0)) = u (z + (c, 0)))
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
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u').IsFredholm ↔
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm :=
  (isFredholm_iff_and_index_eq_of_recentered_map ω hH hHs hc₀ hc₁ hX hx hnd hJe hJex hJeq
    hJeq_inf hK hK_inf huu' huu'_inf hJ hJ' hKs hKt hKs' hKt' hJt hc hc' hu hd hF hF_inf hux
    hux_inf hδ hδ_inf).1

/-- **The index of the operator with a recentred output end does not depend on the map over the
core.** Under the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_recentered_map`, if the
realization `D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operator along `u` is
Fredholm, then the realization `D_{u'}` along any map `u'` equal to `u` on the input ends and on the
recentred output end has the same index. -/
theorem index_floerConformalSobolevOperator_eq_of_recentered_map
    (ω : SymplecticForm V)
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
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u u' : ℝ × ℝ → V} {R₀ : ℝ}
    (huu' : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₀ ≤ (positiveEndCoord q z).1 →
      u' z = u z)
    (huu'_inf : ∀ z : ℝ × ℝ, R₀ ≤ (positiveEndCoord inf z).1 → u' (z + (c, 0)) = u (z + (c, 0)))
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
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u').index =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index :=
  (isFredholm_iff_and_index_eq_of_recentered_map ω hH hHs hc₀ hc₁ hX hx hnd hJe hJex hJeq
    hJeq_inf hK hK_inf huu' huu'_inf hJ hJ' hKs hKt hKs' hKt' hJt hc hc' hu hd hF hF_inf hux
    hux_inf hδ hδ_inf).2 h

end TauCeti.SymplecticForm
