/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Path
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.LocalPerturbation
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Fredholm.SemiFredholm
import TauCeti.Geometry.Symplectic.ExistsCompatible

/-!
# The index along the capped exchange family does not depend on the core data

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c` for
`0 ≤ c ≤ 1`, on the capped surface `ℂ ∖ {1}`, whose input end at `1` carries `H_1` and whose
output end, recentred at `c`, carries `H_∞`; the capped puncture `0` is an interior point. The
realization `D_u : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` of the linearized Floer operator of such
data (`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the weight
`TauCeti.Floer.cappedCylindricalWeight`) has finite-dimensional kernel and closed range under the
hypotheses of the semi-Fredholm theorems of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Sobolev`: `0 ≤ c ≤ 1`, the almost
complex structure `J` is compatible with `ω` along `u` and far out on the two ends is a `C¹` family
`J_q(t)` compatible along nondegenerate limit orbits `x_q`, and `u` solves the Floer equation on
the ends and converges to the `x_q`.

This file proves that the Fredholm property and the index of `D_u` depend only on the data near
the two ends. Let `(J', K'_s, K'_t)` be Floer data on `ℂ ∖ {1}` that agree with `(J, K_c)` off a
compact subset `K` of `ℂ ∖ {1}`: over `K`, which may contain the capped puncture `0`, they are
arbitrary `ω`-tame structures, compatible with `ω` along `u` and `C¹` along `u`, and Hamiltonians
`C²` along `u`. Then the realization of the linearized operator of `(J', K'_s, K'_t)` is Fredholm
exactly when that of `(J, K_c)` is
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_cappedExchange_data`), and
then the two have the same index
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_cappedExchange_data`). So the
index along the capped family may be computed from any convenient choice of data over a compact
part of `ℂ ∖ {1}`, including a neighbourhood of the capped puncture `0`.

This is the capped-surface counterpart of the invariance under the data for the pair of pants
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pairOfPants_data`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Invariance`) and for the PSS plane
(`TauCeti.Geometry.Symplectic.Floer.Plane.Invariance`), and the proof follows the same route.

The proof has two steps.

* **The almost complex structures.** The structures `J` and `J'` are joined by the path of Cayley
  coordinates relative to a compatible structure (`TauCeti.Floer.pathAlmostComplex`). Every member
  agrees with `J` off `K`, and a compact subset of `ℂ ∖ {1}` lies below some height of the input end
  and of the recentred output end (`TauCeti.Floer.exists_forall_notMem_of_isCompact_capped`), so
  far out on the ends every member is the end structure `J_q(t)`. Every member is compatible with
  `ω` along `u`, so its operator, for the fixed perturbation `K_c`, has finite-dimensional kernel
  and closed range
  (`finiteDimensional_ker_floerConformalSobolevOperator_cappedExchangePerturbation`,
  `isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation`). The coefficient fields
  of the members agree off `K` and are jointly continuous over `K`, so the operators depend
  continuously on the parameter (`continuousOn_floerConformalSobolevOperator_family`), and the
  Fredholm property and the index are constant along the path
  (`ContinuousOn.isFredholm_of_isPreconnected`, `ContinuousOn.index_eq_of_isPreconnected`).
* **The Hamiltonian perturbation.** Changing the perturbation over the compact set `K` changes
  `D_u` by a compact operator (`isFredholm_floerConformalSobolevOperator_iff_of_eqOn`,
  `index_floerConformalSobolevOperator_eq_of_eqOn`).

## Main results

* `TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_cappedExchange_data`:
  the Fredholm property of the operator along the capped family does not depend on the data over a
  compact subset of `ℂ ∖ {1}`.
* `TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_cappedExchange_data`: nor does
  its index.
* `TauCeti.SymplecticForm.exists_forall_endData_of_eqOn_cappedExchange`: data agreeing with the end
  data off a compact subset of `ℂ ∖ {1}` are end data far out on both ends.
* `TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_cappedExchange_data`: the coefficient
  field of such data on conformal jets is essentially bounded, so their realization represents the
  linearized operator.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm index of `∂s + J ∂t + S(s, t)`, which depends
  only on the asymptotic operators.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix C, on the Fredholm theory of real Cauchy–Riemann operators on punctured surfaces.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold Topology

namespace TauCeti

namespace SymplecticForm

open Floer ConformalSobolev

section Path

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Data agreeing with the end data off a compact set are end data far out.** Let `J` be the
end structures `J_q(t)` beyond the height `R₁` of the input end at `1` and of the output end of
the capped surface `ℂ ∖ {1}` recentred at `c`, where `u` solves the Floer equation of `(J, K_c)`,
and let `K` be a compact subset of `ℂ ∖ {1}`. Then there is a height `R₂` such that every family of
structures `J'` agreeing with `J` off `K` is the end structure beyond `R₂` on both ends, where `u`
solves the Floer equation of `(J', K_c)`. These are the end hypotheses of the semi-Fredholm
theorems of the capped family
(`finiteDimensional_ker_floerConformalSobolevOperator_cappedExchangePerturbation`) for `J'`. -/
theorem exists_forall_endData_of_eqOn_cappedExchange (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} {L c : ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V)) :
    ∃ R₂, ∀ J' : ℝ × ℝ → V → AlmostComplexStructure V,
      EqOn J J' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K) →
      (∀ ζ : ℝ × ℝ, R₂ ≤ ζ.1 → J' (positiveEndChart one ζ) = Je one ζ.2) ∧
      (∀ ζ : ℝ × ℝ, R₂ ≤ ζ.1 → J' (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2) ∧
      (∀ z ∈ thricePuncturedSphereReal, R₂ ≤ (positiveEndCoord one z).1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' z (u z)) (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∀ z : ℝ × ℝ, R₂ ≤ (positiveEndCoord inf z).1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' (z + (c, 0)) (u (z + (c, 0))))
          (ω.perturbedFDeriv
            (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
              Complex.I)
            u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V) := by
  -- Beyond the height `R`, the two ends avoid `K`, so there `J'` is `J`.
  obtain ⟨R, hR0, hR1, hRinf⟩ := exists_forall_notMem_of_isCompact_capped hK hKU c
  have hone {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
      (hzR : max R₁ R ≤ (positiveEndCoord one z).1) :
      z ∈ {z | Complex.equivRealProdCLM.symm z ≠ 1} \ K :=
    ⟨(mem_thricePuncturedSphereReal_iff.1 hz).2, hR1 z hz ((le_max_right _ _).trans hzR)⟩
  have hinf {z : ℝ × ℝ} (hzR : max R₁ R ≤ (positiveEndCoord inf z).1) :
      z + (c, 0) ∈ {z | Complex.equivRealProdCLM.symm z ≠ 1} \ K :=
    hRinf z ((le_max_right _ _).trans hzR)
  have hchart {q : Puncture} {ζ : ℝ × ℝ} (hζ : max R₁ R ≤ ζ.1) :
      positiveEndChart q ζ ∈ thricePuncturedSphereReal ∧
        max R₁ R ≤ (positiveEndCoord q (positiveEndChart q ζ)).1 :=
    ⟨positiveEndChart_mem_thricePuncturedSphereReal (hR0.trans_le ((le_max_right _ _).trans hζ)),
      by rwa [fst_positiveEndCoord_positiveEndChart]⟩
  refine ⟨max R₁ R, fun J' hJJ' ↦ ⟨fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_, fun z hz hzR ↦ ?_,
    fun z hzR ↦ ?_⟩⟩
  · rw [← hJJ' (hone (hchart hζ).1 (hchart hζ).2), hJeq ζ ((le_max_left _ _).trans hζ)]
  · rw [← hJJ' (hinf (hchart hζ).2), hJeq_inf ζ ((le_max_left _ _).trans hζ)]
  · rw [← hJJ' (hone hz hzR)]
    exact hF z hz ((le_max_left _ _).trans hzR)
  · rw [← hJJ' (hinf hzR)]
    exact hF_inf z ((le_max_left _ _).trans hzR)

/-- **The members of the path of structures satisfy the hypotheses of the semi-Fredholm
theorems.** Let `J'` agree with `J` off a compact subset `K` of the capped surface `ℂ ∖ {1}`, let
both be `C¹` and compatible with `ω` along `u`, and let `J` be the end structures `J_q(t)` beyond
the height `R₁` of the input end at `1` and of the output end recentred at `c`, where `u` solves the
Floer equation of `(J, K_c)`. Then every member of the path of structures from `J` to `J'`
(`TauCeti.Floer.pathAlmostComplex`) is `C¹` and compatible with `ω` along `u`, and there is a
height beyond which every member is the end structure on both ends and `u` solves the Floer
equation of the member with `K_c`. -/
private theorem exists_pathAlmostComplex_cappedExchange_hypotheses (ω : SymplecticForm V)
    {J₀ : AlmostComplexStructure V} (h₀ : ω.Compatible J₀) {H : Puncture → ℝ → V → ℝ} {L c : ℝ}
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} (hJt : ∀ z y, ω.Tames (J z y))
    (hJt' : ∀ z y, ω.Tames (J' z y)) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    (hJJ' : EqOn J J' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hc' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J' z (u z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V)) :
    ∃ R₂, ∀ μ : ℝ,
      (∀ ζ : ℝ × ℝ, R₂ ≤ ζ.1 →
        pathAlmostComplex h₀ hJt hJt' (μ, positiveEndChart one ζ) = Je one ζ.2) ∧
      (∀ ζ : ℝ × ℝ, R₂ ≤ ζ.1 →
        pathAlmostComplex h₀ hJt hJt' (μ, positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2) ∧
      (∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × V ↦
        (pathAlmostComplex h₀ hJt hJt' (μ, p.1) p.2).toLinearMap.toContinuousLinearMap)
          (z, u z)) ∧
      (∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
        ω.Compatible (pathAlmostComplex h₀ hJt hJt' (μ, z) (u z))) ∧
      (∀ z ∈ thricePuncturedSphereReal, R₂ ≤ (positiveEndCoord one z).1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (pathAlmostComplex h₀ hJt hJt' (μ, z) (u z)) (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∀ z : ℝ × ℝ, R₂ ≤ (positiveEndCoord inf z).1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (pathAlmostComplex h₀ hJt hJt' (μ, z + (c, 0)) (u (z + (c, 0)))) (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨R₂, hR₂⟩ := exists_forall_endData_of_eqOn_cappedExchange ω hK hKU hJeq hJeq_inf hF hF_inf
  have hend := pathAlmostComplex_eq_of_eqOn (hJt := hJt) (hJ't := hJt') h₀ hJJ'
  refine ⟨R₂, fun μ ↦ ?_⟩
  obtain ⟨hJμ, hJμ_inf, hFμ, hFμ_inf⟩ :=
    hR₂ (fun z ↦ pathAlmostComplex h₀ hJt hJt' (μ, z)) fun z hz ↦ (hend μ hz).symm
  -- At a fixed `μ` the path is composed with the slice `(z, y) ↦ ((μ, z), y)`; the ascription
  -- elaborates that composite before matching it.
  exact ⟨hJμ, hJμ_inf, fun z hz ↦ ((contDiffAt_pathAlmostComplex h₀ hJt hJt' (p := (μ, z))
    (hJ z hz) (hJ' z hz)).comp (z, u z)
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffAt :),
    fun z hz ↦ compatible_pathAlmostComplex h₀ (p := (μ, z)) (hc z hz) (hc' z hz), hFμ, hFμ_inf⟩

/-- **The operators along the path of structures depend continuously on the parameter.** For
structures `J` and `J'` that agree off a compact subset `K` of `ℂ ∖ {1}` and are `C¹` along `u`, the
realizations of the linearized operators of the members of the path of structures from `J` to `J'`,
with the perturbation `K_c` of the capped family, depend continuously on the parameter in
`[0, 1]` once their coefficient fields on conformal jets are essentially bounded. -/
private theorem continuousOn_floerConformalSobolevOperator_pathAlmostComplex_cappedExchange
    (ω : SymplecticForm V) {J₀ : AlmostComplexStructure V} (h₀ : ω.Compatible J₀)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L)
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} (hJt : ∀ z y, ω.Tames (J z y))
    (hJt' : ∀ z y, ω.Tames (J' z y)) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    (hJJ' : EqOn J J' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    (hM : ∀ μ ∈ Icc (0 : ℝ) 1, MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (pathAlmostComplex h₀ hJt hJt' (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
        Complex.I) u) ∞
      (volume.restrict {z | Complex.equivRealProdCLM.symm z ≠ 1})) :
    ContinuousOn (fun μ : ℝ ↦ ω.floerConformalSobolevOperator
      {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
      (fun z y ↦ (pathAlmostComplex h₀ hJt hJt' (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u) (Icc 0 1) := by
  have hUo : IsOpen ({z | Complex.equivRealProdCLM.symm z ≠ 1} : Set (ℝ × ℝ)) :=
    isWeight_cappedCylindricalWeight.isOpen
  -- The perturbation does not depend on the parameter, and is `C²` along `u` over `K`.
  have hK₀ (v : ℂ) (μ : ℝ) (z : ℝ × ℝ) (hz : z ∈ K) : ContDiffAt ℝ 2 (uncurry fun (p : ℝ × (ℝ × ℝ))
      x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm p.2) x v) ((μ, z), u z) :=
    (contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c (hKU hz) (u z) v).comp ((μ, z), u z)
      (contDiff_fst.snd.prodMk contDiff_snd).contDiffAt
  -- Off `K` every member of the path is `J`.
  have hend := pathAlmostComplex_eq_of_eqOn (hJt := hJt) (hJ't := hJt') h₀ hJJ'
  exact ω.continuousOn_floerConformalSobolevOperator_family hUo.measurableSet hK
    (J := fun p y ↦ (pathAlmostComplex h₀ hJt hJt' p y).toLinearMap.toContinuousLinearMap)
    (fun μ _ z hz ↦ contDiffAt_pathAlmostComplex h₀ hJt hJt' (p := (μ, z)) (hJ z (hKU hz))
      (hJ' z (hKU hz)))
    (fun μ _ z hz ↦ hK₀ 1 μ z hz) (fun μ _ z hz ↦ hK₀ Complex.I μ z hz) (fun z hz ↦ hu z (hKU hz))
    (fun z hz ↦ isWeight_cappedCylindricalWeight.continuousOn.continuousAt
      (hUo.mem_nhds (hKU hz)))
    (fun z hz ↦ isWeight_cappedCylindricalWeight.pos z (hKU hz))
    (fun μ _ μ' _ z hz hzK ↦ ⟨funext fun y ↦ by rw [hend μ ⟨hz, hzK⟩, hend μ' ⟨hz, hzK⟩], rfl,
      rfl⟩) hM

end Path

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The coefficient field stays essentially bounded under a change of the core data.** Let
`(J, K_c)` satisfy the end hypotheses of the member `c ∈ [0, 1]` of the capped exchange family
(`memLp_floerConformalJetCoeff_cappedExchangePerturbation`): far out on the input end at `1` and on
the output end recentred at `c`, `J` is a `C¹` family `J_q(t)` and `u` solves the Floer equation and
converges to the loops `x_q`. Let `(J', K'_s, K'_t)` be Floer data agreeing with `(J, K_c)` off a
compact subset `K` of `ℂ ∖ {1}`, with `J'` `C¹` and `K'_s`, `K'_t` `C²` along `u`, and let `u` be
`C¹`. Then the coefficient field of the linearized operator of `(J', K'_s, K'_t)` on the conformal
jets of the cylindrical weight of the capped surface is essentially bounded on `ℂ ∖ {1}`, so that
its realization `TauCeti.SymplecticForm.floerConformalSobolevOperator` represents the operator. -/
theorem memLp_floerConformalJetCoeff_of_cappedExchange_data (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {x : Puncture → ℝ → V} (hx : ∀ q, q ≠ zero → ContinuousOn (x q) (Icc 0 1))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    {J' : ℝ × ℝ → V → AlmostComplexStructure V} {Ks' Kt' : ℝ × ℝ → V → ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    (hJJ' : EqOn J J' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKs : EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      Ks' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKt : EqOn
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      Kt' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hJ' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 2 (uncurry Ks') (z, u z))
    (hKt' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 2 (uncurry Kt') (z, u z)) :
    MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u) ∞
      (volume.restrict {z | Complex.equivRealProdCLM.symm z ≠ 1}) := by
  -- With the perturbation `K_c`, `J'` satisfies the end hypotheses, so its coefficient field is
  -- essentially bounded; changing the perturbation over `K` keeps it so.
  obtain ⟨R₂, hR₂⟩ := exists_forall_endData_of_eqOn_cappedExchange ω hK hKU hJeq hJeq_inf hF hF_inf
  obtain ⟨hJ'eq, hJ'eq_inf, hF', hF'_inf⟩ := hR₂ J' hJJ'
  exact ω.memLp_floerConformalJetCoeff_of_eqOn
    isWeight_cappedCylindricalWeight.isOpen.measurableSet
    (ω.memLp_floerConformalJetCoeff_cappedExchangePerturbation hH hHs hL hc₀ hc₁ hx hJe hJ'eq
      hJ'eq_inf hJ' hu hF' hF'_inf hux hux_inf hδ hδ_inf)
    (ω.continuousOn_floerConformalJetCoeff isWeight_cappedCylindricalWeight hJ' hKs' hKt'
      fun z hz ↦ (hu z hz).contDiffWithinAt) hK hKU hKs hKt

/-- **The structure step.** Under the hypotheses of the semi-Fredholm theorems of the capped
family for `(J, K_c)`, and for a structure `J'` agreeing with `J` off a compact subset of `ℂ ∖ {1}`,
tame, compatible with `ω` and `C¹` along `u`, the operators of `(J', K_c)` and `(J, K_c)` are
Fredholm together, with the same index when they are, and the coefficient field of `(J', K_c)` on
conformal jets is essentially bounded. -/
private theorem isFredholm_iff_and_index_eq_of_cappedExchange_almostComplex
    (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    {J' : ℝ × ℝ → V → AlmostComplexStructure V} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    (hJJ' : EqOn J J' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJt' : ∀ z y, ω.Tames (J' z y))
    (hJ' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hc' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J' z (u z))) :
    ((ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).IsFredholm ↔
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
          cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u).IsFredholm) ∧
    ((ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).IsFredholm →
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
          cappedCylindricalWeight (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u).index =
        (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
            cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
              Complex.I) u).index) ∧
    MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u) ∞ (volume.restrict {z | Complex.equivRealProdCLM.symm z ≠ 1}) := by
  -- The path of structures from `J` to `J'`, relative to a compatible structure `J₀`, and the
  -- hypotheses of the semi-Fredholm theorems for each of its members.
  obtain ⟨J₀, h₀⟩ := ω.exists_compatible
  obtain ⟨R₂, hR₂⟩ := exists_pathAlmostComplex_cappedExchange_hypotheses ω h₀ hJt hJt' hK hKU
    hJJ' hJeq hJeq_inf hJ hJ' hc hc' hF hF_inf
  have hker (μ : ℝ) := by
    obtain ⟨hJμ, hJμ_inf, hJμs, hcμ, hFμ, hFμ_inf⟩ := hR₂ μ
    exact ω.finiteDimensional_ker_floerConformalSobolevOperator_cappedExchangePerturbation hH hHs
      hL hc₀ hc₁ hX hx hnd hJe hJex hJμ hJμ_inf hJμs hu hcμ hFμ hFμ_inf hux hux_inf hδ hδ_inf
  have hrange (μ : ℝ) := by
    obtain ⟨hJμ, hJμ_inf, hJμs, hcμ, hFμ, hFμ_inf⟩ := hR₂ μ
    exact ω.isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation hH hHs hL hc₀
      hc₁ hX hx hnd hJe hJex hJμ hJμ_inf hJμs hu hcμ hFμ hFμ_inf hux hux_inf hδ hδ_inf
  have hM (μ : ℝ) := by
    obtain ⟨hJμ, hJμ_inf, hJμs, -, hFμ, hFμ_inf⟩ := hR₂ μ
    exact ω.memLp_floerConformalJetCoeff_cappedExchangePerturbation hH hHs hL hc₀ hc₁
      (fun q hq ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q hq t).continuousAt).continuousOn)
      hJe hJμ hJμ_inf hJμs hu hFμ hFμ_inf hux hux_inf hδ hδ_inf
  -- The operators of the path depend continuously on the parameter, so the Fredholm property and
  -- the index are constant along it.
  set U : Set (ℝ × ℝ) := {z | Complex.equivRealProdCLM.symm z ≠ 1}
  set Kcs : ℝ × ℝ → V → ℝ :=
    fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1
  set Kct : ℝ × ℝ → V → ℝ :=
    fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I
  set T : ℝ → H1 V U cappedCylindricalWeight →L[ℝ] Lp V 2 (volume.restrict U) := fun μ ↦
    ω.floerConformalSobolevOperator U cappedCylindricalWeight
      (fun z y ↦ (pathAlmostComplex h₀ hJt hJt' (μ, z) y).toLinearMap.toContinuousLinearMap)
      Kcs Kct u with hT
  have hTc : ContinuousOn T (Icc 0 1) :=
    continuousOn_floerConformalSobolevOperator_pathAlmostComplex_cappedExchange ω h₀ hH hHs hL hJt
      hJt' hK hKU hJJ' hJ hJ' hu fun μ _ ↦ hM μ
  have hFred {μ μ' : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (hμ' : μ' ∈ Icc (0 : ℝ) 1)
      (h : (T μ).IsFredholm) : (T μ').IsFredholm :=
    hTc.isFredholm_of_isPreconnected (fun μ _ ↦ hker μ) (fun μ _ ↦ hrange μ) isPreconnected_Icc hμ
      h hμ'
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hmem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hT0 : T 0 = ω.floerConformalSobolevOperator U cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Kcs Kct u := by
    simp only [hT, pathAlmostComplex_zero]
  have hT1 : T 1 = ω.floerConformalSobolevOperator U cappedCylindricalWeight
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Kcs Kct u := by
    simp only [hT, pathAlmostComplex_one]
  rw [← hT0, ← hT1]
  refine ⟨⟨hFred hmem1 hmem0, hFred hmem0 hmem1⟩, fun h ↦ hTc.index_eq_of_isPreconnected
    (fun μ hμ ↦ hFred hmem0 hμ h) isPreconnected_Icc hmem1 hmem0, ?_⟩
  simpa only [pathAlmostComplex_one] using hM 1

/-- The two steps of the invariance under the data over a compact subset of the capped surface:
the operators of `(J', K'_s, K'_t)` and of `(J, K_c)` are Fredholm together, and when the latter is
Fredholm they have the same index. -/
private theorem isFredholm_iff_and_index_eq_of_cappedExchange_data (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    {J' : ℝ × ℝ → V → AlmostComplexStructure V} {Ks' Kt' : ℝ × ℝ → V → ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    (hJJ' : EqOn J J' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKs : EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      Ks' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKt : EqOn
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      Kt' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJt' : ∀ z y, ω.Tames (J' z y))
    (hJ' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hc' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J' z (u z)))
    (hKs' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 2 (uncurry Ks') (z, u z))
    (hKt' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 2 (uncurry Kt') (z, u z)) :
    ((ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt'
        u).IsFredholm ↔
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).IsFredholm) ∧
    ((ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).IsFredholm →
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt'
          u).index =
        (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
          cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u).index) := by
  obtain ⟨hiff, hindex, hM1⟩ := isFredholm_iff_and_index_eq_of_cappedExchange_almostComplex ω hH
    hHs hL hc₀ hc₁ hX hx hnd hJe hJex hJeq hJeq_inf hJ hu hc hF hF_inf hux hux_inf hδ hδ_inf hK hKU
    hJJ' hJt hJt' hJ' hc'
  -- The coefficient field of `(J', K'_s, K'_t)` is essentially bounded, and changing the
  -- perturbation over `K` is a compact perturbation.
  have hM' := ω.memLp_floerConformalJetCoeff_of_cappedExchange_data hH hHs hL hc₀ hc₁
    (fun q hq ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q hq t).continuousAt).continuousOn)
    hJe hJeq hJeq_inf hu hF hF_inf hux hux_inf hδ hδ_inf hK hKU hJJ' hKs hKt hJ' hKs' hKt'
  refine ⟨(ω.isFredholm_floerConformalSobolevOperator_iff_of_eqOn
    isWeight_cappedCylindricalWeight hM1 hM' hK hKU hKs hKt).trans hiff, fun h ↦ ?_⟩
  rw [ω.index_floerConformalSobolevOperator_eq_of_eqOn isWeight_cappedCylindricalWeight hM1 hM'
    hK hKU hKs hKt (hiff.2 h), hindex h]

/-- **The Fredholm property along the capped exchange family does not depend on the core data.**
Let `(J, K_c)` satisfy the hypotheses of the semi-Fredholm theorems of the member `c ∈ [0, 1]` of
the input-exchange family capped at `0` on `ℂ ∖ {1}`
(`finiteDimensional_ker_floerConformalSobolevOperator_cappedExchangePerturbation`): `J` is far out
on the input end at `1` and on the output end a `C¹` family `J_q(t)`, compatible along the
nondegenerate limit orbits `x_q`, and `u` solves the Floer equation there and converges to the
`x_q`. Let `(J', K'_s, K'_t)` be Floer data that agree with `(J, K_c)` off a compact subset `K` of
`ℂ ∖ {1}`, with `J` and `J'` tame, `J'` compatible with `ω` and `C¹` along `u`, and `K'_s`, `K'_t`
`C²` along `u`. Then the realization `D_u : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` of the
linearized Floer operator of `(J', K'_s, K'_t)`, for the cylindrical weight of the capped surface,
is Fredholm exactly when that of `(J, K_c)` is. -/
theorem isFredholm_floerConformalSobolevOperator_iff_of_cappedExchange_data
    (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    {J' : ℝ × ℝ → V → AlmostComplexStructure V} {Ks' Kt' : ℝ × ℝ → V → ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    (hJJ' : EqOn J J' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKs : EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      Ks' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKt : EqOn
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      Kt' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJt' : ∀ z y, ω.Tames (J' z y))
    (hJ' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hc' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J' z (u z)))
    (hKs' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 2 (uncurry Ks') (z, u z))
    (hKt' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 2 (uncurry Kt') (z, u z)) :
    (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt'
        u).IsFredholm ↔
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).IsFredholm :=
  (isFredholm_iff_and_index_eq_of_cappedExchange_data ω hH hHs hL hc₀ hc₁ hX hx hnd hJe hJex hJeq
    hJeq_inf hJ hu hc hF hF_inf hux hux_inf hδ hδ_inf hK hKU hJJ' hKs hKt hJt hJt' hJ' hc' hKs'
    hKt').1

/-- **The index along the capped exchange family does not depend on the core data.** Under the
hypotheses of `isFredholm_floerConformalSobolevOperator_iff_of_cappedExchange_data`, if the
realization of the linearized Floer operator of `(J, K_c)` on `ℂ ∖ {1}` is Fredholm, then that of
Floer data `(J', K'_s, K'_t)` agreeing with `(J, K_c)` off a compact subset of `ℂ ∖ {1}` has the
same index. -/
theorem index_floerConformalSobolevOperator_eq_of_cappedExchange_data
    (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    {J' : ℝ × ℝ → V → AlmostComplexStructure V} {Ks' Kt' : ℝ × ℝ → V → ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    (hJJ' : EqOn J J' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKs : EqOn (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      Ks' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hKt : EqOn
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      Kt' ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJt' : ∀ z y, ω.Tames (J' z y))
    (hJ' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hc' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J' z (u z)))
    (hKs' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 2 (uncurry Ks') (z, u z))
    (hKt' : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 2 (uncurry Kt') (z, u z))
    (hD : (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
        Complex.I) u).IsFredholm) :
    (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt'
        u).index =
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).index :=
  (isFredholm_iff_and_index_eq_of_cappedExchange_data ω hH hHs hL hc₀ hc₁ hX hx hnd hJe hJex hJeq
    hJeq_inf hJ hu hc hF hF_inf hux hux_inf hδ hδ_inf hK hKU hJJ' hKs hKt hJt hJt' hJ' hc' hKs'
    hKt').2 hD

end SymplecticForm

end TauCeti
