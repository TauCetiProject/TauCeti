/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Invariance

/-!
# The index of the linearized operator along the input-exchange family

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on the pair of pants
`S = ℂ ∖ {0, 1}`: the pair-of-pants datum far out on the two input ends, and on the output end the
pair-of-pants datum translated by `c`, which is `H_∞(t) dt` in the end chart `c + φ'_∞` recentred
at `c`. The realization `D_u : W^{1,2}_0(S, F) → L²(S, F)` of the linearized operator of `K_c`
along a map `u` that solves the Floer equation on the ends and converges there to nondegenerate
orbits is Fredholm
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_exchangePerturbation`). This
file shows that its index depends only on the end data.

* **The data over the core.** The index of `D_u` is the index of the operator of any Floer data on
  `S` with the same end data: equal, beyond some height of the input ends and of the output end
  recentred at `c`, to the same almost complex structures `J_q(t)` and to the pair-of-pants
  perturbation of the same Hamiltonians, translated by `c` on the output end
  (`index_floerConformalSobolevOperator_exchangePerturbation_eq_of_recentered_data`, in the
  namespace `TauCeti.SymplecticForm` like the other theorems of this file). In particular it does
  not depend on the almost complex structures over the core
  (`index_floerConformalSobolevOperator_exchangePerturbation_eq`).
* **The map over the core.** A second map `u'` equal to `u` far out on the input ends and on the
  recentred output end gives the same index
  (`index_floerConformalSobolevOperator_exchangePerturbation_eq_of_map`).
  The map `u'` need not solve the Floer equation over the core.

These are the invariance of the index of operators with a recentred output end under the data over
the core (`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_recentered_data`) and
under the map over the core
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_recentered_map`), applied at
the member `c`, whose operator is Fredholm. On the part `s > 0` of the input ends the components
of `K_c` are those of the pair-of-pants datum
(`TauCeti.Floer.exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord`), and beyond the
height `1` of the output end those of its translate by `c` are
(`TauCeti.Floer.exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord`), so `K_c`
has the end data of the member `c`. The almost complex structures are assumed `ω`-tame
everywhere, as the invariance theorems require.

The target is a finite-dimensional complex inner product space `F` with `ω = Im ⟪·, ·⟫`. The end
data move with `c`, so the index is compared only between operators at the same member `c`, and
its value is not computed here.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `index_floerConformalSobolevOperator_exchangePerturbation_eq_of_recentered_data`: the index at
  the member `c` is the index of any Floer data with the same recentred end data.
* `index_floerConformalSobolevOperator_exchangePerturbation_eq`: the index at the member `c` does
  not depend on the almost complex structures over the core.
* `index_floerConformalSobolevOperator_exchangePerturbation_eq_of_map`: the index at the member `c`
  does not depend on the map over the core.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product and its graded
  commutativity.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix C, on the index of real Cauchy–Riemann operators on punctured Riemann surfaces.
-/

public section

open Set Function Filter TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The index along the input-exchange family is that of any data with the same ends.** Under
the hypotheses of `isFredholm_floerConformalSobolevOperator_exchangePerturbation`, suppose also
that `J` is `ω`-tame. Let `(J', K'_s, K'_t)` be Floer data on `S = ℂ ∖ {0, 1}` with `ω`-tame
almost complex structures, `C¹` (with `C²` Hamiltonians) along the graph of `u` and `ω`-compatible
along it, which beyond the height `R₁'` of the input ends and of the output end recentred at `c`
are the end data of the member `c`: in the positive end charts `φ'_q` of the input ends and in the
recentred chart `c + φ'_∞` of the output end the structures are `J_q(t)`, and the perturbation is
the pair-of-pants perturbation of `H`, translated by `c` on the output end. Then the realization
`D_u : W^{1,2}_0(S, F) → L²(S, F)` of the linearized Floer operator of `(J, K_c)` has the index of
the realization of the linearized Floer operator of `(J', K'_s, K'_t)`. -/
theorem index_floerConformalSobolevOperator_exchangePerturbation_eq_of_recentered_data
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → F}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : ∀ q, Periodic (x q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {J J' : ℝ × ℝ → F → AlmostComplexStructure F}
    {Je : Puncture → ℝ → F → AlmostComplexStructure F} {R₁ R₁' : ℝ}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (x q t)).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hJeq' : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq'_inf : ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {Ks' Kt' : ℝ × ℝ → F → ℝ}
    (hK' : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁' ≤ (positiveEndCoord q z).1 →
      Ks' z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK'_inf : ∀ z : ℝ × ℝ, R₁' ≤ (positiveEndCoord inf z).1 →
      Ks' (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks') (z, u z))
    (hKt' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt') (z, u z))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJ't : ∀ z y, ω.Tames (J' z y))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hc' : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J' z (u z)))
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] F))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] F))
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
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).index =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).index := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hR₁ : R₁ ≤ max R₁ 2 := le_max_left _ _
  have h1 {r : ℝ} (hr : max R₁ 2 ≤ r) : 1 < r := by linarith [le_max_right R₁ 2]
  -- Beyond the height `max R₁ 2` of the input ends and of the recentred output end, `K_c` has the
  -- end data of the member `c`, as the second data have beyond `R₁'`.
  exact (index_floerConformalSobolevOperator_eq_of_recentered_data ω hH hHs₂ hc₀ hc₁ hX hx hnd
    hJe hJex (fun q hq ζ hζ ↦ hJeq q hq ζ (hR₁.trans hζ)) (fun ζ hζ ↦ hJeq_inf ζ (hR₁.trans hζ))
    hJeq' hJeq'_inf
    (fun _ hq _ _ hz ↦ exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ hq
      (zero_lt_one.trans (h1 hz)))
    (fun _ hz ↦ exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord hc₀ hc₁
      (h1 hz)) hK' hK'_inf hJ hJ'
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs₂ c hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs₂ c hz (u z) Complex.I) hKs' hKt'
    hJt hJ't hc hc' hu (fun q hq z hz hzR ↦ hF q hq z hz (hR₁.trans hzR))
    (fun z hz ↦ hF_inf z (hR₁.trans hz)) hux hux_inf hδ hδ_inf
    (ω.isFredholm_floerConformalSobolevOperator_exchangePerturbation hω hH hHs hc₀ hc₁ hX hx hxp
      hnd hJe hJex hJx hJeq hJeq_inf hJ hu hc hF hF_inf hux hux_inf hδ hδ_inf)).symm

/-- **The index along the input-exchange family does not depend on the almost complex structures
over the core.** Under the hypotheses of
`isFredholm_floerConformalSobolevOperator_exchangePerturbation`, suppose also that `J` is
`ω`-tame. Let `J'` be other `ω`-tame almost complex structures, `C¹` along `u` and `ω`-compatible
along it, equal to the same structures `J_q(t)` beyond the height `R₁'` of the input ends and of
the output end recentred at `c`. Then the realizations `D_u : W^{1,2}_0(S, F) → L²(S, F)` of the
linearized Floer operators of `(J, K_c)` and `(J', K_c)` at the same member `c` have the same
index. -/
theorem index_floerConformalSobolevOperator_exchangePerturbation_eq
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → F}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : ∀ q, Periodic (x q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {J J' : ℝ × ℝ → F → AlmostComplexStructure F}
    {Je : Puncture → ℝ → F → AlmostComplexStructure F} {R₁ R₁' : ℝ}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (x q t)).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hJeq' : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq'_inf : ∀ ζ : ℝ × ℝ, R₁' ≤ ζ.1 → J' (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJ't : ∀ z y, ω.Tames (J' z y))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hc' : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J' z (u z)))
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] F))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] F))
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
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).index =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u).index := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hR₁' : R₁' ≤ max R₁' 2 := le_max_left _ _
  have h1 {r : ℝ} (hr : max R₁' 2 ≤ r) : 1 < r := by linarith [le_max_right R₁' 2]
  -- Beyond the height `max R₁' 2` the second data are the end data of the member `c`.
  exact index_floerConformalSobolevOperator_exchangePerturbation_eq_of_recentered_data ω hω hH hHs
    hc₀ hc₁ hX hx hxp hnd hJe hJex hJx hJeq hJeq_inf
    (fun q hq ζ hζ ↦ hJeq' q hq ζ (hR₁'.trans hζ)) (fun ζ hζ ↦ hJeq'_inf ζ (hR₁'.trans hζ))
    (fun _ hq _ _ hz ↦ exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ hq
      (zero_lt_one.trans (h1 hz)))
    (fun _ hz ↦ exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord hc₀ hc₁
      (h1 hz)) hJ hJ' (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs₂ c hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs₂ c hz (u z) Complex.I) hJt hJ't hu
    hc hc' hF hF_inf hux hux_inf hδ hδ_inf

/-- **The index along the input-exchange family does not depend on the map over the core.** Under
the hypotheses of `isFredholm_floerConformalSobolevOperator_exchangePerturbation`, suppose also
that `J` is `ω`-tame. Let `u'` be a map equal to `u` on `S` beyond the height `R₀` of the input
ends and of the output end recentred at `c`, with `u' - u` of class `C³` on `S`, along which `J` is
`C¹` and compatible with `ω`. The map `u'` need not solve the Floer equation over the core. Then
the realizations `D_{u'}` and `D_u` of the linearized Floer operator of `(J, K_c)` from
`W^{1,2}_0(S, F)` to `L²(S, F)` have the same index. -/
theorem index_floerConformalSobolevOperator_exchangePerturbation_eq_of_map
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → F}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : ∀ q, Periodic (x q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Je : Puncture → ℝ → F → AlmostComplexStructure F} {R₁ : ℝ}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (x q t)).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u u' : ℝ × ℝ → F} {R₀ : ℝ}
    (huu' : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₀ ≤ (positiveEndCoord q z).1 →
      u' z = u z)
    (huu'_inf : ∀ z : ℝ × ℝ, R₀ ≤ (positiveEndCoord inf z).1 → u' (z + (c, 0)) = u (z + (c, 0)))
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u' z))
    (hJt : ∀ z y, ω.Tames (J z y))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hd : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 (fun w ↦ u' w - u w) z)
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hc' : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u' z)))
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] F))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] F))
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
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u').index =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u).index := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hR₁ : R₁ ≤ max R₁ 2 := le_max_left _ _
  have h1 {r : ℝ} (hr : max R₁ 2 ≤ r) : 1 < r := by linarith [le_max_right R₁ 2]
  -- Beyond the height `max R₁ 2` the member `c` has the end data of the pair of pants, recentred
  -- at `c` on the output end, and the operator along `u` is Fredholm.
  exact index_floerConformalSobolevOperator_eq_of_recentered_map ω hH hHs₂ hc₀ hc₁ hX hx hnd hJe
    hJex (fun q hq ζ hζ ↦ hJeq q hq ζ (hR₁.trans hζ)) (fun ζ hζ ↦ hJeq_inf ζ (hR₁.trans hζ))
    (fun _ hq _ _ hz ↦ exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ hq
      (zero_lt_one.trans (h1 hz)))
    (fun _ hz ↦ exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord hc₀ hc₁
      (h1 hz)) huu' huu'_inf hJ hJ'
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs₂ c hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs₂ c hz (u z) Complex.I)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs₂ c hz (u' z) 1)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs₂ c hz (u' z) Complex.I) hJt hc hc'
    hu hd (fun q hq z hz hzR ↦ hF q hq z hz (hR₁.trans hzR)) (fun z hz ↦ hF_inf z (hR₁.trans hz))
    hux hux_inf hδ hδ_inf
    (ω.isFredholm_floerConformalSobolevOperator_exchangePerturbation hω hH hHs hc₀ hc₁ hX hx hxp
      hnd hJe hJex hJx hJeq hJeq_inf hJ hu hc hF hF_inf hux hux_inf hδ hδ_inf)

end TauCeti.SymplecticForm
