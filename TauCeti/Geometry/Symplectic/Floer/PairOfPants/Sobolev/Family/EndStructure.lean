/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.SemiFredholm
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Fredholm.SemiFredholm
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Model
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto

/-!
# The pair-of-pants operator along a family of end structures

Let `u` be a `C¹` map on the pair of pants `S = ℂ ∖ {0, 1}` into a finite-dimensional symplectic
inner product space `(V, ω)` whose ends are one-periodic orbits: beyond a height `R` of every end
`q`, read in the positive end chart `φ'_q`, `u ∘ φ'_q` is an orbit `x_q` of the end Hamiltonian
`H'_q` (`TauCeti.Floer.positiveEndHamiltonian`). Let `(J_p, K_s, K_t)` be a family of Floer data
on `S`, with a parameter `p` in a real normed space, whose perturbation is fixed and equal to the
pair-of-pants perturbation of `H` beyond the height `R`, and whose almost complex structures are,
beyond that height, structures `J_{p,q}(t)` of the end coordinate `t` that may move with `p`. This
file shows, in the namespace `TauCeti.SymplecticForm`:

* **Continuity.** If the structures `J_{p,q}(t)` along the orbits depend continuously on `(p, t)`,
  the realizations `D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operators of the
  members depend continuously on `p` in the operator norm
  (`continuousOn_floerConformalSobolevOperator_of_endStructure_family`).
* **The Fredholm property and the index.** Along a preconnected set of real parameters, with
  structures compatible with `ω` along `u` and nondegenerate orbits, the operators of all members
  are Fredholm as soon as one is, and then they all have the same index
  (`isFredholm_floerConformalSobolevOperator_and_index_eq_of_endStructure_family`). The end
  structures are then compatible with `ω` along the orbits, since `u` is the orbit on the ends.

The family with fixed end structures and moving end Hamiltonians is treated in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Family`; there the map need only converge
to the orbits. Here the end structures move, and the comparison of the coefficient fields far out
on the ends uses that `u` is the orbit there. Such a map solves the Floer equation of every member
far out on the ends, and its loops converge to the orbits with slice defects tending to zero
(`isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_comp_positiveEndChart_eq`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit`). At a point `w = φ'_q(ζ)` of such an
end, along the orbit `x`, the coefficient fields on conformal jets of the cylindrical weight of the
operators of two structures `J`, `J'` differ by at most
`(1 + ‖D_t‖ / 2π) ‖J(w, x t) - J'(w, x t)‖`, where `D_t = dX_{H'_q(t)}(x(t))`
(`mul_norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_positiveEndChart_le_of_orbit`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Operator`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the homotopy invariance of the index of `∂s + J ∂t + S`,
  which depends on the almost complex structures only through a contractible choice.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants operator.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Metric Topology Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The ends of a member.** For a family of data as in
`continuousOn_floerConformalSobolevOperator_of_endStructure_family`, every member `p ∈ s` satisfies
the end hypotheses of the Fredholm theory of the pair-of-pants operator beyond the height
`max R 2 + 1`. -/
private theorem isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_endStructure
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    {P : Type*} {s : Set P} {Je : P → Puncture → ℝ → V → AlmostComplexStructure V}
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {R : ℝ}
    (hJeq : ∀ p ∈ s, ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (p, positiveEndChart q ζ) = Je p q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1) ∧
        Kt z = fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
    {u : ℝ × ℝ → V} (hu : ∀ z ∈ thricePuncturedSphereReal, DifferentiableAt ℝ u z)
    (hux : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → u (positiveEndChart q ζ) = x q ζ.2) {p : P} (hp : p ∈ s) :
    (∀ q, ∀ z ∈ thricePuncturedSphereReal, max R 2 + 1 ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p, z) (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
    (∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1)) ∧
    (∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t))
        (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1)) :=
  have hRT : R ≤ max R 2 := le_max_left _ _
  isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_comp_positiveEndChart_eq hH hHs hx
    (J := fun z ↦ J (p, z)) (Je := Je p) (le_max_right R 2)
    (fun q ζ hζ ↦ hJeq p hp q ζ (hRT.trans hζ)) (fun q z hz hzT ↦ hK q z hz (hRT.trans hzT)) hu
    (fun q ζ hζ ↦ hux q ζ (hRT.trans hζ))

/-- **Two members on an end.** For a family of data as in
`continuousOn_floerConformalSobolevOperator_of_endStructure_family`, at a point `φ'_q(ζ)` beyond the
height `max R 2 + 1` the coefficient fields on conformal jets of two members `p` and `p'` differ by
at most `(1 + ‖D_t‖ / 2π)` times the difference of their end structures at `x_q(t)`, where
`D_t = dX_{H'_q(t)}(x_q(t))`. -/
private theorem mul_norm_floerConformalJetCoeff_sub_le_of_endStructure
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    {P : Type*} {s : Set P} {Je : P → Puncture → ℝ → V → AlmostComplexStructure V}
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {R : ℝ}
    (hJeq : ∀ p ∈ s, ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (p, positiveEndChart q ζ) = Je p q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1) ∧
        Kt z = fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
    {u : ℝ × ℝ → V} (hu : ∀ z ∈ thricePuncturedSphereReal, DifferentiableAt ℝ u z)
    (hux : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → u (positiveEndChart q ζ) = x q ζ.2)
    {p p' : P} (hp : p ∈ s) (hp' : p' ∈ s) (q : Puncture) {ζ : ℝ × ℝ}
    (hζ : max R 2 + 1 < ζ.1) :
    2 * π * ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (positiveEndChart q ζ) -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (p', z) y).toLinearMap.toContinuousLinearMap) Ks Kt u
          (positiveEndChart q ζ)‖ ≤
      (2 * π + ‖fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q ζ.2))
          (x q ζ.2)‖) *
        ‖(Je p q ζ.2 (x q ζ.2)).toLinearMap.toContinuousLinearMap -
          (Je p' q ζ.2 (x q ζ.2)).toLinearMap.toContinuousLinearMap‖ := by
  have hζR : R < ζ.1 := by linarith [le_max_left R 2]
  have hzS : positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith [le_max_right R 2])
  -- Read the perturbation as the pair-of-pants perturbation at the point, and compare along the
  -- orbit.
  obtain ⟨hKs', hKt'⟩ := hK q _ hzS (by rw [fst_positiveEndCoord_positiveEndChart]; exact hζR.le)
  rw [ω.floerConformalJetCoeff_congr_data _ u rfl
      (Ks' := fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (Kt' := fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
      hKs' hKt',
    ω.floerConformalJetCoeff_congr_data _ u rfl
      (Ks' := fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (Kt' := fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
      hKs' hKt', ← hJeq p hp q ζ hζR.le, ← hJeq p' hp' q ζ hζR.le]
  have hfl (p₁ : P) (hp₁ : p₁ ∈ s) :=
    (isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_endStructure ω hH hHs hx hJeq
      (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) hu hux hp₁).1 q _ hzS
      (by rw [fst_positiveEndCoord_positiveEndChart]; exact hζ.le)
  have hux' : u ∘ positiveEndChart q =ᶠ[𝓝 ζ] fun ζ' ↦ x q ζ'.2 := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζR] with ζ' hζ'
    exact hux q ζ' hζ'.le
  exact ω.mul_norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_positiveEndChart_le_of_orbit
    hH (fun t ↦ (hHs q).comp (contDiff_const.prodMk contDiff_id)) (J := fun z ↦ J (p, z))
    (J' := fun z ↦ J (p', z)) (by linarith [le_max_right R 2]) (hx q ζ.2) hux' (hu _ hzS)
    (hfl p hp) (hfl p' hp')

/-- **Uniform closeness on the ends.** Under the hypotheses of
`continuousOn_floerConformalSobolevOperator_of_endStructure_family`, for every `ε > 0` and every
member `p ∈ s` near `lam ∈ s`, the coefficient fields on conformal jets of the members `p` and
`lam` are within `ε` of each other at every point of `S` off the truncation `S_T`,
`T = max R 2 + 1`. -/
private theorem eventually_forall_norm_floerConformalJetCoeff_sub_le_of_endStructure
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    {P : Type*} [TopologicalSpace P] {s : Set P}
    {Je : P → Puncture → ℝ → V → AlmostComplexStructure V}
    (hJex : ∀ q, ContinuousOn
      (fun r : P × ℝ ↦ (Je r.1 q r.2 (x q r.2)).toLinearMap.toContinuousLinearMap) (s ×ˢ univ))
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {R : ℝ}
    (hJeq : ∀ p ∈ s, ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (p, positiveEndChart q ζ) = Je p q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1) ∧
        Kt z = fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
    {u : ℝ × ℝ → V} (hu : ∀ z ∈ thricePuncturedSphereReal, DifferentiableAt ℝ u z)
    (hux : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → u (positiveEndChart q ζ) = x q ζ.2)
    {lam : P} (hlam : lam ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[s] lam, ∀ z ∈ thricePuncturedSphereReal,
      z ∉ Complex.equivRealProdCLM.symm ⁻¹' truncation (max R 2 + 1) →
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u z -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (lam, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ ε := by
  -- The linearized vector fields along the orbits are bounded over `t ∈ [0, 1]`.
  have hD (q : Puncture) : ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (x q t)‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (ω.continuous_fderiv_hamiltonianVectorField_positiveEndHamiltonian (hHs q)
        (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt)).continuousOn
    exact ⟨|B|, abs_nonneg B, fun t ht ↦ (hB t ht).trans (le_abs_self B)⟩
  choose B hB0 hB using hD
  have hpos (q : Puncture) : 0 < 2 * π + B q := by linarith [hB0 q, pi_pos]
  -- The end structures along the orbits converge uniformly over `t ∈ [0, 1]`.
  have hclose (q : Puncture) : ∀ᶠ p in 𝓝[s] lam, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (Je p q t (x q t)).toLinearMap.toContinuousLinearMap
        (Je lam q t (x q t)).toLinearMap.toContinuousLinearMap < 2 * π * ε / (2 * π + B q) := by
    obtain ⟨v, hv, hvp⟩ := isCompact_Icc.mem_uniformity_of_prod
      (f := fun p t ↦ (Je p q t (x q t)).toLinearMap.toContinuousLinearMap)
      ((hJex q).mono (prod_mono subset_rfl (subset_univ _))) hlam (Metric.dist_mem_uniformity
        (div_pos (by positivity) (hpos q) : 0 < 2 * π * ε / (2 * π + B q)))
    filter_upwards [hv] with p hp t ht using hvp p hp t ht
  filter_upwards [eventually_all.2 hclose, self_mem_nhdsWithin] with p hp hps z hz hzK
  rcases subset_preimage_truncation_union_iUnion_image_positiveEndChart (max R 2 + 1) hz with
    hzT | hzT
  · exact absurd hzT hzK
  obtain ⟨q, ζ, ⟨hζ1, hζ2⟩, rfl⟩ := mem_iUnion.1 hzT
  have hcmp := mul_norm_floerConformalJetCoeff_sub_le_of_endStructure ω hH hHs hx hJeq hK hu hux
    hps hlam q hζ1
  have hdist := hp q ζ.2 (Ico_subset_Icc_self hζ2)
  rw [dist_eq_norm] at hdist
  refine le_of_mul_le_mul_left (hcmp.trans ?_) (by positivity : 0 < 2 * π)
  calc _ ≤ (2 * π + B q) * (2 * π * ε / (2 * π + B q)) := by
        gcongr
        · exact (hpos q).le
        · exact hB q ζ.2 (Ico_subset_Icc_self hζ2)
    _ = 2 * π * ε := by field_simp [(hpos q).ne']

/-- **Continuity of the pair-of-pants operators along a family of end structures.** Let
`(J_p, K_s, K_t)`, for `p` in a subset `s` of a normed space `P`, be a family of Floer data on `S`
whose perturbation is fixed and equal to the pair-of-pants perturbation of period-one `C²`
Hamiltonians `H` beyond the height `R` of every end, and whose structures there are, in the
positive end chart `φ'_q`, structures `J_{p,q}(t)` of the end coordinate, `C¹` in `t` and the
point. Let `u` be `C¹` on `S`, with `u ∘ φ'_q` a one-periodic orbit `x_q` of the end Hamiltonian
`H'_q` beyond `R`, and let the structures be `C¹` jointly in the parameter, the domain point and
the target point along the graph of `u`, and the data `C²` along it. If the end structures along
the orbits, `(p, t) ↦ J_{p,q}(t)(x_q(t))`, are continuous on `s × ℝ`, then the realizations
`D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operators of the members depend
continuously on `p ∈ s` in the operator norm. -/
theorem continuousOn_floerConformalSobolevOperator_of_endStructure_family (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {Je : P → Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ p ∈ s, ∀ q,
      ContDiff ℝ 1 fun r : ℝ × V ↦ (Je p q r.1 r.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, ContinuousOn
      (fun r : P × ℝ ↦ (Je r.1 q r.2 (x q r.2)).toLinearMap.toContinuousLinearMap) (s ×ˢ univ))
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {R : ℝ}
    (hJeq : ∀ p ∈ s, ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (p, positiveEndChart q ζ) = Je p q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1) ∧
        Kt z = fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ p ∈ s, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun r : (P × (ℝ × ℝ)) × V ↦ (J r.1 r.2).toLinearMap.toContinuousLinearMap) ((p, z), u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hux : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → u (positiveEndChart q ζ) = x q ζ.2) :
    ContinuousOn (fun p ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u) s := by
  set S := thricePuncturedSphereReal
  set T := max R 2
  have hRT : R ≤ T := le_max_left _ _
  have hud (z : ℝ × ℝ) (hz : z ∈ S) : DifferentiableAt ℝ u z :=
    (hu z hz).differentiableAt one_ne_zero
  -- Every member has an essentially bounded coefficient field.
  have hM (p : P) (hp : p ∈ s) : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
      (volume.restrict S) := by
    obtain ⟨hF, hux', hδ⟩ :=
      isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_endStructure ω hH hHs hx hJeq hK
        hud hux hp
    exact ω.memLp_floerConformalJetCoeff_pairOfPants_of_tendstoUniformlyOn hH hHs
      (fun q ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt).continuousOn)
      (hJe p hp) (J := fun z ↦ J (p, z)) (R₁ := T + 1)
      (fun q ζ hζ ↦ hJeq p hp q ζ (by linarith)) (fun q z hz hzT ↦ hK q z hz (by linarith))
      (fun z hz ↦ (hJ p hp z hz).comp_prodMap_prodMk_right) hKs hKt hu hF hux' hδ
  simp only [floerConformalSobolevOperator_def]
  refine (continuousOn_jetOperator hM fun lam hlam ↦ ?_).clm_comp continuousOn_const
  -- On the compact truncation `S_{T+1}` the coefficient fields are jointly continuous in `(p, z)`;
  -- far out on each end they are uniformly close.
  refine tendsto_eLpNorm_top_sub_of_continuousAt_of_norm_sub_le (μ := volume)
    (M := fun p ↦ ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u)
    isOpen_thricePuncturedSphereReal.measurableSet (isCompact_preimage_truncation (T + 1)) hlam
    (eventually_nhdsWithin_of_forall fun p hp ↦ (hM p hp).aestronglyMeasurable)
    (fun z hzK ↦ ?_) fun ε hε ↦
      eventually_forall_norm_floerConformalJetCoeff_sub_le_of_endStructure ω hH hHs hx hJex hJeq
        hK hud hux hlam hε
  have hz := preimage_truncation_subset_thricePuncturedSphereReal (T + 1) hzK
  exact continuousAt_floerConformalJetCoeff_family ω (u := fun _ ↦ u) (p := (lam, z))
    (J := fun p y ↦ (J p y).toLinearMap.toContinuousLinearMap) (Ks := fun r ↦ Ks r.2)
    (Kt := fun r ↦ Kt r.2) (hJ lam hlam z hz)
    ((hKs z hz).comp ((lam, z), u z) (contDiffAt_fst.snd.prodMk contDiffAt_snd))
    ((hKt z hz).comp ((lam, z), u z) (contDiffAt_fst.snd.prodMk contDiffAt_snd))
    ((hu z hz).comp _ contDiffAt_snd)
    (isWeight_cylindricalWeight.continuousOn.continuousAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz))
    (isWeight_cylindricalWeight.pos _ hz)

/-- **The Fredholm property and the index of the pair-of-pants operator along a family of end
structures.** Let `(J_μ, K_s, K_t)`, for `μ` in a preconnected set `P` of real parameters, be a
family of Floer data on `S` as in
`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_of_endStructure_family`, along a
map `u` whose ends are the one-periodic orbits `x_q` beyond the height `R`. Suppose that the orbits
are nondegenerate, that the end Hamiltonians have globally Lipschitz suspended vector fields, and
that the structures of every member are compatible with `ω` along `u` (and hence, as the ends of
`u` are the orbits, its end structures are compatible with `ω` along the orbits). If the operator
of the member `μ₀` is Fredholm, then so is that of every member `μ₁ ∈ P`, with the same index. -/
theorem isFredholm_floerConformalSobolevOperator_and_index_eq_of_endStructure_family
    (ω : SymplecticForm V) {P : Set ℝ} (hP : IsPreconnected P) {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ P)
    (hμ₁ : μ₁ ∈ P) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {Je : ℝ → Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ μ ∈ P, ∀ q,
      ContDiff ℝ 1 fun r : ℝ × V ↦ (Je μ q r.1 r.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, ContinuousOn
      (fun r : ℝ × ℝ ↦ (Je r.1 q r.2 (x q r.2)).toLinearMap.toContinuousLinearMap) (P ×ˢ univ))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {R : ℝ}
    (hJeq : ∀ μ ∈ P, ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (μ, positiveEndChart q ζ) = Je μ q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1) ∧
        Kt z = fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ μ ∈ P, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun r : (ℝ × (ℝ × ℝ)) × V ↦ (J r.1 r.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hc : ∀ μ ∈ P, ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J (μ, z) (u z)))
    (hux : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → u (positiveEndChart q ζ) = x q ζ.2)
    (h : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J (μ₀, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J (μ₁, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J (μ₁, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
        (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J (μ₀, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u).index := by
  set S := thricePuncturedSphereReal
  set T := max R 2
  have hRT : R ≤ T := le_max_left _ _
  -- The end structures are compatible with `ω` along the orbits, which are `u` on the ends.
  have hJexc (μ : ℝ) (hμ : μ ∈ P) (q : Puncture) (t : ℝ) : ω.Compatible (Je μ q t (x q t)) := by
    have h := hc μ hμ _ (positiveEndChart_mem_thricePuncturedSphereReal (q := q) (z := (T, t))
      (by linarith [le_max_right R 2]))
    rwa [hJeq μ hμ q (T, t) hRT, hux q (T, t) hRT] at h
  -- Every member satisfies the semi-Fredholm estimate, so it has finite-dimensional kernel and
  -- closed range.
  have hest (μ : ℝ) (hμ : μ ∈ P) := by
    obtain ⟨hF, hux', hδ⟩ :=
      isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_endStructure ω hH hHs hx hJeq hK
        (fun z hz ↦ (hu z hz).differentiableAt one_ne_zero) hux hμ
    exact ω.exists_forall_norm_le_mul_norm_floerConformalSobolevOperator_add hH hHs hX hx hnd
      (hJe μ hμ) (hJexc μ hμ) (J := fun z ↦ J (μ, z)) (R₁ := T + 1)
      (fun q ζ hζ ↦ hJeq μ hμ q ζ (by linarith)) (fun q z hz hzT ↦ hK q z hz (by linarith))
      (fun z hz ↦ (hJ μ hμ z hz).comp_prodMap_prodMk_right) hKs hKt hu (hc μ hμ) hF hux' hδ
  set D : ℝ → H1 V S cylindricalWeight →L[ℝ] Lp V 2 (volume.restrict S) := fun μ ↦
    ω.floerConformalSobolevOperator S cylindricalWeight
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have hker (μ : ℝ) (hμ : μ ∈ P) : FiniteDimensional ℝ (D μ).ker := by
    obtain ⟨K, hK, hKS, C, hC⟩ := hest μ hμ
    exact finiteDimensional_ker_of_estimate isWeight_cylindricalWeight hK hKS _ hC
  have hrange (μ : ℝ) (hμ : μ ∈ P) : IsClosed ((D μ).range : Set (Lp V 2 (volume.restrict S))) := by
    obtain ⟨K, hK, hKS, C, hC⟩ := hest μ hμ
    exact isClosed_range_of_estimate isWeight_cylindricalWeight hK hKS _ hC
  -- The operators depend continuously on `μ`, so the Fredholm property and the index are
  -- constant on `P`.
  have hD : ContinuousOn D P :=
    ω.continuousOn_floerConformalSobolevOperator_of_endStructure_family hH hHs hx hJe hJex hJeq hK
      hJ hKs hKt hu hux
  have hFred (μ : ℝ) (hμ : μ ∈ P) : (D μ).IsFredholm :=
    hD.isFredholm_of_isPreconnected hker hrange hP hμ₀ h hμ
  exact ⟨hFred μ₁ hμ₁, hD.index_eq_of_isPreconnected hFred hP hμ₁ hμ₀⟩

end TauCeti.SymplecticForm
