/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.InfinitesimalTranslation
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Surjectivity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Decay
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Perturbation
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# The glued pairs of pants form a path in the moduli space

Let `S = ℂ ∖ {0, 1}` be the pair of pants, in the real coordinates `ℝ × ℝ ≃ ℂ`, let `u` be a Floer
pair of pants in a symplectic vector space `(V, ω)` with asymptotic orbits `y_r` at the three ends,
and let `v` be a Floer cylinder from `y_q` to an orbit `x₊` breaking off the end `q`. When `(u, v)`
is regular, the gluing theorem corrects the pre-glued maps
`w_R = TauCeti.Floer.preglueEnd q (y q) u v R` by small sections `ξ_R ∈ W^{1,p}_0(S)` to solutions
`w_R + ξ_R` of the Floer equation
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Surjectivity`). This file
shows that the glued maps are points of the moduli space of Floer pairs of pants with the orbit
`y_q` replaced by `x₊`: they have finite energy, take values in the prescribed set, and converge to
the right orbits. The gluing parameter `R` therefore parametrizes a path in this moduli space, along
which the pairs of pants break into `(u, v)` as `R → ∞`, and which every sequence in the moduli
space converging to `(u, v)` eventually enters. In the study of the ends of the one-dimensional
moduli spaces of pairs of pants, whose boundary points are such broken configurations, this is the
construction of an end from a broken pair of pants.

The energy is bounded without computing it on the pre-glued maps. Any solution `w + ξ` with values
in a compact set, where `w` is a `C¹` map asymptotic to orbits together with its derivative and
`ξ ∈ W^{1,p}_0(S)`, has loops converging to these orbits, with converging actions, so that the
energy identity bounds its energy by the actions and the curvature of the perturbation
(`TauCeti.SymplecticForm.exists_forall_add_continuousValue_mem_floerPairsOfPants`). The bound does
not depend on `w`, hence not on `R`. The map `w` need not solve the equation, and it does not for
`w = w_R`.

## Main results

* `TauCeti.Floer.tendstoUniformly_fderiv_preglueEnd_comp_positiveEndChart_sub`: the asymptotics of
  the derivative of the pre-glued map at the three ends.
* `TauCeti.Floer.continuousOn_uncurry_preglueEnd_add_continuousValue`: `w_R(z) + ξ_R(z)` is
  continuous in `(R, z)` when `ξ_R` is continuous in `R`.
* `TauCeti.SymplecticForm.`
  `exists_eventually_forall_preglueEnd_add_continuousValue_mem_floerPairsOfPants`: solutions
  `w_R + ξ` with `ξ` small are Floer pairs of pants, with an energy bound independent of `R`.
* `TauCeti.SymplecticForm.exists_continuous_floerPairOfPantsSpace_of_broken`: a regular broken pair
  of pants is the limit of a path in the moduli space, which contains all pairs of pants close to
  the broken one, in the sense of sequences.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of the pair of pants.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing and on the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on gluing.
-/

public section

open Filter Set Topology Function MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ConformalSobolev
open scoped ENNReal NNReal Manifold

namespace TauCeti.Floer

/-- **The derivative of the pre-glued pair of pants at the ends.** Read in the positive end charts,
let the derivative of `u` along every end `p ≠ q` be asymptotic to `A_p(t)`, uniformly in `t`, and
let the derivative of `v` be asymptotic to `B(t)` as `s → ∞`. If `v` and the loop `x` have period
one in `t`, then for `R > 1` the derivative of the pre-glued pair of pants `preglueEnd q x u v R`
is asymptotic to `A_p(t)` along every end `p ≠ q`, and to `B(t)` along the end `q`. -/
theorem tendstoUniformly_fderiv_preglueEnd_comp_positiveEndChart_sub {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {q : Puncture} {x : ℝ → V} {u v : ℝ × ℝ → V}
    (hxp : Periodic x 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {A : Puncture → ℝ → ℝ × ℝ →L[ℝ] V} {B : ℝ → ℝ × ℝ →L[ℝ] V}
    (hu : ∀ p ≠ q, TendstoUniformly
      (fun s t ↦ fderiv ℝ (u ∘ positiveEndChart p) (s, t) - A p t) (fun _ ↦ 0) atTop)
    (hv : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t) - B t) (fun _ ↦ 0) atTop) {R : ℝ}
    (hR : 1 < R) (p : Puncture) :
    TendstoUniformly (fun s t ↦ fderiv ℝ (preglueEnd q x u v R ∘ positiveEndChart p) (s, t) -
      update A q B p t) (fun _ ↦ 0) atTop := by
  rcases eq_or_ne p q with rfl | hpq
  · -- Beyond the height `R + 1` the pre-glued map is the translate of `v` by `2R`.
    have h : TendstoUniformly (fun s t ↦ fderiv ℝ v (s - 2 * R, t) - B t) (fun _ ↦ 0) atTop :=
      fun U hU ↦ (map_sub_atTop_eq (2 * R)).le (hv U hU)
    refine tendstoUniformlyOn_univ.1 ((tendstoUniformlyOn_univ.2 h).congr ?_)
    filter_upwards [eventually_gt_atTop (R + 1)] with s hs t _
    beta_reduce
    rw [(preglueEnd_comp_positiveEndChart_eventuallyEq (ζ := (s, t)) hxp hvp (by linarith)
      hs).fderiv_eq, fderiv_comp_sub, update_self, Prod.mk_sub_mk, sub_zero]
  · refine tendstoUniformlyOn_univ.1 ((tendstoUniformlyOn_univ.2 (hu p hpq)).congr ?_)
    filter_upwards [eventually_gt_atTop 0] with s hs t _
    beta_reduce
    rw [(preglueEnd_comp_positiveEndChart_eventuallyEq_of_ne (ζ := (s, t)) hpq hs hR).fderiv_eq,
      update_of_ne hpq]

/-- **The glued maps depend continuously on the gluing parameter and the point.** If the correction
`ξ_R ∈ W^{1,p}_0(S)` depends continuously on `R > R₀`, for some `R₀ ≥ 1`, then so does
`w_R(z) + ξ_R(z)`, with `w_R = preglueEnd q x u v R`, on `(R₀, ∞) × S`. -/
theorem continuousOn_uncurry_preglueEnd_add_continuousValue {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {q : Puncture} {x : ℝ → V} {u v : ℝ × ℝ → V}
    (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ξ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p} {R₀ : ℝ} (hR₀ : 1 ≤ R₀)
    (hξ : ContinuousOn ξ (Ioi R₀)) :
    ContinuousOn (uncurry fun R z ↦ preglueEnd q x u v R z +
      continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
        (Ioi R₀ ×ˢ thricePuncturedSphereReal) := by
  refine ((contDiffOn_uncurry_preglueEnd (n := 1) hx hxp hu hv hvp).continuousOn.mono
    (prod_mono (Ioi_subset_Ioi hR₀) Subset.rfl)).add ?_
  have h : ContinuousOn (fun p' : ℝ × (ℝ × ℝ) ↦
      continuousValue p hasBoundedGeometry_cylindricalWeight (ξ p'.1))
        (Ioi R₀ ×ˢ thricePuncturedSphereReal) :=
    (continuousValue p hasBoundedGeometry_cylindricalWeight).continuous.comp_continuousOn
      (hξ.comp continuousOn_fst fun _ h ↦ h.1)
  exact h.eval continuousOn_snd

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer Real

section Membership

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V}

/-- **Glued pairs of pants have finite energy.** Let `K` be equal to `H_r(t) dt` beyond `T₀` on each
end `r`, for `1`-periodic Hamiltonians `H_r`, and let the perturbation be of class `C³` and
`J(z, x)` of class `C²` on `S × V`, for `S = ℂ ∖ {0, 1}`, with `J(z, x)` tamed by `ω` for `x` in the
compact set `B`. Suppose that beyond `T₀` the structures `J(z, x)` read in the positive end chart of
every end `r` are `J_r(t, x)`.

Let `u` be a `C¹` map on `S` asymptotic, with its derivative, to orbits `y_r` along the ends, and
let `v` be a `C¹` cylinder asymptotic to `y_q` as `s → -∞`, and with its derivative to an orbit `x₊`
as `s → ∞`. Let `u` and `v` take values in a compact set `B₀` of which `B` is a neighbourhood. For
`2 < p < ∞` there are `E` and `r > 0` such that, for every large gluing parameter `R` and every
`ξ ∈ W^{1,p}_0(S)` with `‖ξ‖ ≤ r`, if `w_R + ξ` is a `C³` solution of the Floer equation on `S`,
where `w_R = preglueEnd q (y q) u v R`, then it is a Floer pair of pants in `B` of energy at most
`E`, whose actions at the ends are those of the `y_r` for `r ≠ q` and of `x₊` for `r = q`. The maps
`u` and `v` need not solve any equation. -/
theorem exists_eventually_forall_preglueEnd_add_continuousValue_mem_floerPairsOfPants
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hKs : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {B₀ : Set V} (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀) {q : Puncture}
    {y : Puncture → ℝ → V} (hy : ∀ r t,
      HasDerivAt (y r) (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    {xp : ℝ → V}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t)) t)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huB : MapsTo u thricePuncturedSphereReal B₀)
    (huy : ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop)
    (hduy : ∀ r, TendstoUniformly (fun s t ↦ fderiv ℝ (u ∘ positiveEndChart r) (s, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t))) (fun _ ↦ 0) atTop)
    (hv : ContDiff ℝ 1 v) (hvB : ∀ z, v z ∈ B₀) (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) (y q) atBot)
    (hvxp : TendstoUniformly (fun s t ↦ v (s, t)) xp atTop)
    (hdvxp : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t))) (fun _ ↦ 0) atTop)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) :
    ∃ E, ∃ r > 0, ∀ᶠ R in atTop, ∀ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖ξ‖ ≤ r →
      ContDiffOn ℝ 3 (fun z ↦ preglueEnd q (y q) u v R z +
        continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) thricePuncturedSphereReal →
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
          (fun z ↦ preglueEnd q (y q) u v R z +
            continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) z = 0) →
      (fun z ↦ preglueEnd q (y q) u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) ∈
        ω.floerPairsOfPants K J H B E (fun r ↦
          ω.hamiltonianAction (positiveEndHamiltonian H r) (update y q xp r)) ∧
      ∀ r, TendstoUniformly (fun s t ↦ ((fun z ↦ preglueEnd q (y q) u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) ∘ positiveEndChart r) (s, t))
        (update y q xp r) atTop := by
  have hyper : Periodic (y q) 1 := fun t ↦ tendsto_nhds_unique (hvx.tendsto_at (t + 1))
    ((hvx.tendsto_at t).congr fun s ↦ (hvper s t).symm)
  have hxpper : Periodic xp 1 := fun t ↦ tendsto_nhds_unique (hvxp.tendsto_at (t + 1))
    ((hvxp.tendsto_at t).congr fun s ↦ (hvper s t).symm)
  have hy' (r : Puncture) (t : ℝ) : HasDerivAt (update y q xp r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (update y q xp r t)) t := by
    rcases eq_or_ne r q with rfl | hr
    · simpa only [update_self] using hxp t
    · simpa only [update_of_ne hr] using hy r t
  obtain ⟨E, hE⟩ := exists_forall_add_continuousValue_mem_floerPairsOfPants hKH hH hB hJt hJeq
    hKs hKt hJ hy'
  obtain ⟨r, hr, hmem⟩ := exists_pos_eventually_preglueEnd_add_continuousValue_mem hB₀ huB hvB
    hyper hvper (huy q) hvx hB₀B p
  have hHq := contDiff_uncurry_positiveEndHamiltonian
    (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q) hKs hKt)
  have hyq := contDiff_one_of_hasDerivAt_hamiltonianVectorField ω (hHq.of_le (by norm_num)) (hy q)
  refine ⟨E, r, hr, ?_⟩
  filter_upwards [hmem, eventually_gt_atTop 1] with R hmemR hR ξ hξ hs hF
  have hloop (r : Puncture) : TendstoUniformly (fun s t ↦
      (preglueEnd q (y q) u v R ∘ positiveEndChart r) (s, t)) (update y q xp r) atTop := by
    refine Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc (c := 1)
      (fun s t ↦ by simp only [comp_apply, positiveEndChart_add_one]) (fun t ↦ ?_) one_pos
      (tendstoUniformlyOn_preglueEnd_positiveEndChart (x := y) hyper hvper
        (fun _ ↦ (huy r).tendstoUniformlyOn) hvxp.tendstoUniformlyOn hR)
    rcases eq_or_ne r q with rfl | hr
    · simpa only [update_self] using hxpper t
    · simpa only [update_of_ne hr] using tendsto_nhds_unique ((huy r).tendsto_at (t + 1))
        (((huy r).tendsto_at t).congr fun s ↦ by
          simp only [comp_apply, positiveEndChart_add_one])
  refine ⟨hE hp hpt (contDiffOn_preglueEnd hyq hyper hu hv hvper hR.le) hloop (fun r ↦ ?_) ξ hs
    (hmemR ξ hξ) hF, fun r ↦ ?_⟩
  · convert tendstoUniformly_fderiv_preglueEnd_comp_positiveEndChart_sub (x := y q) hyper hvper
      (fun r _ ↦ hduy r) hdvxp hR r using 5 with s t
    rcases eq_or_ne r q with rfl | hr
    · simp only [update_self]
    · simp only [update_of_ne hr]
  · have h := (hloop r).add (tendstoUniformly_continuousValue_comp_positiveEndChart hp hpt ξ r)
    rw [add_zero] at h
    exact h

end Membership

/-- A bounded operator that is onto and whose kernel is zero or a line has a bounded right
inverse. -/
private theorem finiteDimensional_ker_and_exists_comp_eq_id {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : E →L[ℝ] F} (hT : Surjective T) (hk : T.ker = ⊥ ∨ Module.finrank ℝ T.ker = 1) :
    FiniteDimensional ℝ T.ker ∧ ∃ Q : F →L[ℝ] E, T.comp Q = .id ℝ F := by
  have hfd : FiniteDimensional ℝ T.ker := by
    rcases hk with hk | hk
    · rw [hk]
      infer_instance
    · exact .of_finrank_eq_succ hk
  exact ⟨hfd, (ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional_ker hT).imp
    fun _ ↦ ContinuousLinearMap.ext⟩

/-- If `K` is `H_r(t) dt` beyond `T₀` on the end `r`, then beyond `max T₀ 2` it is the pair-of-pants
perturbation of the Hamiltonians `H`. -/
private theorem eq_pairOfPantsPerturbation_of_le_fst_positiveEndCoord {X : Type*}
    {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → X → ℝ} {T₀ : ℝ} {r : Puncture}
    (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w) {z : ℝ × ℝ}
    (hz : max T₀ 2 ≤ (positiveEndCoord r z).1) (ζ : ℂ) :
    (fun x ↦ K (Complex.equivRealProdCLM.symm z) x ζ) =
      fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x ζ := by
  rw [fst_positiveEndCoord] at hz
  funext x
  rw [hKH _ _ ((le_max_left _ _).trans hz),
    pairOfPantsPerturbation_eq_smul_endAngularForm ((le_max_right _ _).trans hz)]

/-- An exponential bound for the values and the derivatives of a map near an orbit gives uniform
convergence of the derivatives. -/
private theorem tendstoUniformly_fderiv_sub_of_eventually_le_exp {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {w : ℝ × ℝ → V} (hw : ∀ s, Periodic (fun t ↦ w (s, t)) 1) {x : ℝ → V}
    {A : ℝ → ℝ × ℝ →L[ℝ] V} (hA : Periodic A 1) {κ C : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w (s, t) - x t‖ + ‖fderiv ℝ w (s, t) - A t‖ ≤ C * exp (-(κ * s))) :
    TendstoUniformly (fun s t ↦ fderiv ℝ w (s, t) - A t) (fun _ ↦ 0) atTop := by
  refine Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos (fun s t ↦ ?_)
    (fun _ ↦ rfl) (tendsto_const_mul_exp_neg_mul_atTop C hκ) (h.mono fun s hs t ht ↦ ?_)
  · simp only [hA t, fderiv_add_snd_of_periodic_snd (𝕜 := ℝ) (fun s t ↦ hw s t) s t]
  · rw [sub_zero]
    exact le_of_add_le_of_nonneg_right (hs t ht) (norm_nonneg _)

section Broken

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V}
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
  (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
  {L : Puncture → ℝ≥0}
  (hL : ∀ r, LipschitzWith (L r)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
  (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
    (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  {q : Puncture} {y : Puncture → ℝ → V} {xp : ℝ → V} {u v : ℝ × ℝ → V}

include hKH hH hB hJt hJeq hL hnd hKs hKt hJ

omit hB hL hnd in
/-- The Hamiltonians and almost complex structures at the ends are regular and periodic, and the
structures are tamed by `ω` on `B`. -/
private theorem contDiff_and_periodic_and_tames_end :
    (∀ r, ContDiff ℝ 3 (uncurry (H r))) ∧
      (∀ r, ContDiff ℝ 3 (uncurry (positiveEndHamiltonian H r))) ∧
      (∀ r, ContDiff ℝ 2 fun p : ℝ × V ↦ (Je r p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
      (∀ r, Periodic (Je r) 1) ∧ ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hHs (r : Puncture) : ContDiff ℝ 3 (uncurry (H r)) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r) (hKs.of_le (hle (n := 3)))
      (hKt.of_le (hle (n := 3)))
  exact ⟨hHs, fun r ↦ contDiff_uncurry_positiveEndHamiltonian (hHs r),
    fun r ↦ contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq
      (hJ.of_le (hle (n := 2))) (hJeq r), fun r ↦ periodic_of_forall_positiveEndChart_eq r (hJeq r),
    fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt (hJeq r)⟩

omit hKH hH hB hJt hJeq hL hnd in
/-- Floer pairs of pants are solutions of class `C³` of the Floer equation in operator form. -/
private theorem contDiffOn_and_floerOperator_eq_zero_of_mem_floerPairsOfPants {E : ℝ}
    {a : Puncture → ℝ} {w : ℝ × ℝ → V} (hw : w ∈ ω.floerPairsOfPants K J H B E a) :
    ContDiffOn ℝ 3 w thricePuncturedSphereReal ∧ ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w z = 0 := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  exact ⟨contDiffOn_of_mem_floerPairsOfPants (ℓ := 3) (hKs.of_le (hle (n := 4)))
    (hKt.of_le (hle (n := 4))) (hJ.of_le (hle (n := 3))) hw, fun z hz ↦
      (ω.floerOperator_eq_zero_iff J _ _ w z).2 (isComplexLinearMap_of_mem_floerPairsOfPants hw hz)⟩

/-- **The two levels of a broken pair of pants converge exponentially**, at a common rate `κ` and
with a common constant: the pair of pants `u` along all of its ends, and the cylinder `v` which
breaks off its end `q` at both of its ends. -/
private theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_broken
    (hu : ∃ E, u ∈ ω.floerPairsOfPants K J H B E fun r ↦
      ω.hamiltonianAction (positiveEndHamiltonian H r) (y r))
    (huy : ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop)
    (hy : ∀ t, HasDerivAt (y q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t)) t)
    (hv : ω.IsConnectingTrajectory (positiveEndHamiltonian H q) (Je q) B (y q) xp v) :
    ∃ κ > 0, ∃ C,
      (∀ᶠ s in atTop, ∀ r t, ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t))‖ ≤
            C * exp (-(κ * s))) ∧
      (∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - y q t‖ +
        ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t))‖ ≤
            C * exp (κ * s)) ∧
      ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
        ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t))‖ ≤
            C * exp (-(κ * s)) := by
  obtain ⟨-, hHe, hJe, hJp, hJet⟩ :=
    contDiff_and_periodic_and_tames_end hKH hH hJt hJeq hKs hKt hJ
  obtain ⟨E, hu⟩ := hu
  obtain ⟨κ₁, hκ₁, C₁, h₁⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp_of_mem_floerPairsOfPants
      hKH hH hB hJet hJeq hL hnd hKs hKt hJ hu huy
  obtain ⟨κ₂, hκ₂, C₂, R, h₂⟩ := hv.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp (hHe q)
    (periodic_positiveEndHamiltonian (hH q)) (hJe q) (hJp q) hB (hJet q) (hL q) hy
    (hnd q _ hv.left_periodic hy (hv.left_mem hB.isClosed)) hxp
    (hnd q _ hv.right_periodic hxp (hv.right_mem hB.isClosed))
  -- Weaken both estimates to the smaller rate and the larger constant.
  have hexp {κ' C' : ℝ} (hκ' : min κ₁ κ₂ ≤ κ') (hC' : C' ≤ max |C₁| |C₂|) (s : ℝ) :
      C' * exp (-(κ' * |s|)) ≤ max |C₁| |C₂| * exp (-(min κ₁ κ₂ * |s|)) := by gcongr
  have hC₁ : C₁ ≤ max |C₁| |C₂| := (le_abs_self _).trans (le_max_left _ _)
  have hC₂ : C₂ ≤ max |C₁| |C₂| := (le_abs_self _).trans (le_max_right _ _)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, max |C₁| |C₂|, ?_, ?_, ?_⟩
  · filter_upwards [h₁, eventually_ge_atTop 0] with s hs hs0 r t
    have h := hexp (min_le_left _ _) hC₁ s
    rw [abs_of_nonneg hs0] at h
    exact (hs r t).trans h
  · filter_upwards [eventually_le_atBot (-R), eventually_le_atBot 0] with s hs hs0 t ht
    simpa [abs_of_nonpos hs0] using ((h₂ s t ht).1 hs).trans (hexp (min_le_right _ _) hC₂ s)
  · filter_upwards [eventually_ge_atTop R, eventually_ge_atTop 0] with s hs hs0 t ht
    simpa [abs_of_nonneg hs0] using ((h₂ s t ht).2 hs).trans (hexp (min_le_right _ _) hC₂ s)

omit hL hnd in
/-- The loops to which a Floer pair of pants in `B` converges at the ends are one-periodic orbits of
the end Hamiltonians in `B`. -/
private theorem periodic_and_hasDerivAt_and_mem_of_tendstoUniformly {E : ℝ} {a : Puncture → ℝ}
    (hu : u ∈ ω.floerPairsOfPants K J H B E a)
    (huy : ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop)
    (r : Puncture) : Periodic (y r) 1 ∧ (∀ t, HasDerivAt (y r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t) ∧ ∀ t, y r t ∈ B := by
  obtain ⟨-, hHe, hJe, hJp, hJet⟩ := contDiff_and_periodic_and_tames_end hKH hH hJt hJeq hKs hKt hJ
  have h := isFloerHalfCylinder_comp_positiveEndChart_of_mem_floerPairsOfPants (hKH r) (hH r)
    (hJeq r) hKs hKt hJ hu (huy r)
  exact ⟨h.end_periodic, h.end_hasDerivAt ((hHe r).of_le (by norm_num))
    (periodic_positiveEndHamiltonian (hH r)) (hJe r).continuous hB (hJet r) (hJp r),
    h.end_mem hB.isClosed⟩

/-- Uniform bounds for the derivative of `u` in the metric of the cylindrical weight, for that of
`v`, and for the coefficient of the linearized operator of `v`. -/
private theorem exists_forall_norm_le_of_broken {E : ℝ}
    {a : Puncture → ℝ} (hu : u ∈ ω.floerPairsOfPants K J H B E a)
    (hv : ω.IsConnectingTrajectory (positiveEndHamiltonian H q) (Je q) B (y q) xp v) :
    ∃ C, (∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ C) ∧
      (∀ z, ‖fderiv ℝ v z‖ ≤ C) ∧ ∃ C', ∀ ζ, ‖ω.floerJetCoeff
        (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ C' := by
  obtain ⟨-, hHe, hJe, hJp, hJet⟩ :=
    contDiff_and_periodic_and_tames_end hKH hH hJt hJeq hKs hKt hJ
  have hHp := periodic_positiveEndHamiltonian (hH q)
  obtain ⟨Cu, hCu⟩ :=
    exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_mem_floerPairsOfPants hKH hH hB
      hJet hJeq hL hnd hKs hKt hJ hu
  obtain ⟨Cv, hCv⟩ := hv.exists_forall_norm_fderiv_le ((hHe q).of_le (by norm_num)) hHp
    (hJe q) hB (hJet q)
  exact ⟨max Cu Cv, fun z hz ↦ (hCu z hz).trans (le_max_left _ _),
    fun z ↦ (hCv z).trans (le_max_right _ _), hv.exists_forall_norm_floerJetCoeff_le (hHe q) hHp
      (hJe q) (hJp q) hB (hJet q)⟩

/-- The glued maps of a broken pair of pants with values in a compact set `B₀` of which `B` is a
neighbourhood are Floer pairs of pants in `B`, with the ends `y_r` for `r ≠ q` and `x₊` for
`r = q`. -/
private theorem exists_eventually_forall_mem_floerPairsOfPants_of_broken {E₀ : ℝ}
    (hu : u ∈ ω.floerPairsOfPants K J H B E₀ fun r ↦
      ω.hamiltonianAction (positiveEndHamiltonian H r) (y r))
    (huy : ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t)) t)
    (hv : ω.IsConnectingTrajectory (positiveEndHamiltonian H q) (Je q) B (y q) xp v)
    {B₀ : Set V} (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀)
    (huB₀ : MapsTo u thricePuncturedSphereReal B₀) (hvB₀ : ∀ z, v z ∈ B₀)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) :
    ∃ E, ∃ r > 0, ∀ᶠ R in atTop, ∀ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖ξ‖ ≤ r →
      ContDiffOn ℝ 3 (fun z ↦ preglueEnd q (y q) u v R z +
        continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) thricePuncturedSphereReal →
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
          (fun z ↦ preglueEnd q (y q) u v R z +
            continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) z = 0) →
      (fun z ↦ preglueEnd q (y q) u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) ∈
        ω.floerPairsOfPants K J H B E (fun r ↦
          ω.hamiltonianAction (positiveEndHamiltonian H r) (update y q xp r)) ∧
      ∀ r, TendstoUniformly (fun s t ↦ ((fun z ↦ preglueEnd q (y q) u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) ∘ positiveEndChart r) (s, t))
        (update y q xp r) atTop := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hy := periodic_and_hasDerivAt_and_mem_of_tendstoUniformly hKH hH hB hJt hJeq hKs hKt hJ
    hu huy
  obtain ⟨κ, hκ, C, huC, -, hvC⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_broken hKH hH hB hJt hJeq hL hnd
      hKs hKt hJ ⟨E₀, hu⟩ huy (hy q).2.1 hxp hv
  -- The coefficients of the limits of the derivatives have period one.
  have hA (r : Puncture) {x : ℝ → V} (hx : Periodic x 1) : Periodic (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (x t))) 1 := fun t ↦ by
    simp only [periodic_positiveEndHamiltonian (hH r) t, hx t]
  exact exists_eventually_forall_preglueEnd_add_continuousValue_mem_floerPairsOfPants hKH hH hB hJt
    hJeq (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2))) hB₀ hB₀B
    (fun r ↦ (hy r).2.1) hxp (contDiffOn_one_of_mem_floerPairsOfPants hu) huB₀ huy
    (fun r ↦ tendstoUniformly_fderiv_sub_of_eventually_le_exp
      (fun s t ↦ by simp only [comp_apply, positiveEndChart_add_one]) (hA r (hy r).1) hκ
        (huC.mono fun s hs t _ ↦ hs r t))
    (hv.contDiff_nat 1) hvB₀ hv.periodic hv.tendstoUniformly_atBot hv.tendstoUniformly_atTop
    (tendstoUniformly_fderiv_sub_of_eventually_le_exp hv.periodic (hA q hv.right_periodic) hκ hvC)
    hp hpt

variable (hu : ∃ E, u ∈ ω.floerPairsOfPants K J H B E fun r ↦
      ω.hamiltonianAction (positiveEndHamiltonian H r) (y r))
    (huy : ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t)) t)
    (hv : ω.IsConnectingTrajectory (positiveEndHamiltonian H q) (Je q) B (y q) xp v)
    (hnv : ∃ s t, v (s, t) ≠ v (0, t))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {CJ : ℝ} {KJ LG M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ' : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hXs : ∀ z y, DifferentiableAt ℝ
      (ω.hamiltonianVectorField fun x ↦ K (Complex.equivRealProdCLM.symm z) x 1) y)
    (hXt : ∀ z y, DifferentiableAt ℝ
      (ω.hamiltonianVectorField fun x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) y)
    (hsu : Surjective (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hku : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).ker = ⊥)
    (hsv : Surjective (ω.floerSobolevOperator p
      (fun w y ↦ (Je q w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) v))
    (hkv : Module.finrank ℝ (ω.floerSobolevOperator p
      (fun w y ↦ (Je q w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) v).ker = 1)

include hu huy hxp hv hnv hp hpt hJC hJ' hJ'K hJ'L hG hG'K hG'L hXs hXt hsu hku hsv hkv

/-- **The sections of the family glued from a regular broken pair of pants**, with their continuity,
their convergence to zero, the regularity of the glued maps, the Floer equation, and the converse
that every sequence of Floer pairs of pants converging to the broken one is eventually glued. -/
private theorem exists_tendsto_zero_and_floerOperator_eq_zero_of_broken :
    ∃ ξ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p,
      (∃ R₀, ContinuousOn ξ (Ioi R₀)) ∧ Tendsto ξ atTop (𝓝 0) ∧
      (∀ᶠ R in atTop,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ preglueEnd q (y q) u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
            thricePuncturedSphereReal ∧
        ∀ z ∈ thricePuncturedSphereReal,
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
            (fun z ↦ preglueEnd q (y q) u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) z = 0) ∧
      ∀ {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ},
        Tendsto R l atTop →
        (∀ k, ∃ E, w k ∈ ω.floerPairsOfPants K J H B E fun r ↦
          ω.hamiltonianAction (positiveEndHamiltonian H r) (update y q xp r)) →
        TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal →
        TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
          thricePuncturedSphereReal →
        TendstoLocallyUniformly
          (fun k ζ ↦ (w k ∘ positiveEndChart q) (ζ + (2 * R k, 0))) v l →
        TendstoLocallyUniformly
          (fun k ζ ↦ fderiv ℝ (w k ∘ positiveEndChart q) (ζ + (2 * R k, 0))) (fderiv ℝ v) l →
        ∃ R' : ι → ℝ, Tendsto (fun k ↦ R' k - R k) l (𝓝 0) ∧
          ∀ᶠ k in l, EqOn (w k) (fun z ↦ preglueEnd q (y q) u v (R' k) z +
            continuousValue p hasBoundedGeometry_cylindricalWeight (ξ (R' k)) z)
              thricePuncturedSphereReal := by
  obtain ⟨hHs, hHe, hJe, hJp, hJK⟩ := contDiff_and_periodic_and_tames_end hKH hH hJt hJeq hKs hKt hJ
  have hHp := periodic_positiveEndHamiltonian (hH q)
  obtain ⟨E, hu⟩ := hu
  have hy := periodic_and_hasDerivAt_and_mem_of_tendstoUniformly hKH hH hB hJt hJeq hKs hKt hJ
    hu huy
  obtain ⟨κ, hκ, C, huC, hvC, hvC'⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_broken hKH hH hB hJt hJeq hL hnd
      hKs hKt hJ ⟨E, hu⟩ huy (hy q).2.1 hxp hv
  have hmem {E : ℝ} {a : Puncture → ℝ} {w : ℝ × ℝ → V} (hw : w ∈ ω.floerPairsOfPants K J H B E a) :=
    contDiffOn_and_floerOperator_eq_zero_of_mem_floerPairsOfPants hKs hKt hJ hw
  -- The linearized operators have bounded right inverses.
  obtain ⟨-, Qu, hQu⟩ := finiteDimensional_ker_and_exists_comp_eq_id hsu (.inl hku)
  obtain ⟨hfd, Qv, hQv⟩ := finiteDimensional_ker_and_exists_comp_eq_id hsv (.inr hkv)
  obtain ⟨C₁, hC₁u, hC₁v, C₂, hC₂⟩ := exists_forall_norm_le_of_broken hKH hH hB hJt hJeq hL
    hnd hKs hKt hJ hu hv
  have hj := hv.memLp_jet_fderiv_apply_one_zero hp hpt (hHe q) hHp (hJe q) (hJp q) hB (hJK q)
    (hL q) (hy q).2.1 (hnd q _ hv.left_periodic (hy q).2.1 (hv.left_mem hB.isClosed)) hxp
    (hnd q _ hv.right_periodic hxp (hv.right_mem hB.isClosed))
    (by simp [LinearMap.range_eq_top.2 hsv])
  obtain ⟨z₀, hz₀⟩ := hv.exists_fderiv_apply_one_zero_ne_zero hnv
  obtain ⟨C', ξ, hξc, hξ, huniv⟩ :=
    exists_forall_exists_tendsto_eventually_eq_preglueEnd_add_continuousValue_of_regular
      (ω := ω) (ℓ := ⊤) le_top q hHs hH isOpen_univ (fun r ↦ (hJe r).contDiffOn)
      ((hJe q).of_le one_le_two) hJp hB (subset_univ _) hJK hL hnd (R₁ := max T₀ 2)
      (fun r ζ hζ ↦ hJeq r ζ ((le_max_left _ _).trans hζ))
      (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (fun r z _ hz ↦ ⟨eq_pairOfPantsPerturbation_of_le_fst_positiveEndCoord (hKH r) hz 1,
        eq_pairOfPantsPerturbation_of_le_fst_positiveEndCoord (hKH r) hz Complex.I⟩)
      (hy q).2.1 (hy q).1 (hy q).2.2 hxp hv.right_periodic (hv.right_mem hB.isClosed)
      (fun r _ ↦ (hy r).2.1) (fun r _ ↦ (hy r).1) (fun r _ ↦ (hy r).2.2)
      ((hmem hu).1.of_le (by norm_num)) (hmem hu).2 (hv.contDiff_nat 3) hv.periodic
      (fun z ↦ (ω.floerOperator_eq_zero_iff (fun p y ↦ Je q p.2 y) _ _ v z).2
        (hv.isComplexLinearMap z))
      hκ (huC.mono fun s hs t _ ↦ hs q t) (fun r _ ↦ huC.mono fun s hs t _ ↦ hs r t) hvC hvC'
      hC₁u hC₁v hC₂ hp hpt hJ (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJC hJ' hJ'K hJ'L hG
      hG'K hG'L hXs hXt hQu hku hQv hkv hj (z₀ := z₀) (m := innerSL ℝ (fderiv ℝ v z₀ (1, 0)))
      (by simpa using hz₀)
  refine ⟨ξ, hξc, squeeze_zero_norm' (hξ.mono fun R hR ↦ hR.2.1)
    (tendsto_const_mul_exp_neg_mul_atTop C' hκ), hξ.mono fun R hR ↦ hR.2.2, ?_⟩
  intro ι l _ w R hR hw hwu hdwu hwv hdwv
  choose Ew hw using hw
  refine huniv hR (fun k ↦ (hmem (hw k)).1) (fun k ↦ (hmem (hw k)).2) (fun r k ζ hζ ↦
    mapsTo_of_mem_floerPairsOfPants (hw k) (positiveEndChart_mem_thricePuncturedSphereReal
      (two_pos.trans_le ((le_max_right _ _).trans hζ)))) (.of_forall fun k ↦ ?_)
    (fun r hr ↦ .of_forall fun k ↦ ?_) hwu hdwu hwv hdwv
  · simpa only [update_self] using tendsto_hamiltonianAction_of_mem_floerPairsOfPants (hw k) q
  · simpa only [update_of_ne hr] using
      tendsto_hamiltonianAction_of_mem_floerPairsOfPants (hw k) r

/-- **A regular broken pair of pants is the limit of a path in the moduli space.** Let the
perturbation `K` and the structures `J(z, x)` on `S = ℂ ∖ {0, 1}` be smooth, equal to `H_r(t) dt`
and `J_r(t, x)` beyond `T₀` on each end `r`, for `1`-periodic Hamiltonians `H_r`, with `J(z, x)`
tamed by `ω` for `x` in the compact set `B`, in which the one-periodic orbits of the end
Hamiltonians are nondegenerate. Let `J`, its derivative `J'` in `x` and the derivative `G'` of the
zeroth-order term of the Floer equation be bounded, with `J'` and `G'` uniformly Lipschitz in `x`.

Let `u` be a Floer pair of pants with ends `y_r`, and `v` a nonstationary Floer trajectory from
`y_q` to the orbit `x₊` of the end Hamiltonian at `q`, both with values in a compact set `B₀` of
which `B` is a neighbourhood. For `2 < p < ∞`, suppose that `(u, v)` is regular of index one: the
linearized operators `D_u` on `W^{1,p}_0(S)` and `D_v` on `W^{1,p}(ℝ × S¹)` are onto, `D_u` is
injective and the kernel of `D_v` is a line.

Then there are `R₀` and maps `g_R` whose restrictions to `S`, for `R > R₀`, form a continuous path
in the moduli space `ω.floerPairOfPantsSpace K J H B` of Floer pairs of pants in `B` with the end
`x₊` at `q` and `y_r` at the other ends `r`, with the following properties.

* The energies of the `g_R` are bounded uniformly in `R > R₀`.
* As `R → ∞`, `g_R` converges to `u` locally uniformly on `S`, and `g_R(φ'_q(s + 2R, t))` converges
  to `v(s, t)` locally uniformly, where `φ'_q` is the positive end chart.
* Let `w_k` be Floer pairs of pants in `B` with the same ends as the `g_R` that converge to `(u, v)`
  with parameters `R_k → ∞`: `w_k → u` and `w_k(φ'_q(s + 2R_k, t)) → v(s, t)` locally uniformly
  with their first derivatives. Then there are `R'_k` with `R'_k - R_k → 0` such that
  `w_k = g_{R'_k}` on `S` for every large `k`. -/
theorem exists_continuous_floerPairOfPantsSpace_of_broken {B₀ : Set V} (hB₀ : IsCompact B₀)
    (hB₀B : B ∈ 𝓝ˢ B₀) (huB₀ : MapsTo u thricePuncturedSphereReal B₀) (hvB₀ : ∀ z, v z ∈ B₀) :
    ∃ (R₀ : ℝ) (g : ℝ → ℝ × ℝ → V)
      (G : Ioi R₀ → ω.floerPairOfPantsSpace K J H B (update y q xp)),
      (∀ R z, (G R).val z = g R z) ∧ Continuous G ∧
      (∃ E, ∀ R > R₀, g R ∈ ω.floerPairsOfPants K J H B E fun r ↦
        ω.hamiltonianAction (positiveEndHamiltonian H r) (update y q xp r)) ∧
      TendstoLocallyUniformlyOn g u atTop thricePuncturedSphereReal ∧
      TendstoLocallyUniformly
        (fun (R : ℝ) ζ ↦ g R (positiveEndChart q (ζ + (2 * R, 0)))) v atTop ∧
      ∀ {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ},
        Tendsto R l atTop →
        (∀ k, ∃ E, w k ∈ ω.floerPairsOfPants K J H B E fun r ↦
          ω.hamiltonianAction (positiveEndHamiltonian H r) (update y q xp r)) →
        TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal →
        TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
          thricePuncturedSphereReal →
        TendstoLocallyUniformly
          (fun k ζ ↦ (w k ∘ positiveEndChart q) (ζ + (2 * R k, 0))) v l →
        TendstoLocallyUniformly
          (fun k ζ ↦ fderiv ℝ (w k ∘ positiveEndChart q) (ζ + (2 * R k, 0))) (fderiv ℝ v) l →
        ∃ R' : ι → ℝ, Tendsto (fun k ↦ R' k - R k) l (𝓝 0) ∧
          ∀ᶠ k in l, R₀ < R' k ∧ EqOn (w k) (g (R' k)) thricePuncturedSphereReal := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨ξ, ⟨R₁, hξc⟩, hξ0, hξ, huniv⟩ := exists_tendsto_zero_and_floerOperator_eq_zero_of_broken
    hKH hH hB hJt hJeq hL hnd hKs hKt hJ hu huy hxp hv hnv hp hpt hJC hJ' hJ'K hJ'L hG hG'K hG'L hXs
    hXt hsu hku hsv hkv
  obtain ⟨E₀, hu₀⟩ := id hu
  have hy := periodic_and_hasDerivAt_and_mem_of_tendstoUniformly hKH hH hB hJt hJeq hKs hKt hJ
    hu₀ huy
  obtain ⟨E, r, hr, hmem⟩ := exists_eventually_forall_mem_floerPairsOfPants_of_broken hKH hH hB hJt
    hJeq hL hnd hKs hKt hJ hu₀ huy hxp hv hB₀ hB₀B huB₀ hvB₀ hp hpt
  -- Beyond `R₀` the glued maps are defined, continuous in `R`, and Floer pairs of pants.
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 ((hmem.and hξ).and
    ((tendsto_zero_iff_norm_tendsto_zero.1 hξ0).eventually_le_const hr))
  let g : ℝ → ℝ × ℝ → V := fun R z ↦ preglueEnd q (y q) u v R z +
    continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z
  let R₀ := max (max R₁ R₂) 1
  have hg {R : ℝ} (hR : R₀ < R) := by
    obtain ⟨⟨hm, hs, hF⟩, hn⟩ := hR₂ R (((le_max_right _ _).trans (le_max_left _ _)).trans hR.le)
    exact hm (ξ R) hn (hs.of_le (hle (n := 3))) hF
  have hyq := contDiff_one_of_hasDerivAt_hamiltonianVectorField ω
    (((contDiff_and_periodic_and_tames_end hKH hH hJt hJeq hKs hKt hJ).2.1 q).of_le (by norm_num))
    (hy q).2.1
  have hgc : ContinuousOn (uncurry g) (Ioi R₀ ×ˢ thricePuncturedSphereReal) :=
    continuousOn_uncurry_preglueEnd_add_continuousValue hyq (hy q).1
      (contDiffOn_one_of_mem_floerPairsOfPants hu₀) (hv.contDiff_nat 1) hv.periodic
      (le_max_right _ _) (hξc.mono (Ioi_subset_Ioi ((le_max_left _ _).trans (le_max_left _ _))))
  have hgc' : Continuous fun a : Ioi R₀ × thricePuncturedSphereReal ↦ g a.1 a.2 :=
    hgc.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)) fun a ↦ ⟨a.1.property, a.2.property⟩
  let G : Ioi R₀ → C(thricePuncturedSphereReal, V) := fun R ↦
    ⟨fun z ↦ g R z, hgc'.comp (.prodMk_right R)⟩
  refine ⟨R₀, g, fun R ↦ ⟨G R, (mem_floerPairOfPantsSpace_iff_of_forall_apply_eq fun _ ↦ rfl).2
    ⟨⟨E, (hg R.property).1⟩, (hg R.property).2⟩⟩, fun _ _ ↦ rfl,
    (ContinuousMap.continuous_of_continuous_uncurry G hgc').subtype_mk _, ⟨E, fun R hR ↦ (hg hR).1⟩,
    tendstoLocallyUniformlyOn_preglueEnd_add_continuousValue hξ0,
    tendstoLocallyUniformly_preglueEnd_add_continuousValue_positiveEndChart (hy q).1 hv.periodic
      hξ0, ?_⟩
  intro ι l _ w R hR hw hwu hdwu hwv hdwv
  obtain ⟨R', hRR', h⟩ := huniv hR hw hwu hdwu hwv hdwv
  have hR' : Tendsto R' l atTop := by simpa using hR.atTop_add hRR'
  exact ⟨R', hRR', (hR'.eventually_gt_atTop R₀).and h⟩

end Broken

end TauCeti.SymplecticForm
