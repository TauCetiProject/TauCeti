/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Constraint
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Dynamics.Flow.Translation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.UniformLimit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Basic
import TauCeti.Topology.Order.Compact
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Glued Floer pairs of pants with different gluing parameters are different

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}` whose end `q` converges to a one-periodic orbit
`x`, and let `v` be a Floer cylinder breaking off that end at `x`. For corrections
`ξ_R ∈ W^{1,p}_0(S)` tending to zero as `R → ∞`, consider the glued pairs of pants
`g_R(z) = w_R(z) + ξ'_R(z)`, with `w_R = TauCeti.Floer.preglueEnd q x u v R` and
`ξ'_R = TauCeti.ConformalSobolev.continuousValue p _ (ξ_R)`. For `2 < p < ∞` the bounded continuous
map `ξ'_R` represents the Sobolev section `ξ_R`; outside this range, where sections need not have
continuous representatives, the statements are about `ξ'_R` only. This file shows that if the `ξ_R`
satisfy the end constraint `TauCeti.Floer.endConstraint` for a hyperplane transverse to `v`,
then `R ↦ g_R` is injective for large `R`
(`TauCeti.SymplecticForm.exists_forall_eq_of_eqOn_preglueEnd_add_continuousValue`).

Let `g_R = g_{R'}` on `S` with `R` and `R'` large. Translated by `2R` along the end `q`, this map is
close to `v`, and so is its translate by `2R'`. A cylinder that converges at `+∞` and is not
constant in `s` is close to its own translate only if the translation is small, so `R' - R` is
close to zero. The end constraints say that `g_R` crosses the hyperplane at `s = z₀.1 + 2R` and at
`s = z₀.1 + 2R'` on the line `t = z₀.2`. The derivatives of the translates converge to that of `v`
(`TauCeti.SymplecticForm.tendstoLocallyUniformly_fderiv_comp_positiveEndChart_add`), so the crossing
is unique nearby, and `R = R'`.

This is the counterpart, at an end of the pair of pants, of
`TauCeti.SymplecticForm.exists_forall_eq_of_preglue_add_continuousValue_comp_add_eq` for a
trajectory broken once. The pair of pants has no translations, so here one constraint is enough.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of the pair of pants.
-/

public section

open Filter Set Topology Function MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ConformalSobolev
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer

section Shift

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {q : Puncture}
  {x xp : ℝ → V} {u v : ℝ × ℝ → V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p}

/-- If the glued pairs of pants with parameters `R_k → ∞` and `R'_k` are equal along the end `q`,
and `2R'_k - 2R_k → ∞`, then the cylinder `v` is stationary: near `v` in one reading, the maps are
near the end of `v` in the other. -/
private theorem forall_eq_of_tendsto_sub_atTop (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvp : ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (xp t))) (hξ : Tendsto ξ atTop (𝓝 0))
    {ι : Type*} {l : Filter ι} [l.NeBot] {R R' : ι → ℝ} (hR : Tendsto R l atTop)
    (hR' : Tendsto R' l atTop) (hd : Tendsto (fun k ↦ 2 * R' k - 2 * R k) l atTop)
    (heq : ∀ᶠ k in l, EqOn
      (fun z ↦ preglueEnd q x u v (R k) z +
        continuousValue p hasBoundedGeometry_cylindricalWeight (ξ (R k)) z)
      (fun z ↦ preglueEnd q x u v (R' k) z +
        continuousValue p hasBoundedGeometry_cylindricalWeight (ξ (R' k)) z)
      thricePuncturedSphereReal) (ζ : ℝ × ℝ) : v ζ = xp ζ.2 := by
  have hlim := tendstoLocallyUniformly_preglueEnd_add_continuousValue_positiveEndChart
    (q := q) (u := u) hx hv hξ
  refine tendsto_nhds_unique ((hlim.tendsto_at ζ).comp hR') ?_
  have hcv : Tendsto (fun k ↦ continuousValue p hasBoundedGeometry_cylindricalWeight (ξ (R k))
      (positiveEndChart q (ζ + (2 * R' k, 0)))) l (𝓝 0) := by
    have h := ((continuousValue (V := V) p
      hasBoundedGeometry_cylindricalWeight).continuous.tendsto 0).comp (hξ.comp hR)
    rw [map_zero] at h
    exact squeeze_zero_norm (fun k ↦ BoundedContinuousFunction.norm_coe_le_norm _ _)
      (by simpa using h.norm)
  have hvs : Tendsto (fun k ↦ v (ζ.1 + (2 * R' k - 2 * R k), ζ.2)) l (𝓝 (xp ζ.2)) :=
    (hvp ζ.2).comp (tendsto_atTop_add_const_left _ _ hd)
  rw [← add_zero (xp ζ.2)]
  refine (hvs.add hcv).congr' ?_
  filter_upwards [heq, hR.eventually_ge_atTop (max 0 (1 - ζ.1)), hd.eventually_ge_atTop 0,
    (hR'.const_mul_atTop two_pos).eventually_gt_atTop (-ζ.1)] with k hk hRk hdk hpos
  have hmem : positiveEndChart q (ζ + (2 * R' k, 0)) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by simp only [Prod.fst_add]; linarith)
  have hsplit : ζ + (2 * R' k, 0) =
      (ζ.1 + (2 * R' k - 2 * R k), ζ.2) + (2 * R k, 0) := by ext <;> simp; ring
  refine Eq.trans ?_ (hk hmem)
  simp only
  congr 1
  rw [hsplit, preglueEnd_positiveEndChart_add_of_one_le hx hv ((le_max_left _ _).trans hRk)
    (by linarith [(le_max_right _ _).trans hRk])]

/-- If the glued pairs of pants with parameters `R_k → ∞` and `R'_k → ∞` are equal and `v` is not
stationary, then `2R'_k - 2R_k → 0`. -/
private theorem tendsto_two_mul_sub_two_mul (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hvc : Continuous v)
    (hvp : ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (xp t))) (hvn : ¬ ∀ ζ, v ζ = xp ζ.2)
    (hξ : Tendsto ξ atTop (𝓝 0)) {R R' : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hR' : Tendsto R' atTop atTop)
    (heq : ∀ k, EqOn
      (fun z ↦ preglueEnd q x u v (R k) z +
        continuousValue p hasBoundedGeometry_cylindricalWeight (ξ (R k)) z)
      (fun z ↦ preglueEnd q x u v (R' k) z +
        continuousValue p hasBoundedGeometry_cylindricalWeight (ξ (R' k)) z)
      thricePuncturedSphereReal) :
    Tendsto (fun k ↦ 2 * R' k - 2 * R k) atTop (𝓝 0) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun l hl ↦ ?_
  rcases l.tendsto_atBot_or_nhds_or_atTop fun k ↦ 2 * R' k - 2 * R k with h | ⟨e, he⟩ | h
  · refine absurd (forall_eq_of_tendsto_sub_atTop hx hv hvp hξ (hR'.mono_left hl)
      (hR.mono_left hl) ?_ (.of_forall fun k ↦ (heq k).symm)) hvn
    exact (tendsto_neg_atBot_atTop.comp h).congr fun k ↦ by simp
  · -- A finite limit `e` is a period of `v` in the direction of `s`.
    have hlim := tendstoLocallyUniformly_preglueEnd_add_continuousValue_positiveEndChart
      (q := q) (u := u) hx hv hξ
    have hper (ζ : ℝ × ℝ) : v ζ = v (ζ + (e, 0)) := by
      refine TendstoLocallyUniformly.apply_eq_apply_add_of_tendsto_sub
        (u := fun k ζ ↦ preglueEnd q x u v (R k) (positiveEndChart q ζ) +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ (R k)) (positiveEndChart q ζ))
        (σ := fun k ↦ (2 * R k, 0)) (σ' := fun k ↦ (2 * R' k, 0))
        (hlim.comp_tendsto (hR.mono_left hl)) hvc.continuousAt
        (by simpa using he.prodMk_nhds tendsto_const_nhds)
        (((hlim.tendsto_at ζ).comp (hR'.mono_left hl)).congr' ?_)
      filter_upwards [hl ((hR'.const_mul_atTop two_pos).eventually_gt_atTop (-ζ.1))] with k hk
      exact (heq k (positiveEndChart_mem_thricePuncturedSphereReal
        (by simp only [Prod.fst_add]; linarith))).symm
    obtain rfl | he0 := eq_or_ne e 0
    · exact he
    refine absurd (fun ζ ↦ ?_) hvn
    -- Iterate the period towards `+∞`.
    have hp : Periodic (fun s ↦ v (s, ζ.2)) |e| := by
      have h' : Periodic (fun s ↦ v (s, ζ.2)) e := fun s ↦ by simpa using (hper (s, ζ.2)).symm
      rcases abs_choice e with h | h <;> rw [h]
      exacts [h', h'.neg]
    refine hp.eq_of_tendsto_of_tendsto_add_nsmul (z := ζ.1) (hvp ζ.2) ?_
    simp only [nsmul_eq_mul]
    exact tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 he0))
  · exact absurd (forall_eq_of_tendsto_sub_atTop hx hv hvp hξ (hR.mono_left hl)
      (hR'.mono_left hl) h (.of_forall heq)) hvn

end Shift

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {q : Puncture} {H : Puncture → ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ} {Ks Kt : ℝ × ℝ → V → ℝ}

/-- **Glued pairs of pants with different gluing parameters are different.** Let the data `J` and
`K = Ks ds + Kt dt` on `S` agree beyond the height `R₁` of the end `q` with the data `Je`,
`positiveEndHamiltonian H q` of the end, of class `C¹` and `C²`. Let the loop `x` and the cylinder
`v` have period one in `t`, and let `v(s, t)` converge to `x₊(t)` as `s → ∞`, for every `t`. Let
`ξ_R ∈ W^{1,p}_0(S)` tend to zero as `R → ∞` and satisfy, for large `R`, the end constraint of a
functional `m` at a point `z₀` with `m (∂s v z₀) ≠ 0`. Write `ξ'_R` for the bounded continuous map
`continuousValue p _ (ξ_R)`, which represents `ξ_R` when `2 < p < ∞`. Suppose that for large `R` the
glued maps `w_R + ξ'_R`, with `w_R = preglueEnd q x u v R`, are smooth solutions of the Floer
equation on `S`. Then for all large `R` and `R'`, the maps `w_R + ξ'_R` and `w_{R'} + ξ'_{R'}` agree
on `S` only if `R = R'`. -/
theorem exists_forall_eq_of_eqOn_preglueEnd_add_continuousValue (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x xp : ℝ → V} (hx : Periodic x 1) {u v : ℝ × ℝ → V}
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvp : ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (xp t)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {z₀ : ℝ × ℝ} {m : V →L[ℝ] ℝ} (hm : m (fderiv ℝ v z₀ (1, 0)) ≠ 0)
    {ξ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p} (hξ : Tendsto ξ atTop (𝓝 0))
    (hc : ∀ᶠ R in atTop, endConstraint q p z₀ m R (ξ R) = 0)
    (hG : ∀ᶠ R in atTop, ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ preglueEnd q x u v R z +
        continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
          thricePuncturedSphereReal ∧
      ∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (fun z ↦ preglueEnd q x u v R z +
            continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) z = 0) :
    ∃ R₀, ∀ R > R₀, ∀ R' > R₀,
      EqOn (fun z ↦ preglueEnd q x u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
        (fun z ↦ preglueEnd q x u v R' z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R') z)
        thricePuncturedSphereReal → R = R' := by
  set g : ℝ → ℝ × ℝ → V := fun R z ↦ preglueEnd q x u v R z +
    continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z
  by_contra! hcon
  choose R hRn R' hRn' heq hne using fun n : ℕ ↦ hcon n
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hRn n).le) tendsto_natCast_atTop_atTop
  have hR' : Tendsto R' atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hRn' n).le) tendsto_natCast_atTop_atTop
  have hlim := tendstoLocallyUniformly_preglueEnd_add_continuousValue_positiveEndChart
    (q := q) (u := u) hx hv hξ
  -- The translates along the end converge to `v` in `C¹`.
  obtain ⟨hvs, hd⟩ := ω.tendstoLocallyUniformly_fderiv_comp_positiveEndChart_add hH hHs hJe hJeq hK
    (w := fun k ↦ g (R k)) (hR.const_mul_atTop two_pos) ((hR.eventually hG).mono fun _ h ↦ h.1)
    ((hR.eventually hG).mono fun _ h ↦ h.2) (hlim.comp_tendsto hR)
  have hvn : ¬ ∀ ζ, v ζ = xp ζ.2 := fun h ↦ hm <| by
    have h1 : HasFDerivAt v (fderiv ℝ v z₀) z₀ :=
      (hvs.differentiable one_ne_zero z₀).hasFDerivAt
    have h2 := h1.comp_hasDerivAt z₀.1 ((hasDerivAt_id z₀.1).prodMk (hasDerivAt_const z₀.1 z₀.2))
    have h3 : (v ∘ fun s ↦ (id s, z₀.2)) = fun _ ↦ xp z₀.2 := funext fun s ↦ h _
    rw [h3] at h2
    rw [h2.unique (hasDerivAt_const _ _), map_zero]
  have hshift := tendsto_two_mul_sub_two_mul hx hv hvs.continuous hvp hvn hξ hR hR' heq
  -- Both constraints put the same translate on the level of `v z₀`, at nearby points.
  have hlevel : ∀ᶠ S in atTop, m (g S (positiveEndChart q (z₀ + (2 * S, 0)))) = m (v z₀) := by
    filter_upwards [hc, eventually_ge_atTop (max 0 (1 - z₀.1))] with S hS hS0
    exact (endConstraint_eq_zero_iff hx hv ((le_max_left _ _).trans hS0)
      (by linarith [(le_max_right _ _).trans hS0]) _).1 hS
  have h0 : ∀ᶠ k in atTop, 2 * R' k - 2 * R k = 0 := by
    refine TendstoLocallyUniformly.eventually_eq_zero_of_apply_add_smul_eq
      (w := fun k ζ ↦ (g (R k) ∘ positiveEndChart q) (ζ + (2 * R k, 0)))
      (hd.congr fun k ζ ↦ (fderiv_comp_add_right _).symm)
      (hvs.continuous_fderiv one_ne_zero).continuousAt hm hshift ?_
    filter_upwards [hR.eventually hlevel, hR'.eventually hlevel,
      (hR'.const_mul_atTop two_pos).eventually_gt_atTop (-z₀.1)] with k hk hk' hpos
    have hz : z₀ + (2 * R' k - 2 * R k) • ((1 : ℝ), (0 : ℝ)) + (2 * R k, 0) =
        z₀ + (2 * R' k, 0) := by ext <;> simp [add_assoc]
    simp only [comp_apply, hz, hk]
    rw [← hk']
    exact congrArg m (heq k (positiveEndChart_mem_thricePuncturedSphereReal
      (by simp only [Prod.fst_add]; linarith)))
  obtain ⟨k, hk⟩ := h0.exists
  exact hne k (by linarith)

end TauCeti.SymplecticForm
