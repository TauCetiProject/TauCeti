/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Index
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto

/-!
# The index is constant along the input-exchange family

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on the pair of pants
`S = ℂ ∖ {0, 1}`: the pair-of-pants datum far out on the two input ends, and on the output end the
pair-of-pants datum translated by `c`, which is `H_∞(t) dt` in the end chart `c + φ'_∞` recentred
at `c`. At each member the realization `D_u : W^{1,2}_0(S, F) → L²(S, F)` of the linearized
operator is Fredholm, and its index only depends on the end data of that member
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Index`). Since the end data move with
`c`, this file compares different members: the index along a member of the family is the index of
the pair of pants it is translated from
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_exchangePerturbation_eq_of_translate`).
At `c = 1` the member is the reflection of the pair of pants with exchanged inputs
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_exchangePerturbation_one`), so this
links the indices of the two pairs of pants whose products graded commutativity compares.

The comparison is a deformation in `c`.

* **Cut-off translations.** The map `ψ_c = Φ_{-c}`, for the diffeomorphisms `Φ_c` that transport
  the energy identity to the members of the family (`TauCeti.Floer.exchangeMap`), is the identity
  on the disc `|z| ≤ 3`, near the input ends, and the translation by `-c` off the disc `|z| < 8`,
  far out on the output end. It is smooth jointly in `c` and the point
  (`TauCeti.Floer.contDiff_uncurry_exchangeMap`), and for `|c| ≤ 1` it maps `S` to itself. Data
  `(J, K_s, K_t)` and a map `u` of a pair of pants, read through `ψ_c`, therefore have the end data
  of the member `c`, with the same orbits; so their linearized operator is Fredholm.
* **Continuity.** These operators depend continuously on `c ∈ [0, 1]` in operator norm, which by
  the local constancy of the index of a continuous Fredholm family
  (`ContinuousOn.index_eq_of_isPreconnected`) gives them all the index of the pair of pants at
  `c = 0`. Over a compact annulus their coefficient fields are jointly continuous in `c` and the
  point, and near the input ends they do not move. Far out on the output end the fields are those
  of the translates of the pair of pants, and these are, uniformly in `|c| ≤ 1`, close to the field
  of the pair of pants itself
  (`TauCeti.SymplecticForm.exists_forall_norm_floerConformalJetCoeff_comp_sub_sub_le`): the
  compact set off which the fields are close grows as the tolerance shrinks
  (`TauCeti.tendsto_eLpNorm_top_sub_of_forall_exists_isCompact`).
* **Changing the data and the map over the core.** At the member `c`, any data with the same end
  data and any map equal far out to the translate of the pair of pants give the same index
  (`index_floerConformalSobolevOperator_exchangePerturbation_eq_of_recentered_data` and
  `index_floerConformalSobolevOperator_exchangePerturbation_eq_of_map`, in the namespace
  `TauCeti.SymplecticForm`).

The facts about `ψ_c` used here are private to this file. The index is not computed here.

## Main results

* `TauCeti.SymplecticForm.index_floerConformalSobolevOperator_exchangePerturbation_eq_of_translate`:
  the linearized operator of a member `c` of the input-exchange family, along a map equal far out
  to the translate by `c` of a pair of pants, has the index of the linearized operator of the pair
  of pants.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product and its graded
  commutativity.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix A, on the stability of the Fredholm index under continuous deformations.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Topology Manifold

namespace TauCeti.Floer

/-- Near a point off the disc `|z| ≤ 8` the map `Φ_{-c}` is the translation by `-c`. -/
private theorem exchangeMap_neg_eventuallyEq_sub (c : ℝ) {z : ℝ × ℝ}
    (hz : 8 < ‖Complex.equivRealProdCLM.symm z‖) :
    exchangeMap (-c) =ᶠ[𝓝 z] fun w ↦ w - (c, 0) :=
  (exchangeMap_eventuallyEq_add hz).mono fun w hw ↦ by
    rw [hw]
    ext <;> simp [sub_eq_add_neg]

/-- For `|c| ≤ 1` the map `Φ_{-c}` maps the pair of pants `S = ℂ ∖ {0, 1}` to itself. -/
private theorem exchangeMap_neg_mem {c : ℝ} (hc : |c| ≤ 1) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) : exchangeMap (-c) z ∈ thricePuncturedSphereReal :=
  (exchangeMap_mem_thricePuncturedSphereReal_iff (by rwa [abs_neg]) z).2 hz

/-- Beyond a positive height of an input end, points lie in the disc `|z| < 3`. -/
private theorem norm_lt_three_of_pos_fst_positiveEndCoord {q : Puncture} (hq : q ≠ inf)
    {z : ℝ × ℝ} (hz : 0 < (positiveEndCoord q z).1) : ‖Complex.equivRealProdCLM.symm z‖ < 3 := by
  have h : ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ < 1 / 2 := by
    refine not_le.1 fun h ↦ (not_le.2 hz) ?_
    have h' := re_endCoord_nonpos_of_le_norm_sub_endCenter hq h
    rw [fst_positiveEndCoord]
    obtain rfl | rfl : q = zero ∨ q = one := by cases q <;> simp_all
    · rwa [endSign_zero, one_mul]
    · rwa [endSign_one, one_mul]
  linarith [norm_le_insert' (Complex.equivRealProdCLM.symm z) q.endCenter, norm_endCenter_le_one q]

/-- Beyond the height `1` of the output end, translates by at most `1` lie off the disc
`|z| ≤ 8`. -/
private theorem eight_lt_norm_add_of_one_lt_fst_positiveEndCoord_inf {c : ℝ} (hc : |c| ≤ 1)
    {z : ℝ × ℝ} (hz : 1 < (positiveEndCoord inf z).1) :
    8 < ‖Complex.equivRealProdCLM.symm (z + (c, 0))‖ := by
  rw [TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero]
  have hz0 : Complex.equivRealProdCLM.symm z ≠ 0 := fun h0 ↦ by
    have h8 := eight_lt_norm_of_one_lt_fst_positiveEndCoord_inf hz
    rw [h0, norm_zero] at h8
    norm_num at h8
  -- There `|z| > 2 exp (2π) ≥ 14`.
  have h14 := (lt_fst_positiveEndCoord_inf_iff hz0).1 hz
  rw [mul_one] at h14
  have h := norm_sub_le (Complex.equivRealProdCLM.symm z + c) (c : ℂ)
  rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at h
  linarith [fourteen_le_two_mul_exp_two_pi]

/-- Far out on an input end the map `Φ_c` is the identity near the point. -/
private theorem exchangeMap_eventuallyEq_id_of_pos {q : Puncture} (hq : q ≠ inf) {c : ℝ}
    {z : ℝ × ℝ} (hz : 0 < (positiveEndCoord q z).1) : exchangeMap c =ᶠ[𝓝 z] id :=
  exchangeMap_eventuallyEq_id (norm_lt_three_of_pos_fst_positiveEndCoord hq hz)

/-- Far out on the output end, recentred at `c` with `|c| ≤ 1`, the map `Φ_{-c}` is the
translation by `-c` near the point. -/
private theorem exchangeMap_neg_eventuallyEq_sub_of_one_lt {c : ℝ} (hc : |c| ≤ 1) {z : ℝ × ℝ}
    (hz : 1 < (positiveEndCoord inf z).1) :
    exchangeMap (-c) =ᶠ[𝓝 (z + (c, 0))] fun w ↦ w - (c, 0) :=
  exchangeMap_neg_eventuallyEq_sub c (eight_lt_norm_add_of_one_lt_fst_positiveEndCoord_inf hc hz)

/-- Far out on an input end the map `Φ_c` fixes the point. -/
private theorem exchangeMap_eq_self_of_pos {q : Puncture} (hq : q ≠ inf) {c : ℝ} {z : ℝ × ℝ}
    (hz : 0 < (positiveEndCoord q z).1) : exchangeMap c z = z :=
  (exchangeMap_eventuallyEq_id_of_pos hq hz).eq_of_nhds

/-- Far out on the output end recentred at `c`, the map `Φ_{-c}` undoes the recentring. -/
private theorem exchangeMap_neg_add_eq {c : ℝ} (hc : |c| ≤ 1) {z : ℝ × ℝ}
    (hz : 1 < (positiveEndCoord inf z).1) : exchangeMap (-c) (z + (c, 0)) = z := by
  rw [(exchangeMap_neg_eventuallyEq_sub_of_one_lt hc hz).eq_of_nhds, add_sub_cancel_right]

section EndData

variable {α M : Type*} {R₁ R : ℝ}

/-- Far out on an input end, a family equal to `J_q(t)` in the end chart still is when read
through `Φ_{-c}`. -/
private theorem comp_exchangeMap_neg_positiveEndChart_eq {J : ℝ × ℝ → α}
    {Je : Puncture → ℝ → α} (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hR₁ : R₁ ≤ R) (hR : 1 < R) (c : ℝ) (q : Puncture) (hq : q ≠ inf) (ζ : ℝ × ℝ)
    (hζ : R ≤ ζ.1) : J (exchangeMap (-c) (positiveEndChart q ζ)) = Je q ζ.2 := by
  rw [exchangeMap_eq_self_of_pos hq (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)]
  exact hJeq q ζ (hR₁.trans hζ)

/-- Far out on the output end recentred at `c`, a family equal to `J_∞(t)` in the standard end
chart reads as `J_∞(t)` through `Φ_{-c}`. -/
private theorem comp_exchangeMap_neg_positiveEndChart_inf_add_eq {J : ℝ × ℝ → α}
    {Je : Puncture → ℝ → α} (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hR₁ : R₁ ≤ R) {c : ℝ} (hc : |c| ≤ 1) (hR : 1 < R) (ζ : ℝ × ℝ) (hζ : R ≤ ζ.1) :
    J (exchangeMap (-c) (positiveEndChart inf ζ + (c, 0))) = Je inf ζ.2 := by
  rw [exchangeMap_neg_add_eq hc (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)]
  exact hJeq inf ζ (hR₁.trans hζ)

/-- Far out on an input end, data equal to the pair-of-pants perturbation of `H` still are when
read through `Φ_{-c}`. -/
private theorem comp_exchangeMap_neg_eq_pairOfPantsPerturbation {H : Puncture → ℝ → M → ℝ}
    {Ks Kt : ℝ × ℝ → M → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hR₁ : R₁ ≤ R) (hR : 1 < R) (c : ℝ) (q : Puncture) (hq : q ≠ inf) (z : ℝ × ℝ)
    (hz : z ∈ thricePuncturedSphereReal) (hzR : R ≤ (positiveEndCoord q z).1) :
    Ks (exchangeMap (-c) z) =
        (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
      Kt (exchangeMap (-c) z) =
        fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I := by
  rw [exchangeMap_eq_self_of_pos hq (by linarith)]
  exact hK q z hz (hR₁.trans hzR)

/-- Far out on the output end recentred at `c`, data equal to the pair-of-pants perturbation of
`H` read through `Φ_{-c}` are that perturbation at the point of the standard chart. -/
private theorem comp_exchangeMap_neg_add_eq_pairOfPantsPerturbation {H : Puncture → ℝ → M → ℝ}
    {Ks Kt : ℝ × ℝ → M → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hR₁ : R₁ ≤ R) {c : ℝ} (hc : |c| ≤ 1) (hR : 1 < R) (z : ℝ × ℝ)
    (hzR : R ≤ (positiveEndCoord inf z).1) :
    Ks (exchangeMap (-c) (z + (c, 0))) =
        (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
      Kt (exchangeMap (-c) (z + (c, 0))) =
        fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I := by
  rw [exchangeMap_neg_add_eq hc (by linarith)]
  exact hK inf z (mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord (by linarith))
    (hR₁.trans hzR)

end EndData

/-- A map read through the cut-off translation is as regular as the map. -/
private theorem contDiffAt_comp_exchangeMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × ℝ → E} {n : ℕ} {c : ℝ} {z : ℝ × ℝ} (hu : ContDiffAt ℝ n u (exchangeMap c z)) :
    ContDiffAt ℝ n (fun z ↦ u (exchangeMap c z)) z :=
  hu.comp z ((contDiff_uncurry_exchangeMap.comp (contDiff_const.prodMk contDiff_id)).of_le
    (by exact_mod_cast le_top)).contDiffAt

/-- Data read through the cut-off translation in the domain variable are as regular, jointly in
the domain and target points, as the data. -/
private theorem contDiffAt_comp_exchangeMap_prod {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] {g : (ℝ × ℝ) × E → W} {n : ℕ}
    {c : ℝ} {z : ℝ × ℝ} {y : E} (hg : ContDiffAt ℝ n g (exchangeMap c z, y)) :
    ContDiffAt ℝ n (fun p : (ℝ × ℝ) × E ↦ g (exchangeMap c p.1, p.2)) (z, y) :=
  hg.comp (z, y) (((contDiff_uncurry_exchangeMap.comp (contDiff_const.prodMk contDiff_fst)).prodMk
    contDiff_snd).of_le (by exact_mod_cast le_top)).contDiffAt

variable {V : Type*} [NormedAddCommGroup V]

/-- Along an input end, the loops of a map read through the cut-off translation are eventually
those of the map. -/
private theorem tendstoUniformlyOn_comp_exchangeMap {q : Puncture} (hq : q ≠ inf) (c : ℝ)
    {u : ℝ × ℝ → V} {x : ℝ → V}
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) x atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ u (exchangeMap (-c) (positiveEndChart q (s, t)))) x atTop
      (Icc 0 1) :=
  hux.congr ((eventually_gt_atTop 0).mono fun s hs t _ ↦ by
    have h := (exchangeMap_eventuallyEq_id_of_pos (c := -c) hq (z := positiveEndChart q (s, t))
      (by rw [fst_positiveEndCoord_positiveEndChart]; exact hs)).eq_of_nhds
    simp only [h, id_eq])

/-- Along the output end recentred at `c`, the loops of a map read through the cut-off translation
are eventually those of the map along the standard chart. -/
private theorem tendstoUniformlyOn_comp_exchangeMap_inf {c : ℝ} (hc : |c| ≤ 1) {u : ℝ × ℝ → V}
    {x : ℝ → V}
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) x atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ u (exchangeMap (-c) (positiveEndChart inf (s, t) + (c, 0)))) x
      atTop (Icc 0 1) :=
  hux.congr ((eventually_gt_atTop 1).mono fun s hs t _ ↦ by
    have h := (exchangeMap_neg_eventuallyEq_sub_of_one_lt hc (z := positiveEndChart inf (s, t))
      (by rw [fst_positiveEndCoord_positiveEndChart]; exact hs)).eq_of_nhds
    simp only [h, add_sub_cancel_right])

/-- Along an input end, the slice defects of a map read through the cut-off translation are
eventually those of the map. -/
private theorem tendstoUniformlyOn_sliceDefect_comp_exchangeMap [NormedSpace ℝ V] {q : Puncture}
    (hq : q ≠ inf) (c : ℝ) {X : ℝ → V → V} {u : ℝ × ℝ → V}
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect X (u ∘ positiveEndChart q) (s, t)) 0 atTop
      (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect X
      ((fun z ↦ u (exchangeMap (-c) z)) ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1) :=
  hδ.congr ((eventually_gt_atTop 0).mono fun s hs t _ ↦ Filter.EventuallyEq.sliceDefect_eq
    (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (0 : ℝ) < (s, t).1 from hs)) fun ζ hζ ↦ by
        have h := (exchangeMap_eventuallyEq_id_of_pos (c := -c) hq (z := positiveEndChart q ζ)
          (by rw [fst_positiveEndCoord_positiveEndChart]; exact hζ)).eq_of_nhds
        simp only [comp_apply, h, id_eq]))

/-- Along the output end recentred at `c`, the slice defects of a map read through the cut-off
translation are eventually those of the map along the standard chart. -/
private theorem tendstoUniformlyOn_sliceDefect_comp_exchangeMap_inf [NormedSpace ℝ V] {c : ℝ}
    (hc : |c| ≤ 1) {X : ℝ → V → V} {u : ℝ × ℝ → V}
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect X (u ∘ positiveEndChart inf) (s, t)) 0 atTop
      (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect X
      (fun ζ ↦ u (exchangeMap (-c) (positiveEndChart inf ζ + (c, 0)))) (s, t)) 0 atTop (Icc 0 1) :=
  hδ.congr ((eventually_gt_atTop 1).mono fun s hs t _ ↦ Filter.EventuallyEq.sliceDefect_eq
    (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (1 : ℝ) < (s, t).1 from hs)) fun ζ hζ ↦ by
        have h := (exchangeMap_neg_eventuallyEq_sub_of_one_lt hc (z := positiveEndChart inf ζ)
          (by rw [fst_positiveEndCoord_positiveEndChart]; exact hζ)).eq_of_nhds
        simp only [comp_apply, h, add_sub_cancel_right]))

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Far out on an input end, a map read through the cut-off translation solves the Floer equation
of data equal there to data for which the map itself solves it. -/
private theorem isComplexLinearMap_comp_exchangeMap (ω : SymplecticForm V) {q : Puncture}
    (hq : q ≠ inf) (c : ℝ) {J J' : ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hz : 0 < (positiveEndCoord q z).1) (hJ : J' z = J z)
    (hs : Ks' z = Ks z) (ht : Kt' z = Kt z)
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' z (u (exchangeMap (-c) z)))
      (ω.perturbedFDeriv Ks' Kt' (fun w ↦ u (exchangeMap (-c) w)) z : ℝ × ℝ →ₗ[ℝ] V) := by
  have h := exchangeMap_eventuallyEq_id_of_pos (c := -c) hq hz
  have hu : (fun w ↦ u (exchangeMap (-c) w)) =ᶠ[𝓝 z] u :=
    h.mono fun w hw ↦ by simp only [hw, id_eq]
  rw [ω.perturbedFDeriv_congr_of_eventuallyEq Ks' Kt' hu, ω.perturbedFDeriv_congr u hs ht,
    h.eq_of_nhds, id_eq, hJ]
  exact hF

/-- Far out on the output end recentred at `c`, a map read through the cut-off translation solves
the Floer equation of data equal there to the translates by `c` of data for which the map itself
solves it in the standard chart. -/
private theorem isComplexLinearMap_comp_exchangeMap_inf (ω : SymplecticForm V) {c : ℝ}
    (hc : |c| ≤ 1) {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} {z : ℝ × ℝ} (hz : 1 < (positiveEndCoord inf z).1)
    (hJ : J' (z + (c, 0)) = J z) (hs : Ks' (z + (c, 0)) = Ks z) (ht : Kt' (z + (c, 0)) = Kt z)
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J' (z + (c, 0)) (u (exchangeMap (-c) (z + (c, 0)))))
      (ω.perturbedFDeriv Ks' Kt' (fun w ↦ u (exchangeMap (-c) w)) (z + (c, 0)) :
        ℝ × ℝ →ₗ[ℝ] V) := by
  have h := exchangeMap_neg_eventuallyEq_sub_of_one_lt hc hz
  have hu : (fun w ↦ u (exchangeMap (-c) w)) =ᶠ[𝓝 (z + (c, 0))] fun w ↦ u (w - (c, 0)) :=
    h.mono fun w hw ↦ by simp only [hw]
  have hp : ω.perturbedFDeriv (fun w ↦ Ks (w - (c, 0))) (fun w ↦ Kt (w - (c, 0)))
      (fun w ↦ u (w - (c, 0))) (z + (c, 0)) = ω.perturbedFDeriv Ks Kt u z := by
    have := ω.perturbedFDeriv_comp_add_right Ks Kt u (-(c, 0)) (z + (c, 0))
    simp only [← sub_eq_add_neg, add_sub_cancel_right] at this
    exact this
  rw [ω.perturbedFDeriv_congr_of_eventuallyEq Ks' Kt' hu,
    ω.perturbedFDeriv_congr (Ks' := fun w ↦ Ks (w - (c, 0))) (Kt' := fun w ↦ Kt (w - (c, 0))) _
      (hs.trans (by simp)) (ht.trans (by simp)), hp, h.eq_of_nhds]
  simp only [add_sub_cancel_right]
  rw [hJ]
  exact hF

/-- On the disc `|z| < 3`, data and a map read through the cut-off translation have the coefficient
field of the data and the map themselves. -/
private theorem floerConformalJetCoeff_comp_exchangeMap_of_norm_lt (ω : SymplecticForm V)
    (ρ : ℝ × ℝ → ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (c : ℝ)
    {z : ℝ × ℝ} (hz : ‖Complex.equivRealProdCLM.symm z‖ < 3) :
    ω.floerConformalJetCoeff ρ (fun w ↦ J (exchangeMap (-c) w)) (fun w ↦ Ks (exchangeMap (-c) w))
        (fun w ↦ Kt (exchangeMap (-c) w)) (fun w ↦ u (exchangeMap (-c) w)) z =
      ω.floerConformalJetCoeff ρ J Ks Kt u z := by
  have h := exchangeMap_eventuallyEq_id (c := -c) hz
  have hz' : exchangeMap (-c) z = z := h.eq_of_nhds
  rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq ρ _ _ _
    (h.mono fun w hw ↦ by simp only [hw, id_eq] : (fun w ↦ u (exchangeMap (-c) w)) =ᶠ[𝓝 z] u)]
  exact ω.floerConformalJetCoeff_congr_data ρ u (by rw [hz']) (by rw [hz']) (by rw [hz'])

/-- Off the disc `|z| ≤ 8`, data and a map read through the cut-off translation have the
coefficient field of their translates by `c`. -/
private theorem floerConformalJetCoeff_comp_exchangeMap_of_lt_norm (ω : SymplecticForm V)
    (ρ : ℝ × ℝ → ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (c : ℝ)
    {z : ℝ × ℝ} (hz : 8 < ‖Complex.equivRealProdCLM.symm z‖) :
    ω.floerConformalJetCoeff ρ (fun w ↦ J (exchangeMap (-c) w)) (fun w ↦ Ks (exchangeMap (-c) w))
        (fun w ↦ Kt (exchangeMap (-c) w)) (fun w ↦ u (exchangeMap (-c) w)) z =
      ω.floerConformalJetCoeff ρ (fun w ↦ J (w - (c, 0))) (fun w ↦ Ks (w - (c, 0)))
        (fun w ↦ Kt (w - (c, 0))) (fun w ↦ u (w - (c, 0))) z := by
  have h := exchangeMap_neg_eventuallyEq_sub c hz
  have hz' : exchangeMap (-c) z = z - (c, 0) := h.eq_of_nhds
  rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq ρ _ _ _
    (h.mono fun w hw ↦ by simp only [hw] :
      (fun w ↦ u (exchangeMap (-c) w)) =ᶠ[𝓝 z] fun w ↦ u (w - (c, 0)))]
  exact ω.floerConformalJetCoeff_congr_data ρ _ (by rw [hz']) (by rw [hz']) (by rw [hz'])

/-- The coefficient fields of data and a map read through the cut-off translations `ψ_c` are
jointly continuous in `c` and the point, at every point of `S` and every `|c₀| ≤ 1`, when the data
are regular along the map. -/
private theorem continuousAt_floerConformalJetCoeff_comp_exchangeMap (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z) {c₀ : ℝ} (hc₀ : |c₀| ≤ 1)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    ContinuousAt (fun p : ℝ × (ℝ × ℝ) ↦ ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J (exchangeMap (-p.1) z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (exchangeMap (-p.1) z)) (fun z ↦ Kt (exchangeMap (-p.1) z))
      (fun z ↦ u (exchangeMap (-p.1) z)) p.2) (c₀, z) := by
  have hm := exchangeMap_neg_mem hc₀ hz
  have hΦ : ContDiff ℝ 3 fun p : ℝ × (ℝ × ℝ) ↦ exchangeMap (-p.1) p.2 :=
    contDiff_uncurry_exchangeMap.comp (contDiff_fst.neg.prodMk contDiff_snd)
  have hψ : ContDiff ℝ 3 fun p : (ℝ × (ℝ × ℝ)) × V ↦ (exchangeMap (-p.1.1) p.1.2, p.2) :=
    (hΦ.comp contDiff_fst).prodMk contDiff_snd
  have hJf := (hJ _ hm).comp (x := ((c₀, z), u (exchangeMap (-c₀) z)))
    (hψ.of_le (by norm_num)).contDiffAt
  have hKsf := (hKs _ hm).comp (x := ((c₀, z), u (exchangeMap (-c₀) z)))
    (hψ.of_le (by norm_num)).contDiffAt
  have hKtf := (hKt _ hm).comp (x := ((c₀, z), u (exchangeMap (-c₀) z)))
    (hψ.of_le (by norm_num)).contDiffAt
  have huf := (hu _ hm).comp (x := (c₀, z)) (hΦ.of_le (by norm_num)).contDiffAt
  exact ω.continuousAt_floerConformalJetCoeff_family
    (J := fun p y ↦ (J (exchangeMap (-p.1) p.2) y).toLinearMap.toContinuousLinearMap)
    (Ks := fun p ↦ Ks (exchangeMap (-p.1) p.2)) (Kt := fun p ↦ Kt (exchangeMap (-p.1) p.2))
    (u := fun c z ↦ u (exchangeMap (-c) z)) (p := (c₀, z)) hJf hKsf hKtf huf
    (isWeight_cylindricalWeight.continuousOn.continuousAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz))
    (isWeight_cylindricalWeight.pos z hz)

/-- Off the annulus `3 ≤ |z| ≤ r`, for `r = 2 exp (2π max T 1)`, the coefficient fields of data and
a map read through two cut-off translations `ψ_c` and `ψ_{c₀}`, with `|c|, |c₀| ≤ 1`, are within
`ε` of each other, provided that beyond the height `T` of the output end the fields of all the
translates by `|c| ≤ 1` are within `ε / 2` of the field of the data: near the input ends both are
the field of the data, and far out on the output end both are fields of translates. -/
private theorem norm_floerConformalJetCoeff_comp_exchangeMap_sub_le (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {T ε : ℝ} (hε : 0 < ε)
    (hT : ∀ c : ℝ, |c| ≤ 1 → ∀ z : ℝ × ℝ, T < (positiveEndCoord inf z).1 →
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (z - (c, 0)) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (z - (c, 0))) (fun z ↦ Kt (z - (c, 0))) (fun z ↦ u (z - (c, 0))) z -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ ε / 2)
    {c c₀ : ℝ} (hc : |c| ≤ 1) (hc₀ : |c₀| ≤ 1) {z : ℝ × ℝ}
    (hz : ‖Complex.equivRealProdCLM.symm z‖ < 3 ∨
      2 * Real.exp (2 * Real.pi * max T 1) < ‖Complex.equivRealProdCLM.symm z‖) :
    ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J (exchangeMap (-c) z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ Ks (exchangeMap (-c) z)) (fun z ↦ Kt (exchangeMap (-c) z))
        (fun z ↦ u (exchangeMap (-c) z)) z -
      ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J (exchangeMap (-c₀) z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ Ks (exchangeMap (-c₀) z)) (fun z ↦ Kt (exchangeMap (-c₀) z))
        (fun z ↦ u (exchangeMap (-c₀) z)) z‖ ≤ ε := by
  rcases hz with h3 | hrz
  · -- Near the input ends both fields are the field of the data.
    have e := ω.floerConformalJetCoeff_comp_exchangeMap_of_norm_lt cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u c h3
    have e₀ := ω.floerConformalJetCoeff_comp_exchangeMap_of_norm_lt cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u c₀ h3
    beta_reduce at e e₀
    rw [e, e₀, sub_self]
    exact (norm_zero (E := V × V × V →L[ℝ] V)).le.trans hε.le
  -- Far out on the output end both fields are fields of translates.
  have hr : 14 ≤ 2 * Real.exp (2 * Real.pi * max T 1) := (fourteen_le_two_mul_exp_two_pi).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (le_mul_of_one_le_right (by positivity) (le_max_right T 1))) (by norm_num))
  have hz0 : Complex.equivRealProdCLM.symm z ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hrz; linarith
  have hT' : T < (positiveEndCoord inf z).1 :=
    (le_max_left T 1).trans_lt ((lt_fst_positiveEndCoord_inf_iff hz0).2 hrz)
  have h8 : 8 < ‖Complex.equivRealProdCLM.symm z‖ := by linarith
  have e := ω.floerConformalJetCoeff_comp_exchangeMap_of_lt_norm cylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u c h8
  have e₀ := ω.floerConformalJetCoeff_comp_exchangeMap_of_lt_norm cylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u c₀ h8
  beta_reduce at e e₀
  rw [e, e₀]
  have h₁ := hT c hc z hT'
  have h₂ := hT c₀ hc₀ z hT'
  rw [norm_sub_rev (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J (z - (c₀, 0)) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (z - (c₀, 0)))
      (fun z ↦ Kt (z - (c₀, 0))) (fun z ↦ u (z - (c₀, 0))) z)] at h₂
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J (z - (c, 0)) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (z - (c, 0)))
      (fun z ↦ Kt (z - (c, 0))) (fun z ↦ u (z - (c, 0))) z)
    (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z)
    (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J (z - (c₀, 0)) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (z - (c₀, 0)))
      (fun z ↦ Kt (z - (c₀, 0))) (fun z ↦ u (z - (c₀, 0))) z)]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The cut-off translates of a pair of pants lie along the input-exchange family.** Let
`(J, K_s, K_t)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}` which far out on each end are
the structures `J_q(t)` and the pair-of-pants perturbation of `H`, and let `u` be a map solving
the Floer equation there and converging to nondegenerate orbits `x_q`, with the data regular and
compatible along `u`. For `0 ≤ c ≤ 1`, the data and the map read through the cut-off translation
`ψ_c` have the end data of the member `c` of the input-exchange family, with the output end
recentred at `c`; so their linearized operator is Fredholm and its coefficient field on conformal
jets is essentially bounded. -/
private theorem isFredholm_and_memLp_comp_exchangeMap (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : Puncture → ℝ → F → ℝ}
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
    (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J (exchangeMap (-c) z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (exchangeMap (-c) z)) (fun z ↦ Kt (exchangeMap (-c) z))
      (fun z ↦ u (exchangeMap (-c) z))).IsFredholm ∧
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J (exchangeMap (-c) z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (exchangeMap (-c) z)) (fun z ↦ Kt (exchangeMap (-c) z))
      (fun z ↦ u (exchangeMap (-c) z))) ∞
        (volume.restrict thricePuncturedSphereReal) := by
  have hcabs : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  set R := max R₁ 2
  have hR₁ : R₁ ≤ R := le_max_left _ _
  have hR : 1 < R := by linarith [le_max_right R₁ 2]
  -- Far out on an input end `ψ_c` is the identity, and on the recentred output end it is the
  -- translation by `-c`.
  have hid {q : Puncture} (hq : q ≠ inf) {z : ℝ × ℝ} (hz : R ≤ (positiveEndCoord q z).1) :
      exchangeMap (-c) z = z := exchangeMap_eq_self_of_pos hq (by linarith)
  have hsub {z : ℝ × ℝ} (hz : R ≤ (positiveEndCoord inf z).1) :
      exchangeMap (-c) (z + (c, 0)) = z :=
    exchangeMap_neg_add_eq hcabs (by linarith)
  have hJeq' := comp_exchangeMap_neg_positiveEndChart_eq hJeq hR₁ hR c
  have hJeq'_inf := comp_exchangeMap_neg_positiveEndChart_inf_add_eq hJeq hR₁ hcabs hR
  have hK' := comp_exchangeMap_neg_eq_pairOfPantsPerturbation hK hR₁ hR c
  have hK'_inf := comp_exchangeMap_neg_add_eq_pairOfPantsPerturbation hK hR₁ hcabs hR
  have hJ' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J (exchangeMap (-c) p.1) p.2).toLinearMap.toContinuousLinearMap)
      (z, u (exchangeMap (-c) z)) :=
    contDiffAt_comp_exchangeMap_prod (hJ _ (exchangeMap_neg_mem hcabs hz))
  have hKs' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      ContDiffAt ℝ 2 (uncurry fun z ↦ Ks (exchangeMap (-c) z)) (z, u (exchangeMap (-c) z)) :=
    contDiffAt_comp_exchangeMap_prod (hKs _ (exchangeMap_neg_mem hcabs hz))
  have hKt' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      ContDiffAt ℝ 2 (uncurry fun z ↦ Kt (exchangeMap (-c) z)) (z, u (exchangeMap (-c) z)) :=
    contDiffAt_comp_exchangeMap_prod (hKt _ (exchangeMap_neg_mem hcabs hz))
  have hu' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      ContDiffAt ℝ 1 (fun z ↦ u (exchangeMap (-c) z)) z :=
    contDiffAt_comp_exchangeMap (hu _ (exchangeMap_neg_mem hcabs hz))
  have hF' (q : Puncture) (hq : q ≠ inf) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hzR : R ≤ (positiveEndCoord q z).1) :=
    ω.isComplexLinearMap_comp_exchangeMap (J' := fun w ↦ J (exchangeMap (-c) w))
      (Ks' := fun w ↦ Ks (exchangeMap (-c) w)) (Kt' := fun w ↦ Kt (exchangeMap (-c) w)) hq c
      (by linarith) (by rw [hid hq hzR]) (by rw [hid hq hzR]) (by rw [hid hq hzR])
      (hF q z hz (hR₁.trans hzR))
  have hF'_inf (z : ℝ × ℝ) (hzR : R ≤ (positiveEndCoord inf z).1) :=
    ω.isComplexLinearMap_comp_exchangeMap_inf (J' := fun w ↦ J (exchangeMap (-c) w))
      (Ks' := fun w ↦ Ks (exchangeMap (-c) w)) (Kt' := fun w ↦ Kt (exchangeMap (-c) w)) hcabs
      (by linarith) (by rw [hsub hzR]) (by rw [hsub hzR]) (by rw [hsub hzR])
      (hF inf z (mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord (by linarith))
        (hR₁.trans hzR))
  have hux' (q : Puncture) (hq : q ≠ inf) := tendstoUniformlyOn_comp_exchangeMap hq c (hux q)
  have hδ' (q : Puncture) (hq : q ≠ inf) :=
    tendstoUniformlyOn_sliceDefect_comp_exchangeMap hq c (hδ q)
  exact ⟨ω.isFredholm_floerConformalSobolevOperator_of_recentered hω hH hHs hc₀ hc₁ hX hx hxp hnd
    hJe hJex hJx hJeq' hJeq'_inf hK' hK'_inf hJ' hKs' hKt' hu'
    (fun z hz ↦ hc _ (exchangeMap_neg_mem hcabs hz)) hF' hF'_inf hux'
    (tendstoUniformlyOn_comp_exchangeMap_inf hcabs (hux inf)) hδ'
    (tendstoUniformlyOn_sliceDefect_comp_exchangeMap_inf hcabs (hδ inf)),
    ω.memLp_floerConformalJetCoeff_of_recentered hH (fun q ↦ (hHs q).of_le (by norm_num)) hcabs
      (fun q ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt).continuousOn) hJe
      hJeq' hJeq'_inf hK' hK'_inf hJ' hKs' hKt' hu' hF' hF'_inf hux'
      (tendstoUniformlyOn_comp_exchangeMap_inf hcabs (hux inf)) hδ'
      (tendstoUniformlyOn_sliceDefect_comp_exchangeMap_inf hcabs (hδ inf))⟩

/-- **The cut-off translates of a pair of pants form a continuous family.** Under the hypotheses of
`isFredholm_and_memLp_comp_exchangeMap`, the linearized operators of the data and map read
through the cut-off translations `ψ_c` depend continuously on `c ∈ [0, 1]` in operator norm. Over
a compact annulus their coefficient fields are jointly continuous in `c` and the point; near the
input ends they do not move; and far out on the output end they are, uniformly in `c`, close to
the coefficient field of the pair of pants
(`exists_forall_norm_floerConformalJetCoeff_comp_sub_sub_le`). -/
private theorem continuousOn_floerConformalSobolevOperator_comp_exchangeMap (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {L : Puncture → ℝ≥0}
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
    (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1)) :
    ContinuousOn (fun c ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J (exchangeMap (-c) z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (exchangeMap (-c) z)) (fun z ↦ Kt (exchangeMap (-c) z))
      (fun z ↦ u (exchangeMap (-c) z))) (Icc 0 1) := by
  have hmemb (c : ℝ) (hcI : c ∈ Icc (0 : ℝ) 1) := isFredholm_and_memLp_comp_exchangeMap ω hω hH hHs
    hcI.1 hcI.2 hX hx hxp hnd hJe hJex hJx hJeq hK hJ hKs hKt hu hc hF hux hδ
  simp only [floerConformalSobolevOperator_def]
  refine (continuousOn_jetOperator (fun c hc ↦ (hmemb c hc).2) fun c₀ hc₀ ↦ ?_).clm_comp
    continuousOn_const
  refine tendsto_eLpNorm_top_sub_of_forall_exists_isCompact (μ := volume)
    (M := fun c ↦ ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J (exchangeMap (-c) z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (exchangeMap (-c) z)) (fun z ↦ Kt (exchangeMap (-c) z))
      (fun z ↦ u (exchangeMap (-c) z)))
    isOpen_thricePuncturedSphereReal.measurableSet hc₀
    (eventually_nhdsWithin_of_forall fun c hc ↦ (hmemb c hc).2.aestronglyMeasurable)
    fun ε hε ↦ ?_
  have hcabs {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : |c| ≤ 1 := abs_le.2 ⟨by linarith [hc.1], hc.2⟩
  -- Far out on the output end the fields are, uniformly in `c`, close to the field at `0`.
  have hS {ζ : ℝ × ℝ} (h : max R₁ 1 ≤ ζ.1) : positiveEndChart inf ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith [le_max_right R₁ 1])
  have hR {ζ : ℝ × ℝ} (h : max R₁ 1 ≤ ζ.1) :
      R₁ ≤ (positiveEndCoord inf (positiveEndChart inf ζ)).1 := by
    rw [fst_positiveEndCoord_positiveEndChart]; exact (le_max_left _ _).trans h
  obtain ⟨T, hT⟩ := ω.exists_forall_norm_floerConformalJetCoeff_comp_sub_sub_le hH
    ((hHs inf).of_le (by norm_num)) (hJe inf) (R₁ := max R₁ 1)
    (fun ζ hζ ↦ hJeq inf ζ ((le_max_left _ _).trans hζ)) (fun ζ hζ ↦ hK inf _ (hS hζ) (hR hζ))
    (fun ζ hζ ↦ (hu _ (hS hζ)).differentiableAt one_ne_zero) (fun ζ hζ ↦ hF inf _ (hS hζ) (hR hζ))
    (continuous_iff_continuousAt.2 fun t ↦ (hx inf t).continuousAt) (hxp inf) (hux inf) (hδ inf)
    (half_pos hε)
  set r := 2 * Real.exp (2 * Real.pi * max T 1)
  refine ⟨Complex.equivRealProdCLM.symm ⁻¹' (Metric.closedBall 0 r \ Metric.ball 0 3),
    Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
      ((isCompact_closedBall 0 r).diff Metric.isOpen_ball), fun z hz ↦ ?_, ?_⟩
  · -- On the annulus the fields are jointly continuous in `c` and the point.
    have hz3 : 3 ≤ ‖Complex.equivRealProdCLM.symm z‖ := by
      simpa [Metric.mem_ball, dist_zero_right] using hz.2
    exact ω.continuousAt_floerConformalJetCoeff_comp_exchangeMap hJ hKs hKt hu (hcabs hc₀)
      (mem_thricePuncturedSphereReal_iff.2
        ⟨fun h ↦ by rw [h, norm_zero] at hz3; norm_num at hz3,
          fun h ↦ by rw [h, norm_one] at hz3; norm_num at hz3⟩)
  -- Off the annulus the fields do not move near the input ends, and far out on the output end
  -- they stay within `ε / 2` of the field at `0`.
  refine eventually_nhdsWithin_of_forall fun c hc z _ hzK ↦ ?_
  refine ω.norm_floerConformalJetCoeff_comp_exchangeMap_sub_le hε hT (hcabs hc) (hcabs hc₀) ?_
  refine (lt_or_ge ‖Complex.equivRealProdCLM.symm z‖ 3).imp id fun h3 ↦ ?_
  by_contra h
  exact hzK ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using not_lt.1 h,
    by simpa [Metric.mem_ball, dist_zero_right] using h3⟩

/-- **The index is constant along the cut-off translates of a pair of pants.** Under the hypotheses
of `isFredholm_and_memLp_comp_exchangeMap`, for `0 ≤ c ≤ 1` the linearized operator of the data
and map read through the cut-off translation `ψ_c` has the index of the linearized operator of
the pair of pants itself: the family is continuous and Fredholm over `[0, 1]`, and `ψ_0` is the
identity. -/
private theorem index_floerConformalSobolevOperator_comp_exchangeMap (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {L : Puncture → ℝ≥0}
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
    (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1)) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J (exchangeMap (-c) z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (exchangeMap (-c) z)) (fun z ↦ Kt (exchangeMap (-c) z))
      (fun z ↦ u (exchangeMap (-c) z))).index =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index := by
  have h := (continuousOn_floerConformalSobolevOperator_comp_exchangeMap ω hω hH hHs hX hx hxp hnd
    hJe hJex hJx hJeq hK hJ hKs hKt hu hc hF hux hδ).index_eq_of_isPreconnected
    (fun c hcI ↦ (isFredholm_and_memLp_comp_exchangeMap ω hω hH hHs hcI.1 hcI.2 hX hx hxp hnd hJe
      hJex hJx hJeq hK hJ hKs hKt hu hc hF hux hδ).1) isPreconnected_Icc ⟨hc₀, hc₁⟩
    ⟨le_rfl, zero_le_one⟩
  simpa only [neg_zero, exchangeMap_zero, id] using h

/-- **The index is constant along the input-exchange family.** Let `F` be a finite-dimensional
complex inner product space whose symplectic form `ω` is `Im ⟪·, ·⟫`, let `H_q` be jointly `C³`
period-one Hamiltonians on the three ends of the pair of pants `S = ℂ ∖ {0, 1}`, with
nondegenerate one-periodic orbits `x_q` of the end Hamiltonians, and let `0 ≤ c ≤ 1`.

* Let `(J₀, K_s, K_t)` be Floer data of the pair of pants: `ω`-tame structures which, like `K_s`
  and `K_t`, are far out on each end the structures `J_q(t)` and the pair-of-pants perturbation of
  `H`; let `u₀` be a `C³` map on `S` solving their Floer equation far out and converging there to
  the orbits `x_q`, with the data regular and `ω`-compatible along `u₀`.
* Let `J₁` be `ω`-tame structures, `C¹` and `ω`-compatible on `S`, equal far out to `J_q(t)` on
  the input ends and on the output end recentred at `c`, and let `u₁` be a `C³` map on `S` equal
  far out to `u₀` on the input ends and to its translate `z ↦ u₀(z - c)` on the output end.

Then the realization `D_{u₁} : W^{1,2}_0(S, F) → L²(S, F)` of the linearized Floer operator of
`(J₁, K_c)`, for the member `K_c = TauCeti.Floer.exchangePerturbation H c` of the input-exchange
family, has the index of the realization `D_{u₀}` of the linearized Floer operator of the pair of
pants.

Reading the pair of pants through translations `ψ_c` of the domain by `-c`, cut off to the
identity near the input ends, gives a family of data and maps with the end data of the members of
the input-exchange family. Their linearized operators are Fredholm and depend continuously on `c`
in operator norm, so they all have the index of the pair of pants; at each member the data and the
map over the core do not change the index
(`index_floerConformalSobolevOperator_exchangePerturbation_eq_of_recentered_data`,
`index_floerConformalSobolevOperator_exchangePerturbation_eq_of_map`). -/
theorem index_floerConformalSobolevOperator_exchangePerturbation_eq_of_translate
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
    {Je : Puncture → ℝ → F → AlmostComplexStructure F}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (x q t)).toLinearMap.toContinuousLinearMap)
    {J₀ J₁ : ℝ × ℝ → F → AlmostComplexStructure F} {R₁ : ℝ}
    (hJeq₀ : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J₀ (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u₀ : ℝ × ℝ → F}
    (hJ₀ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J₀ p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u₀ z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u₀ z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u₀ z))
    (hJ₀t : ∀ z y, ω.Tames (J₀ z y))
    (hu₀ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 u₀ z)
    (hc₀' : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J₀ z (u₀ z)))
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀ z (u₀ z))
        (ω.perturbedFDeriv Ks Kt u₀ z : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u₀ (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u₀ ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hJeq₁ : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J₁ (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq₁_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J₁ (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hJ₁ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJ₁t : ∀ z y, ω.Tames (J₁ z y))
    (hJ₁c : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ω.Compatible (J₁ z y))
    {u₁ : ℝ × ℝ → F} (hu₁ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 u₁ z)
    (huu : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      u₁ z = u₀ z)
    (huu_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 → u₁ (z + (c, 0)) = u₀ z) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J₁ z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u₁).index =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J₀ z y).toLinearMap.toContinuousLinearMap) Ks Kt u₀).index := by
  have hcabs : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hu₀₁ (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : ContDiffAt ℝ 1 u₀ z :=
    (hu₀ z hz).of_le (by norm_num)
  set R := max R₁ 2
  have hR₁ : R₁ ≤ R := le_max_left _ _
  have hR : 1 < R := by linarith [le_max_right R₁ 2]
  have h1 {r : ℝ} (hr : R ≤ r) : 1 < r := hR.trans_le hr
  have hmem {z : ℝ × ℝ} (hz : 0 < (positiveEndCoord inf z).1) :=
    mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord hz
  -- Far out the structures `J₁` agree with `J₀`, at the recentred point on the output end.
  have hJJ {q : Puncture} (hq : q ≠ inf) {z : ℝ × ℝ} (hz : R ≤ (positiveEndCoord q z).1) :
      J₁ z = J₀ z := by
    have hz' := positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord
      (zero_lt_one.trans (h1 hz))
    rw [← hz', hJeq₁ q hq _ (hR₁.trans hz), hJeq₀ q _ (hR₁.trans hz)]
  have hJJ_inf {z : ℝ × ℝ} (hz : R ≤ (positiveEndCoord inf z).1) : J₁ (z + (c, 0)) = J₀ z := by
    have hz' := positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord
      (zero_lt_one.trans (h1 hz))
    rw [← hz', hJeq₁_inf _ (hR₁.trans hz), hJeq₀ inf _ (hR₁.trans hz)]
  -- Far out the member `c` has the perturbation of the pair of pants, recentred on the output end.
  have hKK {q : Puncture} (hq : q ≠ inf) {z : ℝ × ℝ} (hzS : z ∈ thricePuncturedSphereReal)
      (hz : R ≤ (positiveEndCoord q z).1) :=
    (exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord (H := H) hc₀ hc₁ hq
      (zero_lt_one.trans (h1 hz))).imp (fun h ↦ h.trans (hK q z hzS (hR₁.trans hz)).1.symm)
      (fun h ↦ h.trans (hK q z hzS (hR₁.trans hz)).2.symm)
  have hKK_inf {z : ℝ × ℝ} (hz : R ≤ (positiveEndCoord inf z).1) :=
    (exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord (H := H) hc₀ hc₁
      (h1 hz)).imp
      (fun h ↦ h.trans (hK inf z (hmem (zero_lt_one.trans (h1 hz))) (hR₁.trans hz)).1.symm)
      (fun h ↦ h.trans (hK inf z (hmem (zero_lt_one.trans (h1 hz))) (hR₁.trans hz)).2.symm)
  -- The map `u₀ ∘ ψ_c` solves the Floer equation of `(J₁, K_c)` far out and has its ends.
  have hF₁ (q : Puncture) (hq : q ≠ inf) (z : ℝ × ℝ) (hzS : z ∈ thricePuncturedSphereReal)
      (hz : R ≤ (positiveEndCoord q z).1) :=
    ω.isComplexLinearMap_comp_exchangeMap
      (Ks' := fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      hq c (zero_lt_one.trans (h1 hz)) (hJJ hq hz) (hKK hq hzS hz).1 (hKK hq hzS hz).2
      (hF q z hzS (hR₁.trans hz))
  have hF₁_inf (z : ℝ × ℝ) (hz : R ≤ (positiveEndCoord inf z).1) :=
    ω.isComplexLinearMap_comp_exchangeMap_inf
      (Ks' := fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      hcabs (h1 hz) (hJJ_inf hz) (hKK_inf hz).1 (hKK_inf hz).2
      (hF inf z (hmem (zero_lt_one.trans (h1 hz))) (hR₁.trans hz))
  have hux₁ (q : Puncture) (hq : q ≠ inf) := tendstoUniformlyOn_comp_exchangeMap hq c (hux q)
  have hδ₁ (q : Puncture) (hq : q ≠ inf) :=
    tendstoUniformlyOn_sliceDefect_comp_exchangeMap hq c (hδ q)
  have hux₁_inf := tendstoUniformlyOn_comp_exchangeMap_inf hcabs (hux inf)
  have hδ₁_inf := tendstoUniformlyOn_sliceDefect_comp_exchangeMap_inf hcabs (hδ inf)
  -- Change the map from `u₁` to `u₀ ∘ ψ_c`, then the data from `(J₁, K_c)` to the data read
  -- through `ψ_c`, and finally deform along the family.
  rw [ω.index_floerConformalSobolevOperator_exchangePerturbation_eq_of_map hω hH hHs hc₀ hc₁ hX hx
    hxp hnd hJe hJex hJx (R₁ := R) (fun q hq ζ hζ ↦ hJeq₁ q hq ζ (hR₁.trans hζ))
    (fun ζ hζ ↦ hJeq₁_inf ζ (hR₁.trans hζ)) (u := fun z ↦ u₀ (exchangeMap (-c) z))
    (fun q hq z hzS hz ↦ by
      rw [exchangeMap_eq_self_of_pos (c := -c) hq (zero_lt_one.trans (h1 hz))]
      exact huu q hq z hzS (hR₁.trans hz))
    (fun z hz ↦ by
      rw [exchangeMap_neg_add_eq hcabs (h1 hz)]
      exact huu_inf z (hR₁.trans hz))
    (fun z hz ↦ hJ₁ z hz _) (fun z hz ↦ hJ₁ z hz _) hJ₁t
    (fun z hz ↦ contDiffAt_comp_exchangeMap (hu₀₁ _ (exchangeMap_neg_mem hcabs hz)))
    (fun z hz ↦ (hu₁ z hz).sub
      (contDiffAt_comp_exchangeMap (hu₀ _ (exchangeMap_neg_mem hcabs hz))))
    (fun z hz ↦ hJ₁c z hz _) (fun z hz ↦ hJ₁c z hz _) hF₁ hF₁_inf hux₁ hux₁_inf hδ₁ hδ₁_inf,
    ω.index_floerConformalSobolevOperator_exchangePerturbation_eq_of_recentered_data hω hH hHs hc₀
      hc₁ hX hx hxp hnd hJe hJex hJx (R₁ := R) (R₁' := R)
      (fun q hq ζ hζ ↦ hJeq₁ q hq ζ (hR₁.trans hζ)) (fun ζ hζ ↦ hJeq₁_inf ζ (hR₁.trans hζ))
      (J' := fun z ↦ J₀ (exchangeMap (-c) z))
      (comp_exchangeMap_neg_positiveEndChart_eq hJeq₀ hR₁ hR c)
      (comp_exchangeMap_neg_positiveEndChart_inf_add_eq hJeq₀ hR₁ hcabs hR)
      (Ks' := fun z ↦ Ks (exchangeMap (-c) z)) (Kt' := fun z ↦ Kt (exchangeMap (-c) z))
      (comp_exchangeMap_neg_eq_pairOfPantsPerturbation hK hR₁ hR c)
      (comp_exchangeMap_neg_add_eq_pairOfPantsPerturbation hK hR₁ hcabs hR)
      (fun z hz ↦ hJ₁ z hz _)
      (fun z hz ↦ contDiffAt_comp_exchangeMap_prod (hJ₀ _ (exchangeMap_neg_mem hcabs hz)))
      (fun z hz ↦ contDiffAt_comp_exchangeMap_prod (hKs _ (exchangeMap_neg_mem hcabs hz)))
      (fun z hz ↦ contDiffAt_comp_exchangeMap_prod (hKt _ (exchangeMap_neg_mem hcabs hz))) hJ₁t
      (fun z y ↦ hJ₀t _ y)
      (fun z hz ↦ contDiffAt_comp_exchangeMap (hu₀₁ _ (exchangeMap_neg_mem hcabs hz)))
      (fun z hz ↦ hJ₁c z hz _) (fun z hz ↦ hc₀' _ (exchangeMap_neg_mem hcabs hz)) hF₁ hF₁_inf
      hux₁ hux₁_inf hδ₁ hδ₁_inf]
  exact ω.index_floerConformalSobolevOperator_comp_exchangeMap hω hH hHs hX hx hxp hnd hJe hJex hJx
    hJeq₀ hK hJ₀ hKs hKt hu₀₁ hc₀' hF hux hδ hc₀ hc₁

end TauCeti.SymplecticForm
