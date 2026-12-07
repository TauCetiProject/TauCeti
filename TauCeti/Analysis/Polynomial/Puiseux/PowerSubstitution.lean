/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.SimpleRoots.Covering
public import TauCeti.Topology.Covering.PowerSubstitution
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Limit

/-!
# Continuous roots after a power substitution

A continuous monic family of degree `d` over a simply connected, locally path connected parameter
space and a punctured disc, separable at every point, splits into `d` pointwise distinct continuous
linear factors after the substitution `(w, t) ↦ (w, t ^ n)`, provided `d ! ∣ n` and the
substituted disc fits inside the original disc.

Over a disc rather than a punctured disc, with roots allowed to collide at the centre, the
continuous roots extend across the centre
(`TauCeti.Polynomial.exists_continuousOn_roots_add_pow_eq_sum_nsmul`). The family need not be
separable off the centre: it suffices that it has the same number `e` of distinct roots at every
other point, as for a family `Qᵏ` with `Q` separable off the centre. After the substitution
`y = c + ζ ^ n`, `e ! ∣ n`, the roots of the family are `∑ᵢ lᵢ • {u_i(ζ)}`, with `e` roots `u_i`
continuous on the whole disc and distinct off the centre, and constant multiplicities `lᵢ`. The
distinct roots are the roots of `∏_{w} (X - w)` over the distinct roots `w`, a separable family
whose coefficients are continuous off the centre
(`Polynomial.continuousAt_coeff_prod_roots_toFinset`); a continuous root keeps its multiplicity
there (`Polynomial.eventually_count_roots_eq`), which is therefore constant on the connected
punctured disc. Each root function converges at the centre to a root of the central member
(`TauCeti.Polynomial.exists_isRoot_tendsto_of_continuousOn`), and the factorization passes to the
limit (`TauCeti.Polynomial.eq_prod_X_sub_C_pow_of_continuousAt`, in
`TauCeti.Topology.Algebra.Polynomial.Basic`).

The analytic version, with ambient root functions on an open simply connected domain, is
`TauCeti.Polynomial.exists_analyticOnNhd_eq_prod_X_sub_C_powerSubstitution` in
`TauCeti.Analysis.Polynomial.Puiseux.Branches`.

## References

* S. McCallum, A. Parusiński, L. Paunescu, *Validity proof of Lazard's method for CAD
  construction*, Journal of Symbolic Computation 92 (2019), 52–69, Section 4.
-/

public section

noncomputable section

open Function Filter Metric Polynomial Set Topology

namespace TauCeti.Polynomial

/-- A continuous family of degree `d`, separable over a punctured disc, has `d` pointwise
distinct continuous root functions after a power substitution of exponent divisible by `d !`.
The parameter space can be any simply connected, locally path connected space. -/
theorem exists_continuousMap_isRoot_powerSubstitution
    {U : Type*} [TopologicalSpace U] [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    {d n : ℕ} {R R' : ℝ} {F : U × ↥(ball (0 : ℂ) R \ {0}) → ℂ[X]}
    (hF : ∀ i ≤ d, Continuous fun b => (F b).coeff i)
    (hdeg : ∀ b, (F b).natDegree = d) (hsep : ∀ b, (F b).Separable)
    (hn : n ≠ 0) (hR : R' ^ n ≤ R) (hdvd : d.factorial ∣ n) :
    ∃ r : Fin d → C(U × ↥(ball (0 : ℂ) R' \ {0}), ℂ), ∀ b,
      Injective (fun i => r i b) ∧ ∀ i, (F (powerSubstitution U hn hR b)).IsRoot (r i b) := by
  classical
  obtain hempty | ⟨⟨a⟩⟩ := isEmpty_or_nonempty (U × ↥(ball (0 : ℂ) R' \ {0}))
  · let := hempty
    exact ⟨fun _ => 0, fun b => isEmptyElim b⟩
  let B := U × ↥(ball (0 : ℂ) R \ {0})
  let Z := {q : B × ℂ // (F q.1).IsRoot q.2}
  let p : Z → B := fun q => q.val.1
  let q := powerSubstitution U hn hR
  -- Lift all points of one fibre, then use their root coordinates as the global labels.
  have hp : IsCoveringMap p := isCoveringMap_fst_isRoot hF hdeg hsep
  let : Finite (p ⁻¹' {q a}) := finite_preimage_fst_isRoot (hsep _).ne_zero
  have hcard : Nat.card (p ⁻¹' {q a}) = d := natCard_preimage_fst_isRoot (hdeg _) (hsep _)
  obtain ⟨L, hL, hinj⟩ := hp.exists_continuousMap_lifts_powerSubstitution hn hR a
    (by rwa [hcard])
  let := Fintype.ofFinite (p ⁻¹' {q a})
  let e : Fin d ≃ p ⁻¹' {q a} :=
    (Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card])).symm
  let r : Fin d → C(U × ↥(ball (0 : ℂ) R' \ {0}), ℂ) := fun i =>
    ⟨fun b => (L (e i) b).val.2,
      ((continuous_snd : Continuous (Prod.snd : B × ℂ → ℂ)).comp
        (continuous_subtypeVal : Continuous (Subtype.val : Z → B × ℂ))).comp (L (e i)).continuous⟩
  have hbase : ∀ i b, p (L (e i) b) = q b := fun i b => congrFun (hL (e i)).2 b
  refine ⟨r, fun b => ⟨?_, fun i => (hbase i b) ▸ (L (e i) b).property⟩⟩
  intro i j hij
  apply e.injective
  apply hinj b
  exact Subtype.ext (Prod.ext ((hbase i b).trans (hbase j b).symm) hij)

/-- A continuous monic family of degree `d`, separable over a punctured disc, splits into `d`
pointwise distinct continuous linear factors after a power substitution of exponent divisible by
`d !`. The parameter space can be any simply connected, locally path connected space. -/
theorem exists_continuousMap_prod_X_sub_C_powerSubstitution
    {U : Type*} [TopologicalSpace U] [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    {d n : ℕ} {R R' : ℝ} {F : U × ↥(ball (0 : ℂ) R \ {0}) → ℂ[X]}
    (hF : ∀ i ≤ d, Continuous fun b => (F b).coeff i)
    (hmonic : ∀ b, (F b).Monic) (hdeg : ∀ b, (F b).natDegree = d)
    (hsep : ∀ b, (F b).Separable) (hn : n ≠ 0) (hR : R' ^ n ≤ R) (hdvd : d.factorial ∣ n) :
    ∃ r : Fin d → C(U × ↥(ball (0 : ℂ) R' \ {0}), ℂ), ∀ b,
      Injective (fun i => r i b) ∧
      F (powerSubstitution U hn hR b) = ∏ i, (X - C (r i b)) := by
  obtain ⟨r, hr⟩ := exists_continuousMap_isRoot_powerSubstitution hF hdeg hsep hn hR hdvd
  exact ⟨r, fun b => ⟨(hr b).1, (Sym.toMonic_ofFn_eq_of_forall_isRoot (hmonic _) (hdeg _)
    (hr b).1 (hr b).2).symm.trans (Sym.toMonic_ofFn _)⟩⟩

/-- The punctured-disc stage of
`TauCeti.Polynomial.exists_continuousOn_roots_add_pow_eq_sum_nsmul`:
a family which off the centre is monic of degree `d`, separable, with continuous coefficients,
splits after the substitution `y = c + ζ ^ n` over the punctured disc into linear factors with
continuous, pairwise distinct roots. -/
private theorem exists_continuousOn_prod_X_sub_C_add_pow_of_ne {F : ℂ → ℂ[X]} {c : ℂ} {d n : ℕ}
    {R R' : ℝ} (hF : ∀ i ≤ d, ContinuousOn (fun y => (F y).coeff i) (ball c R \ {c}))
    (hmonic : ∀ y ∈ ball c R \ {c}, (F y).Monic)
    (hdeg : ∀ y ∈ ball c R \ {c}, (F y).natDegree = d)
    (hsep : ∀ y ∈ ball c R \ {c}, (F y).Separable) (hn : n ≠ 0) (hR : R' ^ n ≤ R)
    (hdvd : d.factorial ∣ n) :
    ∃ v : Fin d → ℂ → ℂ, (∀ i, ContinuousOn (v i) (ball 0 R' \ {0})) ∧
      (∀ ζ ∈ ball (0 : ℂ) R' \ {0}, F (c + ζ ^ n) = ∏ i, (X - C (v i ζ))) ∧
      ∀ ζ ∈ ball (0 : ℂ) R' \ {0}, Injective fun i => v i ζ := by
  classical
  have hmem : ∀ w ∈ ball (0 : ℂ) R \ {0}, c + w ∈ ball c R \ {c} := fun w hw =>
    ⟨by simpa [mem_ball_iff_norm] using hw.1, by simpa using hw.2⟩
  -- over the punctured disc the roots are the continuous roots of the power substitution
  obtain ⟨r, hr⟩ := exists_continuousMap_prod_X_sub_C_powerSubstitution (U := Unit)
    (F := fun b => F (c + (b.snd : ℂ)))
    (fun i hi => (hF i hi).comp_continuous (by fun_prop) fun b => hmem _ b.snd.property)
    (fun b => hmonic _ (hmem _ b.snd.property)) (fun b => hdeg _ (hmem _ b.snd.property))
    (fun b => hsep _ (hmem _ b.snd.property)) hn hR hdvd
  set v : Fin d → ℂ → ℂ := fun i ζ =>
    if h : ζ ∈ ball (0 : ℂ) R' \ {0} then r i ((), ⟨ζ, h⟩) else 0 with hv
  have hv_apply (i : Fin d) {ζ : ℂ} (h : ζ ∈ ball (0 : ℂ) R' \ {0}) :
      v i ζ = r i ((), ⟨ζ, h⟩) := by
    simp only [hv]
    exact dite_eq_left_of_eq_true (eq_true h)
  have hvc (i : Fin d) : ContinuousOn (v i) (ball 0 R' \ {0}) := by
    have h : (ball (0 : ℂ) R' \ {0}).domRestrict (v i) = fun x => r i ((), x) :=
      funext fun x => hv_apply i x.property
    rw [continuousOn_iff_continuous_domRestrict, h]
    fun_prop
  have hvF : ∀ ζ ∈ ball (0 : ℂ) R' \ {0}, F (c + ζ ^ n) = ∏ i, (X - C (v i ζ)) := fun ζ hζ => by
    simpa [hv_apply _ hζ] using (hr ((), ⟨ζ, hζ⟩)).2
  have hvinj : ∀ ζ ∈ ball (0 : ℂ) R' \ {0}, Injective fun i => v i ζ := fun ζ hζ => by
    simpa [hv_apply _ hζ] using (hr ((), ⟨ζ, hζ⟩)).1
  exact ⟨v, hvc, hvF, hvinj⟩

/-- The coefficients of `F (c + ζ ^ n)` are continuous at `ζ = 0` when those of `F` are
continuous on a disc about `c`. -/
private theorem continuousAt_coeff_add_pow {F : ℂ → ℂ[X]} {c : ℂ} {R : ℝ} {n k : ℕ}
    (hF : ContinuousOn (fun y => (F y).coeff k) (ball c R)) (h0 : c + 0 ^ n ∈ ball c R) :
    ContinuousAt (fun ζ : ℂ => (F (c + ζ ^ n)).coeff k) 0 :=
  (hF.continuousAt (isOpen_ball.mem_nhds h0)).comp_of_eq (f := fun ζ : ℂ => c + ζ ^ n)
    (by fun_prop) rfl

/-- The roots at the centre, from those nearby: if off `ζ = 0` the roots of `F (c + ζ ^ n)` are
`∑ᵢ lᵢ • {u_i(ζ)}`, with the `u_i` continuous on the disc, then so are those of `F c`, since the
factorization passes to the limit. -/
private theorem roots_eq_sum_nsmul_singleton_of_continuousOn {F : ℂ → ℂ[X]} {c : ℂ} {d e n : ℕ}
    {R R' : ℝ} (hF : ∀ i ≤ d, ContinuousOn (fun y => (F y).coeff i) (ball c R))
    (hmonic : ∀ y ∈ ball c R, (F y).Monic) (hdeg : ∀ y ∈ ball c R, (F y).natDegree = d)
    (hn : n ≠ 0) (hR : R' ^ n ≤ R) (hR' : 0 < R') {u : Fin e → ℂ → ℂ} {l : Fin e → ℕ}
    (huc : ∀ i, ContinuousOn (u i) (ball 0 R'))
    (hroots : ∀ ζ ∈ ball (0 : ℂ) R' \ {0}, (F (c + ζ ^ n)).roots = ∑ i, l i • {u i ζ})
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ ball (0 : ℂ) R' \ {0}) :
    (F (c + 0 ^ n)).roots = ∑ i, l i • {u i 0} := by
  classical
  have hpow : ∀ ζ ∈ ball (0 : ℂ) R', c + ζ ^ n ∈ ball c R := fun ζ hζ => by
    simpa [mem_ball_iff_norm] using mapsTo_pow_ball_zero hn hR hζ
  -- a monic polynomial over `ℂ` is the product of `X - w` over its roots
  have hsplit (P : ℂ[X]) (hP : P.Monic) : (P.roots.map fun w => X - C w).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP IsAlgClosed.card_roots_eq_natDegree
  have hPmonic (ζ : ℂ) : (∏ i, (X - C (u i ζ)) ^ l i).Monic :=
    monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow _
  have hProots (ζ : ℂ) : (∏ i, (X - C (u i ζ)) ^ l i).roots = ∑ i, l i • {u i ζ} := by
    rw [roots_prod _ _ (hPmonic ζ).ne_zero]
    simp only [Multiset.bind, Multiset.join, roots_pow, roots_X_sub_C,
      Finset.sum_eq_multiset_sum]
  have hsum : ∑ i, l i = d := by
    have h := congrArg Multiset.card (hroots ζ₀ hζ₀)
    rw [IsAlgClosed.card_roots_eq_natDegree, hdeg _ (hpow ζ₀ hζ₀.1), Multiset.card_sum] at h
    simpa using h.symm
  have h0 := eq_prod_X_sub_C_pow_of_continuousAt (F := fun ζ : ℂ => F (c + ζ ^ n)) (c := 0)
    (u := u) (l := l)
    (fun k hk => continuousAt_coeff_add_pow (hF k (hsum ▸ hk)) (hpow 0 (mem_ball_self hR')))
    (eventually_of_mem (ball_mem_nhds 0 hR') fun ζ hζ => (hdeg _ (hpow ζ hζ)).trans_le hsum.ge)
    (fun i => (huc i).continuousAt (ball_mem_nhds 0 hR')) (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds 0 hR')] with ζ hζ0 hζ
      rw [← hsplit _ (hmonic _ (hpow ζ hζ)), hroots ζ ⟨hζ, hζ0⟩, ← hProots,
        hsplit _ (hPmonic ζ)])
  rw [← hProots]
  exact congrArg roots h0

/-- The distinct roots of a family through a collision: for a continuous monic family of degree
`d` on `ball c R` with `e` distinct roots at every point but the centre, after the substitution
`y = c + ζ ^ n`, `e ! ∣ n`, there are `e` functions `u_i`, continuous on `ball 0 R'` and pairwise
distinct off `ζ = 0`, which off the centre are the distinct roots of `F (c + ζ ^ n)`. -/
private theorem exists_continuousOn_roots_toFinset_add_pow {F : ℂ → ℂ[X]} {c : ℂ} {d e n : ℕ}
    {R R' : ℝ} (hF : ∀ i ≤ d, ContinuousOn (fun y => (F y).coeff i) (ball c R))
    (hmonic : ∀ y ∈ ball c R, (F y).Monic) (hdeg : ∀ y ∈ ball c R, (F y).natDegree = d)
    (hcard : ∀ y ∈ ball c R, y ≠ c → (F y).roots.toFinset.card = e) (hn : n ≠ 0)
    (hR : R' ^ n ≤ R) (hR' : 0 < R') (hdvd : e.factorial ∣ n) :
    ∃ u : Fin e → ℂ → ℂ, (∀ i, ContinuousOn (u i) (ball 0 R')) ∧
      (∀ ζ ∈ ball (0 : ℂ) R' \ {0},
        (F (c + ζ ^ n)).roots.toFinset.val = Finset.univ.val.map fun i => u i ζ) ∧
      ∀ ζ ∈ ball (0 : ℂ) R', ζ ≠ 0 → Injective fun i => u i ζ := by
  classical
  have hpow : ∀ ζ ∈ ball (0 : ℂ) R', c + ζ ^ n ∈ ball c R := fun ζ hζ => by
    simpa [mem_ball_iff_norm] using mapsTo_pow_ball_zero hn hR hζ
  have hFdeg (y : ℂ) (hy : y ∈ ball c R) : (F y).degree = d := by
    rw [degree_eq_natDegree (hmonic y hy).ne_zero, hdeg y hy]
  -- the product of `X - w` over the distinct roots: off the centre it is monic, separable, of
  -- degree `e`, with continuous coefficients, so its roots continue over the punctured disc
  set G : ℂ → ℂ[X] := fun y => ∏ w ∈ (F y).roots.toFinset, (X - C w) with hG
  obtain ⟨v, hvc, hvG, hvinj⟩ := exists_continuousOn_prod_X_sub_C_add_pow_of_ne (F := G) (d := e)
    (fun i _ y hy => (continuousAt_coeff_prod_roots_toFinset (d := d)
      (fun k hk => (hF k hk).continuousAt (isOpen_ball.mem_nhds hy.1))
      (eventually_of_mem (isOpen_ball.mem_nhds hy.1) hFdeg)
      (eventually_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hy) fun z hz => by
        rw [hcard z hz.1 hz.2, hcard y hy.1 hy.2]) i).continuousWithinAt)
    (fun y _ => monic_prod_of_monic _ _ fun w _ => monic_X_sub_C w)
    (fun y hy => by
      rw [hG, natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C w]
      simp [hcard y hy.1 hy.2])
    (fun y _ => separable_prod_X_sub_C_iff'.2 fun _ _ _ _ h => h) hn hR hdvd
  have hvroots : ∀ ζ ∈ ball (0 : ℂ) R' \ {0},
      (F (c + ζ ^ n)).roots.toFinset.val = Finset.univ.val.map fun i => v i ζ := fun ζ hζ => by
    have h := congrArg roots (hvG ζ hζ)
    have hmap : (Finset.univ.val.map fun i => X - C (v i ζ)) =
        (Finset.univ.val.map fun i => v i ζ).map fun w => X - C w := by
      simp only [Multiset.map_map, Function.comp_def]
    rwa [hG, roots_prod_X_sub_C, Finset.prod_eq_multiset_prod, hmap,
      roots_multiset_prod_X_sub_C] at h
  -- each root converges at the centre, to a root of `F c`; extend it by its limit
  have hlim (i : Fin e) : ∃ w, Tendsto (v i) (𝓝[≠] 0) (𝓝 w) := by
    obtain ⟨w, -, hw⟩ := exists_isRoot_tendsto_of_continuousOn
      (by simp [Complex.rank_real_complex]) (d := d) (F := fun ζ : ℂ => F (c + ζ ^ n))
      (fun k hk => continuousAt_coeff_add_pow (hF k hk) (hpow 0 (mem_ball_self hR')))
      (eventually_of_mem (ball_mem_nhds 0 hR') fun ζ hζ => hFdeg _ (hpow ζ hζ)) hR' (hvc i)
      fun ζ hζ => (mem_roots (hmonic _ (hpow ζ hζ.1)).ne_zero).1 (by
        rw [← Multiset.mem_toFinset, ← Finset.mem_val, hvroots ζ hζ]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
    exact ⟨w, hw⟩
  choose w hw using hlim
  set u : Fin e → ℂ → ℂ := fun i => update (v i) 0 (w i)
  have hu (i : Fin e) {ζ : ℂ} (hζ : ζ ≠ 0) : u i ζ = v i ζ := update_of_ne hζ _ _
  refine ⟨u, fun i ζ hζ => ?_, fun ζ hζ => by simpa only [hu _ hζ.2] using hvroots ζ hζ,
    fun ζ hζ hζ0 => by simpa only [hu _ hζ0] using hvinj ζ ⟨hζ, hζ0⟩⟩
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · exact (continuousAt_update_same.2 (hw i)).continuousWithinAt
  · exact (((hvc i).continuousAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hζ, hζ0⟩)).congr
      (eventually_of_mem (isOpen_ne.mem_nhds hζ0) fun z hz => (hu i hz).symm)).continuousWithinAt

/-- Off the centre, a continuous root `u ζ` of `F (c + ζ ^ n)` keeps its multiplicity, which is
locally constant by `Polynomial.eventually_count_roots_eq`, hence constant on the connected
punctured disc. -/
private theorem count_roots_add_pow_eq {F : ℂ → ℂ[X]} {c : ℂ} {d e n : ℕ} {R R' : ℝ}
    (hF : ∀ i ≤ d, ContinuousOn (fun y => (F y).coeff i) (ball c R))
    (hmonic : ∀ y ∈ ball c R, (F y).Monic) (hdeg : ∀ y ∈ ball c R, (F y).natDegree = d)
    (hcard : ∀ y ∈ ball c R, y ≠ c → (F y).roots.toFinset.card = e) (hn : n ≠ 0)
    (hR : R' ^ n ≤ R) (hR' : 0 < R') {u : ℂ → ℂ} (huc : ContinuousOn u (ball 0 R'))
    (hmem : ∀ ζ ∈ ball (0 : ℂ) R' \ {0}, u ζ ∈ (F (c + ζ ^ n)).roots) {ζ ζ₀ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) R' \ {0}) (hζ₀ : ζ₀ ∈ ball (0 : ℂ) R' \ {0}) :
    (F (c + ζ ^ n)).roots.count (u ζ) = (F (c + ζ₀ ^ n)).roots.count (u ζ₀) := by
  refine (isConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) (0 : ℂ)
    hR').isPreconnected.constant (f := fun ζ => (F (c + ζ ^ n)).roots.count (u ζ))
    (fun ζ₁ hζ₁ => ContinuousAt.continuousWithinAt ?_) hζ hζ₀
  have hy₁ : c + ζ₁ ^ n ∈ ball c R \ {c} :=
    ⟨by simpa [mem_ball_iff_norm] using mapsTo_pow_ball_zero hn hR hζ₁.1,
      by simpa using pow_ne_zero n (show ζ₁ ≠ 0 from hζ₁.2)⟩
  refine continuousAt_const.congr ((eventually_count_roots_eq (d := d)
    (fun k hk => (hF k hk).continuousAt (isOpen_ball.mem_nhds hy₁.1))
    (eventually_of_mem (isOpen_ball.mem_nhds hy₁.1) fun z hz => by
      rw [degree_eq_natDegree (hmonic z hz).ne_zero, hdeg z hz])
    (eventually_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hy₁) fun z hz => by
      rw [hcard z hz.1 hz.2, hcard _ hy₁.1 hy₁.2])
    (h := fun ζ : ℂ => c + ζ ^ n) (by fun_prop) rfl
    (huc.continuousAt (isOpen_ball.mem_nhds hζ₁.1))
    (eventually_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hζ₁) hmem)).mono
    fun _ h => h.symm)

/-- **Continuous root branches through a collision.** Let `F y` be monic polynomials of degree
`d` for `y` in the disc `ball c R`, with coefficients continuous on the disc, and with the same
number `e` of distinct roots at every point except possibly the centre `c`. After the
substitution `y = c + ζ ^ n`, with `e ! ∣ n` and the disc `ball 0 R'` mapped into `ball c R`, the
roots of the family on the whole disc `ball 0 R'` are `∑ᵢ lᵢ • {u_i(ζ)}`: `e` continuous functions
`u_i`, pairwise distinct for `ζ ≠ 0`, with constant multiplicities `lᵢ ≥ 1`.
At `ζ = 0` the `u_i(0)` list the roots of `F c`, with the multiplicities `lᵢ` added up over equal
values. When every `F y`, `y ≠ c`, is separable, `e = d` and every `lᵢ` is one. -/
theorem exists_continuousOn_roots_add_pow_eq_sum_nsmul {F : ℂ → ℂ[X]} {c : ℂ} {d e n : ℕ}
    {R R' : ℝ} (hF : ∀ i ≤ d, ContinuousOn (fun y => (F y).coeff i) (ball c R))
    (hmonic : ∀ y ∈ ball c R, (F y).Monic) (hdeg : ∀ y ∈ ball c R, (F y).natDegree = d)
    (hcard : ∀ y ∈ ball c R, y ≠ c → (F y).roots.toFinset.card = e) (hn : n ≠ 0)
    (hR : R' ^ n ≤ R) (hdvd : e.factorial ∣ n) :
    ∃ (u : Fin e → ℂ → ℂ) (l : Fin e → ℕ), (∀ i, 0 < l i) ∧
      (∀ i, ContinuousOn (u i) (ball 0 R')) ∧
      (∀ ζ ∈ ball (0 : ℂ) R', (F (c + ζ ^ n)).roots = ∑ i, l i • {u i ζ}) ∧
      ∀ ζ ∈ ball (0 : ℂ) R', ζ ≠ 0 → Injective fun i => u i ζ := by
  classical
  rcases le_or_gt R' 0 with hR' | hR'
  · exact ⟨fun _ _ => 0, fun _ => 1, fun _ => one_pos, by simp [ball_eq_empty.2 hR'],
      by simp [ball_eq_empty.2 hR'], by simp [ball_eq_empty.2 hR']⟩
  obtain ⟨u, huc, hroots, huinj⟩ :=
    exists_continuousOn_roots_toFinset_add_pow hF hmonic hdeg hcard hn hR hR' hdvd
  have hmem (i : Fin e) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) R' \ {0}) :
      u i ζ ∈ (F (c + ζ ^ n)).roots := by
    rw [← Multiset.mem_toFinset, ← Finset.mem_val, hroots ζ hζ]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  -- off the centre, the multiplicity of the root `u i ζ` is locally constant, hence constant on
  -- the connected punctured disc
  have hζ₀ : ((R' / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) R' \ {0} := by
    refine ⟨?_, by simpa using hR'.ne'⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  set ζ₀ : ℂ := ((R' / 2 : ℝ) : ℂ)
  set l : Fin e → ℕ := fun i => (F (c + ζ₀ ^ n)).roots.count (u i ζ₀)
  have hl (i : Fin e) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) R' \ {0}) :
      (F (c + ζ ^ n)).roots.count (u i ζ) = l i :=
    count_roots_add_pow_eq hF hmonic hdeg hcard hn hR hR' (huc i) (fun _ hz => hmem i hz) hζ hζ₀
  -- off the centre, the roots are the values `u i ζ` with multiplicities `l i`
  have hrootsne (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) R' \ {0}) :
      (F (c + ζ ^ n)).roots = ∑ i, l i • {u i ζ} := by
    have himage : (F (c + ζ ^ n)).roots.toFinset = Finset.univ.image fun i => u i ζ := by
      ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [← Finset.mem_val, hroots ζ hζ, Multiset.mem_map]
      simp
    conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq (F (c + ζ ^ n)).roots, himage]
    rw [Finset.sum_image fun i _ j _ h => huinj ζ hζ.1 hζ.2 h]
    exact Finset.sum_congr rfl fun i _ => by rw [hl i hζ]
  refine ⟨u, l, fun i => Multiset.count_pos.2 (hmem i hζ₀), huc, fun ζ hζ => ?_, huinj⟩
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · exact roots_eq_sum_nsmul_singleton_of_continuousOn hF hmonic hdeg hn hR hR' huc hrootsne hζ₀
  · exact hrootsne ζ ⟨hζ, hζ0⟩

end TauCeti.Polynomial
