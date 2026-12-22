/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.CompressibleEuler.CenteredRarefaction.Basic
import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse
import TauCeti.Analysis.PDE.CompressibleEuler.Dilation

/-!
# Invariances of families of centered rarefaction waves

Families of centered rarefaction waves are invariant under the translations
`(t, x¹, ϑ) ↦ (t, x¹, ϑ - a)` in the angular variables and under the dilations
`(t, x) ↦ (t / k, x / k)` by a positive integer `k`. The dilated fields are again periodic under
`Λ = {0} × (2πℤ)ᵐ` because `k` is an integer. The time `t*` becomes `t* / k`, and the lift of the
chart becomes `(t, u, ϑ) ↦ k⁻¹ X(k t, u, k ϑ)`.

If the spacing `κ′` of the fronts of a family satisfies `κ′ / t → a(u)` for a positive function `a`
of `u` alone, then the family parametrised by `∫₀ᵘ a` instead of `u` is centered.

The main results are:

* `TauCeti.CompressibleEuler.IsCenteredRarefaction.comp_smul_add`: the composite of a dilation by a
  positive integer and an angular translation;
* `TauCeti.CompressibleEuler.IsCenteredRarefaction.dilation` and
  `TauCeti.CompressibleEuler.IsCenteredRarefaction.translation`: the two special cases;
* `TauCeti.CompressibleEuler.IsRarefactionFoliation.exists_isCenteredRarefaction_reparam`: the
  normalisation of the acoustical function.

See Tian-Wen Luo and Pin Yu, *On the stability of multi-dimensional rarefaction waves II:
existence of solutions and applications to the Riemann problem* (arXiv:2305.06308), Remark 2.14.
-/

public section

open Set Filter Topology EuclideanSpace
open scoped ContDiff

namespace TauCeti.CompressibleEuler

variable {m : ℕ} {e : EquationOfState} {N : ℕ∞} {tstar ustar : ℝ}
  {Ur : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ}
  {W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1)))}
  {U' : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ}
  {X : ℝ × ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin (m + 1))}
  {Y : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ × EuclideanSpace ℝ (Fin m)}

/-! ### Dilations and angular translations -/

section Dilation

variable {k : ℕ} {a : EuclideanSpace ℝ (Fin m)}

/-- The preimage of a slab under `q ↦ k q + (0, 0, a)`. -/
private theorem preimage_slab (hk : 0 < k) (a : EuclideanSpace ℝ (Fin m)) (tstar : ℝ) :
    (fun q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ (k : ℝ) • q + (0, consEquivL ℝ m (0, a))) ⁻¹'
      (Ico 0 tstar ×ˢ univ) = Ico 0 (tstar / k) ×ˢ univ := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  ext q
  simp [lt_div_iff₀' hk', hk']

/-- The domain `𝒟₀` of the pulled back right state is the preimage of `𝒟₀`. -/
theorem rightDomain_comp_smul_add (hk : 0 < k) (a : EuclideanSpace ℝ (Fin m)) :
    rightDomain e (tstar / k) (fun q ↦ Ur ((k : ℝ) • q + (0, consEquivL ℝ m (0, a)))) =
      (fun q ↦ (k : ℝ) • q + (0, consEquivL ℝ m (0, a))) ⁻¹' rightDomain e tstar Ur := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [rightDomain_def, rightDomain_def, e.acousticalCone_comp,
    ← futureDomainOfDependence_comp_smul_add hk',
    preimage_slab hk]
  congr 1
  ext q
  simp [hk'.ne', hk']

/-- The front `C₀` of the pulled back right state is the preimage of `C₀`. -/
theorem rightFront_comp_smul_add (hk : 0 < k) (a : EuclideanSpace ℝ (Fin m)) :
    rightFront e (tstar / k) (fun q ↦ Ur ((k : ℝ) • q + (0, consEquivL ℝ m (0, a)))) =
      (fun q ↦ (k : ℝ) • q + (0, consEquivL ℝ m (0, a))) ⁻¹' rightFront e tstar Ur := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [rightFront_def, rightFront_def, rightDomain_comp_smul_add hk,
    characteristicBoundary_comp_smul_add hk', preimage_inter]
  simp only [mul_zero, add_zero]
  congr 1
  ext q
  simp [lt_div_iff₀' hk']

/-- The pullback of an angular period under `q ↦ k q + b`, `k` an integer, is a period. -/
private theorem smul_add_period (k : ℕ) (b q : ℝ × EuclideanSpace ℝ (Fin (m + 1)))
    (j : Fin m → ℤ) : (k : ℝ) • (q + (0, consEquivL ℝ m (0, angularPeriod j))) + b =
      (k : ℝ) • q + b + (0, consEquivL ℝ m (0, angularPeriod (k • j))) := by
  have h : (k : ℝ) • consEquivL ℝ m (0, angularPeriod j) =
      consEquivL ℝ m (0, angularPeriod (k • j)) := by
    rw [← map_smul, Prod.smul_mk, smul_zero, natCast_smul_angularPeriod]
  have h' : (k : ℝ) • ((0 : ℝ), consEquivL ℝ m (0, angularPeriod j)) =
      (0, consEquivL ℝ m (0, angularPeriod (k • j))) := by
    rw [Prod.smul_mk, smul_zero, h]
  rw [smul_add, h']
  abel

/-- The pullback of a right state under a dilation by a positive integer and an angular
translation is a right state. -/
theorem IsRightState.comp_smul_add (h : IsRightState e tstar Ur) (hk : 0 < k)
    (a : EuclideanSpace ℝ (Fin m)) :
    IsRightState e (tstar / k) (fun q ↦ Ur ((k : ℝ) • q + (0, consEquivL ℝ m (0, a)))) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine ⟨?_, ?_, fun p hp j ↦ ?_⟩
  · rw [← preimage_slab hk a]
    exact h.isSolution.comp_smul_add hk'.ne' _
  · rw [← preimage_slab hk a]
    exact h.contDiffOn.comp (by fun_prop) (mapsTo_preimage _ _)
  · rw [← preimage_slab hk a] at hp
    simp only [smul_add_period]
    exact h.periodic _ hp _

/-- The chart map `(t, u, ϑ) ↦ (k t, u, k ϑ + a)`. -/
private def chartDilation (k : ℕ) (a : EuclideanSpace ℝ (Fin m))
    (q : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) : ℝ × ℝ × EuclideanSpace ℝ (Fin m) :=
  (k * q.1, q.2.1, (k : ℝ) • q.2.2 + a)

/-- The chart `k⁻¹ (X(k t, u, k ϑ + a) - (0, 0, a))` of the pulled back family. -/
noncomputable def dilatedChart (k : ℕ) (a : EuclideanSpace ℝ (Fin m))
    (X : ℝ × ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin (m + 1)))
    (q : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) : ℝ × EuclideanSpace ℝ (Fin (m + 1)) :=
  (k : ℝ)⁻¹ • (X (k * q.1, q.2.1, (k : ℝ) • q.2.2 + a) - (0, consEquivL ℝ m (0, a)))

/-- The formula for the chart of the pulled back family. -/
theorem dilatedChart_apply (k : ℕ) (a : EuclideanSpace ℝ (Fin m))
    (X : ℝ × ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin (m + 1)))
    (q : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) : dilatedChart k a X q =
      (k : ℝ)⁻¹ • (X (k * q.1, q.2.1, (k : ℝ) • q.2.2 + a) - (0, consEquivL ℝ m (0, a))) := (rfl)

/-- The inverse of the chart of the pulled back family. -/
noncomputable def dilatedChartSymm (k : ℕ) (a : EuclideanSpace ℝ (Fin m))
    (Y : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ × EuclideanSpace ℝ (Fin m))
    (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) : ℝ × ℝ × EuclideanSpace ℝ (Fin m) :=
  ((k : ℝ)⁻¹ * (Y ((k : ℝ) • p + (0, consEquivL ℝ m (0, a)))).1,
    (Y ((k : ℝ) • p + (0, consEquivL ℝ m (0, a)))).2.1,
    (k : ℝ)⁻¹ • ((Y ((k : ℝ) • p + (0, consEquivL ℝ m (0, a)))).2.2 - a))

/-- The formula for the inverse of the chart of the pulled back family. Its second component is the
pullback of the acoustical function. -/
theorem dilatedChartSymm_apply (k : ℕ) (a : EuclideanSpace ℝ (Fin m))
    (Y : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ × ℝ × EuclideanSpace ℝ (Fin m))
    (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) : dilatedChartSymm k a Y p =
      ((k : ℝ)⁻¹ * (Y ((k : ℝ) • p + (0, consEquivL ℝ m (0, a)))).1,
        (Y ((k : ℝ) • p + (0, consEquivL ℝ m (0, a)))).2.1,
        (k : ℝ)⁻¹ • ((Y ((k : ℝ) • p + (0, consEquivL ℝ m (0, a)))).2.2 - a)) := (rfl)

/-- The dilation of spacetime carries the pulled back chart to the chart. -/
private theorem smul_dilatedChart_add (hk : 0 < k) (q : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) :
    (k : ℝ) • dilatedChart k a X q + (0, consEquivL ℝ m (0, a)) = X (chartDilation k a q) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  rw [dilatedChart_apply, smul_smul, mul_inv_cancel₀ hk', one_smul, sub_add_cancel, chartDilation]

/-- The chart map carries the domain `I × [0, u*] × ℝᵐ` of the pulled back chart to the domain of
the chart, for `I = [0, t*)` or `(0, t*)`. -/
private theorem mapsTo_chartDilation (hk : 0 < k) (a : EuclideanSpace ℝ (Fin m)) :
    MapsTo (chartDilation k a) (Ico 0 (tstar / k) ×ˢ Icc 0 ustar ×ˢ univ)
        (Ico 0 tstar ×ˢ Icc 0 ustar ×ˢ univ) ∧
      MapsTo (chartDilation k a) (Ioo 0 (tstar / k) ×ˢ Icc 0 ustar ×ˢ univ)
        (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  constructor <;> rintro ⟨t, u, ϑ⟩ ⟨⟨h0, h1⟩, hu, -⟩
  · exact ⟨⟨mul_nonneg hk'.le h0, (lt_div_iff₀' hk').1 h1⟩, hu, mem_univ _⟩
  · exact ⟨⟨mul_pos hk' h0, (lt_div_iff₀' hk').1 h1⟩, hu, mem_univ _⟩

private theorem contDiff_chartDilation (k : ℕ) (a : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ N (chartDilation k a) := by
  unfold chartDilation
  fun_prop

/-- The pulled back chart is a bijection onto the preimage of `W` with the stated inverse. -/
private theorem bijOn_dilatedChart (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y)
    (hk : 0 < k) (a : EuclideanSpace ℝ (Fin m)) :
    BijOn (dilatedChart k a X) (Ioo 0 (tstar / k) ×ˢ Icc 0 ustar ×ˢ univ)
        ((fun q ↦ (k : ℝ) • q + (0, consEquivL ℝ m (0, a))) ⁻¹' W) ∧
      LeftInvOn (dilatedChartSymm k a Y) (dilatedChart k a X)
        (Ioo 0 (tstar / k) ×ˢ Icc 0 ustar ×ˢ univ) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hmaps := (mapsTo_chartDilation (tstar := tstar) (ustar := ustar) hk a).2
  have hleft : LeftInvOn (dilatedChartSymm k a Y) (dilatedChart k a X)
      (Ioo 0 (tstar / k) ×ˢ Icc 0 ustar ×ˢ univ) := fun q hq ↦ by
    rw [dilatedChartSymm_apply, smul_dilatedChart_add hk, h.leftInvOn (hmaps hq), chartDilation]
    ext <;> simp [hk'.ne']
  refine ⟨⟨fun q hq ↦ ?_, hleft.injOn, fun p hp ↦ ?_⟩, hleft⟩
  · rw [mem_preimage, smul_dilatedChart_add hk]
    exact h.bijOn_chart.mapsTo (hmaps hq)
  have hq := h.mapsTo_symm hp
  have hψ : chartDilation k a (dilatedChartSymm k a Y p) =
      Y ((k : ℝ) • p + (0, consEquivL ℝ m (0, a))) := by
    rw [dilatedChartSymm_apply, chartDilation]
    ext <;> simp [hk'.ne']
  refine ⟨dilatedChartSymm k a Y p, ⟨⟨?_, ?_⟩, hq.2.1, mem_univ _⟩, ?_⟩
  · exact mul_pos (inv_pos.2 hk') hq.1.1
  · rw [dilatedChartSymm_apply, div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left hq.1.2 (inv_pos.2 hk')
  · have h1 := smul_dilatedChart_add (X := X) (a := a) hk (dilatedChartSymm k a Y p)
    rw [hψ, h.rightInvOn hp, add_left_inj] at h1
    exact smul_right_injective _ hk'.ne' h1

/-- The differential of the pulled back acoustical function. -/
private theorem fderivWithin_dilatedChartSymm
    (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) (hk : 0 < k)
    {q : ℝ × ℝ × EuclideanSpace ℝ (Fin m)}
    (hq : q ∈ Ioo 0 (tstar / k) ×ˢ Icc 0 ustar ×ˢ univ) :
    fderivWithin ℝ (fun p ↦ (dilatedChartSymm k a Y p).2.1)
        ((fun q ↦ (k : ℝ) • q + (0, consEquivL ℝ m (0, a))) ⁻¹' W) (dilatedChart k a X q) =
      (k : ℝ) • fderivWithin ℝ (fun p ↦ (Y p).2.1) W (X (chartDilation k a q)) := by
  have hW := h.bijOn_chart.mapsTo ((mapsTo_chartDilation hk a).2 hq)
  rw [← smul_dilatedChart_add (X := X) (a := a) hk] at hW ⊢
  exact fderivWithin_comp_smul_add (f := fun p ↦ (Y p).2.1) h.isSolution.uniqueDiffOn
    (Nat.cast_ne_zero.2 hk.ne') hW
    (h.isAcousticalFunction.contDiffOn.differentiableOn one_ne_zero _ hW)

/-- The pulled back chart commutes with the angular periods. -/
private theorem dilatedChart_add_period (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y)
    (hk : 0 < k) (a : EuclideanSpace ℝ (Fin m)) {t u : ℝ} (ht : t ∈ Ico 0 (tstar / k))
    (hu : u ∈ Icc 0 ustar) (ϑ : EuclideanSpace ℝ (Fin m)) (j : Fin m → ℤ) :
    dilatedChart k a X (t, u, ϑ + angularPeriod j) =
      dilatedChart k a X (t, u, ϑ) + (0, consEquivL ℝ m (0, angularPeriod j)) := by
  have hq := (mapsTo_chartDilation (ustar := ustar) hk a).1
    (show (t, u, ϑ) ∈ _ from ⟨ht, hu, mem_univ _⟩)
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine smul_right_injective _ hk' (add_right_cancel
    (b := ((0 : ℝ), consEquivL ℝ m (0, a))) ?_)
  simp only [smul_add_period, smul_dilatedChart_add hk]
  simp only [chartDilation] at hq ⊢
  rw [← h.chart_periodic _ hq.1 _ hq.2.1, smul_add, natCast_smul_angularPeriod,
    add_right_comm]

/-- The velocity of the pulled back chart along `t` is the null generator of its fronts. -/
private theorem hasDerivAt_dilatedChart (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y)
    (hk : 0 < k) (a : EuclideanSpace ℝ (Fin m)) {t u : ℝ} (ht : t ∈ Ioo 0 (tstar / k))
    (hu : u ∈ Icc 0 ustar) (ϑ : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt (fun s ↦ dilatedChart k a X (s, u, ϑ))
      (nullGenerator (e.acousticalCone fun q ↦ U' ((k : ℝ) • q + (0, consEquivL ℝ m (0, a))))
        ((fun q ↦ (k : ℝ) • q + (0, consEquivL ℝ m (0, a))) ⁻¹' W)
        (fun p ↦ (dilatedChartSymm k a Y p).2.1) (dilatedChart k a X (t, u, ϑ))) t := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hmem : (t, u, ϑ) ∈ Ioo 0 (tstar / k) ×ˢ Icc 0 ustar ×ˢ univ := ⟨ht, hu, mem_univ _⟩
  have hq := (mapsTo_chartDilation (ustar := ustar) hk a).2 hmem
  rw [nullGenerator_of_fderivWithin_eq_smul (Nat.cast_pos.2 hk) (κ := e.acousticalCone U')
    (p := X (chartDilation k a (t, u, ϑ)))
    (by simp only [EquationOfState.acousticalCone_apply, smul_dilatedChart_add hk])
    (fderivWithin_dilatedChartSymm h hk hmem)]
  have hd := ((h.hasDerivAt_chart _ hq.1 u hu ((k : ℝ) • ϑ + a)).scomp t
    ((hasDerivAt_id t).const_mul (k : ℝ))).sub_const ((0 : ℝ), consEquivL ℝ m (0, a))
    |>.const_smul (k : ℝ)⁻¹
  exact hd.congr_deriv (by simp [smul_smul, hk', chartDilation])

/-- **Conditions 1–3 are invariant under dilations by positive integers and angular
translations.** -/
theorem IsRarefactionFoliation.comp_smul_add
    (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) (hk : 0 < k)
    (a : EuclideanSpace ℝ (Fin m)) :
    IsRarefactionFoliation e N (tstar / k) ustar
      (fun q ↦ Ur ((k : ℝ) • q + (0, consEquivL ℝ m (0, a))))
      ((fun q ↦ (k : ℝ) • q + (0, consEquivL ℝ m (0, a))) ⁻¹' W)
      (fun q ↦ U' ((k : ℝ) • q + (0, consEquivL ℝ m (0, a))))
      (dilatedChart k a X) (dilatedChartSymm k a Y) where
  isRightState := h.isRightState.comp_smul_add hk a
  tstar_pos := div_pos h.tstar_pos (Nat.cast_pos.2 hk)
  ustar_pos := h.ustar_pos
  isSolution := h.isSolution.comp_smul_add (Nat.cast_ne_zero.2 hk.ne') _
  subset p hp := by
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    obtain ⟨⟨⟨h0, h1⟩, -⟩, h2⟩ := h.subset hp
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_zero] at h0 h1
    exact ⟨⟨⟨pos_of_mul_pos_right h0 hk'.le, (lt_div_iff₀' hk').2 h1⟩, mem_univ _⟩,
      by rwa [rightDomain_comp_smul_add hk]⟩
  periodic p hp j := by
    simp only [smul_add_period]
    exact h.periodic _ hp _
  chart_periodic t ht u hu ϑ j := dilatedChart_add_period h hk a ht hu ϑ j
  chart_fst t ht u hu ϑ := by
    have hq := (mapsTo_chartDilation (ustar := ustar) hk a).1
      (show (t, u, ϑ) ∈ _ from ⟨ht, hu, mem_univ _⟩)
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    simp only [chartDilation] at hq
    rw [dilatedChart_apply, Prod.smul_fst, Prod.fst_sub, h.chart_fst _ hq.1 _ hq.2.1]
    simp [hk']
  contDiffOn_chart := ((h.contDiffOn_chart.comp (contDiff_chartDilation k a).contDiffOn
    (mapsTo_chartDilation hk a).2).sub contDiffOn_const).const_smul _
  bijOn_chart := (bijOn_dilatedChart h hk a).1
  leftInvOn := (bijOn_dilatedChart h hk a).2
  contDiffOn_symm := by
    have hY := h.contDiffOn_symm.comp (f := fun q ↦ (k : ℝ) • q + (0, consEquivL ℝ m (0, a)))
      (by fun_prop) (mapsTo_preimage _ W)
    exact (contDiffOn_const.mul hY.fst).prodMk
      (hY.snd.fst.prodMk ((hY.snd.snd.sub contDiffOn_const).const_smul _))
  isAcousticalFunction := by
    have hu := h.isAcousticalFunction.comp_smul_add h.isSolution.uniqueDiffOn
      (Nat.cast_pos.2 hk) (0, consEquivL ℝ m (0, a))
    simpa only [EquationOfState.acousticalCone_comp, dilatedChartSymm_apply] using hu
  setOf_eq_zero := by
    rw [rightFront_comp_smul_add hk, ← h.setOf_eq_zero]
    rfl
  hasDerivAt_chart t ht u hu ϑ := hasDerivAt_dilatedChart h hk a ht hu ϑ
  continuousOn_chart := ((h.continuousOn_chart.comp
    (contDiff_chartDilation (N := 0) k a).continuous.continuousOn
    (mapsTo_chartDilation hk a).1).sub continuousOn_const).const_smul (k : ℝ)⁻¹
  chart_zero u hu ϑ := by
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    rw [dilatedChart_apply, mul_zero, h.chart_zero u hu, Prod.mk_sub_mk, ← map_sub]
    simp [← map_smul, smul_smul, hk']
  exists_extension := by
    obtain ⟨V, hV, hVX⟩ := h.exists_extension
    refine ⟨V ∘ chartDilation k a, hV.comp (contDiff_chartDilation k a).contDiffOn
      (mapsTo_chartDilation hk a).1, fun q hq ↦ ?_⟩
    simp only [Function.comp_apply, smul_dilatedChart_add hk]
    exact hVX ((mapsTo_chartDilation hk a).2 hq)
  eqOn_rightFront p hp := by
    rw [rightFront_comp_smul_add hk] at hp
    exact h.eqOn_rightFront hp

/-- **Families of centered rarefaction waves are invariant under dilations by positive integers and
angular translations.** For `k ≥ 1` and `a ∈ ℝᵐ` the pullback of a family by
`(t, x¹, ϑ) ↦ (k t, k x¹, k ϑ + a)` is a family with `t*` replaced by `t* / k`. -/
theorem IsCenteredRarefaction.comp_smul_add
    (h : IsCenteredRarefaction e N tstar ustar Ur W U' X Y) (hk : 0 < k)
    (a : EuclideanSpace ℝ (Fin m)) :
    IsCenteredRarefaction e N (tstar / k) ustar
      (fun q ↦ Ur ((k : ℝ) • q + (0, consEquivL ℝ m (0, a))))
      ((fun q ↦ (k : ℝ) • q + (0, consEquivL ℝ m (0, a))) ⁻¹' W)
      (fun q ↦ U' ((k : ℝ) • q + (0, consEquivL ℝ m (0, a))))
      (dilatedChart k a X) (dilatedChartSymm k a Y) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine ⟨h.toIsRarefactionFoliation.comp_smul_add hk a, fun u hu ϑ ↦ ?_⟩
  have hlim : Tendsto (fun t : ℝ ↦ k * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht ↦ mul_pos hk' ht⟩
    exact ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  refine ((h.tendsto_frontSpacing u hu ((k : ℝ) • ϑ + a)).comp hlim).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos h.tstar_pos hk')] with t ht
  rw [frontSpacing_of_fderivWithin_eq_smul hk'
    (fderivWithin_dilatedChartSymm h.toIsRarefactionFoliation hk ⟨ht, hu, mem_univ _⟩)]
  simp only [Function.comp_apply, chartDilation]
  have := ht.1.ne'
  field_simp

/-- **Families of centered rarefaction waves are invariant under the dilations
`(t, x) ↦ (t / k, x / k)`**, `k` a positive integer: `t*` becomes `t* / k` and the lift of the
chart `(t, u, ϑ) ↦ k⁻¹ X(k t, u, k ϑ)`. -/
theorem IsCenteredRarefaction.dilation (h : IsCenteredRarefaction e N tstar ustar Ur W U' X Y)
    (hk : 0 < k) :
    IsCenteredRarefaction e N (tstar / k) ustar (fun q ↦ Ur ((k : ℝ) • q))
      ((fun q ↦ (k : ℝ) • q) ⁻¹' W) (fun q ↦ U' ((k : ℝ) • q))
      (fun q ↦ (k : ℝ)⁻¹ • X (k * q.1, q.2.1, (k : ℝ) • q.2.2))
      (fun p ↦ ((k : ℝ)⁻¹ * (Y ((k : ℝ) • p)).1, (Y ((k : ℝ) • p)).2.1,
        (k : ℝ)⁻¹ • (Y ((k : ℝ) • p)).2.2)) := by
  have h0 : ((0 : ℝ), consEquivL ℝ m (0, 0)) = 0 := by
    rw [← Prod.zero_eq_mk, map_zero, ← Prod.zero_eq_mk]
  have := h.comp_smul_add hk 0
  simpa only [h0, add_zero, sub_zero, funext (dilatedChart_apply k 0 X),
    funext (dilatedChartSymm_apply k 0 Y)] using this

/-- **Families of centered rarefaction waves are invariant under translations** in the angular
variables `x², …, xⁿ`. The translate by `a` of a solution `U` is `U(t, x - (0, a))`. -/
theorem IsCenteredRarefaction.translation (h : IsCenteredRarefaction e N tstar ustar Ur W U' X Y)
    (a : EuclideanSpace ℝ (Fin m)) :
    IsCenteredRarefaction e N tstar ustar (fun q ↦ Ur (q - (0, consEquivL ℝ m (0, a))))
      ((fun q ↦ q - (0, consEquivL ℝ m (0, a))) ⁻¹' W)
      (fun q ↦ U' (q - (0, consEquivL ℝ m (0, a))))
      (fun q ↦ X (q.1, q.2.1, q.2.2 - a) + (0, consEquivL ℝ m (0, a)))
      (fun p ↦ ((Y (p - (0, consEquivL ℝ m (0, a)))).1, (Y (p - (0, consEquivL ℝ m (0, a)))).2.1,
        (Y (p - (0, consEquivL ℝ m (0, a)))).2.2 + a)) := by
  have h0 : ((0 : ℝ), consEquivL ℝ m (0, -a)) = -(0, consEquivL ℝ m (0, a)) := by
    rw [Prod.neg_mk, neg_zero, ← map_neg, Prod.neg_mk, neg_zero]
  have := h.comp_smul_add one_pos (-a)
  simpa only [h0, Nat.cast_one, one_smul, div_one, one_mul, inv_one, sub_neg_eq_add,
    ← sub_eq_add_neg, funext (dilatedChart_apply 1 (-a) X),
    funext (dilatedChartSymm_apply 1 (-a) Y)] using this

end Dilation

/-! ### Reparametrisation of the acoustical function -/

section Reparam

/-- A solution on `s` of the differential equation `ψ′ = b(ψ)` with a `Cᴺ` right-hand side is of
class `Cᴺ`. -/
private theorem contDiffOn_of_hasDerivWithinAt_comp {s r : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {ψ b : ℝ → ℝ} (hψ : MapsTo ψ s r) (hb : ContDiffOn ℝ N b r)
    (hd : ∀ x ∈ s, HasDerivWithinAt ψ (b (ψ x)) s x) : ContDiffOn ℝ N ψ s := by
  refine contDiffOn_iff_forall_nat_le.2 fun n hn ↦ ?_
  induction n with
  | zero => exact contDiffOn_zero.2 fun x hx ↦ (hd x hx).continuousWithinAt
  | succ n ih =>
    have hn' : (n : ℕ∞) ≤ N :=
      (by exact_mod_cast n.le_succ : (n : ℕ∞) ≤ (n + 1 : ℕ)).trans hn
    push_cast
    refine (contDiffOn_succ_iff_derivWithin hs).2 ⟨fun x hx ↦ (hd x hx).differentiableWithinAt,
      by simp, ?_⟩
    exact ((hb.of_le (mod_cast hn')).comp (ih hn') hψ).congr
      fun x hx ↦ (hd x hx).derivWithin (hs x hx)

variable {a : ℝ → ℝ}

/-- The primitive of a continuous function on `[0, b]` has it as its derivative within `[0, b]`. -/
private theorem hasDerivWithinAt_primitive {b : ℝ} (hb : 0 ≤ b) (ha : ContinuousOn a (Icc 0 b))
    {u : ℝ} (hu : u ∈ Icc 0 b) : HasDerivWithinAt (fun u ↦ ∫ s in 0..u, a s) (a u) (Icc 0 b) u := by
  have hw : Continuous fun t ↦ a (max 0 (min b t)) :=
    ha.comp_continuous (by fun_prop) fun t ↦ ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩
  have hwa (t : ℝ) (ht : t ∈ Icc 0 b) : a (max 0 (min b t)) = a t := by simp [ht.1, ht.2]
  have h := (hw.integral_hasStrictDerivAt 0 u).hasDerivAt.hasDerivWithinAt (s := Icc 0 b)
  rw [hwa u hu] at h
  have hcongr (v : ℝ) (hv : v ∈ Icc 0 b) :
      ∫ s in 0..v, a s = ∫ s in 0..v, a (max 0 (min b s)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hv.1] at hs
      exact (hwa s ⟨hs.1, hs.2.trans hv.2⟩).symm
  exact h.congr hcongr (hcongr u hu)

/-- The primitive `A(u) = ∫₀ᵘ a` of a positive `Cᴺ` function on `[0, b]` maps `[0, b]` onto
`[0, A(b)]`, and it is `C¹` and `Cᴺ` with a `Cᴺ` inverse `ψ`. -/
private theorem exists_inverse_primitive {b : ℝ} (hb : 0 < b) (ha : ContDiffOn ℝ N a (Icc 0 b))
    (hpos : ∀ u ∈ Icc 0 b, 0 < a u) :
    0 < (∫ s in 0..b, a s) ∧
      MapsTo (fun u ↦ ∫ s in 0..u, a s) (Icc 0 b) (Icc 0 (∫ s in 0..b, a s)) ∧
      ContDiffOn ℝ 1 (fun u ↦ ∫ s in 0..u, a s) (Icc 0 b) ∧
      ContDiffOn ℝ N (fun u ↦ ∫ s in 0..u, a s) (Icc 0 b) ∧
      ∃ ψ : ℝ → ℝ, LeftInvOn ψ (fun u ↦ ∫ s in 0..u, a s) (Icc 0 b) ∧
        RightInvOn ψ (fun u ↦ ∫ s in 0..u, a s) (Icc 0 (∫ s in 0..b, a s)) ∧
        MapsTo ψ (Icc 0 (∫ s in 0..b, a s)) (Icc 0 b) ∧
        ContDiffOn ℝ N ψ (Icc 0 (∫ s in 0..b, a s)) := by
  set A := fun u ↦ ∫ s in 0..u, a s
  have hd (u : ℝ) (hu : u ∈ Icc 0 b) : HasDerivWithinAt A (a u) (Icc 0 b) u :=
    hasDerivWithinAt_primitive hb.le ha.continuousOn hu
  have hunique := uniqueDiffOn_Icc hb
  have hsucc {M : ℕ∞} (hM : ContDiffOn ℝ M a (Icc 0 b)) :
      ContDiffOn ℝ (M + 1) A (Icc 0 b) :=
    (contDiffOn_succ_iff_derivWithin hunique).2 ⟨fun u hu ↦ (hd u hu).differentiableWithinAt,
      by simp, hM.congr fun u hu ↦ (hd u hu).derivWithin (hunique u hu)⟩
  have hmono : MonotoneOn A (Icc 0 b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
      (fun u hu ↦ (hd u hu).continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).mono interior_subset)
      fun u hu ↦ (hpos u (interior_subset hu)).le
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hb' : b ∈ Icc 0 b := ⟨hb.le, le_rfl⟩
  have hmaps : MapsTo A (Icc 0 b) (Icc 0 (A b)) := fun u hu ↦
    ⟨hA0 ▸ hmono h0 hu hu.1, hmono hu hb' hu.2⟩
  obtain ⟨ψ, -, -, hψ, hψ'⟩ := exists_contDiff_inverse_intervalIntegral hb.le ha.continuousOn hpos
  have hAb : 0 < A b := by
    refine lt_of_le_of_ne (hmaps hb').1 fun h ↦ hb.ne ?_
    have h1 : ψ (A 0) = ψ (A b) := congrArg ψ (hA0.trans h)
    rwa [show ψ (A 0) = 0 from hψ 0 h0, show ψ (A b) = b from hψ b hb'] at h1
  refine ⟨hAb, hmaps, ?_, (hsucc ha).of_le (by simp), ψ, hψ, fun w hw ↦ (hψ' w hw).2.1,
    fun w hw ↦ (hψ' w hw).1, ?_⟩
  · simpa using hsucc (M := 0) (contDiffOn_zero.2 ha.continuousOn)
  · exact contDiffOn_of_hasDerivWithinAt_comp (b := fun u ↦ (a u)⁻¹) (uniqueDiffOn_Icc hAb)
      (fun w hw ↦ (hψ' w hw).1) (ha.inv fun u hu ↦ (hpos u hu).ne')
      fun w hw ↦ (hψ' w hw).2.2.hasDerivWithinAt

/-- The differential of the acoustical function `∫₀ᵘ a`, `u = u′`. -/
private theorem fderivWithin_primitive_comp
    (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) (ha : ContinuousOn a (Icc 0 ustar))
    {p : ℝ × EuclideanSpace ℝ (Fin (m + 1))} (hp : p ∈ W) :
    fderivWithin ℝ (fun p ↦ ∫ s in 0..(Y p).2.1, a s) W p =
      a (Y p).2.1 • fderivWithin ℝ (fun p ↦ (Y p).2.1) W p := by
  have hA := hasDerivWithinAt_primitive h.ustar_pos.le ha (h.mapsTo_symm hp).2.1
  have hd := hA.comp_hasFDerivWithinAt (f := fun p ↦ (Y p).2.1) p
    (h.isAcousticalFunction.contDiffOn.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
    fun _ hq ↦ (h.mapsTo_symm hq).2.1
  exact hd.fderivWithin (h.isSolution.uniqueDiffOn p hp)

/-- Replacing the acoustical function `u′` by `∫₀ᵘ a`, `u = u′`, gives an acoustical function. -/
private theorem isAcousticalFunction_primitive_comp
    (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) (ha : ContDiffOn ℝ N a (Icc 0 ustar))
    (hpos : ∀ u ∈ Icc 0 ustar, 0 < a u) :
    IsAcousticalFunction (e.acousticalCone U') W fun p ↦ ∫ s in 0..(Y p).2.1, a s := by
  obtain ⟨-, -, hA₁, -⟩ := exists_inverse_primitive h.ustar_pos ha hpos
  have hu := h.isAcousticalFunction
  have hap (p) (hp : p ∈ W) : 0 < a (Y p).2.1 := hpos _ (h.mapsTo_symm hp).2.1
  refine ⟨hA₁.comp hu.contDiffOn fun p hp ↦ (h.mapsTo_symm hp).2.1, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [fderivWithin_primitive_comp h ha.continuousOn hp, ContinuousLinearMap.smul_comp]
    exact smul_ne_zero (hap p hp).ne' (hu.fderivWithin_comp_inr_ne_zero p hp)
  · rw [fderivWithin_primitive_comp h ha.continuousOn hp, ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg (hap p hp).le, smul_apply, hu.fderivWithin_apply_eq p hp, smul_eq_mul]
    ring

/-- Conditions 1–3 are preserved when `u` is replaced by `∫₀ᵘ a`. -/
private theorem IsRarefactionFoliation.reparam
    (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) (ha : ContDiffOn ℝ N a (Icc 0 ustar))
    (hpos : ∀ u ∈ Icc 0 ustar, 0 < a u) {ψ : ℝ → ℝ}
    (hψl : LeftInvOn ψ (fun u ↦ ∫ s in 0..u, a s) (Icc 0 ustar))
    (hψr : RightInvOn ψ (fun u ↦ ∫ s in 0..u, a s) (Icc 0 (∫ s in 0..ustar, a s)))
    (hψm : MapsTo ψ (Icc 0 (∫ s in 0..ustar, a s)) (Icc 0 ustar))
    (hψN : ContDiffOn ℝ N ψ (Icc 0 (∫ s in 0..ustar, a s))) :
    IsRarefactionFoliation e N tstar (∫ s in 0..ustar, a s) Ur W U'
      (fun q ↦ X (q.1, ψ q.2.1, q.2.2))
      (fun p ↦ ((Y p).1, ∫ s in 0..(Y p).2.1, a s, (Y p).2.2)) := by
  obtain ⟨hL, hAm, -, hAN, -⟩ := exists_inverse_primitive h.ustar_pos ha hpos
  have hmaps (I : Set ℝ) : MapsTo (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin m) ↦
      (q.1, ψ q.2.1, q.2.2)) (I ×ˢ Icc 0 (∫ s in 0..ustar, a s) ×ˢ univ)
      (I ×ˢ Icc 0 ustar ×ˢ univ) := fun q hq ↦ ⟨hq.1, hψm hq.2.1, hq.2.2⟩
  have hsmooth (I : Set ℝ) : ContDiffOn ℝ N (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin m) ↦
      (q.1, ψ q.2.1, q.2.2)) (I ×ˢ Icc 0 (∫ s in 0..ustar, a s) ×ˢ univ) :=
    contDiffOn_fst.prodMk ((hψN.comp (f := fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin m) ↦ q.2.1)
      (t := Icc 0 (∫ s in 0..ustar, a s)) (s := I ×ˢ Icc 0 (∫ s in 0..ustar, a s) ×ˢ univ)
      contDiff_snd.fst.contDiffOn fun q hq ↦ hq.2.1).prodMk
      contDiff_snd.snd.contDiffOn)
  have hbij : BijOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin m) ↦ (q.1, ψ q.2.1, q.2.2))
      (Ioo 0 tstar ×ˢ Icc 0 (∫ s in 0..ustar, a s) ×ˢ univ)
      (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ) := by
    refine InvOn.bijOn (f' := fun q ↦ (q.1, ∫ s in 0..q.2.1, a s, q.2.2))
      ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩ (hmaps _) fun q hq ↦ ⟨hq.1, hAm hq.2.1, hq.2.2⟩
    · exact Prod.ext rfl (Prod.ext (hψr hq.2.1) rfl)
    · exact Prod.ext rfl (Prod.ext (hψl hq.2.1) rfl)
  exact
  { h with
    ustar_pos := hL
    chart_periodic := fun t ht w hw ↦ h.chart_periodic t ht _ (hψm hw)
    chart_fst := fun t ht w hw ↦ h.chart_fst t ht _ (hψm hw)
    contDiffOn_chart := h.contDiffOn_chart.comp (hsmooth _) (hmaps _)
    bijOn_chart := h.bijOn_chart.comp hbij
    leftInvOn := fun q hq ↦ by
      simp only [h.leftInvOn (hmaps _ hq)]
      exact Prod.ext rfl (Prod.ext (hψr hq.2.1) rfl)
    contDiffOn_symm := h.contDiffOn_symm.fst.prodMk
      ((hAN.comp h.contDiffOn_symm.snd.fst fun p hp ↦ (h.mapsTo_symm hp).2.1).prodMk
        h.contDiffOn_symm.snd.snd)
    isAcousticalFunction := isAcousticalFunction_primitive_comp h ha hpos
    setOf_eq_zero := by
      rw [← h.setOf_eq_zero]
      refine sep_ext_iff.2 fun p hp ↦ ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
      have h1 := hψl (h.mapsTo_symm hp).2.1
      have h2 := hψl (left_mem_Icc.2 h.ustar_pos.le)
      simp only [intervalIntegral.integral_same] at h0 h1 h2
      rw [← h1, h0, h2]
    hasDerivAt_chart := fun t ht w hw ϑ ↦ by
      have hp := h.bijOn_chart.mapsTo (hmaps (Ioo 0 tstar) (show (t, w, ϑ) ∈ _ from
        ⟨ht, hw, mem_univ _⟩))
      rw [nullGenerator_of_fderivWithin_eq_smul (hpos _ (h.mapsTo_symm hp).2.1) rfl
        (fderivWithin_primitive_comp h ha.continuousOn hp)]
      exact h.hasDerivAt_chart t ht _ (hψm hw) ϑ
    continuousOn_chart := h.continuousOn_chart.comp (hsmooth _).continuousOn (hmaps _)
    chart_zero := fun w hw ↦ h.chart_zero _ (hψm hw)
    exists_extension := by
      obtain ⟨V, hV, hVX⟩ := h.exists_extension
      exact ⟨_, hV.comp (hsmooth _) (hmaps _), fun q hq ↦ hVX (hmaps _ hq)⟩ }

/-- **Normalisation of the acoustical function.** Let a family of rarefaction fronts satisfy
conditions 1–3 and `κ′ / t → a(u)` as `t → 0`, for a positive function `a` of `u` alone, of class
`Cᴺ` on `[0, u*]`. Replacing `u` by `∫₀ᵘ a` gives a family of centered rarefaction waves with the
same solution on the same set: with `ψ` the inverse of `u ↦ ∫₀ᵘ a`, its chart is
`(t, w, ϑ) ↦ X(t, ψ(w), ϑ)`. On the compact interval `[0, u*]` a positive continuous function is
bounded above and below by positive constants. -/
theorem IsRarefactionFoliation.exists_isCenteredRarefaction_reparam
    (h : IsRarefactionFoliation e N tstar ustar Ur W U' X Y) (ha : ContDiffOn ℝ N a (Icc 0 ustar))
    (hpos : ∀ u ∈ Icc 0 ustar, 0 < a u)
    (hlim : ∀ u ∈ Icc 0 ustar, ∀ ϑ, Tendsto
      (fun t ↦ frontSpacing W (fun p ↦ (Y p).2.1) (X (t, u, ϑ)) / t) (𝓝[>] 0) (𝓝 (a u))) :
    ∃ ψ : ℝ → ℝ, (∀ u ∈ Icc 0 ustar, ψ (∫ s in 0..u, a s) = u) ∧
      IsCenteredRarefaction e N tstar (∫ s in 0..ustar, a s) Ur W U'
        (fun q ↦ X (q.1, ψ q.2.1, q.2.2))
        (fun p ↦ ((Y p).1, ∫ s in 0..(Y p).2.1, a s, (Y p).2.2)) := by
  obtain ⟨-, -, -, -, ψ, hψl, hψr, hψm, hψN⟩ := exists_inverse_primitive h.ustar_pos ha hpos
  refine ⟨ψ, hψl, h.reparam ha hpos hψl hψr hψm hψN, fun w hw ϑ ↦ ?_⟩
  have hu := hψm hw
  have key := (hlim _ hu ϑ).const_mul (a (ψ w))⁻¹
  rw [inv_mul_cancel₀ (hpos _ hu).ne'] at key
  refine key.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT h.tstar_pos] with t ht
  have hq : (t, ψ w, ϑ) ∈ Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ := ⟨ht, hu, mem_univ _⟩
  have hp := h.bijOn_chart.mapsTo hq
  rw [frontSpacing_of_fderivWithin_eq_smul (hpos _ (h.mapsTo_symm hp).2.1)
    (fderivWithin_primitive_comp h ha.continuousOn hp), h.leftInvOn hq, mul_div_assoc]

end Reparam

end TauCeti.CompressibleEuler
