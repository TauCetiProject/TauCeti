/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Basic

/-!
# Floer solutions off finitely many points break off a periodic orbit at each end

Let `ω` be a nondegenerate two-form on a manifold `M` and let `S = ℂ ∖ {0, 1}` be the pair of
pants. This file proves that a finite-energy Floer solution defined on `S` minus a finite set `Z`
breaks off a `1`-periodic orbit at each end on which the perturbation is `H_q(t) dt` and the
structures are end structures `J_q(t, ·)` uniformly tame along the end. Such solutions arise as
limits of sequences of Floer solutions off their bubbling points; solutions on a larger domain,
such as the capped plane `ℂ ∖ {0}`, restrict to `S \ Z`.

* **The end region off finitely many points.** The finite set `Z` lies below some height `a` on
  the end `q`, so the part `s > a` of the end lies in an open subset of `S \ Z` on which the
  positive end coordinate exceeds `a` (`TauCeti.Floer.exists_isOpen_subset_sdiff_forall_lt`).
* **Tameness along the end.** Families of structures are often only known to be uniformly tame on
  compact subsets of `S`. Beyond `T₀` on the end `q` the structures are the end structures
  `J_q(t, ·)`, which are already the structures at the points of one circle `s = max T₀ 0` of the
  end, a compact subset of `S`; so the end structures are uniformly tame. For the same reason they
  are as regular in the charts of `M` as the structures over `S`.
* **A map defined off finitely many points.** On the end region above, the theorem for maps
  defined on an open set containing the part `±s > a` of an end
  (`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen`) applies.
* **Limits off finitely many points.** For maps `uₙ` converging pointwise to `v` on `S \ Z`, the
  end orbit of `v` in the end chart `φ_q` is an orbit of the end Hamiltonian of the positive end
  chart `φ'_q`, and far out along the end the `uₙ` converge to `v` at the points of `φ'_q`
  (`TauCeti.Floer.eventually_tendsto_positiveEndChart`).

## Main results

* `TauCeti.Floer.exists_isOpen_subset_sdiff_forall_lt`: the end region of `S \ Z`.
* `TauCeti.Floer.eventually_positiveEndChart_mem_sdiff`: the points far out along each end lie in
  `S \ Z`.
* `TauCeti.Floer.eventually_tendsto_positiveEndChart`: a pointwise limit on `S \ Z` is a pointwise
  limit at the points far out along each end.
* `TauCeti.Floer.tendsto_positiveEndChart_congr` and
  `TauCeti.Floer.tendstoUniformly_positiveEndChart_congr`: maps which agree on `S \ Z` have the
  same limits along each end.
* `TauCeti.Floer.contDiffOn_almostComplexInChartAt_of_contDiff_comp`: structures `C^n` in the
  charts, read along a `C^n` curve, are `C^n` in the charts; the two lemmas below come from it.
* `TauCeti.Floer.contDiffOn_almostComplexInChartAt_of_realChart_add_mul_endChart`: structures
  `C^n` in the charts over a set containing an end read through an affine map, and cylindrical on
  that end, have end structures `C^n` in the charts.
* `TauCeti.Floer.contDiffOn_almostComplexInChartAt_of_endChart`: structures `C^n` in the charts
  over `S` and cylindrical on an end have end structures `C^n` in the charts;
  `TauCeti.Floer.contDiffOn_almostComplexInChartAt_of_endChart_add` is the same for a translated
  end, for structures `C^n` over any set containing one circle of it.

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart`: structures uniformly tame on compact
  subsets of `S` and cylindrical on an end have uniformly tame end structures.
* `contDiffOn_and_tames_and_periodic_of_endChart_add`: structures `C³` and tamed over a set
  containing one circle of a translated end, and cylindrical on it, have `C³`, tamed, one-periodic
  end structures.
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset`: a finite-energy Floer
  solution on `S` minus a finite set breaks off an orbit at each end.
* `exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart`: the end orbit of a
  pointwise limit on `S` off a finite set, read in the positive end chart.
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation`: a
  finite-energy Floer pair of pants on `S` minus a finite set, in a closed manifold, for the
  pair-of-pants perturbation, breaks off an orbit at each end where the data are cylindrical.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart)

namespace TauCeti

namespace Floer

/-- **The end region off finitely many points.** For a finite set `Z` and a height `T`, there are
a height `a ≥ T` and an open subset `U` of `S \ Z`, on which the positive end coordinate of the end
`q` exceeds `a`, containing the image `φ'_q(ζ)` of every `ζ` with `ζ.1 > a`. -/
theorem exists_isOpen_subset_sdiff_forall_lt (q : Puncture) (Z : Finset (ℝ × ℝ)) (T : ℝ) :
    ∃ a, T ≤ a ∧ ∃ U, IsOpen U ∧ U ⊆ thricePuncturedSphereReal \ ↑Z ∧
      (∀ z ∈ U, a < (positiveEndCoord q z).1) ∧
      ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U := by
  -- Beyond the heights of `max T 0` and of the points of `Z`, the end `q` lies in `S \ Z`.
  obtain ⟨b, hb⟩ := (Z.finite_toSet.image fun z ↦ (positiveEndCoord q z).1).bddAbove
  set a := max (max T 0) b
  refine ⟨a, (le_max_left T 0).trans (le_max_left _ b),
    (thricePuncturedSphereReal \ ↑Z) ∩ (fun z ↦ (positiveEndCoord q z).1) ⁻¹' Ioi a,
    ContinuousOn.isOpen_inter_preimage (fun z hz ↦ (continuousAt_fst_positiveEndCoord q
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz.1) q)).continuousWithinAt)
      (isOpen_thricePuncturedSphereReal.sdiff Z.finite_toSet.isClosed) isOpen_Ioi,
    inter_subset_left, fun z hz ↦ hz.2, fun ζ hζ ↦ ?_⟩
  have hζ' := fst_positiveEndCoord_positiveEndChart q ζ
  refine ⟨⟨positiveEndChart_mem_thricePuncturedSphereReal
    (((le_max_right T 0).trans (le_max_left _ b)).trans_lt hζ), fun hZ ↦ ?_⟩, ?_⟩
  · have := hb ⟨_, hZ, rfl⟩
    simp only [hζ'] at this
    linarith [le_max_right (max T 0) b]
  · simpa only [mem_preimage, mem_Ioi, hζ'] using hζ

/-- Far out along the end `q`, the points of its positive end chart lie in `S` off a finite set. -/
theorem eventually_positiveEndChart_mem_sdiff (q : Puncture) (Z : Finset (ℝ × ℝ)) :
    ∀ᶠ s in atTop, ∀ t, positiveEndChart q (s, t) ∈ thricePuncturedSphereReal \ ↑Z := by
  obtain ⟨a, -, U, -, hUZ, -, hU⟩ := exists_isOpen_subset_sdiff_forall_lt q Z 0
  filter_upwards [eventually_gt_atTop a] with s hs t using hUZ (hU (s, t) hs)

/-- **Pointwise limits off finitely many points, far out along an end.** If maps `wₙ` converge
pointwise to `v` on `S` off a finite set `Z`, then far out along the end `q`, read in its positive
end chart, they converge to `v` at every point. -/
theorem eventually_tendsto_positiveEndChart {ι X : Type*} [TopologicalSpace X] {l : Filter ι}
    {w : ι → ℝ × ℝ → X} {v : ℝ × ℝ → X} {Z : Finset (ℝ × ℝ)}
    (hpt : ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ w n z) l (𝓝 (v z)))
    (q : Puncture) :
    ∀ᶠ s in atTop, ∀ t, Tendsto (fun n ↦ w n (positiveEndChart q (s, t))) l
      (𝓝 (v (positiveEndChart q (s, t)))) :=
  (eventually_positiveEndChart_mem_sdiff q Z).mono fun _ hs t ↦ hpt _ (hs t)

/-- Maps which agree on `S` off a finite set have the same limits along the end `q`, read at a fixed
height `t` of its positive end chart. -/
theorem tendsto_positiveEndChart_congr {X : Type*} {v w : ℝ × ℝ → X} {Z : Finset (ℝ × ℝ)}
    (h : EqOn v w (thricePuncturedSphereReal \ ↑Z)) (q : Puncture) (t : ℝ) {l : Filter X} :
    Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop l ↔
      Tendsto (fun s ↦ w (positiveEndChart q (s, t))) atTop l :=
  tendsto_congr' <| (eventually_positiveEndChart_mem_sdiff q Z).mono fun _ hs ↦ h (hs t)

/-- The loops along the end `q` of maps which agree on `S` off a finite set have the same uniform
limits. -/
theorem tendstoUniformly_positiveEndChart_congr {X : Type*} [UniformSpace X] {v w : ℝ × ℝ → X}
    {Z : Finset (ℝ × ℝ)} (h : EqOn v w (thricePuncturedSphereReal \ ↑Z)) (q : Puncture)
    {γ : ℝ → X} :
    TendstoUniformly (fun s t ↦ v (positiveEndChart q (s, t))) γ atTop ↔
      TendstoUniformly (fun s t ↦ w (positiveEndChart q (s, t))) γ atTop :=
  tendstoUniformly_congr <| (eventually_positiveEndChart_mem_sdiff q Z).mono fun _ hs ↦
    funext fun t ↦ h (hs t)

/-- **Structures read along a curve are as regular as the structures.** Let `J(z, x)` be
structures on the tangent spaces of a manifold `M` which are `C^n` in the charts of `M` over a set
`D₀ ⊆ ℝ × ℝ`, and let `g : ℝ → ℝ × ℝ` be a `C^n` curve in `D₀`. If the structures `J_q(t, x)` are
those of `J` along `g`, then they are `C^n` in the charts of `M`. The regularity lemmas for end
structures below read `J` along one circle of an end. -/
theorem contDiffOn_almostComplexInChartAt_of_contDiff_comp {E HM M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] {n : WithTop ℕ∞}
    {D₀ : Set (ℝ × ℝ)} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α J) (D₀ ×ˢ (extChartAt I α).target))
    {g : ℝ → ℝ × ℝ} (hg : ContDiff ℝ n g) (hgD₀ : ∀ t, g t ∈ D₀)
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJg : ∀ t x, J (g t) x = Jq t x) (α : M) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target) := by
  have hgJ : (fun z : ℝ × ℝ ↦ J (g z.2)) = fun z ↦ Jq z.2 :=
    funext fun z ↦ funext fun x ↦ hJg z.2 x
  rw [← hgJ]
  exact ((hJ α).comp ((hg.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd).contDiffOn
    (s := univ ×ˢ (extChartAt I α).target) fun w hw ↦ ⟨hgD₀ w.1.2, hw.2⟩).congr
    fun w _ ↦ almostComplexInChartAt_comp (fun z : ℝ × ℝ ↦ g z.2) w

/-- **Structures cylindrical on an end read through an affine map are as regular as the
structures.** Let `A(w) = c + a w` send the part `s > T` of the positive end chart of `q` into a set
`U`, and let `J(z, x)` be structures which are `C^n` in the charts of `M` over `U`. If beyond `T` on
the end read through `A` they are end structures `J_q(t, x)`, then the end structures are `C^n` in
the charts of `M`. -/
theorem contDiffOn_almostComplexInChartAt_of_realChart_add_mul_endChart {E HM M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace HM]
    {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold I (⊤ : ℕ∞) M] {n : WithTop ℕ∞}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set (ℝ × ℝ)}
    (hJ : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    {q : Puncture} {c a : ℂ} {T : ℝ}
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ s t x, T ≤ s →
      J (realChart (fun w ↦ c + a * w) (endChart q (q.endSign * s, t))) x = Jq t x) (α : M) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target) :=
  -- The end structures are the structures on the circle `s = T + 1` of the end.
  contDiffOn_almostComplexInChartAt_of_contDiff_comp hJ
    (g := fun t ↦ realChart (fun w ↦ c + a * w) (endChart q (q.endSign * (T + 1), t)))
    ((TauCeti.Complex.contDiff_realChart (by fun_prop)).comp
      ((contDiff_endChart q n).comp (contDiff_const.prodMk contDiff_id)))
    (fun t ↦ by
      simp only [endChart_eq_positiveEndChart]
      exact hUq _ (by simp))
    (fun t x ↦ hJq _ t x (by linarith)) α

/-- **Structures cylindrical on a translated end are as regular as the structures nearby.** Let
`J(z, x)` be structures on the tangent spaces of a manifold `M` which are `C^n` in the charts of `M`
over a set `D₀ ⊆ ℝ × ℝ`. If beyond `T₀` on the end `q` translated by `o` they are end structures
`J_q(t, x)`, and the circle of that end at some height `s₀ ≥ T₀` lies in `D₀`, then the end
structures are `C^n` in the charts of `M`. The end structures are those of that circle. -/
theorem contDiffOn_almostComplexInChartAt_of_endChart_add {E HM M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] {n : WithTop ℕ∞}
    {D₀ : Set (ℝ × ℝ)} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α J) (D₀ ×ˢ (extChartAt I α).target))
    (q : Puncture) (o : ℝ × ℝ) {T₀ s₀ : ℝ} (hs₀ : T₀ ≤ s₀)
    (hD₀ : ∀ t, endChart q (q.endSign * s₀, t) + o ∈ D₀)
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t) + o) x = Jq t x) (α : M) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target) :=
  contDiffOn_almostComplexInChartAt_of_contDiff_comp hJ
    (g := fun t ↦ endChart q (q.endSign * s₀, t) + o)
    (((contDiff_endChart q n).comp (contDiff_const.prodMk contDiff_id)).add contDiff_const) hD₀
    (fun t x ↦ hJe _ t x hs₀) α

/-- **Structures cylindrical on an end are as regular as the structures on `S`.** Let `J(z, x)` be
structures on the tangent spaces of a manifold `M` which are `C^n` in the charts of `M` over
`S = ℂ ∖ {0, 1}` (read in real coordinates). If beyond `T₀` on the end `q` they are end structures
`J_q(t, x)`, then the end structures are `C^n` in the charts of `M`, as the convergence theorems of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed` require. -/
theorem contDiffOn_almostComplexInChartAt_of_endChart {E HM M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] {n : WithTop ℕ∞} {T₀ : ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    {q : Puncture} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x) (α : M) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target) :=
  -- The end structures are the structures on the circle `s = max T₀ 0` of the end.
  contDiffOn_almostComplexInChartAt_of_endChart_add hJ q 0 (le_max_left T₀ 0)
    (fun t ↦ by
      rw [add_zero]
      exact endChart_mem_thricePuncturedSphereReal (by simp [← mul_assoc]))
    (fun s t x hs ↦ by rw [add_zero]; exact hJe s t x hs) α

end Floer

namespace SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F} {T₀ : ℝ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **Structures cylindrical on an end are uniformly tame there.** Let `J(z, x)` be structures on
the tangent spaces of `M`, uniformly tame with respect to `e : M → F` on every compact subset `D`
of `S = ℂ ∖ {0, 1}` (read in real coordinates): `c ‖d e v‖² ≤ ω(v, J(z, x) v)` for `z ∈ D`, with
`c > 0` depending on `D`. If beyond `T₀` on the end `q` they are end structures `J_q(t, x)`, then
the end structures are uniformly tame for all `t`. -/
theorem exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart (hω : ω.IsNondegenerate)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    {q : Puncture} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x) :
    ∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq t x v) := by
  -- The end structures are the structures on the circle `s = max T₀ 0` of the end, a compact
  -- subset of `S`, since the end chart has period one in `t`.
  set f : ℝ → ℝ × ℝ := fun t ↦ endChart q (q.endSign * max T₀ 0, t)
  have hf : Periodic f 1 := fun t ↦ endChart_add_one q _ t
  have hD : IsCompact (range f) := hf.compact_of_continuous one_ne_zero
    ((contDiff_endChart q 0).continuous.comp (continuous_const.prodMk continuous_id))
  have hDS : range f ⊆ thricePuncturedSphereReal := by
    rintro _ ⟨t, rfl⟩
    exact endChart_mem_thricePuncturedSphereReal (by simp [← mul_assoc])
  obtain ⟨c, hc, h⟩ := hJc _ hD hDS
  refine ⟨c, hc, fun t x v ↦ ?_⟩
  rw [← hJe _ t x (le_max_left T₀ 0)]
  exact h _ ⟨t, rfl⟩ x v

omit [FiniteDimensional ℝ F] in
/-- **The end structures of structures cylindrical on a translated end.** Let `J(z, x)` be
structures on the tangent spaces of `M` which are `C³` in the charts of `M` over a set
`D₀ ⊆ ℝ × ℝ` and tamed by `ω` on `D₀`. If beyond `T₀` on the end `q` translated by `o` they are end
structures `J_q(t, x)`, and the circle of that end at some height `s₀ ≥ T₀` lies in `D₀`, then the
end structures are those of that circle. So they are `C³` in the charts of `M`, both as a family
over the line and read as a family over the strip, they are tamed by `ω`, and they have period
one. -/
theorem contDiffOn_and_tames_and_periodic_of_endChart_add (hω : ω.IsNondegenerate)
    {D₀ : Set (ℝ × ℝ)} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (D₀ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D₀, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (q : Puncture) (o : ℝ × ℝ) {s₀ : ℝ} (hs₀ : T₀ ≤ s₀)
    (hD₀ : ∀ t, endChart q (q.endSign * s₀, t) + o ∈ D₀)
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t) + o) x = Jq t x) :
    (∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) ∧ Periodic Jq 1 := by
  have hJs (α : M) := contDiffOn_almostComplexInChartAt_of_endChart_add hJ q o hs₀ hD₀ hJe α
  refine ⟨hJs, contDiffOn_almostComplexInChartAt_of_snd (J := fun z ↦ Jq z.2) (a := 0) hJs,
    fun t x ↦ hJe s₀ t x hs₀ ▸ hJt _ (hD₀ t) x, fun t ↦ funext fun x ↦ ?_⟩
  rw [← hJe s₀ (t + 1) x hs₀, ← hJe s₀ t x hs₀, endChart_add_one]

/-- **A finite-energy Floer solution off finitely many points breaks off an orbit at each end.** Let
`ω` be a nondegenerate two-form on a manifold `M`, let `K` be equal to `H_q(t) dt` beyond `T₀` on
an end `q` of `S = ℂ ∖ {0, 1}`, for a `1`-periodic `C¹` Hamiltonian `H_q`, let `Z` be a finite set,
and let `u` be `C¹` on `S \ Z`, with image in a compact set `B`, solving the Floer equation
`(du - X_K)^{0,1} = 0` on `S \ Z` for structures `J(z, u)`. Let `e : M → F` be a `C¹` map into a
finite-dimensional normed space, injective on `B` and with injective differential at the points of
`B`. Suppose that beyond `T₀` on the end `q` the structures are end structures `J_q(t, x)`, which
are uniformly tame with respect to `e` on `B`: `c ‖d e v‖² ≤ ω(v, J_q(t, x) v)` with `c > 0`. If
the energy of `u` over `S \ Z` is finite, then there are a `1`-periodic orbit `y` of the
Hamiltonian vector field of `H_q` in `B` and `s_n → ∞` such that the loops `t ↦ u(φ_q(±s_n, t))`,
with the sign of the end, converge to `y`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {B : Set M} (hB : IsCompact B) (he_inj : InjOn e B)
    (hde : ∀ p ∈ B, Injective (mvfderiv I e p)) {Z : Finset (ℝ × ℝ)} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (thricePuncturedSphereReal \ ↑Z))
    (huB : ∀ z ∈ thricePuncturedSphereReal \ ↑Z, u z ∈ B)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t, ∀ x ∈ B, ∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq t x v))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal \ ↑Z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1, (∀ t, y t ∈ B) ∧
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (u (endChart q (q.endSign * σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ u (endChart q (q.endSign * σ n, t))) atTop (𝓝 (y t)) := by
  obtain ⟨a, ha, U, hU, hUS, hUa, haU⟩ := exists_isOpen_subset_sdiff_forall_lt q Z (max T₀ 0)
  -- On that part of the end the structures are the end structures, so they are uniformly tame.
  have hJU : ∀ z ∈ U, ∀ v, c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤
      hω.symplecticFormAt (u z) v (J z (u z) v) := fun z hz v ↦ by
    have ha' : max T₀ 0 < (positiveEndCoord q z).1 := ha.trans_lt (hUa z hz)
    have h := hJe _ (q.endSign * (positiveEndCoord q z).2) (u z)
      ((le_max_left T₀ 0).trans ha'.le)
    rw [← positiveEndChart_mk, Prod.mk.eta,
      positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord
        ((le_max_right T₀ 0).trans_lt ha')] at h
    rw [h]
    exact hJc _ _ (huB z (hUS hz)) v
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen q hKH hH hHs he
    hB he_inj hde hU (hu.mono hUS) (fun z hz ↦ huB z (hUS hz)) (fun z ↦ J z (u z)) hc hJU
    (fun z hz ↦ hfloer z (hUS hz)) (ne_top_of_le_ne_top hE (lintegral_mono_set hUS)) haU

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- **The end orbit of a limit on `S`, read in the positive end chart.** Let maps `uₙ` converge
pointwise to `v` on `S` off a finite set `Z`, and let the loops of `v` in the end chart `φ_q`
converge to a one-periodic orbit `y` of `H_q`, pointwise in `M` and uniformly after applying a
continuous `e`. Then `x(t) = y(±t)` is a one-periodic orbit of the end Hamiltonian `H'_q` of the
positive end chart `φ'_q`, the loops `t ↦ v(φ'_q(s, t))` converge to `x` as `s → ∞`, pointwise in
`M` and uniformly after applying `e`, and far out along the end the `uₙ` converge to `v` at the
points `φ'_q(s, 0)`, after applying `e`. -/
theorem exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart
    (he : Continuous e) (q : Puncture) {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)}
    (hpt : ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    {y : ℝ → M} (hy : y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1)
    (hyu : TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop)
    (hyp : ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t))) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (positiveEndChart q (s, 0)))) atTop
        (𝓝 (e (v (positiveEndChart q (s, 0)))))) ∧
      TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ x) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (x t)) := by
  -- In the positive end chart, the loops of `v` converge to the orbit `t ↦ y(±t)` of `H'_q`.
  have hx : (fun t ↦ y (q.endSign * t)) ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 :=
    mem_periodicSolutions_positiveEndHamiltonian_iff.2 (by simpa only [endSign_mul_endSign_mul])
  refine ⟨_, hx, ?_, tendstoUniformly_comp_positiveEndChart (u := fun z ↦ e (v z)) hyu,
    fun t ↦ by simpa only [positiveEndChart_mk] using hyp (q.endSign * t)⟩
  exact (eventually_tendsto_positiveEndChart hpt q).mono fun s hs ↦ (he.tendsto _).comp (hs 0)

/-- **A finite-energy Floer pair of pants breaks off an orbit at each end.** A `C¹` Floer pair of
pants `v` on `S \ Z`, for `S = ℂ ∖ {0, 1}` and a finite set `Z`, in a closed manifold `M`, for the
pair-of-pants perturbation of Hamiltonians `H` and structures `J(z, x)` which are uniformly tame
with respect to `e` over compact subsets of `S`, with integrable energy density over `S \ Z`, breaks
off a `1`-periodic orbit of `H r` at an end `r` where `H r` is `1`-periodic and `C¹` and the
structures are cylindrical beyond `T₀`: this is
`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset` for the pair-of-pants
perturbation. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation
    [CompactSpace M] (hω : ω.IsNondegenerate) (r : Puncture) (hH : Periodic (H r) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jr : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart r (r.endSign * s, t)) x = Jr t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p))
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hvfl : ∀ y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J y (v y)) (ω.perturbedMFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
      (thricePuncturedSphereReal \ ↑Z)) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
      ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart r (r.endSign * R n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart r (r.endSign * R n, t))) atTop (𝓝 (y t)) := by
  -- Beyond the height `max T₀ 2` of the end `r` the data are cylindrical.
  obtain ⟨c, hc, hJr⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart hJc hJe
  obtain ⟨y, hy, -, h⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset
      (K := pairOfPantsPerturbation H) (T₀ := max T₀ 2) (Z := Z) r
      (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm
        ((le_max_right T₀ 2).trans hw) x) hH hHs he isCompact_univ he_inj.injOn
      (fun x _ ↦ hde x) hv (fun _ _ ↦ mem_univ _)
      (fun s t x hs ↦ hJe s t x ((le_max_left T₀ 2).trans hs)) hc (fun t x _ v ↦ hJr t x v)
      hvfl hint.lintegral_lt_top.ne
  exact ⟨y, hy, h⟩

end SmoothTwoForm.IsNondegenerate

end TauCeti
