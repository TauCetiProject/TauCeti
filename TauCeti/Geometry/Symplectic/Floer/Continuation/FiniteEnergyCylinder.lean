/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Velocity
public import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# Continuation cylinders of finite energy in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`. Let `H₀` and `H₁` be smooth
Hamiltonians and `J₀` and `J₁` smooth families of almost complex structures tamed by `ω`, all of
period one in time. **Continuation data** between `(H₀, J₀)` and `(H₁, J₁)` are smooth families
`H(s, t)` and `J(s, t)` over the cylinder, of period one in `t` and with `J` tamed by `ω`, which are
`(H₀, J₀)` for `s` near `-∞` and `(H₁, J₁)` for `s` near `∞`
(`TauCeti.SmoothTwoForm.IsContinuationData`). A **continuation cylinder** from a loop `x₀` to a loop
`x₁` is a map `u : ℝ × ℝ → M` of period one in `t` and of finite energy that solves

`∂ₛu + J(s, t)(u) (∂ₜu - X_{H(s, t)}(u)) = 0`

and whose loops converge to `x₀` as `s → -∞` and to `x₁` as `s → ∞`
(`TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder`).

Data that do not depend on `s` are continuation data from their end data to themselves
(`TauCeti.SmoothTwoForm.isContinuationData_comp_snd`), and their continuation cylinders with
contractible loops are the Floer trajectories (`TauCeti.SmoothTwoForm.IsFloerTrajectory`), which
are defined as such. In general the translations along `s` do not preserve
the equation, so continuation cylinders are not taken up to translation.

This file shows that continuation cylinders are smooth, that the loops at their ends are
one-periodic orbits of `H₀` and of `H₁`, and that they converge to these orbits in `C¹`. Near each
end a continuation cylinder solves the Floer equation of the data of this end, so the results on
Floer half-cylinders of finite energy apply. The reflection `(s, t) ↦ (-s, -t)` exchanges the two
ends. The curvature `∂ₛH` of the data vanishes near the ends, so its integral along maps to `M` is
bounded and depends continuously on the map. Neither closedness nor weak exactness of `ω` is
assumed, nor that the orbits are nondegenerate.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `IsContinuationData hω H₀ H₁ J₀ J₁ H J`: `H` and `J` are continuation data from `(H₀, J₀)` to
  `(H₁, J₁)`.
* `IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u`: `u` is a continuation cylinder from `x₀` to
  `x₁`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `isContinuationData_comp_snd`: data that do not depend on `s` are continuation data.
* `isContinuationData_continuationHomotopy`: the linear homotopy of two Hamiltonians, cut off in
  `s`, gives continuation data.
* `IsContinuationData.exists_forall_abs_setIntegral_hamiltonianCurvature_le`: the integrated
  curvature is bounded, uniformly over all continuous maps to `M`.
* `IsContinuationData.tendsto_setIntegral_hamiltonianCurvature`: the integrated curvature converges
  along pointwise convergent maps.
* `IsFiniteEnergyContinuationCylinder.contMDiff`: continuation cylinders are smooth.
* `IsFiniteEnergyContinuationCylinder.left_mem_periodicSolutions`,
  `IsFiniteEnergyContinuationCylinder.right_mem_periodicSolutions`: the ends are one-periodic
  orbits.
* `IsFiniteEnergyContinuationCylinder.tendsto_tangentBundle_mfderiv_atBot`,
  `IsFiniteEnergyContinuationCylinder.tendsto_tangentBundle_mfderiv_atTop`: convergence to the ends
  in `C¹`.
* `IsFiniteEnergyContinuationCylinder.tendsto_curveVelocity_fst_atBot`,
  `IsFiniteEnergyContinuationCylinder.tendsto_curveVelocity_fst_atTop`: the velocity `∂ₛu` tends to
  `0` at the ends.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524, on continuation maps of capped Floer complexes.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]

/-! ### Continuation data -/

section Data

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M}

/-- **Continuation data** from `(H₀, J₀)` to `(H₁, J₁)`, for a nondegenerate two-form `ω`: smooth
Hamiltonians `H(s, t)` and smooth almost complex structures `J(s, t)` tamed by `ω`, of period one in
`t`, which are `H₀(t)` and `J₀(t)` for `s` near `-∞`, and `H₁(t)` and `J₁(t)` for `s` near `∞`. The
data of the ends inherit the regularity, the period and the tameness. -/
structure IsContinuationData (hω : ω.IsNondegenerate) (H₀ H₁ : ℝ → M → ℝ)
    (J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (H : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) : Prop where
  /-- The Hamiltonians are smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry H)
  /-- The Hamiltonians have period one in `t`. -/
  apply_add_one : ∀ s t, H (s, t + 1) = H (s, t)
  /-- The almost complex structures are smooth in the charts of `M`. -/
  contDiffOn_almostComplex : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target)
  /-- The almost complex structures have period one in `t`. -/
  almostComplex_add_one : ∀ s t, J (s, t + 1) = J (s, t)
  /-- The almost complex structures are tamed by `ω`. -/
  tames : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)
  /-- Near `s = -∞` the data are those of the left end. -/
  eventually_atBot : ∀ᶠ s in atBot, ∀ t, H (s, t) = H₀ t ∧ J (s, t) = J₀ t
  /-- Near `s = ∞` the data are those of the right end. -/
  eventually_atTop : ∀ᶠ s in atTop, ∀ t, H (s, t) = H₁ t ∧ J (s, t) = J₁ t

variable {hω : ω.IsNondegenerate} {H₀ H₁ : ℝ → M → ℝ}
  {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {H : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Data independent of `s`.** Smooth Hamiltonians `H₀` and smooth almost complex structures `J₀`
tamed by `ω`, of period one, are continuation data from `(H₀, J₀)` to itself. -/
theorem isContinuationData_comp_snd (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H₀)) (hHper : Periodic H₀ 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J₀)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J₀ 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J₀ t x)) :
    IsContinuationData hω H₀ H₀ J₀ J₀ (fun z ↦ H₀ z.2) fun z ↦ J₀ z.2 where
  contMDiff := hH.comp (contDiff_snd.contMDiff.prodMap contMDiff_id)
  apply_add_one _ t := hHper t
  contDiffOn_almostComplex α := contDiffOn_almostComplexInChartAt_comp (hJ α) contDiff_snd
    fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  almostComplex_add_one _ t := hJper t
  tames z := hJt z.2
  eventually_atBot := .of_forall fun _ _ ↦ ⟨rfl, rfl⟩
  eventually_atTop := .of_forall fun _ _ ↦ ⟨rfl, rfl⟩

/-- **The continuation homotopy.** For smooth Hamiltonians `H₀` and `H₁` and a smooth family of tame
almost complex structures `J_t`, all of period one, the linear homotopy from `H₀` to `H₁`, cut off
in `s` (`TauCeti.Floer.continuationHomotopy`), and the family `J_t` are continuation data. -/
theorem isContinuationData_continuationHomotopy (hω : ω.IsNondegenerate)
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H₀)) (hH₀p : Periodic H₀ 1)
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H₁)) (hH₁p : Periodic H₁ 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J₀)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J₀ 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J₀ t x)) :
    IsContinuationData hω H₀ H₁ J₀ J₀ (continuationHomotopy H₀ H₁) fun z ↦ J₀ z.2 where
  contMDiff := contMDiff_uncurry_continuationHomotopy hH₀ hH₁
  apply_add_one := continuationHomotopy_add_one hH₀p hH₁p
  contDiffOn_almostComplex α := contDiffOn_almostComplexInChartAt_comp (hJ α) contDiff_snd
    fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  almostComplex_add_one _ t := hJper t
  tames z := hJt z.2
  eventually_atBot := (eventually_le_atBot 0).mono fun _ hs t ↦
    ⟨funext (continuationHomotopy_of_nonpos (z := (_, t)) hs), rfl⟩
  eventually_atTop := (eventually_ge_atTop 1).mono fun _ hs t ↦
    ⟨funext (continuationHomotopy_of_one_le (z := (_, t)) hs), rfl⟩

namespace IsContinuationData

/-- Continuation data are those of the ends outside a bounded range `|s| < r`. -/
theorem exists_forall_eq (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) :
    ∃ r : ℝ, 0 ≤ r ∧ (∀ z : ℝ × ℝ, z.1 ≤ -r → H z = H₀ z.2 ∧ J z = J₀ z.2) ∧
      ∀ z : ℝ × ℝ, r ≤ z.1 → H z = H₁ z.2 ∧ J z = J₁ z.2 := by
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 hD.eventually_atBot
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 hD.eventually_atTop
  exact ⟨max 0 (max (-a) b), le_max_left _ _,
    fun z hz ↦ ha z.1 (by linarith [le_max_right 0 (max (-a) b), le_max_left (-a) b]) z.2,
    fun z hz ↦ hb z.1 (by linarith [le_max_right 0 (max (-a) b), le_max_right (-a) b]) z.2⟩

/-- **Reflecting continuation data.** If `H` and `J` are continuation data from `(H₀, J₀)` to
`(H₁, J₁)`, then `-H(-s, -t)` and `J(-s, -t)` are continuation data from `(-H₁(-t), J₁(-t))` to
`(-H₀(-t), J₀(-t))`. -/
theorem comp_neg (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) :
    IsContinuationData hω (fun t x ↦ -H₁ (-t) x) (fun t x ↦ -H₀ (-t) x) (fun t ↦ J₁ (-t))
      (fun t ↦ J₀ (-t)) (fun z x ↦ -H (-z) x) fun z ↦ J (-z) where
  contMDiff := (hD.contMDiff.comp (contDiff_neg.contMDiff.prodMap contMDiff_id)).neg
  apply_add_one s t := funext fun x ↦ congrArg (fun f : M → ℝ ↦ -f x)
    (Periodic.comp_neg (f := fun t ↦ H (-s, t)) (hD.apply_add_one (-s)) t)
  contDiffOn_almostComplex α := contDiffOn_almostComplexInChartAt_comp
    (hD.contDiffOn_almostComplex α) contDiff_neg fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  almostComplex_add_one s := Periodic.comp_neg (f := fun t ↦ J (-s, t))
    (hD.almostComplex_add_one (-s))
  tames z := hD.tames (-z)
  eventually_atBot := (tendsto_neg_atBot_atTop.eventually hD.eventually_atTop).mono fun _ hs t ↦
    ⟨funext fun x ↦ congrArg (fun f : M → ℝ ↦ -f x) (hs (-t)).1, (hs (-t)).2⟩
  eventually_atTop := (tendsto_neg_atTop_atBot.eventually hD.eventually_atBot).mono fun _ hs t ↦
    ⟨funext fun x ↦ congrArg (fun f : M → ℝ ↦ -f x) (hs (-t)).1, (hs (-t)).2⟩

/-- The Hamiltonian of the right end is smooth. -/
theorem contMDiff_right (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H₁) := by
  obtain ⟨r, -, -, hr⟩ := hD.exists_forall_eq
  exact (hD.contMDiff.comp ((contDiff_const (c := r)).prodMk contDiff_id |>.contMDiff.prodMap
    contMDiff_id)).congr fun p ↦ (congrFun (hr (r, p.1) le_rfl).1 p.2).symm

/-- The Hamiltonian of the left end is smooth. -/
theorem contMDiff_left (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H₀) := by
  obtain ⟨r, -, hr, -⟩ := hD.exists_forall_eq
  exact (hD.contMDiff.comp ((contDiff_const (c := -r)).prodMk contDiff_id |>.contMDiff.prodMap
    contMDiff_id)).congr fun p ↦ (congrFun (hr (-r, p.1) le_rfl).1 p.2).symm

/-- The Hamiltonian of the right end has period one. -/
theorem periodic_right (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) : Periodic H₁ 1 := by
  obtain ⟨r, -, -, hr⟩ := hD.exists_forall_eq
  exact fun t ↦ (hr (r, t + 1) le_rfl).1.symm.trans
    ((hD.apply_add_one r t).trans (hr (r, t) le_rfl).1)

/-- The Hamiltonian of the left end has period one. -/
theorem periodic_left (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) : Periodic H₀ 1 := by
  obtain ⟨r, -, hr, -⟩ := hD.exists_forall_eq
  exact fun t ↦ (hr (-r, t + 1) le_rfl).1.symm.trans
    ((hD.apply_add_one (-r) t).trans (hr (-r, t) le_rfl).1)

/-- The almost complex structures of the right end are smooth in the charts of `M`. -/
theorem contDiffOn_almostComplex_right (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) (α : M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J₁) (univ ×ˢ (extChartAt I α).target) := by
  obtain ⟨r, -, -, hr⟩ := hD.exists_forall_eq
  rw [show J₁ = fun t ↦ J (r, t) from funext fun t ↦ (hr (r, t) le_rfl).2.symm]
  exact contDiffOn_almostComplexInChartAt_comp (hD.contDiffOn_almostComplex α)
    (contDiff_const.prodMk contDiff_id) fun _ hp ↦ ⟨mem_univ _, hp.2⟩

/-- The almost complex structures of the left end are smooth in the charts of `M`. -/
theorem contDiffOn_almostComplex_left (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) (α : M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J₀) (univ ×ˢ (extChartAt I α).target) := by
  obtain ⟨r, -, hr, -⟩ := hD.exists_forall_eq
  rw [show J₀ = fun t ↦ J (-r, t) from funext fun t ↦ (hr (-r, t) le_rfl).2.symm]
  exact contDiffOn_almostComplexInChartAt_comp (hD.contDiffOn_almostComplex α)
    (contDiff_const.prodMk contDiff_id) fun _ hp ↦ ⟨mem_univ _, hp.2⟩

/-- The almost complex structures of the right end have period one. -/
theorem periodic_almostComplex_right (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) :
    Periodic J₁ 1 := by
  obtain ⟨r, -, -, hr⟩ := hD.exists_forall_eq
  exact fun t ↦ (hr (r, t + 1) le_rfl).2.symm.trans
    ((hD.almostComplex_add_one r t).trans (hr (r, t) le_rfl).2)

/-- The almost complex structures of the left end have period one. -/
theorem periodic_almostComplex_left (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) :
    Periodic J₀ 1 := by
  obtain ⟨r, -, hr, -⟩ := hD.exists_forall_eq
  exact fun t ↦ (hr (-r, t + 1) le_rfl).2.symm.trans
    ((hD.almostComplex_add_one (-r) t).trans (hr (-r, t) le_rfl).2)

/-- The almost complex structures of the right end are tamed by `ω`. -/
theorem tames_right (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) (t : ℝ) (x : M) :
    (hω.symplecticFormAt x).Tames (J₁ t x) := by
  obtain ⟨r, -, -, hr⟩ := hD.exists_forall_eq
  exact (hr (r, t) le_rfl).2 ▸ hD.tames (r, t) x

/-- The almost complex structures of the left end are tamed by `ω`. -/
theorem tames_left (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) (t : ℝ) (x : M) :
    (hω.symplecticFormAt x).Tames (J₀ t x) := by
  obtain ⟨r, -, hr, -⟩ := hD.exists_forall_eq
  exact (hr (-r, t) le_rfl).2 ▸ hD.tames (-r, t) x

/-- **The curvature of continuation data has compact support.** Over the strip `0 ≤ t ≤ 1` the
curvature `∂ₛH` vanishes outside a compact set, since near the ends the data do not depend on
`s`. -/
theorem exists_isCompact_forall_hamiltonianCurvature_eq_zero
    (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) :
    ∃ D ⊆ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, IsCompact D ∧ ∀ z ∈ (univ ×ˢ Icc 0 1) \ D, ∀ x,
      ω.hamiltonianCurvature (fun _ _ ↦ 0) H z x = 0 := by
  obtain ⟨r, -, hr₀, hr₁⟩ := hD.exists_forall_eq
  refine ⟨Icc (-r) r ×ˢ Icc 0 1, prod_mono_left (subset_univ _), isCompact_Icc.prod isCompact_Icc,
    fun z hz x ↦ ?_⟩
  have hz' : z.1 < -r ∨ r < z.1 := by
    by_contra! h
    exact hz.2 ⟨h, hz.1.2⟩
  obtain h | h := hz'
  · exact ω.hamiltonianCurvature_eq_zero_of_cylindrical (.of_forall fun _ _ ↦ rfl)
      (eventually_of_mem (Iio_mem_nhds h) fun s (hs : s < -r) t ↦
        (hr₀ (s, t) hs.le).1.trans (hr₀ (z.1, t) h.le).1.symm) z.2 x
  · exact ω.hamiltonianCurvature_eq_zero_of_cylindrical (.of_forall fun _ _ ↦ rfl)
      (eventually_of_mem (Ioi_mem_nhds h) fun s (hs : r < s) t ↦
        (hr₁ (s, t) hs.le).1.trans (hr₁ (z.1, t) h.le).1.symm) z.2 x

variable [CompactSpace M]

/-- **The integrated curvature of continuation data is bounded.** The curvature `∂ₛH` vanishes near
the ends, so along every continuous map `u` to a closed manifold it is integrable over the cylinder,
with an integral bounded independently of `u`. -/
theorem exists_forall_abs_setIntegral_hamiltonianCurvature_le
    (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) :
    ∃ C : ℝ, ∀ u : ℝ × ℝ → M, Continuous u →
      IntegrableOn (fun z ↦ ω.hamiltonianCurvature (fun _ _ ↦ 0) H z (u z)) (univ ×ˢ Icc 0 1) ∧
        |∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature (fun _ _ ↦ 0) H z (u z)| ≤ C := by
  have hcont := hω.continuous_hamiltonianCurvature (Ks := fun _ _ ↦ 0) contMDiff_const
    (hD.contMDiff.of_le (by simp))
  obtain ⟨D, hDsub, hDc, hzero⟩ := hD.exists_isCompact_forall_hamiltonianCurvature_eq_zero
  obtain ⟨B, hB⟩ := (hDc.prod isCompact_univ).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨B * volume.real D, fun u hu ↦ ⟨?_, ?_⟩⟩
  · exact ((hcont.comp (continuous_id.prodMk hu)).continuousOn.integrableOn_compact hDc
      ).of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc)
        fun z hz ↦ hzero z hz (u z)
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc)
      hDsub fun z hz ↦ hzero z hz (u z)]
    exact norm_setIntegral_le_of_norm_le_const hDc.measure_lt_top
      fun z hz ↦ hB (z, u z) ⟨hz, mem_univ _⟩

/-- **The integrated curvature of continuation data depends continuously on the map.** If continuous
maps `u i` of the cylinder to a closed manifold converge to `v` at every point, the integrals of the
curvature along `u i` converge to that along `v`. No derivative of the maps enters. -/
theorem tendsto_setIntegral_hamiltonianCurvature (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {u : ι → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    (hu : ∀ i, Continuous (u i)) (hlim : ∀ z, Tendsto (fun i ↦ u i z) l (𝓝 (v z))) :
    Tendsto (fun i ↦ ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature (fun _ _ ↦ 0) H z (u i z)) l
      (𝓝 (∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature (fun _ _ ↦ 0) H z (v z))) := by
  have hcont := hω.continuous_hamiltonianCurvature (Ks := fun _ _ ↦ 0) contMDiff_const
    (hD.contMDiff.of_le (by simp))
  obtain ⟨D, hDsub, hDc, hzero⟩ := hD.exists_isCompact_forall_hamiltonianCurvature_eq_zero
  obtain ⟨B, hB⟩ := (hDc.prod isCompact_univ).exists_bound_of_continuousOn hcont.continuousOn
  have hD' (w : ℝ × ℝ → M) := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
    (MeasurableSet.univ.prod measurableSet_Icc) hDsub fun z hz ↦ hzero z hz (w z)
  simp only [hD']
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
    (.of_forall fun i ↦ (hcont.comp (continuous_id.prodMk (hu i))).aestronglyMeasurable)
    (.of_forall fun i ↦ ae_restrict_of_forall_mem hDc.measurableSet
      fun z hz ↦ hB (z, u i z) ⟨hz, mem_univ _⟩) (integrableOn_const hDc.measure_ne_top)
    (.of_forall fun z ↦ (hcont.tendsto (z, v z)).comp (tendsto_const_nhds.prodMk_nhds (hlim z)))

end IsContinuationData

end Data

/-! ### Continuation cylinders -/

/-- **Continuation cylinders of finite energy.** The map `u : ℝ × ℝ → M` is a continuation cylinder
from the loop `x₀` to the loop `x₁`, for the Hamiltonians `H(s, t)` and the almost complex
structures `J(s, t)`: it is `C¹`, of period one in `t`, solves
`∂ₛu + J(s, t)(u) (∂ₜu - X_{H(s, t)}(u)) = 0`, has finite energy, and its loops converge to `x₀` as
`s → -∞` and to `x₁` as `s → ∞`, locally uniformly. For continuation data such maps are smooth:
`TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.contMDiff`. -/
structure IsFiniteEnergyContinuationCylinder (ω : SmoothTwoForm I M) (H : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (x₀ x₁ : ℝ → M)
    (u : ℝ × ℝ → M) : Prop where
  /-- The map is `C¹`. -/
  contMDiff_one : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u
  /-- The map has period one in `t`. -/
  apply_add_one : ∀ s t, u (s, t + 1) = u (s, t)
  /-- The map solves the Floer equation, `(du - X_H dt)^{0,1} = 0`. -/
  isComplexLinearMap : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) H u z).toLinearMap
  /-- The energy density is integrable over the strip `ℝ × [0, 1)`. -/
  integrableOn : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) H u) (univ ×ˢ Ico 0 1)
  /-- The loops converge to `x₀` as `s → -∞`, locally uniformly in `t`. -/
  tendsto_atBot : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (x₀ t))
  /-- The loops converge to `x₁` as `s → ∞`, locally uniformly in `t`. -/
  tendsto_atTop : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (x₁ t))

variable {ω : SmoothTwoForm I M} {x₀ x₁ : ℝ → M} {u : ℝ × ℝ → M}

namespace IsFiniteEnergyContinuationCylinder

variable {H : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- A continuation cylinder determines the loop from which it starts. -/
theorem left_unique [T2Space M] {y₀ y₁ : ℝ → M}
    (hu : IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u)
    (hu' : IsFiniteEnergyContinuationCylinder ω H J y₀ y₁ u) : x₀ = y₀ :=
  funext fun t ↦ tendsto_nhds_unique (hu.tendsto_atBot t) (hu'.tendsto_atBot t)

/-- A continuation cylinder determines the loop at which it ends. -/
theorem right_unique [T2Space M] {y₀ y₁ : ℝ → M}
    (hu : IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u)
    (hu' : IsFiniteEnergyContinuationCylinder ω H J y₀ y₁ u) : x₁ = y₁ :=
  funext fun t ↦ tendsto_nhds_unique (hu.tendsto_atTop t) (hu'.tendsto_atTop t)

/-- **Reflecting a continuation cylinder.** If `u` is a continuation cylinder of `H` and `J` from
`x₀` to `x₁`, then `(s, t) ↦ u (-s, -t)` is one of `-H(-s, -t)` and `J(-s, -t)` from `x₁` to `x₀`,
both run backwards. -/
theorem comp_neg (hH : ∀ s t, H (s, t + 1) = H (s, t))
    (hu : IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u) :
    IsFiniteEnergyContinuationCylinder ω (fun z x ↦ -H (-z) x) (fun z ↦ J (-z)) (fun t ↦ x₁ (-t))
      (fun t ↦ x₀ (-t)) fun z ↦ u (-z) where
  contMDiff_one := hu.contMDiff_one.comp contDiff_neg.contMDiff
  apply_add_one s := Periodic.comp_neg (f := fun t ↦ u (-s, t)) (hu.apply_add_one (-s))
  isComplexLinearMap z := (ω.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff u z _
    (by simp) fun _ _ ↦ rfl).2 (hu.isComplexLinearMap (-z))
  integrableOn := (ω.integrableOn_floerEnergyDensity_comp_neg_univ_prod_Ico_iff u (by simp)
    (fun _ _ ↦ rfl) hu.apply_add_one (fun _ _ ↦ rfl) hH).2 hu.integrableOn
  tendsto_atBot t := (hu.tendsto_atTop (-t)).comp
    (tendsto_neg_atBot_atTop.prodMap (continuous_neg.tendsto t))
  tendsto_atTop t := (hu.tendsto_atBot (-t)).comp
    (tendsto_neg_atTop_atBot.prodMap (continuous_neg.tendsto t))

/-- The energy density of a continuation cylinder is nonnegative at every point `z` where
`J z (u z)` is tamed by the form. -/
theorem floerEnergyDensity_nonneg (hu : IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u)
    (hω : ω.IsNondegenerate) (z : ℝ × ℝ) (hJt : (hω.symplecticFormAt (u z)).Tames (J z (u z))) :
    0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) H u z :=
  SmoothTwoForm.floerEnergyDensity_nonneg hω hJt (hu.isComplexLinearMap z)

/-- The lower integral of the energy density of a continuation cylinder over `ℝ × [0, 1]` is its
energy, the integral over the strip `ℝ × [0, 1)`. -/
theorem setLIntegral_ofReal_floerEnergyDensity_eq (hω : ω.IsNondegenerate)
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hu : IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u) :
    ∫⁻ z in univ ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) H u z) =
      ENNReal.ofReal (∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) H u z) := by
  have hae : ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] univ ×ˢ Ico 0 1 :=
    Measure.set_prod_ae_eq .rfl Ico_ae_eq_Icc.symm
  rw [setLIntegral_congr hae, ← ofReal_integral_eq_lintegral_ofReal hu.integrableOn
    (.of_forall fun z ↦ hu.floerEnergyDensity_nonneg hω z (hJt z _))]

variable [FiniteDimensional ℝ E] [I.Boundaryless] {hω : ω.IsNondegenerate} {H₀ H₁ : ℝ → M → ℝ}
  {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Continuation cylinders are smooth**, by elliptic regularity. -/
theorem contMDiff (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
    (hu : IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u :=
  contMDiffOn_univ.1 <| hω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_univ
    hD.contDiffOn_almostComplex (fun _ _ _ ↦ contMDiffAt_const) (fun z _ x ↦ hD.contMDiff (z, x))
    hu.contMDiff_one.contMDiffOn fun z _ ↦ hu.isComplexLinearMap z

variable [T2Space M] [CompactSpace M]

/-- The positive end of a continuation cylinder: `x₁` is an orbit of `H₁`, and the derivatives of
`u` converge to those of the stationary cylinder over it. -/
private theorem asymptotics_atTop (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
    (hu : IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u) :
    x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 ∧
      ∀ (t : ℝ) (w : ℝ × ℝ), Tendsto (fun z ↦ (⟨u z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z w⟩ :
        TangentBundle I M)) (atTop ×ˢ 𝓝 t)
          (𝓝 ⟨x₁ t, w.2 • ω.hamiltonianVectorField (H₁ t) (x₁ t)⟩) := by
  obtain ⟨r, -, -, hr⟩ := hD.exists_forall_eq
  have hH₁p := hD.periodic_right
  have hJ₁p := hD.periodic_almostComplex_right
  have hH₃ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁) :=
    hD.contMDiff_right.of_le (by norm_num)
  have hJ₂ (α : M) := (hD.contDiffOn_almostComplex_right α).of_le (m := 2) (by norm_num)
  have hu' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u (Ioi r ×ˢ univ) := (hu.contMDiff hD).contMDiffOn
  have hx (t : ℝ) : Tendsto (fun s ↦ u (s, t)) atTop (𝓝 (x₁ t)) :=
    (hu.tendsto_atTop t).comp (tendsto_id.prodMk tendsto_const_nhds)
  -- For `s ≥ r` the cylinder solves the Floer equation of the right end.
  have hfl (z : ℝ × ℝ) (hz : r ≤ z.1) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₁ z.2 (u z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) u z).toLinearMap := by
    have h := hu.isComplexLinearMap z
    rwa [ω.perturbedMFDeriv_congr_perturbation (Kt' := fun w ↦ H₁ w.2) u rfl (hr z hz).1,
      (hr z hz).2] at h
  have hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) u)
      (Ici r ×ˢ Ico 0 1) :=
    (hu.integrableOn.mono_set (prod_mono_left (subset_univ _))).congr_fun
      (fun z hz ↦ ω.floerEnergyDensity_congr_perturbation u rfl (hr z hz.1).1)
      (measurableSet_Ici.prod measurableSet_Ico)
  exact ⟨hω.mem_periodicSolutions_of_floer_of_tendsto_atTop hH₃ hH₁p hJ₂ hD.tames_right hJ₁p hu'
      hu.apply_add_one hfl hint hx,
    hω.tendsto_tangentBundle_mfderiv_atTop_of_floer hH₃ hH₁p hJ₂ hD.tames_right hJ₁p hu'
      hu.apply_add_one hfl hint hx⟩

/-- A continuation cylinder ends at a one-periodic orbit of `H₁`. -/
theorem right_mem_periodicSolutions (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
    (hu : IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u) :
    x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 :=
  (hu.asymptotics_atTop hD).1

/-- A continuation cylinder starts at a one-periodic orbit of `H₀`. -/
theorem left_mem_periodicSolutions (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
    (hu : IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u) :
    x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1 := by
  simpa only [neg_neg] using (ω.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff H₀).2
    ((hu.comp_neg hD.apply_add_one).asymptotics_atTop hD.comp_neg).1

/-- **Continuation cylinders converge to their orbits in `C¹` as `s → ∞`**: the derivatives of `u`
converge in the tangent bundle to those of the stationary cylinder over `x₁`, jointly as `s → ∞` and
in `t`. -/
theorem tendsto_tangentBundle_mfderiv_atTop (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
    (hu : IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u) (t : ℝ) (w : ℝ × ℝ) :
    Tendsto (fun z ↦ (⟨u z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z w⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 t) (𝓝 ⟨x₁ t, w.2 • ω.hamiltonianVectorField (H₁ t) (x₁ t)⟩) :=
  (hu.asymptotics_atTop hD).2 t w

/-- **Continuation cylinders converge to their orbits in `C¹` as `s → -∞`**: the derivatives of `u`
converge in the tangent bundle to those of the stationary cylinder over `x₀`, jointly as `s → -∞`
and in `t`. -/
theorem tendsto_tangentBundle_mfderiv_atBot (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
    (hu : IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u) (t : ℝ) (w : ℝ × ℝ) :
    Tendsto (fun z ↦ (⟨u z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z w⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝 t) (𝓝 ⟨x₀ t, w.2 • ω.hamiltonianVectorField (H₀ t) (x₀ t)⟩) :=
  tendsto_tangentBundle_mfderiv_atBot_of_comp_neg
    ((hu.comp_neg hD.apply_add_one).asymptotics_atTop hD.comp_neg).2 t w

/-- The velocity `∂ₛu` of a continuation cylinder converges to `0` as `s → ∞`. -/
theorem tendsto_curveVelocity_fst_atTop (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
    (hu : IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u) (t : ℝ) :
    Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun s ↦ u (s, z.2)) z.1⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 t) (𝓝 ⟨x₁ t, 0⟩) := by
  have h := hu.tendsto_tangentBundle_mfderiv_atTop hD t (1, 0)
  rw [zero_smul] at h
  exact h.congr fun z ↦ by
    rw [Manifold.curveVelocity_eq_mfderiv_fst (f := fun s t ↦ u (s, t))
      (hu.contMDiff_one.mdifferentiable one_ne_zero _)]

/-- The velocity `∂ₛu` of a continuation cylinder converges to `0` as `s → -∞`. -/
theorem tendsto_curveVelocity_fst_atBot (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
    (hu : IsFiniteEnergyContinuationCylinder ω H J x₀ x₁ u) (t : ℝ) :
    Tendsto (fun z : ℝ × ℝ ↦
      (⟨u z, Manifold.curveVelocity I (fun s ↦ u (s, z.2)) z.1⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝 t) (𝓝 ⟨x₀ t, 0⟩) := by
  have h := hu.tendsto_tangentBundle_mfderiv_atBot hD t (1, 0)
  rw [zero_smul] at h
  exact h.congr fun z ↦ by
    rw [Manifold.curveVelocity_eq_mfderiv_fst (f := fun s t ↦ u (s, t))
      (hu.contMDiff_one.mdifferentiable one_ne_zero _)]

end IsFiniteEnergyContinuationCylinder

end TauCeti.SmoothTwoForm
