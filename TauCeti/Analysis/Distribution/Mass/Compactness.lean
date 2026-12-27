/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Normal
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Weak compactness under a mass bound

Real linear functionals on vector-valued test functions with a common finite mass
bound form a compact set for convergence on each test. The topology here is the
product topology on evaluation functions, not the compact-convergence topology on
continuous linear maps. Taking alternating forms as coefficients gives weak
compactness of mass-bounded real currents in a Euclidean open set.

The proof uses Hahn–Banach to extend each functional to bounded continuous
functions with the same bound, then takes the continuous image of a weak-star
compact dual ball. Extensions are not canonical and no extension is chosen as
part of the current's data. Closed support constraints and a uniform boundary mass
bound give closed subsets of this compact set. In particular, a family of closed currents of
bounded mass has weak cluster points, and they are closed currents of the same mass bound
(`Distribution.exists_mapClusterPt_of_mass_le_of_comp_extDerivCLM_eq_zero`). No support
confinement is needed for test-evaluation compactness: mass may escape to infinity in a weak
limit. Neither sequential compactness nor preservation of integer multiplicities is asserted here.

Along an ultrafilter, currents with a common mass bound converge
(`Distribution.exists_tendsto_ultrafilter_of_mass_le`). Hence decompositions `Pᵢ = Rᵢ + ∂Sᵢ` with
bounded masses pass to a normal weak limit of the `Pᵢ`, with bounds for the masses and the supports
(`Distribution.IsNormal.exists_eq_add_comp_extDerivCLM_of_tendsto`, and
`Distribution.IsNormal.exists_eq_comp_extDerivCLM_of_tendsto` for decompositions `Pᵢ = ∂Sᵢ`).

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (mass and weak convergence).
* The formal compactness input is Mathlib's `WeakDual.isCompact_closedBall`;
  extension uses `exists_extension_norm_eq`.
-/

public section

open Set TopologicalSpace ContinuousLinearMap
open scoped Distributions Topology NNReal ENNReal BoundedContinuousFunction

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- A finite mass bound is equivalent to the existence of a bounded linear extension
to bounded continuous functions with that operator-norm bound. Only linearity of
the original functional is required; the extension need not be unique. -/
theorem mass_le_iff_exists_extension {𝓕 : Type*} [FunLike 𝓕 𝓓^{n}(Ω, F) ℝ]
    [LinearMapClass 𝓕 ℝ 𝓓^{n}(Ω, F) ℝ] (T : 𝓕) (C : ℝ≥0) :
    mass T ≤ C ↔ ∃ L : StrongDual ℝ (E →ᵇ F),
      ‖L‖ ≤ C ∧ ∀ φ : 𝓓^{n}(Ω, F), L φ.toBoundedContinuousFunction = T φ := by
  constructor
  · intro hT
    let j : 𝓓^{n}(Ω, F) →ₗ[ℝ] (E →ᵇ F) :=
      (TestFunction.toBoundedContinuousFunctionCLM ℝ).toLinearMap
    have hbound (φ : 𝓓^{n}(Ω, F)) : ‖T φ‖ ≤ C * ‖j φ‖ :=
      norm_apply_le_of_mass_le T hT φ
    let f' := (LinearMap.ofClass T).compLeftInverse j
    obtain ⟨L, hL, hnorm⟩ := exists_extension_norm_eq (LinearMap.range j) f'
    refine ⟨L, hnorm.trans_le (LinearMap.opNorm_compLeftInverse_le C.val_nonneg hbound),
      fun φ => ?_⟩
    calc L φ.toBoundedContinuousFunction = L (j φ) :=
           congrArg L (TestFunction.toBoundedContinuousFunctionCLM_apply ℝ φ).symm
         _ = f' ⟨j φ, LinearMap.mem_range_self j φ⟩ :=
           hL ⟨j φ, LinearMap.mem_range_self j φ⟩
         _ = T φ :=
           LinearMap.compLeftInverse_apply_of_bdd _ _ ⟨C, hbound⟩ φ (j φ) rfl
  · rintro ⟨L, hL, heq⟩
    refine mass_le_iff.2 fun φ hφ => ?_
    rw [← heq φ]
    have hb : ‖φ.toBoundedContinuousFunction‖ ≤ 1 := (BoundedContinuousFunction.norm_le (by
        norm_num)).2 hφ
    have h := (L.le_opNorm φ.toBoundedContinuousFunction).trans
      ((mul_le_mul_of_nonneg_left hb (norm_nonneg L)).trans (by simpa using hL))
    simpa only [ofReal_norm, ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal h

/-- The evaluation functions of real continuous linear functionals with mass at most
`C` form a compact subset of the product of copies of `ℝ` indexed by test functions.
No support confinement is needed for this weak (test-evaluation) compactness. -/
theorem isCompact_image_coe_mass_le (C : ℝ≥0) :
    IsCompact ((fun T : 𝓓^{n}(Ω, F) →L[ℝ] ℝ => (T : 𝓓^{n}(Ω, F) → ℝ)) ''
      {T | mass T ≤ C}) := by
  let r : WeakDual ℝ (E →ᵇ F) → (𝓓^{n}(Ω, F) → ℝ) :=
    fun L φ => L φ.toBoundedContinuousFunction
  have hr : Continuous r := continuous_pi fun φ =>
    WeakDual.continuous_eval continuous_id φ.toBoundedContinuousFunction
  convert (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (E →ᵇ F)) C).image hr using 1
  ext t
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨L, hL, heq⟩ := (mass_le_iff_exists_extension T C).1 hT
    exact ⟨StrongDual.toWeakDual L, by simpa using hL, funext heq⟩
  · rintro ⟨L, hL, rfl⟩
    -- Both equalities below are pointwise restriction: CLM composition evaluates by
    -- composition, the test inclusion preserves values, and toStrongDual only changes topology.
    refine ⟨L.toStrongDual ∘L TestFunction.toBoundedContinuousFunctionCLM ℝ, ?_, rfl⟩
    exact (mass_le_iff_exists_extension _ C).2 ⟨L.toStrongDual, by simpa using hL, fun _ => rfl⟩

/-- **Weak limits along an ultrafilter under a mass bound.** Real continuous linear functionals
which eventually have mass at most a finite `C` converge on each test along an ultrafilter. By
`Distribution.mass_le_liminf` the mass of the limit is at most the lower limit of the masses. -/
theorem exists_tendsto_ultrafilter_of_mass_le {ι : Type*} (l : Ultrafilter ι)
    {S : ι → 𝓓^{n}(Ω, F) →L[ℝ] ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤) (hS : ∀ᶠ i in l, mass (S i) ≤ C) :
    ∃ S' : 𝓓^{n}(Ω, F) →L[ℝ] ℝ, ∀ φ, Filter.Tendsto (fun i ↦ S i φ) l (𝓝 (S' φ)) := by
  lift C to ℝ≥0 using hC
  obtain ⟨-, ⟨S', -, rfl⟩, hS'⟩ :=
    (isCompact_image_coe_mass_le (Ω := Ω) (n := n) (F := F) C).ultrafilter_le_nhds'
      (l.map fun i ↦ ⇑(S i)) (hS.mono fun i hi ↦ ⟨S i, hi, rfl⟩)
  exact ⟨S', tendsto_pi_nhds.1 hS'⟩

/-- The evaluation functions of real continuous linear functionals with mass at most
`C` and distributional support in a closed set `K` form a compact set in the product
topology. The closed set `K` need not be compact. -/
theorem isCompact_image_coe_mass_le_dsupport_subset (C : ℝ≥0) {K : Set E}
    (hK : IsClosed K) :
    IsCompact ((fun T : 𝓓^{n}(Ω, F) →L[ℝ] ℝ => (T : 𝓓^{n}(Ω, F) → ℝ)) ''
      {T | mass T ≤ C ∧ dsupport T ⊆ K}) := by
  have hclosed : IsClosed {t : 𝓓^{n}(Ω, F) → ℝ | IsVanishingOn t Kᶜ} := by
    simp only [IsVanishingOn, ofPred_forall]
    exact isClosed_iInter fun φ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply φ) continuous_const
  convert (isCompact_image_coe_mass_le (Ω := Ω) (n := n) (F := F) C).inter_right hclosed using 1
  ext t
  constructor
  · rintro ⟨T, ⟨hT, hTK⟩, rfl⟩
    exact ⟨⟨T, hT, rfl⟩, (isVanishingOn_compl_dsupport T).mono (compl_subset_compl.2 hTK)⟩
  · rintro ⟨⟨T, hT, rfl⟩, hTK⟩
    have hs : dsupport T ⊆ K := by
      simpa using (hTK.disjoint_dsupport hK.isOpen_compl).subset_compl_left
    exact ⟨T, ⟨hT, hs⟩, rfl⟩

/-- Real currents with uniformly bounded mass and boundary mass and a common closed
support constraint form a weakly compact set of evaluation functions. This does
not assert integral rectifiability of a limit. In degree zero use
`isCompact_image_coe_mass_le_dsupport_subset`, since the boundary is zero. -/
theorem isCompact_image_coe_mass_le_comp_extDerivCLM_le_dsupport_subset
    (k : ℕ) (C C' : ℝ≥0) {K : Set E} (hK : IsClosed K) :
    IsCompact ((fun T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ =>
      (T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) → ℝ)) ''
      {T | mass T ≤ C ∧ mass (T ∘L TestFunction.extDerivCLM) ≤ C' ∧ dsupport T ⊆ K}) := by
  have hd : Continuous (fun t : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) → ℝ =>
      t ∘ TestFunction.extDerivCLM (k := k)) :=
    continuous_pi fun φ => continuous_apply (TestFunction.extDerivCLM φ)
  have hclosed : IsClosed ((fun t : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) → ℝ =>
      t ∘ TestFunction.extDerivCLM (k := k)) ⁻¹' {t | mass t ≤ C'}) :=
    (lowerSemicontinuous_mass.isClosed_preimage (C' : ℝ≥0∞)).preimage hd
  have hcompact := (isCompact_image_coe_mass_le_dsupport_subset
    (Ω := Ω) (n := ⊤) (F := E [⋀^Fin (k + 1)]→L[ℝ] F) C hK).inter_right hclosed
  rw [← Set.image_inter_preimage] at hcompact
  simpa only [preimage_ofPred_eq, inter_ofPred_eq_sep, mem_ofPred_eq, coe_comp,
    ← and_assoc, and_right_comm] using hcompact

/-- **Weak compactness of mass-bounded closed currents.** The evaluation functions of the real
`(k + 1)`-currents of mass at most `C` that vanish on exact test forms form a compact set in the
product topology. -/
theorem isCompact_image_coe_mass_le_comp_extDerivCLM_eq_zero (k : ℕ) (C : ℝ≥0) :
    IsCompact ((fun T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ =>
      (T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) → ℝ)) ''
      {T | mass T ≤ C ∧ T ∘L TestFunction.extDerivCLM = 0}) := by
  convert isCompact_image_coe_mass_le_comp_extDerivCLM_le_dsupport_subset (Ω := Ω) (F := F) k C 0
    isClosed_univ using 2
  ext T
  -- A current has boundary mass zero exactly when it vanishes on exact test forms.
  simp only [mem_ofPred_eq, ENNReal.coe_zero, nonpos_iff_eq_zero, mass_eq_zero_iff,
    subset_univ, and_true, ContinuousLinearMap.ext_iff, funext_iff, zero_apply, Pi.zero_apply]

/-- **Closed weak limits of mass-bounded closed currents.** A weak cluster point, for convergence
on each test form, of real `(k + 1)`-currents that are eventually closed and of mass at most `C` is
a closed current of mass at most `C`. -/
theorem exists_mass_le_comp_extDerivCLM_eq_zero_of_mapClusterPt {k : ℕ} {ι : Type*}
    {f : Filter ι} {T : ι → 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} {C : ℝ≥0}
    (hT : ∀ᶠ i in f, mass (T i) ≤ C)
    (hdT : ∀ᶠ i in f, T i ∘L TestFunction.extDerivCLM = 0)
    {S : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) → ℝ} (hS : MapClusterPt S f fun i ↦ ⇑(T i)) :
    ∃ T₀ : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ, ⇑T₀ = S ∧ mass T₀ ≤ C ∧
      T₀ ∘L TestFunction.extDerivCLM = 0 := by
  obtain ⟨T₀, ⟨hT₀, hdT₀⟩, rfl⟩ :=
    (isCompact_image_coe_mass_le_comp_extDerivCLM_eq_zero k C).isClosed.mem_of_mapClusterPt hS
      (hT.and hdT |>.mono fun i hi ↦ ⟨T i, hi, rfl⟩)
  exact ⟨T₀, rfl, hT₀, hdT₀⟩

/-- **Weak limits of mass-bounded closed currents.** A family of real `(k + 1)`-currents that are
eventually closed and of mass at most `C`, along a nontrivial filter, has a weak cluster point, for
convergence on each test form, which is a closed current of mass at most `C`. -/
theorem exists_mapClusterPt_of_mass_le_of_comp_extDerivCLM_eq_zero {k : ℕ} {ι : Type*}
    {f : Filter ι} [f.NeBot] {T : ι → 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} {C : ℝ≥0}
    (hT : ∀ᶠ i in f, mass (T i) ≤ C) (hdT : ∀ᶠ i in f, T i ∘L TestFunction.extDerivCLM = 0) :
    ∃ T₀ : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ, mass T₀ ≤ C ∧
      T₀ ∘L TestFunction.extDerivCLM = 0 ∧ MapClusterPt (⇑T₀) f fun i ↦ ⇑(T i) := by
  obtain ⟨_, ⟨T₀, ⟨hT₀, hdT₀⟩, rfl⟩, h⟩ :=
    (isCompact_image_coe_mass_le_comp_extDerivCLM_eq_zero k C).exists_mapClusterPt (f := f)
      (Filter.tendsto_principal.2 (hT.and hdT |>.mono fun i hi ↦ ⟨T i, hi, rfl⟩))
  exact ⟨T₀, hT₀, hdT₀, h⟩

/-- A weak limit along an ultrafilter finer than `l`, for functionals whose masses have a finite
upper limit along `l`, with the bounds for its mass and its support. -/
private theorem exists_tendsto_ultrafilter_dsupport_subset {ι : Type*} {l : Filter ι}
    (u : Ultrafilter ι) (hu : (u : Filter ι) ≤ l) {S : ι → 𝓓^{n}(Ω, F) →L[ℝ] ℝ}
    (hS : Filter.limsup (fun i ↦ mass (S i)) l ≠ ⊤) {Z : Set E} (hZ : IsClosed Z)
    (hSZ : ∀ δ > 0, ∀ᶠ i in l, dsupport (S i) ⊆ Metric.thickening δ Z) :
    ∃ S' : 𝓓^{n}(Ω, F) →L[ℝ] ℝ, (∀ φ, Filter.Tendsto (fun i ↦ S i φ) u (𝓝 (S' φ))) ∧
      dsupport S' ⊆ Z ∧ mass S' ≤ Filter.limsup (fun i ↦ mass (S i)) l := by
  obtain ⟨C, hC, hCtop⟩ := exists_between hS.lt_top
  obtain ⟨S', hS'⟩ := exists_tendsto_ultrafilter_of_mass_le u hCtop.ne
    (hu ((Filter.eventually_lt_of_limsup_lt hC).mono fun _ h ↦ h.le))
  exact ⟨S', hS', dsupport_subset_of_tendsto hS' hZ fun δ hδ ↦ hu (hSZ δ hδ),
    (mass_le_liminf (fs := fun i ↦ ⇑(S i)) hS').trans
      (le_trans Filter.liminf_le_limsup (Filter.limsup_le_limsup_of_le hu))⟩

/-- **Decompositions `P = R + ∂S` pass to weak limits**: let `Pᵢ → P'` on each test form, with `P'`
normal, and let `Pᵢ = Rᵢ + ∂Sᵢ` eventually. If the masses of the `Rᵢ` and of the `Sᵢ` have finite
upper limits, and their supports eventually lie in every thickening of a closed set `Z`, then
`P' = R' + ∂S'` for normal currents `R'` and `S'` supported in `Z`, with masses at most these upper
limits. -/
theorem IsNormal.exists_eq_add_comp_extDerivCLM_of_tendsto {k : ℕ} {ι : Type*} {l : Filter ι}
    [l.NeBot] {P : ι → 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} {P' : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ}
    (hP' : IsNormal P') (hP : ∀ ω, Filter.Tendsto (fun i ↦ P i ω) l (𝓝 (P' ω)))
    {R : ι → 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} {S : ι → 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (heq : ∀ᶠ i in l, P i = R i + S i ∘L TestFunction.extDerivCLM)
    (hR : Filter.limsup (fun i ↦ mass (R i)) l ≠ ⊤)
    (hS : Filter.limsup (fun i ↦ mass (S i)) l ≠ ⊤) {Z : Set E} (hZ : IsClosed Z)
    (hRZ : ∀ δ > 0, ∀ᶠ i in l, dsupport (R i) ⊆ Metric.thickening δ Z)
    (hSZ : ∀ δ > 0, ∀ᶠ i in l, dsupport (S i) ⊆ Metric.thickening δ Z) :
    ∃ (R' : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) (S' : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ),
      IsNormal R' ∧ IsNormal S' ∧ dsupport R' ⊆ Z ∧ dsupport S' ⊆ Z ∧
        P' = R' + S' ∘L TestFunction.extDerivCLM ∧
        mass R' ≤ Filter.limsup (fun i ↦ mass (R i)) l ∧
        mass S' ≤ Filter.limsup (fun i ↦ mass (S i)) l := by
  have hu : (Ultrafilter.of l : Filter ι) ≤ l := Ultrafilter.of_le l
  obtain ⟨R', hR', hR'Z, hmR⟩ := exists_tendsto_ultrafilter_dsupport_subset _ hu hR hZ hRZ
  obtain ⟨S', hS', hS'Z, hmS⟩ := exists_tendsto_ultrafilter_dsupport_subset _ hu hS hZ hSZ
  have heq' : P' = R' + S' ∘L TestFunction.extDerivCLM := by
    ext ω
    refine tendsto_nhds_unique ((hP ω).mono_left hu)
      (((hR' ω).add (hS' (TestFunction.extDerivCLM ω))).congr'
        ((heq.filter_mono hu).mono fun i hi ↦ ?_))
    simp [hi]
  obtain ⟨hRn, hSn⟩ := hP'.isNormal_and_isNormal_of_eq_add_comp_extDerivCLM
    (ne_top_of_le_ne_top hR hmR) (ne_top_of_le_ne_top hS hmS) heq'
  exact ⟨R', S', hRn, hSn, hR'Z, hS'Z, heq', hmR, hmS⟩

/-- **Fillings pass to weak limits**: let `Pᵢ → P'` on each test form, with `P'` normal, and let
`Pᵢ = ∂Sᵢ` eventually. If the masses of the `Sᵢ` have a finite upper limit, and their supports
eventually lie in every thickening of a closed set `Z`, then `P' = ∂S'` for a normal current `S'`
supported in `Z`, with mass at most this upper limit. -/
theorem IsNormal.exists_eq_comp_extDerivCLM_of_tendsto {k : ℕ} {ι : Type*} {l : Filter ι}
    [l.NeBot] {P : ι → 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} {P' : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ}
    (hP' : IsNormal P') (hP : ∀ ω, Filter.Tendsto (fun i ↦ P i ω) l (𝓝 (P' ω)))
    {S : ι → 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (heq : ∀ᶠ i in l, P i = S i ∘L TestFunction.extDerivCLM)
    (hS : Filter.limsup (fun i ↦ mass (S i)) l ≠ ⊤) {Z : Set E} (hZ : IsClosed Z)
    (hSZ : ∀ δ > 0, ∀ᶠ i in l, dsupport (S i) ⊆ Metric.thickening δ Z) :
    ∃ S' : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ, IsNormal S' ∧ dsupport S' ⊆ Z ∧
      P' = S' ∘L TestFunction.extDerivCLM ∧ mass S' ≤ Filter.limsup (fun i ↦ mass (S i)) l := by
  obtain ⟨R', S', -, hSn, -, hS'Z, heq', hmR, hmS⟩ :=
    hP'.exists_eq_add_comp_extDerivCLM_of_tendsto hP (R := fun _ ↦ 0)
      (heq.mono fun i hi ↦ by rw [hi, zero_add]) (by simp) hS hZ (by simp) hSZ
  have hR' : R' = 0 := DFunLike.coe_injective ((mass_eq_zero_iff R').1 (by simpa using hmR))
  exact ⟨S', hSn, hS'Z, by rw [heq', hR', zero_add], hmS⟩

end Distribution
