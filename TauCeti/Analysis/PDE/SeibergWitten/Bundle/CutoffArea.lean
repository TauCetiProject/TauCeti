/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Pairing
public import TauCeti.Geometry.Manifold.DeRham.Integration.FiberFlux
import TauCeti.Analysis.Calculus.ContDiff.Cutoff

/-!
# Pairings of the cutoff current with closed forms

Let `(V, J, ∇)` be a Hermitian line over an oriented manifold `M` without boundary, with real
curvature form `f` (`CovariantDerivative.lineCurvatureForm`), so that `i F_∇ = -f`, and let

`Θ = i F_∇ + d(χ(|α|²) τ) = d(χ(|α|²) τ) - f`

be the cutoff current of a smooth section `α` (`CovariantDerivative.cutoffCurrent`). This file
shows that the pairing `∫_M Θ ∧ ζ` with a compactly supported closed form `ζ` is determined by
the line: it equals `-∫_M f' ∧ ζ` for the curvature form `f'` of any unitary connection `∇'` on
`(V, J)`, and so does not depend on the section `α`, the cutoff `χ` or the connection `∇`.

* **Connection independence.** Two unitary connections differ by `θ ⊗ J` for a smooth one-form
  `θ` (`CovariantDerivative.lineDifferenceForm`), and their curvature forms differ by the exact
  form `dθ` (`CovariantDerivative.IsHermitianLine.lineCurvatureForm_eq_add_mextDeriv`). The wedge
  of an exact form with a compactly supported closed form integrates to zero on a manifold without
  boundary (`TauCeti.integralTopForm_wedge_eq_zero_of_mem_exactForms`), so
  `∫_M f' ∧ ζ = ∫_M f ∧ ζ`
  (`CovariantDerivative.IsHermitianLine.integralTopForm_lineCurvatureForm_wedge_eq`, in
  `Curvature/HermitianLine/Pairing.lean`).
* **The cutoff current.** `Θ + f = d(χ(|α|²) τ)` is exact, so `∫_M Θ ∧ ζ = -∫_M f ∧ ζ`
  (`CovariantDerivative.IsHermitianLine.integralTopForm_cutoffCurrent_wedge_eq_neg`), and the
  pairing is the same for any two sections, cutoffs and unitary connections
  (`CovariantDerivative.IsHermitianLine.integralTopForm_cutoffCurrent_wedge_eq`).

In Taubes's passage from solutions of the Seiberg–Witten equations on a closed symplectic
four-manifold `(X, ω)` to pseudoholomorphic curves, `V` is the twisting line `E`, the connection
and the section `α` vary with the parameter `r` and the solution, and `ζ = ω`. The pairing
`∫_X Θ ∧ ω`, the area of the cutoff current, is then the same for every `r` and every solution:
it is `-∫_X f₀ ∧ ω` for any fixed unitary connection with curvature form `f₀`, which by the
Chern–Weil formula, not used here, is `2π ⟨c₁(E) ∪ [ω], [X]⟩`. This is what turns the bound of
the mass of the cutoff current by its area plus a small cone defect into an `r`-independent mass
bound.

**On a tube.** Near a pseudoholomorphic curve `S` the same pairing is read on `S × ℂ`, through a
smooth map `Φ : S × ℂ → M` such as a tubular chart followed by a normal dilation; the current
there is `Φ^*Θ`. If `χ = 1` above `c` and the preimage `Φ⁻¹{|α|² ≤ c}` is compact, then `Φ^*Θ`
is a compactly supported closed two-form, since `Θ` is closed and supported in `{|α|² ≤ c}`
(`CovariantDerivative.IsHermitianLine.mpullback_cutoffCurrent_mem_compactlySupportedClosedForms`,
a case of `TauCeti.SmoothForm.mpullback_mem_compactlySupportedClosedForms`). Its flux through
`{x} × ℂ`, the integral of `Θ` over the normal disc `w ↦ Φ (x, w)`, does not depend on `x`
(`CovariantDerivative.IsHermitianLine.integral_mpullback_cutoffCurrent_eq`, a case of
`TauCeti.SmoothForm.IsClosed.integral_mpullback_eq`), and
for the taming form `Ω = K π^*β + dη` of a compactly supported two-form `β` on an oriented surface
`S`, `∫_{S × ℂ} Φ^*Θ ∧ Ω = K m ∫_S β` with `m` that flux
(`IsHermitianLine.integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ`, a case of
`TauCeti.SmoothForm.IsClosed.integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ`).
With `∫_S β = area(S)` this is the identity `T(Ω) = K m area(S)` through which, together with the
cone defect, the taming form controls the mass of the dilated current.

## Main results

* `CovariantDerivative.IsHermitianLine.integralTopForm_cutoffCurrent_wedge_eq_neg`:
  `∫_M Θ ∧ ζ = -∫_M f' ∧ ζ` for the curvature form `f'` of any unitary connection.
* `CovariantDerivative.IsHermitianLine.integralTopForm_cutoffCurrent_wedge_eq`: the pairing of the
  cutoff current does not depend on the section, the cutoff or the unitary connection.
* `CovariantDerivative.IsHermitianLine.mpullback_cutoffCurrent_mem_compactlySupportedClosedForms`:
  the cutoff current pulled back along a map `Φ` with compact preimage `Φ⁻¹{|α|² ≤ c}` is
  compactly supported and closed.
* `CovariantDerivative.IsHermitianLine.integral_mpullback_cutoffCurrent_eq`: the flux of the cutoff
  current through the normal discs of a tube is constant.
* `IsHermitianLine.integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ` (in the
  namespace `CovariantDerivative`): the taming pairing `∫_{S × ℂ} Φ^*Θ ∧ (K π^*β + dη) = K m ∫_S β`.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5.
-/

public section

noncomputable section

open Bundle Filter TauCeti
open scoped ContDiff Manifold Topology

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov cov' : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  [ContMDiffCovariantDerivative cov' ∞] {J : Π x : M, V x →L[ℝ] V x} {l : ℕ}

/-- **The pairing of the cutoff current with a compactly supported closed form.** On an oriented
manifold without boundary, the cutoff current `Θ = d(χ(|α|²) τ) - f` of a smooth section `α` of a
Hermitian line, for a smooth cutoff `χ` vanishing near `0`, satisfies `∫_M Θ ∧ ζ = -∫_M f' ∧ ζ`
for every compactly supported closed form `ζ`, where `f'` is the curvature form of any unitary
connection on the line, in particular of the connection defining `Θ`. -/
theorem integralTopForm_cutoffCurrent_wedge_eq_neg (hL : cov.IsHermitianLine J)
    (hL' : cov'.IsHermitianLine J) {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (o : Manifold.Orientation I M (Fin (2 + l)))
    {ζ : SmoothForm I M ℝ l} (hζ : ζ ∈ compactlySupportedClosedForms I M l) :
    integralTopForm o ((cov.cutoffCurrent J χ α).wedge ζ.val) =
      -integralTopForm o ((cov'.lineCurvatureForm J).wedge ζ.val) := by
  rw [hL.integralTopForm_lineCurvatureForm_wedge_eq hL' o hζ]
  let Θ : SmoothForm I M ℝ 2 :=
    ⟨_, (hL.isSmoothForm_cutoffCurrent hα hχ hχ₀).mem_smoothBundleForms⟩
  let f : SmoothForm I M ℝ 2 := ⟨_, hL.isSmoothForm_lineCurvatureForm.mem_smoothBundleForms⟩
  let τ : SmoothForm I M ℝ 1 :=
    ⟨_, (isSmoothForm_cutoffPhaseForm (cov := cov) hL.contMDiff hα hχ hχ₀).mem_smoothBundleForms⟩
  -- `Θ - (0 - f) = Θ + f = d(χ(|α|²) τ)` is exact.
  have hexact : Θ - (0 - f) ∈ exactForms I M 2 := by
    rw [exactForms_succ]
    refine ⟨τ, Subtype.ext ?_⟩
    simp only [Θ, f, τ, mextDerivₗ_apply, zero_sub, sub_neg_eq_add, Submodule.coe_add]
    funext x
    rw [Pi.add_apply, CovariantDerivative.cutoffCurrent_apply, sub_add_cancel]
  rw [integralTopForm_wedge_eq_of_sub_mem_exactForms o hexact hζ,
    integralTopForm_wedge_sub_left o 0 f ((mem_compactlySupportedClosedForms I).1 hζ).1]
  simp [f]

/-- **The pairing of the cutoff current is topological**: on an oriented manifold without
boundary, the cutoff currents of two smooth sections of a Hermitian line, for two unitary
connections and two smooth cutoffs vanishing near `0`, have the same pairing with every compactly
supported closed form. -/
theorem integralTopForm_cutoffCurrent_wedge_eq (hL : cov.IsHermitianLine J)
    (hL' : cov'.IsHermitianLine J) {α α' : Π x : M, V x} (hα : CMDiff ∞ (T% α))
    (hα' : CMDiff ∞ (T% α')) {χ χ' : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hχ' : ContDiff ℝ ∞ χ') (hχ₀' : χ' =ᶠ[𝓝 0] 0) (o : Manifold.Orientation I M (Fin (2 + l)))
    {ζ : SmoothForm I M ℝ l} (hζ : ζ ∈ compactlySupportedClosedForms I M l) :
    integralTopForm o ((cov'.cutoffCurrent J χ' α').wedge ζ.val) =
      integralTopForm o ((cov.cutoffCurrent J χ α).wedge ζ.val) := by
  rw [hL'.integralTopForm_cutoffCurrent_wedge_eq_neg hL hα' hχ' hχ₀' o hζ,
    hL.integralTopForm_cutoffCurrent_wedge_eq_neg hL hα hχ hχ₀ o hζ]

end CovariantDerivative.IsHermitianLine

/-! ### The cutoff current on a tube -/

namespace CovariantDerivative.IsHermitianLine

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : M, V x →L[ℝ] V x}
  {α : Π x : M, V x} {χ : ℝ → ℝ} {c : ℝ} {Θ : SmoothForm I M ℝ 2}

/-- **Support of the cutoff current, for a cutoff vanishing near `0`.** If `χ` vanishes near `0`
and `χ = 1` on `(c, ∞)`, the cutoff current is supported in `{|α|² ≤ c}`. This is
`CovariantDerivative.IsHermitianLine.tsupport_cutoffCurrent_subset`, since such a cutoff forces
`c ≥ 0` (`TauCeti.nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one`). -/
theorem tsupport_cutoffCurrent_subset_of_eventuallyEq_zero (hL : cov.IsHermitianLine J)
    (hα : CMDiff ∞ (T% α)) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : Set.EqOn χ 1 (Set.Ioi c)) :
    tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) (cov.cutoffCurrent J χ α) ⊆ {x | ‖α x‖ ^ 2 ≤ c} :=
  hL.tsupport_cutoffCurrent_subset hα
    (TauCeti.nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχ₁) hχ₁

/-- If `χ` vanishes near `0` and `χ = 1` on `(c, ∞)`, and `Φ : N → M` is a continuous map such
that the preimage `Φ⁻¹{|α|² ≤ c}` is compact, then the preimage under `Φ` of the support of the
cutoff current is compact. -/
theorem isCompact_preimage_tsupport_cutoffCurrent {N : Type*} [TopologicalSpace N]
    (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α)) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hχ₁ : Set.EqOn χ 1 (Set.Ioi c)) {Φ : N → M} (hΦ : Continuous Φ)
    (hK : IsCompact (Φ ⁻¹' {x | ‖α x‖ ^ 2 ≤ c})) :
    IsCompact (Φ ⁻¹' tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) (cov.cutoffCurrent J χ α)) :=
  hK.of_isClosed_subset ((isClosed_tsupport _).preimage hΦ)
    (Set.preimage_mono (hL.tsupport_cutoffCurrent_subset_of_eventuallyEq_zero hα hχ₀ hχ₁))

/-- **The pulled-back cutoff current is compactly supported and closed.** Let `Θ` be the cutoff
current of a smooth section `α` of a Hermitian line over `M`, for a smooth cutoff `χ` vanishing
near `0` and equal to `1` above `c`. If `Φ : N → M` is a smooth map such that the preimage
`Φ⁻¹{|α|² ≤ c}` is compact, then `Φ^*Θ` is a compactly supported closed two-form on `N`. This is
`TauCeti.SmoothForm.mpullback_mem_compactlySupportedClosedForms`, since `Θ` is closed and
supported in `{|α|² ≤ c}`. -/
theorem mpullback_cutoffCurrent_mem_compactlySupportedClosedForms
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α)) (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : Set.EqOn χ 1 (Set.Ioi c))
    (hΘ : Θ.val = cov.cutoffCurrent J χ α) {Φ : N → M} (hΦ : ContMDiff IN I ∞ Φ)
    (hK : IsCompact (Φ ⁻¹' {x | ‖α x‖ ^ 2 ≤ c})) :
    SmoothForm.mpullback Φ hΦ Θ ∈ compactlySupportedClosedForms IN N 2 := by
  refine SmoothForm.mpullback_mem_compactlySupportedClosedForms ?_ hΦ
    (hΘ ▸ hL.isCompact_preimage_tsupport_cutoffCurrent hα hχ₀ hχ₁ hΦ.continuous hK)
  rw [SmoothForm.isClosed_def, hΘ]
  exact hL.mextDeriv_cutoffCurrent hα hχ hχ₀

/-- **The flux of the cutoff current through the normal discs of a tube is constant.** Let `Θ` be
the cutoff current of a smooth section `α` of a Hermitian line over `M`, for a smooth cutoff `χ`
vanishing near `0` and equal to `1` above `c`, and let `Φ : S × ℂ → M` be a smooth map from a
preconnected manifold `S` without boundary times `ℂ`, such that the preimage `Φ⁻¹{|α|² ≤ c}` lies
over a compact set `K` of the fibre. Then the integral of `Θ` over the normal disc `w ↦ Φ (x, w)`
does not depend on `x`. This is `TauCeti.SmoothForm.IsClosed.integral_mpullback_eq`, since `Θ` is
closed and supported in `{|α|² ≤ c}`. -/
theorem integral_mpullback_cutoffCurrent_eq
    {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    [IS.Boundaryless] [PreconnectedSpace S]
    (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α)) (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : Set.EqOn χ 1 (Set.Ioi c))
    {Φ : S × ℂ → M} (hΦ : ContMDiff (IS.prod 𝓘(ℝ, ℂ)) I ∞ Φ) {K : Set ℂ} (hK : IsCompact K)
    (hΦK : Φ ⁻¹' {x | ‖α x‖ ^ 2 ≤ c} ⊆ Set.univ ×ˢ K) (x y : S) :
    ∫ w : ℂ, mpullback 𝓘(ℝ, ℂ) I (fun w ↦ Φ (x, w)) (cov.cutoffCurrent J χ α) w
        ![(1 : ℂ), Complex.I] =
      ∫ w : ℂ, mpullback 𝓘(ℝ, ℂ) I (fun w ↦ Φ (y, w)) (cov.cutoffCurrent J χ α) w
        ![(1 : ℂ), Complex.I] := by
  let Θ : SmoothForm I M ℝ 2 :=
    ⟨_, (hL.isSmoothForm_cutoffCurrent hα hχ hχ₀).mem_smoothBundleForms⟩
  exact SmoothForm.IsClosed.integral_mpullback_eq (θ := Θ)
    ((SmoothForm.isClosed_def _).2 (hL.mextDeriv_cutoffCurrent hα hχ hχ₀)) hΦ hK
    ((Set.preimage_mono (hL.tsupport_cutoffCurrent_subset_of_eventuallyEq_zero hα hχ₀ hχ₁)).trans
      hΦK) x y

/-- **The taming pairing of the cutoff current on a tube.** Let `Θ` be the cutoff current of a
smooth section `α` of a Hermitian line over `M`, for a smooth cutoff `χ` vanishing near `0` and
equal to `1` above `c`, and let `Φ : S × ℂ → M` be a smooth map from the product of a σ-compact
preconnected oriented surface `S` with `ℂ`, such that the preimage `Φ⁻¹{|α|² ≤ c}` is compact. For
a compactly supported two-form `β` on `S`, a one-form `η` on `S × ℂ` and a constant `K`, the form
`Ω = K π^*β + dη` pairs with `Φ^*Θ` to

`∫_{S × ℂ} Φ^*Θ ∧ (K π^*β + dη) = K m ∫_S β`,

where `m` is the integral of `Θ` over the normal disc `w ↦ Φ (x₀, w)` through any point `x₀`,
for the product of the orientation of `S` and the standard orientation of `ℂ`. This is
`TauCeti.SmoothForm.IsClosed.integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ`,
since `Θ` is closed and supported in `{|α|² ≤ c}`. -/
theorem integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ
    {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
    [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S]
    [IsManifold IS ∞ S] [IS.Boundaryless] [T2Space S] [SigmaCompactSpace S] [PreconnectedSpace S]
    (o : Manifold.Orientation IS S (Fin 2))
    (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α)) (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : Set.EqOn χ 1 (Set.Ioi c))
    (hΘ : Θ.val = cov.cutoffCurrent J χ α) {Φ : S × ℂ → M}
    (hΦ : ContMDiff (IS.prod 𝓘(ℝ, ℂ)) I ∞ Φ) (hK : IsCompact (Φ ⁻¹' {x | ‖α x‖ ^ 2 ≤ c}))
    (x₀ : S) (K : ℝ) {β : SmoothForm IS S ℝ 2} (hβ : β ∈ compactlySupportedForms IS S 2)
    (η : SmoothForm (IS.prod 𝓘(ℝ, ℂ)) (S × ℂ) ℝ 1) :
    integralTopForm (o.prod (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp [Complex.finrank_real_complex])))
      (SmoothForm.wedge (SmoothForm.mpullback Φ hΦ Θ)
        (K • SmoothForm.mpullback Prod.fst contMDiff_fst β +
          mextDerivₗ (IS.prod 𝓘(ℝ, ℂ)) (F := ℝ) 1 η)).val =
      K * (∫ w : ℂ, mpullback 𝓘(ℝ, ℂ) I (fun w ↦ Φ (x₀, w)) (cov.cutoffCurrent J χ α) w
        ![(1 : ℂ), Complex.I]) * integralTopForm o β.val := by
  rw [← hΘ]
  exact SmoothForm.IsClosed.integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ
    ((SmoothForm.isClosed_def _).2 (hΘ ▸ hL.mextDeriv_cutoffCurrent hα hχ hχ₀)) o hΦ
    (hΘ ▸ hL.isCompact_preimage_tsupport_cutoffCurrent hα hχ₀ hχ₁ hΦ.continuous hK) x₀ K hβ η

end Tube

end CovariantDerivative.IsHermitianLine
