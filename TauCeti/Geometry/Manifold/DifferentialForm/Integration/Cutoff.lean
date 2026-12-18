/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Integration by parts against a cutoff

On an oriented boundaryless manifold, a form `α` and a compactly supported C¹ function `φ`
satisfy `∫ dφ ∧ α = -∫ φ dα` if `α` is locally C¹ at every point of `tsupport φ` and `φ dα`
is integrable. Stokes applies to the globally C¹, compactly supported form `φ α`.
This permits forms whose regularity is only known near the support of the cutoff.

The file also records the elementary facts about `dψ ∧ β` used with such cutoffs: it vanishes
where `ψ` is locally constant, hence off `tsupport ψ`, and it is continuous where `β` is. On a
closed oriented `(k + 1)`-manifold, cutoffs `ψ p` around a finite set `Z` give
`∫ (1 - ∑ ψ p) f = ∑ ∫ dψ p ∧ η` for a `k`-form `η` that is `C¹` with `dη = f` off `Z`
(`TauCeti.integralTopForm_one_sub_sum_smul_eq_sum`).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] {k : ℕ}

/-- **Integration by parts against a cutoff.** A `k`-form `α` on an oriented boundaryless
`(k + 1)`-manifold satisfies `∫ dφ ∧ α = -∫ φ dα` for every compactly supported C¹ function `φ`,
assuming `α` is locally C¹ at every point of `tsupport φ` and `φ dα` is integrable. The cast
identifies the degree `1 + k` of the wedge with `k + 1`. -/
theorem integralTopForm_mextDeriv_ofFunction_wedge_eq_neg
    (o : Manifold.Orientation I M (Fin (k + 1))) {α : RoughForm I M ℝ k} {φ : M → ℝ}
    (hα : ∀ x ∈ tsupport φ, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) y (α y)) x)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ)
    (hi : IntegrableTopForm (fun x ↦ φ x • mextDeriv α x)) :
    integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q)
      (Nat.add_comm 1 k) ((mextDeriv (RoughForm.ofFunction I φ)).wedge α)) =
        -integralTopForm o (fun x ↦ φ x • mextDeriv α x) := by
  let η : RoughForm I M ℝ k := fun y ↦ φ y • α y
  have hη : IsSmoothForm I 1 η := by
    rw [isSmoothForm_def]
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact hφ.contMDiffAt.smul_section (hα x hx)
    · apply ContMDiffAt.congr_of_eventuallyEq (Bundle.contMDiffAt_zeroSection ..)
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [η, hy, Bundle.zeroSection]
  have hηc : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) η) :=
    hφc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_smul_subset_left φ (show M → E [⋀^Fin k]→L[ℝ] ℝ from α))
  have heq : LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q)
      (Nat.add_comm 1 k) ((mextDeriv (RoughForm.ofFunction I φ)).wedge α) =
        mextDeriv η - (fun x ↦ φ x • mextDeriv α x) := by
    funext x
    ext v
    rw [RoughForm.cast_apply]
    by_cases hx : x ∈ tsupport φ
    · have hd := mextDeriv_fun_smul (hφ.mdifferentiableAt one_ne_zero)
        ((hα x hx).mdifferentiableAt one_ne_zero) v
      simp only [Pi.sub_apply, _root_.sub_apply,
        _root_.smul_apply, smul_eq_mul]
      exact (eq_sub_iff_add_eq.mpr hd.symm)
    · have hφx : ∀ᶠ y in 𝓝 x, φ y = 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      have hdφ : mextDeriv (RoughForm.ofFunction I φ) x = 0 := by
        rw [mextDeriv_congr_of_eventuallyEq (η := 0) (hφx.mono fun y hy ↦
          ContinuousAlternatingMap.ext fun w ↦ by simp [hy]), mextDeriv_zero, Pi.zero_apply]
      have hdη : mextDeriv η x = 0 := by
        rw [mextDeriv_congr_of_eventuallyEq (η := 0) (hφx.mono fun y hy ↦ by simp [η, hy]),
          mextDeriv_zero, Pi.zero_apply]
      rw [RoughForm.wedge_apply, hdφ]
      simp [hdη, image_eq_zero_of_notMem_tsupport hx]
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  rw [heq, integralTopForm_sub_of_integrable o
    (hη.continuous_mextDeriv.integrableTopForm (η.isCompact_tsupport_mextDeriv hηc) b) hi,
    integralTopForm_mextDeriv_eq_zero o hη hηc, zero_sub]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] in
/-- Where `ψ` is locally constant, `dψ ∧ β` vanishes, for every form `β`. -/
theorem mextDeriv_ofFunction_wedge_apply_eq_zero {ψ : M → ℝ} {y : M}
    (h : ∀ᶠ y' in 𝓝 y, ψ y' = ψ y) {l : ℕ} (β : RoughForm I M ℝ l) :
    (mextDeriv (RoughForm.ofFunction I ψ)).wedge β y = 0 := by
  have hdψ : mextDeriv (RoughForm.ofFunction I ψ) y = 0 :=
    mextDeriv_ofFunction_apply_eq_zero_iff.2
      ((hasMFDerivAt_const (ψ y) y).congr_of_eventuallyEq h).mfderiv
  rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', hdψ,
    ContinuousAlternatingMap.pairedWedge_zero_left]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] in
/-- `dψ ∧ β` vanishes off the support of `ψ`. -/
theorem tsupport_mextDeriv_ofFunction_wedge_subset (ψ : M → ℝ) {l : ℕ} (β : RoughForm I M ℝ l) :
    _root_.tsupport (α := E [⋀^Fin (1 + l)]→L[ℝ] ℝ)
      ((mextDeriv (RoughForm.ofFunction I ψ)).wedge β) ⊆ tsupport ψ := by
  refine closure_minimal (fun y hy ↦ by_contra fun h ↦ hy ?_) (isClosed_tsupport ψ)
  refine mextDeriv_ofFunction_wedge_apply_eq_zero ?_ β
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y' hy'
  rw [hy', image_eq_zero_of_notMem_tsupport h, Pi.zero_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] in
/-- `dψ ∧ β` is continuous when `ψ` is `C¹`, provided that at every point either `ψ` is locally
constant or `β` is continuous. -/
theorem isSmoothForm_mextDeriv_ofFunction_wedge [IsManifold I 2 M] {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) {l : ℕ} {β : RoughForm I M ℝ l}
    (h : ∀ y, (∀ᶠ y' in 𝓝 y, ψ y' = ψ y) ∨
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin l]→L[ℝ] ℝ)) 0
        (fun x ↦ Bundle.TotalSpace.mk' (E [⋀^Fin l]→L[ℝ] ℝ) x (β x)) y) :
    IsSmoothForm I 0 ((mextDeriv (RoughForm.ofFunction I ψ)).wedge β) := by
  rw [isSmoothForm_def]
  intro y
  rcases h y with hy | hβ
  · refine (Bundle.contMDiffAt_zeroSection ..).congr_of_eventuallyEq ?_
    filter_upwards [hy.eventually_nhds, hy] with y' hy' hy'y
    rw [mextDeriv_ofFunction_wedge_apply_eq_zero (hy'.mono fun _ h ↦ h.trans hy'y.symm)]
    -- The zero section is `y ↦ (y, 0)`.
    rfl
  · rw [RoughForm.wedge_def]
    exact ((IsSmoothForm.continuous_mextDeriv (isSmoothForm_ofFunction_iff.2 hψ)).contMDiff
      y).wedgeWith_form _ hβ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] in
/-- For differentiable functions `ψ i`, the differential of `1 - ∑ ψ i` wedged with a form `β`
is `-∑ dψ i ∧ β`. -/
theorem mextDeriv_ofFunction_one_sub_sum_wedge {ι : Type*} (s : Finset ι) {ψ : ι → M → ℝ}
    (hψ : ∀ i ∈ s, MDifferentiable I 𝓘(ℝ) (ψ i)) {l : ℕ} (β : RoughForm I M ℝ l) :
    (mextDeriv (RoughForm.ofFunction I (1 - ∑ i ∈ s, ψ i : M → ℝ))).wedge β =
      -∑ i ∈ s, (mextDeriv (RoughForm.ofFunction I (ψ i))).wedge β := by
  have hd : mextDeriv (RoughForm.ofFunction I (1 - ∑ i ∈ s, ψ i : M → ℝ)) =
      -∑ i ∈ s, mextDeriv (RoughForm.ofFunction I (ψ i)) := by
    funext y
    have hd : mfderiv I 𝓘(ℝ) (1 - ∑ i ∈ s, ψ i : M → ℝ) y = -∑ i ∈ s, mfderiv I 𝓘(ℝ) (ψ i) y :=
      (((hasMFDerivAt_const (1 : ℝ) y).sub (HasMFDerivAt.sum fun i hi ↦
        (hψ i hi y).hasMFDerivAt)).mfderiv).trans (zero_sub _)
    ext v
    have hv : ![v 0] = v := by
      ext i
      fin_cases i
      rfl
    rw [← hv]
    simp only [Pi.neg_apply, Finset.sum_apply, neg_apply, sum_apply, mextDeriv_ofFunction_apply]
    rw [hd]
    -- The derivatives `mfderiv (ψ i) y` take values in tangent spaces of `ℝ`; read them as forms.
    exact congrArg Neg.neg (sum_apply (F := TangentSpace I y →L[ℝ] ℝ) s
      (fun i ↦ mfderiv I 𝓘(ℝ) (ψ i) y) (v 0))
  -- The wedge is additive in its left factor.
  let w : RoughForm I M ℝ 1 →+ RoughForm I M ℝ (1 + l) :=
    AddMonoidHom.mk' (fun φ ↦ φ.wedge β) fun φ φ' ↦ RoughForm.wedge_add_left φ φ' β
  rw [hd]
  exact (map_neg w _).trans (congrArg Neg.neg (map_sum w _ s))

/-- **Stokes' theorem away from finitely many points.** On a closed oriented `(k + 1)`-manifold,
let `η` be a `k`-form which is `C¹` off a finite set `Z`, with `dη = f` there, for a `C¹`
`(k + 1)`-form `f`, and let `ψ p`, `p ∈ Z`, be `C¹` functions with `∑ ψ p = 1` near `Z` and
`dψ p ∧ η` continuous. Then `∫ (1 - ∑ ψ p) f = ∑ ∫ dψ p ∧ η`. The cast identifies the degree
`1 + k` of the wedge with `k + 1`. -/
theorem integralTopForm_one_sub_sum_smul_eq_sum [CompactSpace M]
    (o : Manifold.Orientation I M (Fin (k + 1))) {f : RoughForm I M ℝ (k + 1)}
    (hf : IsSmoothForm I 1 f) {Z : Finset M} {η : RoughForm I M ℝ k}
    (hηs : ∀ x ∉ Z, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) y (η y)) x)
    (hdη : ∀ x ∉ Z, mextDeriv η x = f x) {ψ : M → M → ℝ} (hψ : ∀ p ∈ Z, ContMDiff I 𝓘(ℝ) 1 (ψ p))
    (hψZ : ∀ p ∈ Z, ∀ᶠ y in 𝓝 p, ∑ q ∈ Z, ψ q y = 1)
    (hsψ : ∀ p ∈ Z, IsSmoothForm I 0 ((mextDeriv (RoughForm.ofFunction I (ψ p))).wedge η)) :
    integralTopForm o (fun x ↦ (1 - ∑ p ∈ Z, ψ p : M → ℝ) x • f x) =
      ∑ p ∈ Z, integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q)
        (Nat.add_comm 1 k) ((mextDeriv (RoughForm.ofFunction I (ψ p))).wedge η)) := by
  set φ : M → ℝ := 1 - ∑ p ∈ Z, ψ p
  let b : Module.Basis (Fin (k + 1)) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  have hφ : ContMDiff I 𝓘(ℝ) 1 φ := by
    refine contMDiff_const.sub ?_
    simpa only [Finset.sum_fn] using ContMDiff.sum fun p hp ↦ hψ p hp
  -- `φ` vanishes near `Z`, so its support avoids `Z`.
  have hφZ (x) (hx : x ∈ tsupport φ) : x ∉ Z := fun hxZ ↦ by
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hx
    filter_upwards [hψZ x hxZ] with y hy
    simp [φ, Finset.sum_apply, hy]
  have hφf : (fun x ↦ φ x • mextDeriv η x) = fun x ↦ φ x • f x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hdη x (hφZ x hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hi : IntegrableTopForm (fun x ↦ φ x • mextDeriv η x) :=
    hφf ▸ (hf.fun_smul_of_continuous hφ.continuous).integrableTopForm
      (isClosed_tsupport _).isCompact b
  have hstokes := integralTopForm_mextDeriv_ofFunction_wedge_eq_neg o
    (fun x hx ↦ hηs x (hφZ x hx)) hφ (isClosed_tsupport φ).isCompact hi
  rw [← hφf, ← neg_neg (integralTopForm o fun x ↦ φ x • mextDeriv η x), ← hstokes,
    mextDeriv_ofFunction_one_sub_sum_wedge Z (fun p hp ↦ (hψ p hp).mdifferentiable one_ne_zero),
    map_neg, map_sum, ← neg_one_smul ℝ (∑ p ∈ Z, _), integralTopForm_smul,
    integralTopForm_sum o _ Z fun p hp ↦ ((RoughForm.isSmoothForm_cast_iff _).2
      (hsψ p hp)).integrableTopForm (isClosed_tsupport _).isCompact b]
  ring

end TauCeti
