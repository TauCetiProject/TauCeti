/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Boundary
public import TauCeti.Geometry.Manifold.Current.Mass.FormCurrent
import TauCeti.Geometry.Manifold.Current.SmulLeft
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Topology.Compactness.Normed

/-!
# Weak compactness of mass-bounded currents on a manifold

Let `M` be a smooth manifold with a continuous Riemannian metric.

**Order-zero functionals are currents.** A linear functional `t` on the test `k`-forms of `M`
which is bounded by a constant `C` on the tests of pointwise comass at most one is automatically
continuous for the test topology (`TauCeti.Current.continuous_of_abs_apply_le`), so it is a
`k`-current (`TauCeti.Current.mkOfBound`), of mass at most `C`
(`TauCeti.Current.mass_mkOfBound_le`). On a fixed-compact support stage `K` the comass of a test
form is at most its pointwise Gram norm, which depends continuously on the test and the base point
jointly; its supremum over the compact `K` is therefore continuous in the test and vanishes at the
zero test, and it bounds `|t|` up to the factor `C`.

**Weak compactness.** The evaluation functions `s ↦ T s` of the currents of mass at most `C` form a
compact subset of the product of copies of `ℝ` indexed by the test forms, the topology of
convergence on each test (`TauCeti.Current.isCompact_image_coe_mass_le`). They are exactly the
linear functions bounded by `C` on the unit-comass tests: such functions lie in a product of
compact intervals by Tychonoff's theorem, they form a closed set, and each of them is a current by
the criterion above. Closed currents, those with zero boundary, form a closed subset, so the
mass-bounded closed currents are weakly compact as well
(`TauCeti.Current.isCompact_image_coe_mass_le_boundaryCLM_eq_zero`). Mass may escape to infinity
in a weak limit, and no integrality of a limit is asserted.

**Weak limits.** Every family of currents of mass at most `C` along a nontrivial filter therefore
has a weak cluster point, a current of mass at most `C`, which is closed when the members are
(`TauCeti.Current.exists_mapClusterPt_of_mass_le`,
`TauCeti.Current.exists_mapClusterPt_of_mass_le_of_boundaryCLM_eq_zero`). For the currents
`[F] ζ = ∫_M F ∧ ζ` of closed forms on an oriented manifold this applies as soon as the integrals
`∫_M ‖F‖ d(vol_g)` of their comasses are bounded
(`TauCeti.Manifold.Orientation.exists_mapClusterPt_formCurrent`), as for the curvature currents
`(2π)⁻¹ [i F_A]` of a family of Hermitian connections on a line bundle whose curvatures are
bounded in `L¹`, the setting of Taubes's large-parameter limits: there `i F_A` is a real closed
`2`-form. The Euclidean counterpart is
`Distribution.isCompact_image_coe_mass_le`.

## Main results

* `TauCeti.Current.continuous_of_abs_apply_le`: a linear functional on test forms bounded on the
  unit-comass tests is continuous.
* `TauCeti.Current.mkOfBound`: such a functional as a current, of mass at most the bound.
* `TauCeti.Current.continuous_of_forall_isCompact`: a linear functional on test forms which, for
  each compact set, is bounded on the unit-comass tests supported there is continuous.
* `TauCeti.Current.isCompact_image_coe_mass_le`: currents of mass at most `C` are weakly compact.
* `TauCeti.Current.isCompact_image_coe_mass_le_boundaryCLM_eq_zero`: so are closed currents of
  mass at most `C`.
* `TauCeti.Current.exists_mapClusterPt_of_mass_le_of_boundaryCLM_eq_zero`: a family of closed
  currents of mass at most `C` has a closed weak cluster point of mass at most `C`.
* `TauCeti.Manifold.Orientation.exists_mapClusterPt_formCurrent`: the currents of closed forms with
  bounded `L¹` comass have a closed weak cluster point.

## References

* H. Federer, *Geometric Measure Theory*, Springer, 1969, §4.1.7 (mass and weak convergence of
  currents).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5 (weak limits of the curvature currents).
-/

public section

noncomputable section

open Bundle Filter Set Topology ContMDiffSection
open scoped Manifold ContDiff NNReal ENNReal

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {k : ℕ}

namespace Current

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A linear functional on test forms bounded on the unit-comass tests is continuous along every
continuous linear family of test forms supported in a fixed compact set. Its increments are
bounded by the supremum over that set of the pointwise Gram norm of the increment of the forms,
which is continuous in the parameter and vanishes at the base parameter. -/
-- The topology of `X` is an implicit argument rather than an instance: it is applied to the
-- fixed-support stages of test forms, whose frame topology is not an instance.
private theorem continuous_comp_of_abs_apply_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    {_ : TopologicalSpace X} (ι : X →ₗ[ℝ] TestForm I M k) (hι : Continuous ι) {K : Set M}
    (hK : IsCompact K) (hιK : ∀ σ x, x ∉ K → ι σ x = 0) (t : TestForm I M k →ₗ[ℝ] ℝ) {C : ℝ}
    (ht : ∀ s : TestForm I M k, (∀ x, ‖TestForm.formEquiv s x‖ ≤ 1) → |t s| ≤ C) :
    Continuous (t ∘ ι) := by
  refine continuous_iff_continuousAt.2 fun σ₀ ↦ ?_
  -- The forms of the family, jointly with the base point, as continuous maps to the bundle.
  let _ : TopologicalSpace
      Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ⟯ :=
    frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) x)
      (fun x ↦ ⟨_, (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) x).open_baseSet⟩) fun _ ↦ subset_rfl
  have hval : Continuous fun s : BundleTest I (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) ↦
      ((BundleTest.ofCompactlySupported I _ _).symm s).val :=
    continuous_val_compactlySupportedTopology (I := I) (n := ∞) _ _ _
  have hev : Continuous fun p : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ⟯ × M ↦
      TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
        p.2 (p.1 p.2) :=
    continuous_totalSpace_eval (I := I) (n := ∞) (fun x : M ↦ trivializationAt
      (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) x)
      (fun x ↦ ⟨_, (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) x).open_baseSet⟩)
      (fun _ ↦ subset_rfl) fun x ↦ ⟨x, mem_baseSet_trivializationAt _ _ x⟩
  -- Instance search for `ContinuousSub (TestForm I M k)` times out, so it is derived directly
  -- from the topological group structure of the test forms.
  have : ContinuousSub (TestForm I M k) :=
    @IsTopologicalAddGroup.to_continuousSub _ _ _ BundleTest.instIsTopologicalAddGroup
  have hsub : Continuous fun σ ↦ ι σ - ι σ₀ := hι.sub continuous_const
  have hv : Continuous fun p : X × M ↦
      TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
        p.2 (TestForm.formEquiv (ι p.1 - ι σ₀) p.2) :=
    hev.comp ((hval.comp (TestForm.formEquiv.continuous.comp hsub)).prodMap
      continuous_id)
  -- The pointwise Gram norm of the increment of the forms bounds its comass.
  refine hK.continuousAt_of_abs_sub_le_mul (C := C)
    (Real.continuous_sqrt.comp (continuous_alternatingFormInner_of_continuous hv hv))
    (fun _ ↦ Real.sqrt_nonneg _) (fun x ↦ ?_) fun σ c hc ↦ ?_
  · rw [Function.comp_apply, sub_self, TestForm.formEquiv.map_zero, BundleTest.zero_apply,
      map_zero, Real.sqrt_zero]
  rw [Function.comp_apply, Function.comp_apply, ← map_sub t]
  refine TestForm.abs_apply_le_mul_of_forall_norm_formEquiv_le ht fun x ↦ ?_
  by_cases hx : x ∈ K
  · exact (ContinuousAlternatingMap.norm_le_sqrt_alternatingFormInner_self _).trans (hc x hx)
  · refine (ContinuousAlternatingMap.norm_le_sqrt_alternatingFormInner_self _).trans ?_
    rw [TestForm.formEquiv_apply_eq_zero_iff.2 ((map_sub ι σ σ₀) ▸ hιK (σ - σ₀) x hx), map_zero,
      Real.sqrt_zero]
    exact c.coe_nonneg

/-- **Order-zero functionals are continuous.** A linear functional on the test `k`-forms which is
bounded by a constant on the tests of pointwise comass at most one is continuous for the test
topology. -/
theorem continuous_of_abs_apply_le {t : TestForm I M k →ₗ[ℝ] ℝ} {C : ℝ}
    (ht : ∀ s : TestForm I M k, (∀ x, ‖TestForm.formEquiv s x‖ ≤ 1) → |t s| ≤ C) :
    Continuous t := by
  refine (BundleTest.continuous_iff_continuous_comp t).2 fun K ↦ ?_
  exact continuous_comp_of_abs_apply_le ((BundleTest.ofCompactlySupported I _ _).toLinearMap ∘ₗ
    ofSupportedIn K) (BundleTest.continuous_ofSupportedIn K) K.isCompact
    (fun σ x hx ↦ Bundle.apply_eq_zero_of_notMem_closure fun h ↦
      hx (BundleTest.tsupport_ofSupportedIn_subset K σ h)) t ht

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Continuity along a family of test forms may be checked after multiplying the forms by a
function that does not change them. -/
-- The topology of `X` is an implicit argument rather than an instance: it is applied to the
-- fixed-support stages of test forms, whose frame topology is not an instance.
private theorem continuous_comp_of_smulLeftCLM_eq {X : Type*} {_ : TopologicalSpace X}
    {ι : X → TestForm I M k} (hι : Continuous ι) {χ : C^∞⟮I, M; ℝ⟯} {t : TestForm I M k → ℝ}
    (ht : Continuous fun s ↦ t (BundleTest.smulLeftCLM χ s))
    (hχ : ∀ σ, BundleTest.smulLeftCLM χ (ι σ) = ι σ) : Continuous (t ∘ ι) :=
  (ht.comp hι).congr fun σ ↦ congrArg t (hχ σ)

/-- **Functionals of order zero are continuous.** A linear functional on the test `k`-forms which,
for every compact set `K`, is bounded on the tests of comass at most one supported in `K` is
continuous for the test topology. -/
theorem continuous_of_forall_isCompact [T2Space M] {t : TestForm I M k →ₗ[ℝ] ℝ}
    (ht : ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ s : TestForm I M k, closure {x | s x ≠ 0} ⊆ K →
      (∀ x, ‖TestForm.formEquiv s x‖ ≤ 1) → |t s| ≤ C) :
    Continuous t := by
  refine (BundleTest.continuous_iff_continuous_comp t).2 fun K ↦ ?_
  -- Cut off by a smooth function which is one on `K`.
  obtain ⟨ρ, hρ, hone, hρc, -, hρ₁⟩ :=
    K.isCompact.exists_contMDiff_one_nhds_tsupport_subset I isOpen_univ (subset_univ _)
  obtain ⟨χ, rfl⟩ : ∃ χ : C^∞⟮I, M; ℝ⟯, ⇑χ = ρ := ⟨⟨ρ, hρ⟩, ContMDiffMap.coeFn_mk ρ hρ⟩
  obtain ⟨C, hC⟩ := ht (tsupport χ) hρc
  have hcont : Continuous (t ∘ₗ (BundleTest.smulLeftCLM χ).toLinearMap) := by
    refine continuous_of_abs_apply_le (C := C) fun s hs ↦
      hC _ ((BundleTest.tsupport_smulLeftCLM_subset χ s).trans inter_subset_left) fun x ↦ ?_
    rw [ContinuousLinearMap.coe_coe, TestForm.norm_formEquiv_smulLeftCLM,
      abs_of_nonneg (hρ₁ x).1]
    exact (mul_le_of_le_one_left (norm_nonneg (TestForm.formEquiv s x)) (hρ₁ x).2).trans (hs x)
  refine continuous_comp_of_smulLeftCLM_eq (BundleTest.continuous_ofSupportedIn K) hcont
    fun s ↦ BundleTest.ext fun x ↦ (BundleTest.smulLeftCLM_apply χ _ x).trans ?_
  by_cases hx : x ∈ (K : Set M)
  · have h₁ : χ x = 1 := (eventually_nhdsSet_iff_forall.1 hone x hx).self_of_nhds
    rw [h₁, one_smul]
  · have h₀ := Bundle.apply_eq_zero_of_notMem_closure fun h ↦
      hx (BundleTest.tsupport_ofSupportedIn_subset K s h)
    exact ((congrArg (χ x • ·) h₀).trans (smul_zero _)).trans h₀.symm

/-- **A linear functional bounded on the unit-comass tests is a current.** A linear functional
`t` on the test `k`-forms with `|t s| ≤ C` for every test `s` of pointwise comass at most one, as a
`k`-current (`TauCeti.Current.continuous_of_abs_apply_le`). Its mass is at most `C`
(`TauCeti.Current.mass_mkOfBound_le`). -/
def mkOfBound (t : TestForm I M k →ₗ[ℝ] ℝ) (C : ℝ≥0)
    (ht : ∀ s : TestForm I M k, (∀ x, ‖TestForm.formEquiv s x‖ ≤ 1) → |t s| ≤ C) :
    Current I M k :=
  { t with cont := continuous_of_abs_apply_le ht }

@[simp]
theorem mkOfBound_apply (t : TestForm I M k →ₗ[ℝ] ℝ) (C : ℝ≥0)
    (ht : ∀ s : TestForm I M k, (∀ x, ‖TestForm.formEquiv s x‖ ≤ 1) → |t s| ≤ C)
    (s : TestForm I M k) : mkOfBound t C ht s = t s :=
  (rfl)

/-- The current `TauCeti.Current.mkOfBound t C ht` has mass at most `C`. -/
theorem mass_mkOfBound_le (t : TestForm I M k →ₗ[ℝ] ℝ) (C : ℝ≥0)
    (ht : ∀ s : TestForm I M k, (∀ x, ‖TestForm.formEquiv s x‖ ≤ 1) → |t s| ≤ C) :
    mass (mkOfBound t C ht) ≤ C :=
  mass_le_coe_iff.2 ht

/-- The evaluation functions of the currents of mass at most `C` are exactly the linear functions
on test forms bounded by `C` on the unit-comass tests. -/
private theorem image_coe_mass_le_eq (C : ℝ≥0) :
    (fun T : Current I M k ↦ (T : TestForm I M k → ℝ)) '' {T | mass T ≤ C} =
      range ((↑) : (TestForm I M k →ₗ[ℝ] ℝ) → TestForm I M k → ℝ) ∩
        {t | ∀ s : TestForm I M k, (∀ x, ‖TestForm.formEquiv s x‖ ≤ 1) → |t s| ≤ C} := by
  ext t
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨⟨(T : TestForm I M k →ₗ[ℝ] ℝ), rfl⟩, mass_le_coe_iff.1 hT⟩
  · rintro ⟨⟨L, rfl⟩, hb⟩
    exact ⟨mkOfBound L C hb, mass_mkOfBound_le L C hb, rfl⟩

/-- **Weak compactness of mass-bounded currents.** The evaluation functions of the `k`-currents of
mass at most `C` form a compact subset of the product of copies of `ℝ` indexed by the test forms:
currents of mass at most `C` are compact for convergence on each test form. Mass may escape to
infinity in a weak limit. -/
theorem isCompact_image_coe_mass_le (C : ℝ≥0) :
    IsCompact ((fun T : Current I M k ↦ (T : TestForm I M k → ℝ)) '' {T | mass T ≤ C}) := by
  rw [image_coe_mass_le_eq]
  choose b hb using TestForm.exists_bound_norm_formEquiv (I := I) (M := M) (k := k)
  -- The linear functions bounded by `C` on unit tests lie in a product of compact intervals.
  refine (isCompact_univ_pi fun s ↦ isCompact_Icc (a := -(C * b s : ℝ))
    (b := C * b s)).of_isClosed_subset ((LinearMap.isClosed_range_coe _ _ _).inter ?_)
    fun _ ⟨⟨L, hL⟩, hbd⟩ s _ ↦ ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply s).abs continuous_const
  · subst hL
    exact abs_le.1 (TestForm.abs_apply_le_mul_of_forall_norm_formEquiv_le hbd (hb s))

/-- **Weak limits of mass-bounded currents.** A family of `k`-currents of mass at most `C` along a
nontrivial filter has a weak cluster point, for convergence on each test form, which is a current
of mass at most `C`. -/
theorem exists_mapClusterPt_of_mass_le {ι : Type*} {f : Filter ι} [f.NeBot]
    {T : ι → Current I M k} {C : ℝ≥0} (hT : ∀ i, mass (T i) ≤ C) :
    ∃ T₀ : Current I M k, mass T₀ ≤ C ∧ MapClusterPt (⇑T₀) f fun i ↦ ⇑(T i) := by
  obtain ⟨_, ⟨T₀, hT₀, rfl⟩, h⟩ := (isCompact_image_coe_mass_le C).exists_mapClusterPt (f := f)
    (tendsto_principal.2 (Eventually.of_forall fun i ↦ ⟨T i, hT i, rfl⟩))
  exact ⟨T₀, hT₀, h⟩

section Boundary

variable [I.Boundaryless] [T2Space M] [LindelofSpace M]

/-- **Weak compactness of mass-bounded closed currents.** The evaluation functions of the
`(k + 1)`-currents of mass at most `C` with zero boundary form a compact subset of the product of
copies of `ℝ` indexed by the test forms. -/
theorem isCompact_image_coe_mass_le_boundaryCLM_eq_zero (C : ℝ≥0) :
    IsCompact ((fun T : Current I M (k + 1) ↦ (T : TestForm I M (k + 1) → ℝ)) ''
      {T | mass T ≤ C ∧ boundaryCLM T = 0}) := by
  have hclosed : IsClosed {t : TestForm I M (k + 1) → ℝ | ∀ s, t (TestForm.extDerivCLM s) = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s ↦ isClosed_eq (continuous_apply _) continuous_const
  convert (isCompact_image_coe_mass_le (k := k + 1) C).inter_right hclosed using 1
  ext t
  constructor
  · rintro ⟨T, ⟨hT, hdT⟩, rfl⟩
    refine ⟨⟨T, hT, rfl⟩, ?_⟩
    simp only [mem_ofPred_eq]
    intro s
    rw [← boundaryCLM_apply, hdT, zero_apply]
  · rintro ⟨⟨T, hT, rfl⟩, hdT⟩
    simp only [mem_ofPred_eq] at hdT
    refine ⟨T, ⟨hT, DFunLike.ext _ _ fun s ↦ ?_⟩, rfl⟩
    rw [boundaryCLM_apply, hdT s, zero_apply]

/-- **Weak limits of mass-bounded closed currents.** A family of closed `(k + 1)`-currents of mass
at most `C` along a nontrivial filter has a weak cluster point, for convergence on each test form,
which is a closed current of mass at most `C`. -/
theorem exists_mapClusterPt_of_mass_le_of_boundaryCLM_eq_zero {ι : Type*} {f : Filter ι}
    [f.NeBot] {T : ι → Current I M (k + 1)} {C : ℝ≥0} (hT : ∀ i, mass (T i) ≤ C)
    (hdT : ∀ i, boundaryCLM (T i) = 0) :
    ∃ T₀ : Current I M (k + 1), mass T₀ ≤ C ∧ boundaryCLM T₀ = 0 ∧
      MapClusterPt (⇑T₀) f fun i ↦ ⇑(T i) := by
  obtain ⟨_, ⟨T₀, ⟨hT₀, hdT₀⟩, rfl⟩, h⟩ :=
    (isCompact_image_coe_mass_le_boundaryCLM_eq_zero C).exists_mapClusterPt (f := f)
      (tendsto_principal.2 (Eventually.of_forall fun i ↦ ⟨T i, ⟨hT i, hdT i⟩, rfl⟩))
  exact ⟨T₀, hT₀, hdT₀, h⟩

end Boundary

end Current

namespace Manifold.Orientation

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {j : ℕ}

/-- **Weak limits of the currents of closed forms.** On a manifold of dimension `j + (k + 1)`
oriented by `o`, with a continuous Riemannian metric, let `F i` be closed `C¹` `j`-forms whose
comasses have integral at most `C`. Along a nontrivial filter, their currents `[F i] ζ = ∫ F i ∧ ζ`
have a weak cluster point, for convergence on each test form, which is a closed current of mass at
most `(j + (k + 1)).choose j * C`. For Hermitian connections `A` on a line bundle, the real closed
`2`-forms `(2π)⁻¹ i F_A`, when bounded in `L¹`, therefore give a closed weak cluster point of
their curvature currents. -/
theorem exists_mapClusterPt_formCurrent (o : Manifold.Orientation I M (Fin (j + (k + 1))))
    {ι : Type*} {f : Filter ι} [f.NeBot] {F : ι → RoughForm I M ℝ j}
    (hF : ∀ i, IsSmoothForm I 1 (F i)) (hdF : ∀ i, mextDeriv (F i) = 0) {C : ℝ≥0}
    (hC : ∀ i, ∫⁻ x, ‖F i x‖ₑ ∂riemannianVolume I M ≤ C) :
    ∃ T : Current I M (k + 1), Current.mass T ≤ (j + (k + 1)).choose j * C ∧
      Current.boundaryCLM T = 0 ∧ MapClusterPt (⇑T) f fun i ↦ ⇑(o.formCurrent (F i)) := by
  have hmass (i : ι) : Current.mass (o.formCurrent (F i)) ≤
      (((j + (k + 1)).choose j * C : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, ENNReal.coe_natCast]
    exact (o.mass_formCurrent_le ((hF i).of_le zero_le_one)).trans (by gcongr; exact hC i)
  obtain ⟨T, hT, hdT, h⟩ :=
    Current.exists_mapClusterPt_of_mass_le_of_boundaryCLM_eq_zero (f := f) hmass fun i ↦
      boundaryCLM_formCurrent_of_mextDeriv_eq_zero o (hF i) (hdF i)
  refine ⟨T, ?_, hdT, h⟩
  simpa [ENNReal.coe_mul, ENNReal.coe_natCast] using hT

end Manifold.Orientation


end TauCeti
