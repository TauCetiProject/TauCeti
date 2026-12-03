/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Normal
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Riemannian.FormMetric

/-!
# Mass of smooth multiples and interior products of currents

Let `T` be a current on a Riemannian manifold `M` and `ρ` a smooth real function. The product
`ρ T` (`TauCeti.BundleTest.smulLeftDualCLM`) evaluates a test form `s` as `T (ρ s)`, and for a
`(k + 1)`-current the interior product `T⌞dρ` (`TauCeti.Current.extDerivWedgeDualCLM`) evaluates
a test `k`-form `s` as `T (dρ ∧ s)`. They satisfy `∂(ρ T) = ρ ∂T - T⌞dρ`
(`TauCeti.Current.boundaryCLM_smulLeftDualCLM`).

Pointwise the comass of `ρ s` is at most `|ρ| ‖s‖`, and the comass of `dρ ∧ s` is at most `‖dρ‖ ‖s‖`
(`ContinuousAlternatingMap.norm_wedge_le_norm_mul_norm`, with no binomial factor since `dρ` is a
one-form). Hence the local mass of `ρ T` on a set `U` is at most `sup_U |ρ|` times that of `T`, and
the local mass of `T⌞dρ` on `U` is at most `sup_U ‖dρ‖` times that of `T`.

For a continuous metric, `|ρ|` and the comass of `dρ` are bounded on compact sets, so both
operations preserve local finiteness of mass, and by the boundary formula `ρ T` is locally normal
whenever `T` is (`TauCeti.Current.IsLocallyNormal.smulLeftDualCLM`). When `ρ` and `dρ` are
bounded, `ρ T` is normal whenever `T` is (`TauCeti.Current.IsNormal.smulLeftDualCLM`); when `ρ` has
compact support, `ρ T` is a compactly supported normal current whenever `T` is locally normal
(`TauCeti.Current.IsLocallyNormal.isNormal_smulLeftDualCLM`). The compactly supported normal
currents form a subspace (`TauCeti.Current.compactlySupportedNormalCurrentSubmodule`) stable
under the boundary.

## Main declarations

* `TauCeti.Current.localMass_smulLeftDualCLM_le`, `TauCeti.Current.mass_smulLeftDualCLM_le`:
  mass bounds for `ρ T`.
* `TauCeti.Current.localMass_extDerivWedgeDualCLM_le`,
  `TauCeti.Current.mass_extDerivWedgeDualCLM_le`: mass bounds for `T⌞dρ`.
* `TauCeti.Current.IsLocallyNormal.smulLeftDualCLM`, `TauCeti.Current.IsNormal.smulLeftDualCLM`,
  `TauCeti.Current.IsLocallyNormal.isNormal_smulLeftDualCLM`: (local) normality of `ρ T`.
* `TauCeti.Current.compactlySupportedNormalCurrentSubmodule`: the compactly supported normal
  currents.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (normal currents and the product `T ∧ ξ`).
-/

public section

open Bundle Set
open scoped ContDiff ENNReal NNReal Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {k : ℕ}

/-! ### Pointwise comass bounds -/

/-- The comass of a continuous real form is bounded on each compact set when the Riemannian
metric is continuous. -/
theorem IsSmoothForm.exists_bound_norm_of_isCompact
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {α : RoughForm I M ℝ k}
    (hα : IsSmoothForm I 0 α) {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ x ∈ K, ‖α x‖ ≤ C := by
  have hcont := (hα.continuous_alternatingFormInner hα).sqrt
  obtain ⟨C, hC⟩ := hK.bddAbove_image hcont.continuousOn
  exact ⟨C.toNNReal, fun x hx ↦ (α x).norm_le_sqrt_alternatingFormInner_self.trans <|
    (hC (mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal C)⟩

/-- The comass of `dρ` is bounded on every compact set when the Riemannian metric is
continuous. -/
theorem exists_bound_norm_mextDeriv_ofFunction
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (ρ : C^∞⟮I, M; ℝ⟯)
    {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ x ∈ K, ‖mextDeriv (RoughForm.ofFunction I ρ) x‖ ≤ C := by
  have h := ((mextDerivₗ I 0 (SmoothForm.ofFunction ρ)).isSmoothForm.of_le
    bot_le).exists_bound_norm_of_isCompact hK
  simpa only [mextDerivₗ_apply, SmoothForm.coe_ofFunction] using h

namespace TestForm

/-- The comass of `ρ s` is at most `|ρ|` times the comass of `s`. -/
theorem norm_formEquiv_smulLeftCLM_le (ρ : C^∞⟮I, M; ℝ⟯) (s : TestForm I M k) (x : M) :
    ‖formEquiv (BundleTest.smulLeftCLM ρ s) x‖ ≤ |ρ x| * ‖formEquiv s x‖ := by
  rw [formEquiv_smulLeftCLM, BundleTest.smulLeftCLM_apply]
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, mul_assoc]
  gcongr
  exact (formEquiv s x).le_opNorm v

/-- The comass of a test form vanishes where the test vanishes. -/
theorem norm_formEquiv_eq_zero {s : TestForm I M k} {x : M} (hx : s x = 0) :
    ‖formEquiv s x‖ = 0 :=
  (congrArg norm (formEquiv_apply_eq_zero_iff.2 hx)).trans
    (norm_zero (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))

variable [I.Boundaryless] [T2Space M] [LindelofSpace M]

/-- The comass of `dρ ∧ s` is at most the comass of `dρ` times that of `s`. -/
theorem norm_formEquiv_extDerivWedgeCLM_le (ρ : C^∞⟮I, M; ℝ⟯) (s : TestForm I M k) (x : M) :
    ‖formEquiv (extDerivWedgeCLM ρ s) x‖ ≤
      ‖mextDeriv (RoughForm.ofFunction I ρ) x‖ * ‖formEquiv s x‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hw := ContinuousAlternatingMap.norm_wedge_le_norm_mul_norm
    (mextDeriv (RoughForm.ofFunction I ρ) x) (formEquiv s x)
  rw [formEquiv_extDerivWedgeCLM_apply, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    ← ContinuousAlternatingMap.wedge_def]
  calc _ ≤ ‖(mextDeriv (RoughForm.ofFunction I ρ) x).wedge (formEquiv s x)‖ *
        ∏ i, ‖(v ∘ Fin.cast (show 0 + 1 + k = k + 1 by omega)) i‖ :=
        ContinuousAlternatingMap.le_opNorm _ _
    _ = ‖(mextDeriv (RoughForm.ofFunction I ρ) x).wedge (formEquiv s x)‖ * ∏ i, ‖v i‖ := by
        congr 1
        exact Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
    _ ≤ _ := by gcongr

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- `dρ ∧ s` vanishes wherever `s` does. -/
theorem closure_extDerivWedgeCLM_ne_zero_subset (ρ : C^∞⟮I, M; ℝ⟯) (s : TestForm I M k) :
    closure {x | extDerivWedgeCLM ρ s x ≠ 0} ⊆ closure {x | s x ≠ 0} := by
  refine closure_mono fun x hx hs ↦ hx ?_
  rw [← formEquiv_apply_eq_zero_iff]
  ext v
  rw [formEquiv_extDerivWedgeCLM_apply, RoughForm.wedge_apply,
    (formEquiv_apply_eq_zero_iff (s := s)).2 hs]
  simp

end TestForm

namespace Current

/-! ### Mass bounds -/

section SmulLeft

variable {T : Current I M k} {U : Set M} {c : ℝ≥0}

/-- The local mass of `ρ T` on `U` is at most `c` times that of `T` when `|ρ| ≤ c` on `U`. -/
theorem localMass_smulLeftDualCLM_le (ρ : C^∞⟮I, M; ℝ⟯) (hc : ∀ x ∈ U, |ρ x| ≤ c) :
    localMass (BundleTest.smulLeftDualCLM ρ T) U ≤ localMass T U * c := by
  refine localMass_le_iff.2 fun s hs h₁ ↦ ?_
  rw [BundleTest.smulLeftDualCLM_apply]
  refine eNorm_apply_le_localMass_mul
    ((BundleTest.tsupport_smulLeftCLM_subset ρ s).trans (inter_subset_right.trans hs)) fun x ↦ ?_
  refine (TestForm.norm_formEquiv_smulLeftCLM_le ρ s x).trans ?_
  by_cases hx : x ∈ U
  · simpa using mul_le_mul (hc x hx) (h₁ x) (by positivity) c.coe_nonneg
  · rw [TestForm.norm_formEquiv_eq_zero (not_not.1 fun h ↦ hx (hs (subset_closure h))), mul_zero]
    exact c.coe_nonneg

/-- The mass of `ρ T` is at most `c` times that of `T` when `|ρ| ≤ c`. -/
theorem mass_smulLeftDualCLM_le (ρ : C^∞⟮I, M; ℝ⟯) (hc : ∀ x, |ρ x| ≤ c) :
    mass (BundleTest.smulLeftDualCLM ρ T) ≤ mass T * c := by
  simpa only [localMass_univ] using localMass_smulLeftDualCLM_le (T := T) (U := univ) ρ
    fun x _ ↦ hc x

/-- The product of a current of locally finite mass with a smooth function has locally finite
mass. -/
theorem HasLocallyFiniteMass.smulLeftDualCLM (hT : HasLocallyFiniteMass T) (ρ : C^∞⟮I, M; ℝ⟯) :
    HasLocallyFiniteMass (BundleTest.smulLeftDualCLM ρ T) := by
  refine hasLocallyFiniteMass_iff_localMass_ne_top.2 fun K hK ↦ ?_
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn
    (continuous_abs.comp ρ.contMDiff.continuous).continuousOn).isBounded.bddAbove
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (hasLocallyFiniteMass_iff_localMass_ne_top.1 hT
    K hK) ENNReal.coe_ne_top) (localMass_smulLeftDualCLM_le (c := C.toNNReal) ρ fun x hx ↦ ?_)
  exact (hC (mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal C)

end SmulLeft

section Interior

variable [I.Boundaryless] [T2Space M] [LindelofSpace M]
  {T : Current I M (k + 1)} {U : Set M} {c : ℝ≥0}

/-- The local mass of `T⌞dρ` on `U` is at most `c` times that of `T` when the comass of `dρ` is
at most `c` on `U`. -/
theorem localMass_extDerivWedgeDualCLM_le (ρ : C^∞⟮I, M; ℝ⟯)
    (hc : ∀ x ∈ U, ‖mextDeriv (RoughForm.ofFunction I ρ) x‖ ≤ c) :
    localMass (extDerivWedgeDualCLM ρ T) U ≤ localMass T U * c := by
  refine localMass_le_iff.2 fun s hs h₁ ↦ ?_
  rw [extDerivWedgeDualCLM_apply]
  refine eNorm_apply_le_localMass_mul
    ((TestForm.closure_extDerivWedgeCLM_ne_zero_subset ρ s).trans hs) fun x ↦ ?_
  refine (TestForm.norm_formEquiv_extDerivWedgeCLM_le ρ s x).trans ?_
  by_cases hx : x ∈ U
  · simpa using mul_le_mul (hc x hx) (h₁ x) (by positivity) c.coe_nonneg
  · rw [TestForm.norm_formEquiv_eq_zero (not_not.1 fun h ↦ hx (hs (subset_closure h))), mul_zero]
    exact c.coe_nonneg

/-- The mass of `T⌞dρ` is at most `c` times that of `T` when the comass of `dρ` is at most
`c`. -/
theorem mass_extDerivWedgeDualCLM_le (ρ : C^∞⟮I, M; ℝ⟯)
    (hc : ∀ x, ‖mextDeriv (RoughForm.ofFunction I ρ) x‖ ≤ c) :
    mass (extDerivWedgeDualCLM ρ T) ≤ mass T * c := by
  simpa only [localMass_univ] using localMass_extDerivWedgeDualCLM_le (T := T) (U := univ) ρ
    fun x _ ↦ hc x

/-- For a continuous metric, the interior product of a current of locally finite mass with the
differential of a smooth function has locally finite mass. -/
theorem HasLocallyFiniteMass.extDerivWedgeDualCLM
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hT : HasLocallyFiniteMass T) (ρ : C^∞⟮I, M; ℝ⟯) :
    HasLocallyFiniteMass (extDerivWedgeDualCLM ρ T) := by
  refine hasLocallyFiniteMass_iff_localMass_ne_top.2 fun K hK ↦ ?_
  obtain ⟨C, hC⟩ := exists_bound_norm_mextDeriv_ofFunction ρ hK
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (hasLocallyFiniteMass_iff_localMass_ne_top.1 hT
    K hK) ENNReal.coe_ne_top) (localMass_extDerivWedgeDualCLM_le ρ hC)

end Interior

/-! ### Normality of smooth multiples -/

variable [I.Boundaryless] [T2Space M] [LindelofSpace M] {T : Current I M k}

/-- For a continuous metric, the product of a locally normal current with a smooth function is
locally normal. -/
theorem IsLocallyNormal.smulLeftDualCLM
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hT : IsLocallyNormal T) (ρ : C^∞⟮I, M; ℝ⟯) :
    IsLocallyNormal (BundleTest.smulLeftDualCLM ρ T) := by
  cases k with
  | zero =>
    exact isLocallyNormal_finZero_iff.2 ((isLocallyNormal_finZero_iff.1 hT).smulLeftDualCLM ρ)
  | succ k =>
    obtain ⟨h₁, h₂⟩ := isLocallyNormal_succ_iff.1 hT
    refine isLocallyNormal_succ_iff.2 ⟨h₁.smulLeftDualCLM ρ, ?_⟩
    rw [boundaryCLM_smulLeftDualCLM]
    exact (h₂.smulLeftDualCLM ρ).sub (h₁.extDerivWedgeDualCLM ρ)

/-- The product of a normal current with a bounded smooth function whose differential has bounded
comass is normal. -/
theorem IsNormal.smulLeftDualCLM (hT : IsNormal T) {ρ : C^∞⟮I, M; ℝ⟯} {a b : ℝ≥0}
    (ha : ∀ x, |ρ x| ≤ a) (hb : ∀ x, ‖mextDeriv (RoughForm.ofFunction I ρ) x‖ ≤ b) :
    IsNormal (BundleTest.smulLeftDualCLM ρ T) := by
  have hρ {j : ℕ} (S : Current I M j) (hS : mass S ≠ ⊤) :
      mass (BundleTest.smulLeftDualCLM ρ S) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hS ENNReal.coe_ne_top) (mass_smulLeftDualCLM_le ρ ha)
  cases k with
  | zero => exact isNormal_finZero_iff.2 (hρ T (isNormal_finZero_iff.1 hT))
  | succ k =>
    obtain ⟨h₁, h₂⟩ := isNormal_succ_iff.1 hT
    refine isNormal_succ_iff.2 ⟨hρ T h₁, ?_⟩
    rw [boundaryCLM_smulLeftDualCLM]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hρ _ h₂, ?_⟩) mass_sub_le
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top h₁ ENNReal.coe_ne_top)
      (mass_extDerivWedgeDualCLM_le (T := T) ρ hb)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [I.Boundaryless] [T2Space M]
  [LindelofSpace M] in
/-- The product of a current with a compactly supported smooth function has compact support. -/
theorem isCompact_dsupport_smulLeftDualCLM (T : Current I M k) {ρ : C^∞⟮I, M; ℝ⟯}
    (hρ : HasCompactSupport ρ) :
    IsCompact (BundleTest.dsupport (BundleTest.smulLeftDualCLM ρ T)) :=
  hρ.of_isClosed_subset (BundleTest.isClosed_dsupport _)
    ((BundleTest.dsupport_smulLeftDualCLM_subset ρ T).trans inter_subset_right)

/-- For a continuous metric, the product of a locally normal current with a compactly supported
smooth function is normal. -/
theorem IsLocallyNormal.isNormal_smulLeftDualCLM
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hT : IsLocallyNormal T) {ρ : C^∞⟮I, M; ℝ⟯} (hρ : HasCompactSupport ρ) :
    IsNormal (BundleTest.smulLeftDualCLM ρ T) :=
  (hT.smulLeftDualCLM ρ).isNormal (isCompact_dsupport_smulLeftDualCLM T hρ)

/-! ### Compactly supported normal currents -/

section CompactSupport

variable (I M k)

/-- The real vector space of normal `k`-currents on `M` with compact support. -/
def compactlySupportedNormalCurrentSubmodule : Submodule ℝ (Current I M k) where
  carrier := {T | IsNormal T ∧ IsCompact (BundleTest.dsupport T)}
  add_mem' {T S} hT hS := ⟨hT.1.add hS.1, (hT.2.union hS.2).of_isClosed_subset
    (BundleTest.isClosed_dsupport _) (BundleTest.dsupport_add_subset T S)⟩
  zero_mem' := ⟨isNormal_zero, by
    rw [show ⇑(0 : Current I M k) = 0 from rfl, BundleTest.dsupport_zero]
    exact isCompact_empty⟩
  smul_mem' a T hT := ⟨hT.1.smul a, hT.2.of_isClosed_subset (BundleTest.isClosed_dsupport _)
    (BundleTest.dsupport_smul_subset a T)⟩

variable {I M k}

/-- Membership in `TauCeti.Current.compactlySupportedNormalCurrentSubmodule`. -/
@[simp]
theorem mem_compactlySupportedNormalCurrentSubmodule :
    T ∈ compactlySupportedNormalCurrentSubmodule I M k ↔
      IsNormal T ∧ IsCompact (BundleTest.dsupport T) :=
  Iff.rfl

/-- A current with compact support is a compactly supported normal current exactly when it is
locally normal. -/
theorem mem_compactlySupportedNormalCurrentSubmodule_iff_isLocallyNormal :
    T ∈ compactlySupportedNormalCurrentSubmodule I M k ↔
      IsLocallyNormal T ∧ IsCompact (BundleTest.dsupport T) :=
  ⟨fun h ↦ ⟨h.1.isLocallyNormal, h.2⟩, fun h ↦ ⟨h.1.isNormal h.2, h.2⟩⟩

/-- Compactly supported normal currents are normal. -/
theorem compactlySupportedNormalCurrentSubmodule_le_normalCurrentSubmodule :
    compactlySupportedNormalCurrentSubmodule I M k ≤ normalCurrentSubmodule I M k :=
  fun _ hT ↦ mem_normalCurrentSubmodule.2 hT.1

/-- The boundary maps compactly supported normal `(k + 1)`-currents into compactly supported
normal `k`-currents. -/
theorem map_boundaryCLM_compactlySupportedNormalCurrentSubmodule_le :
    (compactlySupportedNormalCurrentSubmodule I M (k + 1)).map
        (boundaryCLM : Current I M (k + 1) →L[ℝ] _).toLinearMap ≤
      compactlySupportedNormalCurrentSubmodule I M k := by
  rintro _ ⟨T, hT, rfl⟩
  exact ⟨hT.1.boundaryCLM, hT.2.of_isClosed_subset (BundleTest.isClosed_dsupport _)
    (dsupport_boundaryCLM_subset T)⟩

/-- For a continuous metric, the product of a locally normal current with a compactly supported
smooth function is a compactly supported normal current. -/
theorem IsLocallyNormal.smulLeftDualCLM_mem_compactlySupportedNormalCurrentSubmodule
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hT : IsLocallyNormal T) {ρ : C^∞⟮I, M; ℝ⟯} (hρ : HasCompactSupport ρ) :
    BundleTest.smulLeftDualCLM ρ T ∈ compactlySupportedNormalCurrentSubmodule I M k :=
  ⟨hT.isNormal_smulLeftDualCLM hρ, isCompact_dsupport_smulLeftDualCLM T hρ⟩

end CompactSupport

end Current

end TauCeti
