/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Boundary
public import TauCeti.Geometry.Manifold.Current.Dirac
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# The augmentation of a compactly supported zero-current

On a manifold `M` a compactly supported smooth function `χ` defines a test zero-form
(`TauCeti.TestForm.ofFunction`). The constant function `1` is not a test form on a noncompact
manifold, so a zero-current `T` is evaluated on the constant only through a cutoff: if `χ` has
compact support and equals one near the support of `T`, then `T χ` does not depend on `χ`
(`TauCeti.Current.augmentation_eq`). Such a cutoff exists exactly when the support of `T` is
compact, and the common value is the *augmentation* `TauCeti.Current.augmentation T`; it is the
junk value zero when the support is not compact. The augmentation is additive and homogeneous on
compactly supported zero-currents, the point current has augmentation one, and the boundary of a
compactly supported one-current has augmentation zero (`TauCeti.Current.augmentation_boundaryCLM`),
since `dχ` vanishes where `χ` is constant. On a Riemannian manifold the augmentation is bounded by
the mass (`TauCeti.Current.enorm_augmentation_le_mass`).

This is the manifold counterpart of `Distribution.augmentation` on open subsets of a normed space
(`TauCeti/Analysis/Distribution/Support.lean`).

## Main declarations

* `TauCeti.TestForm.ofFunction`: the test zero-form of a compactly supported smooth function.
* `TauCeti.Current.augmentation`, `TauCeti.Current.augmentation_eq`: the augmentation and its
  independence of the cutoff.
* `TauCeti.Current.augmentation_add`, `TauCeti.Current.augmentation_smul`,
  `TauCeti.Current.augmentation_dirac`, `TauCeti.Current.augmentation_boundaryCLM`,
  `TauCeti.Current.enorm_augmentation_le_mass`.
* `TauCeti.Current.boundaryCLM_ne_dirac`: a point current bounds no compactly supported
  one-current.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (the augmentation of zero-dimensional
  currents).
-/

public noncomputable section

open Bundle Set Filter Topology
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

namespace TestForm

/-- The test zero-form of a compactly supported smooth function `χ`: its zero-form at `x` is the
constant `χ x`. -/
def ofFunction (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) : TestForm I M 0 :=
  formEquiv.symm <| BundleTest.ofCompactlySupported I _ _
    ⟨χ • (SmoothForm.ofFunction (I := I) (1 : C^∞⟮I, M; ℝ⟯)).toContMDiffSection,
      ContMDiffSection.smul_function_mem_compactlySupported_of_hasCompactSupport χ hχ _⟩

/-- The zero-form of `TauCeti.TestForm.ofFunction χ` at `x` is the constant `χ x`. -/
theorem formEquiv_ofFunction (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) (x : M) :
    formEquiv (ofFunction χ hχ) x =
      χ x • ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (1 : ℝ) := by
  simp only [ofFunction, ContinuousLinearEquiv.apply_symm_apply,
    BundleTest.coe_ofCompactlySupported, ContMDiffSection.smul_apply,
    SmoothForm.toContMDiffSection_apply, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply_eq_constOfIsEmpty]
  simp only [ContMDiffMap.coe_one, Pi.one_apply]

/-- The zero-form of `TauCeti.TestForm.ofFunction χ` evaluates to `χ`. -/
@[simp]
theorem formEquiv_ofFunction_apply (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) (x : M)
    (v : Fin 0 → TangentSpace I x) : formEquiv (ofFunction χ hχ) x v = χ x := by
  simp [formEquiv_ofFunction]

/-- Two test zero-forms of functions agree at a point where the functions agree. -/
theorem ofFunction_apply_eq {χ ψ : C^∞⟮I, M; ℝ⟯} (hχ : HasCompactSupport χ)
    (hψ : HasCompactSupport ψ) {x : M} (h : χ x = ψ x) :
    ofFunction χ hχ x = ofFunction ψ hψ x := by
  rw [← formDensityDoubleDualEquiv_formEquiv_apply, formEquiv_ofFunction, h,
    ← formEquiv_ofFunction ψ hψ, formDensityDoubleDualEquiv_formEquiv_apply]

variable [I.Boundaryless] [T2Space M] [LindelofSpace M]

/-- The exterior derivative of the test zero-form of `χ` vanishes where `χ` is locally
constant. -/
theorem extDerivCLM_ofFunction_apply_eq_zero {χ : C^∞⟮I, M; ℝ⟯} (hχ : HasCompactSupport χ)
    {x : M} {r : ℝ} (h : ⇑χ =ᶠ[𝓝 x] fun _ ↦ r) : extDerivCLM (ofFunction χ hχ) x = 0 := by
  rw [← formEquiv_apply_eq_zero_iff, formEquiv_extDerivCLM_apply]
  have hform : ⇑(formEquiv (ofFunction χ hχ)) = RoughForm.ofFunction I χ := by
    funext y
    ext v
    rw [formEquiv_ofFunction_apply, RoughForm.ofFunction_apply]
  rw [hform]
  exact mextDeriv_ofFunction_eq_zero_of_eventuallyEq_const h

end TestForm

namespace Current

variable [T2Space M] {T S : Current I M 0}

open scoped Classical in
/-- The **augmentation** of a zero-current `T`: its value `T χ` on a compactly supported smooth
cutoff `χ` equal to one near the support of `T`. It does not depend on `χ`
(`TauCeti.Current.augmentation_eq`); such a `χ` exists exactly when the support is compact, and
the augmentation is zero otherwise. -/
def augmentation (T : Current I M 0) : ℝ :=
  if h : ∃ χ : C^∞⟮I, M; ℝ⟯, ∃ _ : HasCompactSupport χ,
      ∀ᶠ x in 𝓝ˢ (BundleTest.dsupport T), χ x = 1 then
    T (TestForm.ofFunction h.choose h.choose_spec.choose)
  else 0

/-- **Independence of the cutoff**: the augmentation is the value on any compactly supported
smooth function equal to one near the support. -/
theorem augmentation_eq (T : Current I M 0) {χ : C^∞⟮I, M; ℝ⟯} (hχ : HasCompactSupport χ)
    (h₁ : ∀ᶠ x in 𝓝ˢ (BundleTest.dsupport T), χ x = 1) :
    augmentation T = T (TestForm.ofFunction χ hχ) := by
  have h : ∃ χ : C^∞⟮I, M; ℝ⟯, ∃ hχ : HasCompactSupport χ,
      ∀ᶠ x in 𝓝ˢ (BundleTest.dsupport T), χ x = 1 := ⟨χ, hχ, h₁⟩
  rw [augmentation, dite_eq_left h]
  refine BundleTest.map_eq_map_of_eventuallyEq T ?_
  filter_upwards [h.choose_spec.choose_spec, h₁] with x hx₁ hx₂
  exact TestForm.ofFunction_apply_eq _ _ (hx₁.trans hx₂.symm)

/-- A compactly supported cutoff equal to one near a compact set. -/
theorem exists_hasCompactSupport_eventually_eq_one {K : Set M} (hK : IsCompact K) :
    ∃ χ : C^∞⟮I, M; ℝ⟯, HasCompactSupport χ ∧ (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ ∀ x, χ x ∈ Icc 0 1 := by
  obtain ⟨σ, hσ, h₁, hc, -, h01⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset I isOpen_univ (subset_univ K)
  exact ⟨⟨σ, hσ⟩, hc, h₁, h01⟩

omit [T2Space M] in
/-- A zero-current whose support is not compact has augmentation zero. -/
theorem augmentation_of_not_isCompact (hT : ¬IsCompact (BundleTest.dsupport T)) :
    augmentation T = 0 := by
  rw [augmentation, dite_eq_right]
  rintro ⟨χ, hχ, h₁⟩
  refine hT (hχ.of_isClosed_subset (BundleTest.isClosed_dsupport _) fun x hx ↦ ?_)
  exact subset_tsupport _ (by simp [h₁.self_of_nhdsSet x hx])

/-- The zero current has augmentation zero. -/
@[simp]
theorem augmentation_zero : augmentation (0 : Current I M 0) = 0 := by
  obtain ⟨χ, hχ, h₁, -⟩ := exists_hasCompactSupport_eventually_eq_one (I := I)
    (isCompact_empty : IsCompact (∅ : Set M))
  rw [augmentation_eq 0 hχ (by
    rw [show ⇑(0 : Current I M 0) = 0 from rfl, BundleTest.dsupport_zero]
    exact h₁)]
  rfl

/-- The augmentation is additive on compactly supported zero-currents. -/
theorem augmentation_add (hT : IsCompact (BundleTest.dsupport T))
    (hS : IsCompact (BundleTest.dsupport S)) :
    augmentation (T + S) = augmentation T + augmentation S := by
  obtain ⟨χ, hχ, h₁, -⟩ := exists_hasCompactSupport_eventually_eq_one (I := I) (hT.union hS)
  rw [augmentation_eq (T + S) hχ (h₁.filter_mono (nhdsSet_mono
      (BundleTest.dsupport_add_subset T S))),
    augmentation_eq T hχ (h₁.filter_mono (nhdsSet_mono subset_union_left)),
    augmentation_eq S hχ (h₁.filter_mono (nhdsSet_mono subset_union_right))]
  rfl

/-- The augmentation is homogeneous on compactly supported zero-currents. -/
theorem augmentation_smul (hT : IsCompact (BundleTest.dsupport T)) (a : ℝ) :
    augmentation (a • T) = a * augmentation T := by
  obtain ⟨χ, hχ, h₁, -⟩ := exists_hasCompactSupport_eventually_eq_one (I := I) hT
  rw [augmentation_eq (a • T) hχ (h₁.filter_mono (nhdsSet_mono
      (BundleTest.dsupport_smul_subset a T))), augmentation_eq T hχ h₁]
  rfl

/-- The unit point current has augmentation one. -/
@[simp]
theorem augmentation_dirac (x : M) : augmentation (dirac (I := I) x) = 1 := by
  obtain ⟨χ, hχ, h₁, -⟩ :=
    exists_hasCompactSupport_eventually_eq_one (I := I) (isCompact_singleton : IsCompact {x})
  rw [augmentation_eq _ hχ (by rwa [dsupport_dirac]), dirac_apply,
    TestForm.formEquiv_ofFunction_apply, h₁.self_of_nhdsSet x rfl]

/-- On a Riemannian manifold the augmentation of a zero-current is bounded by its mass: a cutoff
with values in `[0, 1]` has comass at most one. -/
theorem enorm_augmentation_le_mass [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (T : Current I M 0) : ‖augmentation T‖ₑ ≤ mass T := by
  by_cases hT : IsCompact (BundleTest.dsupport T)
  · obtain ⟨χ, hχ, h₁, h01⟩ := exists_hasCompactSupport_eventually_eq_one (I := I) hT
    rw [augmentation_eq T hχ h₁]
    refine eNorm_apply_le_mass fun y ↦ ?_
    rw [TestForm.formEquiv_ofFunction, norm_smul_of_nonneg (h01 y).1
      (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (1 : ℝ)),
      ContinuousAlternatingMap.norm_constOfIsEmpty, norm_one, mul_one]
    exact (h01 y).2
  · simp [augmentation_of_not_isCompact hT]

variable [I.Boundaryless] [LindelofSpace M]

/-- The boundary of a compactly supported one-current has augmentation zero: on a cutoff `χ`
equal to one near its support, `∂T χ = T (dχ)` and `dχ` vanishes near the support. -/
theorem augmentation_boundaryCLM {T : Current I M 1} (hT : IsCompact (BundleTest.dsupport T)) :
    augmentation (boundaryCLM T) = 0 := by
  obtain ⟨χ, hχ, h₁, -⟩ := exists_hasCompactSupport_eventually_eq_one (I := I) hT
  rw [augmentation_eq _ hχ (h₁.filter_mono (nhdsSet_mono (dsupport_boundaryCLM_subset T))),
    boundaryCLM_apply, BundleTest.map_eq_map_of_eventuallyEq T (t := 0), map_zero]
  obtain ⟨U, hU, hTU, hχU⟩ := mem_nhdsSet_iff_exists.1 h₁
  filter_upwards [hU.mem_nhdsSet.2 hTU] with x hx
  exact TestForm.extDerivCLM_ofFunction_apply_eq_zero hχ
    (eventually_of_mem (hU.mem_nhds hx) hχU)

/-- A point current is not the boundary of a compactly supported one-current, since their
augmentations differ. -/
theorem boundaryCLM_ne_dirac {T : Current I M 1} (hT : IsCompact (BundleTest.dsupport T))
    (x : M) : boundaryCLM T ≠ dirac x := fun h ↦ by
  simpa [h] using augmentation_boundaryCLM hT

end Current

end TauCeti
