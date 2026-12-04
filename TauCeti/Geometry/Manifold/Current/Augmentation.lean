/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Boundary
public import TauCeti.Geometry.Manifold.Current.Dirac
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# The augmentation of a compactly supported zero-current

On a manifold `M` a compactly supported smooth function `χ` defines a test zero-form
(`TauCeti.TestForm.ofFunction`). The constant function `1` is not a test form on a noncompact
manifold, so a zero-current `T` is evaluated on the constant only through a cutoff: if `χ` has
compact support and equals one near the support of `T`, then `T χ` does not depend on `χ`
(`TauCeti.Current.augmentation_eq`). Such a cutoff exists exactly when the support of `T` is
compact, and the common value is the *augmentation* `TauCeti.Current.augmentation T`; it is the
junk value zero when the support is not compact. The augmentation is homogeneous, additive on
compactly supported zero-currents, the point current has augmentation one, and the boundary of a
compactly supported one-current has augmentation zero (`TauCeti.Current.augmentation_boundaryCLM`),
since `dχ` vanishes where `χ` is constant. On a Riemannian manifold the augmentation is bounded by
the mass (`TauCeti.Current.enorm_augmentation_le_mass`).

This is the manifold counterpart of `Distribution.augmentation` on open subsets of a normed space
(`TauCeti/Analysis/Distribution/Support.lean`).

## Main declarations

* `TauCeti.Current.augmentation`, `TauCeti.Current.augmentation_eq`: the augmentation and its
  independence of the cutoff.
* `TauCeti.Current.augmentation_add`, `TauCeti.Current.augmentation_smul`,
  `TauCeti.Current.augmentation_neg`, `TauCeti.Current.augmentation_sub`,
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
  obtain ⟨χ, hχ, h₁⟩ := (isCompact_empty (X := M)).exists_contMDiffMap_one_nhds_hasCompactSupport I
  rw [augmentation_eq 0 hχ (by rwa [dsupport_zero]), zero_apply]

/-- The augmentation is additive on compactly supported zero-currents. -/
theorem augmentation_add (hT : IsCompact (BundleTest.dsupport T))
    (hS : IsCompact (BundleTest.dsupport S)) :
    augmentation (T + S) = augmentation T + augmentation S := by
  obtain ⟨χ, hχ, h₁⟩ := (hT.union hS).exists_contMDiffMap_one_nhds_hasCompactSupport I
  rw [augmentation_eq (T + S) hχ (h₁.filter_mono (nhdsSet_mono (dsupport_add_subset T S))),
    augmentation_eq T hχ (h₁.filter_mono (nhdsSet_mono subset_union_left)),
    augmentation_eq S hχ (h₁.filter_mono (nhdsSet_mono subset_union_right)), add_apply]

/-- The augmentation is homogeneous. -/
@[simp]
theorem augmentation_smul (T : Current I M 0) (a : ℝ) :
    augmentation (a • T) = a * augmentation T := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul, augmentation_zero, zero_mul]
  by_cases hT : IsCompact (BundleTest.dsupport T)
  · obtain ⟨χ, hχ, h₁⟩ := hT.exists_contMDiffMap_one_nhds_hasCompactSupport I
    rw [augmentation_eq (a • T) hχ (h₁.filter_mono (nhdsSet_mono (dsupport_smul_subset a T))),
      augmentation_eq T hχ h₁, smul_apply, smul_eq_mul]
  · have hTa : ¬IsCompact (BundleTest.dsupport (a • T)) := fun h ↦ hT <| by
      rw [← inv_smul_smul₀ ha T]
      exact h.of_isClosed_subset (BundleTest.isClosed_dsupport _) (dsupport_smul_subset a⁻¹ (a • T))
    rw [augmentation_of_not_isCompact hT, augmentation_of_not_isCompact hTa, mul_zero]

/-- The augmentation commutes with negation. -/
@[simp]
theorem augmentation_neg (T : Current I M 0) : augmentation (-T) = -augmentation T := by
  rw [← neg_one_smul ℝ T, augmentation_smul, neg_one_mul]

/-- The augmentation is subtractive on compactly supported zero-currents. -/
theorem augmentation_sub (hT : IsCompact (BundleTest.dsupport T))
    (hS : IsCompact (BundleTest.dsupport S)) :
    augmentation (T - S) = augmentation T - augmentation S := by
  have hS' : IsCompact (BundleTest.dsupport (-S)) := by
    rw [← neg_one_smul ℝ S]
    exact hS.of_isClosed_subset (BundleTest.isClosed_dsupport _) (dsupport_smul_subset _ S)
  rw [sub_eq_add_neg, augmentation_add hT hS', augmentation_neg, ← sub_eq_add_neg]

/-- The unit point current has augmentation one. -/
@[simp]
theorem augmentation_dirac (x : M) : augmentation (dirac (I := I) x) = 1 := by
  obtain ⟨χ, hχ, h₁⟩ :=
    (isCompact_singleton (x := x)).exists_contMDiffMap_one_nhds_hasCompactSupport I
  rw [augmentation_eq _ hχ (by rwa [dsupport_dirac]), dirac_apply,
    TestForm.formEquiv_ofFunction_apply, h₁.self_of_nhdsSet x rfl]

/-- On a Riemannian manifold the augmentation of a zero-current is bounded by its mass: a cutoff
with values in `[0, 1]` has comass at most one. -/
theorem enorm_augmentation_le_mass [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (T : Current I M 0) : ‖augmentation T‖ₑ ≤ mass T := by
  by_cases hT : IsCompact (BundleTest.dsupport T)
  · obtain ⟨σ, hσ, h₁, hχ, -, h01⟩ :=
      hT.exists_contMDiff_one_nhds_tsupport_subset I isOpen_univ (subset_univ _)
    obtain ⟨χ, rfl⟩ : ∃ χ : C^∞⟮I, M; ℝ⟯, ⇑χ = σ := ⟨⟨σ, hσ⟩, rfl⟩
    rw [augmentation_eq T hχ h₁]
    refine eNorm_apply_le_mass fun y ↦ ?_
    rw [TestForm.norm_formEquiv_ofFunction, abs_of_nonneg (h01 y).1]
    exact (h01 y).2
  · simp [augmentation_of_not_isCompact hT]

variable [I.Boundaryless] [LindelofSpace M]

/-- The boundary of a compactly supported one-current has augmentation zero: on a cutoff `χ`
equal to one near its support, `∂T χ = T (dχ)` and `dχ` vanishes near the support. -/
theorem augmentation_boundaryCLM {T : Current I M 1} (hT : IsCompact (BundleTest.dsupport T)) :
    augmentation (boundaryCLM T) = 0 := by
  obtain ⟨χ, hχ, h₁⟩ := hT.exists_contMDiffMap_one_nhds_hasCompactSupport I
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
