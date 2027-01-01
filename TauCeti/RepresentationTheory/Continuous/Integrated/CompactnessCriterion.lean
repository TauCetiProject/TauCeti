/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Cofinite
public import TauCeti.RepresentationTheory.Continuous.Integrated.LocallyConstant
public import TauCeti.RepresentationTheory.HeckeAlgebra.Convolution

/-!
# Compactness of a group from the action of functions of a fixed level

Let `J` be a compact open subgroup of a Hausdorff topological group `G`, and let `(πᵢ)` be strongly
continuous representations of `G` on Banach spaces. A locally constant function `f` with compact
support acts by `πᵢ(f) v = ∫ g, f g • πᵢ g v ∂m`, for a fixed Haar measure `m` on `G`. Suppose that
only finitely many `πᵢ` have nonzero vectors fixed by `J`, and that these vectors form
finite-dimensional spaces. The `J`-bi-invariant functions with compact support act on these spaces
of fixed vectors, and such a function acts by zero in `πᵢ` if it acts by zero on the fixed vectors
of `πᵢ`. Hence the `J`-bi-invariant functions that act by zero in every `πᵢ` form a subspace of
finite codimension. If this subspace is zero, then there are only finitely many double cosets of
`J`, and `G` is compact.

## Main results

* `ContRepresentation.coFG_iInf_ker_comp_subtype`: the `J`-bi-invariant functions that act by zero
  in every `πᵢ` form a subspace of finite codimension.
* `ContRepresentation.compactSpace_of_finite_setOf_invariants_ne_bot`: if no nonzero
  `J`-bi-invariant function acts by zero in every `πᵢ`, then `G` is compact.
-/

public section

open LocallyConstant MeasureTheory Subgroup.HeckeFunctionAlgebra TauCeti

namespace ContRepresentation

variable {𝕜 G ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, NormedSpace 𝕜 (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, CompleteSpace (V i)]
  (m : Measure G) [m.IsHaarMeasure] {J : OpenSubgroup G} (hJ : IsCompact (J : Set G))
  {π : ∀ i, ContRepresentation 𝕜 G (V i)} (hπ : ∀ i v, Continuous fun g ↦ π i g v)

/-- For a Haar measure, the `J`-bi-invariant functions that act by zero in a representation form a
subspace of finite codimension, if the vectors fixed by `J` form a finite-dimensional space `W`:
such a function acts by zero if it acts by zero on `W`, and it maps `W` to itself. -/
private theorem coFG_ker_comp_subtype (i : ι)
    [FiniteDimensional 𝕜 ((π i).restrict (J : Subgroup G).subtype).invariants] :
    Submodule.CoFG (M := LinearMap.range (toCompactlySupported (A := 𝕜) J hJ))
      (LinearMap.ker (locallyConstantIntegratedOperator (π i) (hπ i) m ∘ₗ
        Submodule.subtype _)) := by
  have hJu := HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply 𝕜 m J hJ
  have hP := isProj_locallyConstantIntegratedOperator_normalizedIndicator (π i) (hπ i) m hJu
  set B := LinearMap.range (toCompactlySupported (A := 𝕜) J hJ)
  have hB (f : B) := (mem_range_toCompactlySupported_iff J hJ _).1 f.property
  have hr (f : B) := locallyConstantIntegratedOperator_comp_normalizedIndicator (π i) (hπ i) m hJu
    (hB f).2
  set W := ((π i).restrict (J : Subgroup G).subtype).invariants
  set Φ := locallyConstantIntegratedOperator (π i) (hπ i) m ∘ₗ B.subtype
  have hmem f v : Φ f v ∈ W :=
    locallyConstantIntegratedOperator_apply_mem_invariants (π i) (hπ i) m (hB f).1 v
  let F : B →ₗ[𝕜] W →ₗ[𝕜] W :=
    { toFun f := (Φ f).toLinearMap.restrict fun v _ ↦ hmem f v
      map_add' f f' := by ext; simp
      map_smul' c f := by ext; simp }
  refine (Submodule.CoFG.ker F).of_le fun f hf ↦ ?_
  rw [LinearMap.mem_ker] at hf ⊢
  ext v
  have h0 := congr(($hf ⟨_, hP.map_mem v⟩ : V i))
  exact congr($(hr f) v).symm.trans (by simpa [F, Φ] using h0)

/-- For a Haar measure, the `J`-bi-invariant functions that act by zero in every `πᵢ` form a
subspace of finite codimension, if only finitely many `πᵢ` have nonzero vectors fixed by `J` and
these vectors form finite-dimensional spaces. -/
theorem coFG_iInf_ker_comp_subtype
    (hfd : ∀ i, FiniteDimensional 𝕜 ((π i).restrict (J : Subgroup G).subtype).invariants)
    (hfin : {i | ((π i).restrict (J : Subgroup G).subtype).invariants ≠ ⊥}.Finite) :
    Submodule.CoFG (M := LinearMap.range (toCompactlySupported (A := 𝕜) J hJ))
      (⨅ i, LinearMap.ker (locallyConstantIntegratedOperator (π i) (hπ i) m ∘ₗ
        Submodule.subtype _)) := by
  refine (Submodule.CoFG.sInf_of_finite (hfin.image fun i ↦ LinearMap.ker
    (locallyConstantIntegratedOperator (π i) (hπ i) m ∘ₗ Submodule.subtype _)) ?_).of_le
      (le_iInf fun i ↦ ?_)
  · rintro _ ⟨i, -, rfl⟩
    exact coFG_ker_comp_subtype m hJ hπ i
  by_cases hi : ((π i).restrict (J : Subgroup G).subtype).invariants = ⊥
  · refine le_top.trans_eq (LinearMap.ker_eq_top.2 (LinearMap.ext fun f ↦ ?_)).symm
    ext v
    have h := locallyConstantIntegratedOperator_apply_mem_invariants (π i) (hπ i) m
      ((mem_range_toCompactlySupported_iff J hJ _).1 f.property).1 v
    rw [hi, Submodule.mem_bot] at h
    simpa using h
  · exact sInf_le ⟨i, hi, rfl⟩

include hJ in
/-- **A compactness criterion.** Let `J` be a compact open subgroup of `G`, and let `(πᵢ)` be
strongly continuous representations on Banach spaces, of which only finitely many have nonzero
vectors fixed by `J`, and these vectors form finite-dimensional spaces. If no nonzero
`J`-bi-invariant function acts by zero in every `πᵢ`, for a Haar measure on `G`, then `G` is
compact. -/
theorem compactSpace_of_finite_setOf_invariants_ne_bot
    (hfd : ∀ i, FiniteDimensional 𝕜 ((π i).restrict (J : Subgroup G).subtype).invariants)
    (hfin : {i | ((π i).restrict (J : Subgroup G).subtype).invariants ≠ ⊥}.Finite)
    (hinj : ∀ f : compactlySupported 𝕜 G 𝕜,
      (∀ u ∈ J, ∀ x, (f : LocallyConstant G 𝕜) (u * x) = (f : LocallyConstant G 𝕜) x) →
      (∀ u ∈ J, ∀ x, (f : LocallyConstant G 𝕜) (x * u) = (f : LocallyConstant G 𝕜) x) →
      (∀ i, locallyConstantIntegratedOperator (π i) (hπ i) m f = 0) → f = 0) :
    CompactSpace G := by
  have := (Module.Finite.iff_cofg_bot 𝕜 _).1
    ((coFG_iInf_ker_comp_subtype m hJ hπ hfd hfin).of_le fun f hf ↦ by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at hf
      obtain ⟨hl, hr⟩ := (mem_range_toCompactlySupported_iff J hJ _).1 f.property
      exact (Submodule.mem_bot 𝕜).2 (Subtype.ext (hinj f hl hr hf)))
  exact compactSpace_of_finite_range_toCompactlySupported 𝕜 J hJ

end ContRepresentation
