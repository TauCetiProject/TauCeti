/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.LineDeriv
public import TauCeti.Analysis.Distribution.Restriction
public import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.CompactSupport
import TauCeti.Analysis.Distribution.TemperedDistribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction

/-!
# Distributions supported at a point

Let `Ω` be an open subset of a finite-dimensional real normed space `E` and let `a ∈ Ω`. A complex
distribution on `Ω` is supported at `a` exactly when it is a finite linear combination of iterated
directional derivatives of the point mass `δ_a`. This is the analogue on `Ω` of the statement for
tempered distributions
(`Distribution.TemperedDistribution.dsupport_subset_singleton_iff_mem_span`), from which it is
deduced: a distribution supported at `a` has compact support, so it extends to a tempered
distribution.

It describes the ambiguity of extending a distribution across a point. Two distributions on `Ω`
agree on `Ω ∖ {a}` exactly when their difference is supported at `a`, that is, when they differ by a
finite linear combination of derivatives of `δ_a`.

## Main results

* `Distribution.restrictCLM_eq_restrictCLM_iff`: two distributions agree on an open set if and only
  if the support of their difference does not meet it.
* `Distribution.restrictCLM_eq_restrictCLM_iff_dsupport_sub_subset`: two distributions agree away
  from `a` if and only if their difference is supported at `a`.
* `Distribution.dsupport_subset_singleton_iff_mem_span`: distributions supported at `a` are the
  finite linear combinations of derivatives of `δ_a`.
* `Distribution.restrictCLM_eq_restrictCLM_iff_sub_mem_span`: two complex distributions agree away
  from `a` if and only if they differ by such a combination.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Section 2.3.
-/

public section

noncomputable section

open Complex LineDeriv Set TopologicalSpace
open scoped Distributions

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω Ω' : Opens E}

section Restriction

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] {n : ℕ∞} {S T : 𝓓'^{n}(Ω, F)}

/-- Two distributions on `Ω` agree on an open subset `Ω'` if and only if the support of their
difference does not meet `Ω'`. -/
theorem restrictCLM_eq_restrictCLM_iff (hΩ' : Ω' ≤ Ω) :
    (restrictCLM S : 𝓓'^{n}(Ω', F)) = restrictCLM T ↔ Disjoint (Ω' : Set E) (dsupport (S - T)) := by
  rw [← isVanishingOn_iff_disjoint_dsupport (S - T) Ω'.isOpen]
  constructor
  · intro h φ hφ
    obtain ⟨ψ, rfl⟩ := TestFunction.exists_monoCLM_eq_of_tsupport_subset ℝ hΩ' hφ
    simpa [sub_eq_zero] using DFunLike.congr_fun h ψ
  · intro h
    ext φ
    have hφ : tsupport (TestFunction.monoCLM ℝ φ : 𝓓^{n}(Ω, ℝ)) ⊆ Ω' := by
      rw [TestFunction.coe_monoCLM_of_le le_rfl hΩ']
      exact φ.tsupport_subset
    simpa [sub_eq_zero] using h _ hφ

/-- **The ambiguity of an extension across a point.** Two distributions on `Ω` agree away from the
point `a` if and only if their difference is supported at `a`. -/
theorem restrictCLM_eq_restrictCLM_iff_dsupport_sub_subset {a : E}
    (hΩ' : (Ω' : Set E) = (Ω : Set E) \ {a}) :
    (restrictCLM S : 𝓓'^{n}(Ω', F)) = restrictCLM T ↔ dsupport (S - T) ⊆ {a} := by
  have hle : Ω' ≤ Ω := fun x hx ↦ (hΩ'.subset hx).1
  rw [restrictCLM_eq_restrictCLM_iff hle]
  refine ⟨fun h ↦ ?_, fun h ↦ disjoint_left.2 fun x hx hxs ↦ (hΩ'.subset hx).2 (h hxs)⟩
  -- A test function on `Ω` supported off `a` is supported in `Ω'`.
  have hvan : IsVanishingOn (S - T) {a}ᶜ := fun φ hφ ↦
    (isVanishingOn_iff_disjoint_dsupport (S - T) Ω'.isOpen).2 h φ
      (hΩ' ▸ fun x hx ↦ ⟨φ.tsupport_subset hx, hφ hx⟩)
  exact disjoint_compl_left_iff_subset.1 (hvan.disjoint_dsupport isOpen_compl_singleton)

end Restriction

section PointSupport

variable [FiniteDimensional ℝ E]

/-- **Distributions supported at a point.** A complex distribution on `Ω` is supported at the point
`a ∈ Ω` if and only if it is a finite linear combination of iterated directional derivatives of the
point mass at `a`. -/
theorem dsupport_subset_singleton_iff_mem_span {T : 𝓓'(Ω, ℂ)} {a : E} (ha : a ∈ Ω) :
    dsupport T ⊆ {a} ↔ T ∈ Submodule.span ℂ
      (⋃ m : ℕ, range fun v : Fin m → E ↦ ∂^{v} (mapCLM ofRealCLM (delta a) : 𝓓'(Ω, ℂ))) := by
  constructor
  · intro hT
    have hcomp : IsCompact (dsupport T) :=
      isCompact_singleton.of_isClosed_subset isClosed_dsupport hT
    have hvan : IsVanishingOn T.toTemperedDistribution {a}ᶜ := fun f hf ↦
      T.toTemperedDistribution_apply_eq_zero <| by
        have h : f =ᶠ[nhds a] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 (subset_compl_singleton_iff.1 hf)
        exact Filter.Eventually.filter_mono
          ((nhdsSet_mono hT).trans_eq nhdsSet_singleton) h
    have hmem := TemperedDistribution.dsupport_subset_singleton_iff_mem_span.1
      (disjoint_compl_left_iff_subset.1 (hvan.disjoint_dsupport isOpen_compl_singleton))
    rw [← T.toDistribution_toTemperedDistribution hcomp (hT.trans (singleton_subset_iff.2 ha))]
    refine (Submodule.map_span_le (_root_.TemperedDistribution.toDistribution Ω) _ _).2 ?_
      (Submodule.mem_map_of_mem hmem)
    rintro _ hS
    obtain ⟨m, ⟨v, c⟩, rfl⟩ := mem_iUnion.1 hS
    beta_reduce
    rw [PointwiseConvergenceCLM.postcomp_toSpanSingleton_eq_smul, map_smul,
      _root_.TemperedDistribution.toDistribution_iteratedLineDerivOp,
      _root_.TemperedDistribution.toDistribution_delta]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_iUnion.2 ⟨m, v, rfl⟩))
  · intro hT
    have hvan : IsVanishingOn T {a}ᶜ := by
      induction hT using Submodule.span_induction with
      | mem S hS =>
        obtain ⟨m, v, rfl⟩ := mem_iUnion.1 hS
        intro φ hφ
        beta_reduce
        rw [← _root_.TemperedDistribution.toDistribution_delta,
          ← _root_.TemperedDistribution.toDistribution_iteratedLineDerivOp]
        refine map_eq_zero_of_disjoint_dsupport _ (disjoint_left.2 fun x hx hxs ↦ hφ hx ?_)
        have h := (TemperedDistribution.IsVanishingOn.iteratedLineDerivOp
          (_root_.TemperedDistribution.isVanishingOn_delta a) v).disjoint_dsupport
            isOpen_compl_singleton
        exact disjoint_compl_left_iff_subset.1 h
          (_root_.TemperedDistribution.dsupport_toDistribution_subset _ hxs)
      | zero => intro φ _; simp
      | add S S' _ _ hS hS' => intro φ hφ; simp [hS φ hφ, hS' φ hφ]
      | smul c S _ hS => intro φ hφ; simp [hS φ hφ]
    exact disjoint_compl_left_iff_subset.1 (hvan.disjoint_dsupport isOpen_compl_singleton)

/-- **The extensions of a distribution across a point.** Two complex distributions on `Ω` agree
away from `a ∈ Ω` if and only if they differ by a finite linear combination of iterated directional
derivatives of the point mass at `a`. -/
theorem restrictCLM_eq_restrictCLM_iff_sub_mem_span {S T : 𝓓'(Ω, ℂ)} {a : E} (ha : a ∈ Ω)
    (hΩ' : (Ω' : Set E) = (Ω : Set E) \ {a}) :
    (restrictCLM S : 𝓓'(Ω', ℂ)) = restrictCLM T ↔ S - T ∈ Submodule.span ℂ
      (⋃ m : ℕ, range fun v : Fin m → E ↦ ∂^{v} (mapCLM ofRealCLM (delta a) : 𝓓'(Ω, ℂ))) := by
  rw [restrictCLM_eq_restrictCLM_iff_dsupport_sub_subset hΩ',
    dsupport_subset_singleton_iff_mem_span ha]

end PointSupport

end Distribution
