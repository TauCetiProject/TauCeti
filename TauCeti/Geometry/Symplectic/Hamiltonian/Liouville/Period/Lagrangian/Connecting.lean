/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.CechClass
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ShortExact

/-!
# The Lagrangian class under the connecting map `H¹(B; Z¹/Λ) → H²(B; Λ)`

Let `σ` be a symplectic form on a Hausdorff manifold `M` with finite-dimensional boundaryless
model `I`, let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
over a paracompact base, with period lattice `Λ_b ⊆ T*_b B`, and let `[t] ∈ H¹(B; Z¹/Λ)` be its
Lagrangian class (`IsLagrangianTorusFibration.lagrangianClass`), the class of the torsor cocycle
`s_j = s_i + t_ij` of local Lagrangian sections. The short exact sequence of sheaves
`0 → Λ → Z¹ → Z¹/Λ → 0` (`TauCeti.formModSequence_shortExact`) has a connecting map
`δ : H¹(B; Z¹/Λ) → H²(B; Λ)`, and `δ[t]` is the class with coefficients in the period lattice
attached to `π` through this sequence.

Over a σ-compact base, such as a Hausdorff second-countable one, the class `δ[t]` is exactly the
obstruction to a smooth section of `π`
(`IsLagrangianTorusFibration.exists_section_iff_cechCohomologyδ_lagrangianClass_eq_zero`).

* If `π` has a smooth section `s₀`, then `δ[t] = 0`
  (`IsLagrangianTorusFibration.cechCohomologyδ_lagrangianClass_eq_zero_of_section`): the
  Lagrangian class is then the class `[s₀^* σ]_Λ` of a closed two-form
  (`IsLagrangianTorusFibration.lagrangianClass_eq_primitiveCechClass`), and the connecting map
  kills the classes of closed two-forms (`TauCeti.cechCohomologyδ_primitiveCechClass`).
* Conversely, over a σ-compact base, if `δ[t] = 0`, exactness of the long exact sequence makes
  `[t]` the image of a class of `H¹(B; Z¹)`, which is the class of a closed two-form `η` by the
  Čech–de Rham isomorphism `H²_dR(B) ≅ H¹(B; Z¹)` (`TauCeti.deRhamCohomologyTwoEquivCech`).
  Then `[t] = [η]_Λ`, and the torsor cocycle of local Lagrangian sections differs from the
  primitive cocycle of `η` by a coboundary, which glues local sections into a smooth section `s₀`
  with `s₀^* σ = η`
  (`IsLagrangianTorusFibration.exists_mpullback_eq_iff_lagrangianClass_eq_primitiveCechClass`).

The comparison of `δ[t]` with the topological Chern class of `π` in `H²(B; Λ)`, the class `-δ[t']`
of the transition cocycle `t'` of smooth local sections in `Ω¹/Λ`, is
`IsLagrangianTorusFibration.cechCohomology_map_cechCohomologyδ_lagrangianClass_eq_neg_chernClass` in
`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.ChernClass`.

The connecting map of Čech cohomology is available for sheaves of modules over a ring in the
universe of the space, so for these sheaves of `ℤ`-modules `B` and its model space live in `Type`.

## Main results

* `IsLagrangianTorusFibration.cechCohomologyδ_lagrangianClass_eq_zero_of_section`: over a
  paracompact base, `δ[t] = 0` when `π` has a smooth section.
* `IsLagrangianTorusFibration.exists_section_iff_cechCohomologyδ_lagrangianClass_eq_zero`: over a
  σ-compact base, `π` has a smooth section exactly when `δ[t] = 0`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2.
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3.
* R. Sjamaar, *Hans Duistermaat's contributions to Poisson geometry*, Bull. Braz. Math. Soc. 42
  (2011), 783–803, Section 2.
-/

public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

variable {E H M H' : Type*} {F : Type} {B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  [T2Space M] [I.Boundaryless]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-- **The connecting map kills the Lagrangian class of a fibration with a section.** If a regular
Lagrangian torus fibration `π` over a paracompact base has a smooth section `s₀`, the image of its
Lagrangian class under the connecting map `H¹(B; Z¹/Λ) → H²(B; Λ)` vanishes: the Lagrangian class
is the class of the closed two-form `s₀^* σ`. -/
theorem cechCohomologyδ_lagrangianClass_eq_zero_of_section [ParacompactSpace B]
    {s₀ : B → M} (hs₀ : ∀ b, π (s₀ b) = b)
    (hs₀m : ContMDiff J I ∞ s₀) :
    letI := h.t2Space_base
    (formModSequence_shortExact J (closedAtForms J 1) (h.periodLatticeFamily hσc)).cechCohomologyδ 1
      (h.lagrangianClass hσc) = 0 := by
  have := h.t2Space_base
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b⟩⟩
  · rw [h.lagrangianClass_eq_zero_of_isEmpty hσc]
    exact map_zero _
  have := h.finiteDimensional_base b
  exact (h.lagrangianClass_eq_primitiveCechClass hσc hs₀ hs₀m).symm ▸
    cechCohomologyδ_primitiveCechClass J _ (hσc.mpullback s₀ hs₀m)

/-- **The connecting map detects sections.** A regular Lagrangian torus fibration `π` over a
σ-compact base, such as a Hausdorff second-countable one, has a smooth section exactly when the
image of its Lagrangian class under the connecting map `H¹(B; Z¹/Λ) → H²(B; Λ)` vanishes. By
exactness of the long exact sequence of `0 → Λ → Z¹ → Z¹/Λ → 0`, this happens exactly when the
Lagrangian class comes from `H¹(B; Z¹) ≅ H²_dR(B)`, that is, when it is the class of a closed
two-form `η`, and then `π` has a smooth section pulling `σ` back to `η`. Here σ-compactness supplies
the smooth partitions of unity for the Čech–de Rham isomorphism. Local compactness descends
along the open quotient projection, so the Hausdorff base is paracompact. -/
theorem exists_section_iff_cechCohomologyδ_lagrangianClass_eq_zero [SigmaCompactSpace B] :
    letI := h.t2Space_base
    letI := Manifold.locallyCompact_of_finiteDimensional I (M := M)
    letI := h.isOpenQuotientMap.locallyCompactSpace
    (∃ s₀ : B → M, ContMDiff J I ∞ s₀ ∧ ∀ b, π (s₀ b) = b) ↔
      (formModSequence_shortExact J (closedAtForms J 1)
        (h.periodLatticeFamily hσc)).cechCohomologyδ 1 (h.lagrangianClass hσc) = 0 := by
  have := h.t2Space_base
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have := h.isOpenQuotientMap.locallyCompactSpace
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((formModSequence_shortExact J (closedAtForms J 1)
      (h.periodLatticeFamily hσc)).cechCohomology_exact₃ 1)
    (h.lagrangianClass hσc)
  simp only [ShortComplex.kernelSequence_g, formModSheafMap_hom] at hex
  rw [h.exists_section_iff_exists_cechCohomology_map_eq_lagrangianClass hσc, hex]
  exact Set.mem_range.symm

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
