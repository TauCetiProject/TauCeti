/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification.Conj
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.RealForm
public import TauCeti.LinearAlgebra.LinearPMap.Shift

/-!
# Complexified operators and complex conjugation

The Hilbert complexification of a real inner product space carries complex conjugation, an
antiunitary involution whose fixed vectors are the real vectors. This file characterizes the
complexifications of partially defined real operators among the complex operators: they are the
operators whose graph is invariant under conjugation. It also records that complexification
commutes with real scalar shifts and with `T ↦ T†T`.

## Main results

* `LinearPMap.complexificationConj_mem_graph_complexifyL2`: the graph of a complexified operator is
  invariant under conjugation.
* `LinearPMap.complexifyL2_comap_restrictScalars`: an operator whose graph is invariant under
  conjugation is the complexification of its pullback to the real vectors.
* `LinearPMap.exists_complexifyL2_eq_iff`: an operator is a complexification exactly when its graph
  is invariant under conjugation.
* `LinearPMap.eq_complexifyL2_iff`: the complexification of `A` is the only operator with invariant
  graph whose pullback to the real vectors is `A`.
* `LinearPMap.complexifyL2_subScalar` and `LinearPMap.complexifyL2_adjointComp`: complexification
  commutes with real shifts and with `T ↦ T†T`.
-/

public section

open WithLp

namespace LinearPMap

open TauCeti

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The graph of the complexification of a real operator is invariant under conjugation. -/
theorem complexificationConj_mem_graph_complexifyL2 (T : H →ₗ.[ℝ] G)
    {z : WithLp 2 (Complexification H)} {w : WithLp 2 (Complexification G)}
    (h : (z, w) ∈ T.complexifyL2.graph) :
    (complexificationConj H z, complexificationConj G w) ∈ T.complexifyL2.graph := by
  rw [mem_graph_complexifyL2_iff] at h ⊢
  simpa [complexificationConj_apply] using And.intro h.1 (T.graph.neg_mem h.2)

/-- **Operators commuting with conjugation are complexifications**: an operator between Hilbert
complexifications whose graph is invariant under conjugation is the complexification of its
pullback to the real vectors. With `LinearPMap.comap_restrictScalars_complexifyL2` this identifies
the real operators with the complex operators that commute with conjugation. -/
theorem complexifyL2_comap_restrictScalars
    {T : WithLp 2 (Complexification H) →ₗ.[ℂ] WithLp 2 (Complexification G)}
    (hT : ∀ p ∈ T.graph, (complexificationConj H p.1, complexificationConj G p.2) ∈ T.graph) :
    ((T.restrictScalars ℝ).comap (complexificationOfRealₗᵢ H).toLinearMap
      (complexificationOfRealₗᵢ G).toLinearMap).complexifyL2 = T := by
  refine eq_of_eq_graph (Submodule.ext fun ⟨z, w⟩ ↦ ?_)
  rw [mem_graph_complexifyL2_iff, mem_graph_comap_restrictScalars_iff (LinearIsometry.injective _),
    mem_graph_comap_restrictScalars_iff (LinearIsometry.injective _)]
  -- Conjugation splits `z` and `w` into their real and imaginary parts.
  simp only [LinearIsometry.coe_toLinearMap, ← conjRealPart_complexificationConj,
    ← conjImaginaryPart_complexificationConj]
  constructor
  · rintro ⟨hr, hi⟩
    have h := T.graph.add_mem hr (T.graph.smul_mem Complex.I hi)
    rwa [Prod.smul_mk, Prod.mk_add_mk, conjRealPart_add_I_smul_conjImaginaryPart,
      conjRealPart_add_I_smul_conjImaginaryPart] at h
  · intro h
    have hc := hT _ h
    simp only [conjRealPart_def, conjImaginaryPart_def]
    exact ⟨T.graph.smul_of_tower_mem (2⁻¹ : ℝ) (T.graph.add_mem h hc),
      T.graph.smul_of_tower_mem (2⁻¹ : ℝ) (T.graph.smul_mem Complex.I (T.graph.sub_mem hc h))⟩

/-- **The complexification is determined by conjugation and the real vectors**: `A.complexifyL2` is
the only operator whose graph is invariant under conjugation and whose pullback to the real vectors
is `A`. -/
theorem eq_complexifyL2_iff {A : H →ₗ.[ℝ] G}
    {T : WithLp 2 (Complexification H) →ₗ.[ℂ] WithLp 2 (Complexification G)} :
    T = A.complexifyL2 ↔
      (∀ p ∈ T.graph, (complexificationConj H p.1, complexificationConj G p.2) ∈ T.graph) ∧
        (T.restrictScalars ℝ).comap (complexificationOfRealₗᵢ H).toLinearMap
          (complexificationOfRealₗᵢ G).toLinearMap = A := by
  constructor
  · rintro rfl
    exact ⟨fun _ ↦ A.complexificationConj_mem_graph_complexifyL2,
      comap_restrictScalars_complexifyL2 A⟩
  · rintro ⟨hT, rfl⟩
    exact (complexifyL2_comap_restrictScalars hT).symm

/-- A complex operator commutes with conjugation exactly when it is the complexification of a real
operator, which is then unique (`LinearPMap.complexifyL2_injective`). -/
theorem exists_complexifyL2_eq_iff
    {T : WithLp 2 (Complexification H) →ₗ.[ℂ] WithLp 2 (Complexification G)} :
    (∃ S : H →ₗ.[ℝ] G, S.complexifyL2 = T) ↔
      ∀ p ∈ T.graph, (complexificationConj H p.1, complexificationConj G p.2) ∈ T.graph := by
  refine ⟨?_, fun h ↦ ⟨_, complexifyL2_comap_restrictScalars h⟩⟩
  rintro ⟨S, rfl⟩ p hp
  exact S.complexificationConj_mem_graph_complexifyL2 hp

/-- Complexification commutes with real scalar shifts. -/
theorem complexifyL2_subScalar (T : H →ₗ.[ℝ] H) (r : ℝ) :
    (T.subScalar r).complexifyL2 = T.complexifyL2.subScalar (r : ℂ) := by
  refine eq_of_eq_graph (Submodule.ext fun ⟨z, w⟩ ↦ ?_)
  have hre : (w + (r : ℂ) • z).ofLp.re = w.ofLp.re + r • z.ofLp.re := by simp
  have him : (w + (r : ℂ) • z).ofLp.im = w.ofLp.im + r • z.ofLp.im := by simp
  rw [mem_graph_complexifyL2_iff, mem_graph_subScalar_iff, mem_graph_subScalar_iff,
    mem_graph_subScalar_iff, mem_graph_complexifyL2_iff, hre, him]

/-- Complexification commutes with `T ↦ T†T`. -/
theorem complexifyL2_adjointComp [CompleteSpace H] (T : H →ₗ.[ℝ] G) :
    T.adjointComp.complexifyL2 = T.complexifyL2.adjointComp := by
  refine eq_of_eq_graph (Submodule.ext fun ⟨z, w⟩ ↦ ?_)
  simp only [mem_graph_complexifyL2_iff, mem_graph_adjointComp_iff, adjoint_complexifyL2]
  constructor
  · rintro ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩
    exact ⟨toLp 2 ⟨a, b⟩, ⟨ha, hb⟩, ha', hb'⟩
  · rintro ⟨y, ⟨ha, hb⟩, ha', hb'⟩
    exact ⟨⟨_, ha, ha'⟩, _, hb, hb'⟩

/-- The quadratic form of the complexification is the sum of the quadratic forms at the real and
imaginary parts. -/
theorem re_inner_complexifyL2_self (T : H →ₗ.[ℝ] H) (z : T.complexifyL2.domain) :
    (inner ℂ (T.complexifyL2 z) (z : WithLp 2 (Complexification H))).re =
      inner ℝ (T ⟨z.val.ofLp.re, ((T.mem_complexifyL2_domain _).1 z.property).1⟩) z.val.ofLp.re +
        inner ℝ (T ⟨z.val.ofLp.im, ((T.mem_complexifyL2_domain _).1 z.property).2⟩)
          z.val.ofLp.im := by
  simp

end LinearPMap
