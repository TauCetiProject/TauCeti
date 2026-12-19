/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Boltzmann
import Mathlib.MeasureTheory.Measure.Real

/-!
# The cylinder identities of the torus measures on small windows

Let `ω`, `ω'` be plane tilings agreeing off a finite set `F` of edges, and let `E` be a finite
window containing every edge of every face that contains an edge of `F`. If `E` lies in a box
`[c, c + n₁ − 1) × [d, d + n₂ − 1)`, which leaves out a row and a column of the `n₁ × n₂` torus,
then every torus tiling `ζ` that agrees with `ω` on `E` can be *reglued*: replacing it on the
`L`-translates of `F` by the pattern of `ω'` gives a torus tiling `ζ'` that agrees with `ω'` on
`E`. Every face meeting a translate of `F` lies in the same translate of a face round `F`, whose
edges are in `E`, so `ζ'` is a plane tiling there because `ω'` is one; elsewhere it is `ζ`. The row
`d − 1` and the column `c − 1` meet no translate of `F`, so `ζ'` and `ζ` have the same edges there,
hence the same height change. Regluing back with `ω` undoes it, so regluing is a bijection between
the torus tilings with height change `(a, b)` agreeing with `ω` on `E` and those agreeing with
`ω'` on `E` (`TauCeti.ncard_torusConfigurations_inter_cylinder_eq`).

So the uniform measure `μ^{(a,b)}_{n₁,n₂}` on the torus tilings with height change `(a, b)` gives
the cylinders of `ω` and `ω'` on `E` equal mass
(`TauCeti.torusHeightMeasure_cylinder_eq`): these are the cylinder identities of lozenge Gibbs
measures (`TauCeti.IsLozengeGibbs`), for the windows that fit in the torus. Since every finite
window fits in all large tori, they pass to limits of the torus measures as the torus grows.
For type weights the torus Boltzmann measure `μ^w_{n₁,n₂}` is a mixture of the measures
`μ^{(a,b)}_{n₁,n₂}`, so it satisfies the same identities
(`TauCeti.torusBoltzmannMeasure_cylinder_eq`).

## Main statements

* `TauCeti.ncard_torusConfigurations_inter_cylinder_eq`: the torus tilings with height change
  `(a, b)` agreeing with `ω` on `E` are as many as those agreeing with `ω'` on `E`.
* `TauCeti.torusHeightMeasure_cylinder_eq`: the cylinder identity
  `μ^{(a,b)}_{n₁,n₂}[ω]_E = μ^{(a,b)}_{n₁,n₂}[ω']_E`.
* `TauCeti.torusHeightMeasure_setOf_not_isTiling`: `μ^{(a,b)}_{n₁,n₂}` is carried by plane
  tilings.
* `TauCeti.torusBoltzmannMeasure_cylinder_eq`, `TauCeti.torusBoltzmannMeasure_setOf_not_isTiling`:
  the same for the torus Boltzmann measures `μ^w_{n₁,n₂}`, the first for type weights.

## References

* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Section 5.4.
* R. Kenyon, A. Okounkov, S. Sheffield, *Dimers and amoebae*, Ann. of Math. 163 (2006),
  Section 2.2.2.
-/

public section

open MeasureTheory ProbabilityTheory Set Pointwise

namespace TauCeti

variable {n₁ n₂ : ℕ}

/-- Two integers closer than `n` that differ by `m * n` are equal: `m * n = 0`. -/
private theorem mul_eq_zero_of_eq_mul_add {n : ℕ} {m x y : ℤ} (h : y = m * n + x)
    (h₁ : x - n < y) (h₂ : y < x + n) : m * n = 0 :=
  Int.eq_zero_of_abs_lt_dvd (dvd_mul_left _ m) (abs_lt.2 ⟨by linarith, by linarith⟩)

section Reglue

variable [NeZero n₁] [NeZero n₂]

variable (n₁ n₂) in
/-- The class of an edge modulo `L = n₁ℤ × n₂ℤ`: the class of its initial vertex, and its
direction. -/
private def edgeClass (e : TriEdge) : (Fin n₁ × Fin n₂) × Fin 3 :=
  (torusIndex n₁ n₂ e.v, e.k)

/-- Translating by an element of `L` keeps the class. -/
private theorem edgeClass_vadd (m₁ m₂ : ℤ) (e : TriEdge) :
    edgeClass n₁ n₂ (((m₁ * n₁, m₂ * n₂) : ℤ × ℤ) +ᵥ e) = edgeClass n₁ n₂ e := by
  simp [edgeClass]

/-- Edges of the same class differ by an element of `L`. -/
private theorem exists_eq_vadd_of_edgeClass_eq {e e' : TriEdge}
    (h : edgeClass n₁ n₂ e = edgeClass n₁ n₂ e') :
    ∃ m₁ m₂ : ℤ, e = ((m₁ * n₁, m₂ * n₂) : ℤ × ℤ) +ᵥ e' := by
  simp only [edgeClass, Prod.mk.injEq] at h
  obtain ⟨m₁, m₂, hv⟩ := torusIndex_eq_torusIndex_iff.1 h.1
  exact ⟨m₁, m₂, TriEdge.ext hv h.2⟩

/-- A torus tiling contains two edges of the same class together. -/
private theorem IsTorusTiling.apply_eq_of_edgeClass_eq {ζ : TriEdge → Bool}
    (hζ : IsTorusTiling n₁ n₂ {e | ζ e = true}) {e e' : TriEdge}
    (h : edgeClass n₁ n₂ e = edgeClass n₁ n₂ e') : ζ e = ζ e' := by
  obtain ⟨m₁, m₂, rfl⟩ := exists_eq_vadd_of_edgeClass_eq h
  have := hζ.vadd_mem_iff m₁ m₂ e'
  simp only [mem_ofPred_eq] at this
  exact Bool.eq_iff_iff.2 this

variable (n₁ n₂) in
open Classical in
/-- The regluing of `ζ` along `F` with the pattern of `ω`: on the edges whose class is the class of
an edge of `F` it is `ω` at that edge, and elsewhere it is `ζ`. -/
private noncomputable def reglue (F : Finset TriEdge) (ω ζ : TriEdge → Bool) : TriEdge → Bool :=
  fun e => if ∃ f ∈ F, edgeClass n₁ n₂ f = edgeClass n₁ n₂ e then
    decide (∃ f ∈ F, edgeClass n₁ n₂ f = edgeClass n₁ n₂ e ∧ ω f = true) else ζ e

private theorem reglue_of_not_exists {F : Finset TriEdge} {ω ζ : TriEdge → Bool} {e : TriEdge}
    (he : ¬∃ f ∈ F, edgeClass n₁ n₂ f = edgeClass n₁ n₂ e) : reglue n₁ n₂ F ω ζ e = ζ e := by
  simp [reglue, he]

/-- The regluing of a torus tiling depends only on the class of the edge. -/
private theorem reglue_congr {F : Finset TriEdge} {ω ζ : TriEdge → Bool}
    (hζ : IsTorusTiling n₁ n₂ {e | ζ e = true}) {e e' : TriEdge}
    (h : edgeClass n₁ n₂ e = edgeClass n₁ n₂ e') :
    reglue n₁ n₂ F ω ζ e = reglue n₁ n₂ F ω ζ e' := by
  simp only [reglue, h, hζ.apply_eq_of_edgeClass_eq h]

/-- Regluing twice along `F` is regluing once, with the second pattern. -/
private theorem reglue_reglue (F : Finset TriEdge) (ω ω' ζ : TriEdge → Bool) :
    reglue n₁ n₂ F ω (reglue n₁ n₂ F ω' ζ) = reglue n₁ n₂ F ω ζ := by
  funext e
  by_cases he : ∃ f ∈ F, edgeClass n₁ n₂ f = edgeClass n₁ n₂ e
  · simp only [reglue, he, ite_true]
  · rw [reglue_of_not_exists he, reglue_of_not_exists he, reglue_of_not_exists he]

/-- Regluing a torus tiling along `F` with its own pattern on `F` does not change it. -/
private theorem reglue_eq_self {F : Finset TriEdge} {ω ζ : TriEdge → Bool}
    (hζ : IsTorusTiling n₁ n₂ {e | ζ e = true}) (hζF : ∀ f ∈ F, ζ f = ω f) :
    reglue n₁ n₂ F ω ζ = ζ := by
  funext e
  by_cases he : ∃ f ∈ F, edgeClass n₁ n₂ f = edgeClass n₁ n₂ e
  · obtain ⟨g, hg, hge⟩ := he
    simp only [reglue, show ∃ f ∈ F, edgeClass n₁ n₂ f = edgeClass n₁ n₂ e from ⟨g, hg, hge⟩,
      ite_true]
    rw [← hζ.apply_eq_of_edgeClass_eq hge]
    refine Bool.eq_iff_iff.2 ?_
    rw [decide_eq_true_iff]
    refine ⟨fun ⟨f, hf, hfe, hωf⟩ => ?_, fun h => ⟨g, hg, hge, ?_⟩⟩
    · rw [hζ.apply_eq_of_edgeClass_eq (hfe.trans hge.symm).symm, hζF f hf]
      exact hωf
    · rwa [← hζF g hg]
  · exact reglue_of_not_exists he

/-- The hypotheses under which regluing a torus tiling `ζ` agreeing with `ω` on the window `E` gives
the pattern of `ω'` on all translates of `E`. -/
private structure ReglueData (F E : Finset TriEdge) (ω ω' ζ : TriEdge → Bool) : Prop where
  injOn : InjOn (edgeClass n₁ n₂) E
  subset : ∀ f ∈ F, f ∈ E
  torus : IsTorusTiling n₁ n₂ {e | ζ e = true}
  agree : ∀ e ∈ E, ζ e = ω e
  off : ∀ e ∉ F, ω e = ω' e

/-- **The reglued tiling carries the pattern of `ω'` on every translate of `E`.** -/
private theorem ReglueData.reglue_eq {F E : Finset TriEdge} {ω ω' ζ : TriEdge → Bool}
    (h : ReglueData (n₁ := n₁) (n₂ := n₂) F E ω ω' ζ) {g e : TriEdge} (hg : g ∈ E)
    (hge : edgeClass n₁ n₂ e = edgeClass n₁ n₂ g) : reglue n₁ n₂ F ω' ζ e = ω' g := by
  by_cases he : ∃ f ∈ F, edgeClass n₁ n₂ f = edgeClass n₁ n₂ e
  · simp only [reglue, he, ite_true]
    -- An edge of `F` in the class of `e` is `g`, since classes separate the edges of `E`.
    have hF : ∀ f ∈ F, edgeClass n₁ n₂ f = edgeClass n₁ n₂ e → f = g := fun f hf hfe =>
      h.injOn (h.subset f hf) hg (hfe.trans hge)
    obtain ⟨f, hf, hfe⟩ := he
    obtain rfl := hF f hf hfe
    refine Bool.eq_iff_iff.2 ?_
    rw [decide_eq_true_iff]
    refine ⟨fun ⟨f', hf', hf'e, hω'⟩ => ?_, fun hω' => ⟨f, hf, hfe, hω'⟩⟩
    rwa [← hF f' hf' hf'e]
  · have hgF : g ∉ F := fun hgF => he ⟨g, hgF, hge.symm⟩
    rw [reglue_of_not_exists he, h.torus.apply_eq_of_edgeClass_eq hge, h.agree g hg, h.off g hgF]

/-- **The reglued tiling agrees with `ω'` on `E`.** -/
private theorem ReglueData.reglue_eq_of_mem {F E : Finset TriEdge} {ω ω' ζ : TriEdge → Bool}
    (h : ReglueData (n₁ := n₁) (n₂ := n₂) F E ω ω' ζ) {e : TriEdge} (he : e ∈ E) :
    reglue n₁ n₂ F ω' ζ e = ω' e :=
  h.reglue_eq he rfl

/-- **The reglued tiling is a plane tiling.** A face meeting the class of an edge of `F` is a
translate, by an element of `L`, of a face round `F`; its edges lie in `E`, where the reglued tiling
has the pattern of the plane tiling `ω'`. Every other face sees only `ζ`. -/
private theorem ReglueData.isTiling {F E : Finset TriEdge} {ω ω' ζ : TriEdge → Bool}
    (h : ReglueData (n₁ := n₁) (n₂ := n₂) F E ω ω' ζ) (hω' : IsTiling univ {e | ω' e = true})
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E) :
    IsTiling univ {e | reglue n₁ n₂ F ω' ζ e = true} := by
  rw [isTiling_univ_setOf_iff]
  intro f
  by_cases hf : ∃ k₀, ∃ g ∈ F, edgeClass n₁ n₂ g = edgeClass n₁ n₂ (f.edge k₀)
  · obtain ⟨k₀, g, hg, hgf⟩ := hf
    obtain ⟨m₁, m₂, hfg⟩ := exists_eq_vadd_of_edgeClass_eq hgf.symm
    -- The face `f' = f − (m₁ n₁, m₂ n₂)` contains `g`, so all its edges lie in `E`.
    set f' : TriFace := -((m₁ * n₁, m₂ * n₂) : ℤ × ℤ) +ᵥ f with hf'
    have hf'g : f'.edge k₀ = g := by
      rw [hf', TriFace.edge_vadd, hfg, neg_vadd_vadd]
    have hf'E : ∀ k, f'.edge k ∈ E := fun k =>
      hE g hg f' _ (by rw [← hf'g]; exact f'.edge_mem_edges k₀) (f'.edge_mem_edges k)
    have hval : ∀ k, reglue n₁ n₂ F ω' ζ (f.edge k) = ω' (f'.edge k) := fun k => by
      refine h.reglue_eq (hf'E k) ?_
      rw [hf', TriFace.edge_vadd]
      conv_rhs => rw [← edgeClass_vadd m₁ m₂, vadd_neg_vadd]
    simp_rw [hval]
    exact isTiling_univ_setOf_iff.1 hω' f'
  · push Not at hf
    have hval : ∀ k, reglue n₁ n₂ F ω' ζ (f.edge k) = ζ (f.edge k) := fun k =>
      reglue_of_not_exists fun ⟨g, hg, hgk⟩ => hf k g hg hgk
    simp_rw [hval]
    exact isTiling_univ_setOf_iff.1 h.torus.isTiling f

/-- **The reglued tiling is a torus tiling.** -/
private theorem ReglueData.isTorusTiling {F E : Finset TriEdge} {ω ω' ζ : TriEdge → Bool}
    (h : ReglueData (n₁ := n₁) (n₂ := n₂) F E ω ω' ζ) (hω' : IsTiling univ {e | ω' e = true})
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E) :
    IsTorusTiling n₁ n₂ {e | reglue n₁ n₂ F ω' ζ e = true} := by
  have hinv : ∀ m₁ m₂ : ℤ, ((m₁ * n₁, m₂ * n₂) : ℤ × ℤ) +ᵥ {e | reglue n₁ n₂ F ω' ζ e = true} =
      {e | reglue n₁ n₂ F ω' ζ e = true} := fun m₁ m₂ => by
    ext e
    have hc : edgeClass n₁ n₂ (-((m₁ * n₁, m₂ * n₂) : ℤ × ℤ) +ᵥ e) = edgeClass n₁ n₂ e := by
      rw [show -((m₁ * n₁, m₂ * n₂) : ℤ × ℤ) = ((-m₁ * n₁, -m₂ * n₂) : ℤ × ℤ) by
        ext <;> simp [neg_mul], edgeClass_vadd]
    rw [mem_vadd_set_iff_neg_vadd_mem, mem_ofPred_eq, mem_ofPred_eq, reglue_congr h.torus hc]
  refine isTorusTiling_def.2 ⟨h.isTiling hω' hE, ?_, ?_⟩
  · simpa using hinv 1 0
  · simpa using hinv 0 1

/-- **The reglued tiling has the same height change**, when `F` lies in a box
`[c, c + n₁ − 1) × [d, d + n₂ − 1)`: the row `d − 1` and the column `c − 1` meet no class of an
edge of `F`, so the reglued tiling has there the same edges as `ζ`. -/
private theorem heightChange_reglue {F : Finset TriEdge} {ω ζ : TriEdge → Bool}
    (hζ : IsTorusTiling n₁ n₂ {e | ζ e = true}) (hζ' : IsTorusTiling n₁ n₂
      {e | reglue n₁ n₂ F ω ζ e = true}) {c d : ℤ}
    (hF : ∀ e ∈ F, c ≤ e.v.1 ∧ e.v.1 < c + n₁ - 1 ∧ d ≤ e.v.2 ∧ e.v.2 < d + n₂ - 1) :
    heightChange n₁ n₂ {e | reglue n₁ n₂ F ω ζ e = true} = heightChange n₁ n₂ {e | ζ e = true} := by
  classical
  have hrow : ∀ x : ℤ, reglue n₁ n₂ F ω ζ ⟨(x, d - 1), 0⟩ = ζ ⟨(x, d - 1), 0⟩ := fun x =>
    reglue_of_not_exists fun ⟨g, hg, hgx⟩ => by
      obtain ⟨m₁, m₂, hgx⟩ := exists_eq_vadd_of_edgeClass_eq hgx
      have h₂ := congrArg (fun e : TriEdge => e.v.2) hgx
      simp only [TriEdge.vadd_v, Prod.snd_add] at h₂
      obtain ⟨-, -, h₃, h₄⟩ := hF g hg
      linarith [mul_eq_zero_of_eq_mul_add h₂ (by linarith) (by linarith)]
  have hcol : ∀ y : ℤ, reglue n₁ n₂ F ω ζ ⟨(c - 1, y), 1⟩ = ζ ⟨(c - 1, y), 1⟩ := fun y =>
    reglue_of_not_exists fun ⟨g, hg, hgy⟩ => by
      obtain ⟨m₁, m₂, hgy⟩ := exists_eq_vadd_of_edgeClass_eq hgy
      have h₁ := congrArg (fun e : TriEdge => e.v.1) hgy
      simp only [TriEdge.vadd_v, Prod.fst_add] at h₁
      obtain ⟨h₃, h₄, -, -⟩ := hF g hg
      linarith [mul_eq_zero_of_eq_mul_add h₁ (by linarith) (by linarith)]
  have h₁ := hζ.card_filter_range_eq_heightChange_fst 0 (d - 1)
  have h₁' := hζ'.card_filter_range_eq_heightChange_fst 0 (d - 1)
  have h₂ := hζ.card_filter_range_eq_heightChange_snd (c - 1) 0
  have h₂' := hζ'.card_filter_range_eq_heightChange_snd (c - 1) 0
  simp only [mem_ofPred_eq, hrow, hcol] at h₁ h₁' h₂ h₂'
  exact Prod.ext (h₁'.symm.trans h₁) (h₂'.symm.trans h₂)

end Reglue

/-- Regluing maps the torus tilings with height change `(a, b)` agreeing with `ω` on `E` into
those agreeing with `ω'` on `E`. -/
private theorem reglue_mem [NeZero n₁] [NeZero n₂] {a b : ℕ} {F E : Finset TriEdge}
    {ω ω' ζ : TriEdge → Bool} (hω' : IsTiling univ {e | ω' e = true})
    (hF : ∀ e ∉ F, ω e = ω' e)
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E)
    {c d : ℤ} (hbox : ∀ e ∈ E, c ≤ e.v.1 ∧ e.v.1 < c + n₁ - 1 ∧ d ≤ e.v.2 ∧ e.v.2 < d + n₂ - 1)
    (hζ : ζ ∈ torusConfigurations n₁ n₂ a b ∩ {η | ∀ e ∈ E, η e = ω e}) :
    reglue n₁ n₂ F ω' ζ ∈ torusConfigurations n₁ n₂ a b ∩ {η | ∀ e ∈ E, η e = ω' e} := by
  obtain ⟨hζc, hζE⟩ := hζ
  obtain ⟨hζt, hζh⟩ := mem_torusConfigurations.1 hζc
  have hsub := subset_of_forall_mem_edges_imp_mem hE
  have hinj : InjOn (edgeClass n₁ n₂) E := fun e he e' he' hee' => by
    obtain ⟨m₁, m₂, rfl⟩ := exists_eq_vadd_of_edgeClass_eq hee'
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hbox _ he
    obtain ⟨h₁', h₂', h₃', h₄'⟩ := hbox _ he'
    simp only [TriEdge.vadd_v, Prod.fst_add, Prod.snd_add] at h₁ h₂ h₃ h₄
    rw [mul_eq_zero_of_eq_mul_add (x := e'.v.1) rfl (by linarith) (by linarith),
      mul_eq_zero_of_eq_mul_add (x := e'.v.2) rfl (by linarith) (by linarith),
      Prod.mk_zero_zero, zero_vadd]
  have h : ReglueData (n₁ := n₁) (n₂ := n₂) F E ω ω' ζ := ⟨hinj, hsub, hζt, hζE, hF⟩
  have ht := h.isTorusTiling hω' hE
  refine ⟨mem_torusConfigurations.2 ⟨ht, ?_⟩, fun e he => h.reglue_eq_of_mem he⟩
  rw [heightChange_reglue hζt ht fun e he => hbox e (hsub he), hζh]

/-- **Regluing is a bijection**: if the plane tilings `ω`, `ω'` agree off `F`, the window `E`
contains every edge of every face containing an edge of `F`, and `E` lies in a box
`[c, c + n₁ − 1) × [d, d + n₂ − 1)`, then the torus tilings with height change `(a, b)` agreeing
with `ω` on `E` are as many as those agreeing with `ω'` on `E`. -/
theorem ncard_torusConfigurations_inter_cylinder_eq {a b : ℕ} {F E : Finset TriEdge}
    {ω ω' : TriEdge → Bool} (hω : IsTiling univ {e | ω e = true})
    (hω' : IsTiling univ {e | ω' e = true}) (hF : ∀ e ∉ F, ω e = ω' e)
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E)
    {c d : ℤ} (hbox : ∀ e ∈ E, c ≤ e.v.1 ∧ e.v.1 < c + n₁ - 1 ∧ d ≤ e.v.2 ∧ e.v.2 < d + n₂ - 1) :
    (torusConfigurations n₁ n₂ a b ∩ {η | ∀ e ∈ E, η e = ω e}).ncard =
      (torusConfigurations n₁ n₂ a b ∩ {η | ∀ e ∈ E, η e = ω' e}).ncard := by
  -- An empty window has the whole space as cylinder; otherwise the box forces `n₁, n₂ ≥ 2`.
  rcases E.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · simp
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hbox e₀ he₀
  have : NeZero n₁ := ⟨by omega⟩
  have : NeZero n₂ := ⟨by omega⟩
  have hF' : ∀ e ∉ F, ω' e = ω e := fun e he => (hF e he).symm
  have hsub := subset_of_forall_mem_edges_imp_mem hE
  refine ncard_congr (fun ζ _ => reglue n₁ n₂ F ω' ζ)
    (fun ζ hζ => reglue_mem hω' hF hE hbox hζ) (fun ζ ζ' hζ hζ' hζζ' => ?_)
    (fun ζ hζ => ⟨reglue n₁ n₂ F ω ζ, reglue_mem hω hF' hE hbox hζ, ?_⟩)
  · -- Regluing back with `ω` recovers the torus tiling.
    rw [← reglue_eq_self (mem_torusConfigurations.1 hζ.1).1 fun f hf => hζ.2 f (hsub hf),
      ← reglue_eq_self (mem_torusConfigurations.1 hζ'.1).1 fun f hf => hζ'.2 f (hsub hf),
      ← reglue_reglue F ω ω' ζ, hζζ', reglue_reglue]
  · rw [reglue_reglue,
      reglue_eq_self (mem_torusConfigurations.1 hζ.1).1 fun f hf => hζ.2 f (hsub hf)]

/-- **The cylinder identities of the torus measures.** If the plane tilings `ω`, `ω'` agree off
`F`, the window `E` contains every edge of every face containing an edge of `F`, and `E` lies in a
box `[c, c + n₁ − 1) × [d, d + n₂ − 1)`, then the cylinders of `ω` and `ω'` on `E` have equal mass
under `μ^{(a,b)}_{n₁,n₂}`. -/
theorem torusHeightMeasure_cylinder_eq {a b : ℕ} {F E : Finset TriEdge} {ω ω' : TriEdge → Bool}
    (hω : IsTiling univ {e | ω e = true}) (hω' : IsTiling univ {e | ω' e = true})
    (hF : ∀ e ∉ F, ω e = ω' e)
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E)
    {c d : ℤ} (hbox : ∀ e ∈ E, c ≤ e.v.1 ∧ e.v.1 < c + n₁ - 1 ∧ d ≤ e.v.2 ∧ e.v.2 < d + n₂ - 1) :
    torusHeightMeasure n₁ n₂ a b {η | ∀ e ∈ E, η e = ω e} =
      torusHeightMeasure n₁ n₂ a b {η | ∀ e ∈ E, η e = ω' e} := by
  rw [← measureReal_eq_measureReal_iff, torusHeightMeasure_real_apply,
    torusHeightMeasure_real_apply, ncard_torusConfigurations_inter_cylinder_eq hω hω' hF hE hbox]

/-- **The torus measures are carried by plane tilings.** -/
theorem torusHeightMeasure_setOf_not_isTiling (n₁ n₂ a b : ℕ) :
    torusHeightMeasure n₁ n₂ a b {ω | ¬IsTiling univ {e | ω e = true}} = 0 := by
  have h : torusConfigurations n₁ n₂ a b ∩ {ω | ¬IsTiling univ {e | ω e = true}} = ∅ :=
    eq_empty_of_forall_notMem fun ω ⟨hω, hω'⟩ => hω' (mem_torusConfigurations.1 hω).1.isTiling
  rw [← measureReal_eq_zero_iff, torusHeightMeasure_real_apply, h, ncard_empty, Nat.cast_zero,
    zero_div]

/-- **The cylinder identities of the torus Boltzmann measures for type weights.** If the plane
tilings `ω`, `ω'` agree off `F`, the window `E` contains every edge of every face containing an edge
of `F`, and `E` lies in a box `[c, c + n₁ − 1) × [d, d + n₂ − 1)`, then the cylinders of `ω` and
`ω'` on `E` have equal mass under `μ^w_{n₁,n₂}` for every type weight `w(e) = t(e.k)`: it is a
mixture of the measures `μ^{(a,b)}_{n₁,n₂}` (`TauCeti.torusBoltzmannMeasure_typeWeight_eq_sum`),
each of which satisfies the identity. -/
theorem torusBoltzmannMeasure_cylinder_eq [NeZero n₁] [NeZero n₂] (t : Fin 3 → ℝ)
    {F E : Finset TriEdge} {ω ω' : TriEdge → Bool}
    (hω : IsTiling univ {e | ω e = true}) (hω' : IsTiling univ {e | ω' e = true})
    (hF : ∀ e ∉ F, ω e = ω' e)
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E)
    {c d : ℤ} (hbox : ∀ e ∈ E, c ≤ e.v.1 ∧ e.v.1 < c + n₁ - 1 ∧ d ≤ e.v.2 ∧ e.v.2 < d + n₂ - 1) :
    torusBoltzmannMeasure n₁ n₂ (fun e => t e.k) {η | ∀ e ∈ E, η e = ω e} =
      torusBoltzmannMeasure n₁ n₂ (fun e => t e.k) {η | ∀ e ∈ E, η e = ω' e} := by
  simp only [torusBoltzmannMeasure_typeWeight_eq_sum, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, torusHeightMeasure_cylinder_eq hω hω' hF hE hbox]

/-- **The torus Boltzmann measures are carried by plane tilings.** -/
theorem torusBoltzmannMeasure_setOf_not_isTiling [NeZero n₁] [NeZero n₂] (w : TriEdge → ℝ) :
    torusBoltzmannMeasure n₁ n₂ w {ω | ¬IsTiling univ {e | ω e = true}} = 0 := by
  refine measure_mono_null ?_ (torusBoltzmannMeasure_compl_eq_zero w)
  exact fun ω hω hT => hω (mem_torusTilingConfigurations.1 hT).isTiling

end TauCeti
