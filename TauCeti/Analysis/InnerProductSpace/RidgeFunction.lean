/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Ridge functions and their density on compact sets

A *ridge function* on a real inner product space `E` is a function `x ↦ h ⟪a, x⟫` with a
direction `a ∈ E` and a continuous profile `h : ℝ → ℝ`: it is constant along the hyperplanes
orthogonal to `a`. For a set `Ω` of directions, `ridgeSpan Ω` is the linear span of the ridge
functions with direction in `Ω`.

When every direction is allowed, the ridge functions are dense on compact sets of `E`, in any
dimension. Already the exponentials `x ↦ exp ⟪a, x⟫` suffice: their span contains the constants
(`a = 0`), is closed under products (`exp ⟪a, x⟫ * exp ⟪b, x⟫ = exp ⟪a + b, x⟫`) and separates
points (for `x ≠ y` take `a = x - y`), so on a compact set the Stone–Weierstrass theorem applies.
Since the ridge functions are the building blocks of one-hidden-layer networks, this density
reduces the density of networks on `E` to the case of one variable.

## Main definitions

* `TauCeti.ridgeSpan Ω`: the span of the ridge functions `x ↦ h ⟪a, x⟫` with `a ∈ Ω` and `h`
  continuous.

## Main results

* `TauCeti.ridgeSpan_le_iff`: the universal property of `ridgeSpan Ω`.
* `TauCeti.ridgeSpan_union`, `TauCeti.ridgeSpan_univ_smul`: `ridgeSpan` turns unions into sums
  and depends only on the lines `{r • a : r ∈ ℝ}` through the directions `a ∈ Ω`.
* `TauCeti.const_mem_ridgeSpan_iff`, `TauCeti.ridgeSpan_eq_bot_iff`: `ridgeSpan Ω` contains the
  constants, and is nonzero, exactly when `Ω` is nonempty.
* `TauCeti.denseOnCompacts_span_exp_inner`: the span of the exponentials `x ↦ exp ⟪a, x⟫` is
  dense on compact sets.
* `TauCeti.denseOnCompacts_ridgeSpan_univ`: the ridge functions are dense on compact sets.

## References

* Allan Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica 8
  (1999), 143–195: Theorem 3.2, p. 155, and the remark on exponentials, p. 154.
* Allan Pinkus, *Ridge Functions*, Cambridge Tracts in Mathematics 205, Cambridge University
  Press, 2015: p. 36 for the dependence on the lines through the directions.
-/

public section

open Set Submodule
open scoped Pointwise RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear span of the ridge functions `x ↦ h ⟪a, x⟫` with direction `a ∈ Ω` and continuous
profile `h : ℝ → ℝ`. -/
def ridgeSpan (Ω : Set E) : Submodule ℝ (E → ℝ) :=
  span ℝ {f | ∃ a ∈ Ω, ∃ h : ℝ → ℝ, Continuous h ∧ (fun x => h ⟪a, x⟫) = f}

/-- A ridge function with direction in `Ω` lies in `ridgeSpan Ω`. -/
theorem comp_inner_mem_ridgeSpan {Ω : Set E} {a : E} (ha : a ∈ Ω) {h : ℝ → ℝ}
    (hh : Continuous h) : (fun x => h ⟪a, x⟫) ∈ ridgeSpan Ω :=
  subset_span ⟨a, ha, h, hh, rfl⟩

/-- A submodule contains `ridgeSpan Ω` exactly when it contains every ridge function with
direction in `Ω`. -/
theorem ridgeSpan_le_iff {Ω : Set E} {p : Submodule ℝ (E → ℝ)} :
    ridgeSpan Ω ≤ p ↔ ∀ a ∈ Ω, ∀ h : ℝ → ℝ, Continuous h → (fun x => h ⟪a, x⟫) ∈ p := by
  refine span_le.trans ⟨fun hp a ha h hh => hp ⟨a, ha, h, hh, rfl⟩, ?_⟩
  rintro hp _ ⟨a, ha, h, hh, rfl⟩
  exact hp a ha h hh

/-- `ridgeSpan` is monotone in the set of directions. -/
@[gcongr]
theorem ridgeSpan_mono {Ω Ω' : Set E} (h : Ω ⊆ Ω') : ridgeSpan Ω ≤ ridgeSpan Ω' :=
  ridgeSpan_le_iff.mpr fun _ ha _ hh => comp_inner_mem_ridgeSpan (h ha) hh

/-- With no directions, `ridgeSpan` is the zero submodule. -/
@[simp]
theorem ridgeSpan_empty : ridgeSpan (∅ : Set E) = ⊥ := by
  simp [ridgeSpan]

/-- The ridge functions with direction in a union span the sum of the two spans. -/
theorem ridgeSpan_union (Ω₁ Ω₂ : Set E) :
    ridgeSpan (Ω₁ ∪ Ω₂) = ridgeSpan Ω₁ ⊔ ridgeSpan Ω₂ :=
  le_antisymm
    (ridgeSpan_le_iff.mpr fun _ ha _ hh => ha.elim
      (fun ha => mem_sup_left (comp_inner_mem_ridgeSpan ha hh))
      (fun ha => mem_sup_right (comp_inner_mem_ridgeSpan ha hh)))
    (sup_le (ridgeSpan_mono subset_union_left) (ridgeSpan_mono subset_union_right))

/-- A ridge function with direction `r • a` is a ridge function with direction `a`, so
`ridgeSpan Ω'` lies in `ridgeSpan Ω` when every direction in `Ω'` is a real multiple of one
in `Ω`. -/
theorem ridgeSpan_le_of_subset_univ_smul {Ω Ω' : Set E} (h : Ω' ⊆ (univ : Set ℝ) • Ω) :
    ridgeSpan Ω' ≤ ridgeSpan Ω := by
  refine ridgeSpan_le_iff.mpr fun b hb k hk => ?_
  obtain ⟨r, -, a, ha, rfl⟩ := h hb
  simpa only [real_inner_smul_left] using
    comp_inner_mem_ridgeSpan ha (h := fun t => k (r * t)) (by fun_prop)

/-- `ridgeSpan Ω` depends only on the union of the lines through the points of `Ω`. -/
@[simp]
theorem ridgeSpan_univ_smul (Ω : Set E) : ridgeSpan ((univ : Set ℝ) • Ω) = ridgeSpan Ω :=
  le_antisymm (ridgeSpan_le_of_subset_univ_smul subset_rfl)
    (ridgeSpan_mono fun a ha => ⟨1, mem_univ 1, a, ha, one_smul ℝ a⟩)

/-- For a nonempty set of directions, `ridgeSpan Ω` contains the constant functions. -/
theorem const_mem_ridgeSpan {Ω : Set E} (hΩ : Ω.Nonempty) (c : ℝ) :
    Function.const E c ∈ ridgeSpan Ω :=
  comp_inner_mem_ridgeSpan hΩ.some_mem (h := fun _ => c) continuous_const

/-- `ridgeSpan Ω` is the zero submodule exactly when `Ω` is empty. -/
@[simp]
theorem ridgeSpan_eq_bot_iff {Ω : Set E} : ridgeSpan Ω = ⊥ ↔ Ω = ∅ := by
  refine ⟨fun h => not_nonempty_iff_eq_empty.mp fun hΩ => ?_, fun h => h ▸ ridgeSpan_empty⟩
  have h1 : Function.const E (1 : ℝ) ∈ ridgeSpan Ω := const_mem_ridgeSpan hΩ 1
  rw [h, mem_bot] at h1
  exact one_ne_zero (congrFun h1 0)

/-- A nonzero constant function lies in `ridgeSpan Ω` exactly when `Ω` is nonempty. -/
theorem const_mem_ridgeSpan_iff {Ω : Set E} {c : ℝ} (hc : c ≠ 0) :
    Function.const E c ∈ ridgeSpan Ω ↔ Ω.Nonempty := by
  refine ⟨fun h => ne_empty_iff_nonempty.mp fun hΩ => hc ?_, fun hΩ => const_mem_ridgeSpan hΩ c⟩
  rw [hΩ, ridgeSpan_empty, mem_bot] at h
  exact congrFun h 0

/-- The linear span of the exponentials `x ↦ exp ⟪a, x⟫`, `a ∈ E`, is dense on compact sets of
every real inner product space `E`. -/
theorem denseOnCompacts_span_exp_inner :
    DenseOnCompacts
      (span ℝ (range fun a : E => fun x : E => Real.exp ⟪a, x⟫) : Set (E → ℝ)) := by
  refine denseOnCompacts_iff.mpr fun K hK f hf ε hε => ?_
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  -- The exponentials on `K` form a multiplicative family containing `1`.
  let e : E → C(K, ℝ) := fun a => ⟨fun x => Real.exp ⟪a, (x : E)⟫, by fun_prop⟩
  have he_add (a b : E) : e a * e b = e (a + b) := by
    ext x
    simp [e, inner_add_left, Real.exp_add]
  have hmul : range e * range e ⊆ range e := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨a + b, (he_add a b).symm⟩
  -- Their span is a subalgebra of `C(K, ℝ)`.
  let A : Subalgebra ℝ C(K, ℝ) := (span ℝ (range e)).toSubalgebra
    (subset_span ⟨0, by ext x; simp [e]⟩)
    fun x y hx hy => span_mono hmul (span_mul_span ℝ (range e) (range e) ▸ mul_mem_mul hx hy)
  -- It separates points: `exp ⟪x - y, ·⟫` takes different values at `x ≠ y`.
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    refine ⟨e ((x : E) - y),
      ⟨e ((x : E) - y), Submodule.mem_toSubalgebra.mpr (subset_span ⟨_, rfl⟩), rfl⟩, ?_⟩
    have hne : (x : E) - y ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy)
    simp only [e, ContinuousMap.coe_mk, ne_eq, Real.exp_eq_exp]
    intro h
    apply hne
    rw [← inner_self_eq_zero (𝕜 := ℝ), inner_sub_right, h, sub_self]
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
    (K.domRestrict f) (continuousOn_iff_continuous_domRestrict.mp hf) ε hε
  -- The approximant `g` is the restriction to `K` of a function in the span on `E`.
  have hgmap : ((g : C(K, ℝ)) : K → ℝ) ∈
      (span ℝ (range fun a : E => fun x : E => Real.exp ⟪a, x⟫)).map
        (LinearMap.funLeft ℝ ℝ ((↑) : K → E)) := by
    rw [map_span, ← range_comp]
    have hg' : ((g : C(K, ℝ)) : K → ℝ) ∈ (span ℝ (range e)).map (ContinuousMap.coeFnLinearMap ℝ) :=
      mem_map_of_mem (Submodule.mem_toSubalgebra.mp g.property)
    have hfam : ⇑(ContinuousMap.coeFnLinearMap ℝ) ∘ e =
        ⇑(LinearMap.funLeft ℝ ℝ ((↑) : K → E)) ∘ fun a x => Real.exp ⟪a, x⟫ := by
      ext a x
      simp [e, LinearMap.funLeft_apply]
    rwa [map_span, ← range_comp, hfam] at hg'
  obtain ⟨G, hG, hGg⟩ := mem_map.mp hgmap
  refine ⟨G, hG, fun x hx => ?_⟩
  have hGx : G x = (g : C(K, ℝ)) ⟨x, hx⟩ := by
    simpa [LinearMap.funLeft_apply] using congrFun hGg ⟨x, hx⟩
  rw [hGx, dist_comm, Real.dist_eq]
  exact hg ⟨x, hx⟩

/-- **Density of ridge functions.** The linear span of the ridge functions `x ↦ h ⟪a, x⟫`, over
all directions `a` and continuous profiles `h`, is dense on compact sets of every real inner
product space. -/
theorem denseOnCompacts_ridgeSpan_univ :
    DenseOnCompacts (ridgeSpan (univ : Set E) : Set (E → ℝ)) :=
  denseOnCompacts_span_exp_inner.of_approx <| subset_trans
    (span_le.mpr <| range_subset_iff.mpr fun a =>
      comp_inner_mem_ridgeSpan (mem_univ a) Real.continuous_exp)
    (subset_closureOnCompacts _)

end TauCeti
