/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Shallow.Basic
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Ridge functions and the reduction to one variable

A ridge function on a real inner product space `E` is a function `x ↦ h ⟪a, x⟫` with `a ∈ E` and
`h : ℝ → ℝ` continuous. The linear span of the ridge functions is dense on compact sets of `E`
(Pinkus, Theorem 3.2): already the exponentials `x ↦ exp ⟪a, x⟫` span a dense subspace, since
their restrictions to a compact set span a point-separating subalgebra
(`exp ⟪a, x⟫ * exp ⟪b, x⟫ = exp ⟪a + b, x⟫`, and `a = x - y` separates `x` from `y`), so the
Stone–Weierstrass theorem applies. No finite dimension is used.

Consequently density of one-hidden-layer networks reduces to one variable (Pinkus,
Proposition 3.3): if the univariate networks with activation `σ` are dense on compact subsets of
`ℝ`, then each ridge function `h ⟪a, ·⟫` is approximated by the networks `t ↦ N ⟪a, t⟫` on `E`,
and so is every function continuous on a compact set. No regularity of `σ` is used.

## Main results

* `TauCeti.denseOnCompacts_span_exp_inner`: the exponential ridge functions span a subspace that
  is dense on compact sets.
* `TauCeti.denseOnCompacts_span_ridge`: the ridge functions span a subspace that is dense on
  compact sets.
* `TauCeti.denseOnCompacts_shallowNetFunctions_of_real`: density of networks on `ℝ` implies
  density of networks on `E`.

## References

* A. Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica 8 (1999),
  143–195, Theorem 3.2 and Proposition 3.3, pp. 155–156.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The restrictions of the exponential ridge functions `x ↦ exp ⟪a, x⟫` to a set `K`, as a
monoid hom from `Multiplicative E`. -/
private noncomputable def expInnerHom (K : Set E) : Multiplicative E →* C(K, ℝ) where
  toFun a := ⟨fun x => Real.exp ⟪a.toAdd, (x : E)⟫, by fun_prop⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [inner_add_left, Real.exp_add]

/-- Evaluation of `expInnerHom`. -/
@[simp] private lemma expInnerHom_apply (K : Set E) (a : Multiplicative E) (x : K) :
    expInnerHom K a x = Real.exp ⟪a.toAdd, (x : E)⟫ :=
  rfl

/-- The exponential ridge functions `x ↦ exp ⟪a, x⟫` span a subspace of `E → ℝ` that is dense on
compact sets. -/
theorem denseOnCompacts_span_exp_inner :
    DenseOnCompacts ((Submodule.span ℝ (Set.range fun (a : E) (x : E) => Real.exp ⟪a, x⟫) :
      Submodule ℝ (E → ℝ)) : Set (E → ℝ)) := by
  refine denseOnCompacts_iff.mpr fun K hK f hf ε hε => ?_
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A := Algebra.adjoin ℝ (MonoidHom.mrange (expInnerHom K) : Set C(K, ℝ))
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    refine ⟨_, ⟨expInnerHom K (.ofAdd ((x : E) - y)), Algebra.subset_adjoin ⟨_, rfl⟩, rfl⟩, ?_⟩
    simp only [expInnerHom_apply, toAdd_ofAdd]
    have hne : (x : E) - y ≠ 0 := sub_ne_zero.mpr (Subtype.coe_injective.ne hxy)
    have hlt : ⟪(x : E) - y, y⟫ < ⟪(x : E) - y, x⟫ := by
      have := real_inner_self_pos.mpr hne
      rw [inner_sub_right] at this
      linarith
    exact (Real.exp_lt_exp.mpr hlt).ne'
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A
    hsep (K.domRestrict f) (continuousOn_iff_continuous_domRestrict.mp hf) ε hε
  have hgA : (g : C(K, ℝ)) ∈ Submodule.span ℝ (MonoidHom.mrange (expInnerHom K) : Set C(K, ℝ)) := by
    rw [← Submonoid.closure_eq (MonoidHom.mrange (expInnerHom K)), ← Algebra.adjoin_eq_span]
    exact g.property
  -- The coercion of the span of the restricted exponentials is the restriction of the span.
  have himg : FunLike.coeLinearMap ℝ C(K, ℝ) '' (MonoidHom.mrange (expInnerHom K) : Set C(K, ℝ)) =
      LinearMap.funLeft ℝ ℝ ((↑) : K → E) '' Set.range fun (a : E) (x : E) => Real.exp ⟪a, x⟫ := by
    ext u
    simp only [Set.mem_image, MonoidHom.coe_mrange, Set.exists_range_iff]
    refine ⟨fun ⟨a, ha⟩ => ⟨a.toAdd, ?_⟩, fun ⟨a, ha⟩ => ⟨.ofAdd a, ?_⟩⟩ <;>
      rw [← ha] <;> ext x <;> simp
  have hmap := Submodule.mem_map_of_mem (f := FunLike.coeLinearMap ℝ C(K, ℝ)) hgA
  rw [Submodule.map_span, himg, Submodule.span_image] at hmap
  obtain ⟨G, hG, hGg⟩ := Submodule.mem_map.mp hmap
  refine ⟨G, hG, fun x hx => ?_⟩
  -- `funLeft` is definitionally precomposition by the inclusion `K → E`, and
  -- `FunLike.coeLinearMap` is definitionally the coercion of a continuous map to a function.
  have hGx : G x = (g : C(K, ℝ)) ⟨x, hx⟩ := congrFun hGg ⟨x, hx⟩
  rw [Real.dist_eq, abs_sub_comm, hGx]
  exact hg ⟨x, hx⟩

/-- **Density of ridge functions** (Pinkus, Theorem 3.2): the linear span of the functions
`x ↦ h ⟪a, x⟫`, with `a ∈ E` and `h : ℝ → ℝ` continuous, is dense on compact sets of every real
inner product space. -/
theorem denseOnCompacts_span_ridge :
    DenseOnCompacts ((Submodule.span ℝ
      {g : E → ℝ | ∃ (a : E) (h : ℝ → ℝ), Continuous h ∧ g = fun x => h ⟪a, x⟫}
        : Submodule ℝ (E → ℝ)) : Set (E → ℝ)) := by
  refine denseOnCompacts_span_exp_inner.of_approx (subset_trans (Submodule.span_mono ?_)
    (subset_closureOnCompacts _))
  rintro _ ⟨a, rfl⟩
  exact ⟨a, Real.exp, Real.continuous_exp, rfl⟩

/-- **Reduction to one variable** (Pinkus, Proposition 3.3): if the univariate networks with
activation `σ` are dense on compact subsets of `ℝ`, then the networks with activation `σ` are dense
on compact subsets of `E`. No regularity of `σ` is assumed. -/
theorem denseOnCompacts_shallowNetFunctions_of_real {σ : ℝ → ℝ}
    (hσ : DenseOnCompacts (shallowNetFunctions σ ℝ)) :
    DenseOnCompacts (shallowNetFunctions σ E) := by
  refine denseOnCompacts_span_ridge.of_approx ?_
  have hle : Submodule.span ℝ
      {g : E → ℝ | ∃ (a : E) (h : ℝ → ℝ), Continuous h ∧ g = fun x => h ⟪a, x⟫} ≤
      (shallowNetSubmodule σ E).closureOnCompacts := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, h, hh, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_closureOnCompacts, coe_shallowNetSubmodule]
    exact comp_mem_closureOnCompacts (e := fun x : E => ⟪a, x⟫) (by fun_prop)
      (fun _ hu => compInner_mem_shallowNetFunctions hu a) (hσ.mem_closureOnCompacts hh)
  simpa only [Submodule.coe_closureOnCompacts, coe_shallowNetSubmodule] using
    SetLike.coe_subset_coe.mpr hle

end TauCeti
