/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.GFinite
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.RepresentationTheory.Continuous.GFinite.Model
import TauCeti.RepresentationTheory.FDRep.Continuous

/-!
# Continuous locally finite representations

Let `G` be a monoid with a topology and `𝕜` a field with a topology. A representation `ρ` of `G` on
a `𝕜`-vector space `V` with no topology is _continuous and locally finite_ when the orbit of every
vector spans a finite-dimensional space and all matrix coefficients `g ↦ f (ρ g v)`, for `f` in the
algebraic dual, are continuous. The underlying `K`-representation of a compatible `(𝔤, K)`-module is
an example (`TauCeti.GKModule.IsCompatible.isContinuousGFinite`). So is every locally finite
representation with continuous orbit maps on a Hausdorff topological vector space over a complete
nontrivially normed field, in particular every finite-dimensional one.

When `𝕜` is `ℝ` or `ℂ`, every vector is the image of a vector of a continuous representation on a
Euclidean space along an intertwiner, which reduces statements about `ρ` to finite-dimensional
normed representations. For a compact group `G` such a representation is then semisimple; this is
`Representation.IsContinuousGFinite.isSemisimpleRepresentation`, in
`TauCeti/RepresentationTheory/Compact/Semisimple.lean`.

## Main definitions

* `Representation.IsContinuousGFinite`: the representation is continuous and locally finite.

## Main statements

* `Representation.IsContinuousGFinite.of_continuous_apply`: a locally finite representation on a
  Hausdorff topological vector space with continuous orbit maps is continuous and locally finite.
* `Representation.IsContinuousGFinite.of_separating`: continuity may be checked on functionals which
  separate the vectors.
* `Representation.isContinuousGFinite_iff_exists_sum`: a representation is continuous and locally
  finite exactly when every orbit map is a finite sum `ρ g v = ∑ i, c i g • u i` with continuous
  scalar functions `c i` and vectors `u i` independent of `g`.
* `Representation.IsContinuousGFinite.subrepresentation`: a subrepresentation of a continuous
  locally finite representation is one.
* `Representation.IsContinuousGFinite.comp`: so is its restriction along a continuous homomorphism.
* `Representation.IsContinuousGFinite.exists_model`: every vector comes from a continuous
  representation on a Euclidean space.

## References

* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

namespace Representation

variable {𝕜 G V : Type*} [Monoid G] [TopologicalSpace G] [AddCommGroup V]

/-- A representation on a vector space with no topology is **continuous and locally finite** when
every vector is `G`-finite and every matrix coefficient, against the algebraic dual, is
continuous. -/
structure IsContinuousGFinite [Field 𝕜] [TopologicalSpace 𝕜] [Module 𝕜 V]
    (ρ : Representation 𝕜 G V) : Prop where
  /-- The orbit of every vector spans a finite-dimensional space. -/
  isGFinite (v : V) : ρ.IsGFinite v
  /-- The matrix coefficients are continuous. -/
  continuous_dual_apply (f : Module.Dual 𝕜 V) (v : V) : Continuous fun g ↦ f (ρ g v)

namespace IsContinuousGFinite

/-- **Locally finite representations with continuous orbit maps** on a Hausdorff topological vector
space over a complete nontrivially normed field are continuous and locally finite: every functional
in the algebraic dual is continuous on the finite-dimensional span of an orbit. On a
finite-dimensional space `hfin` is `Representation.IsGFinite.of_finiteDimensional`. -/
theorem of_continuous_apply [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Module 𝕜 V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
    {ρ : Representation 𝕜 G V} (hρ : ∀ v, Continuous fun g ↦ ρ g v)
    (hfin : ∀ v, ρ.IsGFinite v) : ρ.IsContinuousGFinite where
  isGFinite := hfin
  continuous_dual_apply f v := by
    obtain ⟨W, _, hvW⟩ := (ρ.isGFinite_iff_exists_subrepresentation v).1 (hfin v)
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply,
      Subrepresentation.coe_toRepresentation_apply] using
        W.continuous_dual_apply_toRepresentation_of_finiteDimensional hρ
          (f ∘ₗ W.toSubmodule.subtype) ⟨v, hvW⟩

/-- For a locally finite representation, the continuity of the matrix coefficients may be checked on
a family of functionals which separates the vectors. -/
theorem of_separating [Field 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [Module 𝕜 V] {ρ : Representation 𝕜 G V} (hfin : ∀ v, ρ.IsGFinite v)
    {S : Set (Module.Dual 𝕜 V)} (hS : ∀ v ≠ 0, ∃ f ∈ S, f v ≠ 0)
    (hcont : ∀ f ∈ S, ∀ v, Continuous fun g ↦ f (ρ g v)) : ρ.IsContinuousGFinite where
  isGFinite := hfin
  continuous_dual_apply f v := by
    have := (ρ.isGFinite_iff v).1 (hfin v)
    obtain ⟨f', hf', h⟩ := f.exists_mem_span_eqOn hS (Submodule.span 𝕜 (Set.range fun g ↦ ρ g v))
    simp only [← h (Submodule.subset_span (Set.mem_range_self _))]
    clear h
    induction hf' using Submodule.span_induction with
    | mem f hf => exact hcont f hf v
    | zero => exact continuous_const
    | add f₁ f₂ _ _ h₁ h₂ => exact h₁.add h₂
    | smul c f _ h => exact h.const_smul c

/-- A subrepresentation of a continuous locally finite representation is one. -/
theorem subrepresentation [Field 𝕜] [TopologicalSpace 𝕜] [Module 𝕜 V] {ρ : Representation 𝕜 G V}
    (hρ : ρ.IsContinuousGFinite) (S : Subrepresentation ρ) :
    S.toRepresentation.IsContinuousGFinite where
  isGFinite v := (S.isGFinite_toRepresentation_iff v).2 (hρ.isGFinite v)
  continuous_dual_apply := S.continuous_dual_apply_toRepresentation hρ.continuous_dual_apply

/-- The restriction of a continuous locally finite representation along a continuous homomorphism is
one. -/
theorem comp [Field 𝕜] [TopologicalSpace 𝕜] [Module 𝕜 V] {ρ : Representation 𝕜 G V}
    (hρ : ρ.IsContinuousGFinite) {H : Type*} [Monoid H] [TopologicalSpace H] {j : H →* G}
    (hj : Continuous j) : IsContinuousGFinite (ρ.comp j) where
  isGFinite v := (hρ.isGFinite v).comp j
  continuous_dual_apply f v := (hρ.continuous_dual_apply f v).comp hj

/-- **Every vector comes from a finite-dimensional model**, over `ℝ` or `ℂ`. For every vector `v`
there are a continuous representation `π` on a Euclidean space and a linear map `T` intertwining `π`
with `ρ` whose range contains `v`. -/
theorem exists_model [RCLike 𝕜] [Module 𝕜 V] {ρ : Representation 𝕜 G V}
    (hρ : ρ.IsContinuousGFinite) (v : V) :
    ∃ (n : ℕ) (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin n))) (_ : Continuous π)
      (T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] V),
      (∀ g x, T (π g x) = ρ g (T x)) ∧ ∃ x, T x = v := by
  obtain ⟨S, _, hvS⟩ := (ρ.isGFinite_iff_exists_subrepresentation v).1 (hρ.isGFinite v)
  obtain ⟨T, π, hπ, hT⟩ :=
    S.toRepresentation.exists_equiv_contRepresentation_euclideanSpace_of_continuous
      (hρ.subrepresentation S).continuous_dual_apply
  refine ⟨_, π, hπ, S.toSubmodule.subtype ∘ₗ T.symm.toLinearMap, fun g x ↦ ?_,
    T ⟨v, hvS⟩, by simp⟩
  obtain ⟨y, rfl⟩ := T.surjective x
  simp [hT]

end IsContinuousGFinite

/-- **A representation is continuous and locally finite exactly when every orbit map is a finite
sum** `ρ g v = ∑ i, c i g • u i` with continuous scalar functions `c i` and vectors `u i`
independent of `g`. -/
theorem isContinuousGFinite_iff_exists_sum [Field 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousMul 𝕜] [Module 𝕜 V] {ρ : Representation 𝕜 G V} : ρ.IsContinuousGFinite ↔
    ∀ v, ∃ (ι : Type) (_ : Fintype ι) (c : ι → G → 𝕜) (u : ι → V),
      (∀ i, Continuous (c i)) ∧ ∀ g, ρ g v = ∑ i, c i g • u i := by
  refine ⟨fun hρ v ↦ ?_, fun h ↦ ⟨fun v ↦ ?_, fun f v ↦ ?_⟩⟩
  · obtain ⟨S, hS, hv⟩ := (ρ.isGFinite_iff_exists_subrepresentation v).1 (hρ.isGFinite v)
    let b := Module.finBasis 𝕜 S.toSubmodule
    choose f hf using fun i ↦ (b.coord i).exists_extend
    refine ⟨_, inferInstance, fun i g ↦ f i (ρ g v), fun i ↦ (b i : V),
      fun i ↦ hρ.continuous_dual_apply _ _, fun g ↦ ?_⟩
    -- `f i` extends the `i`-th coordinate of the basis `b` of `S`.
    have hfb (i) (x : S.toSubmodule) : f i x = b.repr x i := by
      rw [← b.coord_apply, ← hf i, LinearMap.comp_apply, Submodule.subtype_apply]
    have h := congrArg Subtype.val (b.sum_repr ⟨ρ g v, S.apply_mem_toSubmodule g hv⟩)
    simpa only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, ← hfb] using h.symm
  · obtain ⟨ι, _, c, u, -, h⟩ := h v
    have := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range u)
    refine IsGFinite.of_forall_apply_mem (W := Submodule.span 𝕜 (Set.range u)) fun g ↦ ?_
    rw [h]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨ι, _, c, u, hc, h⟩ := h v
    simp only [h, map_sum, map_smul, smul_eq_mul]
    fun_prop

end Representation
