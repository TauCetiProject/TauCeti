/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Order.SupIndep
public import TauCeti.LinearAlgebra.Contraction

/-!
# Submodules of spaces of linear maps

## Linear maps with range in a submodule

Let `N` be a submodule of an `A`-module `V`, and let `k` be a semiring of auxiliary scalars that
acts on `V` compatibly with `A`. The linear maps `M →ₗ[A] V` with range in `N` form a `k`-submodule
of `M →ₗ[A] V`. It is the range of the composition with the inclusion of `N`, that is,
`LinearMap.range (N.subtype.compRight k)`.

* `Submodule.mem_range_compRight_subtype`: a linear map is in this submodule if and only if its
  range lies in `N`.
* `Submodule.compRightSubtypeEquiv`: the linear maps from `M` to `N` are the linear maps from `M` to
  `V` with range in `N`.
* `iSupIndep.range_compRight_subtype`: for independent submodules `N i` of `V`, the submodules of
  the maps with range in `N i` are independent.

## Subspaces stable under composition

A subspace of `Hom(V, W)` stable under composition with every endomorphism of the source and
of the target is either zero or the whole space, when `V` is finite-dimensional. This is the
linear-algebra input to irreducibility of two-sided Hom representations
(`Submodule.eq_bot_or_eq_top_of_comp_mem`).
-/

public section

section RangeLE

variable {k A M V : Type*} [Semiring k] [Semiring A] [SMul k A] [AddCommMonoid M] [Module A M]
  [AddCommMonoid V] [Module A V] [Module k V] [IsScalarTower k A V] [SMulCommClass A k V]

namespace Submodule

/-- A linear map is a composition with the inclusion of `N` if and only if its range lies in
`N`. -/
theorem mem_range_compRight_subtype {N : Submodule A V} {f : M →ₗ[A] V} :
    f ∈ LinearMap.range (N.subtype.compRight k (M := M)) ↔ LinearMap.range f ≤ N := by
  refine ⟨?_, fun hf ↦ ⟨f.codRestrict N fun m ↦ hf (LinearMap.mem_range_self f m),
    LinearMap.subtype_comp_codRestrict ..⟩⟩
  rintro ⟨g, rfl⟩
  exact (LinearMap.range_comp_le_range g _).trans N.range_subtype.le

variable (k M) in
/-- The linear maps from `M` to a submodule `N` of `V` are the linear maps from `M` to `V` with
range in `N`. -/
noncomputable def compRightSubtypeEquiv (N : Submodule A V) :
    (M →ₗ[A] N) ≃ₗ[k] LinearMap.range (N.subtype.compRight k (M := M)) :=
  LinearEquiv.ofInjective _ N.subtype_injective.injective_linearMapComp_left

@[simp]
theorem coe_compRightSubtypeEquiv_apply (N : Submodule A V) (f : M →ₗ[A] N) :
    (N.compRightSubtypeEquiv k M f : M →ₗ[A] V) = N.subtype ∘ₗ f :=
  (rfl)

@[simp]
theorem coe_compRightSubtypeEquiv_symm_apply (N : Submodule A V)
    (f : LinearMap.range (N.subtype.compRight k (M := M))) (m : M) :
    ((N.compRightSubtypeEquiv k M).symm f m : V) = (f : M →ₗ[A] V) m := by
  obtain ⟨g, rfl⟩ := (N.compRightSubtypeEquiv k M).surjective f
  simp

end Submodule

variable (k M) in
/-- If the submodules `N i` of `V` are independent, then the submodules of the linear maps `M → V`
with range in `N i` are independent. -/
theorem iSupIndep.range_compRight_subtype {ι : Type*} {N : ι → Submodule A V} (hN : iSupIndep N) :
    iSupIndep fun i ↦ LinearMap.range ((N i).subtype.compRight k (M := M)) := by
  refine iSupIndep_def.mpr fun i ↦ Submodule.disjoint_def.mpr fun f hf hf' ↦ LinearMap.ext fun m ↦
    Submodule.disjoint_def.mp (iSupIndep_def.mp hN i) (f m)
      (Submodule.mem_range_compRight_subtype.mp hf (LinearMap.mem_range_self f m)) ?_
  -- Evaluation at `m` sends the maps with range in `N j` to `N j`.
  have hle : ⨆ j, ⨆ _ : j ≠ i, LinearMap.range ((N j).subtype.compRight k (M := M)) ≤
      ((⨆ j, ⨆ _ : j ≠ i, N j).restrictScalars k).comap (LinearMap.applyₗ' k m) :=
    iSup₂_le fun j hj g hg ↦ Submodule.mem_iSup_of_mem j <| Submodule.mem_iSup_of_mem hj <|
      Submodule.mem_range_compRight_subtype.mp hg (LinearMap.mem_range_self g m)
  exact hle hf'

end RangeLE

namespace Submodule

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k V]

/-- A subspace of linear maps closed under arbitrary precomposition and postcomposition is
either zero or the whole space. Only the source needs to be finite-dimensional. -/
theorem eq_bot_or_eq_top_of_comp_mem (N : Submodule k (V →ₗ[k] W))
    (hleft : ∀ (a : Module.End k W) ⦃f⦄, f ∈ N → a.comp f ∈ N)
    (hright : ∀ (a : Module.End k V) ⦃f⦄, f ∈ N → f.comp a ∈ N) :
    N = ⊥ ∨ N = ⊤ := by
  refine or_iff_not_imp_left.mpr fun hN ↦ ?_
  obtain ⟨f, hf, hne⟩ := N.ne_bot_iff.mp hN
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := DFunLike.ne_iff.mp hne
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k hv
  have hrank (φ : Module.Dual k V) (w : W) : φ.smulRight w ∈ N := by
    convert hleft (l.smulRight w) (hright (φ.smulRight v) hf) using 1
    ext
    simp [hl]
  exact N.eq_top_iff'.mpr fun F ↦ LinearMap.induction_on_smulRight F hrank fun _ _ ↦ N.add_mem

end Submodule
