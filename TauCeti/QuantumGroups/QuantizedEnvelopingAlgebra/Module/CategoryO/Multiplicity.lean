/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CategoryO
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.GradedAction

import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Group.Submonoid.Finsupp
import TauCeti.Algebra.DirectSum.Module
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# Weight multiplicities and local finiteness in the category `O(U)`

Let `U` be the quantized enveloping algebra of a Cartan datum of any symmetrizable type. Two facts
about type-1 weight modules are proved here for every parameter `q`. The weight multiplicities
`dim M_μ` are additive on short exact sequences, if `M_μ` is finite-dimensional. They are also
additive on direct sums `⨁ₐ Qₐ`, for all modules with finite-dimensional `(Qₐ)_μ`; infinitely many
of these can be nonzero, and then `(⨁ₐ Qₐ)_μ` is infinite-dimensional. If the weights of
`M` lie in finitely many cones `λ - Q⁺`, then the positive half of `U` acts locally finitely on `M`:
a vector is killed by all but finitely many of its multidegree components. Both apply to the modules
in the category `O(U)`. Hence the quantum Casimir operator is defined on `O(U)` for generic `q`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.finrank_weightSpace_eq_add_of_exact`:
  `dim M_μ = dim N_μ + dim P_μ` for a short exact sequence `0 → N → M → P → 0`.
* `LinearEquiv.finrank_weightSpace_eq`: isomorphic modules have the same weight multiplicities.
* `TauCeti.QuantizedEnvelopingAlgebra.weightSpace_directSum`,
  `TauCeti.QuantizedEnvelopingAlgebra.finrank_weightSpace_directSum`: `(⨁ₐ Qₐ)_μ` is the sum of the
  `(Qₐ)_μ`, and `dim (⨁ₐ Qₐ)_μ = ∑ₐ dim (Qₐ)_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.finite_setOf_weightSpace_ne_bot_of_directSum`,
  `TauCeti.QuantizedEnvelopingAlgebra.finiteDimensional_weightSpace_directSum`: if the `(Qₐ)_μ` are
  finite-dimensional, then `(⨁ₐ Qₐ)_μ` is if and only if finitely many `(Qₐ)_μ` are nonzero.
* `IsTypeOneWeightModule.finrank_weightSpace_coker_le`,
  `IsTypeOneWeightModule.finrank_weightSpace_coker_lt`, in the same namespace: the multiplicities of
  the cokernel of `g : M → N` are at most those of `N`, and less at `μ` if `g` does not kill `M_μ`.
* `IsTypeOneWeightModule.isPositiveLocallyFinite_of_forall_exists_sub_mem_closure`, in the same
  namespace: the positive half acts locally finitely if the weights lie in finitely many cones.
* `TauCeti.QuantizedEnvelopingAlgebra.IsCategoryO.isPositiveLocallyFinite`: the case of a module in
  `O(U)`.

## References

* T. Tanisaki, *Characters of integrable highest weight modules over a quantum group*,
  arXiv:1506.00826, §4.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
  {P : Type*} [AddCommGroup P] [Module K P] [Module (QuantizedEnvelopingAlgebra D q) P]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) P]

/-! ### Isomorphic modules -/

/-- Isomorphic modules have the same weight multiplicities. -/
theorem _root_.LinearEquiv.finrank_weightSpace_eq
    (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] N) (mu : X) :
    finrank K (weightSpace D q M mu) = finrank K (weightSpace D q N mu) := by
  rw [← LinearMap.comap_weightSpace_of_injective g.toLinearMap g.injective mu]
  exact LinearEquiv.finrank_eq ((g.restrictScalars K).ofSubmodule' _)

/-! ### Direct sums -/

section DirectSum

open _root_.DirectSum

variable {A : Type*} {Q : A → Type*} [∀ a, AddCommGroup (Q a)] [∀ a, Module K (Q a)]
  [∀ a, Module (QuantizedEnvelopingAlgebra D q) (Q a)]
  [∀ a, IsScalarTower K (QuantizedEnvelopingAlgebra D q) (Q a)]

/-- The weight space `(⨁ₐ Qₐ)_μ` is the sum of the images of the `(Qₐ)_μ`. -/
theorem weightSpace_directSum [DecidableEq A] (mu : X) :
    weightSpace D q (⨁ a, Q a) mu = ⨆ a, (weightSpace D q (Q a) mu).map (lof K A Q a) := by
  classical
  refine le_antisymm (fun x hx => ?_) (iSup_le fun a => ?_)
  · rw [← sum_support_of x]
    exact sum_mem fun a _ => Submodule.mem_iSup_of_mem a ⟨x a,
      map_mem_weightSpace (component (QuantizedEnvelopingAlgebra D q) A Q a) hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact map_mem_weightSpace (lof (QuantizedEnvelopingAlgebra D q) A Q a) hx

private theorem iSupIndep_map_lof_weightSpace [DecidableEq A] (mu : X) :
    iSupIndep fun a => (weightSpace D q (Q a) mu).map (lof K A Q a) :=
  have h : toModule K A _ (lof K A Q) = LinearMap.id :=
    linearMap_ext K fun a => LinearMap.ext fun x => toModule_lof K a x
  (iSupIndep_range_of_toModule_injective (f := lof K A Q)
    (h ▸ Function.injective_id)).mono fun _ => LinearMap.map_le_range

/-- If `(⨁ₐ Qₐ)_μ` is finite-dimensional, then `μ` is a weight of only finitely many `Qₐ`. -/
theorem finite_setOf_weightSpace_ne_bot_of_directSum (mu : X)
    [FiniteDimensional K (weightSpace D q (⨁ a, Q a) mu)] :
    {a | weightSpace D q (Q a) mu ≠ ⊥}.Finite := by
  classical
  refine (Submodule.finite_ne_bot_of_iSupIndep
    ((iSupIndep_map_lof_weightSpace (D := D) (q := q) (Q := Q) mu).comap_subtype
      (S := weightSpace D q (⨁ a, Q a) mu))).subset fun a ha => ?_
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp ha
  refine (Submodule.ne_bot_iff _).mpr
    ⟨⟨lof K A Q a x, map_mem_weightSpace (lof (QuantizedEnvelopingAlgebra D q) A Q a) hx⟩,
      ⟨x, hx, rfl⟩, fun h => hx0 (of_injective a ?_)⟩
  rw [map_zero]
  exact congrArg Subtype.val h

/-- If `M ≃ ⨁ₐ Qₐ` and `M_μ` is finite-dimensional, then `μ` is a weight of only finitely many
`Qₐ`. -/
theorem _root_.LinearEquiv.finite_setOf_weightSpace_ne_bot
    (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] ⨁ a, Q a) (mu : X)
    [FiniteDimensional K (weightSpace D q M mu)] :
    {a | weightSpace D q (Q a) mu ≠ ⊥}.Finite := by
  have h := LinearMap.comap_weightSpace_of_injective g.toLinearMap g.injective mu
  have : FiniteDimensional K
      ((weightSpace D q (⨁ a, Q a) mu).comap (g.restrictScalars K : M →ₗ[K] ⨁ a, Q a)) :=
    h ▸ inferInstance
  have : FiniteDimensional K (weightSpace D q (⨁ a, Q a) mu) :=
    Module.Finite.equiv ((g.restrictScalars K).ofSubmodule' _)
  exact finite_setOf_weightSpace_ne_bot_of_directSum mu

/-- If the `(Qₐ)_μ` are finite-dimensional and only finitely many of them are nonzero, then
`(⨁ₐ Qₐ)_μ` is finite-dimensional. -/
theorem finiteDimensional_weightSpace_directSum (mu : X)
    [∀ a, FiniteDimensional K (weightSpace D q (Q a) mu)]
    (h : {a | weightSpace D q (Q a) mu ≠ ⊥}.Finite) :
    FiniteDimensional K (weightSpace D q (⨁ a, Q a) mu) := by
  classical
  have : Finite {a // (weightSpace D q (Q a) mu).map (lof K A Q a) ≠ ⊥} :=
    (h.subset (t := {a | (weightSpace D q (Q a) mu).map (lof K A Q a) ≠ ⊥}) fun a ha hbot =>
      ha (by rw [hbot, Submodule.map_bot])).to_subtype
  rw [weightSpace_directSum, ← iSup_ne_bot_subtype]
  infer_instance

/-- **Weight multiplicities are additive on direct sums**: `dim (⨁ₐ Qₐ)_μ = ∑ₐ dim (Qₐ)_μ` if the
`(Qₐ)_μ` are finite-dimensional. If infinitely many of them are nonzero, then `(⨁ₐ Qₐ)_μ` is
infinite-dimensional and both sides are zero. -/
theorem finrank_weightSpace_directSum (mu : X)
    [∀ a, FiniteDimensional K (weightSpace D q (Q a) mu)] :
    finrank K (weightSpace D q (⨁ a, Q a) mu) = ∑ᶠ a, finrank K (weightSpace D q (Q a) mu) := by
  classical
  rw [weightSpace_directSum, finrank_iSup_eq_finsum_finrank_of_iSupIndep
    (iSupIndep_map_lof_weightSpace mu)]
  exact finsum_congr fun a =>
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (of_injective a) _)).symm

end DirectSum

namespace IsTypeOneWeightModule

/-- **Weight multiplicities are additive on short exact sequences** of type-1 weight modules. -/
theorem finrank_weightSpace_eq_add_of_exact (hM : IsTypeOneWeightModule D q M) (mu : X)
    [FiniteDimensional K (weightSpace D q M mu)]
    {g : N →ₗ[QuantizedEnvelopingAlgebra D q] M} {p : M →ₗ[QuantizedEnvelopingAlgebra D q] P}
    (hg : Function.Injective g) (hp : Function.Surjective p) (hgp : Function.Exact g p) :
    finrank K (weightSpace D q M mu) =
      finrank K (weightSpace D q N mu) + finrank K (weightSpace D q P mu) := by
  have hker : weightSpace D q M mu ⊓ LinearMap.ker (p.restrictScalars K) =
      (weightSpace D q N mu).map (g.restrictScalars K) := by
    ext m
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.restrictScalars_apply, hgp m,
      ← LinearMap.comap_weightSpace_of_injective g hg mu, Submodule.map_comap_eq]
    simp [and_comm]
  rw [← (p.restrictScalars K).finrank_map_add_finrank_inf_ker (weightSpace D q M mu), hker,
    map_weightSpace_of_surjective hM p hp, add_comm]
  exact congrArg (· + _) (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective
    (g.restrictScalars K) hg (weightSpace D q N mu))).symm

/-- The multiplicities of the cokernel of `g : M → N` are at most those of `N`. -/
theorem finrank_weightSpace_coker_le {M : Type*} [AddCommGroup M]
    [Module (QuantizedEnvelopingAlgebra D q) M] (hN : IsTypeOneWeightModule D q N)
    (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) (mu : X)
    [FiniteDimensional K (weightSpace D q N mu)] :
    finrank K (weightSpace D q (N ⧸ LinearMap.range g) mu) ≤ finrank K (weightSpace D q N mu) := by
  rw [← map_weightSpace_of_surjective hN _ (LinearMap.range g).mkQ_surjective]
  exact Submodule.finrank_map_le _ _

/-- If `g : M → N` does not kill `M_μ`, then the multiplicity of `μ` in the cokernel of `g` is less
than that in `N`. -/
theorem finrank_weightSpace_coker_lt (hN : IsTypeOneWeightModule D q N)
    {g : M →ₗ[QuantizedEnvelopingAlgebra D q] N} {mu : X}
    [FiniteDimensional K (weightSpace D q N mu)] {m : M} (hm : m ∈ weightSpace D q M mu)
    (hgm : g m ≠ 0) :
    finrank K (weightSpace D q (N ⧸ LinearMap.range g) mu) < finrank K (weightSpace D q N mu) := by
  rw [← map_weightSpace_of_surjective hN _ (LinearMap.range g).mkQ_surjective,
    ← ((LinearMap.range g).mkQ.restrictScalars K).finrank_map_add_finrank_inf_ker
      (weightSpace D q N mu)]
  refine Nat.lt_add_of_pos_right (Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr
    ⟨g m, ⟨map_mem_weightSpace g hm, ?_⟩, hgm⟩))
  simp

/-- If the weights of a type-1 weight module lie in finitely many cones `λ - Q⁺`, then the positive
half acts locally finitely. -/
theorem isPositiveLocallyFinite_of_forall_exists_sub_mem_closure (hM : IsTypeOneWeightModule D q M)
    {S : Set X} (hS : S.Finite) (hcone : ∀ mu, weightSpace D q M mu ≠ ⊥ →
      ∃ lam ∈ S, lam - mu ∈ AddSubmonoid.closure (Set.range D.root)) :
    IsPositiveLocallyFinite D q M := by
  refine isPositiveLocallyFinite_iff.mpr fun m => ?_
  have hm : m ∈ ⨆ mu, weightSpace D q M mu := isTypeOneWeightModule_iff.mp hM ▸ Submodule.mem_top
  induction hm using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb =>
    refine (ha.union hb).subset fun γ ⟨x, hx, h⟩ => ?_
    by_contra hγ
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not] at hγ
    exact h (by rw [smul_add, hγ.1 x hx, hγ.2 x hx, add_zero])
  | mem mu m hm =>
    have hinj : Function.Injective fun γ : ι →₀ ℕ => mu + D.degreeWeight γ :=
      (add_right_injective mu).comp D.degreeWeight_injective
    refine (hS.biUnion fun lam _ => (D.finite_setOf_exists_add_eq_and_exists_eq_sub lam
      mu).preimage hinj.injOn).subset fun γ ⟨x, hx, hxm⟩ => ?_
    obtain ⟨lam, hlam, hsub⟩ := hcone _ ((Submodule.ne_bot_iff _).mpr
      ⟨_, positiveHalf_smul_mem_weightSpace hm hx rfl, hxm⟩)
    obtain ⟨δ, hδ⟩ := D.mem_closure_range_root_iff.mp hsub
    refine Set.mem_biUnion hlam ⟨⟨δ, ?_⟩, γ, ?_⟩
    · rw [← D.degreeWeight_def, hδ, add_sub_cancel]
    · rw [← D.degreeWeight_def, add_sub_cancel_left]

end IsTypeOneWeightModule

/-- The positive half acts locally finitely on every module in `O(U)`. -/
theorem IsCategoryO.isPositiveLocallyFinite (hM : IsCategoryO D q M) :
    IsPositiveLocallyFinite D q M :=
  let ⟨_, hS, hcone⟩ := hM.exists_finite_forall_sub_mem_closure
  hM.isTypeOneWeightModule.isPositiveLocallyFinite_of_forall_exists_sub_mem_closure hS hcone

end TauCeti.QuantizedEnvelopingAlgebra
