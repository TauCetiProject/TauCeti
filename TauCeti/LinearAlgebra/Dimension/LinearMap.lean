/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Rank and finrank lemmas for linear maps

* `LinearMap.rank_equiv_comp_comp`: composing a linear map `f : M →ₗ[R] N` with linear
  equivalences on either side does not change its rank.
* `LinearMap.lift_rank_semilinearEquiv_comp_comp`: the same for semilinear equivalences, for a
  ring automorphism `σ` and its inverse `σ'`, across universes.
* `LinearMap.exists_smul_mem_range_of_rank_eq`: over an integral domain `R`, a linear map
  `f : M →ₗ[R] N` into a finite-rank module `N` (`Module.rank R N < Cardinal.aleph0`) whose range
  has full rank (`Module.rank R (LinearMap.range f) = Module.rank R N`) has torsion cokernel, i.e.,
  every `n : N` has a nonzero `R`-multiple in `LinearMap.range f`.
* `LinearMap.finrank_range_lcomp`: if `f` has finite-dimensional range, the range of
  precomposition `lcomp K U f` has dimension `finrank K (range f) * finrank K U`.
* `LinearMap.finrank_range_le_card_sub_of_map_basis_eq_zero`: a linear map killing the vectors
  `b i`, `i ∈ S`, of a finite basis `b` indexed by `ι` has range of dimension at most
  `Fintype.card ι - #S`.
* `LinearMap.finrank_le_finrank_add_of_forall_eq_zero`: if only `l = 0` is killed by the values
  `g y l` of a `K`-linear family `g` of `k`-linear forms on `W`, indexed by a finite-dimensional
  `K`-vector space `P`, and by `m` further linear forms, then `dim_k W ≤ dim_K P + m`.
-/

public section

universe v

namespace LinearMap

variable {R M M' : Type*} {N N' : Type v} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid N] [Module R N] [AddCommMonoid N']
  [Module R N']

section Semilinear

universe u₁ u₂

variable {N₁ : Type u₁} {N₂ : Type u₂} [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂]
  [Module R N₂] {σ σ' : R →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- Composing a linear map with semilinear equivalences on both sides, for a ring automorphism `σ`
and its inverse `σ'`, does not change its rank, even across universes. -/
theorem lift_rank_semilinearEquiv_comp_comp (e₁ : M' ≃ₛₗ[σ] M) (e₂ : N₁ ≃ₛₗ[σ'] N₂)
    (f : M →ₗ[R] N₁) :
    Cardinal.lift.{u₁} (e₂.toLinearMap ∘ₛₗ f ∘ₛₗ e₁.toLinearMap).rank =
      Cardinal.lift.{u₂} f.rank := by
  rw [rank, rank, range_comp, range_comp_of_range_eq_top _ e₁.range]
  let e := e₂.submoduleMap (range f)
  exact (lift_rank_eq_of_equiv_equiv σ' e.toAddEquiv
    (Function.bijective_iff_has_inverse.2 ⟨σ, fun _ ↦ RingHomInvPair.comp_apply_eq₂,
      fun _ ↦ RingHomInvPair.comp_apply_eq⟩) fun r m ↦ map_smulₛₗ e r m).symm

end Semilinear

/-- Composing a linear map with linear equivalences on both sides does not change its rank. -/
theorem rank_equiv_comp_comp (e₁ : M' ≃ₗ[R] M) (e₂ : N ≃ₗ[R] N') (f : M →ₗ[R] N) :
    (e₂.toLinearMap ∘ₗ f ∘ₗ e₁.toLinearMap).rank = f.rank := by
  simpa using lift_rank_semilinearEquiv_comp_comp e₁ e₂ f

/-- Over an integral domain `R`, if `f : M →ₗ[R] N` is a linear map into a finite-rank module `N`
(`Module.rank R N < Cardinal.aleph0`) with `Module.rank R (LinearMap.range f) = Module.rank R N`,
then every `n : N` has a nonzero `R`-multiple in `LinearMap.range f`. -/
theorem exists_smul_mem_range_of_rank_eq {R M N : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (h_lt : Module.rank R N < Cardinal.aleph0)
    (h : Module.rank R (LinearMap.range f) = Module.rank R N) (n : N) :
    ∃ t ≠ (0 : R), t • n ∈ LinearMap.range f := by
  have h_quot : Module.rank R (N ⧸ LinearMap.range f) = 0 := by
    have hadd := Submodule.rank_quotient_add_rank (LinearMap.range f)
    rw [h] at hadd
    exact Cardinal.eq_of_add_eq_add_right (hadd.trans (zero_add _).symm) h_lt
  obtain ⟨t, ht, hmem⟩ := rank_eq_zero_iff.mp h_quot ((LinearMap.range f).mkQ n)
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
  exact ⟨t, ht, hmem⟩

/-- The rank of precomposition by `f` is the rank of `f` times the target dimension.
Only the range of `f` needs to be finite-dimensional. -/
theorem finrank_range_lcomp {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (U : Type*) [AddCommGroup U] [Module K U]
    [FiniteDimensional K (range f)] :
    Module.finrank K (range (lcomp K U f)) =
      Module.finrank K (range f) * Module.finrank K U := by
  have h : lcomp K U f = lcomp K U f.rangeRestrict ∘ₗ lcomp K U (range f).subtype := by
    ext g x
    simp [lcomp_apply]
  have hs : Function.Surjective (lcomp K U (range f).subtype) := fun g ↦ g.exists_extend
  rw [h, range_comp_of_range_eq_top _ (range_eq_top.2 hs),
    finrank_range_of_inj (lcomp_injective_of_surjective (S := K) (N := U) _
      f.surjective_rangeRestrict),
    Module.finrank_linearMap]

/-- A linear map killing the vectors `b i`, `i ∈ S`, of a finite basis `b` indexed by `ι` has range
of dimension at most `Fintype.card ι - #S`: the range is spanned by the images of the other basis
vectors. -/
theorem finrank_range_le_card_sub_of_map_basis_eq_zero {R M N ι : Type*} [Semiring R]
    [StrongRankCondition R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [Fintype ι] (b : Module.Basis ι R M) (f : M →ₗ[R] N) (S : Finset ι)
    (hf : ∀ i ∈ S, f (b i) = 0) :
    Module.finrank R (range f) ≤ Fintype.card ι - S.card := by
  classical
  rw [b.range_eq_span_comp f, Submodule.span_range_eq_span_range_comp_of_eq_zero (w := f ∘ b)
    (Subtype.val : {i // i ∉ S} → ι) fun i hi ↦ hf i (by simpa using hi)]
  refine (finrank_range_le_card _).trans_eq ?_
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- Let `K ⊆ k` be fields, `P` a finite-dimensional `K`-vector space, `W` a `k`-vector space,
`g : P → (W →ₗ[k] k)` a `K`-linear map and `c j`, `j < m`, linear forms on `W`. If only `l = 0`
is killed by all `g y` and all `c j`, then `dim_k W ≤ dim_K P + m`: `l` embeds into
`(P →ₗ[K] k) × kᵐ`.

Generalizes `New.Variety.finrank_le_of_semilinear_and_dual` in
`src/Lib/Shimura/Deformation/TangentCount.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0). -/
theorem finrank_le_finrank_add_of_forall_eq_zero {K k P W : Type*} [Field K] [Field k]
    [Algebra K k] [AddCommGroup P] [Module K P] [FiniteDimensional K P] [AddCommGroup W]
    [Module k W] (g : P →ₗ[K] W →ₗ[k] k) {m : ℕ} (c : Fin m → Module.Dual k W)
    (h_zero : ∀ l : W, (∀ y, g y l = 0) → (∀ j, c j l = 0) → l = 0) :
    Module.finrank k W ≤ Module.finrank K P + m := by
  let Φ₁ : W →ₗ[k] P →ₗ[K] k :=
    { toFun l :=
        { toFun y := g y l
          map_add' y y' := by simp
          map_smul' a y := by simp [Algebra.smul_def] }
      map_add' l l' := by ext; simp
      map_smul' a l := by ext; simp }
  have hΦ : Function.Injective (Φ₁.prod (.pi c)) := (injective_iff_map_eq_zero _).mpr fun l hl ↦
    h_zero l (fun y ↦ LinearMap.congr_fun (congrArg Prod.fst hl) y)
      fun j ↦ congrFun (congrArg Prod.snd hl) j
  have := (Φ₁.prod (.pi c)).finrank_le_finrank_of_injective hΦ
  rwa [Module.finrank_prod, Module.finrank_linearMap_self, Module.finrank_fin_fun] at this

end LinearMap
