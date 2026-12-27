/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Invariant

/-!
# Weight modules with locally nilpotent operators

Let `A` be an algebra over a commutative ring `R`, and let `t : τ → A` be a family of elements. For
`χ : τ → R` the *joint weight space* of an `A`-module `M` is the set of `m ∈ M` with
`t a • m = χ a • m` for all `a`. Fix a family `χ : X → τ → R` of weights and sequences
`e j : ℕ → A`. The module `M` is a *nilpotent weight module* if it is the sum of its weight spaces,
and for every `m` and `j` the `e j n • m` are zero for all large `n`.

The example in mind is the divided-power form of a quantized enveloping algebra: `t` is the family
of toral generators, `X` is the weight lattice, and the `e j` are the sequences of divided powers
`Eᵢ^(n)` and `Fᵢ^(n)`. The nilpotent weight modules are then the type-1 modules. With only the
`Fᵢ^(n)` they are the type-1 modules over a Borel subalgebra. No relation between the elements of
`A` is assumed.

Quotients and sums of nilpotent weight modules are nilpotent weight modules. For submodules, and for
the independence of the weight spaces, the weights must be separated by units: for `μ ≠ ν` some
`χ μ a - χ ν a` is a unit of `R`. Over a field this says that the weights are distinct. Over `ℤ` let
`t` act on `ℤ²` as the diagonal matrix with entries `0` and `2`. Then the submodule of the `(a, b)`
with `a - b` even is not the sum of its weight spaces for the weights `0` and `2`.

## Main definitions

* `TauCeti.jointWeightSpace t χ M`: the vectors on which every `t a` acts by `χ a`.
* `TauCeti.IsNilpotentWeightModule t χ e M`: `M` is a nilpotent weight module.

## Main results

* `TauCeti.iSupIndep_jointWeightSpace`: weight spaces for weights separated by units are
  independent.
* `TauCeti.IsNilpotentWeightModule.of_iSup_range_eq_top`,
  `TauCeti.IsNilpotentWeightModule.of_surjective`, `TauCeti.IsNilpotentWeightModule.of_injective`:
  sums, quotients and submodules of nilpotent weight modules.
* `TauCeti.IsNilpotentWeightModule.of_isNoetherian`: on a Noetherian sum of weight spaces, operators
  that shift the weights are locally nilpotent.
-/

public section

open Filter

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {τ X σ : Type*}

section JointWeightSpace

variable (t : τ → A) (χ : τ → R) (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
  [IsScalarTower R A M]

/-- The vectors of `M` on which every `t a` acts by the scalar `χ a`. -/
def jointWeightSpace : Submodule R M where
  carrier := {m | ∀ a, t a • m = χ a • m}
  zero_mem' a := by rw [smul_zero, smul_zero]
  add_mem' hm hm' a := by rw [smul_add, smul_add, hm a, hm' a]
  smul_mem' r m hm a := by rw [smul_algebra_smul_comm, hm a, smul_comm]

variable {t χ M}

theorem mem_jointWeightSpace {m : M} :
    m ∈ jointWeightSpace t χ M ↔ ∀ a, t a • m = χ a • m :=
  Iff.rfl

variable (t χ M) in
/-- The joint weight space is the joint eigenspace of the operators `t a • ·`. -/
theorem jointWeightSpace_eq_iInf_eigenspace : jointWeightSpace t χ M =
    ⨅ a, Module.End.eigenspace (DistribSMul.toLinearMap R M (t a)) (χ a) := by
  ext m
  simp only [mem_jointWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    DistribSMul.toLinearMap_apply]

variable {M' : Type*} [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']

/-- An `A`-linear map preserves joint weight spaces. -/
theorem _root_.LinearMap.map_mem_jointWeightSpace (g : M →ₗ[A] M') {m : M}
    (hm : m ∈ jointWeightSpace t χ M) : g m ∈ jointWeightSpace t χ M' :=
  fun a => by rw [← map_smul, hm a, LinearMap.map_smul_of_tower]

/-- An injective `A`-linear map detects joint weight spaces. -/
theorem _root_.LinearMap.map_mem_jointWeightSpace_iff {g : M →ₗ[A] M'} (hg : Function.Injective g)
    {m : M} : g m ∈ jointWeightSpace t χ M' ↔ m ∈ jointWeightSpace t χ M :=
  ⟨fun hm a => hg (by rw [map_smul, hm a, LinearMap.map_smul_of_tower]),
    g.map_mem_jointWeightSpace⟩

end JointWeightSpace

variable {t : τ → A} {χ : X → τ → R} {e : σ → ℕ → A}
  {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  {M' : Type*} [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']

/-- If the weights are separated by units, an `A`-submodule that contains a finite sum of vectors of
different weights contains each of them. -/
theorem _root_.Submodule.mem_of_sum_mem_jointWeightSpace
    (hχ : Pairwise fun μ ν => ∃ a, IsUnit (χ μ a - χ ν a)) (N : Submodule A M) {s : Finset X}
    {v : X → M} (hv : ∀ μ ∈ s, v μ ∈ jointWeightSpace t (χ μ) M) (hs : ∑ μ ∈ s, v μ ∈ N) {μ : X}
    (hμ : μ ∈ s) : v μ ∈ N :=
  (N.restrictScalars R).mem_of_sum_mem_iInf_eigenspace_of_isUnit_sub
    (f := fun a => DistribSMul.toLinearMap R M (t a)) (fun a _ hm => N.smul_mem (t a) hm)
    (fun _ _ _ _ h => hχ h) (fun ν hν => jointWeightSpace_eq_iInf_eigenspace t (χ ν) M ▸ hv ν hν)
    hs hμ

variable (t M) in
/-- **Joint weight spaces for weights that are separated by units are independent.** -/
theorem iSupIndep_jointWeightSpace (hχ : Pairwise fun μ ν => ∃ a, IsUnit (χ μ a - χ ν a)) :
    iSupIndep fun μ => jointWeightSpace t (χ μ) M := by
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s v hv hs μ hμ => ?_
  exact (Submodule.mem_bot A).1 ((⊥ : Submodule A M).mem_of_sum_mem_jointWeightSpace hχ hv
    ((Submodule.mem_bot A).2 hs) hμ)

variable (t χ e M) in
/-- `M` is a *nilpotent weight module* for the elements `t a`, the weights `χ μ` and the sequences
`e j` if it is the sum of its weight spaces, and `e j n • m = 0` for all large `n`, for every `j`
and every `m`. -/
structure IsNilpotentWeightModule : Prop where
  iSup_jointWeightSpace : ⨆ μ, jointWeightSpace t (χ μ) M = ⊤
  eventually_smul_eq_zero (m : M) (j : σ) : ∀ᶠ n in atTop, e j n • m = 0

namespace IsNilpotentWeightModule

/-- A module that is the sum of the images of nilpotent weight modules is a nilpotent weight
module. -/
theorem of_iSup_range_eq_top {κ : Type*} {N : κ → Type*} [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (N i)] [∀ i, Module A (N i)] [∀ i, IsScalarTower R A (N i)]
    (hN : ∀ i, IsNilpotentWeightModule t χ e (N i)) (g : ∀ i, N i →ₗ[A] M)
    (hg : ⨆ i, LinearMap.range (g i) = ⊤) : IsNilpotentWeightModule t χ e M where
  iSup_jointWeightSpace := by
    have h : ⨆ i, ((LinearMap.range (g i)).restrictScalars R) = ⊤ := by
      rw [← Submodule.restrictScalars_iSup, hg, Submodule.restrictScalars_top]
    refine top_le_iff.1 (h ▸ iSup_le fun i => ?_)
    rintro _ ⟨m, rfl⟩
    have hle : ⨆ μ, jointWeightSpace t (χ μ) (N i) ≤
        (⨆ μ, jointWeightSpace t (χ μ) M).comap ((g i).restrictScalars R) :=
      iSup_le fun μ m hm => Submodule.mem_iSup_of_mem μ ((g i).map_mem_jointWeightSpace hm)
    exact hle ((hN i).iSup_jointWeightSpace ▸ Submodule.mem_top)
  eventually_smul_eq_zero m j := by
    refine Submodule.iSup_induction _ (motive := fun m => ∀ᶠ n in atTop, e j n • m = 0)
      (hg ▸ Submodule.mem_top : m ∈ ⨆ i, LinearMap.range (g i)) ?_ (by simp) ?_
    · rintro i _ ⟨m, rfl⟩
      filter_upwards [(hN i).eventually_smul_eq_zero m j] with n hn
      rw [← map_smul, hn, map_zero]
    · intro x y hx hy
      filter_upwards [hx, hy] with n hx hy
      rw [smul_add, hx, hy, add_zero]

/-- Quotients of nilpotent weight modules are nilpotent weight modules. -/
theorem of_surjective (h : IsNilpotentWeightModule t χ e M) (g : M →ₗ[A] M')
    (hg : Function.Surjective g) : IsNilpotentWeightModule t χ e M' :=
  of_iSup_range_eq_top (fun _ : Unit => h) (fun _ => g)
    (by rw [iSup_const, LinearMap.range_eq_top.2 hg])

/-- Being a nilpotent weight module is invariant under `A`-linear equivalences. -/
theorem of_linearEquiv (h : IsNilpotentWeightModule t χ e M) (g : M ≃ₗ[A] M') :
    IsNilpotentWeightModule t χ e M' :=
  h.of_surjective g.toLinearMap g.surjective

/-- If the weights are separated by units, submodules of nilpotent weight modules are nilpotent
weight modules. -/
theorem of_injective (hχ : Pairwise fun μ ν => ∃ a, IsUnit (χ μ a - χ ν a))
    (h : IsNilpotentWeightModule t χ e M) (g : M' →ₗ[A] M) (hg : Function.Injective g) :
    IsNilpotentWeightModule t χ e M' where
  iSup_jointWeightSpace := by
    refine eq_top_iff.2 fun m _ => ?_
    obtain ⟨v, hv, hm⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
      (h.iSup_jointWeightSpace ▸ Submodule.mem_top : g m ∈ ⨆ μ, jointWeightSpace t (χ μ) M)
    -- The components of `g m` lie in the range of `g`, and their preimages are weight vectors.
    have hmem : ∀ μ ∈ v.support, v μ ∈ LinearMap.range g := fun μ hμ =>
      (LinearMap.range g).mem_of_sum_mem_jointWeightSpace hχ (fun ν _ => hv ν)
        (hm.symm ▸ ⟨m, rfl⟩ : v.sum (fun _ x => x) ∈ LinearMap.range g) hμ
    choose! w hw using hmem
    have hsum : m = ∑ μ ∈ v.support, w μ :=
      hg (by rw [map_sum, Finset.sum_congr rfl hw, ← hm, Finsupp.sum])
    rw [hsum]
    exact sum_mem fun μ hμ => Submodule.mem_iSup_of_mem μ
      ((LinearMap.map_mem_jointWeightSpace_iff hg).1 ((hw μ hμ).symm ▸ hv μ))
  eventually_smul_eq_zero m j := by
    filter_upwards [h.eventually_smul_eq_zero (g m) j] with n hn
    exact hg (by rw [map_smul, hn, map_zero])

/-- If the weights are separated by units, a nilpotent weight module is the direct sum of its weight
spaces. -/
theorem isInternal_jointWeightSpace [DecidableEq X]
    (hχ : Pairwise fun μ ν => ∃ a, IsUnit (χ μ a - χ ν a)) (h : IsNilpotentWeightModule t χ e M) :
    DirectSum.IsInternal fun μ => jointWeightSpace t (χ μ) M :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_jointWeightSpace t M hχ)
    h.iSup_jointWeightSpace

/-- Let `B` be a second algebra that acts on `M`. If the elements `t' i` and `e' j n` of `B` act on
`M` as some of the `t a` and `e j n`, then a nilpotent weight module over `A` is one over `B`. -/
theorem of_smul_eq {B : Type*} [Ring B] [Algebra R B] [Module B M] [IsScalarTower R B M]
    {τ' σ' : Type*} {t' : τ' → B} {e' : σ' → ℕ → B} (h : IsNilpotentWeightModule t χ e M)
    (a : τ' → τ) (b : σ' → σ) (ht : ∀ i (m : M), t' i • m = t (a i) • m)
    (he : ∀ j n (m : M), e' j n • m = e (b j) n • m) :
    IsNilpotentWeightModule t' (fun μ i => χ μ (a i)) e' M where
  iSup_jointWeightSpace := top_le_iff.1 (h.iSup_jointWeightSpace ▸
    iSup_mono fun _ m hm i => (ht i m).trans (hm (a i)))
  eventually_smul_eq_zero m j := by
    simpa only [he] using h.eventually_smul_eq_zero m (b j)

/-- Let `M` be a Noetherian module that is the sum of its weight spaces, for weights that are
separated by units. If `e j n` maps the weight `μ` to the weight `s j n μ`, and the weights
`s j n μ` are distinct for different `n`, then `M` is a nilpotent weight module, because it has only
finitely many weights. -/
theorem of_isNoetherian [IsNoetherian R M]
    (hχ : Pairwise fun μ ν => ∃ a, IsUnit (χ μ a - χ ν a))
    (h : ⨆ μ, jointWeightSpace t (χ μ) M = ⊤) {s : σ → ℕ → X → X}
    (hs : ∀ j μ, Function.Injective fun n => s j n μ)
    (he : ∀ j n μ, ∀ m ∈ jointWeightSpace t (χ μ) M,
      e j n • m ∈ jointWeightSpace t (χ (s j n μ)) M) : IsNilpotentWeightModule t χ e M where
  iSup_jointWeightSpace := h
  eventually_smul_eq_zero m j := by
    have hfin : {μ | jointWeightSpace t (χ μ) M ≠ ⊥}.Finite :=
      WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_jointWeightSpace t M hχ)
    refine Submodule.iSup_induction _ (motive := fun m => ∀ᶠ n in atTop, e j n • m = 0)
      (h ▸ Submodule.mem_top : m ∈ ⨆ μ, jointWeightSpace t (χ μ) M) ?_ (by simp) ?_
    · intro μ m hm
      have := (hs j μ).tendsto_cofinite.eventually hfin.eventually_cofinite_notMem
      rw [Nat.cofinite_eq_atTop] at this
      filter_upwards [this] with n hn
      exact (Submodule.mem_bot R).1 (not_not.1 hn ▸ he j n μ m hm)
    · intro x y hx hy
      filter_upwards [hx, hy] with n hx hy
      rw [smul_add, hx, hy, add_zero]

end IsNilpotentWeightModule

end TauCeti
