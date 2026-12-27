/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.Module.Submodule.ISupRange
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Invariant
import TauCeti.Order.CompactlyGenerated

/-!
# Weight modules with eventually vanishing sequences of operators

Let `A` be an algebra over a commutative semiring `R`, and let `t : τ → A` be a family of elements.
For `χ : τ → R` the *joint weight space* of an `A`-module `M` is the set of `m ∈ M` with
`t a • m = χ a • m` for all `a`. Fix a family `χ : X → τ → R` of weights and sequences
`e j : ℕ → A`. The module `M` is a *nilpotent weight module* if it is the sum of its weight spaces,
and for every `m` and `j` the `e j n • m` are zero for all large `n`.

The example in mind is the divided-power form of a quantized enveloping algebra: `t` is the family
of toral generators, `X` is the weight lattice, and the `e j` are the sequences of divided powers
`Eᵢ^(n)` and `Fᵢ^(n)`. The nilpotent weight modules are then the type-1 modules. With only the
`Fᵢ^(n)` they are the type-1 modules over a Borel subalgebra. No relation between the elements of
`A` is assumed.

Quotients and sums of nilpotent weight modules are nilpotent weight modules. If `R` is a ring and
the weights are separated by units, then the weight spaces are independent, and submodules of
nilpotent weight modules are nilpotent weight modules. Here separated by units means that for `μ ≠
ν` some `χ μ a - χ ν a` is a unit of `R`. Over a field this says that the weights are distinct. Both
conclusions can fail for distinct weights that are not separated by units. On the `ℤ`-module `ℤ/2`
with `t = 0`, the weight spaces for `0` and `2` are both the whole module. Over `ℤ` let `t` act on
`ℤ²` as the diagonal matrix with entries `0` and `2`. Then the submodule of the `(a, b)` with `a -
b` even is not the sum of its weight spaces for the weights `0` and `2`.

## Main definitions

* `TauCeti.jointWeightSpace t χ M`: the vectors on which every `t a` acts by `χ a`.
* `TauCeti.IsNilpotentWeightModule t χ e M`: `M` is a nilpotent weight module.

## Main results

* `TauCeti.iSupIndep_jointWeightSpace`: weight spaces for weights separated by units are
  independent.
* `TauCeti.IsNilpotentWeightModule.of_iSup_range_eq_top`,
  `TauCeti.IsNilpotentWeightModule.of_surjective`, `TauCeti.IsNilpotentWeightModule.of_injective`:
  sums, quotients and submodules of nilpotent weight modules.
* `TauCeti.IsNilpotentWeightModule.of_finite`: let `M` be finite over `R` and the sum of its weight
  spaces, for weights separated by units. If `e j n` maps the weight `μ` to a weight `s j n μ`, and
  for fixed `j` and `μ` the `s j n μ` leave every finite set of weights as `n` grows, then every
  vector is killed by `e j n` for all large `n`.
-/

public section

open Filter

namespace TauCeti

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {τ X σ : Type*}

section JointWeightSpace

variable (t : τ → A) (χ : τ → R) (M : Type*) [AddCommMonoid M] [Module R M] [Module A M]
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

variable {M' : Type*} [AddCommMonoid M'] [Module R M'] [Module A M'] [IsScalarTower R A M']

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
  {M : Type*} [AddCommMonoid M] [Module R M] [Module A M]

omit [Algebra R A] in
/-- Let `M` be the sum of the images of maps `g i`, and let `u : α → A` be a family of elements. If
every element of these images is killed by `u n` eventually along a filter, then so is every element
of `M`. -/
theorem eventually_smul_eq_zero_of_iSup_range_eq_top {κ α : Type*} {l : Filter α} {u : α → A}
    {N : κ → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] {g : ∀ i, N i →ₗ[R] M}
    (hg : ⨆ i, LinearMap.range (g i) = ⊤) (h : ∀ i x, ∀ᶠ n in l, u n • g i x = 0) (m : M) :
    ∀ᶠ n in l, u n • m = 0 := by
  induction m using iSup_range_induction g hg with
  | image i x => exact h i x
  | zero => simp
  | add x y hx hy =>
    filter_upwards [hx, hy] with n hx hy
    rw [smul_add, hx, hy, add_zero]

variable [IsScalarTower R A M]
  {M' : Type*} [AddCommMonoid M'] [Module R M'] [Module A M'] [IsScalarTower R A M']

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
theorem of_iSup_range_eq_top {κ : Type*} {N : κ → Type*} [∀ i, AddCommMonoid (N i)]
    [∀ i, Module R (N i)] [∀ i, Module A (N i)] [∀ i, IsScalarTower R A (N i)]
    (hN : ∀ i, IsNilpotentWeightModule t χ e (N i)) (g : ∀ i, N i →ₗ[A] M)
    (hg : ⨆ i, LinearMap.range (g i) = ⊤) : IsNilpotentWeightModule t χ e M := by
  have h : ⨆ i, LinearMap.range ((g i).restrictScalars R) = ⊤ := by
    simp only [LinearMap.range_restrictScalars]
    rw [← Submodule.restrictScalars_iSup, hg, Submodule.restrictScalars_top]
  refine ⟨top_le_iff.1 (h ▸ iSup_le fun i => ?_), fun m j =>
    eventually_smul_eq_zero_of_iSup_range_eq_top h (fun i x => ?_) m⟩
  · rintro _ ⟨m, rfl⟩
    have hle : ⨆ μ, jointWeightSpace t (χ μ) (N i) ≤
        (⨆ μ, jointWeightSpace t (χ μ) M).comap ((g i).restrictScalars R) :=
      iSup_le fun μ m hm => Submodule.mem_iSup_of_mem μ ((g i).map_mem_jointWeightSpace hm)
    exact hle ((hN i).iSup_jointWeightSpace ▸ Submodule.mem_top)
  · filter_upwards [(hN i).eventually_smul_eq_zero x j] with n hn
    rw [LinearMap.restrictScalars_apply, ← map_smul, hn, map_zero]

/-- Quotients of nilpotent weight modules are nilpotent weight modules. -/
theorem of_surjective (h : IsNilpotentWeightModule t χ e M) (g : M →ₗ[A] M')
    (hg : Function.Surjective g) : IsNilpotentWeightModule t χ e M' :=
  of_iSup_range_eq_top (fun _ : Unit => h) (fun _ => g)
    (by rw [iSup_const, LinearMap.range_eq_top.2 hg])

/-- Being a nilpotent weight module is invariant under `A`-linear equivalences. -/
theorem of_linearEquiv (h : IsNilpotentWeightModule t χ e M) (g : M ≃ₗ[A] M') :
    IsNilpotentWeightModule t χ e M' :=
  h.of_surjective g.toLinearMap g.surjective

/-- Let `B` be a second algebra that acts on `M`. If the elements `t' i` and `e' j n` of `B` act on
`M` as some of the `t a` and `e j n`, then a nilpotent weight module over `A` is one over `B`. -/
theorem of_smul_eq {B : Type*} [Semiring B] [Algebra R B] [Module B M] [IsScalarTower R B M]
    {τ' σ' : Type*} {t' : τ' → B} {e' : σ' → ℕ → B} (h : IsNilpotentWeightModule t χ e M)
    (a : τ' → τ) (b : σ' → σ) (ht : ∀ i (m : M), t' i • m = t (a i) • m)
    (he : ∀ j n (m : M), e' j n • m = e (b j) n • m) :
    IsNilpotentWeightModule t' (fun μ i => χ μ (a i)) e' M where
  iSup_jointWeightSpace := top_le_iff.1 (h.iSup_jointWeightSpace ▸
    iSup_mono fun _ m hm i => (ht i m).trans (hm (a i)))
  eventually_smul_eq_zero m j := by
    simpa only [he] using h.eventually_smul_eq_zero m (b j)

end IsNilpotentWeightModule

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] {τ X σ : Type*}
  {t : τ → A} {χ : X → τ → R} {e : σ → ℕ → A}
  {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  {M' : Type*} [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']

variable (t M) in
/-- The joint weight space is the joint eigenspace of the operators `t a • ·`. -/
theorem jointWeightSpace_eq_iInf_eigenspace (χ : τ → R) : jointWeightSpace t χ M =
    ⨅ a, Module.End.eigenspace (DistribSMul.toLinearMap R M (t a)) (χ a) := by
  ext m
  simp only [mem_jointWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    DistribSMul.toLinearMap_apply]

/-- If an `A`-submodule contains a finite sum of vectors whose weights are pairwise separated by
units, then it contains each of these vectors. -/
theorem _root_.Submodule.mem_of_sum_mem_jointWeightSpace {s : Finset X}
    (hχ : (s : Set X).Pairwise fun μ ν => ∃ a, IsUnit (χ μ a - χ ν a)) (N : Submodule A M)
    {v : X → M} (hv : ∀ μ ∈ s, v μ ∈ jointWeightSpace t (χ μ) M) (hs : ∑ μ ∈ s, v μ ∈ N) {μ : X}
    (hμ : μ ∈ s) : v μ ∈ N :=
  (N.restrictScalars R).mem_of_sum_mem_iInf_eigenspace_of_isUnit_sub
    (f := fun a => DistribSMul.toLinearMap R M (t a)) (fun a _ hm => N.smul_mem (t a) hm) hχ
    (fun ν hν => jointWeightSpace_eq_iInf_eigenspace t M (χ ν) ▸ hv ν hν) hs hμ

variable (t M) in
/-- **Joint weight spaces for weights that are separated by units are independent.** -/
theorem iSupIndep_jointWeightSpace (hχ : Pairwise fun μ ν => ∃ a, IsUnit (χ μ a - χ ν a)) :
    iSupIndep fun μ => jointWeightSpace t (χ μ) M := by
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s v hv hs μ hμ => ?_
  exact (Submodule.mem_bot A).1 ((⊥ : Submodule A M).mem_of_sum_mem_jointWeightSpace
    (hχ.set_pairwise _) hv ((Submodule.mem_bot A).2 hs) hμ)

namespace IsNilpotentWeightModule

/-- If the weights are separated by units, submodules of nilpotent weight modules are nilpotent
weight modules. -/
theorem of_injective (hχ : Pairwise fun μ ν => ∃ a, IsUnit (χ μ a - χ ν a))
    (h : IsNilpotentWeightModule t χ e M) (g : M' →ₗ[A] M) (hg : Function.Injective g) :
    IsNilpotentWeightModule t χ e M' where
  iSup_jointWeightSpace := by
    rw [eq_top_iff, ← Submodule.comap_iSup_map_of_injective (f := g.restrictScalars R) hg]
    intro m _
    obtain ⟨v, hv, hm⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
      (h.iSup_jointWeightSpace ▸ Submodule.mem_top : g m ∈ ⨆ μ, jointWeightSpace t (χ μ) M)
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, ← hm]
    refine sum_mem fun μ hμ => Submodule.mem_iSup_of_mem μ ?_
    -- The components of `g m` lie in the range of `g`, and their preimages are weight vectors.
    obtain ⟨w, hw⟩ := (LinearMap.range g).mem_of_sum_mem_jointWeightSpace (hχ.set_pairwise _)
      (fun ν _ => hv ν) (hm.symm ▸ ⟨m, rfl⟩ : v.sum (fun _ x => x) ∈ LinearMap.range g) hμ
    exact ⟨w, (LinearMap.map_mem_jointWeightSpace_iff hg).1 (hw.symm ▸ hv μ), hw⟩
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

/-- Let `M` be finite over `R` and the sum of its weight spaces, for weights that are separated by
units. If `e j n` maps the weight `μ` to the weight `s j n μ`, and for all `j` and `μ` the weights
`s j n μ` leave every finite set as `n` grows, then `M` is a nilpotent weight module, because it has
only finitely many weights. -/
theorem of_finite [Module.Finite R M]
    (hχ : Pairwise fun μ ν => ∃ a, IsUnit (χ μ a - χ ν a))
    (h : ⨆ μ, jointWeightSpace t (χ μ) M = ⊤) {s : σ → ℕ → X → X}
    (hs : ∀ j μ, Tendsto (fun n => s j n μ) atTop cofinite)
    (he : ∀ j n μ, ∀ m ∈ jointWeightSpace t (χ μ) M,
      e j n • m ∈ jointWeightSpace t (χ (s j n μ)) M) : IsNilpotentWeightModule t χ e M where
  iSup_jointWeightSpace := h
  eventually_smul_eq_zero m j := by
    have hfin : {μ | jointWeightSpace t (χ μ) M ≠ ⊥}.Finite :=
      (iSupIndep_jointWeightSpace t M hχ).finite_ne_bot_of_isCompactElement
        (h ▸ (Submodule.fg_iff_compact _).1 Module.Finite.fg_top)
    refine eventually_smul_eq_zero_of_iSup_range_eq_top
      (g := fun μ => (jointWeightSpace t (χ μ) M).subtype)
      (by simpa only [Submodule.range_subtype] using h) (fun μ x => ?_) m
    filter_upwards [(hs j μ).eventually hfin.eventually_cofinite_notMem] with n hn
    exact (Submodule.mem_bot R).1 (not_not.1 hn ▸ he j n μ x x.property)

end IsNilpotentWeightModule

end Ring

end TauCeti
