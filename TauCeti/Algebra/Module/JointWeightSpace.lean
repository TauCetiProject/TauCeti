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
import TauCeti.Algebra.Module.LinearMap.SMul
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Algebra.Module.Submodule.ISupRange
import TauCeti.LinearAlgebra.Eigenspace.Eventual
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.UnitSeparated

/-!
# Weight modules with eventually vanishing sequences of operators

Let `R` be a commutative semiring, and let `M` be an `R`-module on which `A` acts by `R`-linear
maps, for example a module over an `R`-algebra `A`. Let `t : τ → A` be a family of elements. For
`χ : τ → R` the *joint weight space* of `M` is the set of `m ∈ M` with `t a • m = χ a • m` for all
`a`. Fix a family `χ : X → τ → R` of weights and sequences `e j : ℕ → A`. The module `M` is a
*locally nilpotent weight module* if it is the sum of its weight spaces, and for every `m` and `j`
the `e j n • m` are zero for all large `n`. The bound on `n` may depend on `m`.

The example in mind is the divided-power form of a quantized enveloping algebra: `t` is the family
of toral generators, `X` is the weight lattice, and the `e j` are the sequences of divided powers
`Eᵢ^(n)` and `Fᵢ^(n)`. The locally nilpotent weight modules are then the integrable type-1 modules,
which are the type-1 modules in the convention for quantum induction. In general this is stronger
than `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne`, which does not ask that the divided powers
eventually kill every vector. With only the `Fᵢ^(n)` one gets the type-1 modules over a Borel
subalgebra in the same convention. No relation between the elements of `A` is assumed.

Let `A` be a semiring, for example an `R`-algebra, whose linear maps commute with the action of `R`
(`LinearMap.CompatibleSMul`). Then quotients and sums of locally nilpotent weight modules are
locally nilpotent weight modules. Now let `R` be a ring. Say that `μ` and `ν` are separated by a
unit if some `χ μ a - χ ν a` is a unit of `R`. If any two indices `μ ≠ ν` are separated by a unit,
then the weight spaces are independent. If this holds whenever `χ μ ≠ χ ν`, then submodules of
locally nilpotent weight modules are locally nilpotent weight modules; over a field this is always
so. Both conclusions can fail for distinct weights that are not separated by units. On the
`ℤ`-module `ℤ/2` with `t = 0`, the weight spaces for `0` and `2` are both the whole module. Over `ℤ`
let `t` act on `ℤ²` as the diagonal matrix with entries `0` and `2`. Then the submodule of the
`(a, b)` with `a - b` even is not the sum of its weight spaces for the weights `0` and `2`.

## Main definitions

* `TauCeti.jointWeightSpace t χ M`: the vectors on which every `t a` acts by `χ a`. This is the
  eventual eigenspace `Filter.eventualEigenspace` of the operators `t a • ·` for the filter `⊤` on a
  type with one element.
* `TauCeti.IsLocallyNilpotentWeightModule t χ e M`: `M` is a locally nilpotent weight module.

## Main results

* `TauCeti.iSupIndep_jointWeightSpace`: weight spaces for weights separated by units are
  independent.
* `TauCeti.IsLocallyNilpotentWeightModule.of_iSup_range_eq_top`,
  `TauCeti.IsLocallyNilpotentWeightModule.of_surjective`,
  `TauCeti.IsLocallyNilpotentWeightModule.of_injective`: sums and quotients of locally nilpotent
  weight modules, and submodules if any two different weights are separated by a unit.
* `TauCeti.IsLocallyNilpotentWeightModule.of_finite_ne_bot`: let `M` be the sum of its weight
  spaces, only finitely many of which are not zero. If `e j n` maps the weight `μ` to a weight
  `s j n μ`, and for fixed `j` and `μ` the `s j n μ` leave every finite set of weights as `n` grows,
  then every vector is killed by `e j n` for all large `n`.
* `TauCeti.IsLocallyNilpotentWeightModule.of_finite`: the same if `M` is finite over `R` and its
  weight spaces are independent.
-/

public section

open Filter

namespace TauCeti

section Semiring

variable {R A : Type*} [CommSemiring R] {τ X σ : Type*}

section JointWeightSpace

variable (t : τ → A) (χ : τ → R) (M : Type*) [AddCommMonoid M] [Module R M] [DistribSMul A M]
  [SMulCommClass A R M]

/-- The vectors of `M` on which every `t a` acts by the scalar `χ a`. -/
noncomputable def jointWeightSpace : Submodule R M :=
  Filter.eventualEigenspace (⊤ : Filter Unit) (fun _ a => DistribSMul.toLinearMap R M (t a))
    fun _ => χ

variable {t χ M}

@[simp]
theorem mem_jointWeightSpace {m : M} :
    m ∈ jointWeightSpace t χ M ↔ ∀ a, t a • m = χ a • m := by
  simp only [jointWeightSpace, Filter.mem_eventualEigenspace, Filter.eventually_top, forall_const,
    DistribSMul.toLinearMap_apply]

end JointWeightSpace

section DistribSMul

variable {t : τ → A} {χ : X → τ → R} {e : σ → ℕ → A}
  {M : Type*} [AddCommMonoid M] [Module R M] [DistribSMul A M] [SMulCommClass A R M]

variable (t χ e M) in
/-- `M` is a *locally nilpotent weight module* for the elements `t a`, the weights `χ μ` and the
sequences `e j` if it is the sum of its weight spaces, and `e j n • m = 0` for all large `n`, for
every `j` and every `m`. The bound on `n` may depend on `m`. -/
structure IsLocallyNilpotentWeightModule : Prop where
  iSup_jointWeightSpace : ⨆ μ, jointWeightSpace t (χ μ) M = ⊤
  eventually_smul_eq_zero (m : M) (j : σ) : ∀ᶠ n in atTop, e j n • m = 0

namespace IsLocallyNilpotentWeightModule

/-- Let `B` be a second type that acts on `M`, with elements `t' i` and sequences `e' j`. Suppose
that `t' i` acts on `M` as `t (a i)`, and that for each `j` the sequence `e' j` acts as the one
sequence `e (b j)`, that is, `e' j n` acts as `e (b j) n` for every `n`. Then a locally
nilpotent weight module for `A`, with the weights `χ μ`, is one for `B`, with the weights
`χ μ ∘ a`. -/
theorem of_smul_eq {B : Type*} [DistribSMul B M] [SMulCommClass B R M]
    {τ' σ' : Type*} {t' : τ' → B} {e' : σ' → ℕ → B} (h : IsLocallyNilpotentWeightModule t χ e M)
    (a : τ' → τ) (b : σ' → σ) (ht : ∀ i (m : M), t' i • m = t (a i) • m)
    (he : ∀ j n (m : M), e' j n • m = e (b j) n • m) :
    IsLocallyNilpotentWeightModule t' (fun μ i => χ μ (a i)) e' M where
  iSup_jointWeightSpace := top_le_iff.1 (h.iSup_jointWeightSpace ▸
    iSup_mono fun _ m hm => mem_jointWeightSpace.2 fun i =>
      (ht i m).trans (mem_jointWeightSpace.1 hm (a i)))
  eventually_smul_eq_zero m j := by
    simpa only [he] using h.eventually_smul_eq_zero m (b j)

/-- Let `M` be the sum of its weight spaces, only finitely many of which are not zero. If `e j n`
maps the weight `μ` to the weight `s j n μ`, and for all `j` and `μ` the weights `s j n μ` leave
every finite set as `n` grows, then `M` is a locally nilpotent weight module. -/
theorem of_finite_ne_bot (hfin : {μ | jointWeightSpace t (χ μ) M ≠ ⊥}.Finite)
    (h : ⨆ μ, jointWeightSpace t (χ μ) M = ⊤) {s : σ → ℕ → X → X}
    (hs : ∀ j μ, Tendsto (fun n => s j n μ) atTop cofinite)
    (he : ∀ j n μ, ∀ m ∈ jointWeightSpace t (χ μ) M,
      e j n • m ∈ jointWeightSpace t (χ (s j n μ)) M) : IsLocallyNilpotentWeightModule t χ e M where
  iSup_jointWeightSpace := h
  eventually_smul_eq_zero m j := by
    refine eventually_smul_eq_zero_of_iSup_range_eq_top
      (g := fun μ => (jointWeightSpace t (χ μ) M).subtype)
      (by simpa only [Submodule.range_subtype] using h) (fun μ x => ?_) m
    filter_upwards [(hs j μ).eventually hfin.eventually_cofinite_notMem] with n hn
    exact (Submodule.mem_bot R).1 (not_not.1 hn ▸ he j n μ x x.property)

/-- Let `M` be finite over `R` and the sum of its weight spaces, and let these be independent. If
`e j n` maps the weight `μ` to the weight `s j n μ`, and for all `j` and `μ` the weights `s j n μ`
leave every finite set as `n` grows, then `M` is a locally nilpotent weight module, because it has
only finitely many weights. By `iSupIndep_jointWeightSpace` this applies if the weights are
separated by units. -/
theorem of_finite [Module.Finite R M] (hind : iSupIndep fun μ => jointWeightSpace t (χ μ) M)
    (h : ⨆ μ, jointWeightSpace t (χ μ) M = ⊤) {s : σ → ℕ → X → X}
    (hs : ∀ j μ, Tendsto (fun n => s j n μ) atTop cofinite)
    (he : ∀ j n μ, ∀ m ∈ jointWeightSpace t (χ μ) M,
      e j n • m ∈ jointWeightSpace t (χ (s j n μ)) M) : IsLocallyNilpotentWeightModule t χ e M :=
  of_finite_ne_bot (hind.finite_ne_bot_of_fg (h ▸ Module.Finite.fg_top)) h hs he

end IsLocallyNilpotentWeightModule

end DistribSMul

/-! ### Linear maps -/

section LinearMap

variable [Semiring A]
  {M : Type*} [AddCommMonoid M] [Module R M] [Module A M] [SMulCommClass A R M]
  {M' : Type*} [AddCommMonoid M'] [Module R M'] [Module A M'] [SMulCommClass A R M']

section JointWeightSpace

variable [LinearMap.CompatibleSMul M M' R A] {t : τ → A} {χ : τ → R}

/-- An `A`-linear map preserves joint weight spaces. -/
theorem _root_.LinearMap.map_mem_jointWeightSpace (g : M →ₗ[A] M') {m : M}
    (hm : m ∈ jointWeightSpace t χ M) : g m ∈ jointWeightSpace t χ M' :=
  mem_jointWeightSpace.2 fun a => g.smul_apply_of_smul_eq (mem_jointWeightSpace.1 hm a)

/-- An injective `A`-linear map detects joint weight spaces. -/
theorem _root_.LinearMap.map_mem_jointWeightSpace_iff {g : M →ₗ[A] M'} (hg : Function.Injective g)
    {m : M} : g m ∈ jointWeightSpace t χ M' ↔ m ∈ jointWeightSpace t χ M :=
  ⟨fun hm => mem_jointWeightSpace.2 fun a => hg (by
    rw [map_smul, mem_jointWeightSpace.1 hm a, LinearMap.map_smul_of_tower]),
    g.map_mem_jointWeightSpace⟩

end JointWeightSpace

variable {t : τ → A} {χ : X → τ → R} {e : σ → ℕ → A}

namespace IsLocallyNilpotentWeightModule

/-- A module that is the sum of the images of locally nilpotent weight modules is a locally
nilpotent weight module. -/
theorem of_iSup_range_eq_top {κ : Type*} {N : κ → Type*} [∀ i, AddCommMonoid (N i)]
    [∀ i, Module R (N i)] [∀ i, Module A (N i)] [∀ i, SMulCommClass A R (N i)]
    [∀ i, LinearMap.CompatibleSMul (N i) M R A]
    (hN : ∀ i, IsLocallyNilpotentWeightModule t χ e (N i)) (g : ∀ i, N i →ₗ[A] M)
    (hg : ⨆ i, LinearMap.range (g i) = ⊤) : IsLocallyNilpotentWeightModule t χ e M where
  iSup_jointWeightSpace := Submodule.eq_top_iff'.2 fun m => by
    induction m using iSup_range_induction g hg with
    | image i x =>
      have hle : ⨆ μ, jointWeightSpace t (χ μ) (N i) ≤
          (⨆ μ, jointWeightSpace t (χ μ) M).comap ((g i).restrictScalars R) :=
        iSup_le fun μ m hm => Submodule.mem_iSup_of_mem μ ((g i).map_mem_jointWeightSpace hm)
      exact hle ((hN i).iSup_jointWeightSpace ▸ Submodule.mem_top)
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
  eventually_smul_eq_zero m j := by
    refine eventually_smul_eq_zero_of_iSup_range_eq_top hg (fun i x => ?_) m
    filter_upwards [(hN i).eventually_smul_eq_zero x j] with n hn
    rw [← map_smul, hn, map_zero]

/-- Quotients of locally nilpotent weight modules are locally nilpotent weight modules. -/
theorem of_surjective [LinearMap.CompatibleSMul M M' R A]
    (h : IsLocallyNilpotentWeightModule t χ e M) (g : M →ₗ[A] M') (hg : Function.Surjective g) :
    IsLocallyNilpotentWeightModule t χ e M' :=
  of_iSup_range_eq_top (fun _ : Unit => h) (fun _ => g)
    (by rw [iSup_const, LinearMap.range_eq_top.2 hg])

/-- Being a locally nilpotent weight module is invariant under `A`-linear equivalences. -/
theorem of_linearEquiv [LinearMap.CompatibleSMul M M' R A]
    (h : IsLocallyNilpotentWeightModule t χ e M) (g : M ≃ₗ[A] M') :
    IsLocallyNilpotentWeightModule t χ e M' :=
  h.of_surjective g.toLinearMap g.surjective

end IsLocallyNilpotentWeightModule

end LinearMap

end Semiring

section Ring

variable {R A : Type*} [CommRing R] {τ X σ : Type*} {t : τ → A} {χ : X → τ → R} {e : σ → ℕ → A}

section DistribSMul

variable {M : Type*} [AddCommGroup M] [Module R M] [DistribSMul A M] [SMulCommClass A R M]

variable (t M) in
/-- The joint weight space is the joint eigenspace of the operators `t a • ·`. -/
theorem jointWeightSpace_eq_iInf_eigenspace (χ : τ → R) : jointWeightSpace t χ M =
    ⨅ a, Module.End.eigenspace (DistribSMul.toLinearMap R M (t a)) (χ a) := by
  rw [jointWeightSpace, ← Filter.principal_univ, Filter.eventualEigenspace_principal]
  simp only [Set.mem_univ, iInf_pos, iInf_const]

variable (t M) in
/-- **Joint weight spaces for weights that are separated by units are independent.** -/
theorem iSupIndep_jointWeightSpace (hχ : Pairwise fun μ ν => ∃ a, IsUnit (χ μ a - χ ν a)) :
    iSupIndep fun μ => jointWeightSpace t (χ μ) M := by
  simp only [jointWeightSpace_eq_iInf_eigenspace]
  exact iSupIndep_iInf_eigenspace_of_isUnit_sub _ hχ

/-- A locally nilpotent weight module with independent weight spaces is the direct sum of its weight
spaces. By `iSupIndep_jointWeightSpace` this applies if the weights are separated by units. -/
theorem IsLocallyNilpotentWeightModule.isInternal_jointWeightSpace [DecidableEq X]
    (hind : iSupIndep fun μ => jointWeightSpace t (χ μ) M)
    (h : IsLocallyNilpotentWeightModule t χ e M) :
    DirectSum.IsInternal fun μ => jointWeightSpace t (χ μ) M :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind h.iSup_jointWeightSpace

end DistribSMul

/-- If any two different weights are separated by a unit, submodules of locally nilpotent weight
modules are locally nilpotent weight modules. The weights `χ μ` may repeat. -/
theorem IsLocallyNilpotentWeightModule.of_injective [Semiring A]
    {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [SMulCommClass A R M]
    {M' : Type*} [AddCommGroup M'] [Module R M'] [Module A M'] [SMulCommClass A R M']
    [LinearMap.CompatibleSMul M' M R A]
    (hχ : ∀ μ ν, χ μ ≠ χ ν → ∃ a, IsUnit (χ μ a - χ ν a))
    (h : IsLocallyNilpotentWeightModule t χ e M) (g : M' →ₗ[A] M) (hg : Function.Injective g) :
    IsLocallyNilpotentWeightModule t χ e M' where
  iSup_jointWeightSpace := by
    -- The image of a weight space of `M'` is the part of the range of `g` in that weight space of
    -- `M`, and the range of `g` is the sum of these parts.
    have hmap (μ : X) : (jointWeightSpace t (χ μ) M').map (g.restrictScalars R) =
        LinearMap.range (g.restrictScalars R) ⊓ jointWeightSpace t (χ μ) M := by
      rw [← Submodule.map_comap_eq]
      congr 1
      ext m
      exact (LinearMap.map_mem_jointWeightSpace_iff hg).symm
    have hrange := (LinearMap.range (g.restrictScalars R)).inf_iSup_iInf_eigenspace_of_isUnit_sub
      (f := fun a => DistribSMul.toLinearMap R M (t a))
      (by rintro a _ ⟨m, rfl⟩; exact ⟨t a • m, map_smul g (t a) m⟩) hχ
    simp only [← jointWeightSpace_eq_iInf_eigenspace, h.iSup_jointWeightSpace, inf_top_eq,
      ← hmap] at hrange
    apply Submodule.map_injective_of_injective (f := g.restrictScalars R) hg
    rw [Submodule.map_iSup, Submodule.map_top, ← hrange]
  eventually_smul_eq_zero m j := by
    filter_upwards [h.eventually_smul_eq_zero (g m) j] with n hn
    exact hg (by rw [map_smul, hn, map_zero])

end Ring

end TauCeti
