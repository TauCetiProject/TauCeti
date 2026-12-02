/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Sets.Compacts

/-!
# Finitely additive functions on compact open sets

Let `X` be a topological space and `A` an additive commutative monoid. A finitely additive
`A`-valued function on the compact open subsets of `X` (`TauCeti.CompactOpensAddContent A X`)
assigns a value `μ K : A` to each compact open set `K`, vanishing on `∅` and additive on disjoint
unions. When `X` is Hausdorff, for instance a locally profinite set, and `A` is a commutative
semiring, these are exactly the `A`-valued distributions on `X`, the linear functionals on locally
constant functions `X → A` with compact support (`TauCeti.CompactOpensAddContent.equivDual`). No
topology on `A` is involved, so they make sense for coefficient rings such as `𝔽_ℓ` or `ℤ[1/p]`.
On a topological group, the Haar measures with values in `A` (`TauCeti.HaarMeasureWithValues`) are
the left-invariant ones.

This file sets up the basic API: extensionality, finite additivity over finite pairwise disjoint
families, pushforward along additive maps, the module structure inherited from `A`, and the Dirac
function `δ_x` at a point.

## Main definitions

* `TauCeti.CompactOpensAddContent A X`: finitely additive `A`-valued functions on the compact open
  subsets of `X`.
* `TauCeti.CompactOpensAddContent.map`: pushing the values forward along an additive map.
* `TauCeti.CompactOpensAddContent.dirac A x`: the function `δ_x` with `δ_x K = 1` for `x ∈ K` and
  `δ_x K = 0` otherwise.

## Main results

* `TauCeti.CompactOpensAddContent.apply_finsetSup`: the value of a finite union of pairwise disjoint
  compact open sets is the sum of the values.
* `TauCeti.CompactOpensAddContent.instModule`: pointwise addition and scalar multiplication make
  these functions an `R`-module whenever `A` is.

## Implementation notes

The values are a function on `TopologicalSpace.CompactOpens X` rather than Mathlib's
`MeasureTheory.AddContent A C` for the set ring `C` of compact open sets. An `AddContent` is a
function on all of `Set X` whose values off `C` are unconstrained, so two `AddContent`s with the
same values on compact open sets can differ; on `CompactOpens X` a finitely additive function is
determined by its values (`TauCeti.CompactOpensAddContent.ext`). Additivity is asked of compact open
sets that are disjoint as sets, which needs no separation hypothesis on `X`.

## References

* D. Hansen, T. Kaletha and J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Example 4.2.1, p. 25.
* B. Mazur, J. Tate and J. Teitelbaum, *On p-adic analogues of the conjectures of Birch and
  Swinnerton-Dyer*, Invent. Math. 84 (1986), §I.3, for distributions as finitely additive
  functions on compact open sets.
-/

public section

open Set TopologicalSpace

namespace TauCeti

variable (A : Type*) (X : Type*) [TopologicalSpace X]

/-- A **finitely additive function on compact open sets**: a function `μ` from the compact open
subsets of `X` to `A` with `μ ∅ = 0` and `μ (K ∪ L) = μ K + μ L` for disjoint `K` and `L`. On a
locally profinite set these are the `A`-valued distributions. -/
structure CompactOpensAddContent [AddCommMonoid A] where
  /-- The value on a compact open set. Use the coercion to a function instead. -/
  toFun : CompactOpens X → A
  map_bot' : toFun ⊥ = 0
  map_sup' (K L : CompactOpens X) : Disjoint (K : Set X) L → toFun (K ⊔ L) = toFun K + toFun L

namespace CompactOpensAddContent

variable {A X}

section AddCommMonoid

variable [AddCommMonoid A]

instance : FunLike (CompactOpensAddContent A X) (CompactOpens X) A where
  coe := toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

variable (μ : CompactOpensAddContent A X)

@[simp]
theorem toFun_eq_coe : μ.toFun = μ :=
  (rfl)

@[simp]
theorem coe_mk (f : CompactOpens X → A) (h₁ h₂) :
    ⇑(⟨f, h₁, h₂⟩ : CompactOpensAddContent A X) = f :=
  (rfl)

/-- Finitely additive functions are equal when they agree on every compact open set. -/
@[ext]
theorem ext {μ ν : CompactOpensAddContent A X} (h : ∀ K, μ K = ν K) : μ = ν :=
  DFunLike.ext _ _ h

@[simp]
theorem apply_bot : μ ⊥ = 0 :=
  μ.map_bot'

theorem apply_sup {K L : CompactOpens X} (h : Disjoint (K : Set X) L) :
    μ (K ⊔ L) = μ K + μ L :=
  μ.map_sup' K L h

/-- **Finite additivity**: the value of a finite union of pairwise disjoint compact open sets is
the sum of their values. -/
theorem apply_finsetSup {ι : Type*} {s : Finset ι} {f : ι → CompactOpens X}
    (hf : (s : Set ι).PairwiseDisjoint fun i ↦ (f i : Set X)) :
    μ (s.sup f) = ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, μ.apply_sup, ih (hf.subset (by simp)), Finset.sum_insert ha]
    rw [CompactOpens.coe_finsetSup]
    refine Set.disjoint_iUnion₂_right.2 fun i hi ↦ ?_
    exact hf (by simp) (by simp [hi]) (ne_of_mem_of_not_mem hi ha).symm

/-- The finitely additive function `f ∘ μ` obtained by pushing the values of `μ` forward along an
additive map `f : A →+ B`, for instance a change of coefficients. -/
def map {B : Type*} [AddCommMonoid B] (f : A →+ B) : CompactOpensAddContent B X where
  toFun K := f (μ K)
  map_bot' := by simp
  map_sup' K L h := by simp [μ.apply_sup h]

@[simp]
theorem map_apply {B : Type*} [AddCommMonoid B] (f : A →+ B) (K : CompactOpens X) :
    μ.map f K = f (μ K) :=
  (rfl)

/-- Pushing `μ` forward along the identity gives `μ` back. -/
@[simp]
theorem map_id : μ.map (AddMonoidHom.id A) = μ :=
  ext fun _ ↦ rfl

instance : Zero (CompactOpensAddContent A X) :=
  ⟨{ toFun := 0
     map_bot' := rfl
     map_sup' := fun _ _ _ ↦ by simp }⟩

@[simp]
theorem coe_zero : ⇑(0 : CompactOpensAddContent A X) = 0 :=
  (rfl)

theorem zero_apply (K : CompactOpens X) : (0 : CompactOpensAddContent A X) K = 0 :=
  (rfl)

instance : Inhabited (CompactOpensAddContent A X) :=
  ⟨0⟩

instance : Add (CompactOpensAddContent A X) :=
  ⟨fun μ ν ↦
    { toFun := μ + ν
      map_bot' := by simp
      map_sup' := fun _ _ h ↦ by simp [μ.apply_sup h, ν.apply_sup h, add_add_add_comm] }⟩

@[simp]
theorem coe_add (μ ν : CompactOpensAddContent A X) : ⇑(μ + ν) = μ + ν :=
  (rfl)

theorem add_apply (μ ν : CompactOpensAddContent A X) (K : CompactOpens X) :
    (μ + ν) K = μ K + ν K :=
  (rfl)

section SMul

variable {R : Type*}

/-- The rescaled function `c • μ : K ↦ c • μ(K)`. -/
instance instSMul [DistribSMul R A] : SMul R (CompactOpensAddContent A X) :=
  ⟨fun c μ ↦ μ.map (DistribSMul.toAddMonoidHom A c)⟩

@[simp]
theorem coe_smul [DistribSMul R A] (c : R) (μ : CompactOpensAddContent A X) : ⇑(c • μ) = c • ⇑μ :=
  (rfl)

theorem smul_apply [DistribSMul R A] (c : R) (K : CompactOpens X) : (c • μ) K = c • μ K :=
  (rfl)

end SMul

instance : AddCommMonoid (CompactOpensAddContent A X) :=
  DFunLike.coe_injective.addCommMonoid _ coe_zero coe_add fun _ _ ↦ coe_smul _ _

/-- The finitely additive functions with values in an `R`-module form an `R`-module, under
pointwise operations. -/
instance instModule {R : Type*} [Semiring R] [Module R A] :
    Module R (CompactOpensAddContent A X) :=
  DFunLike.coe_injective.module R ⟨⟨DFunLike.coe, coe_zero⟩, coe_add⟩ fun _ _ ↦ coe_smul _ _

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup A]

instance : Neg (CompactOpensAddContent A X) :=
  ⟨fun μ ↦ μ.map (-AddMonoidHom.id A)⟩

@[simp]
theorem coe_neg (μ : CompactOpensAddContent A X) : ⇑(-μ) = -⇑μ :=
  (rfl)

instance : Sub (CompactOpensAddContent A X) :=
  ⟨fun μ ν ↦ μ + -ν⟩

@[simp]
theorem coe_sub (μ ν : CompactOpensAddContent A X) : ⇑(μ - ν) = ⇑μ - ⇑ν :=
  (sub_eq_add_neg _ _).symm

instance : AddCommGroup (CompactOpensAddContent A X) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub (fun _ _ ↦ coe_smul _ _)
    fun _ _ ↦ coe_smul _ _

end AddCommGroup

section Dirac

variable (A) [AddCommMonoidWithOne A]

open Classical in
/-- The **Dirac function** `δ_x` at a point `x`: it takes the value `1` on the compact open sets
containing `x` and `0` on the others. On a Hausdorff space it corresponds to evaluation at `x` on
the locally constant functions with compact support. -/
noncomputable def dirac (x : X) : CompactOpensAddContent A X where
  toFun K := if x ∈ K then 1 else 0
  map_bot' := ite_eq_right_iff.2 fun h ↦ absurd (SetLike.mem_coe.2 h) (by simp)
  map_sup' K L h := by
    have hmem : x ∈ K ⊔ L ↔ x ∈ K ∨ x ∈ L := by
      rw [← SetLike.mem_coe, CompactOpens.coe_sup, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe]
    by_cases hK : x ∈ K
    · have hL : x ∉ L := Set.disjoint_left.1 h hK
      simp [hmem, hK, hL]
    · by_cases hL : x ∈ L <;> simp [hmem, hK, hL]

variable {A}

theorem dirac_apply (x : X) (K : CompactOpens X) [Decidable (x ∈ K)] :
    dirac A x K = if x ∈ K then 1 else 0 := by
  simp only [dirac, coe_mk]
  congr

@[simp]
theorem dirac_apply_of_mem {x : X} {K : CompactOpens X} (hx : x ∈ K) : dirac A x K = 1 := by
  classical
  rw [dirac_apply, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

@[simp]
theorem dirac_apply_of_notMem {x : X} {K : CompactOpens X} (hx : x ∉ K) : dirac A x K = 0 := by
  classical
  rw [dirac_apply, ite_eq_right_iff]
  exact fun h ↦ absurd h hx

end Dirac

end CompactOpensAddContent

end TauCeti
