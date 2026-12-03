/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.MatlisDuality.PrincipalIdealRing

/-!
# Locally constant functions obeying linear relations and their torsion

For a commutative semiring `O`, a topological space `Γ`, a finite index type `n`, and a set
`R : Set (Γ →₀ Matrix n n O)` of finitely supported matrix-valued linear relations,
`TauCeti.locallyConstantRelSubmodule R B` is the `O`-submodule of locally constant functions
`c : Γ → n → B` satisfying `∑ γ, ∑ j, r γ i j • c γ j = 0` for all `r ∈ R` and `i : n`. Including
`TauCeti.cocycleRelations ρ` cuts out locally constant `1`-cocycles for `ρ : Γ → Matrix n n O`.

An injective `O`-linear map `f : B →ₗ[O] B'` preserves and reflects both the linear relations and
local constancy. When `f : (O ⧸ Ideal.span {a}) →ₗ[O] B` identifies `O ⧸ (a)` with the
`a`-torsion of `B`, pointwise composition identifies the `O ⧸ (a)`-coefficient module with the
`a`-torsion of the `B`-coefficient module, giving an exact length equality. Over a domain `O` with
fraction field `K`, applying this to `TauCeti.divQuotient a` bounds the length with coefficients
in `O ⧸ (a)` by the length with divisible coefficients `K ⧸ O`.

## Main definitions and results

* `TauCeti.locallyConstantSubmodule`, `TauCeti.mem_locallyConstantSubmodule`: the `O`-submodule of
  locally constant functions `Γ → B`.
* `TauCeti.matrixRelEval`, `TauCeti.matrixRelSubmodule`, `TauCeti.mem_matrixRelSubmodule`,
  `TauCeti.locallyConstantRelSubmodule`, `TauCeti.cocycleRelations`: submodules of functions
  obeying matrix-valued linear relations (in particular `1`-cocycles).
* `TauCeti.mem_matrixRelSubmodule_cocycleRelations`: characterization of `1`-cocycles.
* `TauCeti.comp_mem_matrixRelSubmodule_iff`, `TauCeti.comp_mem_matrixRelSubmodule_iff_of_injective`,
  `TauCeti.comp_mem_locallyConstantRelSubmodule_iff_of_injective`: injective coefficient maps
  preserve and reflect membership.
* `TauCeti.range_restrict_compLeft_eq_torsionBy`, `TauCeti.length_torsionBy_eq_of_compLeft`:
  identification of the image of `O ⧸ (a)`-valued functions with the `a`-torsion and its length.
* `TauCeti.length_torsionBy_locallyConstantRelSubmodule_divisibleQuot`,
  `TauCeti.length_locallyConstantRelSubmodule_le_divisibleQuot`: exact `a`-torsion length equality
  and length bound for divisible coefficients `K ⧸ O`.

## Provenance

Adapted and generalized (from Galois groups of embedded number fields and discrete valuation rings
to arbitrary topological spaces, general matrix-valued relation sets, and arbitrary integral
domains with fraction fields) from `New.obeying`, `New.cocycleRelations`,
`New.Selmer.range_restrict_compLeft_eq_torsionBy`, `New.Selmer.comp_mem_selmerModule_iff`,
`New.Selmer.length_torsionBy_selmerModule_divisibleQuot`, and
`New.Selmer.length_selmerModule_le_divisibleQuot` in
`src/Lib/General/Algebra/FittingIdealsAndLengths.lean`,
`src/Lib/General/Algebra/BlockFittingBound.lean`, and
`src/Lib/GaloisRep/Main/DivisibleSelmerModules.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

namespace TauCeti

section LocallyConstant

variable (O Γ B : Type*) [Semiring O] [TopologicalSpace Γ] [AddCommMonoid B] [Module O B]

/-- The `O`-submodule of locally constant functions from a topological space `Γ` to `B`. -/
def locallyConstantSubmodule : Submodule O (Γ → B) where
  carrier := {c | IsLocallyConstant c}
  add_mem' hf hg := hf.add hg
  zero_mem' := IsLocallyConstant.const 0
  smul_mem' r _ hf := hf.comp fun b ↦ r • b

@[simp]
theorem mem_locallyConstantSubmodule {c : Γ → B} :
    c ∈ locallyConstantSubmodule O Γ B ↔ IsLocallyConstant c :=
  Iff.rfl

end LocallyConstant

section MatrixRelations

variable {O Γ n : Type*} [CommSemiring O] [Fintype n]

/-- Evaluation of a finitely supported matrix-valued relation `r : Γ →₀ Matrix n n O` on a
function `c : Γ → n → B`: `(matrixRelEval r c) i = ∑ γ, ∑ j, r γ i j • c γ j`. -/
def matrixRelEval {B : Type*} [AddCommMonoid B] [Module O B] (r : Γ →₀ Matrix n n O) :
    (Γ → n → B) →ₗ[O] n → B where
  toFun c i := r.sum fun γ M ↦ ∑ j : n, M i j • c γ j
  map_add' c₁ c₂ := funext fun i ↦ by
    simp [Finsupp.sum, smul_add, Finset.sum_add_distrib]
  map_smul' a c := funext fun i ↦ by
    simp [Finsupp.sum, Finset.smul_sum, smul_comm a]

/-- The `O`-submodule of functions `c : Γ → n → B` killed by every finitely supported
matrix-valued relation `r ∈ R`. -/
def matrixRelSubmodule (R : Set (Γ →₀ Matrix n n O)) (B : Type*) [AddCommMonoid B] [Module O B] :
    Submodule O (Γ → n → B) :=
  ⨅ r ∈ R, LinearMap.ker (matrixRelEval r)

theorem mem_matrixRelSubmodule {R : Set (Γ →₀ Matrix n n O)} {B : Type*} [AddCommMonoid B]
    [Module O B] {c : Γ → n → B} :
    c ∈ matrixRelSubmodule R B ↔
      ∀ r ∈ R, ∀ i : n, r.sum (fun γ M ↦ ∑ j : n, M i j • c γ j) = 0 := by
  simp [matrixRelSubmodule, matrixRelEval, funext_iff]

/-- A linear map `f : B →ₗ[O] B'` applied coordinatewise sends `c : Γ → n → B` into
`matrixRelSubmodule R B'` iff `f` kills every coordinate of `matrixRelEval r c` for `r ∈ R`. -/
theorem comp_mem_matrixRelSubmodule_iff {R : Set (Γ →₀ Matrix n n O)} {B B' : Type*}
    [AddCommMonoid B] [Module O B] [AddCommMonoid B'] [Module O B']
    (f : B →ₗ[O] B') {c : Γ → n → B} :
    (fun g i ↦ f (c g i)) ∈ matrixRelSubmodule R B' ↔
      ∀ r ∈ R, ∀ i : n, f (r.sum fun γ M ↦ ∑ j : n, M i j • c γ j) = 0 := by
  simp [mem_matrixRelSubmodule, Finsupp.sum, map_sum, map_smul]

/-- An injective linear map on coefficients preserves and reflects `matrixRelSubmodule R`. -/
theorem comp_mem_matrixRelSubmodule_iff_of_injective {R : Set (Γ →₀ Matrix n n O)} {B B' : Type*}
    [AddCommMonoid B] [Module O B] [AddCommMonoid B'] [Module O B']
    {f : B →ₗ[O] B'} (hf : Function.Injective f) {c : Γ → n → B} :
    (fun g i ↦ f (c g i)) ∈ matrixRelSubmodule R B' ↔ c ∈ matrixRelSubmodule R B := by
  rw [comp_mem_matrixRelSubmodule_iff, mem_matrixRelSubmodule]
  simp only [map_eq_zero_iff f hf]

/-- The `O`-submodule of locally constant functions `Γ → n → B` obeying every relation in `R`. -/
def locallyConstantRelSubmodule [TopologicalSpace Γ] (R : Set (Γ →₀ Matrix n n O)) (B : Type*)
    [AddCommMonoid B] [Module O B] : Submodule O (Γ → n → B) :=
  matrixRelSubmodule R B ⊓ locallyConstantSubmodule O Γ (n → B)

/-- An injective linear map on coefficients preserves and reflects
`locallyConstantRelSubmodule R`. -/
theorem comp_mem_locallyConstantRelSubmodule_iff_of_injective [TopologicalSpace Γ]
    {R : Set (Γ →₀ Matrix n n O)} {B B' : Type*} [AddCommMonoid B] [Module O B]
    [AddCommMonoid B'] [Module O B'] {f : B →ₗ[O] B'} (hf : Function.Injective f)
    {c : Γ → n → B} :
    (fun g i ↦ f (c g i)) ∈ locallyConstantRelSubmodule R B' ↔
      c ∈ locallyConstantRelSubmodule R B := by
  have hlc : IsLocallyConstant (fun g i ↦ f (c g i)) ↔ IsLocallyConstant c :=
    ⟨fun h ↦ IsLocallyConstant.desc c (fun v : n → B ↦ f ∘ v) h hf.comp_left,
      fun h ↦ h.comp fun v : n → B ↦ f ∘ v⟩
  simp only [locallyConstantRelSubmodule, Submodule.mem_inf, mem_locallyConstantSubmodule]
  exact and_congr (comp_mem_matrixRelSubmodule_iff_of_injective hf) hlc

/-- The matrix-valued relations encoding the `1`-cocycle identity for `ρ : Γ → Matrix n n O`. -/
def cocycleRelations {O : Type*} [CommRing O] [DecidableEq n] [Mul Γ]
    (ρ : Γ → Matrix n n O) : Set (Γ →₀ Matrix n n O) :=
  {r | ∃ g h : Γ, r = Finsupp.single (g * h) 1 - Finsupp.single g 1 - Finsupp.single h (ρ g)}

/-- A function `c : Γ → n → B` obeys `cocycleRelations ρ` iff it satisfies the `1`-cocycle
identity `c (g * h) i = c g i + ∑ j, ρ g i j • c h j`. -/
theorem mem_matrixRelSubmodule_cocycleRelations {O : Type*} [CommRing O] [DecidableEq n] [Mul Γ]
    {ρ : Γ → Matrix n n O} {B : Type*} [AddCommGroup B] [Module O B] {c : Γ → n → B} :
    c ∈ matrixRelSubmodule (cocycleRelations ρ) B ↔
      ∀ g h : Γ, ∀ i : n, c (g * h) i = c g i + ∑ j : n, ρ g i j • c h j := by
  simp only [mem_matrixRelSubmodule, cocycleRelations, Set.mem_ofPred_eq, forall_exists_index]
  have hsum (r₁ r₂ : Γ →₀ Matrix n n O) (i : n) :
      (r₁ - r₂).sum (fun γ M ↦ ∑ j : n, M i j • c γ j) =
        r₁.sum (fun γ M ↦ ∑ j : n, M i j • c γ j) -
        r₂.sum (fun γ M ↦ ∑ j : n, M i j • c γ j) := by
    refine Finsupp.sum_sub_index ?_
    intro γ M₁ M₂
    simp [sub_smul, Finset.sum_sub_distrib]
  have hsingle (γ : Γ) (M : Matrix n n O) (i : n) :
      (Finsupp.single γ M).sum (fun γ' M' ↦ ∑ j : n, M' i j • c γ' j) =
        ∑ j : n, M i j • c γ j :=
    Finsupp.sum_single_index (by simp)
  have hone (γ : Γ) (i : n) :
      (Finsupp.single γ (1 : Matrix n n O)).sum (fun γ' M' ↦ ∑ j : n, M' i j • c γ' j) =
        c γ i := by
    rw [hsingle]
    simp [Matrix.one_apply]
  refine ⟨fun h g k i ↦ ?_, fun h r g k hr i ↦ ?_⟩
  · have hgk := h _ g k rfl i
    rw [hsum, hsum, hone, hone, hsingle] at hgk
    simpa [sub_eq_zero, sub_eq_iff_eq_add'] using hgk
  · subst hr
    rw [hsum, hsum, hone, hone, hsingle, h g k i, add_sub_cancel_left, sub_self]

end MatrixRelations

section TorsionComparison

variable {O Γ n : Type*} [CommRing O]

/-- Pointwise composition with `f : (O ⧸ Ideal.span {a}) →ₗ[O] B` surjecting onto the `a`-torsion
of `B` maps `W ≤ Γ → n → O ⧸ Ideal.span {a}` onto the `a`-torsion of `V ≤ Γ → n → B`. -/
theorem range_restrict_compLeft_eq_torsionBy {B : Type*} [AddCommMonoid B] [Module O B]
    {a : O} (f : (O ⧸ Ideal.span {a}) →ₗ[O] B) (honto : ∀ y : B, a • y = 0 → ∃ x, f x = y)
    {W : Submodule O (Γ → n → O ⧸ Ideal.span {a})} {V : Submodule O (Γ → n → B)}
    (hmem : ∀ z, ((f.compLeft n).compLeft Γ) z ∈ V ↔ z ∈ W) :
    LinearMap.range (((f.compLeft n).compLeft Γ).restrict fun z hz ↦ (hmem z).mpr hz) =
      Submodule.torsionBy O V a := by
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz, Submodule.mem_torsionBy_iff]
    ext g i
    have hsmul : a • z.val g i = 0 := by
      simp [Algebra.smul_def, (Ideal.Quotient.eq_zero_iff_dvd a a).mpr dvd_rfl]
    simpa [LinearMap.compLeft_apply, map_smul] using congrArg f hsmul
  · intro h
    have hy0 : a • y = 0 := congrArg Subtype.val ((Submodule.mem_torsionBy_iff _ _).mp h)
    choose z hz using fun g i ↦ honto (y g i) (congrFun (congrFun hy0 g) i)
    have heq : ((f.compLeft n).compLeft Γ) z = y := funext fun g ↦ funext (hz g)
    exact ⟨⟨z, (hmem z).mp (heq ▸ hy)⟩, Subtype.ext heq⟩

/-- If `f : (O ⧸ Ideal.span {a}) →ₗ[O] B` is injective onto the `a`-torsion of `B`, then the
`a`-torsion of `V` has the same `O`-module length as `W`. -/
theorem length_torsionBy_eq_of_compLeft {B : Type*} [AddCommGroup B] [Module O B]
    {a : O} {f : (O ⧸ Ideal.span {a}) →ₗ[O] B}
    (hf : Function.Injective f) (honto : ∀ y : B, a • y = 0 → ∃ x, f x = y)
    {W : Submodule O (Γ → n → O ⧸ Ideal.span {a})} {V : Submodule O (Γ → n → B)}
    (hmem : ∀ z, ((f.compLeft n).compLeft Γ) z ∈ V ↔ z ∈ W) :
    Module.length O (Submodule.torsionBy O V a) = Module.length O W := by
  have hinj : Function.Injective
      (((f.compLeft n).compLeft Γ).restrict fun z hz ↦ (hmem z).mpr hz) :=
    fun _ _ h ↦ Subtype.ext (hf.comp_left.comp_left (congrArg Subtype.val h))
  rw [← range_restrict_compLeft_eq_torsionBy f honto hmem,
    ← (LinearEquiv.ofInjective _ hinj).length_eq]

/-- For `a ≠ 0` in a domain `O` with fraction field `K`, the `a`-torsion of
`locallyConstantRelSubmodule R (K ⧸ O)` has the same `O`-module length as
`locallyConstantRelSubmodule R (O ⧸ Ideal.span {a})`. -/
theorem length_torsionBy_locallyConstantRelSubmodule_divisibleQuot
    {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K]
    [TopologicalSpace Γ] [Fintype n]
    (R : Set (Γ →₀ Matrix n n O)) {a : O} (ha : a ≠ 0) :
    Module.length O (Submodule.torsionBy O
        (locallyConstantRelSubmodule R (K ⧸ LinearMap.range (Algebra.linearMap O K))) a) =
      Module.length O (locallyConstantRelSubmodule R (O ⧸ Ideal.span {a})) := by
  have honto : ∀ y : K ⧸ LinearMap.range (Algebra.linearMap O K),
      a • y = 0 → ∃ x, divQuotient (K := K) a x = y := fun y hy ↦ by
    have : y ∈ LinearMap.range (divQuotient (K := K) a) := by
      rw [range_divQuotient ha]
      exact hy
    exact this
  exact length_torsionBy_eq_of_compLeft (divQuotient_injective (K := K) ha) honto
    fun _ ↦ comp_mem_locallyConstantRelSubmodule_iff_of_injective
      (divQuotient_injective (K := K) ha)

/-- For `a ≠ 0` in a domain `O` with fraction field `K`, the `O`-module length of
`locallyConstantRelSubmodule R (O ⧸ Ideal.span {a})` is at most that of
`locallyConstantRelSubmodule R (K ⧸ O)`. -/
theorem length_locallyConstantRelSubmodule_le_divisibleQuot
    {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K]
    [TopologicalSpace Γ] [Fintype n]
    (R : Set (Γ →₀ Matrix n n O)) {a : O} (ha : a ≠ 0) :
    Module.length O (locallyConstantRelSubmodule R (O ⧸ Ideal.span {a})) ≤
      Module.length O
        (locallyConstantRelSubmodule R (K ⧸ LinearMap.range (Algebra.linearMap O K))) := by
  rw [← length_torsionBy_locallyConstantRelSubmodule_divisibleQuot (K := K) R ha]
  exact Module.length_le_of_injective (Submodule.subtype _) (Submodule.subtype_injective _)

end TorsionComparison

end TauCeti
