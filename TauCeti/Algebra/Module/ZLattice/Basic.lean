/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import TauCeti.Algebra.Module.ZLattice.BaseChange
import TauCeti.LinearAlgebra.Basis.IntSpan
import TauCeti.LinearAlgebra.Basis.LinearEquiv
import TauCeti.MeasureTheory.Group.FundamentalDomain.Op

/-!
# Fundamental domains of integer spans and basic properties of lattices

This file records geometric properties of the standard fundamental domain associated to a basis.
Its convexity makes lattice cells preconnected, so cells crossing the boundary of a set can be
detected by their intersection with the frontier in lattice-point counting arguments.

The coordinates of a real basis `b` carry any locally finite translation-invariant measure `μ` to
Lebesgue measure on `ι → ℝ`, scaled by the measure of the fundamental domain of `b`
(`Module.Basis.measure_eq_measure_fundamentalDomain_mul_volume_image`). Scaling a basis scales its
fundamental domain, so every nontrivial finite-dimensional real space is tiled by the lattice
translates of a bounded convex cell of arbitrarily large measure
(`TauCeti.exists_isAddFundamentalDomain_convex_le_measure`); such tilings turn estimates on one
cell, with constants depending only on its measure and diameter, into estimates on the whole space.

It also records basic facts about lattices: a full lattice is the `ℤ`-span of a basis of
the ambient space, and membership in the pull-back `ZLattice.comap` of a lattice is membership of
the image. The pull-back `L ∩ V` of a discrete subgroup to a subspace `V` is again discrete, and
so is the pull-back of a discrete subgroup or of a full lattice along a linear isometry
equivalence; precomposing a linear map with a linear equivalence likewise preserves discreteness
and fullness of its range. A discrete subgroup containing a full lattice is a full lattice, and so
is a discrete subgroup of finite index in one (`IsZLattice.of_relIndex_ne_zero`); conversely, a
full lattice has finite index in every discrete subgroup containing it
(`IsZLattice.relIndex_ne_zero_of_le`). At most `dim E` vectors whose integer span contains a full
lattice are linearly independent (`IsZLattice.linearIndependent_of_le_span`), and a full lattice
is finite only in the zero space (`IsZLattice.finite_iff_subsingleton`) and zero only there
(`IsZLattice.ne_bot`).

For a finite index type `d` and a ring `S` of characteristic zero, the integer vectors `d → ℤ` are
identified with the standard lattice `ℤ^d ⊆ S^d`, so sums over them can be read as sums over that
lattice (`TauCeti.summable_pi_int_iff_summable_span`).

## Main results

* `ZSpan.convex_fundamentalDomain`: the fundamental domain of a basis is convex.
* `ZSpan.eq_of_sub_mem_fundamentalDomain`: two integer-span translates placing a point in the
  fundamental domain are equal.
* `ZSpan.fundamentalDomain_prod`, `ZSpan.fundamentalDomain_pi_basis`: the fundamental domain of a
  product basis is the product of the fundamental domains.
* `Module.Basis.measure_eq_measure_fundamentalDomain_mul_volume_image`: `μ s` is the measure of
  the fundamental domain of `b` times the Lebesgue measure of the coordinate image of `s`.
* `Module.Basis.ofZLatticeBasis_restrictScalars`: the real basis of the lattice `span ℤ (range b)`
  given by its `ℤ`-basis `b.restrictScalars ℤ` is `b`.
* `ZLattice.isAddFundamentalDomain_op`: a lattice basis parallelepiped is a fundamental domain
  for right translations.
* `TauCeti.exists_isAddFundamentalDomain_convex_le_measure`: a nontrivial finite-dimensional real
  space is tiled by the lattice translates of a bounded convex cell of arbitrarily large measure.
* `TauCeti.summable_pi_int_iff_summable_span`: for a finite index type `d` and a ring `S` of
  characteristic zero, summability over the integer vectors `d → ℤ` is summability over the
  standard lattice `ℤ^d ⊆ S^d`.
* `ZLattice.mem_comap`: `x ∈ ZLattice.comap K L e` if and only if `e x ∈ L`.
* `ZLattice.comap_restrictScalars`: the pull-back along `e` does not depend on the field of scalars.
* `ZLattice.instDiscreteTopologyComapSubtype`: the restriction `L ∩ V` of a discrete subgroup `L`
  to a subspace `V` is discrete.
* `ZLattice.instIsZLatticeComapSpanSubtype`: a discrete subgroup is a full lattice in its span.
* `ZLattice.instDiscreteTopologyComapLinearIsometryEquiv`,
  `ZLattice.instIsZLatticeComapLinearIsometryEquiv`: the pull-back of a discrete subgroup, or of a
  full lattice, along a linear isometry equivalence is again one.
* `ZLattice.instDiscreteTopologyRangeCompEquiv`, `ZLattice.instIsZLatticeRangeCompEquiv`:
  precomposing a linear map with a linear equivalence preserves discreteness and fullness of its
  range.
* `ZLattice.finiteDimensional_of_isZLattice`: a finitely generated full lattice in a normed
  space over a normed field forces the space to be finite-dimensional.
* `ZLattice.discreteTopology_of_norm_sq_mem_int_mul`: a subgroup whose squared norms are all
  integer multiples of a fixed constant `c` is discrete.
* `ZLattice.instDiscreteTopologySpanSingleton`: the `ℤ`-span of a single vector in a real normed
  space is discrete.
* `IsZLattice.of_le`: a discrete subgroup containing a full lattice is a full lattice.
* `IsZLattice.of_le_comap`: a discrete subgroup containing the image of a full lattice under a
  surjective linear map is a full lattice.
* `IsZLattice.of_finrank_eq`: a discrete subgroup of rank `dim E` is a full lattice.
* `IsZLattice.of_relIndex_ne_zero`: a discrete subgroup of finite index in a full lattice is a
  full lattice.
* `IsZLattice.relIndex_ne_zero_of_le`: a full lattice has finite index in every discrete subgroup
  containing it.
* `IsZLattice.linearIndependent_of_le_span`: at most `dim E` vectors whose integer span contains a
  full lattice are linearly independent.
* `IsZLattice.finite_iff_subsingleton`: a full lattice over a field of characteristic zero is
  finite exactly when the space is zero.
* `IsZLattice.ne_bot`: a full lattice in a nontrivial space is nonzero.
* `ZLattice.exists_basis_span_eq`: a full lattice is the `ℤ`-span of a basis of the ambient space
  indexed by `Fin (finrank K E)`.
* `ZLattice.module_free_and_finite_of_injective`: the source of an injective linear map whose
  range is a full lattice is a free `ℤ`-module of finite rank.
* `ZLattice.det_eq_intCast_det_restrict`: if a real linear map `f` maps a full lattice `L` into
  itself, `det f` is the integer determinant of its restriction to `L`.
* `AddMonoidHom.existsUnique_continuousLinearMap_eq_on_lattice`: an additive homomorphism from a
  full lattice into a real topological vector space extends uniquely to a continuous `ℝ`-linear map.
-/

public section

open MeasureTheory Module Set

/-! ### Fundamental domains of integer spans -/

namespace ZSpan

/-- The fundamental domain of a basis is convex. -/
theorem convex_fundamentalDomain {K : Type*} [NormedField K] [LinearOrder K]
    [IsStrictOrderedRing K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] {ι : Type*}
    (β : Basis ι K E) :
    Convex K (ZSpan.fundamentalDomain β) := by
  intro x hx y hy a t ha ht hat
  rw [ZSpan.mem_fundamentalDomain] at hx hy ⊢
  intro i
  simpa using convex_Ico (0 : K) 1 (hx i) (hy i) ha ht hat

/-- Two vectors in the integer span that translate the same point into the fundamental domain
in subtraction form are equal. -/
theorem eq_of_sub_mem_fundamentalDomain {K : Type*} [NormedField K] [LinearOrder K]
    [IsStrictOrderedRing K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] {ι : Type*}
    (β : Basis ι K E) {x w₁ w₂ : E} (hw₁ : w₁ ∈ Submodule.span ℤ (Set.range β))
    (hw₂ : w₂ ∈ Submodule.span ℤ (Set.range β))
    (h₁ : x - w₁ ∈ ZSpan.fundamentalDomain β)
    (h₂ : x - w₂ ∈ ZSpan.fundamentalDomain β) : w₁ = w₂ := by
  refine β.repr.injective (Finsupp.ext fun i ↦ ?_)
  obtain ⟨a, ha⟩ := (β.mem_span_iff_repr_mem ℤ _).1 hw₁ i
  obtain ⟨b, hb⟩ := (β.mem_span_iff_repr_mem ℤ _).1 hw₂ i
  have h₁i := (ZSpan.mem_fundamentalDomain β).1 h₁ i
  have h₂i := (ZSpan.mem_fundamentalDomain β).1 h₂ i
  simp only [map_sub, sub_apply, ← ha, ← hb, eq_intCast, Set.mem_Ico] at h₁i h₂i ⊢
  have h₃ : (a : K) < b + 1 := by linarith [h₁i.1, h₂i.2]
  have h₄ : (b : K) < a + 1 := by linarith [h₂i.1, h₁i.2]
  have h₅ : a < b + 1 := by exact_mod_cast h₃
  have h₆ : b < a + 1 := by exact_mod_cast h₄
  exact congrArg (Int.cast : ℤ → K) (by omega)

/-- The half-open fundamental domain of a product basis is the product of the two
half-open fundamental domains. -/
@[simp]
theorem fundamentalDomain_prod {ι κ E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {K : Type*} [NormedField K] [LinearOrder K] [NormedSpace K E] [NormedSpace K F]
    (b : Basis ι K E) (c : Basis κ K F) :
    ZSpan.fundamentalDomain (b.prod c) =
      ZSpan.fundamentalDomain b ×ˢ ZSpan.fundamentalDomain c := by
  ext
  simp [Sum.forall]

/-- The fundamental domain of a product basis `Pi.basis b` is the product of the fundamental
domains of the factors `b i`. -/
@[simp]
theorem fundamentalDomain_pi_basis {η : Type*} [Fintype η] {F : η → Type*}
    [∀ i, NormedAddCommGroup (F i)] {K : Type*} [NormedField K] [LinearOrder K]
    [∀ i, NormedSpace K (F i)] {κ : η → Type*} (b : ∀ i, Basis (κ i) K (F i)) :
    ZSpan.fundamentalDomain (Pi.basis b) = Set.univ.pi fun i ↦ ZSpan.fundamentalDomain (b i) := by
  ext x
  simp [ZSpan.mem_fundamentalDomain, Sigma.forall]

end ZSpan

namespace Module.Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- The coordinates of a real basis `b` carry a locally finite left-invariant measure `μ` to
Lebesgue measure on `ι → ℝ`, scaled by the measure of the fundamental domain of `b`: every set `s`
has `μ s = μ (fundamentalDomain b) * volume (b.equivFun '' s)`. -/
theorem measure_eq_measure_fundamentalDomain_mul_volume_image [Fintype ι] [MeasurableSpace E]
    [BorelSpace E] (b : Basis ι ℝ E) (μ : Measure E) [μ.IsAddLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] (s : Set E) :
    μ s = μ (ZSpan.fundamentalDomain b) * volume (b.equivFun '' s) := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  set φ := b.equivFun
  let ν : Measure E := volume.map φ.symm
  have hφ : MeasurableEmbedding φ.symm :=
    φ.symm.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have : ν.IsAddHaarMeasure := φ.symm.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  have hν (t : Set E) : ν t = volume (φ '' t) := by
    rw [hφ.map_apply, φ.image_eq_preimage_symm]
  have hF : φ '' ZSpan.fundamentalDomain b = Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1 := by
    rw [ZSpan.map_fundamentalDomain, b.map_equivFun_self, ZSpan.fundamentalDomain_pi_basisFun]
  rw [Measure.isAddLeftInvariant_eq_smul μ ν]
  simp [hν, hF, Real.volume_pi_Ico]

/-- The real basis of the lattice `span ℤ (range b)` determined by its `ℤ`-basis
`b.restrictScalars ℤ` is `b`; for `b = Pi.basisFun ℝ ι`, the real basis of the standard lattice
`ℤ^ι` given by its standard `ℤ`-basis is the standard basis of `ι → ℝ`. -/
@[simp]
theorem ofZLatticeBasis_restrictScalars [Finite ι] [FiniteDimensional ℝ E] (b : Basis ι ℝ E) :
    (b.restrictScalars ℤ).ofZLatticeBasis ℝ (Submodule.span ℤ (range b)) = b :=
  Basis.eq_of_apply_eq fun i ↦ by
    rw [Basis.ofZLatticeBasis_apply, Basis.restrictScalars_apply]

end Module.Basis

namespace ZLattice

/-- A lattice basis parallelepiped is also a fundamental domain for right translation. -/
theorem isAddFundamentalDomain_op {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {ι : Type*}
    [Finite ι] [MeasurableSpace E] [OpensMeasurableSpace E] (b : Module.Basis ι ℤ L)
    (μ : Measure E) :
    IsAddFundamentalDomain L.toAddSubgroup.op
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) μ :=
  isAddFundamentalDomain_op_iff.2 (ZLattice.isAddFundamentalDomain b μ)

end ZLattice

namespace TauCeti

open scoped ENNReal Pointwise in
/-- **Lattice tilings with large cells.** A nontrivial finite-dimensional real normed space `E`
is tiled by the translates of a bounded convex set `T` under a countable subgroup `G`, with `T` of
measure at least any prescribed `M < ∞` for a given additive Haar measure `μ`. -/
theorem exists_isAddFundamentalDomain_convex_le_measure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {M : ℝ≥0∞} (hM : M ≠ ∞) :
    ∃ (G : AddSubgroup E) (T : Set E), Countable G ∧ IsAddFundamentalDomain G T μ ∧
      Convex ℝ T ∧ Bornology.IsBounded T ∧ M ≤ μ T := by
  set b₀ := Module.finBasis ℝ E
  set T₀ := ZSpan.fundamentalDomain b₀
  have hT₀ : μ T₀ ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero b₀
  have hT₀fin : μ T₀ ≠ ∞ := (ZSpan.fundamentalDomain_isBounded b₀).measure_lt_top.ne
  have hv : 0 < μ.real T₀ := ENNReal.toReal_pos hT₀ hT₀fin
  -- Scale the basis by `L ≥ 1`, large enough that the cell has measure at least `M`.
  set L := max 1 (M.toReal / μ.real T₀)
  have hL : 1 ≤ L := le_max_left _ _
  have hL₀ : L ≠ 0 := (zero_lt_one.trans_le hL).ne'
  set b := b₀.map (LinearEquiv.smulOfNeZero ℝ E L hL₀)
  refine ⟨(Submodule.span ℤ (range b)).toAddSubgroup, ZSpan.fundamentalDomain b,
    inferInstanceAs (Countable (Submodule.span ℤ (range b))), ZSpan.isAddFundamentalDomain' b μ,
    ZSpan.convex_fundamentalDomain b, ZSpan.fundamentalDomain_isBounded b, ?_⟩
  have himage : ZSpan.fundamentalDomain b = L • T₀ := by
    rw [← ZSpan.map_fundamentalDomain, ← Set.image_smul]
    simp only [LinearEquiv.smulOfNeZero_apply, T₀]
  have hLn : L ≤ L ^ finrank ℝ E := le_self_pow₀ hL Module.finrank_pos.ne'
  have hLn₀ : (0 : ℝ) ≤ L ^ finrank ℝ E := by positivity
  have h1 : M.toReal / μ.real T₀ ≤ L := le_max_right _ _
  rw [div_le_iff₀ hv] at h1
  -- Compare the real parts: `M ≤ L ^ n μ(T₀)`.
  rw [himage, Measure.addHaar_smul, ← ENNReal.toReal_le_toReal hM (by finiteness)]
  simp only [ENNReal.toReal_mul, ← measureReal_def, abs_of_nonneg hLn₀, ENNReal.toReal_ofReal hLn₀]
  nlinarith

/-- For a finite index type `d` and a ring `S` of characteristic zero, the integer vectors `d → ℤ`
correspond bijectively via `n ↦ (fun i ↦ (n i : S))` to the standard lattice
`ℤ^d = span ℤ (range (Pi.basisFun S d)) ⊆ S^d`, so summability over `d → ℤ` is equivalent to
summability over that lattice. -/
theorem summable_pi_int_iff_summable_span {d : Type*} [Finite d] {S : Type*} [Ring S] [CharZero S]
    {α : Type*} [AddCommMonoid α] [TopologicalSpace α] {f : (d → S) → α} :
    (Summable fun n : d → ℤ ↦ f fun i ↦ (n i : S)) ↔
      Summable fun ℓ : Submodule.span ℤ (Set.range (Pi.basisFun S d)) ↦ f ℓ := by
  have hinj : Function.Injective ((Int.castAddHom S).compLeft d) :=
    Int.cast_injective.comp_left
  let e : (d → ℤ) ≃ Submodule.span ℤ (Set.range (Pi.basisFun S d)) :=
    (Equiv.ofInjective ((Int.castAddHom S).compLeft d) hinj).trans
      (Set.equivOfEq (Pi.coe_span_int_basisFun S d).symm)
  have hcomp (n : d → ℤ) : (Int.castAddHom S).compLeft d n = fun i ↦ (n i : S) :=
    funext fun i ↦ by simp
  rw [← e.summable_iff (f := fun ℓ : Submodule.span ℤ (Set.range (Pi.basisFun S d)) ↦ f ℓ)]
  simp [Function.comp_def, e, Set.equivOfEq, Equiv.subtypeEquivProp, hcomp]

end TauCeti

/-! ### Pull-backs and ranges of lattices -/

namespace ZLattice

/-- A vector lies in the pull-back of a lattice along a linear map exactly when its image lies in
the lattice. -/
@[simp]
theorem mem_comap (K : Type*) [NormedField K] {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (L : Submodule ℤ E)
    (e : F →ₗ[K] E) {x : F} : x ∈ ZLattice.comap K L e ↔ e x ∈ L :=
  Iff.rfl

/-- The pull-back of a lattice along a linear map does not depend on the field of scalars: for a
`K'`-linear map `e` and a field `K` acting compatibly on `K'`, `E` and `F` (for instance
`ℝ ⊆ ℂ`), pulling back along `e` viewed as a `K`-linear map gives the same subgroup. -/
@[simp]
theorem comap_restrictScalars (K : Type*) {K' : Type*} [NormedField K] [NormedField K']
    [SMul K K'] {E F : Type*} [NormedAddCommGroup E] [NormedSpace K' E] [NormedSpace K E]
    [IsScalarTower K K' E] [NormedAddCommGroup F] [NormedSpace K' F] [NormedSpace K F]
    [IsScalarTower K K' F] (L : Submodule ℤ E) (e : F →ₗ[K'] E) :
    ZLattice.comap K L (e.restrictScalars K) = ZLattice.comap K' L e := by
  simp only [ZLattice.comap, LinearMap.restrictScalars_trans]

/-- The restriction `L ∩ V` of a discrete subgroup `L` to a subspace `V`, viewed as a subgroup of
`V`, is discrete. -/
instance instDiscreteTopologyComapSubtype {K : Type*} [NormedField K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] (L : Submodule ℤ E) [DiscreteTopology L]
    (V : Submodule K E) : DiscreteTopology (ZLattice.comap K L V.subtype) :=
  comap_discreteTopology K L continuous_subtypeVal V.injective_subtype

/-- A discrete subgroup `L` is a full lattice in its `K`-span: viewed as a subgroup of
`span K L`, it spans that space. -/
instance instIsZLatticeComapSpanSubtype {K : Type*} [NormedField K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] (L : Submodule ℤ E) [DiscreteTopology L] :
    IsZLattice K (ZLattice.comap K L (Submodule.span K (L : Set E)).subtype) :=
  ⟨by rw [ZLattice.coe_comap]; exact Submodule.span_span_coe_preimage⟩

section LinearIsometryEquiv

variable {K : Type*} [NormedField K] {E F : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup F] [NormedSpace K F] (L : Submodule ℤ E) [DiscreteTopology L]
  (e : F ≃ₗᵢ[K] E)

-- Mathlib states these instances for the map underlying a continuous linear equivalence; the
-- map underlying a linear isometry equivalence is the same by definition, but instance search
-- does not see through `LinearIsometryEquiv.toContinuousLinearEquiv`.
/-- The pull-back of a discrete subgroup along a linear isometry equivalence is discrete. -/
instance instDiscreteTopologyComapLinearIsometryEquiv :
    DiscreteTopology (ZLattice.comap K L e.toLinearEquiv.toLinearMap) :=
  inferInstanceAs (DiscreteTopology (ZLattice.comap K L e.toContinuousLinearEquiv.toLinearMap))

/-- The pull-back of a full lattice along a linear isometry equivalence is a full lattice. -/
instance instIsZLatticeComapLinearIsometryEquiv [IsZLattice K L] :
    IsZLattice K (ZLattice.comap K L e.toLinearEquiv.toLinearMap) :=
  inferInstanceAs (IsZLattice K (ZLattice.comap K L e.toContinuousLinearEquiv.toLinearMap))

end LinearIsometryEquiv

/-- Precomposing a linear map with a linear equivalence leaves its range unchanged, hence preserves
discreteness of the range. -/
instance instDiscreteTopologyRangeCompEquiv {R Λ Λ' E : Type*} [Semiring R]
    [AddCommMonoid Λ] [AddCommMonoid Λ'] [AddCommMonoid E]
    [Module R Λ] [Module R Λ'] [Module R E] [TopologicalSpace E]
    (f : Λ →ₗ[R] E) (α : Λ' ≃ₗ[R] Λ) [DiscreteTopology (LinearMap.range f)] :
    DiscreteTopology (LinearMap.range (f.comp α.toLinearMap)) :=
  α.range_comp f ▸ inferInstance

/-- Precomposing a `ℤ`-linear map with a `ℤ`-linear equivalence leaves its range unchanged, hence
preserves `IsZLattice`. -/
instance instIsZLatticeRangeCompEquiv {K Λ Λ' E : Type*} [NormedField K]
    [AddCommMonoid Λ] [AddCommMonoid Λ'] [Module ℤ Λ] [Module ℤ Λ']
    [NormedAddCommGroup E] [NormedSpace K E]
    (f : Λ →ₗ[ℤ] E) (α : Λ' ≃ₗ[ℤ] Λ) [DiscreteTopology (LinearMap.range f)]
    [IsZLattice K (LinearMap.range f)] :
    IsZLattice K (LinearMap.range (f.comp α.toLinearMap)) where
  span_top := by rw [α.range_comp f]; exact IsZLattice.span_top

/-! ### Discreteness, finiteness, and rank -/

/-- A finitely generated full lattice in a normed space over a normed field `K` forces the space
to be finite-dimensional over `K`. -/
theorem finiteDimensional_of_isZLattice {K : Type*} [NormedField K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice K L] [Module.Finite ℤ L] : FiniteDimensional K E :=
  Module.finite_def.2 <| by
    simpa [IsZLattice.span_top] using (Module.Finite.iff_fg.1 ‹Module.Finite ℤ L›).span (A := K)

/-- A subgroup whose squared norms are all integer multiples `c * m` (`m : ℤ`) of a fixed real
constant `c` is discrete. -/
theorem discreteTopology_of_norm_sq_mem_int_mul {E : Type*} [NormedAddCommGroup E]
    {L : Submodule ℤ E} {c : ℝ} (h : ∀ x ∈ L, ∃ m : ℤ, ‖x‖ ^ 2 = c * m) :
    DiscreteTopology L := by
  rcases eq_or_ne c 0 with rfl | hc
  · have : Subsingleton L := ⟨fun x y ↦ Subtype.ext <| by
      obtain ⟨m, hm⟩ := h (x - y) (L.sub_mem x.property y.property)
      have h0 : ‖(x : E) - y‖ = 0 := by simpa using hm
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)⟩
    infer_instance
  · refine DiscreteTopology.of_forall_le_norm (Real.sqrt_pos.2 (abs_pos.2 hc)) fun y hy ↦ ?_
    obtain ⟨m, hm⟩ := h y y.property
    have hy0 : 0 < ‖(y : E)‖ := norm_pos_iff.2 fun h0 ↦ hy (Subtype.ext h0)
    have hm0 : m ≠ 0 := by
      rintro rfl
      have : ‖(y : E)‖ ^ 2 = 0 := by simpa using hm
      exact (pow_pos hy0 2).ne' this
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have h1 : |c| ≤ ‖(y : E)‖ ^ 2 := by
      calc |c| = |c| * 1 := (mul_one _).symm
        _ ≤ |c| * |(m : ℝ)| := by gcongr
        _ = |c * m| := (abs_mul c m).symm
        _ = ‖(y : E)‖ ^ 2 := by rw [← hm, abs_of_nonneg (sq_nonneg _)]
    exact (Real.sqrt_le_iff.2 ⟨hy0.le, h1⟩).trans_eq (Submodule.norm_coe y).symm

/-- The `ℤ`-span of a single vector in a real normed space has the discrete topology. -/
instance instDiscreteTopologySpanSingleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : DiscreteTopology (Submodule.span ℤ {v}) :=
  let _ : NormedSpace ℚ E := NormedSpace.restrictScalars ℚ ℝ E
  DiscreteTopology.of_subset (NormedSpace.discreteTopology_zmultiples v)
    (Submodule.span_singleton_toAddSubgroup_eq_zmultiples v).le

end ZLattice

namespace IsZLattice

/-- A discrete subgroup containing a full lattice is a full lattice. -/
theorem of_le {K : Type*} [NormedField K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₁] [IsZLattice K L₁] [DiscreteTopology L₂]
    (h : L₁ ≤ L₂) : IsZLattice K L₂ :=
  ⟨eq_top_iff.2 (IsZLattice.span_top (K := K) (L := L₁) ▸ Submodule.span_mono h)⟩

/-- A discrete subgroup containing the image of a full lattice under a surjective linear map is a
full lattice. -/
theorem of_le_comap {K : Type*} [NormedField K] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice K L] {L' : Submodule ℤ F}
    [DiscreteTopology L'] {f : E →ₗ[K] F} (hf : Function.Surjective f)
    (h : L ≤ L'.comap (f.restrictScalars ℤ)) : IsZLattice K L' := by
  refine ⟨top_unique ?_⟩
  rw [← LinearMap.range_eq_top.2 hf, LinearMap.range_eq_map,
    ← IsZLattice.span_top (K := K) (L := L), Submodule.map_span, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  exact Submodule.subset_span (h hv)

/-- A discrete subgroup whose rank is the dimension of the ambient space is a full lattice. The
converse is `ZLattice.rank`. -/
theorem of_finrank_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L]
    (h : finrank ℤ L = finrank ℝ E) : IsZLattice ℝ L := by
  have hL : DiscreteTopology (Submodule.span ℤ (L : Set E)) := by rwa [Submodule.span_eq]
  refine ⟨Submodule.eq_top_of_finrank_eq ?_⟩
  rw [← h, ← Set.finrank, Real.finrank_eq_int_finrank_of_discrete hL, Set.finrank,
    Submodule.span_eq]

/-- A discrete subgroup of finite index in a full lattice is a full lattice. -/
theorem of_relIndex_ne_zero {K : Type*} [NormedField K] [CharZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₁]
    [DiscreteTopology L₂] [IsZLattice K L₂] (h : L₁.toAddSubgroup.relIndex L₂.toAddSubgroup ≠ 0) :
    IsZLattice K L₁ := by
  refine ⟨eq_top_iff.2 ?_⟩
  rw [← IsZLattice.span_top (K := K) (L := L₂), Submodule.span_le]
  intro x hx
  obtain ⟨n, hn, -, hmem⟩ := AddSubgroup.exists_nsmul_mem_of_relIndex_ne_zero h hx
  have hx' : x = (n : K)⁻¹ • (n • x) := by
    rw [← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ (Nat.cast_ne_zero.2 hn.ne')]
  rw [hx']
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem.1)

/-- **A full lattice has finite index in every discrete subgroup containing it.** -/
theorem relIndex_ne_zero_of_le (K : Type*) [NormedField K] [LinearOrder K] [IsStrictOrderedRing K]
    [HasSolidNorm K] [FloorRing K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    [FiniteDimensional K E] [ProperSpace E] {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₁]
    [IsZLattice K L₁] [DiscreteTopology L₂] (h : L₁ ≤ L₂) :
    L₁.toAddSubgroup.relIndex L₂.toAddSubgroup ≠ 0 := by
  have : IsZLattice K L₂ := IsZLattice.of_le h
  have := ZLattice.module_free K L₂
  have := ZLattice.module_finite K L₂
  have hfin : Finite (L₂ ⧸ L₁.comap L₂.subtype) :=
    Submodule.finiteQuotientOfFreeOfRankEq _ <| by
      rw [(Submodule.comapSubtypeEquivOfLe h).finrank_eq, ZLattice.rank K, ZLattice.rank K]
  -- By definitional unfolding, `L₁.comap L₂.subtype` has underlying additive subgroup
  -- `L₁.toAddSubgroup.addSubgroupOf L₂.toAddSubgroup`, and a `Submodule` quotient is the quotient
  -- by the underlying additive subgroup; Mathlib's `Submodule.finite_quotient_smul` uses the same
  -- identification. So `hfin` is finiteness of the quotient defining the relative index.
  have : Finite (L₂.toAddSubgroup ⧸ L₁.toAddSubgroup.addSubgroupOf L₂.toAddSubgroup) := hfin
  exact AddSubgroup.index_ne_zero_of_finite

/-- **At most `dim E` vectors whose integer span contains a full lattice are independent.** -/
theorem linearIndependent_of_le_span {K : Type*} [NormedField K] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace K E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice K L] {ι : Type*}
    [Fintype ι] {v : ι → E} (hcard : Fintype.card ι ≤ finrank K E)
    (hv : L ≤ Submodule.span ℤ (range v)) : LinearIndependent K v := by
  have hspan : (⊤ : Submodule K E) ≤ Submodule.span K (range v) := by
    rw [← IsZLattice.span_top (K := K) (L := L), Submodule.span_le]
    exact fun x hx ↦ Submodule.span_le_restrictScalars ℤ K _ (hv hx)
  exact linearIndependent_of_top_le_span_of_card_le_finrank hspan hcard

/-- **A full lattice over a field of characteristic zero is finite exactly when the space is
zero.** -/
theorem finite_iff_subsingleton {K : Type*} [NormedField K] [CharZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice K L] : Finite L ↔ Subsingleton E := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have hL (x : E) (hx : x ∈ L) : x = 0 := by
    obtain ⟨n, hn, hnx⟩ := (isOfFinAddOrder_of_finite (⟨x, hx⟩ : L)).exists_nsmul_eq_zero
    have h : n • x = 0 := congrArg Subtype.val hnx
    rw [← Nat.cast_smul_eq_nsmul K] at h
    exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  have hle : (⊤ : Submodule K E) ≤ ⊥ := by
    rw [← IsZLattice.span_top (K := K) (L := L), ← Submodule.span_zero_singleton K]
    exact Submodule.span_mono hL
  exact (Submodule.subsingleton_iff K).mp
    (subsingleton_iff_bot_eq_top.mp (le_antisymm hle bot_le).symm)

/-- A full lattice in a nontrivial space is nonzero. -/
theorem ne_bot (K : Type*) [NormedField K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice K L] : L ≠ ⊥ := by
  rintro rfl
  simpa using IsZLattice.span_top (K := K) (L := (⊥ : Submodule ℤ E))

end IsZLattice

/-! ### Bases, determinants, and extensions -/

namespace ZLattice

section OrderedField

variable (K : Type*) [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] [HasSolidNorm K]
  [FloorRing K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
  [ProperSpace E]

/-- A full lattice is the `ℤ`-span of a `K`-basis of the ambient space indexed by
`Fin (finrank K E)`. -/
theorem exists_basis_span_eq (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice K L] :
    ∃ b : Basis (Fin (finrank K E)) K E, Submodule.span ℤ (Set.range b) = L := by
  have := module_finite K L
  have := module_free K L
  let b := Module.finBasisOfFinrankEq ℤ L (ZLattice.rank K L)
  exact ⟨b.ofZLatticeBasis K L, b.ofZLatticeBasis_span K L⟩

/-- An injective `ℤ`-linear map into a finite-dimensional proper normed space over `K` whose range
is a full lattice makes its source a free `ℤ`-module of finite rank. -/
theorem module_free_and_finite_of_injective {Λ : Type*} [AddCommGroup Λ] (f : Λ →ₗ[ℤ] E)
    (hf : Function.Injective f) [DiscreteTopology (LinearMap.range f)]
    [IsZLattice K (LinearMap.range f)] : Module.Free ℤ Λ ∧ Module.Finite ℤ Λ :=
  have := module_free K (LinearMap.range f)
  have := module_finite K (LinearMap.range f)
  ⟨Module.Free.of_equiv (LinearEquiv.ofInjective f hf).symm,
    Module.Finite.equiv (LinearEquiv.ofInjective f hf).symm⟩

end OrderedField

/-- **The determinant of a lattice-preserving map is an integer.** If `f L ⊆ L` for a full lattice
`L`, then `det f` is the determinant of the `ℤ`-linear restriction of `f` to `L`. In infinite
dimension both sides are `1` by convention. -/
theorem det_eq_intCast_det_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {f : E →ₗ[ℝ] E}
    (hf : ∀ l ∈ L, f l ∈ L) :
    LinearMap.det f = ((LinearMap.det ((f.restrictScalars ℤ).restrict hf) : ℤ) : ℝ) := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · -- A finitely generated full lattice would make `E` finite-dimensional.
    have hL : ¬Module.Finite ℤ L := fun hL ↦ hE (finiteDimensional_of_isZLattice L)
    rw [LinearMap.det_eq_one_of_not_module_finite hE,
      LinearMap.det_eq_one_of_not_module_finite hL, Int.cast_one]
  have := ZLattice.module_free ℝ L
  have j := isBaseChange_subtype ℝ L
  -- `f` is the base change of its restriction: both agree on `L`.
  have hg : j.endHom ((f.restrictScalars ℤ).restrict hf) = f :=
    j.algHom_ext _ _ fun x ↦ IsBaseChange.endHom_comp_apply j _ x
  conv_lhs => rw [← hg]
  rw [IsBaseChange.det_endHom, eq_intCast]

end ZLattice

namespace AddMonoidHom

/-- Every additive homomorphism `F : L →+ W` from a full lattice `L` of a finite-dimensional real
normed space `E` into a real vector space `W` with continuous addition and scalar multiplication
extends uniquely to a continuous `ℝ`-linear map `E →L[ℝ] W`. -/
theorem existsUnique_continuousLinearMap_eq_on_lattice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [ContinuousAdd W] [ContinuousSMul ℝ W] (F : L →+ W) :
    ∃! B : E →L[ℝ] W, ∀ l : L, B l = F l := by
  have : ContinuousNeg W := .of_continuousConstSMul ℝ W
  have : IsTopologicalAddGroup W := {}
  let h := ZLattice.isBaseChange_subtype ℝ L
  refine ⟨LinearMap.toContinuousLinearMap (h.lift F.toIntLinearMap),
    fun l ↦ h.lift_eq F.toIntLinearMap l, fun B hB ↦ ContinuousLinearMap.coe_injective ?_⟩
  exact h.algHom_ext B.toLinearMap (h.lift F.toIntLinearMap) fun l ↦
    (hB l).trans (h.lift_eq F.toIntLinearMap l).symm

end AddMonoidHom
