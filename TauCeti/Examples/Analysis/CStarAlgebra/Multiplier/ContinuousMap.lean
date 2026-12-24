/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Multiplier.ZeroAtInfty.ContinuousMap
public import TauCeti.Topology.Maps.IsEmpty
public import TauCeti.Topology.Order.Interval.LocallyCompact

/-!
# Multiplier morphisms induced by continuous maps

Concrete checks of `ContinuousMap.compMultiplierEquiv` and
`ContinuousMap.range_compMultiplier_subset_range_coe_iff`:

1. The inclusion `(0, 1) → [0, 1]` induces a nondegenerate star homomorphism
   `C₀([0, 1], ℂ) → 𝓜(ℂ, C₀((0, 1), ℂ))` (`isMultiplierNondegenerate_iooInclusion`), but the
   constant function `1` on `[0, 1]` restricts to a function outside `C₀((0, 1), ℂ)`
   (`compMultiplier_one_notMem_range_coe`), and the inclusion is not proper
   (`not_isProperMap_iooInclusion`).
2. For empty `X`, `C₀(X, ℂ)` is zero, the only star homomorphism into `𝓜(ℂ, C₀(X, ℂ))` is `0`
   (`eq_zero_of_isEmpty`), it is nondegenerate (`isMultiplierNondegenerate_zero_of_isEmpty`), and it
   is the homomorphism of the empty map (`compMultiplier_emptyMap`), which is proper
   (`isProperMap_emptyMap`). For empty `Y` and nonempty `X` there is no continuous map `X → Y`
   (`isEmpty_continuousMap`), so for nonempty locally compact regular `X` the zero homomorphism
   is degenerate (`not_isMultiplierNondegenerate_zero`).
3. The identity of `ℝ` induces the inclusion of `C₀(ℝ, ℂ)` into its multiplier algebra and is
   proper, so its homomorphism takes values in `C₀(ℝ, ℂ)` (`range_compMultiplier_id_subset`). The
   constant map `ℝ → ℝ` at `0` induces `f ↦ f 0 • 1`
   (`multiplierStarAlgEquiv_compMultiplier_const`), which is nondegenerate
   (`isMultiplierNondegenerate_compMultiplier_const`) but does not take values in `C₀(ℝ, ℂ)`
   (`not_range_compMultiplier_const_subset`), matching that the map is not proper
   (`not_isProperMap_const`).
-/

public section

noncomputable section

open Filter Topology ZeroAtInftyContinuousMap ContinuousMap
open scoped BoundedContinuousFunction MultiplierAlgebra ZeroAtInfty

namespace TauCeti.MultiplierContinuousMapExample

/-! ### 1. The inclusion `(0, 1) → [0, 1]` -/

/-- The inclusion of `(0, 1)` into `[0, 1]`. -/
def iooInclusion : C(Set.Ioo (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) :=
  ContinuousMap.inclusion Set.Ioo_subset_Icc_self

@[simp]
theorem coe_iooInclusion_apply (t : Set.Ioo (0 : ℝ) 1) : (iooInclusion t : ℝ) = t :=
  (rfl)

/-- The restriction along the inclusion `(0, 1) → [0, 1]` is nondegenerate. -/
theorem isMultiplierNondegenerate_iooInclusion :
    iooInclusion.compMultiplier.IsMultiplierNondegenerate :=
  iooInclusion.isMultiplierNondegenerate_compMultiplier

/-- The constant function `1` on the compact interval `[0, 1]`, as a function vanishing at
infinity. -/
def one : C₀(Set.Icc (0 : ℝ) 1, ℂ) :=
  ContinuousMap.liftZeroAtInfty 1

@[simp]
theorem one_apply (t : Set.Icc (0 : ℝ) 1) : one t = 1 :=
  (rfl)

/-- The restriction of the constant function `1` to `(0, 1)` does not lie in `C₀((0, 1), ℂ)`. -/
theorem compMultiplier_one_notMem_range_coe :
    iooInclusion.compMultiplier one ∉ Set.range (DoubleCentralizer.coe ℂ) := by
  have : NoncompactSpace (Set.Ioo (0 : ℝ) 1) := not_compactSpace_iff.1 fun h =>
    (isCompact_Ioo_iff.1 (isCompact_iff_compactSpace.2 h)).not_gt one_pos
  rw [compMultiplier_apply, ← multiplierStarAlgEquiv_symm_apply,
    BoundedContinuousFunction.multiplierStarAlgEquiv_symm_mem_range_coe_iff]
  intro h
  refine one_ne_zero (tendsto_const_nhds_iff.1 (h.congr fun t => ?_))
  simp

/-- The inclusion `(0, 1) → [0, 1]` is not proper. -/
theorem not_isProperMap_iooInclusion : ¬ IsProperMap iooInclusion := fun hp =>
  compMultiplier_one_notMem_range_coe <|
    (range_compMultiplier_subset_range_coe_iff iooInclusion).2 hp ⟨one, rfl⟩

/-! ### 2. Empty spaces -/

section EmptyDomain

variable (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [IsEmpty X]

/-- For empty `X`, `C₀(X, ℂ)` is zero. -/
theorem subsingleton_zeroAtInfty : Subsingleton C₀(X, ℂ) :=
  ⟨eq_of_empty⟩

/-- For empty `X`, the only star homomorphism `C₀(Y, ℂ) → 𝓜(ℂ, C₀(X, ℂ))` is `0`. -/
theorem eq_zero_of_isEmpty (φ : C₀(Y, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ))) : φ = 0 := by
  ext f : 1
  apply (multiplierStarAlgEquiv X).injective
  ext x
  exact isEmptyElim x

/-- The empty map `X → Y`. -/
def emptyMap : C(X, Y) :=
  ⟨isEmptyElim, continuous_of_discreteTopology⟩

/-- The homomorphism of the empty map is `0`. -/
theorem compMultiplier_emptyMap : (emptyMap X Y).compMultiplier = 0 :=
  eq_zero_of_isEmpty X Y _

/-- The empty map is proper. -/
theorem isProperMap_emptyMap : IsProperMap (emptyMap X Y) :=
  (IsClosedEmbedding.of_isEmpty _).isProperMap

/-- For empty `X`, the zero homomorphism `C₀(Y, ℂ) → 𝓜(ℂ, C₀(X, ℂ))` is nondegenerate: its closed
span `0` is all of `C₀(X, ℂ)`. -/
theorem isMultiplierNondegenerate_zero_of_isEmpty :
    (0 : C₀(Y, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ))).IsMultiplierNondegenerate :=
  NonUnitalStarAlgHom.isMultiplierNondegenerate_iff_dense.2 fun g => by
    rw [eq_of_empty g 0]
    exact subset_closure (Submodule.zero_mem _)

/-- For empty `X`, the homomorphism of the empty map takes values in `C₀(X, ℂ)`. -/
theorem range_compMultiplier_emptyMap_subset :
    Set.range (emptyMap X Y).compMultiplier ⊆ Set.range (DoubleCentralizer.coe ℂ) := by
  rintro _ ⟨f, rfl⟩
  exact ⟨0, by rw [compMultiplier_emptyMap, NonUnitalStarAlgHom.zero_apply,
    DoubleCentralizer.coe_zero]⟩

/-- For empty `X`, the zero homomorphism corresponds to the empty map. -/
theorem compMultiplierEquiv_emptyMap [LocallyCompactSpace Y] [T2Space Y] :
    compMultiplierEquiv X Y (emptyMap X Y) = ⟨0, isMultiplierNondegenerate_zero_of_isEmpty X Y⟩ :=
  Subtype.ext ((compMultiplierEquiv_apply _).trans (compMultiplier_emptyMap X Y))

end EmptyDomain

section EmptyCodomain

variable (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [IsEmpty Y]

/-- For empty `Y` and nonempty `X`, there is no continuous map `X → Y`. -/
theorem isEmpty_continuousMap : IsEmpty C(X, Y) :=
  DFunLike.coe.isEmpty

/-- For empty `Y` and nonempty locally compact regular `X`, the zero homomorphism
`C₀(Y, ℂ) → 𝓜(ℂ, C₀(X, ℂ))` is degenerate, since a nondegenerate one would give a continuous map
`X → Y`. -/
theorem not_isMultiplierNondegenerate_zero [LocallyCompactSpace X] [RegularSpace X] :
    ¬ (0 : C₀(Y, ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ))).IsMultiplierNondegenerate := fun h =>
  (isEmpty_continuousMap X Y).elim h.toContinuousMap

end EmptyCodomain

/-! ### 3. The identity and a constant map of `ℝ` -/

/-- The identity of `ℝ` is proper, so its homomorphism, the inclusion of `C₀(ℝ, ℂ)` into its
multiplier algebra (`ContinuousMap.compMultiplier_id`), takes values in `C₀(ℝ, ℂ)`. -/
theorem range_compMultiplier_id_subset :
    Set.range (ContinuousMap.id ℝ).compMultiplier ⊆ Set.range (DoubleCentralizer.coe ℂ) := by
  rw [range_compMultiplier_subset_range_coe_iff, ContinuousMap.coe_id]
  exact isProperMap_id

/-- The constant map `ℝ → ℝ` at `0` induces `f ↦ f 0 • 1`. -/
theorem multiplierStarAlgEquiv_compMultiplier_const (f : C₀(ℝ, ℂ)) :
    multiplierStarAlgEquiv ℝ ((ContinuousMap.const ℝ (0 : ℝ)).compMultiplier f) =
      BoundedContinuousFunction.const ℝ (f 0) := by
  ext t
  simp

/-- The constant map `ℝ → ℝ` at `0` is not proper. -/
theorem not_isProperMap_const : ¬ IsProperMap (ContinuousMap.const ℝ (0 : ℝ)) := fun hp =>
  not_compactSpace_iff.2 inferInstance ((isProperMap_const_iff (0 : ℝ)).1 hp)

/-- The homomorphism of the constant map `ℝ → ℝ` at `0` is nondegenerate. -/
theorem isMultiplierNondegenerate_compMultiplier_const :
    (ContinuousMap.const ℝ (0 : ℝ)).compMultiplier.IsMultiplierNondegenerate :=
  isMultiplierNondegenerate_compMultiplier _

/-- The homomorphism of the constant map `ℝ → ℝ` at `0` does not take values in `C₀(ℝ, ℂ)`. -/
theorem not_range_compMultiplier_const_subset :
    ¬ Set.range (ContinuousMap.const ℝ (0 : ℝ)).compMultiplier ⊆
      Set.range (DoubleCentralizer.coe ℂ) := by
  rw [range_compMultiplier_subset_range_coe_iff]
  exact not_isProperMap_const

end TauCeti.MultiplierContinuousMapExample
