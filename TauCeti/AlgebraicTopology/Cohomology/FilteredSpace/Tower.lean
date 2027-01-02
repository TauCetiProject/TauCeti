/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Basic
public import TauCeti.AlgebraicTopology.Cohomology.FilteredSpace.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Tower
public import TauCeti.AlgebraicTopology.Singular.CompactSupport

/-!
# The cohomology of a filtered space and of its stages

Let `X : ℤ → Set Y` be an increasing family of subsets of a topological space `Y`. This file
compares the singular cohomology of `Y` with that of the stages `X p` when the relative cohomology
`Hⁿ(X j, X (j - 1))` of the steps vanishes for large `j`, a bound that may depend on `n`. The stages
of the filtration need not reach `Y`.

* **Restriction to a stage.** Suppose that every compact subset of `Y` lies in some `X q`. If
  `Hⁿ(X j, X (j - 1)) = 0` for all `j > p`, the restriction `Hⁿ(Y) ⟶ Hⁿ(X p)` is a monomorphism
  (`TauCeti.mono_singularCohomologyMap_subtypeVal_of_isZero_steps`); if moreover
  `Hⁿ⁺¹(X j, X (j - 1)) = 0` for all `j > p`, it is an isomorphism
  (`TauCeti.isIso_singularCohomologyMap_subtypeVal_of_isZero_steps`).
* **The inverse-limit obstruction.** The modules `Hⁿ(X 0) ← Hⁿ(X 1) ← ⋯` form a tower
  (`TauCeti.filteredSpaceCohomologyTower`). If `Hⁿ⁺¹(X j, X (j - 1)) = 0` for large `j`, its
  transitions are eventually surjective, so it satisfies the Mittag-Leffler condition
  (`TauCeti.isMittagLeffler_filteredSpaceCohomologyTower`) and its `lim¹` vanishes
  (`TauCeti.subsingleton_limOne_filteredSpaceCohomologyTower`).
* **Cohomology as a limit.** If every compact subset of `Y` lies in some `X q` and
  `Hⁿ(X j, X (j - 1)) = 0` for large `j`, the `lim¹` term of the Milnor sequence for `Hⁿ(Y)`
  therefore vanishes, and `Hⁿ(Y)` is the limit of the `Hⁿ(X j)`
  (`TauCeti.filteredSpaceCohomologyToLim_bijective`).

For the filtration of the total space of a fibration by the preimages of the skeleta of the base,
these are the comparison of the cohomology of the total space with that of the preimages of the
skeleta and the vanishing of the inverse-limit obstruction to the convergence of the cohomological
Serre spectral sequence.

## Main definitions

* `TauCeti.filteredSpaceCohomologyTower`: the tower of the cohomology modules of the stages.
* `TauCeti.filteredSpaceCohomologyToLim`: the map from the cohomology of `Y` to its limit.

## References

* J. Milnor, *On axiomatic homology theory*, Pacific J. Math. 12 (1962), 337–341.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 3.1 (convergence and the derived functor of the limit).
-/

public section

noncomputable section

open CategoryTheory Limits Topology

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*)
  [Ring k] [Linear k C] (M : C) {Y : TopCat.{w}} {X : ℤ → Set Y} (hX : Monotone X)

section Restriction

variable (hK : ∀ K : Set Y, IsCompact K → ∃ q, K ⊆ X q) {p : ℤ} {n : ℕ}
  (h : ∀ j, p < j →
    IsZero ((TopPair.ofInclusion (hX (by lia : j - 1 ≤ j))).singularCohomology R k M n))

include hK h in
/-- **Restriction to a stage of a filtered space is injective on cohomology** in degree `n` when
the relative cohomology `Hⁿ(X j, X (j - 1))` of the later steps `j > p` vanishes, provided that
every compact subset of `Y` lies in some stage. -/
theorem mono_singularCohomologyMap_subtypeVal_of_isZero_steps :
    Mono (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom (ContinuousMap.subtypeVal (X p))) n) :=
  ((TopPair.ofSubset (X p)).singularCohomology_exact_space R k M n).mono_g
    ((isZero_singularCohomology_ofSubset_of_isZero_steps hX hK h).eq_of_src _ _)

include hK h in
/-- **Restriction to a stage of a filtered space is an isomorphism on cohomology** in degree `n`
when the relative cohomology of the later steps `(X j, X (j - 1))`, `j > p`, vanishes in the
degrees `n` and `n + 1`, provided that every compact subset of `Y` lies in some stage. -/
theorem isIso_singularCohomologyMap_subtypeVal_of_isZero_steps
    (h' : ∀ j, p < j → IsZero ((TopPair.ofInclusion (hX (by lia : j - 1 ≤ j))).singularCohomology
      R k M (n + 1))) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom (ContinuousMap.subtypeVal (X p))) n) :=
  (TopPair.ofSubset (X p)).isIso_singularCohomologyMap_map_of_isZero R k M
    (isZero_singularCohomology_ofSubset_of_isZero_steps hX hK h)
    (isZero_singularCohomology_ofSubset_of_isZero_steps hX hK h')

end Restriction

/-- **The tower of the cohomology of the stages of a filtered space**: the singular cohomology
modules `Hⁿ(X 0) ← Hⁿ(X 1) ← ⋯` of the nonnegative stages, with the restrictions. -/
abbrev filteredSpaceCohomologyTower (n : ℕ) : ModuleTower.{v} k :=
  (singularCochainComplexTower R k M
    (subsetDiagram (U := fun j : ℕ ↦ X j) (hX.comp Nat.mono_cast))).homology n

/-- The map from the cohomology of a filtered space `Y` to the limit of the cohomology of its
nonnegative stages, induced by the restrictions `Hⁿ(Y) ⟶ Hⁿ(X j)`. -/
abbrev filteredSpaceCohomologyToLim (n : ℕ) :
    Y.singularCohomology R k M n →ₗ[k] (filteredSpaceCohomologyTower R k M hX n).lim :=
  singularCohomologyToLim R k M
    (subsetCocone (U := fun j : ℕ ↦ X j) (hX.comp Nat.mono_cast)) n

/-- The coordinate at stage `j` is restriction to `X j`. -/
@[simp]
lemma coe_filteredSpaceCohomologyToLim_apply (n : ℕ) (x : Y.singularCohomology R k M n) (j : ℕ) :
    (filteredSpaceCohomologyToLim R k M hX n x :
        (filteredSpaceCohomologyTower R k M hX n).Product) j =
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal (X j))) n x :=
  coe_singularCohomologyToLim_apply R k M
    (subsetCocone (U := fun j : ℕ ↦ X j) (hX.comp Nat.mono_cast)) n x j

/-- The transition is restriction along the inclusion of consecutive stages. -/
lemma filteredSpaceCohomologyTower_transition (n j : ℕ) :
    (filteredSpaceCohomologyTower R k M hX n).transition j =
      (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom (ContinuousMap.inclusion (hX (by lia : (j : ℤ) ≤ (j + 1 : ℕ))))) n).hom :=
  singularCochainComplexTower_homology_transition R k M
    (F := subsetDiagram (U := fun j : ℕ ↦ X j) (hX.comp Nat.mono_cast)) n j

variable {n : ℕ} (N : ℤ)

/-- **The cohomology of the stages of a filtered space is a Mittag-Leffler tower** in degree `n`
when the relative cohomology `Hⁿ⁺¹(X j, X (j - 1))` of the steps vanishes for all `j > N`: the
restrictions `Hⁿ(X j) ⟶ Hⁿ(X (j - 1))` are then surjective for `j > N`. -/
theorem isMittagLeffler_filteredSpaceCohomologyTower
    (h : ∀ j, N < j → IsZero ((TopPair.ofInclusion (hX (by lia : j - 1 ≤ j))).singularCohomology
      R k M (n + 1))) :
    (filteredSpaceCohomologyTower R k M hX n).IsMittagLeffler := by
  refine ModuleTower.isMittagLeffler_of_surjective_of_le _ N.toNat fun j hj ↦ ?_
  have hz := h (j + 1 : ℕ) (by lia)
  rw [TopPair.ofInclusion_congr _ (hX (by lia : (j : ℤ) ≤ (j + 1 : ℕ))) (by simp) rfl] at hz
  have := ((TopPair.ofInclusion (hX (by lia : (j : ℤ) ≤ (j + 1 : ℕ)))
    ).singularCohomology_exact_subspace R k M n (n + 1)).epi_f (hz.eq_of_tgt _ _)
  rw [filteredSpaceCohomologyTower_transition]
  exact (ModuleCat.epi_iff_surjective _).1 this

/-- **The inverse-limit obstruction of a filtered space vanishes**: `lim¹ⱼ Hⁿ(X j) = 0` when the
relative cohomology `Hⁿ⁺¹(X j, X (j - 1))` of the steps vanishes for all `j > N`. -/
theorem subsingleton_limOne_filteredSpaceCohomologyTower
    (h : ∀ j, N < j → IsZero ((TopPair.ofInclusion (hX (by lia : j - 1 ≤ j))).singularCohomology
      R k M (n + 1))) :
    Subsingleton (filteredSpaceCohomologyTower R k M hX n).limOne :=
  ModuleTower.subsingleton_limOne_of_isMittagLeffler _
    (isMittagLeffler_filteredSpaceCohomologyTower R k M hX N h)

/-- **The cohomology of a filtered space is the limit of the cohomology of its stages** in degree
`n` when every compact subset of `Y` lies in some stage and the relative cohomology
`Hⁿ(X j, X (j - 1))` of the steps vanishes for all `j > N`. -/
theorem filteredSpaceCohomologyToLim_bijective (hK : ∀ K : Set Y, IsCompact K → ∃ q, K ⊆ X q)
    (h : ∀ j, N < j → IsZero ((TopPair.ofInclusion (hX (by lia : j - 1 ≤ j))).singularCohomology
      R k M n)) :
    Function.Bijective (filteredSpaceCohomologyToLim R k M hX n) :=
  singularCohomologyToLim_bijective R k M (fun _ ↦ IsEmbedding.subtypeVal)
    (fun K hKc _ ↦ by
      obtain ⟨q, hq⟩ := hK K hKc
      exact ⟨q.toNat, fun x hx ↦ ⟨⟨x, hX (Int.self_le_toNat q) (hq hx)⟩, rfl⟩⟩) n
    fun i hi ↦ by
      subst hi
      exact subsingleton_limOne_filteredSpaceCohomologyTower R k M hX N h

end TauCeti
