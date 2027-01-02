/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Multiplicity
public import TauCeti.RingTheory.CompositionSeries.Additivity
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Composition multiplicities along finite flags

Composition multiplicities add along a finite flag of a module of finite length. For a
flag with factors in a labelled family `Θ` this gives
`[X : S] = ∑ j, (X : Θ j) [Θ j : S]`, where `(X : Θ j)` counts the factors labelled `j`.

The two multiplicity proofs adapt the finite-flag arguments in `FiniteFlag/HomMultiplicity.lean`,
specifically `rank_hom_eq_sum_of_factors`, `FiniteFlag.IsLabeling.rank_hom_eq_sum` and
`hasFiniteFlag.finrank_hom_eq_sum`.
-/

public section

open CategoryTheory

namespace TauCeti.ExactStructure

universe u v w

variable {R : Type u} [Ring R] {E : ExactStructure (ModuleCat.{v} R)}
  {P : ObjectProperty (ModuleCat.{v} R)} {X : ModuleCat.{v} R} {n : ℕ}
  {ι : Type*} {Θ : ι → ModuleCat.{v} R}
  [IsNoetherian R X] [IsArtinian R X]
  [∀ j, IsNoetherian R (Θ j)] [∀ j, IsArtinian R (Θ j)]
  (S : Type w) [AddCommGroup S] [Module R S]

/-- The multiplicity of `S` in a module with a labelled flag is the sum of its
multiplicities in the factors. -/
theorem FiniteFlag.IsLabeling.jordanHolderMultiplicity_eq_sum
    {F : FiniteFlag E P X n} {l : Fin n → ι} (hl : F.IsLabeling Θ l) :
    jordanHolderMultiplicity R X S = ∑ m, jordanHolderMultiplicity R (Θ (l m)) S := by
  have key := F.induction_on_factors (motive := fun _ Z L ↦ ∀ l : List ι,
    L = l.map (fun j ↦ toSkeleton (Θ j)) → ∀ [IsNoetherian R Z] [IsArtinian R Z],
      jordanHolderMultiplicity R Z S = (l.map fun j ↦ jordanHolderMultiplicity R (Θ j) S).sum)
    ?_ ?_ (List.ofFn l) hl.factors_eq_map
  · rw [key, List.map_ofFn, List.sum_ofFn]
    rfl
  · intro Z hZ l hl _ _
    obtain rfl := List.map_eq_nil_iff.mp hl.symm
    have := ModuleCat.subsingleton_of_isZero hZ
    simp [jordanHolderMultiplicity_eq_zero_of_subsingleton]
  · intro _ T L hT ih _ l hl _ _
    obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.mp hl.symm
    obtain ⟨j, rfl, hj⟩ := List.map_eq_singleton_iff.mp h₂
    obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp hj
    have hT := E.shortExact_of_conflation hT
    have := isNoetherian_of_injective T.f.hom hT.moduleCat_injective_f
    have := isArtinian_of_injective T.f.hom hT.moduleCat_injective_f
    have := isNoetherian_of_surjective T.g.hom
      (LinearMap.range_eq_top.mpr hT.moduleCat_surjective_g)
    have := isArtinian_of_surjective (T.X₂ : Type v) T.g.hom hT.moduleCat_surjective_g
    rw [jordanHolderMultiplicity_eq_add_of_exact T.f.hom T.g.hom hT.moduleCat_injective_f
      hT.moduleCat_surjective_g ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        hT.exact), ih l₁ h₁.symm, ← jordanHolderMultiplicity_eq_of_linearEquiv e.toLinearEquiv]
    simp

/-- The multiplicity of `S` in a module with a finite flag is the sum of its
multiplicities in the objects of the family, weighted by the flag multiplicities. -/
theorem hasFiniteFlag.jordanHolderMultiplicity_eq_sum
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) :
    jordanHolderMultiplicity R X S =
      hX.multiplicities.sum fun j c ↦ c * jordanHolderMultiplicity R (Θ j) S := by
  classical
  obtain ⟨_, _, l, hl, hm⟩ := hX.exists_labeling_multiplicities
  rw [hl.jordanHolderMultiplicity_eq_sum S, hm, ← Finsupp.sum_finsetSum_index (by simp)
    (fun _ _ _ ↦ add_mul _ _ _)]
  simp

end TauCeti.ExactStructure
