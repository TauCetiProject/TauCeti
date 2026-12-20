/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence

import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-!
# Reduction modulo a scalar in Hochschild cohomology of comodules

Let `H` be a flat bialgebra over a commutative ring `R`, let `r` be a scalar, and let `0 → M → M →
N → 0` be a short exact sequence of right `H`-comodules whose first map is the multiplication by
`r`. So `r` is regular on `M`, and `N` is the reduction of `M` modulo `r`. The long exact sequence
in Hochschild cohomology then compares the cohomology of `M` with the cohomology of `N`.

This file proves that each invariant of `N` lifts to an invariant of `M` if and only if `r` is
injective on `H¹(H, M)`. It also proves that the vanishing of the cohomology of `N` in one degree
makes `r` surjective on the cohomology of `M` in this degree, and injective in the next degree. So
the cohomology of `M` vanishes in the next degree if it is also `r`-power torsion, for example if it
vanishes after inversion of `r`.

When `H` is the coordinate algebra of a reductive group over `ℤ_ℓ` and `r = ℓ`, these statements
pass from the rational cohomology over the residue field to the rational cohomology over `ℤ_ℓ`.

## Main results

* `TauCeti.Comodule.Cohomology.cohomologyFunctor_map_hom_apply_of_smul`: the multiplication by a
  scalar on a comodule acts on the cohomology as the multiplication by this scalar.
* `TauCeti.Comodule.Cohomology.fixedMap_surjective_iff_smul_injective_cohomology_one`: the lifting
  of invariants.
* `TauCeti.Comodule.Cohomology.smul_surjective_cohomology`,
  `TauCeti.Comodule.Cohomology.smul_injective_cohomology_succ`: the action of `r` on the cohomology.
* `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_of_pow_smul_eq_zero`: vanishing of the
  cohomology of `M`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1 and Theorem VIII.5.2](https://arxiv.org/abs/2102.13459)
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §4.18.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace TauCeti.Comodule.Cohomology

universe u v w

variable {R : Type u} [CommRing R] {H : Type v} [Semiring H] [Bialgebra R H]
  {M : ComoduleCat.{u, v, max v w} R H} {r : R}

/-- If a comodule morphism is the multiplication by a scalar, then it acts on the Hochschild
cohomology as the multiplication by this scalar. -/
theorem cohomologyFunctor_map_hom_apply_of_smul {f : M ⟶ M} (hf : ∀ m : M, f m = r • m) (n : ℕ)
    (c : cohomology R H M n) : ((cohomologyFunctor R H n).map f).hom c = r • c := by
  have hc (k : ℕ) : cochainsMap f k = r • LinearMap.id := by
    induction k with
    | zero => exact (cochainsMap_zero f).trans (LinearMap.ext hf)
    | succ k ih => rw [cochainsMap_succ, ih, LinearMap.rTensor_smul, LinearMap.rTensor_id]
  have h : (cochainComplexFunctor R H).map f = r • 𝟙 ((cochainComplexFunctor R H).obj M) := by
    ext k : 1
    refine ModuleCat.hom_ext ?_
    rw [hom_cochainComplexFunctor_map_f, hc]
    rfl
  have hs : (HomologicalComplex.shortComplexFunctor (ModuleCat.{max v w} R) (.up ℕ) n).map
      (r • 𝟙 ((cochainComplexFunctor R H).obj M)) =
        r • 𝟙 (((cochainComplexFunctor R H).obj M).sc n) := by
    ext : 1 <;> rfl
  change (HomologicalComplex.homologyMap ((cochainComplexFunctor R H).map f) n).hom c = r • c
  rw [h, HomologicalComplex.homologyMap, hs, ShortComplex.homologyMap_smul,
    ShortComplex.homologyMap_id]
  rfl

section Reduction

variable [Module.Flat R H] {N : ComoduleCat.{u, v, max v w} R H} {f : M ⟶ M} {g : M ⟶ N}
  {w : f ≫ g = 0} (hX : (ShortComplex.mk f g w).ShortExact) (hf : ∀ m : M, f m = r • m)

include hX hf

/-- A cohomology class of `M` is killed by `r` if and only if it comes from a class of the reduction
of `M` modulo `r` under the connecting map. -/
theorem smul_eq_zero_iff_mem_range_δ {n : ℕ} (c : cohomology R H M (n + 1)) :
    r • c = 0 ↔ c ∈ Set.range (δ hX n (n + 1) rfl).hom := by
  rw [← cohomologyFunctor_map_hom_apply_of_smul hf]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (mapShortComplex₁_exact hX rfl) c

/-- If the `n`-th cohomology of the reduction of `M` modulo `r` is zero, then `r` is injective on
the next cohomology of `M`. -/
theorem smul_injective_cohomology_succ {n : ℕ} (h : IsZero (cohomology R H N n)) :
    Function.Injective fun c : cohomology R H M (n + 1) ↦ r • c := by
  have : Subsingleton (cohomology R H N n) := ModuleCat.isZero_iff_subsingleton.1 h
  refine (injective_iff_map_eq_zero (DistribSMul.toAddMonoidHom _ r)).2 fun c hc ↦ ?_
  obtain ⟨z, rfl⟩ := (smul_eq_zero_iff_mem_range_δ hX hf c).1 hc
  exact (congrArg _ (Subsingleton.elim z 0)).trans (map_zero _)

/-- If the `n`-th cohomology of the reduction of `M` modulo `r` is zero, then `r` is surjective on
the `n`-th cohomology of `M`. -/
theorem smul_surjective_cohomology {n : ℕ} (h : IsZero (cohomology R H N n)) :
    Function.Surjective fun c : cohomology R H M n ↦ r • c := by
  have : Subsingleton (cohomology R H N n) := ModuleCat.isZero_iff_subsingleton.1 h
  intro c
  obtain ⟨b, hb⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (mapShortComplex₂_exact hX n) c).1 (Subsingleton.elim (α := cohomology R H N n) _ _)
  exact ⟨b, (cohomologyFunctor_map_hom_apply_of_smul hf n b).symm.trans hb⟩

/-- **Vanishing from the reduction.** If the `n`-th cohomology of the reduction of `M` modulo `r` is
zero and each class in the next cohomology of `M` is killed by a power of `r`, then the next
cohomology of `M` is zero. -/
theorem isZero_cohomology_succ_of_pow_smul_eq_zero {n : ℕ} (h : IsZero (cohomology R H N n))
    (ht : ∀ c : cohomology R H M (n + 1), ∃ k : ℕ, r ^ k • c = 0) :
    IsZero (cohomology R H M (n + 1)) := by
  refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun c ↦ ?_)
  obtain ⟨k, hk⟩ := ht c
  exact (IsSMulRegular.pow k (smul_injective_cohomology_succ hX hf h)) (hk.trans (smul_zero _).symm)

/-- **Lifting of invariants.** Each invariant of the reduction of `M` modulo `r` lifts to an
invariant of `M` if and only if `r` is injective on the first cohomology of `M`. -/
theorem fixedMap_surjective_iff_smul_injective_cohomology_one :
    Function.Surjective (Hom.fixedMap g) ↔
      Function.Injective fun c : cohomology R H M 1 ↦ r • c := by
  have hlift : Function.Surjective (Hom.fixedMap g) ↔
      ∀ z : fixedSubcomodule R H N,
        (δ hX 0 1 rfl).hom ((cohomologyZeroIso R H N).inv.hom z) = 0 :=
    forall_congr' fun z ↦ (δ_zero_eq_zero_iff hX z).symm
  refine hlift.trans (.trans ?_ (injective_iff_map_eq_zero (DistribSMul.toAddMonoidHom _ r)).symm)
  refine ⟨fun h c hc ↦ ?_, fun h z ↦ h _ ((smul_eq_zero_iff_mem_range_δ hX hf _).2 ⟨_, rfl⟩)⟩
  obtain ⟨b, rfl⟩ := (smul_eq_zero_iff_mem_range_δ hX hf c).1 hc
  have hb := h ((cohomologyZeroIso R H N).hom.hom b)
  rwa [Iso.hom_inv_id_apply] at hb

end Reduction

end TauCeti.Comodule.Cohomology
