/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence

/-!
# Reduction modulo a scalar in Hochschild cohomology of comodules

Let `H` be a flat bialgebra over a commutative ring `R`, let `r` be a scalar, and let `0 → M → M →
N → 0` be a short exact sequence of right `H`-comodules whose first map is the multiplication by
`r`. So `r` is regular on `M`, and `N` is the reduction of `M` modulo `r`. The long exact sequence
in Hochschild cohomology then compares the cohomology of `M` with the cohomology of `N`.

This file proves, in each degree `n`, that the map `Hⁿ(H, M) → Hⁿ(H, N)` is surjective if and only
if `r` is injective on `Hⁿ⁺¹(H, M)`, and that this map is zero if and only if `r` is surjective on
`Hⁿ(H, M)`. In degree zero the first statement says when each invariant of `N` lifts to an invariant
of `M`. So the vanishing of the cohomology of `N` in one degree makes `r` surjective on the
cohomology of `M` in this degree, and injective in the next degree. The cohomology of `M` vanishes
in the next degree if it is also `r`-power torsion, for example if it vanishes after inversion of
`r`.

When `H` is the coordinate algebra of a reductive group over `ℤ_ℓ` and `r = ℓ`, these statements
pass from the rational cohomology over the residue field to the rational cohomology over `ℤ_ℓ`.

## Main results

* `TauCeti.Comodule.Cohomology.cohomologyFunctor_map_hom_apply_of_smul`: the multiplication by a
  scalar on a comodule acts on the cohomology as the multiplication by this scalar.
* `TauCeti.Comodule.Cohomology.cohomologyFunctor_map_surjective_iff_smul_injective`,
  `TauCeti.Comodule.Cohomology.smul_surjective_iff_cohomologyFunctor_map_eq_zero`: the action of `r`
  on the cohomology of `M`, and the reduction map on the cohomology.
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
  have h : f = r • 𝟙 M := by
    ext m
    exact (hf m).trans (ComoduleCat.smul_apply (r := r) (f := 𝟙 M) (m := m)).symm
  rw [h, Functor.map_smul, CategoryTheory.Functor.map_id, ModuleCat.hom_smul, ModuleCat.hom_id]
  -- The value of the functor at `M` is `cohomology R H M n` (`cohomologyFunctor_obj`).
  exact LinearMap.smul_apply r (LinearMap.id (M := (cohomologyFunctor R H n).obj M)) c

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

/-- **Lifting of cohomology classes.** Each class in the `n`-th cohomology of the reduction of `M`
modulo `r` lifts to a class of `M` if and only if `r` is injective on the next cohomology of `M`. -/
theorem cohomologyFunctor_map_surjective_iff_smul_injective {n : ℕ} :
    Function.Surjective ((cohomologyFunctor R H n).map g).hom ↔
      Function.Injective fun c : cohomology R H M (n + 1) ↦ r • c := by
  have hlift (z : cohomology R H N n) :
      (δ hX n (n + 1) rfl).hom z = 0 ↔ ∃ b, ((cohomologyFunctor R H n).map g).hom b = z :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (mapShortComplex₃_exact hX rfl) z
  refine .trans ?_ (injective_iff_map_eq_zero (DistribSMul.toAddMonoidHom _ r)).symm
  refine ⟨fun h c hc ↦ ?_, fun h z ↦
    (hlift z).1 (h _ ((smul_eq_zero_iff_mem_range_δ hX hf _).2 ⟨z, rfl⟩))⟩
  obtain ⟨z, rfl⟩ := (smul_eq_zero_iff_mem_range_δ hX hf c).1 hc
  exact (hlift z).2 (h z)

/-- If the `n`-th cohomology of the reduction of `M` modulo `r` is zero, then `r` is injective on
the next cohomology of `M`. -/
theorem smul_injective_cohomology_succ {n : ℕ} (h : IsZero (cohomology R H N n)) :
    Function.Injective fun c : cohomology R H M (n + 1) ↦ r • c :=
  have := ModuleCat.isZero_iff_subsingleton.1 h
  (cohomologyFunctor_map_surjective_iff_smul_injective hX hf).1
    (Function.surjective_to_subsingleton (β := cohomology R H N n) _)

/-- The scalar `r` is surjective on the `n`-th cohomology of `M` if and only if the map to the
`n`-th cohomology of the reduction of `M` modulo `r` is zero. -/
theorem smul_surjective_iff_cohomologyFunctor_map_eq_zero {n : ℕ} :
    (Function.Surjective fun c : cohomology R H M n ↦ r • c) ↔
      (cohomologyFunctor R H n).map g = 0 := by
  have hlift (c : cohomology R H M n) :
      ((cohomologyFunctor R H n).map g).hom c = 0 ↔
        ∃ b, ((cohomologyFunctor R H n).map f).hom b = c :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (mapShortComplex₂_exact hX n) c
  refine ⟨fun h ↦ ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_), fun h c ↦ ?_⟩
  · obtain ⟨b, hb⟩ := h c
    exact (hlift c).2 ⟨b, (cohomologyFunctor_map_hom_apply_of_smul hf n b).trans hb⟩
  · obtain ⟨b, hb⟩ := (hlift c).1 (by rw [h]; exact LinearMap.zero_apply c)
    exact ⟨b, (cohomologyFunctor_map_hom_apply_of_smul hf n b).symm.trans hb⟩

/-- If the `n`-th cohomology of the reduction of `M` modulo `r` is zero, then `r` is surjective on
the `n`-th cohomology of `M`. -/
theorem smul_surjective_cohomology {n : ℕ} (h : IsZero (cohomology R H N n)) :
    Function.Surjective fun c : cohomology R H M n ↦ r • c :=
  (smul_surjective_iff_cohomologyFunctor_map_eq_zero hX hf).2 (h.eq_of_tgt _ _)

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
  rw [← cohomologyFunctor_map_surjective_iff_smul_injective (n := 0) hX hf]
  have hnat (b : cohomology R H M 0) :
      (cohomologyZeroIso R H N).hom.hom (((cohomologyFunctor R H 0).map g).hom b) =
        Hom.fixedMap g ((cohomologyZeroIso R H M).hom.hom b) :=
    congr(ModuleCat.Hom.hom $(homologyMap_comp_cohomologyZeroIso_hom g) b)
  have h : (cohomologyZeroIso R H N).toLinearEquiv ∘ ((cohomologyFunctor R H 0).map g).hom =
      Hom.fixedMap g ∘ (cohomologyZeroIso R H M).toLinearEquiv := funext hnat
  rw [← (cohomologyZeroIso R H M).toLinearEquiv.surjective.of_comp_iff, ← h]
  exact (cohomologyZeroIso R H N).toLinearEquiv.toEquiv.comp_surjective _

end Reduction

end TauCeti.Comodule.Cohomology
