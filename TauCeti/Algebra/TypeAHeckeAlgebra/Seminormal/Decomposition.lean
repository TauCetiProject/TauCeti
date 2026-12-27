/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.PathIdeal
public import Mathlib.Algebra.DirectSum.Module
import TauCeti.RingTheory.Idempotents.Module

/-!
# Multiplicity-free modules of a split type-A Hecke algebra

Let `K` be a field and `q : Kˣ` with the additive contents `[d]_Q`, `0 < d ≤ n`, nonzero at
`Q = q ^ 2`, so that `H_n(q)` splits as a product of matrix algebras over the partitions of `n`
(`TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv`), with central Young idempotents `z_μ`
(`TauCeti.TypeAHeckeAlgebra.seminormalCentralIdempotent`) and simple seminormal blocks `S^μ`
(`TauCeti.TypeAHeckeAlgebra.seminormalBlockRep`) of dimension `f^μ`, the number of standard
tableaux of shape `μ`.

This file reads off the decomposition of a finite-dimensional representation `V` of `H_n(q)` from
the dimensions of the images of the central idempotents. If `z_μ` does not act on `V` by zero, then
`S^μ` embeds in `V`. Consequently, if the image of `z_μ` on `V` has dimension `f^μ` for the
partitions `μ` satisfying a predicate `p` and is zero otherwise, then `V` is isomorphic, as a
representation of `H_n(q)`, to the product of the blocks `S^μ` over these `μ`, each occurring
once.

This is how the parabolic Pieri rule passes from the dimensions of the Young summands of a shuffle
module to an isomorphism of representations.

## Main results

All in the namespace `TauCeti.TypeAHeckeAlgebra`:

* `isInternal_range_rep_seminormalCentralIdempotent`: the Young ranges form an internal direct sum
  in any representation, with zero summands optionally omitted.
* `exists_injective_comp_seminormalBlockRep_eq_comp`: a block `S^μ`
  whose central idempotent acts nontrivially embeds equivariantly.
* `range_seminormalCentralIdempotent_eq_range_of_comp_seminormalBlockRep_eq_comp`:
  a Young summand of dimension `f^μ` is the image of any equivariant copy of `S^μ`.
* `exists_linearEquiv_pi_seminormalBlockRep`: a representation whose
  Young summands have dimensions `f^μ` on a set of shapes and `0` otherwise is equivariantly
  isomorphic to the product of the corresponding blocks.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383,
  Section 2.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}
  (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
  {V : Type*} [AddCommGroup V] [Module K V]
  (ρ : TypeAHeckeAlgebra K q n →ₐ[K] Module.End K V)

open scoped Classical in
/-- The central Young projectors on any representation sum to the identity. One may
omit the projectors that act by zero. -/
theorem sum_rep_seminormalCentralIdempotent (p : n.Partition → Prop)
    (hp : ∀ μ, ¬ p μ → ρ (seminormalCentralIdempotent hn μ) = 0) (v : V) :
    ∑ μ : {μ // p μ}, ρ (seminormalCentralIdempotent hn μ.val) v = v := by
  classical
  calc
    _ = ∑ μ : n.Partition, ρ (seminormalCentralIdempotent hn μ) v := by
      symm
      refine Finset.sum_congr_set {μ | p μ} _ _ (fun _ _ => rfl) ?_
      intro μ hμ
      rw [hp μ hμ, LinearMap.zero_apply]
    _ = v := by
      rw [← LinearMap.sum_apply, ← map_sum, sum_seminormalCentralIdempotent, map_one,
        one_apply_eq_self]

/-- The ranges of the central Young projectors form an internal direct sum, even after
omitting projectors that act by zero. -/
theorem isInternal_range_rep_seminormalCentralIdempotent (p : n.Partition → Prop)
    (hp : ∀ μ, ¬ p μ → ρ (seminormalCentralIdempotent hn μ) = 0) :
    DirectSum.IsInternal (fun μ : {μ // p μ} =>
      LinearMap.range (ρ (seminormalCentralIdempotent hn μ.val))) := by
  classical
  apply TauCeti.isInternal_range_of_sum_eq Finset.univ
  · intro μ ν hμν v
    have hval : μ.val ≠ ν.val := Subtype.val_injective.ne hμν
    simp [← mul_apply_eq_comp, ← map_mul, seminormalCentralIdempotent_mul, hval]
  · intro v
    simpa using sum_rep_seminormalCentralIdempotent hn ρ p hp v

/-- **Embedding a block.** If the central Young idempotent `z_μ` does not act by zero in a
representation `ρ` of the split Hecke algebra, then the seminormal block `S^μ` embeds in it by an
injective linear map intertwining the two actions. -/
theorem exists_injective_comp_seminormalBlockRep_eq_comp (μ : n.Partition)
    (hμ : ρ (seminormalCentralIdempotent hn μ) ≠ 0) :
    ∃ ι : (StandardYoungTableau (YoungDiagram.ofPartition μ) → K) →ₗ[K] V,
      Function.Injective ι ∧ ∀ a, ι ∘ₗ seminormalBlockRep hn μ a = ρ a ∘ₗ ι := by
  classical
  -- Some path idempotent of shape `μ` acts nontrivially, since they sum to `z_μ`.
  rw [← sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent, map_sum] at hμ
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  set t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ) := ⟨μ, u⟩
  set e := seminormalPathIdempotent hn t
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hu
  rw [LinearMap.zero_apply] at hv
  -- The map `H e_t → V`, `x ↦ x • v`, is a nonzero map out of a simple module.
  let := Module.compHom V ρ.toRingHom
  have := isSimpleModule_span_singleton_seminormalPathIdempotent hn t
  let ι₀ : Ideal.span {e} →ₗ[TypeAHeckeAlgebra K q n] V :=
    LinearMap.toSpanSingleton _ V v ∘ₗ (Ideal.span {e}).subtype
  have hι₀_apply (x : Ideal.span {e}) : ι₀ x = ρ x.val v := by
    rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, Submodule.coe_subtype]
    -- The action of `Module.compHom V ρ.toRingHom` is `x • v = ρ x v` by definition.
    rfl
  have hι₀ : Function.Injective ι₀ := LinearMap.injective_of_ne_zero fun h0 =>
    hv (by rw [← hι₀_apply ⟨e, Ideal.mem_span_singleton_self e⟩, h0, LinearMap.zero_apply])
  refine ⟨LinearMap.applyₗ v ∘ₗ ρ.toLinearMap ∘ₗ
      ((Ideal.span {e}).subtype.restrictScalars K) ∘ₗ
        (seminormalPathIdealEquiv hn t).symm.toLinearMap, fun f g hfg => ?_, fun a => ?_⟩
  · refine (seminormalPathIdealEquiv hn t).symm.injective (hι₀ ?_)
    simpa only [hι₀_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.coe_subtype, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
      LinearMap.applyₗ_apply_apply] using hfg
  · refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply]
    simp only [LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
      LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply]
    rw [seminormalPathIdealEquiv_symm_seminormalBlockRep hn t a f, map_mul, mul_apply_eq_comp]

section Intertwiner

variable {μ : n.Partition}
  {ι : (StandardYoungTableau (YoungDiagram.ofPartition μ) → K) →ₗ[K] V}
  (hι : ∀ a, ι ∘ₗ seminormalBlockRep hn μ a = ρ a ∘ₗ ι)

include hι

open Classical in
/-- On an equivariant copy of `S^μ`, the central Young idempotent `z_ν` acts as the identity if
`ν = μ` and as zero otherwise. -/
theorem seminormalCentralIdempotent_apply_of_comp_seminormalBlockRep_eq_comp (ν : n.Partition)
    (f : StandardYoungTableau (YoungDiagram.ofPartition μ) → K) :
    ρ (seminormalCentralIdempotent hn ν) (ι f) = if ν = μ then ι f else 0 := by
  rw [← LinearMap.comp_apply, ← hι, LinearMap.comp_apply,
    seminormalBlockRep_seminormalCentralIdempotent]
  split_ifs <;> simp

/-- If the image of `z_μ` has dimension `f^μ`, it is exactly the image of any injective
equivariant copy of `S^μ`. -/
theorem range_seminormalCentralIdempotent_eq_range_of_comp_seminormalBlockRep_eq_comp
    (hinj : Function.Injective ι)
    (hμ : Module.finrank K (LinearMap.range (ρ (seminormalCentralIdempotent hn μ))) =
      standardCount (YoungDiagram.ofPartition μ)) :
    LinearMap.range (ρ (seminormalCentralIdempotent hn μ)) = LinearMap.range ι := by
  have hle : LinearMap.range ι ≤ LinearMap.range (ρ (seminormalCentralIdempotent hn μ)) := by
    rintro _ ⟨f, rfl⟩
    exact ⟨ι f, by
      rw [seminormalCentralIdempotent_apply_of_comp_seminormalBlockRep_eq_comp hn ρ hι,
        ite_eq_left rfl]⟩
  have : FiniteDimensional K (LinearMap.range (ρ (seminormalCentralIdempotent hn μ))) :=
    Module.finite_of_finrank_pos (hμ ▸ standardCount_pos _)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [LinearMap.finrank_range_of_inj hinj, hμ, Module.finrank_fintype_fun_eq_card,
    standardCount_def]

end Intertwiner

/-- **Multiplicity-free decomposition.** Let `ρ` be a finite-dimensional representation of the
split Hecke algebra, and `p` a predicate on the partitions of `n`. If the image of every central
Young idempotent `z_μ` has dimension `f^μ` when `p μ` holds and is zero otherwise, then `ρ` is
isomorphic to the product of the seminormal blocks `S^μ` over the partitions with `p μ`: there is
a linear equivalence from this product to the carrier of `ρ` intertwining the two actions. -/
theorem exists_linearEquiv_pi_seminormalBlockRep [FiniteDimensional K V]
    (p : n.Partition → Prop) [DecidablePred p]
    (hp : ∀ μ, Module.finrank K (LinearMap.range (ρ (seminormalCentralIdempotent hn μ))) =
      if p μ then standardCount (YoungDiagram.ofPartition μ) else 0) :
    ∃ φ : (Π μ : {μ // p μ}, StandardYoungTableau (YoungDiagram.ofPartition μ.val) → K) ≃ₗ[K] V,
      ∀ a w, φ (fun μ => seminormalBlockRep hn μ.val a (w μ)) = ρ a (φ w) := by
  classical
  have hne (μ : {μ // p μ}) : ρ (seminormalCentralIdempotent hn μ.val) ≠ 0 := by
    intro h
    have := hp μ.val
    rw [h, LinearMap.range_zero, finrank_bot, ite_eq_left μ.property] at this
    exact standardCount_ne_zero _ this.symm
  choose ι hιinj hιρ using fun μ : {μ // p μ} =>
    exists_injective_comp_seminormalBlockRep_eq_comp hn ρ μ.val (hne μ)
  -- The sum of the chosen copies of the blocks.
  let ψ := LinearMap.lsum K _ K ι
  have hψ (w : Π μ : {μ // p μ}, StandardYoungTableau (YoungDiagram.ofPartition μ.val) → K) :
      ψ w = ∑ μ, ι μ (w μ) := by
    simp [ψ]
  have hz := fun μ => seminormalCentralIdempotent_apply_of_comp_seminormalBlockRep_eq_comp hn ρ
    (hιρ μ)
  -- Injectivity: `z_μ` picks out the `μ` component of a vanishing sum.
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    funext μ
    have h := congrArg (ρ (seminormalCentralIdempotent hn μ.val)) hw
    rw [hψ, map_sum, map_zero] at h
    simp_rw [hz] at h
    rw [Finset.sum_eq_single μ (fun ν _ hν => ite_eq_right fun h => hν (Subtype.ext h.symm))
      (by simp), ite_eq_left rfl] at h
    exact hιinj μ (h.trans (map_zero _).symm)
  -- Surjectivity: every vector is the sum of its Young components, each in some copy.
  have hsurj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro v _
    rw [← one_apply_eq_self (F := Module.End K V) v, ← map_one ρ,
      ← sum_seminormalCentralIdempotent hn, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun ν _ => ?_
    by_cases hν : p ν
    · obtain ⟨f, hf⟩ : ρ (seminormalCentralIdempotent hn ν) v ∈ LinearMap.range (ι ⟨ν, hν⟩) :=
        range_seminormalCentralIdempotent_eq_range_of_comp_seminormalBlockRep_eq_comp hn ρ
          (hιρ ⟨ν, hν⟩) (hιinj _) ((hp ν).trans (ite_eq_left hν)) ▸ LinearMap.mem_range_self _ v
      exact ⟨Pi.single ⟨ν, hν⟩ f, (LinearMap.lsum_piSingle K _ K ι _ f).trans hf⟩
    · have := hp ν
      rw [ite_eq_right hν, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at this
      simp [this]
  have hbij : Function.Bijective ψ := ⟨hinj, hsurj⟩
  refine ⟨LinearEquiv.ofBijective ψ hbij, fun a w => ?_⟩
  rw [LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply, hψ, hψ, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← LinearMap.comp_apply, hιρ, LinearMap.comp_apply]

end TauCeti.TypeAHeckeAlgebra
