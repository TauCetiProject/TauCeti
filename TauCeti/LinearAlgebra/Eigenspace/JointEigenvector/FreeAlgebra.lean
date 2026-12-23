/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Separating a system of eigenvalues by an element of the free algebra

Let `f i` (`i : ι`) be pairwise commuting endomorphisms of a finite-dimensional vector space `W`
over a field `K`, and let `η : ι → K`. If `W` has no nonzero joint eigenvector with eigenvalues
`η i`, then some element `c` of the free algebra `K⟨ι⟩` takes the value `1` at `η` and acts as
`0` on `W` through the `f i` (`TauCeti.exists_lift_eq_one_and_lift_eq_zero`). In other words, the
ideal of relations among the `f i` is not contained in the maximal ideal of `η`.

The proof lets the pairs `(η i, f i)` act by left multiplication on the image `S` of the free
algebra in `K × Module.End K W`. The first projection is a nonzero `η`-eigenform on `S`, so
`TauCeti.exists_mem_ne_zero_forall_apply_eq_smul_of_linearMap` gives a joint `η`-eigenvector
`(z, x) ∈ S`. Every value of `x` is a joint `η`-eigenvector in `W`, so `x = 0`, hence `z ≠ 0` and
`(1, 0) ∈ S`.

## Main results

* `FreeAlgebra.commute_lift_apply`: the values of `FreeAlgebra.lift` at a pairwise commuting
  family commute.
* `TauCeti.exists_lift_eq_one_and_lift_eq_zero`: the separating element of the free algebra.

## Attribution

Adapts `New.Variety.exists_words_comb_eq_zero` in `src/Lib/General/LinearAlgebra/Eigenvalues.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), which states the
result for finitely supported combinations of words; here the combinations are elements of the free
algebra.
-/

public section

namespace FreeAlgebra

/-- The values of `FreeAlgebra.lift R f` commute when the `f i` commute pairwise. -/
theorem commute_lift_apply {R ι A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {f : ι → A} (hf : ∀ i j, Commute (f i) (f j)) (a b : FreeAlgebra R ι) :
    Commute (lift R f a) (lift R f b) := by
  have hmem (c : FreeAlgebra R ι) : lift R f c ∈ Algebra.adjoin R (Set.range f) := by
    rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
    exact ⟨c, rfl⟩
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hmem b) ?_
  rintro _ ⟨j, rfl⟩
  exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hmem a)
    (by rintro _ ⟨i, rfl⟩; exact hf j i)).symm

end FreeAlgebra

namespace TauCeti

variable {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Let `f i` be pairwise commuting endomorphisms of a finite-dimensional vector space `W` with no
nonzero joint eigenvector of eigenvalues `η i`. Then some `c` in the free algebra on `ι` takes the
value `1` at `η` and acts as `0` through the `f i`. -/
theorem exists_lift_eq_one_and_lift_eq_zero [Module.Finite K W] {f : ι → Module.End K W}
    (hf : ∀ i j, Commute (f i) (f j)) {η : ι → K}
    (hη : ∀ x : W, (∀ i, f i x = η i • x) → x = 0) :
    ∃ c : FreeAlgebra K ι, FreeAlgebra.lift K η c = 1 ∧ FreeAlgebra.lift K f c = 0 := by
  -- The image `S` of the free algebra in `K × End K W`, on which the pairs `(η i, f i)` act by
  -- left multiplication; the first projection is an `η`-eigenform on `S`.
  let ψ := (FreeAlgebra.lift K η).prod (FreeAlgebra.lift K f)
  let S : Submodule K (K × Module.End K W) := LinearMap.range ψ.toLinearMap
  have hS (i : ι) : ∀ y ∈ S, LinearMap.mulLeft K (η i, f i) y ∈ S := by
    rintro _ ⟨c, rfl⟩
    exact ⟨FreeAlgebra.ι K i * c, by simp [ψ]⟩
  have hcomm (i i' : ι) : ∀ y ∈ S, LinearMap.mulLeft K (η i, f i)
      (LinearMap.mulLeft K (η i', f i') y) =
        LinearMap.mulLeft K (η i', f i') (LinearMap.mulLeft K (η i, f i) y) := fun y _ ↦
    (show Commute (η i, f i) (η i', f i') from Prod.ext (mul_comm _ _) (hf i i').eq).left_comm y
  obtain ⟨⟨z, x⟩, hy, hne, heig⟩ := exists_mem_ne_zero_forall_apply_eq_smul_of_linearMap hS hcomm
    (η := η) (L := LinearMap.fst K K (Module.End K W)) ⟨ψ 1, ⟨1, rfl⟩, by simp [ψ]⟩
    (fun i y _ ↦ by simp)
  -- Every value of `x` is a joint `η`-eigenvector, so `x = 0`; then `z ≠ 0` and `(1, 0) ∈ S`.
  obtain rfl : x = 0 := LinearMap.ext fun v ↦ hη _ fun i ↦ by
    simpa using LinearMap.congr_fun (congrArg Prod.snd (heig i)) v
  have hz : z ≠ 0 := by
    rintro rfl
    exact hne rfl
  obtain ⟨c, hc⟩ : ((1 : K), (0 : Module.End K W)) ∈ S := by
    simpa [hz] using S.smul_mem z⁻¹ hy
  exact ⟨c, congrArg Prod.fst hc, congrArg Prod.snd hc⟩

end TauCeti
