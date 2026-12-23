/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Lie.Presentation.Serre.Lowering

/-!
# The Cartan subalgebra embeds in the Kac–Moody algebra

Let `A` be a generalized Cartan matrix: `Aᵢᵢ = 2`, `Aᵢⱼ ≤ 0` for `i ≠ j`, and `Aᵢⱼ = 0` exactly when
`Aⱼᵢ = 0`. For every realization `R` of `A` over a field `K`, the map
`TauCeti.KacMoody.cartanElement R : H → 𝔤` into the Lie algebra presented by the Chevalley and
Serre relations is injective (`TauCeti.KacMoody.cartanElement_injective`). Neither
symmetrizability, nor characteristic zero, nor the independence of the simple roots and coroots
is used.

The proof constructs, for each functional `μ` on `H`, a representation of the presented algebra
in which `h ∈ H` acts on a nonzero vector by `μ(h)`; letting `μ` vary detects every nonzero
`h`. Following Kac's proof of his Theorem 1.2, the representation is built on the free algebra on
the nodes, or rather on its quotient by the lowering Serre relations. The lowering generators act by
left multiplication and `1` is the vector of weight `μ`. The operators are those of
`TauCeti.exists_isSerreSystem_mulLeft`, with the raising and the lowering generators exchanged.
The relations lie in the augmentation ideal, so `1` is not zero.

## Main results

* `TauCeti.KacMoody.cartanElement_injective`: Cartan injectivity of the Kac–Moody algebra of a
  realization of a generalized Cartan matrix.
* `TauCeti.KacMoody.exists_highestWeightVector`: for every functional `μ` on `H`, the class of `1`
  in this representation is a nonzero vector of weight `μ` killed by every `eᵢ`. This is what
  makes the Verma modules of `TauCeti.Algebra.Lie.KacMoody.Verma` nonzero.
* `TauCeti.KacMoody.cartanElement_coroot_ne_zero`, `TauCeti.KacMoody.positiveGenerator_ne_zero`
  and `TauCeti.KacMoody.negativeGenerator_ne_zero`: the simple coroots `hᵢ` and the generators
  `eᵢ`, `fᵢ` are nonzero in the Kac–Moody algebra.
* `TauCeti.KacMoody.lie_ad_pow_lie_eq_zero`: for a generalized Cartan matrix, the lowering
  generators kill the raising Serre elements in any Lie algebra where the Chevalley relations
  hold (Kac, §3.3).

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, Theorem 1.2 (the representation
  of the auxiliary algebra on the tensor algebra) and §3.3 (the Serre elements are killed by the
  opposite generators).
-/

public section

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

namespace KacMoody

universe u v

variable {I : Type u} {K : Type v} {H : Type*} [Field K] [AddCommGroup H] [Module K H]
  {A : Matrix I I ℤ} {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}

/-! ## Lowering kills the raising Serre elements -/

section SerreElement

variable {L : Type*} [LieRing L] [LieAlgebra K L] {φ : H →ₗ[K] L} {E F : I → L}

/-- For a generalized Cartan matrix, every `F k` commutes with each raising Serre element
`(ad (E i)) ^ (-Aᵢⱼ) ⁅E i, E j⁆`, as soon as `φ`, `E` and `F` satisfy the Chevalley relations
(Kac, §3.3). Neither the Serre relations nor the weights of the `F k` are used. -/
theorem lie_ad_pow_lie_eq_zero (hdiag : ∀ i, A i i = 2)
    (hneg : ∀ i j, i ≠ j → A i j ≤ 0) (hzero : ∀ i j, A i j = 0 → A j i = 0)
    (hφE : ∀ x j, ⁅φ x, E j⁆ = R.root j x • E j)
    (hself : ∀ i, ⁅E i, F i⁆ = φ (R.coroot i)) (hne : ∀ i j, i ≠ j → ⁅E i, F j⁆ = 0)
    (i j k : I) : ⁅F k, (ad K L (E i) ^ (-A i j).toNat) ⁅E i, E j⁆⁆ = 0 := by
  rw [← ad_pow_succ_apply]
  refine lie_ad_pow_succ_eq_zero (R := K) hdiag hneg hzero (U := F) (V := E)
    (H := fun i => -φ (R.coroot i)) (fun i => by rw [← lie_skew, hself])
    (fun i j h => by rw [← lie_skew, hne j i h.symm, neg_zero]) (fun i j => ?_) k i j
  rw [neg_lie, hφE, neg_smul, ← Int.cast_smul_eq_zsmul K]
  simp

end SerreElement

/-! ## Modules with a highest weight vector -/

/-- **A highest-weight vector of every weight.** For a generalized Cartan matrix and every
functional `μ` on `H`, the Kac–Moody algebra has a module with a nonzero vector on which each
`h ∈ H` acts by `μ(h)` and which every raising generator `eᵢ` kills. -/
theorem exists_highestWeightVector (hdiag : ∀ i, A i i = 2) (hneg : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 → A j i = 0) (μ : Module.Dual K H) :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V)
      (_ : LieRingModule (PresentedLieAlgebra R) V) (_ : LieModule K (PresentedLieAlgebra R) V)
      (w : V), w ≠ 0 ∧ (∀ x, ⁅cartanElement R x, w⁆ = μ x • w) ∧
        ∀ i, ⁅positiveGenerator R i, w⁆ = 0 := by
  let s : Set (FreeAlgebra K I) := {x | ∃ i j,
    (ad K _ (FreeAlgebra.ι K i) ^ ((-A i j).toNat + 1)) (FreeAlgebra.ι K j) = x}
  let J : Ideal (FreeAlgebra K I) := (TwoSidedIdeal.span s).asIdeal
  let π : FreeAlgebra K I →ₐ[K] FreeAlgebra K I ⧸ J := Ideal.Quotient.mkₐ K J
  have hker (x : FreeAlgebra K I) : π x = 0 ↔ x ∈ TwoSidedIdeal.span s := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  -- The left multiplications are the lowering operators, so the weights and coroots change sign.
  obtain ⟨φ, E, hS, hφφ, hφF, hφE, hφ1, hE1⟩ := exists_isSerreSystem_mulLeft (σ := .id K)
    (fun i => -R.root i) μ (fun i => -R.coroot i) hdiag (fun i j => by simp) hneg hzero
    (Ideal.Quotient.mkₐ_surjective K J) hker
    (fun x ⟨i, j, hx⟩ => ⟨i, j, 1, by rw [one_smul, hx]⟩)
    (fun i j _ => by
      rw [← AlgHom.toLieHom_apply, ← AlgHom.toLieHom_apply, ← LieHom.map_ad_pow]
      exact (hker _).2 (TwoSidedIdeal.subset_span ⟨i, j, rfl⟩))
  have hrel : SatisfiesRelations R φ E
      fun i => LinearMap.mulLeft K (π (FreeAlgebra.ι K i)) :=
    { lie_cartan_cartan := hφφ
      lie_cartan_positive := fun x j => by simpa using hφE x j
      lie_cartan_negative := fun x j => by
        rw [← neg_smul]
        exact hφF x j
      lie_positive_negative_self := fun i => by
        rw [← lie_skew, hS.lie_E_F_self, map_neg, neg_neg]
      lie_positive_negative_of_ne := fun i j h => by
        rw [← lie_skew, hS.lie_E_F_of_ne j i h.symm, neg_zero]
      serre_positive := hS.ad_pow_lie_F_F
      serre_negative := hS.ad_pow_lie_E_E }
  -- The relations lie in the augmentation ideal, so `1` is not zero in the quotient.
  have h1 : (1 : FreeAlgebra K I ⧸ J) ≠ 0 := by
    let ε : FreeAlgebra K I →ₐ[K] K := FreeAlgebra.lift K fun _ => 0
    have hle : TwoSidedIdeal.span s ≤ TwoSidedIdeal.ker ε := by
      refine TwoSidedIdeal.span_le.2 ?_
      rintro _ ⟨i, j, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, pow_succ', mul_apply_eq_comp, ad_apply,
        map_lie_eq_zero]
    intro h
    have := (TwoSidedIdeal.mem_ker _).1 (hle ((hker 1).1 ((map_one π).trans h)))
    simp at this
  let _ : LieRingModule (PresentedLieAlgebra R) (FreeAlgebra K I ⧸ J) :=
    LieRingModule.compLieHom _ (lift hrel)
  have : LieModule K (PresentedLieAlgebra R) (FreeAlgebra K I ⧸ J) :=
    LieModule.compLieHom _ (lift hrel)
  refine ⟨FreeAlgebra K I ⧸ J, inferInstance, inferInstance, inferInstance, inferInstance, 1, h1,
    fun x => ?_, fun i => ?_⟩
  · rw [LieRingModule.compLieHom_apply, lift_cartanElement, Module.End.lie_apply, hφ1]
  · rw [LieRingModule.compLieHom_apply, lift_positiveGenerator, Module.End.lie_apply, hE1]

/-- **Cartan injectivity.** For a generalized Cartan matrix `A`, that is `Aᵢᵢ = 2`, `Aᵢⱼ ≤ 0`
for `i ≠ j` and `Aᵢⱼ = 0 → Aⱼᵢ = 0`, the map from a realization `H` of `A` into the Lie algebra
presented by the Chevalley and Serre relations is injective. -/
theorem cartanElement_injective (hdiag : ∀ i, A i i = 2) (hneg : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 → A j i = 0) : Function.Injective (cartanElement R) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx =>
    (Module.forall_dual_apply_eq_zero_iff K x).mp fun μ => ?_
  obtain ⟨V, _, _, _, _, w, hw, hcartan, -⟩ :=
    exists_highestWeightVector (R := R) hdiag hneg hzero μ
  have h := hcartan x
  rw [hx, zero_lie] at h
  exact (smul_eq_zero.mp h.symm).resolve_right hw

section GeneratorsNeZero

variable (hdiag : ∀ i, A i i = 2) (hneg : ∀ i j, i ≠ j → A i j ≤ 0)
  (hzero : ∀ i j, A i j = 0 → A j i = 0)
include hdiag hneg hzero

/-- For a generalized Cartan matrix, the simple coroot `hᵢ` is nonzero in the Kac–Moody
algebra. -/
theorem cartanElement_coroot_ne_zero (i : I) : cartanElement R (R.coroot i) ≠ 0 :=
  (map_ne_zero_iff _ (cartanElement_injective hdiag hneg hzero)).2
    (R.coroot_linearIndependent.ne_zero i)

/-- For a generalized Cartan matrix, the raising generator `eᵢ` is nonzero in the Kac–Moody
algebra. -/
theorem positiveGenerator_ne_zero (i : I) : positiveGenerator R i ≠ 0 := fun h =>
  cartanElement_coroot_ne_zero (R := R) hdiag hneg hzero i <| by
    rw [← lie_positiveGenerator_negativeGenerator_self, h, zero_lie]

/-- For a generalized Cartan matrix, the lowering generator `fᵢ` is nonzero in the Kac–Moody
algebra. -/
theorem negativeGenerator_ne_zero (i : I) : negativeGenerator R i ≠ 0 := fun h =>
  cartanElement_coroot_ne_zero (R := R) hdiag hneg hzero i <| by
    rw [← lie_positiveGenerator_negativeGenerator_self, h, lie_zero]

end GeneratorsNeZero

end KacMoody

end TauCeti
