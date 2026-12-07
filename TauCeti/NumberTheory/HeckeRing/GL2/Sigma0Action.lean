/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.NumberTheory.HeckeRing.GL2.Sigma0
import TauCeti.GroupTheory.Coset.RightCosetFamily
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimeCosets

/-!
# Vectors fixed by `Γ` under a right action of `Σ₀(N)`

Let the monoid `Σ₀(N)` (`HeckeRing.GL2.Sigma0 N`) act on the right on an `R`-module `M`, recorded
as a representation `A` of `Σ₀(N)ᵐᵒᵖ`, and write `m ∣ δ` for `A (op δ) m`. Let `m` be fixed by a
subgroup `Γ ≤ Γ₀(N)`, viewed in `Σ₀(N)`. Then `m ∣ δ` depends only on the right coset `Γ δ` in
`GL(2, ℚ)`, so for a double coset `Γ g Γ = ⊔ᵢ Γ δᵢ` with `δᵢ ∈ Σ₀(N)` the sum `∑ᵢ m ∣ δᵢ` does not
depend on the representatives, and it is again fixed by `Γ`: right multiplication by `γ ∈ Γ`
permutes the right cosets. At level `Γ₀(N)` and a prime `p`, the right cosets of
`Γ₀(N) diag(1, p) Γ₀(N)` are named by `!![1, b; 0, p]`, `b < p`, together with `!![p, 0; 0, 1]` when
`p ∤ N`, so the sums of the Hecke operators `T_p` and `U_q` preserve the vectors fixed by `Γ₀(N)`.
Likewise `ι γ = γ' ι` with `γ' = conjJ γ`, so the action of `ι` preserves the vectors fixed by a
subgroup stable under `Matrix.SpecialLinearGroup.conjJ`.

These are the coset arguments behind the Hecke operators on modular symbols; the slash on additive
maps on the degree-zero divisors and the slash on functions on the cusps are both instances.

## Main results

* `HeckeRing.GL2.Sigma0.apply_eq_of_rightCoset_eq`: on a vector fixed by `Γ`, the action of `δ`
  depends only on the right coset `Γ δ`.
* `HeckeRing.GL2.Sigma0.sum_apply_eq_of_iUnion_eq`: a sum over right-coset representatives does not
  depend on the representatives.
* `HeckeRing.GL2.Sigma0.apply_sum_apply_eq`: the sum over the right cosets of a double coset
  `Γ g Γ` of a vector fixed by `Γ` is again fixed by `Γ`.
* `HeckeRing.GL2.Sigma0.apply_sum_upperTri_apply_eq`,
  `HeckeRing.GL2.Sigma0.apply_scale_add_sum_upperTri_apply_eq`: the sums of `U_q` and `T_p`
  preserve the vectors fixed by `Γ₀(N)`.
* `HeckeRing.GL2.Sigma0.apply_iota_apply_eq`: for `Γ` stable under `conjJ`, the action of `ι`
  preserves the vectors fixed by `Γ`.

## References

* R. Pollack and G. Stevens, *Overconvergent modular symbols and `p`-adic `L`-functions*,
  Ann. Sci. Éc. Norm. Supér. (4) **44** (2011), 1–42, §2.1.
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.4.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GLn MulOpposite DoubleCoset
open scoped MatrixGroups Pointwise

namespace HeckeRing.GL2.Sigma0

variable {R : Type*} [CommSemiring R] {N : ℕ}
variable {M : Type*} [AddCommMonoid M] [Module R M] {A : Representation R (Sigma0 N)ᵐᵒᵖ M}
  {Γ : Subgroup SL(2, ℤ)} {m : M}

/-- **On a vector fixed by `Γ`, the action of `δ` depends only on the right coset `Γ δ`**: if
`m ∣ γ = m` for every `γ ∈ Γ ≤ Γ₀(N)` and `Γ δ = Γ δ'` in `GL(2, ℚ)`, then `m ∣ δ = m ∣ δ'`. -/
theorem apply_eq_of_rightCoset_eq (hΓ : Γ ≤ Gamma0 N)
    (hm : ∀ γ : Gamma0 N, (γ : SL(2, ℤ)) ∈ Γ → A (op (gamma0ToSigma0 N γ)) m = m)
    {δ δ' : Sigma0 N}
    (h : op (Sigma0.toGL N δ) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      op (Sigma0.toGL N δ') • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    A (op δ) m = A (op δ') m := by
  obtain ⟨γ, hγ, hγδ⟩ := Subgroup.mem_map.mp ((rightCoset_eq_iff _).mp h)
  -- `δ' = γ δ` in `Σ₀(N)`, by injectivity of `Σ₀(N) → GL(2, ℚ)`.
  have hδ' : δ' = gamma0ToSigma0 N ⟨γ, hΓ hγ⟩ * δ := Sigma0.toGL_injective <| by
    rw [map_mul, Sigma0.toGL_gamma0ToSigma0, hγδ, inv_mul_cancel_right]
  rw [hδ', op_mul, map_mul, mul_apply_eq_comp, hm _ hγ]

/-- **The sum over right-coset representatives does not depend on the representatives**: two
families in `Σ₀(N)` whose right cosets are pairwise distinct and have the same union give the same
sum `∑ᵢ m ∣ δᵢ` on every vector `m` fixed by `Γ`. -/
theorem sum_apply_eq_of_iUnion_eq (hΓ : Γ ≤ Gamma0 N)
    (hm : ∀ γ : Gamma0 N, (γ : SL(2, ℤ)) ∈ Γ → A (op (gamma0ToSigma0 N γ)) m = m)
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] {δ : ι → Sigma0 N} {δ' : ι' → Sigma0 N}
    (h : ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      ⋃ j, op (Sigma0.toGL N (δ' j)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hδ : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hδ' : Function.Injective fun j ↦
      op (Sigma0.toGL N (δ' j)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    ∑ i, A (op (δ i)) m = ∑ j, A (op (δ' j)) m := by
  obtain ⟨e, he⟩ := Subgroup.exists_equiv_rightCoset_eq_of_iUnion_eq h hδ hδ'
  exact Fintype.sum_equiv e _ _ fun i ↦ apply_eq_of_rightCoset_eq hΓ hm (he i).symm

/-- **The sum over the right cosets of a double coset is fixed by `Γ`.** If `δ` is a finite family
in `Σ₀(N)` whose right cosets `Γ δᵢ` are pairwise distinct and cover the double coset `Γ g Γ` in
`GL(2, ℚ)`, and `m` is fixed by `Γ`, then so is `∑ᵢ m ∣ δᵢ`: right multiplication by `γ ∈ Γ`
permutes the right cosets. -/
theorem apply_sum_apply_eq (hΓ : Γ ≤ Gamma0 N)
    (hm : ∀ γ : Gamma0 N, (γ : SL(2, ℤ)) ∈ Γ → A (op (gamma0ToSigma0 N γ)) m = m)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    {γ : Gamma0 N} (hγ : (γ : SL(2, ℤ)) ∈ Γ) :
    A (op (gamma0ToSigma0 N γ)) (∑ i, A (op (δ i)) m) = ∑ i, A (op (δ i)) m := by
  set c := gamma0ToSigma0 N γ
  have hc : Sigma0.toGL N c ∈ Γ.map (mapGL ℚ) := by
    rw [Sigma0.toGL_gamma0ToSigma0]
    exact Subgroup.mem_map_of_mem _ hγ
  -- The cosets of the shifted family `δᵢ c` are those of `δᵢ`, translated by `c`.
  have hshift (i : ι) :
      op (Sigma0.toGL N (δ i * c)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
        op (Sigma0.toGL N c) • op (Sigma0.toGL N (δ i)) •
          (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
    rw [map_mul, op_mul, mul_smul]
  calc A (op c) (∑ i, A (op (δ i)) m) = ∑ i, A (op (δ i * c)) m := by
        simp [map_sum, op_mul]
    _ = ∑ i, A (op (δ i)) m := by
      refine sum_apply_eq_of_iUnion_eq hΓ hm ?_ ?_ hinj
      · -- Right multiplication by `c ∈ Γ` preserves the double coset `Γ g Γ`.
        simp_rw [hshift, ← Set.smul_set_iUnion, ← hcover, op_smul_doubleCoset_of_mem hc]
      · simp_rw [hshift]
        exact (MulAction.injective (op (Sigma0.toGL N c))).comp hinj

/-- **The `U_q` sum of a `Γ₀(N)`-fixed vector is `Γ₀(N)`-fixed**, for a prime `q ∣ N`: the matrices
`!![1, b; 0, q]`, `b < q`, name the right cosets of `Γ₀(N) diag(1, q) Γ₀(N)`. -/
theorem apply_sum_upperTri_apply_eq {q : ℕ} [Fact q.Prime] (hqN : q ∣ N)
    (hm : ∀ γ : Gamma0 N, A (op (gamma0ToSigma0 N γ)) m = m) (γ : Gamma0 N) :
    A (op (gamma0ToSigma0 N γ)) (∑ b, A (op (Sigma0.upperTri N q b)) m) =
      ∑ b, A (op (Sigma0.upperTri N q b)) m := by
  have hq : q.Prime := Fact.out
  refine apply_sum_apply_eq le_rfl (fun γ _ ↦ hm γ) (g := natDiagGL 2 ![1, q]) ?_ ?_ γ.property
  · rw [doubleCoset_natDiagGL_Gamma0_eq_iUnion_rightCosets_of_dvd hq hqN]
    simp only [Sigma0.toGL_upperTri]
  · intro i j hij
    exact op_upperTriRep_smul_injective (G := Gamma0 N)
      (by simpa only [Sigma0.toGL_upperTri] using hij)

/-- **The `T_p` sum of a `Γ₀(N)`-fixed vector is `Γ₀(N)`-fixed**, for a prime `p`: the vector
`m ∣ !![p, 0; 0, 1] + ∑_{b < p} m ∣ !![1, b; 0, p]` when `p ∤ N`, and the `U_p` sum when `p ∣ N`.
These matrices name the right cosets of `Γ₀(N) diag(1, p) Γ₀(N)`. -/
theorem apply_scale_add_sum_upperTri_apply_eq {p : ℕ} [hp : Fact p.Prime]
    (hm : ∀ γ : Gamma0 N, A (op (gamma0ToSigma0 N γ)) m = m) (γ : Gamma0 N) :
    A (op (gamma0ToSigma0 N γ))
        ((if h : p.Coprime N then A (op (Sigma0.scale N p hp.out.pos h)) m else 0) +
          ∑ b, A (op (Sigma0.upperTri N p b)) m) =
      (if h : p.Coprime N then A (op (Sigma0.scale N p hp.out.pos h)) m else 0) +
        ∑ b, A (op (Sigma0.upperTri N p b)) m := by
  by_cases hpN : p ∣ N
  · have h : ¬ p.Coprime N := fun h ↦ hp.out.ne_one (Nat.Coprime.eq_one_of_dvd h hpN)
    simpa only [dite_eq_right h, zero_add] using apply_sum_upperTri_apply_eq hpN hm γ
  have hcop : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpN
  -- The `p + 1` representatives, indexed by `Option (Fin p)`.
  let δ : Option (Fin p) → Sigma0 N
    | none => Sigma0.scale N p hp.out.pos hcop
    | some b => Sigma0.upperTri N p b
  have hT : (if h : p.Coprime N then A (op (Sigma0.scale N p hp.out.pos h)) m else 0) +
      ∑ b, A (op (Sigma0.upperTri N p b)) m = ∑ i, A (op (δ i)) m := by
    rw [dite_eq_left hcop, Fintype.sum_option]
  -- Each coset `Γ₀(N) δᵢ` is the coset of the representative `primeRep σ p i` of
  -- `Γ₀(N) diag(1, p) Γ₀(N)`, where `σ ∈ Γ₀(N)` has bottom row `(N, p)`.
  set σ := gamma0Twist N p hcop
  have hfun : (fun i ↦ op (Sigma0.toGL N (δ i)) •
      ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) =
      fun i ↦ op (primeRep σ p i) • ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
    funext i
    cases i with
    | none =>
      refine (rightCoset_eq_iff _).mpr ?_
      rw [primeRep_none, Sigma0.toGL_scale, mul_inv_cancel_right]
      exact Subgroup.mem_map_of_mem _ (gamma0Twist_mem_Gamma0 hcop)
    | some b =>
      rw [primeRep_some]
      exact congrArg (op · • _) (Sigma0.toGL_upperTri p b)
  rw [hT]
  refine apply_sum_apply_eq le_rfl (fun γ _ ↦ hm γ) (g := natDiagGL 2 ![1, p]) ?_ ?_ γ.property
  · rw [doubleCoset_natDiagGL_Gamma0_eq_iUnion_rightCosets_of_prime hp.out
      (gamma0Twist_apply_one_zero hcop) (gamma0Twist_apply_one_one hcop)]
    exact congrArg Set.iUnion hfun.symm
  · rw [hfun]
    exact op_primeRep_smul_injective hp.out.one_lt


/-- **The action of `ι` preserves the vectors fixed by `Γ`**, for a right action `A` of `Σ₀(N)`
and a subgroup `Γ ≤ Γ₀(N)` stable under conjugation by `ι` (`Matrix.SpecialLinearGroup.conjJ`):
`ι γ = γ' ι` with `γ' = conjJ γ ∈ Γ`, and `γ'` fixes `m`. -/
theorem apply_iota_apply_eq (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ)
    (hm : ∀ γ : Gamma0 N, (γ : SL(2, ℤ)) ∈ Γ → A (op (gamma0ToSigma0 N γ)) m = m)
    {γ : Gamma0 N} (hγ : (γ : SL(2, ℤ)) ∈ Γ) :
    A (op (gamma0ToSigma0 N γ)) (A (op (iota N)) m) = A (op (iota N)) m := by
  rw [← mul_apply_eq_comp, ← map_mul, ← op_mul, iota_mul_gamma0ToSigma0, op_mul, map_mul,
    mul_apply_eq_comp, hm _ (hΓι _ hγ)]

end HeckeRing.GL2.Sigma0
