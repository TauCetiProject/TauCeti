/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.NumberTheory.HeckeRing.GL2.Sigma0.Basic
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
* `HeckeRing.GL2.Sigma0.doubleCoset_natDiagGL_Gamma0_eq_iUnion_upperTri`,
  `HeckeRing.GL2.Sigma0.op_toGL_upperTri_smul_injective`: for a prime `q ∣ N`, the matrices
  `!![1, b; 0, q]` in `Σ₀(N)` name the right cosets of `Γ₀(N) diag(1, q) Γ₀(N)`, without
  repetition.
* `HeckeRing.GL2.Sigma0.doubleCoset_natDiagGL_Gamma0_eq_iUnion_scale_upperTri`,
  `HeckeRing.GL2.Sigma0.op_toGL_elim_scale_upperTri_smul_injective`: for a prime `p ∤ N`, so do
  `!![p, 0; 0, 1]` and the `!![1, b; 0, p]` for `Γ₀(N) diag(1, p) Γ₀(N)`.
* `HeckeRing.GL2.Sigma0.apply_sum_upperTri_apply_eq`,
  `HeckeRing.GL2.Sigma0.apply_scale_add_sum_upperTri_apply_eq`: the sums of `U_q` for `q ∣ N`
  and of `T_p` for `p ∤ N` preserve the vectors fixed by `Γ₀(N)`.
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

/-! ### The right cosets of `Γ₀(N) diag(1, p) Γ₀(N)` -/

/-- **The `U_q` representatives cover `Γ₀(N) diag(1, q) Γ₀(N)`**, for a prime `q ∣ N`: the double
coset is the union of the right cosets `Γ₀(N) !![1, b; 0, q]`, `b < q`. -/
theorem doubleCoset_natDiagGL_Gamma0_eq_iUnion_upperTri {q : ℕ} (hq : q.Prime) (hqN : q ∣ N) :
    doubleCoset (natDiagGL 2 ![1, q]) ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))
        ((Gamma0 N).map (mapGL ℚ)) =
      ⋃ b, op (Sigma0.toGL N (Sigma0.upperTri N q b)) •
        ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  rw [doubleCoset_natDiagGL_Gamma0_eq_iUnion_rightCosets_of_dvd hq hqN]
  simp only [Sigma0.toGL_upperTri]

/-- **The right cosets `Γ !![1, b; 0, q]`, `b < q`, are pairwise distinct**, for any subgroup
`Γ ≤ SL(2, ℤ)`. -/
theorem op_toGL_upperTri_smul_injective (q : ℕ) :
    Function.Injective fun b : Fin q ↦
      op (Sigma0.toGL N (Sigma0.upperTri N q b)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  simpa only [Sigma0.toGL_upperTri] using op_upperTriRep_smul_injective (p := q) (G := Γ)

/-- Modulo `Γ₀(N)`, the coset of the `T_p` representative `i` is the coset of
`primeRep σ p i`, where `σ ∈ Γ₀(N)` has bottom row `(N, p)`. -/
private theorem op_toGL_elim_smul_eq_primeRep {p : ℕ} (hp : p.Prime) (hcop : p.Coprime N) :
    (fun i : Option (Fin p) ↦
      op (Sigma0.toGL N (i.elim (Sigma0.scale N p hp.pos hcop) (Sigma0.upperTri N p))) •
        ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) =
      fun i ↦ op (primeRep (gamma0Twist N p hcop) p i) •
        ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  funext i
  cases i with
  | none =>
    refine (rightCoset_eq_iff _).mpr ?_
    rw [Option.elim_none, primeRep_none, Sigma0.toGL_scale, mul_inv_cancel_right]
    exact Subgroup.mem_map_of_mem _ (gamma0Twist_mem_Gamma0 hcop)
  | some b =>
    rw [Option.elim_some, primeRep_some]
    exact congrArg (op · • _) (Sigma0.toGL_upperTri p b)

/-- **The `T_p` representatives cover `Γ₀(N) diag(1, p) Γ₀(N)`**, for a prime `p ∤ N`: the double
coset is the union of the right cosets of `!![p, 0; 0, 1]` (index `none`) and of
`!![1, b; 0, p]`, `b < p` (index `some b`). -/
theorem doubleCoset_natDiagGL_Gamma0_eq_iUnion_scale_upperTri {p : ℕ} (hp : p.Prime)
    (hcop : p.Coprime N) :
    doubleCoset (natDiagGL 2 ![1, p]) ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))
        ((Gamma0 N).map (mapGL ℚ)) =
      ⋃ i : Option (Fin p),
        op (Sigma0.toGL N (i.elim (Sigma0.scale N p hp.pos hcop) (Sigma0.upperTri N p))) •
          ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  rw [doubleCoset_natDiagGL_Gamma0_eq_iUnion_rightCosets_of_prime hp
    (gamma0Twist_apply_one_zero hcop) (gamma0Twist_apply_one_one hcop)]
  exact congrArg Set.iUnion (op_toGL_elim_smul_eq_primeRep hp hcop).symm

/-- **The `p + 1` right cosets of the `T_p` representatives modulo `Γ₀(N)` are pairwise
distinct**, for a prime `p ∤ N`. -/
theorem op_toGL_elim_scale_upperTri_smul_injective {p : ℕ} (hp : p.Prime) (hcop : p.Coprime N) :
    Function.Injective fun i : Option (Fin p) ↦
      op (Sigma0.toGL N (i.elim (Sigma0.scale N p hp.pos hcop) (Sigma0.upperTri N p))) •
        ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  rw [op_toGL_elim_smul_eq_primeRep hp hcop]
  exact op_primeRep_smul_injective hp.one_lt

/-! ### The sums of `U_q` and `T_p` -/

/-- **The `U_q` sum of a `Γ₀(N)`-fixed vector is `Γ₀(N)`-fixed**, for a prime `q ∣ N`: the matrices
`!![1, b; 0, q]`, `b < q`, name the right cosets of `Γ₀(N) diag(1, q) Γ₀(N)`. -/
theorem apply_sum_upperTri_apply_eq {q : ℕ} [hq : Fact q.Prime] (hqN : q ∣ N)
    (hm : ∀ γ : Gamma0 N, A (op (gamma0ToSigma0 N γ)) m = m) (γ : Gamma0 N) :
    A (op (gamma0ToSigma0 N γ)) (∑ b, A (op (Sigma0.upperTri N q b)) m) =
      ∑ b, A (op (Sigma0.upperTri N q b)) m :=
  apply_sum_apply_eq le_rfl (fun γ _ ↦ hm γ)
    (doubleCoset_natDiagGL_Gamma0_eq_iUnion_upperTri hq.out hqN)
    (op_toGL_upperTri_smul_injective q) γ.property

/-- **The `T_p` sum of a `Γ₀(N)`-fixed vector is `Γ₀(N)`-fixed**, for a prime `p ∤ N`: the vector
`m ∣ !![p, 0; 0, 1] + ∑_{b < p} m ∣ !![1, b; 0, p]`. These matrices name the right cosets of
`Γ₀(N) diag(1, p) Γ₀(N)`; for `p ∣ N` the `T_p` sum is the `U_p` sum of
`apply_sum_upperTri_apply_eq`. -/
theorem apply_scale_add_sum_upperTri_apply_eq {p : ℕ} [hp : Fact p.Prime] (hcop : p.Coprime N)
    (hm : ∀ γ : Gamma0 N, A (op (gamma0ToSigma0 N γ)) m = m) (γ : Gamma0 N) :
    A (op (gamma0ToSigma0 N γ))
        (A (op (Sigma0.scale N p hp.out.pos hcop)) m + ∑ b, A (op (Sigma0.upperTri N p b)) m) =
      A (op (Sigma0.scale N p hp.out.pos hcop)) m + ∑ b, A (op (Sigma0.upperTri N p b)) m := by
  -- The `p + 1` representatives, indexed by `Option (Fin p)`.
  have hT : A (op (Sigma0.scale N p hp.out.pos hcop)) m + ∑ b, A (op (Sigma0.upperTri N p b)) m =
      ∑ i : Option (Fin p),
        A (op (i.elim (Sigma0.scale N p hp.out.pos hcop) (Sigma0.upperTri N p))) m := by
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some]
  rw [hT]
  exact apply_sum_apply_eq le_rfl (fun γ _ ↦ hm γ)
    (doubleCoset_natDiagGL_Gamma0_eq_iUnion_scale_upperTri hp.out hcop)
    (op_toGL_elim_scale_upperTri_smul_injective hp.out hcop) γ.property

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
