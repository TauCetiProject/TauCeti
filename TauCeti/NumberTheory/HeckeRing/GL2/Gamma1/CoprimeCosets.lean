/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.UpperTriCosets
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate

import Mathlib.Algebra.CharP.Invertible
import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.Units

/-!
# The double coset `Γ₁(N) · diag(1, p) · Γ₁(N)` at a prime `p ∤ N`

`Gamma1/UpperTriCosets.lean` decomposes this double coset at `p ∣ N`, where the `p`
representatives `!![1, b; 0, p]` exhaust it. At a prime `p ∤ N` they do not: there is exactly one
further right coset, and this file produces it, giving Diamond–Shurman's Proposition 5.2.1 in its
remaining case,

`Γ₁(N) · diag(1, p) · Γ₁(N) = (⋃_{b < p} Γ₁(N) · !![1, b; 0, p])  ∪  Γ₁(N) · σ · diag(p, 1)`,

a disjoint union of `p + 1` **right** cosets. Here `σ = !![m, n; N, p]` is any integral matrix
with `m p − n N = 1`: an element of `Γ₀(N)` whose lower-right entry is `p`, so that it lies in
`Γ₁(N)` only when `p ≡ 1 (mod N)`, and it is that twist which later supplies the factor `χ(p)`
in the Hecke recurrence at a good prime.

## Where the hypotheses enter

The whole statement is carried by the bottom row of `σ`. Its two entries `N` and `p` together
with `det σ = 1` say exactly `m p − n N = 1`
(`mul_sub_mul_eq_one_of_lowerRow`), so such a `σ` exists precisely when `p` and `N` are coprime,
as also follows from `Matrix.SpecialLinearGroup.isCoprime_row`. Everything below is stated for
an arbitrary such `σ`, which
keeps the coprimality implicit in the data rather than as a side hypothesis, and lets the caller
supply whichever Bézout witness it already has.

The field property supplied by primality is used only in the forward inclusion: writing
`γ = !![a, b; c, d]` for an element of `Γ₁(N)`, the product `diag(1, p) · γ` lands in an
upper-triangular coset as soon as the congruence `a j ≡ b (mod p)` is solvable, which for `p ∤ a`
needs `a` invertible modulo `p`. The complementary case `p ∣ a` is where the twisted coset is
used, and it needs no primality:

`diag(1, p) · γ = !![a − b N, b m − a′ n; p(c − d N), p d m − c n] · σ · diag(p, 1)`,  `a = p a′`,

whose left factor has determinant `(a d − b c)(m p − n N) = 1` and lies in `Γ₁(N)` because
`N ∣ c` and `m p ≡ 1 (mod N)`. (For composite `p ∤ N` neither branch covers a `γ` with
`1 < gcd(a, p) < p`, and indeed the coset count is then not `p + 1`.)

Disjointness of the last coset from the others uses only `1 < p` and integrality: comparing
`σ · diag(p, 1)` with `!![1, b; 0, p]` forces `p ∣ n`, which `m p − n N = 1` forbids.

## Main definitions

* `HeckeRing.GL2.primeRep`: the `p + 1` right-coset representatives, indexed by `Option (Fin p)`
  — `some b` the upper-triangular `!![1, b; 0, p]`, `none` the twisted `σ · diag(p, 1)`.

## Main results

* `HeckeRing.GL2.exists_mem_Gamma1_natDiagGL_mul_primeRep_none_of_dvd`: the factorisation of
  `diag(1, p) · γ` through the twisted representative, for `p ∣ a`.
* `HeckeRing.GL2.exists_mem_Gamma1_natDiagGL_mul_eq_primeRep_none`:
  `diag(1, p) · !![m p, n; N, 1] = σ · diag(p, 1)` with `!![m p, n; N, 1] ∈ Γ₁(N)` — the reverse
  inclusion for the twisted coset.
* `HeckeRing.GL2.exists_adjugate_natDiagGL_eq`: for an index coprime to the level, the
  adjugate of `diag(1, n)` factors on either side through `diag(1, n)`, a `Γ₁(N)` element,
  and a `Γ₀(N)` element whose diamond label is `n⁻¹`.
* `HeckeRing.GL2.exists_natDiagGL_mul_mapGL_eq_of_isCoprime`: for `t` coprime to `n N`, matrices
  `A, A' ∈ SL₂(ℤ)` with lower rows `(N, t)` and `(n N, t)` and
  `diag(1, n) · A = A' · diag(1, n)`.
* `HeckeRing.GL2.exists_natDiagGL_mul_mapGL_eq`: at every nonzero index, every diamond label is
  carried by `Γ₀(N)` elements `A, A'` with `diag(1, n) · A = A' · diag(1, n)`.
* `HeckeRing.GL2.exists_mem_Gamma1_natDiagGL_mul_primeRep`: for prime `p`, every
  `diag(1, p) · γ` with `γ ∈ Γ₁(N)` lies in one of the `p + 1` right cosets.
* `HeckeRing.GL2.op_primeRep_smul_injective`: the `p + 1` right cosets are pairwise distinct.
* `HeckeRing.GL2.doubleCoset_natDiagGL_eq_iUnion_rightCosets_of_prime`: **the decomposition**,
  and `HeckeRing.GL2.doubleCoset_out_diagCosetGamma1_eq_iUnion_rightCosets_of_prime` the same
  statement read at the chosen representative of `diagCosetGamma1 N p`, which is the shape the
  slash sum of `ModularForms/HeckeSlash/Independence.lean` consumes.

## Provenance

No code is transcribed. The statement is Diamond–Shurman Proposition 5.2.1 in the case `p ∤ N`,
proved here for this repository's own representative families `natDiagGL`, `upperTriRep` and
`scaleRep`. The AINTLIB `LeanModularForms` project (Chris Birkbeck, Apache-2.0) organises the same
case as the `heckeT_p_coprime` branch of `heckeT_p_all`
(`LeanModularForms/HeckeRIngs/GL2/HeckeT_n.lean`), on the operator rather than the coset side;
the coset statement below is what identifies the two, and is proved from the group law here.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Proposition 5.2.1 and §5.5.
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.4–3.5.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup DoubleCoset HeckeRing.GLn

open scoped MatrixGroups Pointwise

namespace HeckeRing.GL2

variable {N p : ℕ} {σ : SL(2, ℤ)}

local notation "φ" => Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ ℝ)

-- Kept separate so that the real matrix computation of `exists_adjugate_natDiagGL_eq` runs on
-- the explicit matrices of `A` and `B`, away from the congruence conditions.
private lemma adjugate_natDiagGL_eq_of_coe_mapGL {n : ℕ} [NeZero n] {u v : ℤ}
    (huv : u * n + v * N = 1) {A B : SL(2, ℤ)}
    (hA : (↑(mapGL ℝ A) : Matrix (Fin 2) (Fin 2) ℝ) = !![(n : ℝ), -v; (N : ℝ), u])
    (hB : (↑(mapGL ℝ B) : Matrix (Fin 2) (Fin 2) ℝ) = !![(u : ℝ) * n, v; -(N : ℝ), 1]) :
    (φ (natDiagGL 2 ![1, n])).adjugate = mapGL ℝ A * φ (natDiagGL 2 ![1, n] * mapGL ℚ B) ∧
      (φ (natDiagGL 2 ![1, n])).adjugate =
        φ (mapGL ℚ B * natDiagGL 2 ![1, n]) * mapGL ℝ A := by
  have hR : (u : ℝ) * n + v * N = 1 := by exact_mod_cast huv
  -- over `ℝ`, every entry of either factorisation is a multiple of `u n + v N = 1`
  refine ⟨Units.ext ?_, Units.ext ?_⟩
  all_goals
    rw [map_mul, map_mapGL, GeneralLinearGroup.coe_adjugate, Units.val_mul, Units.val_mul,
      Matrix.GeneralLinearGroup.val_map_apply, coe_map_natDiagGL_one, hA, hB,
      Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.mul_fin_two]
    congrm !![?_, ?_; ?_, ?_]
    · linear_combination -(n : ℝ) * hR
    · ring
    · ring
    · linear_combination -hR

/-- **The adjugate of `diag(1, n)` is an inverse-diamond translate of its double coset, on
either side.** For `n` coprime to `N` there are `A ∈ Γ₀(N)` with diamond label `⟨n⟩⁻¹` (its
lower-right entry is `n⁻¹ mod N`) and `B ∈ Γ₁(N)` with
`adj(diag(1, n)) = A · diag(1, n) · B = B · diag(1, n) · A` in `GL₂(ℝ)`. -/
lemma exists_adjugate_natDiagGL_eq {n : ℕ} [NeZero n] (hn : n.Coprime N) :
    ∃ A : SL(2, ℤ), ∃ hA : A ∈ Gamma0 N,
      (Gamma0Map N).toHomUnits ⟨A, hA⟩ = (ZMod.unitOfCoprime n hn)⁻¹ ∧ ∃ B ∈ Gamma1 N,
        (φ (natDiagGL 2 ![1, n])).adjugate =
          mapGL ℝ A * φ (natDiagGL 2 ![1, n] * mapGL ℚ B) ∧
        (φ (natDiagGL 2 ![1, n])).adjugate =
          φ (mapGL ℚ B * natDiagGL 2 ![1, n]) * mapGL ℝ A := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hn
  let A : SL(2, ℤ) :=
    .mk !![(n : ℤ), -v; (N : ℤ), u] (by rw [Matrix.det_fin_two_of]; linear_combination huv)
  let B : SL(2, ℤ) :=
    .mk !![u * n, v; -(N : ℤ), 1] (by rw [Matrix.det_fin_two_of]; linear_combination huv)
  refine ⟨A, mem_Gamma0_iff_dvd.mpr (by simp [A]), eq_inv_of_mul_eq_one_left <| Units.ext ?_, B,
    mem_Gamma1_of_dvd_lowerRow (by simp [B]) (by simp [B]),
    adjugate_natDiagGL_eq_of_coe_mapGL huv (by rw [coe_mapGL_fin_two]; simp [A])
      (by rw [coe_mapGL_fin_two]; simp [B])⟩
  -- the diamond label of `A` is its lower-right entry `u`, and `u n ≡ 1 (mod N)`
  simpa [A, Gamma0Map_apply] using congrArg (Int.cast : ℤ → ZMod N) huv

/-- **A lower-right entry coprime to `n N` moves across `diag(1, n)`.** For `n > 0` and every
integer `t` coprime to `n N` there are `A, A' ∈ SL₂(ℤ)` with lower rows `(N, t)` and `(n N, t)`
and `diag(1, n) · A = A' · diag(1, n)`: take `A = !![α, -β n; N, t]` and `A' = !![α, -β; n N, t]`
for a Bézout relation `α t + β n N = 1`. -/
lemma exists_natDiagGL_mul_mapGL_eq_of_isCoprime {n : ℕ} (hn : 0 < n) {t : ℤ}
    (ht : IsCoprime t ((n * N : ℕ) : ℤ)) :
    ∃ A A' : SL(2, ℤ), A 1 0 = N ∧ A 1 1 = t ∧ A' 1 0 = n * N ∧ A' 1 1 = t ∧
      natDiagGL 2 ![1, n] * mapGL ℚ A = mapGL ℚ A' * natDiagGL 2 ![1, n] := by
  obtain ⟨α, β, hαβ⟩ := ht
  push_cast at hαβ
  let A : SL(2, ℤ) :=
    .mk !![α, -(β * n); (N : ℤ), t] (by rw [Matrix.det_fin_two_of]; linear_combination hαβ)
  let A' : SL(2, ℤ) :=
    .mk !![α, -β; n * (N : ℤ), t] (by rw [Matrix.det_fin_two_of]; linear_combination hαβ)
  refine ⟨A, A', by simp [A], by simp [A], by simp [A'], by simp [A'], Units.ext ?_⟩
  rw [Units.val_mul, Units.val_mul, coe_natDiagGL_one hn, coe_mapGL_int_rat_fin_two,
    coe_mapGL_int_rat_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp only [A, A', Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  congrm !![?_, ?_; ?_, ?_] <;> push_cast <;> ring

/-- **A diamond label can be carried across `diag(1, n)`.** For every `n ≠ 0` and every
`d ∈ (ZMod N)ˣ` there are `A, A' ∈ Γ₀(N)`, both with diamond label `d`, such that
`diag(1, n) · A = A' · diag(1, n)` in `GL₂(ℝ)`; no condition relating `n` to `N` is needed. The
common lower-right entry is a lift of `d` coprime to `n N`
(`ZMod.exists_isCoprime_mul_intCast_eq`), and the matrices are those of
`exists_natDiagGL_mul_mapGL_eq_of_isCoprime`. -/
lemma exists_natDiagGL_mul_mapGL_eq {n : ℕ} [NeZero n] (d : (ZMod N)ˣ) :
    ∃ A : SL(2, ℤ), ∃ hA : A ∈ Gamma0 N, (Gamma0Map N).toHomUnits ⟨A, hA⟩ = d ∧
      ∃ A' : SL(2, ℤ), ∃ hA' : A' ∈ Gamma0 N, (Gamma0Map N).toHomUnits ⟨A', hA'⟩ = d ∧
        φ (natDiagGL 2 ![1, n]) * mapGL ℝ A = mapGL ℝ A' * φ (natDiagGL 2 ![1, n]) := by
  obtain ⟨t, ht, htd⟩ := ZMod.exists_isCoprime_mul_intCast_eq n d
  obtain ⟨A, A', hA10, hA11, hA'10, hA'11, hcomm⟩ :=
    exists_natDiagGL_mul_mapGL_eq_of_isCoprime (Nat.pos_of_neZero n) ht
  refine ⟨A, mem_Gamma0_iff_dvd.mpr (by rw [hA10]), Units.ext ?_, A',
    mem_Gamma0_iff_dvd.mpr (by rw [hA'10]; exact dvd_mul_left _ _), Units.ext ?_, ?_⟩
  · simpa [Gamma0Map_apply, hA11] using htd
  · simpa [Gamma0Map_apply, hA'11] using htd
  · simpa only [map_mul, Matrix.SpecialLinearGroup.map_mapGL] using congrArg φ hcomm

/-- **The family of `p + 1` matrices out of which the good-prime `Tₚ` is built.** The `p`
upper-triangular matrices `!![1, b; 0, p]`, indexed by `some b`, together with the twisted
diagonal `σ · diag(p, 1)`, indexed by `none`; the definition makes no assumption on `p` or `σ`.
They are the right-coset representatives of `Γ₁(N) · diag(1, p) · Γ₁(N)` exactly under the
hypotheses of `doubleCoset_natDiagGL_eq_iUnion_rightCosets_of_prime`, namely for `p` prime and
`σ` with bottom row `(N, p)`. The index type `Option (Fin p)` is what the slash-sum machinery of
`HeckeSlash/Independence.lean` sums over. -/
noncomputable def primeRep (σ : SL(2, ℤ)) (p : ℕ) : Option (Fin p) → GL (Fin 2) ℚ
  | some b => upperTriRep p b
  | none => mapGL ℚ σ * scaleRep p

/-- The representative indexed by `some b` is the `b`-th upper-triangular matrix. -/
@[simp] lemma primeRep_some (σ : SL(2, ℤ)) (p : ℕ) (b : Fin p) :
    primeRep σ p (some b) = upperTriRep p b := (rfl)

/-- The representative indexed by `none` is the twisted diagonal `σ · diag(p, 1)`. -/
@[simp] lemma primeRep_none (σ : SL(2, ℤ)) (p : ℕ) :
    primeRep σ p none = mapGL ℚ σ * scaleRep p := (rfl)

/-- The matrix of the twisted representative: multiplying by `diag(p, 1)` on the right scales the
first column of `σ` by `p`, so `!![a, b; c, d] · diag(p, 1) = !![a p, b; c p, d]`. At the bottom
row `(N, p)` the decomposition uses, this reads `σ · diag(p, 1) = !![m p, n; N p, p]`. -/
lemma coe_primeRep_none (hp : 0 < p) :
    (↑(primeRep σ p none) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![((σ 0 0 : ℤ) : ℚ) * (p : ℚ), ((σ 0 1 : ℤ) : ℚ);
        ((σ 1 0 : ℤ) : ℚ) * (p : ℚ), ((σ 1 1 : ℤ) : ℚ)] := by
  rw [primeRep_none, Units.val_mul, coe_mapGL_int_rat_fin_two, coe_scaleRep p hp,
    Matrix.mul_fin_two]
  congrm !![?_, ?_; ?_, ?_] <;> ring1

/-- Each of the `p + 1` representatives has determinant `p`. -/
lemma val_det_primeRep (hp : 0 < p) (σ : SL(2, ℤ)) (o : Option (Fin p)) :
    ((primeRep σ p o).det : ℚ) = p := by
  cases o with
  | none =>
    rw [primeRep_none, map_mul, Units.val_mul, det_mapGL, Units.val_one, one_mul,
      GeneralLinearGroup.val_det_apply, coe_scaleRep p hp, det_fin_two_of]
    ring
  | some b =>
    rw [primeRep_some, GeneralLinearGroup.val_det_apply, coe_upperTriRep, det_fin_two_of]
    ring

-- Kept separate so that the rational matrix computation of its one caller,
-- `exists_mem_Gamma1_natDiagGL_mul_primeRep_none_of_dvd`, runs on entrywise atoms.
private lemma natDiagGL_mul_mapGL_eq_mapGL_mul_primeRep_none_of_entries (hp : 0 < p)
    (hσ10 : σ 1 0 = (N : ℤ)) (hσ11 : σ 1 1 = (p : ℤ))
    {γ δ : SL(2, ℤ)} {a' : ℤ} (ha' : γ 0 0 = (p : ℤ) * a')
    (e00 : δ 0 0 = γ 0 0 - γ 0 1 * (N : ℤ))
    (e01 : δ 0 1 = γ 0 1 * σ 0 0 - a' * σ 0 1)
    (e10 : δ 1 0 = (p : ℤ) * (γ 1 0 - γ 1 1 * (N : ℤ)))
    (e11 : δ 1 1 = (p : ℤ) * γ 1 1 * σ 0 0 - γ 1 0 * σ 0 1) :
    natDiagGL 2 ![1, p] * mapGL ℚ γ = mapGL ℚ δ * primeRep σ p none := by
  refine Units.ext ?_
  have hσdet : σ 0 0 * (p : ℤ) - σ 0 1 * (N : ℤ) = 1 :=
    mul_sub_mul_eq_one_of_lowerRow hσ10 hσ11
  have hσdetQ : ((σ 0 0 : ℤ) : ℚ) * (p : ℚ) -
      ((σ 0 1 : ℤ) : ℚ) * (N : ℚ) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℚ) hσdet
  have haQ : ((γ 0 0 : ℤ) : ℚ) = (p : ℚ) * ((a' : ℤ) : ℚ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℚ) ha'
  rw [Units.val_mul, Units.val_mul, coe_natDiagGL_one hp, coe_primeRep_none hp,
    coe_mapGL_int_rat_fin_two γ, coe_mapGL_int_rat_fin_two δ, e00, e01, e10, e11, hσ10, hσ11,
    Matrix.mul_fin_two, Matrix.mul_fin_two]
  push_cast
  congrm !![?_, ?_; ?_, ?_]
  · linear_combination (-(p : ℚ) * ((a' : ℤ) : ℚ)) * hσdetQ +
      (1 - ((σ 0 0 : ℤ) : ℚ) * (p : ℚ)) * haQ
  · linear_combination (-((γ 0 1 : ℤ) : ℚ)) * hσdetQ - ((σ 0 1 : ℤ) : ℚ) * haQ
  · linear_combination (-(p : ℚ) * ((γ 1 0 : ℤ) : ℚ)) * hσdetQ
  · linear_combination (-(p : ℚ) * ((γ 1 1 : ℤ) : ℚ)) * hσdetQ

/-- **The forward factorisation through the twisted coset.** The product `diag(1, p) · γ` lies in
the right coset `Γ₁(N) · σ · diag(p, 1)` for every `γ = !![a, b; c, d] ∈ Γ₁(N)` with `p ∣ a`,
where `σ = !![m, n; N, p]`, so that `m p − n N = 1`; `p` need not be prime. With `a = p a′`,

`diag(1, p) · γ = !![a − b N, b m − a′ n; p(c − d N), p d m − c n] · σ · diag(p, 1)`. -/
lemma exists_mem_Gamma1_natDiagGL_mul_primeRep_none_of_dvd (hp : 0 < p) (hσ10 : σ 1 0 = (N : ℤ))
    (hσ11 : σ 1 1 = (p : ℤ)) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) (hpa : (p : ℤ) ∣ γ 0 0) :
    ∃ δ ∈ Gamma1 N, natDiagGL 2 ![1, p] * mapGL ℚ γ = mapGL ℚ δ * primeRep σ p none := by
  obtain ⟨a', ha'⟩ := hpa
  have hσdet : σ 0 0 * (p : ℤ) - σ 0 1 * (N : ℤ) = 1 := mul_sub_mul_eq_one_of_lowerRow hσ10 hσ11
  -- the new left factor, integral because `p ∣ a`; its determinant is `1` by those of `γ` and `σ`
  let δ : SL(2, ℤ) := .mk !![γ 0 0 - γ 0 1 * (N : ℤ), γ 0 1 * σ 0 0 - a' * σ 0 1;
      (p : ℤ) * (γ 1 0 - γ 1 1 * (N : ℤ)), (p : ℤ) * γ 1 1 * σ 0 0 - γ 1 0 * σ 0 1] (by
    rw [Matrix.det_fin_two_of]
    linear_combination γ.fin_two_mul_sub_mul_eq_one + (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * hσdet +
      (σ 0 1 * (γ 1 1 * (N : ℤ) - γ 1 0)) * ha')
  have e00 : δ 0 0 = γ 0 0 - γ 0 1 * (N : ℤ) := by simp [δ]
  have e01 : δ 0 1 = γ 0 1 * σ 0 0 - a' * σ 0 1 := by simp [δ]
  have e10 : δ 1 0 = (p : ℤ) * (γ 1 0 - γ 1 1 * (N : ℤ)) := by simp [δ]
  have e11 : δ 1 1 = (p : ℤ) * γ 1 1 * σ 0 0 - γ 1 0 * σ 0 1 := by simp [δ]
  obtain ⟨hc, hd⟩ := mem_Gamma1_iff_dvd_lowerRow.mp hγ
  refine ⟨δ, mem_Gamma1_iff_dvd_lowerRow.mpr ?_,
    natDiagGL_mul_mapGL_eq_mapGL_mul_primeRep_none_of_entries hp hσ10 hσ11 ha' e00 e01 e10 e11⟩
  -- `m p ≡ 1 (mod N)`, from the Bézout relation, is what puts the left factor in `Γ₁(N)`: `e11`
  -- alone gives `δ 1 1 = p d m - c n`, and only after `hσdet` replaces `p m` by `1 + n N` is
  -- `δ 1 1 - 1` a combination of `d - 1` and `c - d N`, the quantities `hd` and `hc` control
  have h11 : δ 1 1 - 1 = γ 1 1 - 1 - (γ 1 0 - γ 1 1 * (N : ℤ)) * σ 0 1 := by
    linear_combination e11 + γ 1 1 * hσdet
  rw [e10, h11]
  exact ⟨(hc.sub (dvd_mul_left _ _)).mul_left _, hd.sub ((hc.sub (dvd_mul_left _ _)).mul_right _)⟩

/-- **The witness for the reverse inclusion.** For `0 < p` and `σ = !![m, n; N, p]`, the matrix
`γ = !![m p, n; N, 1]` lies in `Γ₁(N)` and satisfies `diag(1, p) · γ = σ · diag(p, 1)`, the twisted
representative. -/
lemma exists_mem_Gamma1_natDiagGL_mul_eq_primeRep_none (hp : 0 < p) (hσ10 : σ 1 0 = (N : ℤ))
    (hσ11 : σ 1 1 = (p : ℤ)) :
    ∃ γ ∈ Gamma1 N, natDiagGL 2 ![1, p] * mapGL ℚ γ = primeRep σ p none := by
  -- `γ` has lower row `(N, 1)`, and determinant `m p − n N = 1`, the Bézout relation of `σ`
  let γ : SL(2, ℤ) := .mk !![σ 0 0 * (p : ℤ), σ 0 1; (N : ℤ), 1] (by
    rw [Matrix.det_fin_two_of, mul_one, mul_sub_mul_eq_one_of_lowerRow hσ10 hσ11])
  refine ⟨γ, mem_Gamma1_of_dvd_lowerRow (by simp [γ]) (by simp [γ]), Units.ext ?_⟩
  rw [Units.val_mul, coe_natDiagGL_one hp, coe_primeRep_none hp, coe_mapGL_int_rat_fin_two,
    Matrix.mul_fin_two]
  simp [γ, hσ10, hσ11, mul_comm (p : ℚ)]

/-- **The forward inclusion.** The product `diag(1, p) · γ` lies in one of the `p + 1` right cosets
`Γ₁(N) · primeRep σ p i` for every `γ ∈ Γ₁(N)`, if `p` is prime and `σ` has bottom row `(N, p)`. -/
lemma exists_mem_Gamma1_natDiagGL_mul_primeRep (hp : p.Prime) (hσ10 : σ 1 0 = (N : ℤ))
    (hσ11 : σ 1 1 = (p : ℤ)) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    ∃ i, ∃ δ ∈ Gamma1 N, natDiagGL 2 ![1, p] * mapGL ℚ γ = mapGL ℚ δ * primeRep σ p i := by
  -- for `γ = !![a, b; c, d]`: the twisted coset when `p ∣ a`, an upper-triangular one otherwise
  by_cases hpa : (p : ℤ) ∣ γ 0 0
  · exact ⟨none, exists_mem_Gamma1_natDiagGL_mul_primeRep_none_of_dvd hp.pos hσ10 hσ11 hγ hpa⟩
  · have : NeZero p := ⟨hp.ne_zero⟩
    -- `a` is then a unit modulo the prime `p`, so the congruence `a j ≡ b (mod p)` is solvable
    obtain ⟨j, hj⟩ := ZMod.exists_dvd_sub_val_mul p (γ 0 1) (γ 0 0) <|
      (CharP.isUnit_intCast_iff hp).mpr hpa
    exact ⟨some ⟨j.val, j.val_lt⟩,
      exists_mem_Gamma1_natDiagGL_mul_of_dvd hγ j.val_lt (mul_comm _ (γ 0 0) ▸ hj)⟩

/-- **The twisted representative lies in none of the upper-triangular cosets.** For `1 < p`,
the right coset of `σ · diag(p, 1)` modulo any subgroup `G ≤ SL(2, ℤ)` differs from that of every
`!![1, b; 0, p]`. -/
private lemma op_primeRep_smul_some_ne_none {G : Subgroup SL(2, ℤ)} (hp : 1 < p) (b : Fin p) :
    MulOpposite.op (primeRep σ p (some b)) • ((G.map (mapGL ℚ)) : Set (GL (Fin 2) ℚ)) ≠
      MulOpposite.op (primeRep σ p none) • ((G.map (mapGL ℚ)) : Set (GL (Fin 2) ℚ)) := by
  have hp0 : 0 < p := by omega
  intro heq
  obtain ⟨τ, -, hτeq⟩ := Subgroup.mem_map.mp ((rightCoset_eq_iff _).mp heq)
  have hmul : (mapGL ℚ τ : GL (Fin 2) ℚ) * upperTriRep p b = primeRep σ p none := by
    rw [hτeq, ← primeRep_some σ p b, inv_mul_cancel_right]
  have hmat : (↑(mapGL ℚ τ) : Matrix (Fin 2) (Fin 2) ℚ) * !![1, (b : ℚ); 0, (p : ℚ)] =
      (↑(primeRep σ p none) : Matrix (Fin 2) (Fin 2) ℚ) := by
    rw [← coe_upperTriRep, ← Units.val_mul, hmul]
  rw [coe_mapGL_int_rat_fin_two, coe_primeRep_none hp0, Matrix.mul_fin_two] at hmat
  have h00 : ((τ 0 0 : ℤ) : ℚ) = ((σ 0 0 : ℤ) : ℚ) * (p : ℚ) := by
    simpa using congrFun (congrFun hmat 0) 0
  have h01 : ((τ 0 0 : ℤ) : ℚ) * (b : ℚ) + ((τ 0 1 : ℤ) : ℚ) * (p : ℚ) = ((σ 0 1 : ℤ) : ℚ) := by
    simpa using congrFun (congrFun hmat 0) 1
  rw [h00] at h01
  have h11 : ((τ 1 0 : ℤ) : ℚ) * (b : ℚ) + ((τ 1 1 : ℤ) : ℚ) * (p : ℚ) = ((σ 1 1 : ℤ) : ℚ) := by
    simpa using congrFun (congrFun hmat 1) 1
  have h10 : ((τ 1 0 : ℤ) : ℚ) = ((σ 1 0 : ℤ) : ℚ) * (p : ℚ) := by
    simpa using congrFun (congrFun hmat 1) 0
  rw [h10] at h11
  have hn' : (σ 1 1 : ℤ) = (p : ℤ) * (σ 1 0 * (b : ℕ) + τ 1 1) := by
    have hQ : ((σ 1 1 : ℤ) : ℚ) = (((p : ℤ) * (σ 1 0 * (b : ℕ) + τ 1 1) : ℤ) : ℚ) := by
      push_cast at h11 ⊢
      linarith
    exact_mod_cast hQ
  have hn : (σ 0 1 : ℤ) = (p : ℤ) * (σ 0 0 * (b : ℕ) + τ 0 1) := by
    have hQ : ((σ 0 1 : ℤ) : ℚ) = (((p : ℤ) * (σ 0 0 * (b : ℕ) + τ 0 1) : ℤ) : ℚ) := by
      push_cast at h01 ⊢
      linarith
    exact_mod_cast hQ
  have hdvd : (p : ℤ) ∣ 1 :=
    ⟨σ 0 0 * (σ 1 0 * (b : ℕ) + τ 1 1) - (σ 0 0 * (b : ℕ) + τ 0 1) * σ 1 0, by
      linear_combination σ 0 0 * hn' - σ 1 0 * hn - fin_two_mul_sub_mul_eq_one σ⟩
  have hle := Int.le_of_dvd one_pos hdvd
  omega

/-- **The `p + 1` right cosets are pairwise distinct**, modulo any subgroup `G ≤ SL(2, ℤ)`,
whenever `1 < p`. -/
theorem op_primeRep_smul_injective {G : Subgroup SL(2, ℤ)} (hp : 1 < p) :
    Function.Injective fun i : Option (Fin p) ↦
      MulOpposite.op (primeRep σ p i) • ((G.map (mapGL ℚ)) : Set (GL (Fin 2) ℚ)) := by
  rintro (_ | b₁) (_ | b₂) h
  · rfl
  · exact absurd h.symm (op_primeRep_smul_some_ne_none hp b₂)
  · exact absurd h (op_primeRep_smul_some_ne_none hp b₁)
  · simpa using op_upperTriRep_smul_injective (G := G) (by simpa using h)

/-- **The `Tₚ` double coset at a prime `p ∤ N` is the union of `p + 1` right cosets.**
`Γ₁(N) · diag(1, p) · Γ₁(N) = ⋃_{j < p} Γ₁(N) · !![1, j; 0, p]  ∪  Γ₁(N) · σ · diag(p, 1)`,
Diamond–Shurman's Proposition 5.2.1 in the case `p ∤ N` — the coprimality being carried by the
existence of the twist `σ` rather than stated separately (equivalently, by
`Matrix.SpecialLinearGroup.isCoprime_row`, the bottom-row entries are coprime).

The inclusion `⊆` is `exists_mem_Gamma1_natDiagGL_mul_primeRep` and is where primality enters;
`⊇` is `natDiagGL_mul_mapGL_T_zpow` on the upper-triangular cosets and
`exists_mem_Gamma1_natDiagGL_mul_eq_primeRep_none` on the twisted one. That the union is disjoint
is `op_primeRep_smul_injective`, which only needs `1 < p`. -/
theorem doubleCoset_natDiagGL_eq_iUnion_rightCosets_of_prime (hp : p.Prime)
    (hσ10 : σ 1 0 = (N : ℤ)) (hσ11 : σ 1 1 = (p : ℤ)) :
    doubleCoset (natDiagGL 2 ![1, p]) ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) =
      ⋃ i : Option (Fin p), MulOpposite.op (primeRep σ p i) •
        ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  apply doubleCoset_eq_iUnion_rightCosets_of_forall_exists
      ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
      (natDiagGL 2 ![1, p]) (primeRep σ p)
  · intro g hg
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    obtain ⟨i, δ, hδ, heq⟩ :=
      exists_mem_Gamma1_natDiagGL_mul_primeRep hp hσ10 hσ11 hγ
    exact ⟨i, mapGL ℚ δ, Subgroup.mem_map_of_mem _ hδ, heq⟩
  · intro i
    cases i with
    | none =>
      obtain ⟨γ, hγ, heq⟩ :=
        exists_mem_Gamma1_natDiagGL_mul_eq_primeRep_none hp.pos hσ10 hσ11
      exact mem_doubleCoset.mpr ⟨1, one_mem _, mapGL ℚ γ, Subgroup.mem_map_of_mem _ hγ,
        by rw [one_mul, heq]⟩
    | some b =>
      exact mem_doubleCoset.mpr ⟨1, one_mem _, mapGL ℚ (ModularGroup.T ^ (b : ℤ)),
        Subgroup.mem_map_of_mem _ (T_zpow_mem_Gamma1 N _), by
        rw [one_mul, primeRep_some, natDiagGL_mul_mapGL_T_zpow b]⟩

/-- The decomposition of `doubleCoset_natDiagGL_eq_iUnion_rightCosets_of_prime`, read at the
chosen representative `D.out` of `diagCosetGamma1 N p` — the shape the slash-sum machinery of
`HeckeSlash/Independence.lean` consumes. -/
theorem doubleCoset_out_diagCosetGamma1_eq_iUnion_rightCosets_of_prime (hp : p.Prime)
    (hσ10 : σ 1 0 = (N : ℤ)) (hσ11 : σ 1 1 = (p : ℤ)) :
    doubleCoset ((diagCosetGamma1 N p).out : GL (Fin 2) ℚ)
        ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) =
      ⋃ i : Option (Fin p), MulOpposite.op (primeRep σ p i) •
        ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  rw [doubleCoset_out_diagCosetGamma1_eq_doubleCoset_natDiagGL,
    doubleCoset_natDiagGL_eq_iUnion_rightCosets_of_prime hp hσ10 hσ11]

end HeckeRing.GL2

end
