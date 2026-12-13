/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.BaseChange
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Product
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.Adjoin.PowerBasis
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic

/-!
# The torus identity for a base-changed label character

Let `k ⊆ k'` be finite fields, `q = |k|`, `l = [k' : k]`, `K ⊇ k'` a field with a multiplicative
character `T`, and `P ∈ k[X]` irreducible of degree `m` with `P(0) ≠ 0`. Let `L` be a field of
degree `m` over `k` with a root `α` of `P`, and `φ : k' ⊗[k] L →ₐ[k'] K`. With `x = φ(1 ⊗ α)` and
`θ = θ_x` the character `T.thetaChar (q ^ m - 1) x`, this file proves the identity, for every class
function `Y` on the matrices over `k'`,

```text
⟨(-1)^m · Ξ_{P'} · μ, Y⟩_m = 𝔼_{t ∈ (k' ⊗ L)ˣ} conj (θ (φ (∏_{τ ∈ Gal(k'/k)} (τ ⊗ 1) t))) · Y(t·),
```

where `P'` is the image of `P` in `k'[X]` and `Ξ_{P'}` its label character over `k'`
(`TauCeti.HallAlgebra.rankInner_labelChar_map_fun_mul_moebius_eq_expect`). This is the inner
product formula under which the character of `GL_m(k') ⋊ Gal(k'/k)` induced from the torus
`(k' ⊗ L)ˣ` (`TauCeti.HallAlgebra.exists_torus_induced_descendsTo`) descends over `k'` to
`(-1)^m · Ξ_{P'} · μ`; it is the step of the Shintani lift of label characters in prime degree
that identifies the descent over the larger field.

## Proof

Put `d = gcd(m, l)`. Over `k'`, `P'` is the product of the `d` minimal polynomials of the
`x ^ q ^ i`, `i < d`, and the Green function of the `i`-th factor is attached to the character
`z ↦ θ(z ^ S) ^ q ^ i`, `S = ∑_{j < l / d} q ^ (m j)`
(`TauCeti.HallAlgebra.labelChar_map_eq_prod_greenTau_minpoly_pow_card_pow`,
`TauCeti.HallAlgebra.greenTau_minpoly_pow_card_pow`). So the product torus identity
(`TauCeti.HallAlgebra.rankInner_prod_rankPart_greenCuspidal_fun_mul_moebius`) writes the left side
as a mean over `d` copies of the units of the field `E = k'(x) ⊆ K`, of degree `m / d` over `k'`.

The `k'`-algebra map `e : k' ⊗ L → E ^ d`, `a ⊗ b ↦ (a · ψ(b) ^ q ^ (m - i))_i` with
`ψ(b) = φ(1 ⊗ b)`, is surjective by the Chinese remainder theorem, as its components at `1 ⊗ α`
have pairwise distinct minimal polynomials over `k'`; both sides having dimension `m`, it is an
isomorphism, so it preserves similarity classes. The norm matches the characters: the `l` ring
maps `φ ∘ (τ ⊗ 1)` from `k' ⊗ L` to `K` are the maps `t ↦ e(t)_i ^ q ^ (m j + i)`, `i < d`,
`j < l / d`, matched through `τ = Frob ^ ((m j + i) mod l)`. Hence
`φ(∏_τ (τ ⊗ 1) t) = ∏_i (e(t)_i ^ S) ^ q ^ i`.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan **28** (1976), 396–414.
* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. **80**
  (1955), 402–447.
-/

public section

open Module Polynomial TauCeti.SimilarityClass
open scoped BigOperators ComplexConjugate TensorProduct

namespace TauCeti.HallAlgebra

attribute [local instance low] Fintype.ofFinite

/-- The pairs `(i, j)` with `i < gcd(m, l)` and `j < l / gcd(m, l)` are in bijection with the
residues modulo `l` through `(i, j) ↦ (m j + i) mod l`. -/
private theorem bijective_mul_add_mod {m l : ℕ} (hl : 0 < l) :
    Function.Bijective fun p : Fin (Nat.gcd m l) × Fin (l / Nat.gcd m l) ↦
      (⟨(m * p.2.val + p.1.val) % l, Nat.mod_lt _ hl⟩ : Fin l) := by
  set d := Nat.gcd m l
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h : m * j + i ≡ m * j' + i' [MOD l] := congrArg Fin.val h
    have hd : m * j + i ≡ m * j' + i' [MOD d] := h.of_dvd (Nat.gcd_dvd_right m l)
    have hm (n : ℕ) : m * n ≡ 0 [MOD d] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left m l) n)
    have hi : (i : ℕ) = i' :=
      Nat.ModEq.eq_of_lt_of_lt (((hm j).trans (hm j').symm).add_left_cancel hd) i.isLt i'.isLt
    rw [hi] at h
    have hj := (Nat.ModEq.add_right_cancel' _ h).cancel_left_div_gcd hl
    rw [Nat.gcd_comm] at hj
    exact Prod.ext (Fin.ext hi) (Fin.ext (Nat.ModEq.eq_of_lt_of_lt hj j.isLt j'.isLt))
  · simp [d, Nat.mul_div_cancel' (Nat.gcd_dvd_right m l)]

section Decomposition

variable {k k' K L : Type*} [Field k] [Field k'] [Algebra k k'] [Field K] [Algebra k K]
  [Algebra k' K] [IsScalarTower k k' K] [Field L] [Algebra k L]

/-- In `k'` of degree `l` over `k`, raising to the power `q ^ c` depends on `c` modulo `l`. -/
private theorem pow_card_pow_mod_finrank [Fintype k] [Finite k'] (a : k') (c : ℕ) :
    a ^ Fintype.card k ^ (c % finrank k k') = a ^ Fintype.card k ^ c := by
  conv_rhs => rw [← Nat.div_add_mod c (finrank k k'), pow_add, pow_mul, pow_mul,
    ← Module.card_eq_pow_finrank (K := k) (V := k'), FiniteField.pow_card_pow]

omit [Field k'] [Algebra k k'] [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K] in
open IntermediateField in
/-- A root of an irreducible polynomial of degree `[L : k]` generates `L`. -/
private theorem adjoin_singleton_eq_top [Finite L] {P : k[X]} (hP : Irreducible P)
    (hL : finrank k L = P.natDegree) {α : L} (hα : aeval α P = 0) :
    Algebra.adjoin k {α} = ⊤ := by
  have : FiniteDimensional k L := Module.Finite.of_finite
  have hint : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  have hdeg : (minpoly k α).natDegree = P.natDegree := by
    rw [← minpoly.eq_of_irreducible hP hα,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hP.ne_zero))]
  have htop : k⟮α⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top (by
    rw [IntermediateField.adjoin.finrank hint, hdeg, IntermediateField.finrank_top', hL])
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, htop,
    IntermediateField.top_toSubalgebra]

/-- The `k'`-algebra map `a ⊗ b ↦ a · φ(1 ⊗ b) ^ q ^ c` from `k' ⊗ L` to `K`. -/
private noncomputable def frobComp [Fintype k] (φ : k' ⊗[k] L →ₐ[k'] K) (c : ℕ) :
    k' ⊗[k] L →ₐ[k'] K :=
  Algebra.TensorProduct.lift (Algebra.ofId k' K)
    ((FiniteField.frobeniusAlgHom k K ^ c).comp
      ((φ.restrictScalars k).comp Algebra.TensorProduct.includeRight))
    fun _ _ ↦ Commute.all _ _

private theorem frobComp_tmul [Fintype k] (φ : k' ⊗[k] L →ₐ[k'] K) (c : ℕ) (a : k') (b : L) :
    frobComp φ c (a ⊗ₜ b) = algebraMap k' K a * φ (1 ⊗ₜ b) ^ Fintype.card k ^ c := by
  simp [frobComp, FiniteField.coe_frobeniusAlgHom, pow_iterate]

omit [Algebra k K] [IsScalarTower k k' K] in
private theorem tmul_eq (φ : k' ⊗[k] L →ₐ[k'] K) (a : k') (b : L) :
    φ (a ⊗ₜ b) = algebraMap k' K a * φ (1 ⊗ₜ b) := by
  rw [← φ.commutes, ← map_mul, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- The `l` ring maps `φ ∘ (τ ⊗ 1)` are the `q ^ (n j + i)`-th powers of the `i`-th component,
for `τ` the `(n j + i) mod l`-th power of the Frobenius. -/
private theorem map_frobenius_pow_eq [Fintype k] [Finite k'] [Finite L] {n : ℕ}
    (hn : finrank k L = n) (φ : k' ⊗[k] L →ₐ[k'] K) {i j : ℕ} (hi : i ≤ n) (t : k' ⊗[k] L) :
    φ (Algebra.TensorProduct.map
        ((FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ ((n * j + i) % finrank k k')).toAlgHom)
        (AlgHom.id k L) t) =
      frobComp φ (n - i) t ^ Fintype.card k ^ (n * j + i) := by
  set c := n * j + i
  let g : k' ⊗[k] L →ₐ[k] K := (φ.restrictScalars k).comp (Algebra.TensorProduct.map
    ((FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ (c % finrank k k')).toAlgHom)
      (AlgHom.id k L))
  let h : k' ⊗[k] L →ₐ[k] K :=
    (FiniteField.frobeniusAlgHom k K ^ c).comp ((frobComp φ (n - i)).restrictScalars k)
  have hgh : g = h := by
    refine Algebra.TensorProduct.ext' fun a b ↦ ?_
    have hb : (φ (1 ⊗ₜ b) ^ Fintype.card k ^ (n - i)) ^ Fintype.card k ^ c = φ (1 ⊗ₜ b) := by
      have hexp : n - i + c = n * (j + 1) := by simp only [c]; rw [mul_add_one]; omega
      rw [← pow_mul, ← pow_add, hexp, pow_mul, ← hn,
        ← Module.card_eq_pow_finrank (K := k) (V := L), ← map_pow,
        Algebra.TensorProduct.tmul_pow, one_pow, FiniteField.pow_card_pow]
    have ha : (FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ (c % finrank k k')) a =
        a ^ Fintype.card k ^ c := by
      rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
      exact pow_card_pow_mod_finrank a c
    simp only [g, h, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.toAlgHom_apply, ha,
      AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, frobComp_tmul]
    rw [tmul_eq, mul_pow, ← map_pow, hb]
  refine (DFunLike.congr_fun hgh t).trans ?_
  simp [h, FiniteField.coe_frobeniusAlgHom, pow_iterate]

/-- **The norm through the components.** With `d = gcd(n, l)` and `S = ∑_{j < l / d} q ^ (n j)`,
`φ(∏_τ (τ ⊗ 1) t) = ∏_{i < d} (φ_i(t) ^ S) ^ q ^ i`, where `φ_i = frobComp φ (n - i)`. -/
private theorem map_prod_map_eq_prod [Fintype k] [Finite k'] [Finite L] {n : ℕ}
    (hn : finrank k L = n) (φ : k' ⊗[k] L →ₐ[k'] K) (t : k' ⊗[k] L) :
    φ (∏ τ : k' ≃ₐ[k] k', Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t) =
      ∏ i : Fin (Nat.gcd n (finrank k k')),
        (frobComp φ (n - i) t ^ ∑ j ∈ Finset.range (finrank k k' / Nat.gcd n (finrank k k')),
          (Fintype.card k ^ n) ^ j) ^ Fintype.card k ^ (i : ℕ) := by
  have : Module.Finite k k' := Module.Finite.of_finite
  have : Module.Finite k L := Module.Finite.of_finite
  set l := finrank k k'
  have hl : 0 < l := Module.finrank_pos
  have hn0 : 0 < n := hn ▸ Module.finrank_pos
  let F (τ : k' ≃ₐ[k] k') : K := φ (Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t)
  rw [map_prod, ← Fintype.prod_bijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
      k k') (fun r ↦ F (FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ (r : ℕ))) F fun _ ↦ rfl,
    ← Fintype.prod_bijective _ (bijective_mul_add_mod (m := n) hl) _ _ fun _ ↦ rfl,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : (i : ℕ) ≤ n := (i.isLt.trans_le (Nat.gcd_le_left l hn0)).le
  rw [← pow_mul, Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  refine (map_frobenius_pow_eq hn φ hi t).trans ?_
  rw [← pow_mul, ← pow_add]

open IntermediateField in
/-- The components `frobComp φ c` take values in `k'(x)`, `x = φ(1 ⊗ α)`. -/
private theorem frobComp_mem [Fintype k] [Finite L] {P : k[X]} (hP : Irreducible P)
    (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L} (hα : aeval α P = 0)
    (c : ℕ) (t : k' ⊗[k] L) : frobComp φ c t ∈ k'⟮φ (1 ⊗ₜ α)⟯ := by
  have hψ (b : L) : φ (1 ⊗ₜ b) ∈ k'⟮φ (1 ⊗ₜ α)⟯ := by
    have hb : b ∈ Algebra.adjoin k {α} := adjoin_singleton_eq_top hP hL hα ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem b hb => rw [Set.mem_singleton_iff.mp hb]; exact mem_adjoin_simple_self k' _
    | algebraMap r =>
      have h : φ (algebraMap k (k' ⊗[k] L) r) = algebraMap k K r := (φ.restrictScalars k).commutes r
      rw [← Algebra.TensorProduct.algebraMap_apply', h, IsScalarTower.algebraMap_apply k k' K]
      exact IntermediateField.algebraMap_mem _ _
    | add b c _ _ hb hc => rw [TensorProduct.tmul_add, map_add]; exact add_mem hb hc
    | mul b c _ _ hb hc =>
      have h : (1 : k') ⊗ₜ[k] (b * c) = (1 ⊗ₜ b) * (1 ⊗ₜ c) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [h, map_mul]; exact mul_mem hb hc
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [frobComp_tmul]; exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem (hψ b) _)
  | add t u ht hu => rw [map_add]; exact add_mem ht hu

open IntermediateField in
/-- The `k'`-algebra map `k' ⊗ L → k'(x) ^ d`, `t ↦ (frobComp φ (n - i) t)_{i < d}`. -/
private noncomputable def decomp [Fintype k] [Finite L] {P : k[X]} (hP : Irreducible P)
    (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L} (hα : aeval α P = 0) :
    k' ⊗[k] L →ₐ[k'] (Fin (Nat.gcd P.natDegree (finrank k k')) → k'⟮φ (1 ⊗ₜ α)⟯) :=
  AlgHom.pi fun i ↦ (frobComp φ (P.natDegree - i)).codRestrict (k'⟮φ (1 ⊗ₜ α)⟯).toSubalgebra
    (frobComp_mem hP hL φ hα _)

private theorem coe_decomp_apply [Fintype k] [Finite L] {P : k[X]} (hP : Irreducible P)
    (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L} (hα : aeval α P = 0)
    (t : k' ⊗[k] L) (i : Fin (Nat.gcd P.natDegree (finrank k k'))) :
    (decomp hP hL φ hα t i : K) = frobComp φ (P.natDegree - i) t :=
  rfl

/-- `x = φ(1 ⊗ α)` is a root of `P`, fixed by the `q ^ deg P`-th power map. -/
private theorem aeval_map_tmul_eq_zero [Fintype k] [Finite L] {P : k[X]}
    (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L} (hα : aeval α P = 0) :
    aeval (φ (1 ⊗ₜ α)) P = 0 ∧ φ (1 ⊗ₜ α) ^ Fintype.card k ^ P.natDegree = φ (1 ⊗ₜ α) := by
  let ψ : L →ₐ[k] K := (φ.restrictScalars k).comp Algebra.TensorProduct.includeRight
  refine ⟨(aeval_algHom_apply ψ α P).trans (by rw [hα, map_zero]), ?_⟩
  rw [← map_pow, Algebra.TensorProduct.tmul_pow, one_pow, ← hL,
    ← Module.card_eq_pow_finrank (K := k) (V := L), FiniteField.pow_card]

/-- The `i`-th component of `decomp` at `1 ⊗ α` is `x ^ q ^ (deg P - i)`, `x = φ(1 ⊗ α)`. -/
private theorem coe_decomp_one_tmul [Fintype k] [Finite L] {P : k[X]} (hP : Irreducible P)
    (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L} (hα : aeval α P = 0)
    (i : Fin (Nat.gcd P.natDegree (finrank k k'))) :
    (decomp hP hL φ hα (1 ⊗ₜ α) i : K) = φ (1 ⊗ₜ α) ^ Fintype.card k ^ (P.natDegree - i) := by
  simp [coe_decomp_apply, frobComp_tmul]

/-- The components of `decomp` at `1 ⊗ α` have pairwise distinct minimal polynomials over `k'`:
they are Frobenius conjugates of `x` over `k` that are not conjugate over `k'`. -/
private theorem injective_minpoly_decomp [Fintype k] [Finite k'] [Finite L] {P : k[X]}
    (hP : Irreducible P) (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L}
    (hα : aeval α P = 0) :
    Function.Injective fun i ↦ minpoly k' (decomp hP hL φ hα (1 ⊗ₜ α) i) := by
  have : Module.Finite k L := Module.Finite.of_finite
  set x := φ (1 ⊗ₜ α)
  set m := P.natDegree
  set d := Nat.gcd m (finrank k k')
  have hx' : aeval (x ^ Nat.card k ^ (m - (d - 1))) P = 0 :=
    TauCeti.FiniteField.aeval_pow_card_pow_eq_zero (aeval_map_tmul_eq_zero hL φ hα).1 _
  have hdm : d ≤ m := Nat.gcd_le_left _ (hL ▸ Module.finrank_pos)
  have hmin (i : Fin d) : minpoly k' ((x ^ Nat.card k ^ (m - (d - 1))) ^
      Nat.card k ^ ((Fin.rev i : Fin d) : ℕ)) = minpoly k' (decomp hP hL φ hα (1 ⊗ₜ α) i) := by
    have h : m - (d - 1) + (d - (i + 1)) = m - i := by have := i.isLt; omega
    rw [IntermediateField.minpoly_eq, coe_decomp_one_tmul, ← pow_mul, ← pow_add, Fin.val_rev, h,
      Nat.card_eq_fintype_card]
  intro i j hij
  apply Fin.rev_injective
  apply hP.minpoly_pow_card_pow_injective hx'
  dsimp only
  rw [hmin, hmin]
  exact hij

open IntermediateField in
/-- **Chinese remainder theorem for `decomp`.** Every vector of `k'(x) ^ d` supported at one
place is in the range of `decomp`. -/
private theorem exists_decomp_eq_single [Fintype k] [Finite k'] [Finite L] {P : k[X]}
    (hP : Irreducible P) (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L}
    (hα : aeval α P = 0) (i₀ : Fin (Nat.gcd P.natDegree (finrank k k')))
    (z : k'⟮φ (1 ⊗ₜ α)⟯) : ∃ t, decomp hP hL φ hα t = Pi.single i₀ z := by
  have : Module.Finite k L := Module.Finite.of_finite
  set e := decomp hP hL φ hα
  obtain ⟨hx, hxq⟩ := aeval_map_tmul_eq_zero hL φ hα
  have hint : IsIntegral k' (φ (1 ⊗ₜ α)) := (IsAlgebraic.isIntegral ⟨P, hP.ne_zero, hx⟩).tower_top
  have : FiniteDimensional k' k'⟮φ (1 ⊗ₜ α)⟯ := adjoin.finiteDimensional hint
  set y := fun i ↦ e (1 ⊗ₜ α) i
  have hintE (i) : IsIntegral k' (y i) := Algebra.IsIntegral.isIntegral _
  have he (i) (f : k'[X]) : e (aeval (1 ⊗ₜ α) f) i = aeval (y i) f :=
    (aeval_algHom_apply ((Pi.evalAlgHom k' (fun _ ↦ k'⟮φ (1 ⊗ₜ α)⟯) i).comp e) (1 ⊗ₜ α) f).symm
  have hy_pow : y i₀ ^ Fintype.card k ^ (i₀ : ℕ) = AdjoinSimple.gen k' (φ (1 ⊗ₜ α)) := by
    have hdm : Nat.gcd P.natDegree (finrank k k') ≤ P.natDegree :=
      Nat.gcd_le_left _ (hL ▸ Module.finrank_pos)
    refine Subtype.ext ?_
    rw [IntermediateField.coe_pow, coe_decomp_one_tmul, AdjoinSimple.coe_gen, ← pow_mul,
      ← pow_add, Nat.sub_add_cancel (i₀.isLt.trans_le hdm).le, hxq]
  -- `h` vanishes at the other components and not at `y i₀`.
  set h : k'[X] := ∏ i ∈ Finset.univ.erase i₀, minpoly k' (y i)
  have hh0 : aeval (y i₀) h ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi h0 ↦ (Finset.mem_erase.mp hi).1
      (injective_minpoly_decomp hP hL φ hα ?_)
    exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (hintE i)) h0
      (minpoly.monic (hintE i))
  obtain ⟨g, -, hg⟩ := (adjoin.powerBasis hint).exists_eq_aeval (z / aeval (y i₀) h)
  refine ⟨aeval (1 ⊗ₜ α) (g.comp (X ^ Fintype.card k ^ (i₀ : ℕ)) * h), funext fun i ↦ ?_⟩
  rw [he]
  by_cases hi : i = i₀
  · subst hi
    rw [Pi.single_eq_same, map_mul, aeval_comp, map_pow, aeval_X, hy_pow,
      ← adjoin.powerBasis_gen hint, ← hg, div_mul_cancel₀ _ hh0]
  · rw [Pi.single_eq_of_ne hi, map_mul, map_prod, Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) (minpoly.aeval k' (y i)), mul_zero]

open IntermediateField in
/-- The map `decomp` is an isomorphism: it is onto (`exists_decomp_eq_single`), and both sides
have dimension `deg P` over `k'`. -/
private theorem bijective_decomp [Fintype k] [Finite k'] [Finite L] {P : k[X]}
    (hP : Irreducible P) (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L}
    (hα : aeval α P = 0) : Function.Bijective (decomp hP hL φ hα) := by
  have : Module.Finite k L := Module.Finite.of_finite
  set x := φ (1 ⊗ₜ α)
  have hx := (aeval_map_tmul_eq_zero hL φ hα).1
  have hint : IsIntegral k' x := (IsAlgebraic.isIntegral ⟨P, hP.ne_zero, hx⟩).tower_top
  have : FiniteDimensional k' k'⟮x⟯ := adjoin.finiteDimensional hint
  have hsurj : Function.Surjective (decomp hP hL φ hα) := by
    intro w
    choose t ht using exists_decomp_eq_single hP hL φ hα
    refine ⟨∑ i, t i (w i), ?_⟩
    rw [map_sum]
    simp only [ht]
    exact Finset.univ_sum_single w
  refine ⟨?_, hsurj⟩
  have hrank : finrank k' (k' ⊗[k] L) =
      finrank k' (Fin (Nat.gcd P.natDegree (finrank k k')) → k'⟮x⟯) := by
    rw [Module.finrank_baseChange, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, adjoin.finrank hint, hP.natDegree_minpoly_baseChange hx, hL,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
    (f := (decomp hP hL φ hα).toLinearMap)).mpr hsurj

end Decomposition

/-- The pairing of `(-1) ^ m · Ξ_{P'} · μ` with `Y` is that of the product of the Green functions
of the factors of `P'` over `k'` with `Y · μ`. -/
private theorem rankInner_labelChar_map_fun_mul_moebius_eq_prod {k k' K : Type*} [Field k]
    [Finite k] [Field k'] [Fintype k'] [DecidableEq k'] [Algebra k k'] [Field K] [Algebra k K]
    [Algebra k' K] [IsScalarTower k k' K] (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P)
    (hP0 : P.coeff 0 ≠ 0) {x : K} (hx : aeval x P = 0) (Y : HallAlgebra k') :
    rankInner P.natDegree
        (fun c ↦ (-1) ^ P.natDegree * labelChar (k := k') T (P.map (algebraMap k k')) c *
          moebius c) Y =
      rankInner P.natDegree (∏ i : Fin (Nat.gcd P.natDegree (finrank k k')),
        rankPart (P.natDegree / Nat.gcd P.natDegree (finrank k k')) (greenCuspidal (k := k') K
          fun z ↦ T.thetaChar (Nat.card k ^ P.natDegree - 1) x
            (z ^ ∑ j ∈ Finset.range (finrank k k' / Nat.gcd P.natDegree (finrank k k')),
              (Nat.card k ^ P.natDegree) ^ j) ^ (Nat.card k ^ (i : ℕ))))
        (fun c ↦ Y c * moebius c) := by
  rw [labelChar_map_eq_prod_greenTau_minpoly_pow_card_pow T hP hx]
  simp_rw [greenTau_minpoly_pow_card_pow T hP hP0 hx]
  rw [← Finset.smul_prod, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), rankInner_def, rankInner_def]
  refine Finset.expect_congr rfl fun g _ ↦ ?_
  simp only [smul_apply, map_mul, map_pow, map_neg, map_one, conj_moebius]
  ring_nf
  simp

open IntermediateField in
/-- **The torus identity for a base-changed label character.** Let `k ⊆ k'` be finite fields,
`P ∈ k[X]` irreducible of degree `m` with `P(0) ≠ 0`, `L` a field of degree `m` over `k` with a
root `α` of `P`, and `φ : k' ⊗[k] L →ₐ[k'] K`. With `x = φ(1 ⊗ α)` and `θ = θ_x`, the pairing in
rank `m` of `(-1) ^ m · Ξ_{P'} · μ`, `P'` the image of `P` in `k'[X]`, with a class function `Y`
on the matrices over `k'` is the mean over `t ∈ (k' ⊗[k] L)ˣ` of
`conj (θ (φ (∏_{τ ∈ Gal(k'/k)} (τ ⊗ 1) t))) · Y(t·)`. -/
theorem rankInner_labelChar_map_fun_mul_moebius_eq_expect {k k' K L : Type*} [Field k]
    [Finite k] [Field k'] [Fintype k'] [DecidableEq k'] [Algebra k k'] [Field K] [Algebra k K]
    [Algebra k' K] [IsScalarTower k k' K] [Field L] [Finite L] [Algebra k L]
    [Fintype (k' ⊗[k] L)ˣ] (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P)
    (hP0 : P.coeff 0 ≠ 0) (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L}
    (hα : aeval α P = 0) (Y : HallAlgebra k') :
    rankInner P.natDegree
        (fun c ↦ (-1) ^ P.natDegree * labelChar (k := k') T (P.map (algebraMap k k')) c *
          moebius c) Y =
      𝔼 t : (k' ⊗[k] L)ˣ, conj (T.thetaChar (Nat.card k ^ P.natDegree - 1) (φ (1 ⊗ₜ α))
          (φ (∏ τ : k' ≃ₐ[k] k', Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t.val))) *
        Y (ofEnd (Algebra.lmul k' (k' ⊗[k] L) t.val)) := by
  have := Fintype.ofFinite k
  set x := φ (1 ⊗ₜ α)
  set m := P.natDegree
  set d := Nat.gcd m (finrank k k')
  set E := k'⟮x⟯
  have hx := (aeval_map_tmul_eq_zero hL φ hα).1
  have hint : IsIntegral k' x := (IsAlgebraic.isIntegral ⟨P, hP.ne_zero, hx⟩).tower_top
  have : FiniteDimensional k' E := adjoin.finiteDimensional hint
  have : Finite E := Module.finite_of_finite k'
  -- The product torus identity over `k'`, on `d` copies of `E`.
  have hEdeg : finrank k' E = m / d := by
    rw [adjoin.finrank hint, hP.natDegree_minpoly_baseChange hx]
  have hsum : ∑ _i : Fin d, finrank k' E = m := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hEdeg,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have htorus := rankInner_prod_rankPart_greenCuspidal_fun_mul_moebius (k := k')
    (fun _ : Fin d ↦ E) (fun _ ↦ E.val) (fun i z ↦ T.thetaChar (Nat.card k ^ m - 1) x
      (z ^ ∑ j ∈ Finset.range (finrank k k' / d), (Nat.card k ^ m) ^ j) ^ (Nat.card k ^ (i : ℕ)))
    Y
  rw [hsum] at htorus
  simp only [hEdeg] at htorus
  rw [rankInner_labelChar_map_fun_mul_moebius_eq_prod T hP hP0 hx, htorus]
  -- Transport along the isomorphism `k' ⊗[k] L ≃ E ^ d`.
  let eA := AlgEquiv.ofBijective (decomp hP hL φ hα) (bijective_decomp hP hL φ hα)
  let eU : (k' ⊗[k] L)ˣ ≃ (Fin d → Eˣ) :=
    ((Units.mapEquiv eA.toMulEquiv).trans MulEquiv.piUnits).toEquiv
  refine (Finset.expect_equiv eU (fun _ ↦ by simp) fun t _ ↦ ?_).symm
  congr 1
  · rw [← map_prod]
    congr 1
    rw [map_prod_map_eq_prod hL φ, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Nat.card_eq_fintype_card, ← map_pow (T.thetaChar _ x)]
    rfl
  · congr 1
    refine ofEnd_eq_of_apply_eq eA.toLinearEquiv fun a ↦ ?_
    change eA ((t : k' ⊗[k] L) * a) = _
    rw [map_mul]
    rfl

end TauCeti.HallAlgebra
