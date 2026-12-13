/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Data.Nat.GCD
import TauCeti.FieldTheory.Finite.Minpoly.BaseChange
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.RingTheory.Adjoin.Polynomial.Basic

/-!
# Base change of a finite field extension along a finite field extension

Let `k ⊆ k'` be finite fields, `q = |k|`, `l = [k' : k]`, `K` a field containing `k'`, and
`P ∈ k[X]` irreducible of degree `m`. Let `L` be a field of degree `m` over `k` with a root `α` of
`P`, and `φ : k' ⊗[k] L →ₐ[k'] K`. Put `x = φ(1 ⊗ α)` and `d = gcd(m, l)`.

For `c : ℕ`, the Frobenius twist `TauCeti.FiniteField.frobeniusTwist φ c` is the `k'`-algebra map
`a ⊗ b ↦ a · φ(1 ⊗ b) ^ q ^ c`; it takes values in `k'(x)`. The `d` twists by `m - i`, `i < d`,
together give a `k'`-algebra isomorphism
`TauCeti.FiniteField.tensorProductAlgEquivPi : k' ⊗[k] L ≃ₐ[k'] (Fin d → k'(x))`. It is onto by
the Chinese remainder theorem, as its components at `1 ⊗ α` have pairwise distinct minimal
polynomials over `k'`, and both sides have dimension `m` over `k'`.

Through these components, the image under `φ` of the norm `∏_{τ ∈ Gal(k'/k)} (τ ⊗ 1) t` is
`∏_{i < d} (frobeniusTwist φ (m - i) t ^ S) ^ q ^ i`, `S = ∑_{j < l / d} q ^ (m j)`
(`TauCeti.FiniteField.map_prod_map_eq_prod_frobeniusTwist`): the `l` ring maps `φ ∘ (τ ⊗ 1)` are
the maps `t ↦ frobeniusTwist φ (m - i) t ^ q ^ (m j + i)`, matched through
`τ = Frob ^ ((m j + i) mod l)` (`Nat.bijective_mul_add_mod`).

## Main results

* `TauCeti.FiniteField.frobeniusTwist`, `TauCeti.FiniteField.frobeniusTwist_tmul`: the Frobenius
  twists of `φ`.
* `TauCeti.FiniteField.map_prod_map_eq_prod_frobeniusTwist`: the norm through the twists.
* `TauCeti.FiniteField.tensorProductAlgEquivPi`,
  `TauCeti.FiniteField.coe_tensorProductAlgEquivPi_apply`: the isomorphism
  `k' ⊗[k] L ≃ₐ[k'] (Fin d → k'(x))`.
-/

public section

open Module Polynomial IntermediateField
open scoped TensorProduct

namespace TauCeti.FiniteField

attribute [local instance low] Fintype.ofFinite

variable {k k' K L : Type*} [Field k] [Field k'] [Algebra k k'] [Field K] [Algebra k K]
  [Algebra k' K] [IsScalarTower k k' K] [Field L] [Algebra k L]

/-- The Frobenius twist `a ⊗ b ↦ a · φ(1 ⊗ b) ^ q ^ c` of `φ : k' ⊗[k] L →ₐ[k'] K`, `q = |k|`. -/
noncomputable def frobeniusTwist [Fintype k] (φ : k' ⊗[k] L →ₐ[k'] K) (c : ℕ) :
    k' ⊗[k] L →ₐ[k'] K :=
  Algebra.TensorProduct.lift (Algebra.ofId k' K)
    ((FiniteField.frobeniusAlgHom k K ^ c).comp
      ((φ.restrictScalars k).comp Algebra.TensorProduct.includeRight))
    fun _ _ ↦ Commute.all _ _

/-- The Frobenius twist on pure tensors: `a ⊗ b ↦ a · φ(1 ⊗ b) ^ q ^ c`. -/
theorem frobeniusTwist_tmul [Fintype k] (φ : k' ⊗[k] L →ₐ[k'] K) (c : ℕ) (a : k') (b : L) :
    frobeniusTwist φ c (a ⊗ₜ b) = algebraMap k' K a * φ (1 ⊗ₜ b) ^ Fintype.card k ^ c := by
  simp [frobeniusTwist, FiniteField.coe_frobeniusAlgHom, pow_iterate]

/-- The `l` ring maps `φ ∘ (τ ⊗ 1)` are the `q ^ (n j + i)`-th powers of the twist by `n - i`,
for `τ` the `(n j + i) mod l`-th power of the Frobenius. -/
private theorem map_frobenius_pow_eq [Fintype k] [Finite k'] [Finite L] {n : ℕ}
    (hn : finrank k L = n) (φ : k' ⊗[k] L →ₐ[k'] K) {i j : ℕ} (hi : i ≤ n) (t : k' ⊗[k] L) :
    φ (Algebra.TensorProduct.map
        ((FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ ((n * j + i) % finrank k k')).toAlgHom)
        (AlgHom.id k L) t) =
      frobeniusTwist φ (n - i) t ^ Fintype.card k ^ (n * j + i) := by
  set c := n * j + i
  let g : k' ⊗[k] L →ₐ[k] K := (φ.restrictScalars k).comp (Algebra.TensorProduct.map
    ((FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ (c % finrank k k')).toAlgHom)
      (AlgHom.id k L))
  let h : k' ⊗[k] L →ₐ[k] K :=
    (FiniteField.frobeniusAlgHom k K ^ c).comp ((frobeniusTwist φ (n - i)).restrictScalars k)
  have hgh : g = h := by
    refine Algebra.TensorProduct.ext' fun a b ↦ ?_
    have hb : (φ (1 ⊗ₜ b) ^ Fintype.card k ^ (n - i)) ^ Fintype.card k ^ c = φ (1 ⊗ₜ b) := by
      have hexp : n - i + c = n * (j + 1) := by simp only [c]; rw [mul_add_one]; omega
      rw [← pow_mul, ← pow_add, hexp, pow_mul, ← hn,
        ← Module.card_eq_pow_finrank (K := k) (V := L), ← map_pow,
        Algebra.TensorProduct.tmul_pow, one_pow, FiniteField.pow_card_pow]
    have ha : (FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ (c % finrank k k')) a =
        a ^ Fintype.card k ^ c := by
      rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k k', pow_mod_orderOf,
        AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
    simp only [g, h, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.toAlgHom_apply, ha,
      AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, frobeniusTwist_tmul]
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, Algebra.smul_def, mul_pow, ← map_pow, hb]
  refine (DFunLike.congr_fun hgh t).trans ?_
  simp [h, FiniteField.coe_frobeniusAlgHom, pow_iterate]

/-- **The norm through the Frobenius twists.** With `d = gcd(n, l)` and
`S = ∑_{j < l / d} q ^ (n j)`, `φ(∏_τ (τ ⊗ 1) t) = ∏_{i < d} (φ_i(t) ^ S) ^ q ^ i`, where
`φ_i = frobeniusTwist φ (n - i)`. -/
theorem map_prod_map_eq_prod_frobeniusTwist [Fintype k] [Finite k'] [Finite L] {n : ℕ}
    (hn : finrank k L = n) (φ : k' ⊗[k] L →ₐ[k'] K) (t : k' ⊗[k] L) :
    φ (∏ τ : k' ≃ₐ[k] k', Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t) =
      ∏ i : Fin (Nat.gcd n (finrank k k')),
        (frobeniusTwist φ (n - i) t ^ ∑ j ∈ Finset.range (finrank k k' / Nat.gcd n (finrank k k')),
          (Fintype.card k ^ n) ^ j) ^ Fintype.card k ^ (i : ℕ) := by
  have : Module.Finite k k' := Module.Finite.of_finite
  have : Module.Finite k L := Module.Finite.of_finite
  set l := finrank k k'
  have hl : 0 < l := Module.finrank_pos
  have hn0 : 0 < n := hn ▸ Module.finrank_pos
  let F (τ : k' ≃ₐ[k] k') : K := φ (Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t)
  rw [map_prod, ← Fintype.prod_bijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
      k k') (fun r ↦ F (FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ (r : ℕ))) F fun _ ↦ rfl,
    ← Fintype.prod_bijective _ (Nat.bijective_mul_add_mod (m := n) hl) _ _ fun _ ↦ rfl,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : (i : ℕ) ≤ n := (i.isLt.trans_le (Nat.gcd_le_left l hn0)).le
  rw [← pow_mul, Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  refine (map_frobenius_pow_eq hn φ hi t).trans ?_
  rw [← pow_mul, ← pow_add]

/-- `φ(1 ⊗ α)` is a root of every polynomial over `k` that vanishes at `α`. -/
theorem aeval_map_one_tmul_eq_zero {P : k[X]}
    (φ : k' ⊗[k] L →ₐ[k'] K) {α : L} (hα : aeval α P = 0) : aeval (φ (1 ⊗ₜ α)) P = 0 :=
  (aeval_algHom_apply ((φ.restrictScalars k).comp Algebra.TensorProduct.includeRight) α P).trans
    (by rw [hα, map_zero])

/-- `φ(1 ⊗ α)` is integral over `k'` when `α` is a root of a nonzero polynomial over `k`. -/
theorem isIntegral_map_one_tmul {P : k[X]} (hP : P ≠ 0) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L}
    (hα : aeval α P = 0) : IsIntegral k' (φ (1 ⊗ₜ α)) :=
  (IsAlgebraic.isIntegral ⟨P, hP, aeval_map_one_tmul_eq_zero φ hα⟩).tower_top

/-- The Frobenius twists of `φ` take values in `k'(x)`, `x = φ(1 ⊗ α)`. -/
theorem frobeniusTwist_mem_adjoin [Fintype k] [Finite L] {P : k[X]} (hP : Irreducible P)
    (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L} (hα : aeval α P = 0)
    (c : ℕ) (t : k' ⊗[k] L) : frobeniusTwist φ c t ∈ k'⟮φ (1 ⊗ₜ α)⟯ := by
  have : Module.Finite k L := Module.Finite.of_finite
  have hψ (b : L) : φ (1 ⊗ₜ b) ∈ k'⟮φ (1 ⊗ₜ α)⟯ := by
    have hdeg : (minpoly k α).natDegree = P.natDegree := by
      rw [← minpoly.eq_of_irreducible hP hα,
        natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hP.ne_zero))]
    have hb : b ∈ Algebra.adjoin k {α} :=
      (TauCeti.Algebra.adjoin_singleton_eq_top_iff_minpoly_natDegree_eq α).mpr (hdeg.trans hL.symm)
        ▸ Algebra.mem_top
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
    rw [frobeniusTwist_tmul]
    exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem (hψ b) _)
  | add t u ht hu => rw [map_add]; exact add_mem ht hu

/-- The `k'`-algebra map `k' ⊗ L → k'(x) ^ d`, `t ↦ (frobeniusTwist φ (n - i) t)_{i < d}`. -/
private noncomputable def decomp [Fintype k] [Finite L] {P : k[X]} (hP : Irreducible P)
    (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L} (hα : aeval α P = 0) :
    k' ⊗[k] L →ₐ[k'] (Fin (Nat.gcd P.natDegree (finrank k k')) → k'⟮φ (1 ⊗ₜ α)⟯) :=
  AlgHom.pi fun i ↦ (frobeniusTwist φ (P.natDegree - i)).codRestrict
    (k'⟮φ (1 ⊗ₜ α)⟯).toSubalgebra (frobeniusTwist_mem_adjoin hP hL φ hα _)

private theorem coe_decomp_apply [Fintype k] [Finite L] {P : k[X]} (hP : Irreducible P)
    (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L} (hα : aeval α P = 0)
    (t : k' ⊗[k] L) (i : Fin (Nat.gcd P.natDegree (finrank k k'))) :
    (decomp hP hL φ hα t i : K) = frobeniusTwist φ (P.natDegree - i) t :=
  rfl

omit [Algebra k K] [IsScalarTower k k' K] in
/-- `x = φ(1 ⊗ α)` is fixed by the `q ^ deg P`-th power map. -/
private theorem map_one_tmul_pow_card_pow [Fintype k] [Finite L] {P : k[X]}
    (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) (α : L) :
    φ (1 ⊗ₜ α) ^ Fintype.card k ^ P.natDegree = φ (1 ⊗ₜ α) := by
  rw [← map_pow, Algebra.TensorProduct.tmul_pow, one_pow, ← hL,
    ← Module.card_eq_pow_finrank (K := k) (V := L), FiniteField.pow_card]

/-- The `i`-th component of `decomp` at `1 ⊗ α` is `x ^ q ^ (deg P - i)`, `x = φ(1 ⊗ α)`. -/
private theorem coe_decomp_one_tmul [Fintype k] [Finite L] {P : k[X]} (hP : Irreducible P)
    (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L} (hα : aeval α P = 0)
    (i : Fin (Nat.gcd P.natDegree (finrank k k'))) :
    (decomp hP hL φ hα (1 ⊗ₜ α) i : K) = φ (1 ⊗ₜ α) ^ Fintype.card k ^ (P.natDegree - i) := by
  simp [coe_decomp_apply, frobeniusTwist_tmul]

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
    TauCeti.FiniteField.aeval_pow_card_pow_eq_zero (aeval_map_one_tmul_eq_zero φ hα) _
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

/-- **Chinese remainder theorem for `decomp`.** Every vector of `k'(x) ^ d` supported at one
place is in the range of `decomp`. -/
private theorem exists_decomp_eq_single [Fintype k] [Finite k'] [Finite L] {P : k[X]}
    (hP : Irreducible P) (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L}
    (hα : aeval α P = 0) (i₀ : Fin (Nat.gcd P.natDegree (finrank k k')))
    (z : k'⟮φ (1 ⊗ₜ α)⟯) : ∃ t, decomp hP hL φ hα t = Pi.single i₀ z := by
  have : Module.Finite k L := Module.Finite.of_finite
  set e := decomp hP hL φ hα
  have hint := isIntegral_map_one_tmul hP.ne_zero φ hα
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
      ← pow_add, Nat.sub_add_cancel (i₀.isLt.trans_le hdm).le, map_one_tmul_pow_card_pow hL]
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

/-- The map `decomp` is an isomorphism: it is onto (`exists_decomp_eq_single`), and both sides
have dimension `deg P` over `k'`. -/
private theorem bijective_decomp [Fintype k] [Finite k'] [Finite L] {P : k[X]}
    (hP : Irreducible P) (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L}
    (hα : aeval α P = 0) : Function.Bijective (decomp hP hL φ hα) := by
  have : Module.Finite k L := Module.Finite.of_finite
  set x := φ (1 ⊗ₜ α)
  have hint := isIntegral_map_one_tmul hP.ne_zero φ hα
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
      Fintype.card_fin, smul_eq_mul, adjoin.finrank hint,
      hP.natDegree_minpoly_baseChange (aeval_map_one_tmul_eq_zero φ hα), hL,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
    (f := (decomp hP hL φ hα).toLinearMap)).mpr hsurj

/-- **The decomposition of `k' ⊗[k] L`.** For finite fields `k ⊆ k'` and `L` of degree
`m = deg P` over `k` generated by a root `α` of the irreducible `P ∈ k[X]`, and
`φ : k' ⊗[k] L →ₐ[k'] K`, the Frobenius twists `frobeniusTwist φ (m - i)`, `i < gcd(m, [k' : k])`,
give a `k'`-algebra isomorphism of `k' ⊗[k] L` with `gcd(m, [k' : k])` copies of `k'(φ(1 ⊗ α))`. -/
noncomputable def tensorProductAlgEquivPi [Fintype k] [Finite k'] [Finite L] {P : k[X]}
    (hP : Irreducible P) (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L}
    (hα : aeval α P = 0) :
    k' ⊗[k] L ≃ₐ[k'] (Fin (Nat.gcd P.natDegree (finrank k k')) → k'⟮φ (1 ⊗ₜ α)⟯) :=
  AlgEquiv.ofBijective (decomp hP hL φ hα) (bijective_decomp hP hL φ hα)

/-- The `i`-th component of `tensorProductAlgEquivPi` is the twist `frobeniusTwist φ (m - i)`. -/
theorem coe_tensorProductAlgEquivPi_apply [Fintype k] [Finite k'] [Finite L] {P : k[X]}
    (hP : Irreducible P) (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L}
    (hα : aeval α P = 0) (t : k' ⊗[k] L) (i : Fin (Nat.gcd P.natDegree (finrank k k'))) :
    (tensorProductAlgEquivPi hP hL φ hα t i : K) = frobeniusTwist φ (P.natDegree - i) t := by
  rw [tensorProductAlgEquivPi, AlgEquiv.ofBijective_apply, coe_decomp_apply]

end TauCeti.FiniteField
