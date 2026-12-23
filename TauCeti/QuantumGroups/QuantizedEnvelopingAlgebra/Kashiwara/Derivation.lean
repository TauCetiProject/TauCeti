/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Embedding

import TauCeti.QuantumGroups.HalfAlgebra.BosonRelation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.InverseHalves

/-!
# Kashiwara's derivations and the commutator with `eᵢ`

Let `f` be the half algebra of the bicharacter `q^(-(αᵢ, αⱼ))`. Kashiwara's derivation `e'ᵢ` of `f`
is its left skew derivative `halfRemove`. It satisfies the `q`-boson relation

`e'ᵢ(θⱼ x) = δᵢⱼ x + qᵢ^(-aᵢⱼ) θⱼ e'ᵢ(x)`,

which determines it together with `e'ᵢ(1) = 0`. Write `e''ᵢ` for the right skew derivative followed
by the scaling `θⱼ ↦ qᵢ^(aᵢⱼ) θⱼ`. Under Kashiwara's embedding `κ : f → U`, `θᵢ ↦ fᵢ = Fᵢ Kᵢ`, the
two operators describe the commutator with `eᵢ = Kᵢ⁻¹ Eᵢ`:

`eᵢ κ(x) - κ(x) eᵢ = (Kᵢ κ(e''ᵢ x) - Kᵢ⁻¹ κ(e'ᵢ x)) / (qᵢ - qᵢ⁻¹)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.halfRemove_cartanBraiding_inv_generator_mul`: the `q`-boson
  relation.
* `TauCeti.QuantizedEnvelopingAlgebra.existsUnique_linearMap_generator_mul`: existence and
  uniqueness of `e'ᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.k_mul_kashiwaraEmbedding_mul_k_neg`: conjugation by `K_y`.
* `normalizedE_mul_kashiwaraEmbedding_sub_kashiwaraEmbedding_mul_normalizedE`, in the same
  namespace: the commutator.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), §1.
* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §3.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

local notation "χ'" => cartanBraiding D q⁻¹
local notation "hχ'" => cartanBraiding_symm D q⁻¹

/-! ### The boson relation -/

omit [DecidableEq ι] in
private theorem cartanBraiding_inv_eq (i j : ι) :
    cartanBraiding D q⁻¹ i j = (q ^ D.symmetrizer i) ^ (-D.cartan i j) := by
  rw [cartanBraiding_apply, inv_pow, inv_zpow']

/-- **The `q`-boson relation** `e'ᵢ(θⱼ x) = δᵢⱼ x + qᵢ^(-aᵢⱼ) θⱼ e'ᵢ(x)`. -/
theorem halfRemove_cartanBraiding_inv_generator_mul (i j : ι) (x : Half χ' hχ') :
    halfRemove χ' hχ' i (halfGenerator χ' hχ' j * x) =
      (if i = j then x else 0) +
        (q ^ D.symmetrizer i) ^ (-D.cartan i j) •
          (halfGenerator χ' hχ' j * halfRemove χ' hχ' i x) := by
  rw [halfRemove_generator_mul, cartanBraiding_inv_eq]

/-- **Kashiwara's derivation `e'ᵢ`**: there is exactly one linear map of `f` that vanishes at `1`
and satisfies the `q`-boson relation. It is `halfRemove`. -/
theorem existsUnique_linearMap_generator_mul (i : ι) :
    ∃! g : Half χ' hχ' →ₗ[K] Half χ' hχ', g 1 = 0 ∧
      ∀ j x, g (halfGenerator χ' hχ' j * x) = (if i = j then x else 0) +
        (q ^ D.symmetrizer i) ^ (-D.cartan i j) • (halfGenerator χ' hχ' j * g x) :=
  ⟨(halfRemove χ' hχ' i).toLinearMap,
    ⟨by simp, fun j x => by simpa using halfRemove_cartanBraiding_inv_generator_mul D q i j x⟩,
    fun _ hg => eq_halfRemove_of_generator_mul hg.1 fun j x => by
      rw [hg.2, cartanBraiding_inv_eq]⟩

/-! ### The commutator with `eᵢ` -/

variable {q} (hq : q ≠ 0)

/-- Conjugating Kashiwara's copy of `f` by `K_y` rescales each generator `θᵢ` by
`q^(-⟨αᵢ, y⟩)`. -/
theorem k_mul_kashiwaraEmbedding_mul_k_neg (y : Y) (x : Half χ' hχ') :
    k D q y * kashiwaraEmbedding D hq x * k D q (-y) =
      kashiwaraEmbedding D hq
        (halfScale χ' hχ' (fun i => q ^ (-D.pairing (D.root i) y)) x) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ' hχ' x
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 i => simp [k_mul_normalizedF_mul_k_neg]
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, map_mul, ← ha, ← hb]
    simp only [mul_assoc]
    rw [← mul_assoc (k D q (-y)) (k D q y), k_neg_mul_k, one_mul]
  | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]

/-- **The commutator of `eᵢ` with Kashiwara's copy of `f`**:
`eᵢ κ(x) - κ(x) eᵢ = (Kᵢ κ(e''ᵢ x) - Kᵢ⁻¹ κ(e'ᵢ x)) / (qᵢ - qᵢ⁻¹)`, where `e'ᵢ` is the left skew
derivative and `e''ᵢ` is the right skew derivative followed by `θⱼ ↦ qᵢ^(aᵢⱼ) θⱼ`. -/
theorem normalizedE_mul_kashiwaraEmbedding_sub_kashiwaraEmbedding_mul_normalizedE (i : ι)
    (x : Half χ' hχ') :
    normalizedE D q i * kashiwaraEmbedding D hq x - kashiwaraEmbedding D hq x * normalizedE D q i =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (simpleK D q i * kashiwaraEmbedding D hq
            (halfScale χ' hχ' (cartanBraiding D q i) (halfRemoveRight χ' hχ' i x)) -
          simpleKInv D q i * kashiwaraEmbedding D hq (halfRemove χ' hχ' i x)) := by
  have hκ (z) : kashiwaraEquiv D q (negativeHalfInv D hq z) = kashiwaraEmbedding D hq z := by
    rw [kashiwaraEmbedding_apply, negativeHalfInv_apply]
  have hK (z) : simpleK D q i *
      kashiwaraEmbedding D hq (halfScale χ' hχ' (cartanBraiding D q i) z) =
        kashiwaraEmbedding D hq z * simpleK D q i := by
    have h : (fun j => q ^ (-D.pairing (D.root j) (D.simpleTorus i))) *
        cartanBraiding D q i = 1 := funext fun j => by
      rw [Pi.mul_apply, Pi.one_apply, D.pairing_root_simpleTorus_comm,
        D.pairing_root_simpleTorus, cartanBraiding_apply, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
    have h' := k_mul_kashiwaraEmbedding_mul_k_neg D hq (D.simpleTorus i)
      (halfScale χ' hχ' (cartanBraiding D q i) z)
    rw [← AlgHom.comp_apply (halfScale _ _ _), halfScale_comp_halfScale, h, halfScale_one,
      AlgHom.id_apply] at h'
    rw [← h', simpleK_def, mul_assoc _ (k D q (-_)), k_neg_mul_k, mul_one]
  have h := congrArg (kashiwaraEquiv D q) (e_mul_negativeHalfInv hq i x)
  simp only [map_add, map_sub, map_mul, map_smul, kashiwaraEquiv_e, kashiwaraEquiv_simpleK,
    kashiwaraEquiv_simpleKInv, hκ] at h
  rw [hK, h, add_sub_cancel_left]

end TauCeti.QuantizedEnvelopingAlgebra
