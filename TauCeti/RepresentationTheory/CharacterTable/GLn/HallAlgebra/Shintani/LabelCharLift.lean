/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Minpoly.AdjoinRootBaseChange
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.TorusLift
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Product

import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Data.Nat.ModEq
import TauCeti.FieldTheory.Finite.Minpoly.BaseChange
import TauCeti.NumberTheory.MulChar.ThetaChar.Basic

/-!
# The torus character of a label descends to the base-changed label character

Let `k ⊆ k'` be finite fields, `q = |k|`, `l = [k' : k]`, `K` a field containing `k'`,
`T : MulChar K ℂ`, and `P ∈ k[X]` irreducible of degree `r` with `P(0) ≠ 0` and a root `x ∈ K`.
Put `θ_x = T.thetaChar (q ^ r - 1) x`, the character with which Green's function `τ_P` is formed.

The main result, `TauCeti.HallAlgebra.exists_character_descendsTo_greenCuspidal_labelChar`, is
a character `Φ` of `E_r = GL_r(k') ⋊ Gal(k'/k)` that descends over `k` to `C_{θ_x} · μ` and over
`k'` to `(-1) ^ r Ξ_{P'} · μ`, where `Ξ_{P'}` is the label character of the image `P'` of `P` in
`k'[X]` and `μ` is the Möbius function of the Hall algebra. It is the character induced from the
norm character of the torus `(k' ⊗_k L)ˣ ⋊ Gal(k'/k)`, `L = k[X]/(P)`
(`TauCeti.HallAlgebra.exists_torus_induced_descendsTo`); what has to be shown is that its
restriction to `GL_r(k')` has the inner products of `(-1) ^ r Ξ_{P'} · μ`.

For this, let `d = gcd(r, l)`. Over `k'` the polynomial `P'` is a unit times the product of the `d`
distinct polynomials `Q_j = minpoly k' (x ^ q ^ j)`, `j < d`, each of degree `r / d`
(`Irreducible.map_eq_C_leadingCoeff_mul_prod_minpoly_pow_card_pow`). Let
`ψ_a = AdjoinRoot.evalTensorPow k' hx a : k' ⊗_k L → K` be the `k'`-algebra map with
`ψ_a (1 ⊗ X) = x ^ q ^ a`. Then:

* the `ψ_{r - j}`, `j < d`, give an isomorphism of `k'`-algebras from `k' ⊗_k L` onto `M ^ d`, with
  `M = k'(x)` (`AdjoinRoot.bijective_evalTensorPi`), so the torus `(k' ⊗_k L)ˣ` is `(Mˣ) ^ d`;
* for a unit `t`, `θ_x (ψ_0 (∏_{τ ∈ Gal(k'/k)} (τ ⊗ 1) t)) = ∏_{j < d} θ_j (ψ_{r - j} t)`, where
  `θ_j = T.thetaChar (|M| - 1) (x ^ q ^ j)` is the character with which `τ_{Q_j}` is formed
  (`TauCeti.HallAlgebra.thetaChar_evalTensorPow_prod_map`). Both sides are products of Frobenius
  powers of the values `θ_x (ψ_{r - j} t)`, and the exponents `j + r i` (`j < d`, `i < l / d`) run
  once through the residues modulo `l` (`Nat.eq_and_eq_of_add_mul_modEq`).

With these, the mean over the torus that `exists_torus_induced_descendsTo` asks for is the mean over
`(Mˣ) ^ d` that the product torus identity for label characters
(`TauCeti.HallAlgebra.rankInner_labelChar_prod_fun_mul_moebius`) computes
(`TauCeti.HallAlgebra.rankInner_neg_one_pow_smul_labelChar_map_eq_expect`).

In Shintani lifting of Green's characters of labels in prime degree, this produces, for each
irreducible factor `P` of a label, a true character of `E_r` lifting `C_{θ_x} · μ` from `k` to
`(-1) ^ r Ξ_{P'} · μ` over `k'`.

## Main results

* `TauCeti.HallAlgebra.thetaChar_evalTensorPow_prod_map`: the character of the norm of a torus unit
  as a product over the factors of `P'`.
* `TauCeti.HallAlgebra.rankInner_neg_one_pow_smul_labelChar_map_eq_expect`: the inner products of
  `(-1) ^ r Ξ_{P'} · μ` as means over the torus `(k' ⊗_k L)ˣ`.
* `TauCeti.HallAlgebra.exists_character_descendsTo_greenCuspidal_labelChar`: the character of `E_r`
  descending to `C_{θ_x} · μ` over `k` and to `(-1) ^ r Ξ_{P'} · μ` over `k'`.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan **28** (1976), 396–414.
* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. **80**
  (1955), 402–447.
* The statement follows `New.exists_isChar_descendsTo_labelChar` in
  `src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean` of the folder `grh` of
  https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
  (Apache 2.0, Copyright 2026 Anthropic PBC), whose proof also matches the Frobenius conjugates of
  the norm with the factors of `P'`; here the torus is identified with `(k'(x)) ^ d` by an explicit
  algebra isomorphism, and the mean over `(k'(x)ˣ) ^ d` is computed by the product torus identity
  already in Tau Ceti.
-/

public section

namespace TauCeti.HallAlgebra

open scoped BigOperators ComplexConjugate IntermediateField TensorProduct
open AdjoinRoot Module Polynomial TauCeti.SimilarityClass

/-- For `d = gcd(r, l)`, the residues `(j + r i) mod l`, for `j < d` and `i < l / d`, run once
through `Fin l`. -/
private theorem bijective_add_mul_mod {r l : ℕ} (hl : 0 < l) :
    Function.Bijective fun p : Fin (r.gcd l) × Fin (l / r.gcd l) ↦
      (⟨((p.1 : ℕ) + r * p.2) % l, Nat.mod_lt _ hl⟩ : Fin l) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p p' h ↦ ?_, ?_⟩
  · have hgcd : r.gcd l = l.gcd r := Nat.gcd_comm r l
    obtain ⟨h1, h2⟩ := Nat.eq_and_eq_of_add_mul_modEq (r := l) (l := r) hl
      (hgcd ▸ p.1.isLt) (hgcd ▸ p'.1.isLt) (hgcd ▸ p.2.isLt) (hgcd ▸ p'.2.isLt)
      (congrArg Fin.val h)
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · simp [Nat.mul_div_cancel' (Nat.gcd_dvd_right r l)]

section NormCharacter

variable {k k' K : Type*} [Field k] [Finite k] [Field k'] [Finite k'] [Algebra k k'] [Field K]
  [Algebra k K] [Algebra k' K] [IsScalarTower k k' K] {P : k[X]} {x : K} (T : MulChar K ℂ)

/-- The character `T.thetaChar ((|k| ^ r) ^ (l / d) - 1) (x ^ |k| ^ j)` at a value of `ψ_a` on a
unit is the product of the Frobenius powers `θ_x (ψ_a t) ^ |k| ^ (j + r i)`, `i < l / d`. -/
private theorem thetaChar_evalTensorPow_eq_prod [Fintype k] (hP : Irreducible P)
    (hP0 : P.coeff 0 ≠ 0) (hx : aeval x P = 0) (t : (k' ⊗[k] AdjoinRoot P)ˣ) (a j : ℕ) :
    T.thetaChar ((Nat.card k ^ P.natDegree) ^ (finrank k k' / P.natDegree.gcd (finrank k k'))
        - 1) (x ^ Nat.card k ^ j) (evalTensorPow k' hx a t.val) =
      ∏ i : Fin (finrank k k' / P.natDegree.gcd (finrank k k')),
        T.thetaChar (Nat.card k ^ P.natDegree - 1) x (evalTensorPow k' hx a t.val) ^
          Fintype.card k ^ (j + P.natDegree * i) := by
  set r := P.natDegree
  set l := finrank k k'
  have hr0 : 0 < r := hP.natDegree_pos
  have hdl : r.gcd l ∣ l := Nat.gcd_dvd_right r l
  have hz0 : evalTensorPow k' hx a t.val ≠ 0 := (t.isUnit.map (evalTensorPow k' hx _)).ne_zero
  have hzroot : evalTensorPow k' hx a t.val ^ ((Nat.card k ^ r) ^ (l / r.gcd l) - 1) = 1 := by
    refine mul_right_cancel₀ hz0 ?_
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2
      (pow_pos (pow_pos Nat.card_pos _) _).ne'), evalTensorPow_pow_eq_self hP hx]
  have hQ : 2 ≤ Nat.card k ^ r := by
    have h1 : 1 < Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    exact h1.trans_le (Nat.le_self_pow hr0.ne' _)
  rw [T.thetaChar_eq_apply_norm_pow hQ (Nat.div_pos (Nat.le_of_dvd finrank_pos hdl)
      (Nat.gcd_pos_of_pos_left _ hr0)).ne' _
    (hP.pow_card_pow_natDegree_sub_one_eq_one hx hP0) hzroot, map_pow, ← pow_mul,
    Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum, Finset.prod_range fun i ↦ _]
  refine Fintype.prod_congr _ _ fun i ↦ ?_
  rw [← pow_mul, ← pow_add, add_comm, Nat.card_eq_fintype_card]

/-- **The character of the norm of a torus unit.** Let `P ∈ k[X]` be irreducible of degree `r`
with `P(0) ≠ 0` and root `x ∈ K`, `l = [k' : k]` and `d = gcd(r, l)`. For a unit `t` of
`k' ⊗_k k[X]/(P)`, the character `θ_x = T.thetaChar (|k| ^ r - 1) x` at `ψ_0` of the norm
`∏_{τ ∈ Gal(k'/k)} (τ ⊗ 1) t` is the product over `j < d` of the characters
`T.thetaChar ((|k| ^ r) ^ (l / d) - 1) (x ^ |k| ^ j)` at `ψ_{r - j} t`. -/
theorem thetaChar_evalTensorPow_prod_map (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0)
    (hx : aeval x P = 0) (t : (k' ⊗[k] AdjoinRoot P)ˣ) :
    T.thetaChar (Nat.card k ^ P.natDegree - 1) x
        (evalTensorPow k' hx 0 (∏ τ : k' ≃ₐ[k] k',
          Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k _) t.val)) =
      ∏ j : Fin (P.natDegree.gcd (finrank k k')),
        T.thetaChar ((Nat.card k ^ P.natDegree) ^ (finrank k k' / P.natDegree.gcd (finrank k k'))
          - 1) (x ^ Nat.card k ^ (j : ℕ)) (evalTensorPow k' hx (P.natDegree - j) t.val) := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite k'
  set r := P.natDegree with hr_def
  set l := finrank k k' with hl_def
  have hr0 : 0 < r := hP.natDegree_pos
  have hl0 : 0 < l := finrank_pos
  have hrhs (j : Fin (r.gcd l)) :=
    thetaChar_evalTensorPow_eq_prod T hP hP0 hx t (r - j) j
  rw [evalTensorPow_zero_prod_map hP hx, map_prod, Fintype.prod_congr _ _ hrhs,
    ← Fintype.prod_prod_type']
  refine (Fintype.prod_bijective _ (bijective_add_mul_mod hl0) _ _ fun p ↦ ?_).symm
  -- The term of `(j, i)` is the term of `s = (j + r i) mod l`: write `j + r i = s + l u`, so that
  -- `ψ_{r - j}(t) ^ |k'| ^ u = ψ_{r - j + l u}(t)`, and `r - j + l u ≡ r l - s` modulo `r`.
  obtain ⟨j, i⟩ := p
  set e := (j : ℕ) + r * i
  have he : e % l + l * (e / l) = e := Nat.mod_add_div e l
  have hs : e % l < l := Nat.mod_lt _ hl0
  dsimp only
  rw [map_pow]
  conv_lhs => rw [← he, pow_add, mul_comm, pow_mul, pow_mul, ← map_pow]
  congr 2
  rw [show Fintype.card k ^ l = Fintype.card k' by
    rw [Module.card_eq_pow_finrank (K := k) (V := k')], evalTensorPow_pow_card_pow]
  refine congrArg (· t.val) (evalTensorPow_congr hP hx (Nat.ModEq.add_right_cancel' (e % l) ?_))
  refine (Nat.modEq_zero_iff_dvd.2 ⟨1 + i, ?_⟩).trans (Nat.modEq_zero_iff_dvd.2 ⟨l, ?_⟩).symm
  · have := j.isLt
    have := Nat.le_of_dvd hr0 (Nat.gcd_dvd_left r l)
    simp only [← hl_def, ← hr_def]
    rw [mul_add, mul_one]
    omega
  · exact Nat.sub_add_cancel (hs.le.trans (Nat.le_mul_of_pos_left l hr0))

end NormCharacter

section Descent

variable {k k' K : Type*} [Field k] [Finite k] [Field k'] [Algebra k k'] [Field K]
  [Algebra k K] [Algebra k' K] [IsScalarTower k k' K] {P : k[X]} {x : K}

attribute [local instance low] Fintype.ofFinite

/-- **The torus formula for the base-changed label character.** Let `P ∈ k[X]` be irreducible of
degree `r` with `P(0) ≠ 0` and root `x ∈ K`, and `θ_x = T.thetaChar (|k| ^ r - 1) x`. In rank `r`,
the inner product of `(-1) ^ r Ξ_{P'} · μ` with any `Y` is the mean over the units `t` of
`k' ⊗_k k[X]/(P)` of `conj (θ_x (ψ_0 (∏_{τ ∈ Gal(k'/k)} (τ ⊗ 1) t)))` times `Y` at the class of
multiplication by `t`; the instance `Module.Finite k (k[X]/(P))`, which holds as `P ≠ 0`, makes
these classes defined. -/
theorem rankInner_neg_one_pow_smul_labelChar_map_eq_expect [Fintype k'] [DecidableEq k']
    (T : MulChar K ℂ) (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0) (hx : aeval x P = 0)
    [Module.Finite k (AdjoinRoot P)] [Fintype (k' ⊗[k] AdjoinRoot P)ˣ] (Y : HallAlgebra k') :
    rankInner P.natDegree ((-1 : ℂ) ^ P.natDegree • fun c ↦
        labelChar (k := k') T (P.map (algebraMap k k')) c * moebius c) Y =
      𝔼 t : (k' ⊗[k] AdjoinRoot P)ˣ,
        conj (T.thetaChar (Nat.card k ^ P.natDegree - 1) x (evalTensorPow k' hx 0
          (∏ τ : k' ≃ₐ[k] k', Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k _) t.val))) *
        Y (ofEnd (Algebra.lmul k' (k' ⊗[k] AdjoinRoot P) t.val)) := by
  set r := P.natDegree
  set l := finrank k k'
  have hdr : r.gcd l ∣ r := Nat.gcd_dvd_left r l
  have hxint : IsIntegral k' x := (IsAlgebraic.isIntegral ⟨P, hP.ne_zero, hx⟩).tower_top
  have : FiniteDimensional k' k'⟮x⟯ := IntermediateField.adjoin.finiteDimensional hxint
  have : Finite k'⟮x⟯ := Module.finite_of_finite k'
  -- Over `k'`, `P` is a unit times the product of the `Q j`, and `k'(x)` has `|k'| ^ (r / d)`
  -- elements.
  set Q : Fin (r.gcd l) → k'[X] := fun j ↦ minpoly k' (x ^ Nat.card k ^ (j : ℕ))
  have hQ_deg (j) : (Q j).natDegree = r / r.gcd l :=
    hP.natDegree_minpoly_baseChange (TauCeti.FiniteField.aeval_pow_card_pow_eq_zero hx _)
  have hM_card : Nat.card k'⟮x⟯ = (Nat.card k ^ r) ^ (l / r.gcd l) := by
    rw [Module.natCard_eq_pow_finrank (K := k'), IntermediateField.adjoin.finrank hxint,
      hP.card_pow_natDegree_minpoly hx, ← pow_mul, ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right r l),
      Nat.lcm]
  -- The product torus identity over `k'`, with the factors `Q j` and the field `k'(x)`.
  have hprod := rankInner_labelChar_prod_fun_mul_moebius (k := k') T Q
    (fun j ↦ x ^ Nat.card k ^ (j : ℕ)) (fun _ ↦ k'⟮x⟯) (fun _ ↦ k'⟮x⟯.val) Y
    (fun j ↦ minpoly.irreducible (hxint.pow _)) (fun j ↦ minpoly.aeval k' _)
    (fun j ↦ (IntermediateField.adjoin.finrank hxint).trans
      ((hP.natDegree_minpoly_baseChange hx).trans (hQ_deg j).symm))
  rw [show ∑ j, (Q j).natDegree = r by simp [hQ_deg, Nat.mul_div_cancel' hdr]] at hprod
  have hleft : rankInner r ((-1 : ℂ) ^ r • fun c ↦
      labelChar (k := k') T (∏ j, Q j) c * moebius c) Y =
      (-1 : ℂ) ^ r * rankInner r (labelChar T (∏ j, Q j)) fun c ↦ Y c * moebius c := by
    simp only [rankInner_def, Finset.mul_expect]
    refine Finset.expect_congr rfl fun g _ ↦ ?_
    simp [conj_moebius]
    ring
  rw [hP.map_eq_C_leadingCoeff_mul_prod_minpoly_pow_card_pow (k' := k') hx,
    labelChar_C_mul T (by simpa using hP.ne_zero), hleft, hprod]
  -- The torus `(k' ⊗_k k[X]/(P))ˣ` is `(k'(x)ˣ) ^ d`.
  let Ψ := AlgEquiv.ofBijective _ (bijective_evalTensorPi (k' := k') hP hx)
  refine (Fintype.expect_equiv ((Units.mapEquiv Ψ.toMulEquiv).trans MulEquiv.piUnits) _ _
    fun t ↦ ?_).symm
  congr 1
  · rw [thetaChar_evalTensorPow_prod_map T hP hP0 hx t, map_prod, ← hM_card]
    refine Fintype.prod_congr _ _ fun j ↦ ?_
    rw [IntermediateField.coe_val, ← coe_evalTensorPi_apply hx]
    rfl
  · refine congrArg Y (ofEnd_eq_of_apply_eq Ψ.toLinearEquiv fun w ↦ ?_)
    simp only [Ψ, AlgEquiv.toLinearEquiv_apply, AlgEquiv.ofBijective_apply,
      LinearMap.mulLeft_apply]
    exact map_mul (evalTensorPi k' hx) t.val w

/-- **The torus character descends to the label character.** Let `P ∈ k[X]` be irreducible of
degree `r` with `P(0) ≠ 0` and a root `x ∈ K`, and let `θ_x = T.thetaChar (|k| ^ r - 1) x`. There
is a character `Φ` of `GL_r(k') ⋊ Gal(k'/k)` that descends over `k` to `C_{θ_x} · μ` and over `k'`
to `(-1) ^ r Ξ_{P'} · μ`, where `P'` is the image of `P` in `k'[X]`. -/
theorem exists_character_descendsTo_greenCuspidal_labelChar [Finite k'] (T : MulChar K ℂ)
    (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0) (hx : aeval x P = 0) :
    ∃ Φ ∈ Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' (Fin P.natDegree)) → _),
      DescendsTo Φ (fun c ↦ greenCuspidal (k := k) K
        (T.thetaChar (Nat.card k ^ P.natDegree - 1) x) c * moebius c) ∧
      DescendsTo Φ ((-1 : ℂ) ^ P.natDegree • fun c ↦
        labelChar (k := k') T (P.map (algebraMap k k')) c * moebius c) := by
  have := Fintype.ofFinite k'
  have : DecidableEq k' := Classical.decEq _
  have : Fact (Irreducible P) := ⟨hP⟩
  have : Module.Finite k (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite k
  have : Finite (k' ⊗[k] AdjoinRoot P) := Module.finite_of_finite k'
  obtain ⟨Φ, hΦ, hdesc, hX⟩ := exists_torus_induced_descendsTo (ι := Fin P.natDegree)
    (by rw [(AdjoinRoot.powerBasis hP.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      Fintype.card_fin]) (T.thetaChar (Nat.card k ^ P.natDegree - 1) x) (evalTensorPow k' hx 0)
  refine ⟨Φ, hΦ, hdesc, hX _ fun Y ↦ ?_⟩
  rw [Fintype.card_fin]
  exact rankInner_neg_one_pow_smul_labelChar_map_eq_expect T hP hP0 hx Y

end Descent

end TauCeti.HallAlgebra
