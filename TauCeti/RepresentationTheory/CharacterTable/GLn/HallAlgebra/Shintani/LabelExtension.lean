/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.Lift
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Irreducible
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Orthogonality
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.CosetPairing
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.EigenvalueLift
import TauCeti.RepresentationTheory.CharacterTable.InvariantExtension

/-!
# Prime-degree Shintani character extension for Green's label characters

Let `k ⊆ k'` be a prime-degree extension of finite fields, `K ⊇ k'` an algebraically closed field,
and `T : MulChar K ℂ` a multiplicative character. For a squarefree polynomial `P ∈ k[X]` of degree
`m` with `P(0) ≠ 0` and `P(1) ≠ 0` such that `Ξ_P = (-1)^m • (C_θ)|_m`, this file proves the
prime-degree character-extension step of Shintani lifting for `Ξ_P`:

Given a virtual character `J` of `E_m = GL_m(k') ⋊ Gal(k'/k)` descending over `k` to `C_θ · μ` and
over `k'` to `(-1)^m • (Ξ_{P'} · μ)`, pairing `J` with a lift of the eigenvalue sum `β_θ` via
`TauCeti.HallAlgebra.card_aut_mul_expect_conj_mul_eq` determines `⟨Ξ_{P'}, Φ|_{GL_m(k')}⟩` modulo
`|Gal(k'/k)|`, and `TauCeti.mem_irreducibleCharacters_semidirectProduct_of_comp_inl_eq` extends
`Ξ_{P'}` to an irreducible character of `E_m` descending to `Ξ_P` over `k`.

## Main results

* `TauCeti.HallAlgebra.rankInner_neg_one_pow_smul_pointwiseMul_moebius_labelChar`: transfers
  `(-1)^m • (Ξ_c · μ)` across `rankInner` when `c(1) ≠ 0`.
* `TauCeti.HallAlgebra.rankInner_greenCuspidal_pointwiseMul_moebius_eigenvalueSum`: evaluates
  `⟨C_θ · μ, β_θ⟩_m = 1` when `Ξ_P = (-1)^m • (C_θ)|_m` and `P(1) ≠ 0`.
* `TauCeti.HallAlgebra.characterPairing_eq_expect_conj_mul`: rewrites
  `ClassFunction.characterPairing` on virtual characters as `𝔼 g, conj (f₁ g) * f₂ g`.
* `TauCeti.HallAlgebra.ne_one_of_range_eq_fixedPoints`: an automorphism with fixed field `k` in a
  prime-degree extension is non-identity.
* `TauCeti.HallAlgebra.mem_virtualCharacters_of_mem_span_int`: elements of the `ℤ`-span of
  `FDRep.character` lie in `virtualCharacters ℂ G`.
* `TauCeti.HallAlgebra.DescendsTo.card_aut_mul_characterPairing_eq`: bridges `DescendsTo` to
  `ClassFunction.characterPairing` in prime degree.
* `TauCeti.HallAlgebra.exists_characterPairing_labelChar_comap_inl_eq`: congruence
  `⟨Ξ_{P'}, Φ|_{GL_m(k')}⟩ = 1 + |Gal(k'/k)| · N` modulo `|Gal(k'/k)|`.
* `TauCeti.HallAlgebra.liftsTo_labelChar_of_not_isRoot_one`: produces
  `LiftsTo ℕ (labelChar T P) (labelChar T (P.map (algebraMap k k')))` from `J`.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan **28** (1976), 396–414.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean`
(`rankInner_neg_one_pow_smul_mulMoebius_labelChar`,
`rankInner_greenCuspidal_mulMoebius_brauerLift`, `lift_labelChar_of_not_isRoot_one`), generalized
from genuine characters `J` to arbitrary virtual characters `J ∈ virtualCharacters ℂ E_m` and from
globally faithful `T` to `T` injective on the relevant roots of unity.
-/

public section

open Matrix Polynomial SemidirectProduct TauCeti ComplexConjugate
open scoped BigOperators

namespace TauCeti.HallAlgebra

attribute [local instance low] Fintype.ofFinite

section Pairings

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- Transferring `(-1)^m` and pointwise multiplication by `moebius` across `rankInner m` for
`labelChar T c` when `c(1) ≠ 0`. -/
theorem rankInner_neg_one_pow_smul_pointwiseMul_moebius_labelChar [Fintype k] [DecidableEq k]
    (T : MulChar K ℂ) {c : k[X]} {m : ℕ}
    (hT : ∀ P : k[X], Irreducible P → P ∣ c →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hc0 : c.coeff 0 ≠ 0) (hc1 : c.eval 1 ≠ 0)
    (hcK : ∀ P : k[X], Irreducible P → P ∣ c → ∃ x : K, aeval x P = 0) (B : HallAlgebra k) :
    rankInner m ((-1 : ℂ) ^ m • (fun x ↦ labelChar T c x * moebius x : HallAlgebra k)) B =
      rankInner m (labelChar T c)
        ((-1 : ℂ) ^ m • rankPart m
          (HMul.hMul (α := HallAlgebra k) (fun x ↦ B x * moebius x) constOne)) := by
  let Bμ : HallAlgebra k := fun x ↦ B x * moebius x
  have h_left : rankInner m ((-1 : ℂ) ^ m • (fun x ↦ labelChar T c x * moebius x : HallAlgebra k))
      B = (-1 : ℂ) ^ m * rankInner m (labelChar T c) Bμ := by
    rw [← Fintype.card_fin m, ← expect_toClassFunction_eq_rankInner (Fin m),
      ← expect_toClassFunction_eq_rankInner (Fin m), Finset.mul_expect]
    refine Finset.expect_congr rfl fun g _ ↦ ?_
    simp only [toClassFunction_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_neg,
      map_one, conj_moebius, Bμ]
    ring
  rw [h_left, ← rankInner_labelChar_mul_constOne T hT hc0 hc1 hcK m Bμ]
  have hrhs := expect_toClassFunction_eq_rankInner (Fin m) (labelChar T c)
    ((-1 : ℂ) ^ m • rankPart m (Bμ * constOne))
  have hlhs := expect_toClassFunction_eq_rankInner (Fin m) (labelChar T c) (Bμ * constOne)
  rw [Fintype.card_fin] at hrhs hlhs
  rw [← hrhs, ← hlhs, Finset.mul_expect]
  refine Finset.expect_congr rfl fun g _ ↦ ?_
  have hdim : (SimilarityClass.ofEnd (Matrix.toLin' g.val)).dim = m := by simp
  simp only [toClassFunction_apply, HallAlgebra.smul_apply, rankPart_apply, hdim, ↓reduceIte]
  ring

/-- When `labelChar T P = (-1)^m • rankPart m (greenCuspidal K θ)` for a squarefree `P` of degree
`m` with `P(0) ≠ 0` and `P(1) ≠ 0`, the rank-`m` inner product of `C_θ · μ` with `β_θ` is `1`. -/
theorem rankInner_greenCuspidal_pointwiseMul_moebius_eigenvalueSum [Fintype k] [DecidableEq k]
    (T : MulChar K ℂ) {P : k[X]} {m : ℕ}
    (hT : ∀ Q : k[X], Irreducible Q → Q ∣ P →
      Set.InjOn T {x | x ^ (Nat.card k ^ Q.natDegree - 1) = 1})
    (hsq : Squarefree P) (hP0 : P.coeff 0 ≠ 0) (hP1 : P.eval 1 ≠ 0) (hdeg : P.natDegree = m)
    (hPK : ∀ Q : k[X], Irreducible Q → Q ∣ P → ∃ x : K, aeval x Q = 0) {θ : K → ℂ}
    (hP_eq : labelChar T P = (-1 : ℂ) ^ m • rankPart m (greenCuspidal K θ)) :
    rankInner m (fun x ↦ greenCuspidal K θ x * moebius x : HallAlgebra k) (eigenvalueSum K θ) =
      1 := by
  have h_norm : rankInner m (labelChar T P) (labelChar T P) = 1 := by
    rw [← hdeg]
    simpa using rankInner_labelChar_eq_ite_normalize T hT hsq hP0 hPK hP0
  have h_tr := rankInner_neg_one_pow_smul_pointwiseMul_moebius_labelChar (m := m) T hT hP0 hP1 hPK
    (eigenvalueSum K θ)
  rw [← greenCuspidal_eq_mul_constOne K θ (fun _ ↦ rfl), ← hP_eq, h_norm] at h_tr
  have h1 := expect_toClassFunction_eq_rankInner (Fin m)
    (fun x ↦ greenCuspidal K θ x * moebius x : HallAlgebra k) (eigenvalueSum K θ)
  have h2 := expect_toClassFunction_eq_rankInner (Fin m)
    ((-1 : ℂ) ^ m • (fun x ↦ labelChar T P x * moebius x : HallAlgebra k)) (eigenvalueSum K θ)
  rw [Fintype.card_fin] at h1 h2
  rw [← h_tr, ← h1, ← h2]
  refine Finset.expect_congr rfl fun g _ ↦ ?_
  have hdim : (SimilarityClass.ofEnd (Matrix.toLin' g.val)).dim = m := by simp
  simp only [toClassFunction_apply, hP_eq, HallAlgebra.smul_apply, Pi.smul_apply, smul_eq_mul,
    rankPart_apply, hdim, ↓reduceIte, map_mul, map_pow, map_neg, map_one]
  have hsq1 : ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by rw [← mul_pow]; norm_num
  linear_combination -(hsq1 *
    conj (greenCuspidal K θ (SimilarityClass.ofEnd (Matrix.toLin' g.val))) *
    conj (moebius (SimilarityClass.ofEnd (Matrix.toLin' g.val))) *
    eigenvalueSum K θ (SimilarityClass.ofEnd (Matrix.toLin' g.val)))

end Pairings

section BasicHelpers

/-- On virtual characters over `ℂ`, `ClassFunction.characterPairing` equals the expectation
`𝔼 g, conj (f₁ g) * f₂ g`. -/
theorem characterPairing_eq_expect_conj_mul {G : Type*} [Group G] [Fintype G]
    {f₁ f₂ : ClassFunction ℂ G} (hf₁ : (f₁ : G → ℂ) ∈ virtualCharacters ℂ G) :
    ClassFunction.characterPairing f₁ f₂ = 𝔼 g, conj (f₁.val g) * f₂.val g := by
  rw [ClassFunction.characterPairing_apply, Finset.expect_eq_sum_div_card, div_eq_inv_mul,
    Finset.card_univ, Fintype.card_eq_nat_card]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ by
    rw [Equiv.inv_apply, conj_apply_of_mem_virtualCharacters hf₁ g⁻¹, inv_inv]

/-- For a prime-degree extension `k'/k`, if `σ ∈ Gal(k'/k)` has fixed field `k`, then `σ ≠ 1`. -/
theorem ne_one_of_range_eq_fixedPoints {k k' : Type*} [Field k] [Field k'] [Algebra k k']
    (hp : Nat.Prime (Module.finrank k k')) {σ : k' ≃ₐ[k] k'}
    (hfix : Set.range (algebraMap k k') = Function.fixedPoints σ) : σ ≠ 1 := by
  rintro rfl
  have hsurj : Function.Surjective (algebraMap k k') := fun x ↦ by
    have hx : x ∈ Function.fixedPoints (1 : k' ≃ₐ[k] k') := rfl
    rwa [← hfix] at hx
  have heq : Module.finrank k k' = 1 :=
    (LinearEquiv.finrank_eq (LinearEquiv.ofBijective (Algebra.linearMap k k')
      ⟨(algebraMap k k').injective, hsurj⟩)).symm.trans (Module.finrank_self k)
  exact hp.ne_one heq

/-- Every element of the `ℤ`-span of `FDRep.character` lies in `virtualCharacters ℂ G`. -/
theorem mem_virtualCharacters_of_mem_span_int {G : Type*} [Group G] {f : G → ℂ}
    (hf : f ∈ Submodule.span ℤ (Set.range (FDRep.character : FDRep ℂ G → _))) :
    f ∈ virtualCharacters ℂ G :=
  Submodule.span_induction (fun _ ⟨V, hV⟩ ↦ hV ▸ character_mem_virtualCharacters V)
    (zero_mem _) (fun _ _ _ _ ↦ add_mem) (fun a _ _ hx ↦ zsmul_mem hx a) hf

end BasicHelpers

section Extension

variable {k k' : Type*} [Field k] [Field k'] [Algebra k k'] [Finite k']

/-- In prime degree `hp`, `DescendsTo` on virtual characters turns `ClassFunction.characterPairing`
on `GalSemidirect k k' n` into the restriction pairing plus `(|Gal(k'/k)| - 1)` times `rankInner`.
-/
theorem DescendsTo.card_aut_mul_characterPairing_eq {n : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] [Fintype (GL n k')] [Fintype (GalSemidirect k k' n)]
    (hp : Nat.Prime (Module.finrank k k')) {A A' : HallAlgebra k}
    {Φ Ψ : ClassFunction ℂ (GalSemidirect k k' n)}
    (hΦv : (Φ : GalSemidirect k k' n → ℂ) ∈ virtualCharacters ℂ (GalSemidirect k k' n))
    (hΦA : DescendsTo Φ.val A) (hΨA' : DescendsTo Ψ.val A') :
    (Nat.card (k' ≃ₐ[k] k') : ℂ) * ClassFunction.characterPairing Φ Ψ =
      ClassFunction.characterPairing (ClassFunction.comap inl Φ) (ClassFunction.comap inl Ψ) +
        ((Nat.card (k' ≃ₐ[k] k') : ℂ) - 1) * rankInner (Fintype.card n) A A' := by
  have hfix (σ : k' ≃ₐ[k] k') (hσ : σ ≠ 1) :
      Set.range (algebraMap k k') = Function.fixedPoints σ := by
    have : Module.Finite k k' := Module.Finite.of_finite
    let _ : Fact (Module.finrank k k').Prime := ⟨hp⟩
    have hgen : Subgroup.zpowers σ = ⊤ :=
      zpowers_eq_top_of_prime_card (IsGalois.card_aut_eq_finrank k k') hσ
    ext x
    constructor
    · rintro ⟨a, rfl⟩; exact σ.commutes a
    · intro hx
      have hpow (z : ℤ) : (σ ^ z) x = x := by
        induction z with
        | zero => rfl
        | succ a ih => rw [_root_.zpow_add_one, AlgEquiv.mul_apply, hx, ih]
        | pred a ih =>
          rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, AlgEquiv.mul_apply]
          have hinv : σ⁻¹ x = x := σ.symm_apply_eq.mpr hx.symm
          rw [hinv, ih]
      have hmem : x ∈ (⊥ : IntermediateField k k') := by
        rw [← IsGalois.fixedField_top (F := k) (E := k')]
        rintro ⟨τ, _⟩
        obtain ⟨z, rfl⟩ : τ ∈ Subgroup.zpowers σ := hgen ▸ Subgroup.mem_top τ
        exact hpow z
      exact IntermediateField.mem_bot.mp hmem
  rw [characterPairing_eq_expect_conj_mul hΦv,
    characterPairing_eq_expect_conj_mul (ClassFunction.comap_mem_virtualCharacters inl hΦv)]
  simp only [ClassFunction.comap_apply]
  refine card_aut_mul_expect_conj_mul_eq hp (fun x g ↦ ClassFunction.apply_conj Φ (inl x) g)
    (fun x g ↦ ClassFunction.apply_conj Ψ (inl x) g) ?_ ?_
  · intro σ hσ
    rw [MonoidHom.descendsOnCoset_iff_forall]
    intro s γ hs hpow
    have hγ := (MonoidHom.ofInjective (GeneralLinearGroup.map_injective (n := n)
      (algebraMap k k').injective)).apply_symm_apply
      (MulEquiv.subgroupCongr (fixedSubgroup_glMapMulAut_eq_range_map_of_prime_finrank hp hσ) γ)
    exact descendsTo_iff_forall.mp hΦA σ (hfix σ hσ) s _ hs
      (hpow.trans (congrArg inl (congrArg Subtype.val hγ).symm))
  · intro σ hσ
    rw [MonoidHom.descendsOnCoset_iff_forall]
    intro s γ hs hpow
    have hγ := (MonoidHom.ofInjective (GeneralLinearGroup.map_injective (n := n)
      (algebraMap k k').injective)).apply_symm_apply
      (MulEquiv.subgroupCongr (fixedSubgroup_glMapMulAut_eq_range_map_of_prime_finrank hp hσ) γ)
    exact descendsTo_iff_forall.mp hΨA' σ (hfix σ hσ) s _ hs
      (hpow.trans (congrArg inl (congrArg Subtype.val hγ).symm))

/-- Congruence modulo `|Gal(k'/k)|` for `⟨Ξ_{P'}, Φ|_{GL_m(k')}⟩` derived from pairing the torus
virtual character `J` with a virtual-character lift `β` of `β_θ`. -/
theorem exists_characterPairing_labelChar_comap_inl_eq [Finite k] {K : Type*} [Field K]
    [Algebra k K] [Algebra k' K] {m : ℕ}
    [Fintype (GL (Fin m) k')]
    (hp : Nat.Prime (Module.finrank k k')) (T : MulChar K ℂ) {P : k[X]}
    (hT : ∀ Q : k[X], Irreducible Q → Q ∣ P →
      Set.InjOn T {x | x ^ (Nat.card k ^ Q.natDegree - 1) = 1})
    (hT' : ∀ Q : k'[X], Irreducible Q → Q ∣ P.map (algebraMap k k') →
      Set.InjOn T {x | x ^ (Nat.card k' ^ Q.natDegree - 1) = 1})
    (hsq : Squarefree P) (hP0 : P.coeff 0 ≠ 0) (hP1 : P.eval 1 ≠ 0) (hdeg : P.natDegree = m)
    (hPK : ∀ Q : k[X], Irreducible Q → Q ∣ P → ∃ x : K, aeval x Q = 0)
    (hPK' : ∀ Q : k'[X], Irreducible Q → Q ∣ P.map (algebraMap k k') → ∃ x : K, aeval x Q = 0)
    {θ : K → ℂ} (hP_eq : labelChar T P = (-1 : ℂ) ^ m • rankPart m (greenCuspidal (k := k) K θ))
    (hY'v : ((labelChar (k := k') T (P.map (algebraMap k k'))).toClassFunction (Fin m)).val ∈
      virtualCharacters ℂ (GL (Fin m) k'))
    {B : HallAlgebra k'} {J β Φ : ClassFunction ℂ (GalSemidirect k k' (Fin m))}
    (hJv : (J : GalSemidirect k k' (Fin m) → ℂ) ∈ virtualCharacters ℂ (GalSemidirect k k' (Fin m)))
    (hβv : (β : GalSemidirect k k' (Fin m) → ℂ) ∈ virtualCharacters ℂ (GalSemidirect k k' (Fin m)))
    (hJ_down : DescendsTo J.val (fun x ↦ greenCuspidal (k := k) K θ x * moebius x : HallAlgebra k))
    (hJ_up : DescendsTo (k₀ := k') J.val ((-1 : ℂ) ^ m •
      (fun x ↦ labelChar (k := k') T (P.map (algebraMap k k')) x * moebius x : HallAlgebra k')))
    (hβ_down : DescendsTo β.val (eigenvalueSum (k := k) K θ))
    (hβ_up : DescendsTo (k₀ := k') β.val B)
    (hΦ_up : DescendsTo (k₀ := k') Φ.val ((-1 : ℂ) ^ m • rankPart m
      (HMul.hMul (α := HallAlgebra k') (fun x ↦ B x * moebius x) constOne))) :
    ∃ N : ℤ, ClassFunction.characterPairing
        ((labelChar (k := k') T (P.map (algebraMap k k'))).toClassFunction (Fin m))
        (ClassFunction.comap inl Φ) = 1 + (Nat.card (k' ≃ₐ[k] k') : ℂ) * N := by
  classical
  let _ := Fintype.ofFinite k
  let _ := Fintype.ofFinite k'
  let _ := Fintype.ofFinite (GalSemidirect k k' (Fin m))
  let Y' : HallAlgebra k' := labelChar (k := k') T (P.map (algebraMap k k'))
  let C : HallAlgebra k' := (-1 : ℂ) ^ m • rankPart m
    (HMul.hMul (α := HallAlgebra k') (fun x ↦ B x * moebius x) constOne)
  have hP0' : (P.map (algebraMap k k')).coeff 0 ≠ 0 := by
    rw [coeff_map]; exact (map_ne_zero (algebraMap k k')).mpr hP0
  have hP1' : (P.map (algebraMap k k')).eval 1 ≠ 0 := by
    simpa [eval_map, eval₂_at_apply] using (map_ne_zero (algebraMap k k')).mpr hP1
  obtain ⟨N, hN⟩ := exists_characterPairing_eq_intCast hJv hβv
  refine ⟨N - 1, ?_⟩
  have hsplit := hJ_down.card_aut_mul_characterPairing_eq hp hJv hβ_down
  have h_down := rankInner_greenCuspidal_pointwiseMul_moebius_eigenvalueSum T hT hsq hP0 hP1 hdeg
    hPK hP_eq
  have h_up := rankInner_neg_one_pow_smul_pointwiseMul_moebius_labelChar (m := m) T hT' hP0' hP1'
    hPK' B
  have hexp1 := expect_toClassFunction_eq_rankInner (Fin m)
    ((-1 : ℂ) ^ m • (fun x ↦ Y' x * moebius x : HallAlgebra k')) B
  have hexp2 := expect_toClassFunction_eq_rankInner (Fin m) Y' C
  rw [Fintype.card_fin] at hexp1 hexp2
  have hJβ_inl : ClassFunction.characterPairing (ClassFunction.comap inl J)
      (ClassFunction.comap inl β) = rankInner m Y' C := by
    rw [characterPairing_eq_expect_conj_mul (ClassFunction.comap_mem_virtualCharacters inl hJv),
      ← h_up, ← hexp1]
    refine Finset.expect_congr (by ext x; simp) fun g _ ↦ by
      simp only [ClassFunction.comap_apply, congrFun (descendsTo_self_iff.mp hJ_up) g,
        congrFun (descendsTo_self_iff.mp hβ_up) g, Y']
  have hY'Φ : ClassFunction.characterPairing (Y'.toClassFunction (Fin m))
      (ClassFunction.comap inl Φ) = rankInner m Y' C := by
    rw [characterPairing_eq_expect_conj_mul hY'v, ← hexp2]
    refine Finset.expect_congr (by ext x; simp) fun g _ ↦ by
      simp only [ClassFunction.comap_apply, congrFun (descendsTo_self_iff.mp hΦ_up) g, Y', C]
  rw [hN, hJβ_inl, Fintype.card_fin, h_down, mul_one] at hsplit
  rw [hY'Φ]; push_cast; linear_combination -hsplit

/-- **Prime-degree Shintani character extension for `labelChar T P` (`P(1) ≠ 0`).** Given a
virtual character `J` of `GalSemidirect k k' (Fin m)` descending over `k` to `C_θ · μ` and over
`k'` to `(-1)^m • (Ξ_{P'} · μ)`, and Galois invariance of `Ξ_{P'}` on `GL_m(k')`, `Ξ_P` lifts to
`Ξ_{P'}` by characters (`LiftsTo ℕ`). -/
theorem liftsTo_labelChar_of_not_isRoot_one [Finite k] {K : Type*} [Field K] [Algebra k K]
    [Algebra k' K] [IsScalarTower k k' K] [IsAlgClosed K]
    (hp : Nat.Prime (Module.finrank k k')) (T : MulChar K ℂ) {P : k[X]} {m : ℕ}
    (hT : ∀ Q : k[X], Irreducible Q → Q ∣ P →
      Set.InjOn T {x | x ^ (Nat.card k ^ Q.natDegree - 1) = 1})
    (hT' : ∀ Q : k'[X], Irreducible Q → Q ∣ P.map (algebraMap k k') →
      Set.InjOn T {x | x ^ (Nat.card k' ^ Q.natDegree - 1) = 1})
    (hsq : Squarefree P) (hsq' : Squarefree (P.map (algebraMap k k')))
    (hP0 : P.coeff 0 ≠ 0) (hP1 : P.eval 1 ≠ 0) (hdeg : P.natDegree = m)
    {θ : MulChar K ℂ}
    (hP_eq : labelChar T P = (-1 : ℂ) ^ m • rankPart m (greenCuspidal (k := k) K θ))
    (hinv : ∀ σ : k' ≃ₐ[k] k',
      ((labelChar (k := k') T (P.map (algebraMap k k'))).toClassFunction (Fin m)).val ∘
          glMapMulAut (Fin m) k' (k' ≃ₐ[k] k') σ =
        ((labelChar (k := k') T (P.map (algebraMap k k'))).toClassFunction (Fin m)).val)
    {J : ClassFunction ℂ (GalSemidirect k k' (Fin m))}
    (hJv : (J : GalSemidirect k k' (Fin m) → ℂ) ∈ virtualCharacters ℂ (GalSemidirect k k' (Fin m)))
    (hJ_down : DescendsTo J.val (fun x ↦ greenCuspidal (k := k) K θ x * moebius x : HallAlgebra k))
    (hJ_up : DescendsTo (k₀ := k') J.val ((-1 : ℂ) ^ m •
      (fun x ↦ labelChar (k := k') T (P.map (algebraMap k k')) x * moebius x : HallAlgebra k'))) :
    LiftsTo ℕ (labelChar T P) (labelChar (k := k') T (P.map (algebraMap k k'))) := by
  classical
  let _ := Fintype.ofFinite k; let _ := Fintype.ofFinite k'
  let _ := Fintype.ofFinite (GL (Fin m) k'); let _ := Fintype.ofFinite (GalSemidirect k k' (Fin m))
  let Y := labelChar T P; let Y' := labelChar (k := k') T (P.map (algebraMap k k'))
  have hP0' : (P.map (algebraMap k k')).coeff 0 ≠ 0 := by simpa [coeff_map] using hP0
  have hdeg' : (P.map (algebraMap k k')).natDegree = m :=
    (natDegree_map_eq_of_injective (algebraMap k k').injective P).trans hdeg
  have hPK : ∀ Q : k[X], Irreducible Q → Q ∣ P → ∃ x : K, aeval x Q = 0 :=
    fun Q hQ _ ↦ IsAlgClosed.exists_aeval_eq_zero K Q hQ.degree_pos.ne'
  obtain ⟨B, hB⟩ := exists_liftsTo_eigenvalueSum (R := ℤ) (k := k) (k' := k') (K := K) θ
  obtain ⟨β, hβ_span, hβ_down, hβ_up⟩ := hasCommonLift_iff.mp (liftsTo_iff_forall.mp hB m)
  obtain ⟨Φ, hΦ_span, hΦ_down, hΦ_up⟩ := hasCommonLift_iff.mp (liftsTo_iff_forall.mp
    (hB.neg_one_pow_smul_rankPart_pointwiseMul_moebius_mul_constOne m) m)
  rw [← greenCuspidal_eq_mul_constOne K θ (fun _ ↦ rfl), ← hP_eq] at hΦ_down
  have hβv := mem_virtualCharacters_of_mem_span_int hβ_span
  have hΦv := mem_virtualCharacters_of_mem_span_int hΦ_span
  let Φcf : ClassFunction ℂ (GalSemidirect k k' (Fin m)) :=
    ⟨Φ, virtualCharacters_le_classFunction hΦv⟩
  have hY'irr := toClassFunction_labelChar_mem_irreducibleCharacters T hT' hsq' hP0'
    (by rw [Fintype.card_fin, hdeg'])
  obtain ⟨M, h_pair⟩ := exists_characterPairing_labelChar_comap_inl_eq hp T hT hT' hsq hP0 hP1 hdeg
    hPK (fun Q hQ _ ↦ IsAlgClosed.exists_aeval_eq_zero K Q hQ.degree_pos.ne') hP_eq
    (irreducibleCharacters_subset_virtualCharacters hY'irr) hJv hβv
    (β := ⟨β, virtualCharacters_le_classFunction hβv⟩) (Φ := Φcf) hJ_down hJ_up hβ_down hβ_up hΦ_up
  have h_self : (Nat.card (k' ≃ₐ[k] k') : ℂ) * ClassFunction.characterPairing Φcf Φcf =
      ClassFunction.characterPairing (ClassFunction.comap inl Φcf) (ClassFunction.comap inl Φcf) +
        Nat.card (k' ≃ₐ[k] k') - 1 := by
    have hsplit := hΦ_down.card_aut_mul_characterPairing_eq (Φ := Φcf) (Ψ := Φcf) hp hΦv hΦ_down
    have hY_norm : rankInner m Y Y = 1 := by
      rw [← hdeg]; simpa [Y] using rankInner_labelChar_eq_ite_normalize T hT hsq hP0 hPK hP0
    rw [Fintype.card_fin, hY_norm, mul_one] at hsplit; linear_combination hsplit
  let Ψ : GalSemidirect k k' (Fin m) → ℂ :=
    fun s ↦ if s.right = 1 then (Y'.toClassFunction (Fin m)).val s.left else Φ s
  obtain ⟨d, ρ, -, hρ⟩ := mem_irreducibleCharacters_iff.mp <|
    mem_irreducibleCharacters_semidirectProduct_of_comp_inl_eq (χ := Ψ) hY'irr hinv hΦv h_self
      h_pair (funext fun g ↦ by simp [Ψ, Y']) (fun x hx ↦ ite_eq_right hx)
  have h_lift := LiftsTo.rankPart_of_hasCommonLift (hasCommonLift_iff.mpr
    ⟨Ψ, Submodule.subset_span ⟨FDRep.of ρ, hρ⟩,
      descendsTo_iff_forall.mpr fun σ hfix s γ hs hpow ↦ by
        simpa [Ψ, hs, ne_one_of_range_eq_fixedPoints hp hfix] using
          descendsTo_iff_forall.mp hΦ_down σ hfix s γ hs hpow,
      descendsTo_self_iff.mpr (funext fun g ↦ by simp [Ψ])⟩ : HasCommonLift ℕ Y Y' (Fin m))
  have hY : rankPart m Y = Y := by rw [← hdeg]; exact rankPart_labelChar T P
  have hY' : rankPart m Y' = Y' := by rw [← hdeg']; exact rankPart_labelChar T _
  rwa [hY, hY'] at h_lift

end Extension

end TauCeti.HallAlgebra
