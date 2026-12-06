/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.VirtualCharacter

import Mathlib.FieldTheory.Finite.Extension
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Degree.Bounds
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Orthogonality
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Basic
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Induction.VirtualCharacter
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Virtual-character membership and irreducibility of Green's label characters `Ξ_c`

For a finite field `k`, an algebraically closed extension `K / k`, and multiplicative characters
`θ, T : MulChar K ℂ`, combining the torus identity `rankInner_greenCuspidal_fun_mul_moebius` with
Frobenius reciprocity shows that on `GL_m(k)` the pointwise product `C_θ · μ` coincides with the
character induced from the nonsplit torus `Lˣ ↪ GL_m(k)`, hence lies in `virtualCharSubring k`.
A finite-rank recursion using `(1 - 𝟙)` then shows that `C_θ`, the eigenvalue sum `β_θ = -C_θ ∗ 𝟙`,
Green's cuspidal functions `τ_P`, and Green's class functions `Ξ_c = labelChar T c` all lie in
`virtualCharSubring k`. Together with orthonormality (`rankInner_labelChar_eq_ite_normalize`) and
positivity of `Ξ_c(1)` (`toClassFunction_labelChar_one_re_pos`), this proves that `Ξ_c|_{GL_n(k)}`
is an irreducible character of `GL_n(k)` for every squarefree `c` with `c(0) ≠ 0` and `|n| = deg c`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* Adapted from `src/Lib/LocalGL/Shintani/CosetDescent.lean` (`New.exists_lift_brauerLift`) and
  `src/Lib/LocalGL/Green/LabelCharacters.lean` (`New.IsLabel.isIrreducibleChar_labelChar`) in
  grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic PBC),
  specialized to `k' = k` via `virtualCharSubring k` and `toClassFunction_labelChar_one_re_pos`.
-/

public section

open Module Matrix Polynomial TauCeti TauCeti.HallAlgebra TauCeti.SimilarityClass ComplexConjugate
open scoped BigOperators

namespace MulChar

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- Pairing `(C_θ · μ)|_{GL_m(k)}` against any class function `h` on `GL_m(k)` reduces via the
torus identity to the mean over `Lˣ` along any embedding `j : Lˣ → GL_m(k)` realizing
left multiplication on a degree-`m` extension `L / k`. -/
theorem characterPairing_toClassFunction_greenCuspidal_mul_moebius {L : Type*} [Field L]
    [Algebra k L] [Finite L] [Fintype Lˣ] {m : ℕ} (hrank : finrank k L = m) (φ : L →ₐ[k] K)
    (θ : MulChar K ℂ) {j : Lˣ → GL (Fin m) k}
    (hj : ∀ z : Lˣ, ofEnd (Matrix.toLin' (j z : Matrix (Fin m) (Fin m) k)) =
      ofEnd (Algebra.lmul k L (z : L)))
    [Fintype (GL (Fin m) k)] (h : ClassFunction ℂ (GL (Fin m) k)) :
    ClassFunction.characterPairing
        (toClassFunction (fun c ↦ greenCuspidal K θ c * moebius c) (Fin m)) h =
      (Nat.card Lˣ : ℂ)⁻¹ * ∑ z : Lˣ, θ (φ z) * h.val (j z)⁻¹ := by
  classical
  let _ := Fintype.ofFinite k
  let hc : ClassFunction ℂ (GL (Fin m) k) :=
    ⟨fun g ↦ conj (h.val g⁻¹), ClassFunction.mem_iff.mpr fun g x ↦ by
      have hinv : (x * g * x⁻¹)⁻¹ = x * g⁻¹ * x⁻¹ := by group
      rw [hinv, ClassFunction.mem_iff.mp h.property g⁻¹ x]⟩
  obtain ⟨B, hB⟩ := exists_toClassFunction_eq (k := k) (Fin m) hc
  have hBval (g : GL (Fin m) k) :
      conj (B (ofEnd (Matrix.toLin' (g : Matrix (Fin m) (Fin m) k)))) = h.val g⁻¹ := by
    simpa [toClassFunction_apply, hc] using congrArg (fun f : ClassFunction ℂ _ ↦ conj (f.val g)) hB
  have htorus := congrArg conj (rankInner_greenCuspidal_fun_mul_moebius (K := K) (η := θ) φ B)
  have h_exp := expect_toClassFunction_eq_rankInner (Fin m) (greenCuspidal K θ)
    (fun c ↦ B c * moebius c)
  rw [Fintype.card_fin] at h_exp
  rw [hrank, ← h_exp] at htorus
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_eq_nat_card,
    map_inv₀, map_sum, map_mul, map_natCast, starRingEnd_self_apply, toClassFunction_apply,
    conj_moebius, div_eq_inv_mul] at htorus
  rw [ClassFunction.characterPairing_apply]
  refine Eq.trans ?_ (htorus.trans ?_)
  · congr 1
    refine (Finset.sum_congr (congrArg (@Finset.univ (GL (Fin m) k)) (Subsingleton.elim _ _))
      fun _ _ ↦ rfl).trans (Finset.sum_congr rfl fun g _ ↦ ?_)
    simp only [toClassFunction_apply, hBval]; ring
  · congr 1
    refine (Finset.sum_congr (congrArg (@Finset.univ Lˣ) (Subsingleton.elim _ _))
      fun _ _ ↦ rfl).trans (Finset.sum_congr rfl fun z _ ↦ by rw [← hj z, hBval (j z)])

/-- For a finite field extension `L / k` of degree `m` with a `k`-algebra map `φ : L →ₐ[k] K` and
a multiplicative character `θ : MulChar K ℂ`, the restriction of `C_θ · μ` to `GL_m(k)` equals the
character induced from the nonsplit torus `Lˣ ↪ GL_m(k)`, hence is a virtual character. -/
theorem toClassFunction_greenCuspidal_mul_moebius_mem_virtualCharacters {L : Type*} [Field L]
    [Algebra k L] [Finite L] {m : ℕ} (hrank : finrank k L = m) (φ : L →ₐ[k] K)
    (θ : MulChar K ℂ) :
    (toClassFunction (fun c ↦ greenCuspidal K θ c * moebius c) (Fin m)).val ∈
      virtualCharacters ℂ (GL (Fin m) k) := by
  classical
  let _ := Fintype.ofFinite k; let _ : Fintype Lˣ := Fintype.ofFinite Lˣ
  let b : (Fin m → k) ≃ₗ[k] L := (finBasisOfFinrankEq k L hrank).equivFun.symm
  let e : GL (Fin m) k ≃* (Module.End k L)ˣ :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.congrLinearEquiv b)
  let j : Lˣ →* GL (Fin m) k := e.symm.toMonoidHom.comp (Units.map (Algebra.lmul k L).toMonoidHom)
  have hj : Function.Injective j :=
    e.symm.injective.comp (Units.map_injective fun _ _ hxy ↦ by simpa using congrArg (· 1) hxy)
  have hj_cls (z : Lˣ) : ofEnd (Matrix.toLin' (j z : Matrix (Fin m) (Fin m) k)) =
      ofEnd (Algebra.lmul k L (z : L)) :=
    ofEnd_eq_of_apply_eq (g' := Algebra.lmul k L (z : L)) b fun x ↦ by
      have h1 : (e (j z) : Module.End k L) (b x) =
          b (Matrix.toLin' (j z : Matrix (Fin m) (Fin m) k) x) := by simp [e]
      have h2 : e (j z) = Units.map (Algebra.lmul k L).toMonoidHom z := e.apply_symm_apply _
      rw [← h1, h2]; rfl
  let H : Subgroup (GL (Fin m) k) := j.range
  let eH : Lˣ ≃* H := MulEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h ↦ hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let ψ : H →* ℂˣ := (θ.toUnitHom.comp (Units.map φ.toMonoidHom)).comp eH.symm.toMonoidHom
  let indF := H.indClassFunction (ClassFunction.ofCharacter (FDRep.ofLinearCharacter ψ).ρ)
  let lhsF : ClassFunction ℂ (GL (Fin m) k) :=
    toClassFunction (fun c ↦ greenCuspidal K θ c * moebius c) (Fin m)
  have hind_val :
      indF.val = H.indClassFun (ClassFunction.ofCharacter (FDRep.ofLinearCharacter ψ).ρ).val :=
    funext fun g ↦ Subgroup.indClassFunction_apply H _ g
  suffices h_eq : lhsF = indF by
    rw [congrArg Subtype.val h_eq, hind_val]
    exact H.indClassFun_mem_virtualCharacters (ClassFunction.ofCharacter_mem_virtualCharacters _)
  let : Invertible (Nat.card (GL (Fin m) k) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine sub_eq_zero.mp (ClassFunction.characterPairing_nondegenerate.left (lhsF - indF) fun h ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero,
    θ.characterPairing_toClassFunction_greenCuspidal_mul_moebius hrank φ hj_cls h,
    ClassFunction.characterPairing_apply, hind_val,
    frobenius_reciprocity_classFunction (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr
      Nat.card_pos.ne')) (ClassFunction.ofCharacter (FDRep.ofLinearCharacter ψ).ρ) h,
    Nat.card_congr eH.symm.toEquiv]
  congr 1
  refine (Fintype.sum_equiv eH.toEquiv _ _ fun z ↦ ?_).trans
    (Finset.sum_congr (congrArg (@Finset.univ H) (Subsingleton.elim _ _)) fun _ _ ↦ rfl)
  have hchar : Representation.character (FDRep.ofLinearCharacter ψ).ρ =
      (FDRep.ofLinearCharacter ψ).character := rfl
  have heHz : (eH.toEquiv z : GL (Fin m) k) = j z := rfl
  rw [ClassFunction.ofCharacter_apply, hchar, heHz]; simp [ψ, eH]

variable [IsAlgClosed K]

/-- For a multiplicative character `θ : MulChar K ℂ` of an algebraically closed extension `K / k`,
the pointwise product `C_θ · μ` lies in `virtualCharSubring k`. -/
theorem greenCuspidal_mul_moebius_mem_virtualCharSubring (θ : MulChar K ℂ) :
    (fun c ↦ greenCuspidal K θ c * moebius c : HallAlgebra k) ∈ virtualCharSubring k := by
  rw [mem_virtualCharSubring_iff]
  rintro (_ | m)
  · suffices (toClassFunction (fun c ↦ greenCuspidal K θ c * moebius c) (Fin 0)).val = 0 by
      rw [this]; exact zero_mem _
    funext g; simp [toClassFunction_apply, greenCuspidal_eq_zero_of_dim_eq_zero K θ]
  · have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
    exact θ.toClassFunction_greenCuspidal_mul_moebius_mem_virtualCharacters
      (FiniteField.finrank_extension k (ringChar k) (m + 1)) IsAlgClosed.lift

/-- Green's cuspidal function `C_θ` of a multiplicative character `θ : MulChar K ℂ` lies in
`virtualCharSubring k`. -/
theorem greenCuspidal_mem_virtualCharSubring (θ : MulChar K ℂ) :
    (greenCuspidal K θ : HallAlgebra k) ∈ virtualCharSubring k := by
  have hI := θ.greenCuspidal_mul_moebius_mem_virtualCharSubring (k := k)
  have h_approx (N : ℕ) : ∃ J ∈ virtualCharSubring k,
      ∀ c : SimilarityClass k, c.dim < N → (greenCuspidal K θ + J : HallAlgebra k) c = 0 := by
    induction N with
    | zero => exact ⟨constOne, constOne_mem_virtualCharSubring, nofun⟩
    | succ N ih =>
      obtain ⟨J, hJ, hJ_vanish⟩ := ih
      let A : HallAlgebra k := fun c ↦ greenCuspidal K θ c * moebius c
      let B : HallAlgebra k := fun c ↦ (J * constOne - J : HallAlgebra k) c * moebius c
      let E : HallAlgebra k := fun c ↦ eigenvalueSum K θ c * moebius c
      refine ⟨(A - B) * constOne, mul_mem (sub_mem hI (pointwiseMul_mem_virtualCharSubring
        (sub_mem (mul_mem hJ constOne_mem_virtualCharSubring) hJ)
        moebius_mem_virtualCharSubring)) constOne_mem_virtualCharSubring, fun c hc ↦ ?_⟩
      have h_add : greenCuspidal K θ + (A - B) * constOne = (E + (A - B)) * constOne := by
        rw [add_mul, ← greenCuspidal_eq_mul_constOne K θ (F := E) (fun _ ↦ rfl)]
      rw [h_add]
      refine mul_apply_eq_zero_of_dim_lt (m := N + 1) (n := 0) (fun a ha ↦ ?_) nofun c hc
      have h0 : ((greenCuspidal K θ + J) * (1 - constOne) ^ 1 : HallAlgebra k) a = 0 :=
        mul_apply_eq_zero_of_dim_lt hJ_vanish (one_sub_constOne_pow_apply_eq_zero 1) a ha
      rw [pow_one, mul_sub, mul_one, add_mul, greenCuspidal_mul_constOne] at h0
      simp only [sub_eq_add_neg, HallAlgebra.add_apply, HallAlgebra.neg_apply, A, B, E] at h0 ⊢
      linear_combination moebius a * h0
  rw [mem_virtualCharSubring_iff]
  intro m
  obtain ⟨J, hJ, hJ0⟩ := h_approx (m + 1)
  have heq : ((greenCuspidal K θ : HallAlgebra k).toClassFunction (Fin m)).val =
      ((-J).toClassFunction (Fin m)).val := by
    funext g
    have h0 := hJ0 (ofEnd (Matrix.toLin' (g : Matrix (Fin m) (Fin m) k))) (by simp)
    simp only [toClassFunction_apply, HallAlgebra.add_apply, HallAlgebra.neg_apply] at h0 ⊢
    linear_combination h0
  rw [heq]
  exact mem_virtualCharSubring_iff.mp (neg_mem hJ) m

/-- **Eigenvalue sums are virtual characters:** for a multiplicative character `θ : MulChar K ℂ`,
`eigenvalueSum K θ ∈ virtualCharSubring k`. -/
theorem eigenvalueSum_mem_virtualCharSubring (θ : MulChar K ℂ) :
    (eigenvalueSum K θ : HallAlgebra k) ∈ virtualCharSubring k := by
  have h : (eigenvalueSum K θ : HallAlgebra k) = -(greenCuspidal K θ * constOne) := by
    rw [greenCuspidal_mul_constOne, neg_neg]
  rw [h]
  exact neg_mem (mul_mem θ.greenCuspidal_mem_virtualCharSubring constOne_mem_virtualCharSubring)

/-- Green's cuspidal function `τ_P = greenTau T P` of an irreducible polynomial `P` lies in
`virtualCharSubring k`. -/
theorem greenTau_mem_virtualCharSubring (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P) :
    greenTau T P ∈ virtualCharSubring k := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero K P hP.degree_pos.ne'
  have h_pow : (((-1 : ℤ) ^ P.natDegree : ℤ) : ℂ) = (-1 : ℂ) ^ P.natDegree := by push_cast; rfl
  rw [greenTau_eq T hP hx, ← h_pow, Int.cast_smul_eq_zsmul]
  exact zsmul_mem (rankPart_mem_virtualCharSubring
    (T.thetaChar _ _).greenCuspidal_mem_virtualCharSubring P.natDegree) _

/-- Green's class function `Ξ_c = labelChar T c` lies in `virtualCharSubring k`. -/
theorem labelChar_mem_virtualCharSubring_of_isAlgClosed (T : MulChar K ℂ) (c : k[X]) :
    labelChar T c ∈ virtualCharSubring k :=
  T.labelChar_mem_virtualCharSubring (fun _ _ hP ↦ T.greenTau_mem_virtualCharSubring hP) c

end MulChar

namespace TauCeti.HallAlgebra

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] [IsAlgClosed K]

/-- **Irreducibility of Green's label characters `Ξ_c`.** Let `c ∈ k[X]` be squarefree with
`c(0) ≠ 0`, let `n` be a finite type of cardinality `deg c`, and suppose `T : MulChar K ℂ` is
injective on `{x | x ^ (|k| ^ deg P - 1) = 1}` for every irreducible factor `P` of `c`. Then the
restriction of `Ξ_c` to `GL_n(k)` is an irreducible character of `GL_n(k)`. -/
theorem toClassFunction_labelChar_mem_irreducibleCharacters (T : MulChar K ℂ) {c : k[X]}
    (hT : ∀ P : k[X], Irreducible P → P ∣ c →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hc_sq : Squarefree c) (hc0 : c.coeff 0 ≠ 0)
    {n : Type*} [Fintype n] [DecidableEq n] (hn : Fintype.card n = c.natDegree) :
    ((labelChar T c).toClassFunction n).val ∈ irreducibleCharacters ℂ (GL n k) := by
  classical
  let _ := Fintype.ofFinite k
  have h_virt : ((labelChar T c).toClassFunction n).val ∈ virtualCharacters ℂ (GL n k) :=
    toClassFunction_mem_virtualCharacters (T.labelChar_mem_virtualCharSubring_of_isAlgClosed c) n
  have h_norm : ClassFunction.characterPairing ((labelChar T c).toClassFunction n)
      ((labelChar T c).toClassFunction n) = 1 := by
    have h_inner := rankInner_labelChar_eq_ite_normalize T hT hc_sq hc0
      (fun P hP _ ↦ IsAlgClosed.exists_aeval_eq_zero K P hP.degree_pos.ne') hc0
    rw [ite_eq_left rfl, ← hn, ← expect_toClassFunction_eq_rankInner n] at h_inner
    rw [ClassFunction.characterPairing_apply, ← h_inner, Finset.expect_eq_sum_div_card,
      div_eq_inv_mul, Finset.card_univ, Fintype.card_eq_nat_card]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← conj_apply_of_mem_virtualCharacters h_virt g, mul_comm]
  let : Invertible (Nat.card (GL n k) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i, hi | hi⟩ := exists_eq_irreducibleCharacter_or_neg h_virt h_norm
  · exact hi ▸ irreducibleCharacter_mem ℂ i
  · exfalso
    have h_pos := toClassFunction_labelChar_one_re_pos T (fun h ↦ hc0 (by simp [h]))
      (IsAlgClosed.splits _) hn
    have h_neg : (((labelChar T c).toClassFunction n).val 1).re = -(characterDegree ℂ i : ℝ) := by
      rw [hi, Pi.neg_apply, irreducibleCharacter_one]
      simp
    linarith [Nat.cast_nonneg (α := ℝ) (characterDegree ℂ i)]

end TauCeti.HallAlgebra
