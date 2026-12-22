/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Fricke
public import TauCeti.NumberTheory.ModularForms.Newforms.Twist
public import TauCeti.NumberTheory.ModularForms.SelfDual
import TauCeti.NumberTheory.ModularForms.Newforms.PeterssonAdjoint
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Basic

/-!
# Self-dual newforms

The dual of a newform `f` of nebentypus `χ` is its conjugate newform `f_ρ`, whose
`q`-expansion coefficients are the complex conjugates of those of `f` and whose nebentypus is
`χ⁻¹`. A newform is **self-dual** when it equals its dual. Since a cusp form is determined by its
`q`-expansion, this happens exactly when every Fourier coefficient of `f` is real; the nebentypus
of a self-dual newform is then a real character, `χ⁻¹ = χ`. Every newform of trivial nebentypus
is self-dual.

Self-duality is the hypothesis under which the Fricke involution acts on `f` by a scalar. In
general `𝒲_N f = λ_N(f) • f_ρ` for the Fricke pseudo-eigenvalue `λ_N(f)`, so for a self-dual
newform `𝒲_N f = λ_N(f) • f`. Moreover `λ_N(f) λ_N(f_ρ) = (-1) ^ k`, so `λ_N(f) ^ 2 = (-1) ^ k`,
and the sign `i ^ k λ_N(f)` of the functional equation of `L(s, f)` is `1` or `-1`, in every
weight and for every real nebentypus.

Every newform equals its dual up to a primitive twist: `f_ρ` is the primitive twist of `f` by
`χ⁻¹` (`HeckeRing.GL2.Newform.coe_primitiveTwist_dirichletLift_inv`). So a self-dual newform is
its own twist by its real nebentypus `χ`, and its coefficient `a_p` vanishes at every prime
`p ∤ N` with `χ(p) ≠ 1`. Conversely, if `χ⁻¹ = χ`, it suffices to check this vanishing outside
any chosen finite set of primes to conclude that the newform is self-dual.

## Main definitions

* `HeckeRing.GL2.Newform.IsSelfDual`: the newform equals its conjugate newform.

## Main results

* `HeckeRing.GL2.Newform.isSelfDual_iff_forall_im_coeff_eq_zero`: a newform is self-dual if and
  only if all of its Fourier coefficients are real.
* `HeckeRing.GL2.Newform.isSelfDual_of_χ_eq_one`: newforms of trivial nebentypus are self-dual.
* `HeckeRing.GL2.Newform.IsSelfDual.inv_χ`: a self-dual newform has a real nebentypus.
* `HeckeRing.GL2.Newform.IsSelfDual.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul`:
  `𝒲_N f = λ_N(f) • f` for a self-dual newform.
* `HeckeRing.GL2.Newform.isSelfDual_iff_exists_normalizedFrickeOperatorCusp_eq_smul`: conversely,
  a newform is an eigenvector of `𝒲_N` only if it is self-dual.
* `HeckeRing.GL2.Newform.IsSelfDual.I_zpow_mul_frickePseudoEigenvalue_eq_one_or_neg_one`: the
  sign `i ^ k λ_N(f)` of a self-dual newform is `1` or `-1`.
* `HeckeRing.GL2.Newform.IsSelfDual.coe_primitiveTwist_dirichletLift`: a self-dual newform is its
  own primitive twist by its nebentypus.
* `HeckeRing.GL2.Newform.IsSelfDual.qExpansion_coeff_eq_zero_of_dirichletLift_ne_one`: a self-dual
  newform has `a_p = 0` at every prime `p ∤ N` with `χ(p) ≠ 1`.

## Provenance

David Roe introduced the newform self-duality predicate and its Fourier criteria in
[Tau Ceti #13227](https://github.com/TauCetiProject/TauCeti/pull/13227).
Ramin Takloo-Bighash and Xiangmiao Yin identified this predicate with self-duality of the
underlying modular form, using their criterion from [AINTLIB #5216](https://github.com/CBirkbeck/AINTLIB/pull/5216).

## References

* A. O. L. Atkin and W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of `W`-operators*,
  Invent. Math. **48** (1978), 221–243.
* [T. Miyake, *Modular forms*][miyake1989], §4.6.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- A newform is **self-dual** when it equals its conjugate newform `f_ρ`, the newform with the
complex-conjugate Fourier coefficients and the inverse nebentypus. Equivalently, all of its
Fourier coefficients are real (`isSelfDual_iff_forall_im_coeff_eq_zero`). -/
def IsSelfDual (f : Newform N k) : Prop :=
  f.conj = f

/-- The defining equation of self-duality: `f_ρ = f`. -/
theorem isSelfDual_iff_conj_eq (f : Newform N k) : f.IsSelfDual ↔ f.conj = f :=
  Iff.rfl

/-- Self-duality of a newform can be checked on its underlying cusp form. -/
theorem isSelfDual_iff_toCuspForm (f : Newform N k) :
    f.IsSelfDual ↔ ModularFormClass.IsSelfDual f.toCuspForm := by
  rw [isSelfDual_iff_conj_eq,
    ModularFormClass.isSelfDual_iff_conj_eq (Gamma1_map_le_conjAct_inv_J N),
    ← CuspForm.coe_conj_toModularForm, ← toCuspForm_conj]
  constructor
  · intro h
    rw [h]
  · intro h
    have he := congrArg (fun g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k ↦ ⇑g) h
    exact Newform.ext (DFunLike.coe_injective he)

/-- **A newform is self-dual if and only if all its Fourier coefficients are real.** -/
theorem isSelfDual_iff_forall_im_coeff_eq_zero (f : Newform N k) :
    f.IsSelfDual ↔ ∀ n : ℕ, ((qExpansion 1 f.toCuspForm).coeff n).im = 0 :=
  (isSelfDual_iff_toCuspForm f).trans
    (ModularFormClass.isSelfDual_iff_forall_im_coeff_eq_zero _ one_pos
      (one_mem_strictPeriods_Gamma1_map N))

/-- A newform is self-dual exactly when each Fourier coefficient is fixed by conjugation. -/
theorem isSelfDual_iff_forall_conj_coeff_eq (f : Newform N k) :
    f.IsSelfDual ↔ ∀ n : ℕ, starRingEnd ℂ ((qExpansion 1 f.toCuspForm).coeff n) =
      (qExpansion 1 f.toCuspForm).coeff n := by
  simpa only [Complex.conj_eq_iff_im] using isSelfDual_iff_forall_im_coeff_eq_zero f

/-- **A newform of trivial nebentypus is self-dual.** -/
theorem isSelfDual_of_χ_eq_one (f : Newform N k) (hχ : f.χ = 1) : f.IsSelfDual :=
  f.conj_eq_self_of_χ_eq_one hχ

namespace IsSelfDual

variable {f : Newform N k}

/-- **The nebentypus of a self-dual newform is real**: it equals its inverse, the nebentypus of
the conjugate newform. -/
theorem inv_χ (hf : f.IsSelfDual) : f.χ⁻¹ = f.χ := by
  rw [← χ_conj, hf]

/-- **The Fricke involution acts on a self-dual newform by its pseudo-eigenvalue**:
`𝒲_N f = λ_N(f) • f`. -/
theorem normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul (hf : f.IsSelfDual) :
    normalizedFrickeOperatorCusp k f.toCuspForm = f.frickePseudoEigenvalue • f.toCuspForm := by
  rw [f.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul, hf]

/-- **The square of the pseudo-eigenvalue of a self-dual newform** is `λ_N(f) ^ 2 = (-1) ^ k`. -/
theorem frickePseudoEigenvalue_sq (hf : f.IsSelfDual) :
    f.frickePseudoEigenvalue ^ 2 = (-1 : ℂ) ^ k := by
  have h := f.frickePseudoEigenvalue_mul_frickePseudoEigenvalue_conj
  rwa [hf, ← sq] at h

/-- **The sign `i ^ k λ_N(f)` of a self-dual newform is `1` or `-1`**, in every weight: its square
is `i ^ (2k) λ_N(f) ^ 2 = (-1) ^ k (-1) ^ k = 1`. -/
theorem I_zpow_mul_frickePseudoEigenvalue_eq_one_or_neg_one (hf : f.IsSelfDual) :
    Complex.I ^ k * f.frickePseudoEigenvalue = 1 ∨
      Complex.I ^ k * f.frickePseudoEigenvalue = -1 := by
  refine sq_eq_one_iff.mp ?_
  rw [mul_pow, hf.frickePseudoEigenvalue_sq, sq (Complex.I ^ k), ← mul_zpow, Complex.I_mul_I,
    ← mul_zpow, neg_one_mul, neg_neg, one_zpow]

/-- **The zero-extended nebentypus of a self-dual newform is real**: `χ⁻¹ = χ`. -/
theorem inv_dirichletLift (hf : f.IsSelfDual) : f.dirichletLift⁻¹ = f.dirichletLift := by
  rw [← dirichletLift_conj, hf]

/-- **A self-dual newform is a self-twist by its nebentypus**: twisting by `χ` does not change its
level (`coe_primitiveTwist_dirichletLift`). -/
theorem primitiveTwistLevel_dirichletLift (hf : f.IsSelfDual) :
    f.primitiveTwistLevel f.dirichletLift = N := by
  rw [← hf.inv_dirichletLift, primitiveTwistLevel_dirichletLift_inv]

/-- **A self-dual newform is a self-twist by its nebentypus**: the primitive twist of a self-dual
newform `f` of nebentypus `χ` by `χ` is `f`. Since `χ = χ⁻¹`, this twist is the conjugate newform
(`coe_primitiveTwist_dirichletLift_inv`), which is `f`. For a nontrivial real `χ` it is a
nontrivial quadratic self-twist. -/
theorem coe_primitiveTwist_dirichletLift (hf : f.IsSelfDual) :
    ⇑(f.primitiveTwist f.dirichletLift).toCuspForm = ⇑f.toCuspForm := by
  rw [← hf.inv_dirichletLift, coe_primitiveTwist_dirichletLift_inv, hf]

/-- **The coefficients of a self-dual newform vanish where its nebentypus is not `1`**: at a prime
`p ∤ N` with `χ(p) ≠ 1`, `a_p(f) = 0`. Indeed `f` is its own twist by `χ`
(`coe_primitiveTwist_dirichletLift`), so `a_p = χ(p) a_p`
(`qExpansion_coeff_eq_zero_of_coe_primitiveTwist_eq`). -/
theorem qExpansion_coeff_eq_zero_of_dirichletLift_ne_one (hf : f.IsSelfDual) {p : ℕ}
    (hp : p.Prime) (hpN : p.Coprime N) (hχ : f.dirichletLift p ≠ 1) :
    (qExpansion 1 f.toCuspForm).coeff p = 0 :=
  f.qExpansion_coeff_eq_zero_of_coe_primitiveTwist_eq f.dirichletLift
    hf.coe_primitiveTwist_dirichletLift hp hpN hpN hχ

end IsSelfDual

/-- A newform is self-dual if and only if its nebentypus equals its inverse and its Fourier
coefficient vanishes at each good prime outside `S` where the nebentypus differs from one. -/
theorem isSelfDual_iff_inv_χ_eq_and_forall_notMem_prime_coeff_eq_zero_of_χ_apply_ne_one
    (f : Newform N k) (S : Finset ℕ) :
    f.IsSelfDual ↔ f.χ⁻¹ = f.χ ∧
      ∀ (p : ℕ) (_ : p.Prime) (hpN : p.Coprime N), p ∉ S →
        (f.χ (ZMod.unitOfCoprime p hpN) : ℂ) ≠ 1 →
          (qExpansion 1 f.toCuspForm).coeff p = 0 := by
  constructor
  · intro hf
    refine ⟨hf.inv_χ, fun p hp hpN _ hχ ↦ ?_⟩
    apply hf.qExpansion_coeff_eq_zero_of_dirichletLift_ne_one hp hpN
    rwa [dirichletLift_def, ← ZMod.coe_unitOfCoprime p hpN, MulChar.ofUnitHom_coe]
  · rintro ⟨hχ, hvan⟩
    rw [isSelfDual_iff_conj_eq]
    apply eq_of_forall_notMem_prime_eigenvalue_eq (S := S) (by rwa [χ_conj])
    intro p hp hpN hpS
    refine (f.eigenvalue_conj ⟨p, hp.pos⟩ hpN).trans ?_
    by_cases hpχ : (f.χ (ZMod.unitOfCoprime p hpN) : ℂ) = 1
    · have h := f.toEigenformAwayFromLevel.eigenvalue_eq_mul_conj hp hpN
      simpa only [hpχ, one_mul] using h.symm
    · rw [← f.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN, PNat.mk_coe,
        hvan p hp hpN hpS hpχ, map_zero]

/-- **A newform is an eigenvector of the Fricke involution exactly when it is self-dual.** Since
`𝒲_N f = λ_N(f) • f_ρ`, an equation `𝒲_N f = c • f` makes `f_ρ` a multiple of `f`; comparing
the normalized first Fourier coefficients gives `c = λ_N(f)` and `f_ρ = f`. -/
theorem isSelfDual_iff_exists_normalizedFrickeOperatorCusp_eq_smul (f : Newform N k) :
    f.IsSelfDual ↔ ∃ c : ℂ, normalizedFrickeOperatorCusp k f.toCuspForm = c • f.toCuspForm := by
  refine ⟨fun hf ↦ ⟨_, hf.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul⟩, ?_⟩
  rintro ⟨c, hc⟩
  have h := f.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul.symm.trans hc
  have h1 := congrArg (fun g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k ↦ (qExpansion 1 g).coeff 1) h
  simp only [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (one_mem_strictPeriods_Gamma1_map N), PowerSeries.coeff_smul, qExpansion_coeff_one,
    smul_eq_mul, mul_one] at h1
  rw [← h1] at h
  exact Newform.ext (smul_right_injective _ f.frickePseudoEigenvalue_ne_zero h)

end HeckeRing.GL2.Newform
