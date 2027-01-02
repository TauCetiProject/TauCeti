/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Twist
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import TauCeti.NumberTheory.FundamentalDiscriminant
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.CrossLevel
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-!
# Primitive quadratic twists of newforms

Let `f` be a newform of level `N` and weight `k`, and let `D` be a fundamental discriminant, with
primitive quadratic character `χ_D` of conductor `|D|`
(`TauCeti.Multiquadratic.fundamentalDiscriminantChar`, the splitting character of `ℚ(√D)`). A
newform `g` of level `M` and weight `k` is a **primitive quadratic twist** of `f` by `D` when

`a_q(g) = χ_D(q) a_q(f)` at every prime `q ∤ N M D`,

where `a_q` is the `q`-th Fourier coefficient at `∞`. This is the twist `f ⊗ χ_D` appearing in
the nonvanishing theorems of Bump, Friedberg and Hoffstein for quadratic twists, and in the choice
of auxiliary imaginary quadratic fields in Skinner's converse to the theorem of Gross, Zagier and
Kolyvagin. The predicate is a relation between `f`, `g` and `D`: nothing is assumed about the level
or the nebentypus of `g`, and both are recovered from the relation.

Since `χ_D(q) = ±1` at the primes `q ∤ D`, the relation is symmetric in `f` and `g`, and since
`χ_{D E} = χ_D χ_E` for coprime `D` and `E`, twisting by `D` and then by `E` is twisting by `D E`.
By strong multiplicity one across levels it has exactly one solution `g` for given `f` and `D`,
namely the primitive twist `HeckeRing.GL2.Newform.primitiveTwist f χ_D`, together with its level.
Its nebentypus, read at any common multiple of the levels, is that of `f`, since `χ_D² = 1` away
from `D`; in particular the primitive quadratic twist of a newform of trivial nebentypus has
trivial nebentypus. At `D = 1` the character is trivial and the primitive quadratic twist of `f`
is `f`.

## Main definitions

* `HeckeRing.GL2.Newform.IsPrimitiveQuadraticTwist`: `g` is the primitive quadratic twist of `f`
  by the fundamental discriminant `D`.

## Main results

* `HeckeRing.GL2.Newform.isPrimitiveQuadraticTwist_primitiveTwist`: the primitive twist of `f` by
  `χ_D` is a primitive quadratic twist of `f` by `D`.
* `HeckeRing.GL2.Newform.IsPrimitiveQuadraticTwist.exists_level_eq_and_χ_eq_and_coe_eq`:
  uniqueness: two primitive quadratic twists of `f` by `D` have the same level, the same
  nebentypus and the same function.
* `HeckeRing.GL2.Newform.isPrimitiveQuadraticTwist_iff_level_eq_and_coe_eq_primitiveTwist`:
  the primitive quadratic twists of `f` by `D` are exactly the primitive twist of `f` by `χ_D`.
* `HeckeRing.GL2.Newform.isPrimitiveQuadraticTwist_comm`: the relation is symmetric, so twisting
  a primitive quadratic twist by the same `D` returns `f`.
* `HeckeRing.GL2.Newform.IsPrimitiveQuadraticTwist.χ_comp_unitsMap_eq`,
  `HeckeRing.GL2.Newform.IsPrimitiveQuadraticTwist.χ_eq_one`: the nebentypus of a primitive
  quadratic twist is that of `f`, read at a common multiple of the levels; it is trivial when the
  nebentypus of `f` is.
* `HeckeRing.GL2.Newform.isPrimitiveQuadraticTwist_one_iff`: the primitive quadratic twist by
  `D = 1` is `f` itself.
* `HeckeRing.GL2.Newform.IsPrimitiveQuadraticTwist.trans`: double twisting: twisting by `D` and
  then by a coprime `E` is twisting by `D E`.

## References

* D. Bump, S. Friedberg, J. Hoffstein, *Nonvanishing theorems for L-functions of modular forms and
  their derivatives*, Invent. Math. 102 (1990), Introduction, pp. 543–544.
* C. Skinner, *A converse to a theorem of Gross, Zagier, and Kolyvagin*, Ann. of Math. 191 (2020),
  §3.
* [T. Miyake, *Modular forms*][miyake1989], Theorem 4.6.19, for the uniqueness across levels.
-/

public section

open UpperHalfPlane TauCeti.Multiquadratic

namespace HeckeRing.GL2.Newform

variable {N M M' : ℕ} [NeZero N] [NeZero M] [NeZero M'] {k : ℤ}

/-- `g` is the **primitive quadratic twist** of the newform `f` by the fundamental discriminant
`D`: the `q`-th Fourier coefficient of `g` is `χ_D(q) a_q(f)` at every prime `q` not dividing
`N M D`, where `N` and `M` are the levels of `f` and `g` and `χ_D` is the primitive quadratic
character of `D`. Nothing is assumed about the level or the nebentypus of `g`: by strong
multiplicity one across levels the relation determines `g`, its level and its nebentypus
(`IsPrimitiveQuadraticTwist.exists_level_eq_and_χ_eq_and_coe_eq`), and the primitive twist of `f`
by `χ_D` satisfies it (`isPrimitiveQuadraticTwist_primitiveTwist`). -/
def IsPrimitiveQuadraticTwist (f : Newform N k) (g : Newform M k) (D : ℤ)
    (hD : Int.IsFundamentalDiscr D) : Prop :=
  ∀ q : ℕ, q.Prime → ¬ q ∣ N * M * D.natAbs →
    (qExpansion 1 g.toCuspForm).coeff q =
      fundamentalDiscriminantCharCast ℂ D hD q * (qExpansion 1 f.toCuspForm).coeff q

/-- Unfolding `IsPrimitiveQuadraticTwist`: `a_q(g) = χ_D(q) a_q(f)` at every prime `q ∤ N M D`. -/
theorem isPrimitiveQuadraticTwist_iff {f : Newform N k} {g : Newform M k} {D : ℤ}
    {hD : Int.IsFundamentalDiscr D} :
    f.IsPrimitiveQuadraticTwist g D hD ↔ ∀ q : ℕ, q.Prime → ¬ q ∣ N * M * D.natAbs →
      (qExpansion 1 g.toCuspForm).coeff q =
        fundamentalDiscriminantCharCast ℂ D hD q * (qExpansion 1 f.toCuspForm).coeff q :=
  Iff.rfl

/-- **Symmetry.** If `g` is the primitive quadratic twist of `f` by `D`, then `f` is the primitive
quadratic twist of `g` by `D`, because `χ_D(q)² = 1` at the primes `q ∤ D`. -/
theorem IsPrimitiveQuadraticTwist.symm {f : Newform N k} {g : Newform M k} {D : ℤ}
    {hD : Int.IsFundamentalDiscr D} (h : f.IsPrimitiveQuadraticTwist g D hD) :
    g.IsPrimitiveQuadraticTwist f D hD := fun q hq hqMN ↦ by
  rw [mul_comm M N] at hqMN
  have hqD : IsUnit (q : ZMod D.natAbs) := (ZMod.isUnit_iff_coprime q _).mpr
    (hq.coprime_iff_not_dvd.mpr fun h ↦ hqMN (dvd_mul_of_dvd_right h _))
  -- `χ_D(q)² = 1`, since `χ_D` is quadratic and `q` is prime to `D`
  rw [h q hq hqMN, ← mul_assoc, ← sq, ← MulChar.pow_apply' _ two_ne_zero,
    (fundamentalDiscriminantCharCast_isQuadratic hD).sq_eq_one, MulChar.one_apply hqD, one_mul]

/-- The relation of being a primitive quadratic twist by `D` is symmetric. In particular,
twisting the primitive quadratic twist of `f` by the same `D` returns `f`. -/
theorem isPrimitiveQuadraticTwist_comm {f : Newform N k} {g : Newform M k} {D : ℤ}
    {hD : Int.IsFundamentalDiscr D} :
    f.IsPrimitiveQuadraticTwist g D hD ↔ g.IsPrimitiveQuadraticTwist f D hD :=
  ⟨.symm, .symm⟩

/-- **Uniqueness of the primitive quadratic twist** (strong multiplicity one across levels). Two
primitive quadratic twists of `f` by `D` have the same level, the same nebentypus and the same
function on `ℍ`. -/
theorem IsPrimitiveQuadraticTwist.exists_level_eq_and_χ_eq_and_coe_eq {f : Newform N k}
    {g : Newform M k} {g' : Newform M' k} {D : ℤ} {hD : Int.IsFundamentalDiscr D}
    (hg : f.IsPrimitiveQuadraticTwist g D hD) (hg' : f.IsPrimitiveQuadraticTwist g' D hD) :
    ∃ hMM' : M = M', (hMM' ▸ g.χ) = g'.χ ∧ ⇑g.toCuspForm = ⇑g'.toCuspForm := by
  have := hD.neZero_natAbs
  refine exists_level_eq_and_χ_eq_and_coe_eq_of_forall_notMem_prime_qExpansion_coeff_eq g g'
    (N * D.natAbs).primeFactors fun p hp hpS hpMM' ↦ ?_
  have hpND : ¬ p ∣ N * D.natAbs := fun h ↦
    hpS (Nat.mem_primeFactors.mpr ⟨hp, h, mul_ne_zero (NeZero.ne N) (NeZero.ne _)⟩)
  have hpM := hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_mul_right_right hpMM')
  have hpM' := hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_mul_left_right hpMM')
  simp only [hp.dvd_mul, not_or] at hpND
  rw [hg p hp (by simp only [hp.dvd_mul, not_or]; exact ⟨⟨hpND.1, hpM⟩, hpND.2⟩),
    hg' p hp (by simp only [hp.dvd_mul, not_or]; exact ⟨⟨hpND.1, hpM'⟩, hpND.2⟩)]

/-- **Existence of the primitive quadratic twist.** The primitive twist of `f` by the character
`χ_D` of the fundamental discriminant `D` is a primitive quadratic twist of `f` by `D`. (The
instance `NeZero |D|` follows from `hD` by `Int.IsFundamentalDiscr.neZero_natAbs`.) -/
@[simp]
theorem isPrimitiveQuadraticTwist_primitiveTwist (f : Newform N k) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs] :
    f.IsPrimitiveQuadraticTwist (f.primitiveTwist (fundamentalDiscriminantCharCast ℂ D hD)) D hD :=
  fun q hq hqND ↦ by
    simp only [hq.dvd_mul, not_or] at hqND
    exact qExpansion_coeff_primitiveTwist f _ hq (hq.coprime_iff_not_dvd.mpr hqND.1.1)
      (hq.coprime_iff_not_dvd.mpr hqND.2)

/-- Every newform has a primitive quadratic twist by every fundamental discriminant. -/
theorem exists_isPrimitiveQuadraticTwist (f : Newform N k) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M k), f.IsPrimitiveQuadraticTwist g D hD :=
  have := hD.neZero_natAbs
  ⟨_, inferInstance, _, f.isPrimitiveQuadraticTwist_primitiveTwist hD⟩

/-- **The primitive quadratic twists of `f` by `D` are exactly the primitive twist of `f` by
`χ_D`**: `g` is a primitive quadratic twist of `f` by `D` if and only if it has the level of the
primitive twist and is the same function. -/
theorem isPrimitiveQuadraticTwist_iff_level_eq_and_coe_eq_primitiveTwist
    {f : Newform N k} {g : Newform M k} {D : ℤ} {hD : Int.IsFundamentalDiscr D} [NeZero D.natAbs] :
    f.IsPrimitiveQuadraticTwist g D hD ↔
      M = f.primitiveTwistLevel (fundamentalDiscriminantCharCast ℂ D hD) ∧
        ⇑g.toCuspForm =
          ⇑(f.primitiveTwist (fundamentalDiscriminantCharCast ℂ D hD)).toCuspForm := by
  refine ⟨fun hg ↦ ?_, fun ⟨hM, hg⟩ ↦ ?_⟩
  · obtain ⟨hM, -, hg⟩ := hg.exists_level_eq_and_χ_eq_and_coe_eq
      (f.isPrimitiveQuadraticTwist_primitiveTwist hD)
    exact ⟨hM, hg⟩
  · subst hM
    rw [isPrimitiveQuadraticTwist_iff, hg]
    exact f.isPrimitiveQuadraticTwist_primitiveTwist hD

/-- **The nebentypus of a primitive quadratic twist.** If `g` is the primitive quadratic twist of
`f` by `D`, then the nebentypus of `g`, read at any common multiple `L` of the levels, is that of
`f`: the nebentypus of the primitive twist is `χ χ_D²`, and `χ_D² = 1` away from `D`. -/
theorem IsPrimitiveQuadraticTwist.χ_comp_unitsMap_eq {f : Newform N k} {g : Newform M k} {D : ℤ}
    {hD : Int.IsFundamentalDiscr D} (hg : f.IsPrimitiveQuadraticTwist g D hD) {L : ℕ}
    (hML : M ∣ L) (hNL : N ∣ L) :
    g.χ.comp (ZMod.unitsMap hML) = f.χ.comp (ZMod.unitsMap hNL) := by
  rcases eq_or_ne L 0 with rfl | hL
  · -- no prime is prime to `0`, so the comparison of nebentypes at level `0` is unconditional
    exact χ_comp_unitsMap_eq_of_forall_notMem_prime_qExpansion_coeff_eq g f hML hNL (S := ∅)
      fun p hp hp0 _ ↦ absurd ((Nat.coprime_zero_right p).mp hp0) hp.ne_one
  have : NeZero L := ⟨hL⟩
  have := hD.neZero_natAbs
  set ψ := fundamentalDiscriminantCharCast ℂ D hD
  -- compare `g` with the primitive twist at `Q = L |D| T`, where `T` is the level of the twist
  set T := f.primitiveTwistLevel ψ
  set Q := L * D.natAbs * T
  have : NeZero Q := ⟨mul_ne_zero (mul_ne_zero (NeZero.ne L) (NeZero.ne _)) (NeZero.ne T)⟩
  have hLQ : L ∣ Q := (dvd_mul_right L _).trans (dvd_mul_right _ T)
  have hDQ : D.natAbs ∣ Q := (dvd_mul_left _ L).trans (dvd_mul_right _ T)
  have hTQ : T ∣ Q := dvd_mul_left T _
  have hgT := χ_comp_unitsMap_eq_of_forall_notMem_prime_qExpansion_coeff_eq g (f.primitiveTwist ψ)
    (hML.trans hLQ) hTQ (S := ∅) fun p hp hpQ _ ↦ by
      have hpN := hpQ.coprime_dvd_right (hNL.trans hLQ)
      have hpD := hpQ.coprime_dvd_right hDQ
      have hpM := hpQ.coprime_dvd_right (hML.trans hLQ)
      rw [hg p hp (by simp only [hp.dvd_mul, not_or, ← hp.coprime_iff_not_dvd]; tauto),
        qExpansion_coeff_primitiveTwist f ψ hp hpN hpD]
  rw [primitiveTwist_χ_comp_unitsMap f ψ hTQ (hNL.trans hLQ) hDQ] at hgT
  -- `ψ² = 1` on the units modulo `|D|`
  have hψ : (ψ.toUnitHom.comp (ZMod.unitsMap hDQ)) ^ 2 = 1 := by
    ext u
    simp only [pow_apply, MonoidHom.comp_apply, Units.val_pow_eq_pow_val,
      MulChar.coe_toUnitHom, one_apply, Units.val_one]
    rw [← MulChar.pow_apply_coe, (fundamentalDiscriminantCharCast_isQuadratic hD).sq_eq_one,
      MulChar.one_apply_coe]
  refine (MonoidHom.cancel_right (ZMod.unitsMap_surjective hLQ)).mp ?_
  rw [MonoidHom.comp_assoc, MonoidHom.comp_assoc, ZMod.unitsMap_comp, ZMod.unitsMap_comp]
  exact hgT.trans (mul_eq_left.mpr hψ)

/-- **The primitive quadratic twist of a newform of trivial nebentypus has trivial
nebentypus.** -/
theorem IsPrimitiveQuadraticTwist.χ_eq_one {f : Newform N k} {g : Newform M k} {D : ℤ}
    {hD : Int.IsFundamentalDiscr D} (hg : f.IsPrimitiveQuadraticTwist g D hD) (hf : f.χ = 1) :
    g.χ = 1 := by
  have hML : M ∣ M * N := dvd_mul_right M N
  refine (MonoidHom.cancel_right (ZMod.unitsMap_surjective hML)).mp ?_
  rw [hg.χ_comp_unitsMap_eq hML (dvd_mul_left N M), hf, MonoidHom.one_comp, MonoidHom.one_comp]

/-- **The primitive quadratic twist by `D = 1`.** A newform `g` is the primitive quadratic twist
of `f` by the trivial discriminant `1` exactly when it is `f`: same level, same nebentypus and same
function on `ℍ`. -/
theorem isPrimitiveQuadraticTwist_one_iff {f : Newform N k} {g : Newform M k} :
    f.IsPrimitiveQuadraticTwist g 1 Int.isFundamentalDiscr_one ↔
      ∃ hNM : N = M, (hNM ▸ f.χ) = g.χ ∧ ⇑f.toCuspForm = ⇑g.toCuspForm := by
  -- `χ_1` is the trivial character of level `1`
  have h1 (q : ℕ) : fundamentalDiscriminantCharCast ℂ 1 Int.isFundamentalDiscr_one q = 1 := by
    rw [(fundamentalDiscriminantCharCast_eq_one_iff _).mpr rfl,
      MulChar.one_apply ((ZMod.isUnit_iff_coprime q _).mpr (Nat.coprime_one_right q))]
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hfg⟩ q _ _ ↦ ?_⟩
  · refine exists_level_eq_and_χ_eq_and_coe_eq_of_forall_notMem_prime_qExpansion_coeff_eq f g ∅
      fun p hp _ hpNM ↦ ?_
    rw [h p hp (by rwa [Int.natAbs_one, mul_one, ← hp.coprime_iff_not_dvd]),
      h1, one_mul]
  · rw [h1, one_mul, hfg]

/-- **Double twisting.** If `g` is the primitive quadratic twist of `f` by `D` and `h` is the
primitive quadratic twist of `g` by `E`, with `D` and `E` coprime, then `h` is the primitive
quadratic twist of `f` by the fundamental discriminant `D E`, because `χ_{D E} = χ_D χ_E`. The
relation is asserted at every prime `q ∤ N M' D E`, including the primes dividing the level `M`
of `g`. -/
theorem IsPrimitiveQuadraticTwist.trans {f : Newform N k} {g : Newform M k} {h : Newform M' k}
    {D E : ℤ} {hD : Int.IsFundamentalDiscr D} {hE : Int.IsFundamentalDiscr E}
    (hg : f.IsPrimitiveQuadraticTwist g D hD) (hh : g.IsPrimitiveQuadraticTwist h E hE)
    (hDE : IsCoprime D E) :
    f.IsPrimitiveQuadraticTwist h (D * E) (hD.mul hE hDE) := by
  have := (hD.mul hE hDE).neZero_natAbs
  set ψ := fundamentalDiscriminantCharCast ℂ (D * E) (hD.mul hE hDE)
  -- `h` and the primitive twist of `f` by `χ_{D E}` agree at the primes away from `N M D E`, so
  -- strong multiplicity one across levels identifies them
  obtain ⟨hM', -, hcoe⟩ :=
    exists_level_eq_and_χ_eq_and_coe_eq_of_forall_notMem_prime_qExpansion_coeff_eq h
      (f.primitiveTwist ψ) (N * M * (D * E).natAbs).primeFactors fun p hp hpS hpM' ↦ by
        have hp0 : N * M * (D * E).natAbs ≠ 0 :=
          mul_ne_zero (mul_ne_zero (NeZero.ne N) (NeZero.ne M)) (NeZero.ne _)
        have hpNMDE : ¬ p ∣ N * M * (D * E).natAbs := fun hdvd ↦
          hpS (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hp0⟩)
        have hpM'' := hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_mul_right_right hpM')
        have hpDE := hp.coprime_iff_not_dvd.mpr fun h ↦ hpNMDE (dvd_mul_of_dvd_right h _)
        rw [Int.natAbs_mul] at hpNMDE
        simp only [hp.dvd_mul, not_or] at hpNMDE
        have hψ := fundamentalDiscriminantChar_mul hD hE hDE p
        simp only [Int.cast_natCast] at hψ
        rw [hh p hp (by simp only [hp.dvd_mul, not_or]; exact ⟨⟨hpNMDE.1.2, hpM''⟩, hpNMDE.2.2⟩),
          hg p hp (by simp only [hp.dvd_mul, not_or]; exact ⟨hpNMDE.1, hpNMDE.2.1⟩),
          qExpansion_coeff_primitiveTwist f ψ hp (hp.coprime_iff_not_dvd.mpr hpNMDE.1.1) hpDE]
        simp only [ψ, fundamentalDiscriminantCharCast_apply, hψ, Int.cast_mul]
        ring
  exact isPrimitiveQuadraticTwist_iff_level_eq_and_coe_eq_primitiveTwist.mpr ⟨hM', hcoe⟩

/-! ### Checks -/

/-- `Δ` is not its own primitive quadratic twist by `5`: at `q = 2`, where `χ_5(2) = -1`, the
predicate demands `a_2 = 24`, whereas `τ(2) = -24`. -/
example (h5 : Int.IsFundamentalDiscr 5) :
    ¬ TauCeti.discriminantNewform.IsPrimitiveQuadraticTwist TauCeti.discriminantNewform 5 h5 := by
  intro h
  have h2 := h 2 Nat.prime_two (by decide)
  have hχ : fundamentalDiscriminantCharCast ℂ 5 h5 (2 : ℕ) = -1 := by
    rw [fundamentalDiscriminantCharCast_apply, Nat.cast_ofNat,
      (fundamentalDiscriminantChar_two_eq_neg_one_iff h5).mpr (by decide)]
    simp
  rw [hχ, TauCeti.coe_discriminantNewform, TauCeti.ModularForm.discriminant_qExpansion_coeff_two]
    at h2
  norm_num at h2

end HeckeRing.GL2.Newform
