/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Ideal.SpecialInert
public import TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Ideal.Norm
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Norm
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Completions at special inert primes

At a special inert prime `v` of an extension `F / K` of number fields, the completion `K_v`
is canonically isomorphic to `ℚ_p`, where `p` is the absolute norm of `v`. The extension of
completions at the unique prime `w` above `v` is unramified of degree `[F : K]`, and the residue
field of `F_w` has `p ^ [F : K]` elements. For a CM field over its maximal real subfield this
gives the unramified quadratic extension of `ℚ_p` used in arithmetic level raising.

The proofs use the local degree and ramification formulas for the canonical maps of adic
completions. The ideal-theoretic input is special inertness as in Liu–Tian–Xiao–Zhang–Zhu,
*On the Beilinson–Bloch–Kato conjecture for Rankin–Selberg motives*, Invent. Math. 228 (2022),
Definition 3.3.4.
-/

public section

noncomputable section

open IsDedekindDomain NumberField Rat.HeightOneSpectrum
open scoped AdicCompletionExtension

namespace Ideal.IsSpecialInert

variable {K F : Type*} [Field K] [NumberField K] [Field F] [Algebra K F]

/-- The prime above a special inert prime is the extension of its ideal. -/
def primeAbove {I : Ideal (𝓞 K)} (h : I.IsSpecialInert F) : HeightOneSpectrum (𝓞 F) where
  asIdeal := I.map (algebraMap (𝓞 K) (𝓞 F))
  isPrime := h.isPrime_map
  ne_bot := map_ne_bot_of_ne_bot h.ne_bot

/-- The ideal of the prime above a special inert prime is the mapped ideal. -/
@[simp]
theorem primeAbove_asIdeal {I : Ideal (𝓞 K)} (h : I.IsSpecialInert F) :
    h.primeAbove.asIdeal = I.map (algebraMap (𝓞 K) (𝓞 F)) := (rfl)

/-- The prime constructed by extending a special inert ideal lies over that ideal. -/
instance {I : Ideal (𝓞 K)} (h : I.IsSpecialInert F) : h.primeAbove.asIdeal.LiesOver I :=
  h.primeAbove_asIdeal.symm ▸ h.liesOver_map

variable {v : HeightOneSpectrum (𝓞 K)}

/-- Any height-one prime above a special inert prime is the extended prime. -/
theorem eq_primeAbove (h : v.asIdeal.IsSpecialInert F) (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver v.asIdeal] : w = h.primeAbove := by
  have := h.isMaximal
  apply HeightOneSpectrum.asIdeal_injective
  refine ((IsMaximal.of_liesOver_isMaximal h.primeAbove.asIdeal v.asIdeal).eq_of_le
    w.isPrime.ne_top ?_).symm
  rw [primeAbove_asIdeal]
  exact map_le_iff_le_comap.mpr (w.asIdeal.over_def v.asIdeal).le

private theorem inertiaDeg_rat_eq_one (h : v.asIdeal.IsSpecialInert F) :
    v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 :=
  Nat.eq_one_of_mul_eq_one_left
    ((inertiaDeg_tower (v.under (𝓞 ℚ)).asIdeal v.asIdeal).symm.trans h.inertiaDeg_int_eq_one)

/-- The rational prime under a special inert prime has value equal to its absolute norm. -/
theorem coe_primesEquiv_under (h : v.asIdeal.IsSpecialInert F) :
    (primesEquiv (v.under (𝓞 ℚ)) : ℕ) = v.asIdeal.absNorm := by
  calc
    (primesEquiv (v.under (𝓞 ℚ)) : ℕ) = natGenerator (v.under (𝓞 ℚ)) := rfl
    _ = v.asIdeal.absNorm := by
      simpa only [inertiaDeg_rat_eq_one h, pow_one, Rat.HeightOneSpectrum.absNorm_asIdeal] using
        absNorm_pow_inertiaDeg (v.under (𝓞 ℚ)).asIdeal v.asIdeal

variable [NumberField F]

/-- The canonical embedding of `ℚ_p` into the completion at a special inert prime is an
isomorphism of topological `ℚ`-algebras. -/
def padicEquiv (h : v.asIdeal.IsSpecialInert F) :
    ℚ_[primesEquiv (v.under (𝓞 ℚ))] ≃A[ℚ] v.adicCompletion K := by
  let q := v.under (𝓞 ℚ)
  have he : v.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    Nat.eq_one_of_mul_eq_one_left
      ((ramificationIdx_tower q.asIdeal v.asIdeal).symm.trans h.ramificationIdx_int_eq_one)
  have hdeg : Module.finrank (q.adicCompletion ℚ) (v.adicCompletion K) = 1 := by
    rw [HeightOneSpectrum.finrank_adicCompletion q v, he, inertiaDeg_rat_eq_one h, one_mul]
  let e₁ := adicCompletion.padicEquiv q
  let e₂ := q.adicCompletionExtensionEquiv v hdeg
  -- Compose the ring equivalences since the two comparisons have different scalar rings.
  let e := (Homeomorph.ofClass e₁).symm.trans (Homeomorph.ofClass e₂)
  exact ⟨((RingEquiv.ofClass e₁).symm.trans (RingEquiv.ofClass e₂)).toRatAlgEquiv,
    e.continuous, e.symm.continuous⟩

/-- The isomorphism with `ℚ_p` is given by the canonical map `padicRingHom`. -/
@[simp]
theorem coe_padicEquiv (h : v.asIdeal.IsSpecialInert F) :
    ⇑h.padicEquiv = v.padicRingHom := by
  funext x
  exact DFunLike.congr_fun (RingHom.ext_padic_of_continuous
    (RingEquiv.ofClass h.padicEquiv).toRingHom v.padicRingHom
    h.padicEquiv.continuous v.continuous_padicRingHom) x

/-- Above a special inert prime the completed extension is unramified. -/
theorem isUnramified_adicCompletion (h : v.asIdeal.IsSpecialInert F) :
    TauCeti.IsUnramified (v.adicCompletion K) (h.primeAbove.adicCompletion F) :=
  (HeightOneSpectrum.isUnramified_adicCompletion_iff v h.primeAbove).mpr <| by
    rw [primeAbove_asIdeal, h.ramificationIdx_map]

/-- Above a special inert prime the degree of the completed extension equals the global degree. -/
theorem finrank_adicCompletion (h : v.asIdeal.IsSpecialInert F) :
    Module.finrank (v.adicCompletion K) (h.primeAbove.adicCompletion F) = Module.finrank K F := by
  rw [HeightOneSpectrum.finrank_adicCompletion v h.primeAbove, primeAbove_asIdeal,
    h.ramificationIdx_map, h.inertiaDeg_map, one_mul]

/-- The size of the residue field at the prime above a special inert prime of norm `p` is
`p ^ [F : K]`. -/
theorem natCard_residueField_adicCompletion (h : v.asIdeal.IsSpecialInert F) :
    Nat.card (IsLocalRing.ResidueField (h.primeAbove.adicCompletionIntegers F)) =
      v.asIdeal.absNorm ^ Module.finrank K F := by
  rw [HeightOneSpectrum.natCard_residueField_adicCompletionIntegers_eq_absNorm,
    primeAbove_asIdeal, absNorm_algebraMap_ringOfIntegers]

end Ideal.IsSpecialInert
