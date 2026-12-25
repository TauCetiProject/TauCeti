/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Coordinates
public import TauCeti.NumberTheory.LocalField.Anabelian.NumericalInvariants
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.RingTheory.RootsOfUnity.PPower
public import TauCeti.Topology.Algebra.Group.DerivedSeries
import TauCeti.Data.Nat.GCD
import TauCeti.GroupTheory.Torsion.Basic
import TauCeti.NumberTheory.LocalField.InertiaDegree
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Basic
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.LocalField.UnitFiltration.Structure
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.DerivedSeries.Quotient
import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Basic

/-!
# The numerical invariants of the abelianized Galois group of a `p`-adic field

Let `K` be a finite extension of `ℚ_[p]` of degree `d`, with residue field of cardinality
`q = p ^ f`, absolute ramification index `e` and `p ^ a` roots of unity of `p`-power order. Local
class field theory, through the Artin coordinates `𝒪[K]ˣ × ℤ̂ ≃ G_K^ab` attached to a uniformizer,
the Teichmüller splitting `𝒪[K]ˣ ≃ μ_{q-1}(K) × U(K,1)` and the structure
`U(K,1) ≃ ℤ_[p]^d × μ_{p^∞}(K)` of the principal units, describes the abelianized absolute Galois
group as

`G_K^ab ≃ₜ* ℤ_[p]^d × ℤ̂ × μ(K)`,

where `μ(K)` is the finite group of roots of unity of `K`, of order `(q - 1) p ^ a`.

The numerical invariants of an abstract abelian group defined in
`TauCeti.NumberTheory.LocalField.Anabelian.NumericalInvariants` are designed to read these numbers
off such a group, so on `G_K^ab` they compute `p`, `d`, `f`, `a` and `e`. Since those invariants
are preserved by every group isomorphism, any isomorphism `G_K^ab ≃* G_{K'}^ab`, continuous or not,
forces `K` and `K'` to have the same residue characteristic, degree, residue field cardinality,
absolute ramification index and number of `p`-power roots of unity.

## Main results

* `TauCeti.LocalAnabelian.nonempty_continuousMulEquiv_absoluteGaloisGroupAbelianization`:
  `G_K^ab ≃ₜ* ℤ_[p]^d × ℤ̂ × μ(K)`.
* `TauCeti.LocalAnabelian.natCard_torsion_absoluteGaloisGroupAbelianization`: the torsion of
  `G_K^ab` has `(q - 1) p ^ a` elements.
* `TauCeti.LocalAnabelian.residuePrime_absoluteGaloisGroupAbelianization`,
  `TauCeti.LocalAnabelian.localDegree_absoluteGaloisGroupAbelianization`,
  `TauCeti.LocalAnabelian.residueDegree_absoluteGaloisGroupAbelianization`,
  `TauCeti.LocalAnabelian.pow_logPrimaryTorsion_absoluteGaloisGroupAbelianization` and
  `TauCeti.LocalAnabelian.ramificationIndex_absoluteGaloisGroupAbelianization`: the numerical
  invariants of `G_K^ab` are `p`, `d`, `f`, `a` and `e`.
* `TauCeti.LocalAnabelian.eq_of_mulEquiv_absoluteGaloisGroupAbelianization`: these numbers are
  recovered from the abstract group `G_K^ab`; so are they from `G_K`
  (`TauCeti.LocalAnabelian.eq_of_continuousMulEquiv_absoluteGaloisGroup`) and from its maximal
  `n`-step solvable quotients, `n ≥ 1`
  (`TauCeti.LocalAnabelian.eq_of_continuousMulEquiv_solvableQuotient`), through their
  abelianizations.

## References

* Y. Hoshi, *Introduction to mono-anabelian geometry*, Lemma 3.4 and Proposition 3.6.
* S. Mochizuki, *A version of the Grothendieck conjecture for p-adic local fields*,
  Proposition 1.2.
* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  Proposition 3.1.
-/

public section

noncomputable section

open CommGroup (torsion)
open ValuativeRel

namespace TauCeti.LocalAnabelian

section Regroup

variable (A F B Z : Type*) [Mul A] [Add F] [Mul B] [Mul Z]
  [TopologicalSpace A] [TopologicalSpace F] [TopologicalSpace B] [TopologicalSpace Z]

/-- The regrouping `(A × (F × B)) × Z ≃ (F × Z) × (A × B)` of the factors of `G_K^ab`, with the
factors `F × B` and `F × Z` written additively. -/
private def regroupContinuousMulEquiv :
    (A × Multiplicative (F × Additive B)) × Z ≃ₜ*
      Multiplicative (F × Additive Z) × (A × B) where
  toFun x := (.ofAdd (x.1.2.toAdd.1, .ofMul x.2), (x.1.1, x.1.2.toAdd.2.toMul))
  invFun y := ((y.2.1, .ofAdd (y.1.toAdd.1, .ofMul y.2.2)), y.1.toAdd.2.toMul)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    have h := continuous_toAdd.comp (continuous_snd.comp continuous_fst)
    (continuous_ofAdd.comp ((continuous_fst.comp h).prodMk
      (continuous_ofMul.comp continuous_snd))).prodMk
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_toMul.comp (continuous_snd.comp h)))
  continuous_invFun :=
    have h := continuous_toAdd.comp continuous_fst
    ((continuous_fst.comp continuous_snd).prodMk (continuous_ofAdd.comp
      ((continuous_fst.comp h).prodMk (continuous_ofMul.comp
        (continuous_snd.comp continuous_snd))))).prodMk
          (continuous_toMul.comp (continuous_snd.comp h))

end Regroup

section Structure

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]

/-- **The structure of `G_K^ab`** [Mochizuki 1997, Prop. 1.2]. For a finite extension `K` of
`ℚ_[p]`, the abelianized absolute Galois group is `ℤ_[p]^[K : ℚ_[p]] × ℤ̂ × μ(K)` as a topological
group, where `μ(K)` is the group of roots of unity of `K`. -/
theorem nonempty_continuousMulEquiv_absoluteGaloisGroupAbelianization :
    Nonempty (Field.absoluteGaloisGroupAbelianization K ≃ₜ*
      Multiplicative (((Fin (Module.finrank ℚ_[p] K) → ℤ_[p]) × Additive zHat.{0}) ×
        Additive (torsion Kˣ))) := by
  have := FinitePadicExtension.charZero K p
  have := charP_residueField K p
  have hp : ringChar 𝓀[K] = p := ringChar.eq 𝓀[K] p
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := K)
  obtain ⟨u⟩ := nonempty_continuousMulEquiv_unitFiltration_one (K := K) p
  -- `G_K^ab ≃ 𝒪[K]ˣ × ℤ̂ ≃ (μ_{q-1}(K) × U(K,1)) × ℤ̂`.
  let o : 𝒪[K]ˣ ≃ₜ* unitFiltration K 0 :=
    .ofBijectiveOfCompact unitFiltrationZeroEquivIntegerUnits.symm
      continuous_unitFiltrationZeroEquivIntegerUnits_symm
      unitFiltrationZeroEquivIntegerUnits.symm.bijective
  let a := (ClassFieldTheory.artinCoordinateEquiv hϖ).symm.trans
    ((o.trans (unitFiltrationZeroEquivProd K)).prodCongr (.refl zHat.{0}))
  -- `μ_{q-1}(K) × μ_{p^∞}(K) ≃ μ(K)`, an isomorphism of finite discrete groups.
  let t₀ : rootsOfUnity (Nat.card 𝓀[K] - 1) K × pPowerRootsOfUnity p K ≃* torsion Kˣ :=
    (MulEquiv.prodCongr (.refl _) (.subgroupCongr (by rw [hp]))).trans
      (torsionUnitsEquivProd K).symm
  have : Finite (rootsOfUnity (Nat.card 𝓀[K] - 1) K × pPowerRootsOfUnity p K) :=
    .of_equiv _ t₀.symm.toEquiv
  let t : rootsOfUnity (Nat.card 𝓀[K] - 1) K × pPowerRootsOfUnity p K ≃ₜ* torsion Kˣ :=
    { t₀ with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  -- Insert `U(K,1) ≃ ℤ_[p]^d × μ_{p^∞}(K)` and regroup the factors.
  exact ⟨((a.trans (((ContinuousMulEquiv.refl _).prodCongr u).prodCongr (.refl _))).trans
    (regroupContinuousMulEquiv _ _ _ _)).trans (((ContinuousMulEquiv.refl _).prodCongr
      (t.trans (ContinuousMulEquiv.multiplicativeAdditive _).symm)).trans
        (ContinuousMulEquiv.prodMultiplicative _ _).symm)⟩

end Structure

section Invariants

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]

/-- The torsion of `G_K^ab` is the group `μ(K)` of roots of unity, so it has
`(q - 1) · #μ_{p^∞}(K)` elements, where `q` is the cardinality of the residue field. -/
theorem natCard_torsion_absoluteGaloisGroupAbelianization :
    Nat.card (torsion (Field.absoluteGaloisGroupAbelianization K)) =
      (Nat.card 𝓀[K] - 1) * Nat.card (pPowerRootsOfUnity p K) := by
  have := charP_residueField K p
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_absoluteGaloisGroupAbelianization (K := K) p
  rw [natCard_torsion_of_mulEquiv isAddTorsion_of_finite e.toMulEquiv,
    Nat.card_congr Additive.toMul, natCard_torsion_units, ringChar.eq 𝓀[K] p]

/-- **The residue characteristic is recovered from `G_K^ab`**: it is the only prime `ℓ` at which
the torsion-free quotient of `G_K^ab` has at least `ℓ²` classes modulo `ℓ`-th powers. -/
theorem residuePrime_absoluteGaloisGroupAbelianization :
    residuePrime (Field.absoluteGaloisGroupAbelianization K) = p := by
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_absoluteGaloisGroupAbelianization (K := K) p
  exact (quotientTorsionMulEquiv isAddTorsion_of_finite
    e.toMulEquiv).residuePrime_of_quotientTorsion Module.finrank_pos

/-- **The degree is recovered from `G_K^ab`**: the recovered degree of `G_K^ab` is
`[K : ℚ_[p]]`. -/
theorem localDegree_absoluteGaloisGroupAbelianization :
    localDegree (Field.absoluteGaloisGroupAbelianization K) = Module.finrank ℚ_[p] K := by
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_absoluteGaloisGroupAbelianization (K := K) p
  exact (quotientTorsionMulEquiv isAddTorsion_of_finite e.toMulEquiv).localDegree_of_quotientTorsion

/-- The torsion of `G_K^ab` has `(p ^ f - 1) · p ^ a` elements, where `f = f(K/ℚ_[p])` and
`p ^ a = #μ_{p^∞}(K)`. -/
private theorem exists_natCard_torsion_absoluteGaloisGroupAbelianization_eq :
    ∃ a : ℕ, Nat.card (pPowerRootsOfUnity p K) = p ^ a ∧
      Nat.card (torsion (Field.absoluteGaloisGroupAbelianization K)) =
        (p ^ inertiaDegree ℚ_[p] K - 1) * p ^ a := by
  have := FinitePadicExtension.charZero K p
  have h := finite_pPowerRootsOfUnity (K := K) (p := p)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨a, ha⟩ := localRootOfUnityOrder_isPow p K h
  rw [localRootOfUnityOrder_def] at ha
  refine ⟨a, ha, ?_⟩
  rw [natCard_torsion_absoluteGaloisGroupAbelianization K p, natCard_residueField ℚ_[p] K,
    Padic.natCard_residueField, ha]

/-- **The residue degree is recovered from `G_K^ab`**: the recovered residue degree of `G_K^ab`
is the residue degree `f(K/ℚ_[p])`. -/
theorem residueDegree_absoluteGaloisGroupAbelianization :
    residueDegree (Field.absoluteGaloisGroupAbelianization K) = inertiaDegree ℚ_[p] K := by
  obtain ⟨a, -, ht⟩ := exists_natCard_torsion_absoluteGaloisGroupAbelianization_eq K p
  exact residueDegree_of_card_torsion (residuePrime_absoluteGaloisGroupAbelianization K p)
    inertiaDegree_pos ht

/-- **The number of `p`-power roots of unity is recovered from `G_K^ab`**: it is `p` to the
recovered primary torsion exponent of `G_K^ab`. -/
theorem pow_logPrimaryTorsion_absoluteGaloisGroupAbelianization :
    p ^ logPrimaryTorsion (Field.absoluteGaloisGroupAbelianization K) =
      Nat.card (pPowerRootsOfUnity p K) := by
  obtain ⟨a, ha, ht⟩ := exists_natCard_torsion_absoluteGaloisGroupAbelianization_eq K p
  have hp := (Fact.out : p.Prime)
  have hm : ¬ p ∣ p ^ inertiaDegree ℚ_[p] K - 1 := hp.coprime_iff_not_dvd.mp
    (Nat.coprime_pow_sub_one hp.ne_zero (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne')
  rw [logPrimaryTorsion_of_card_torsion (residuePrime_absoluteGaloisGroupAbelianization K p) hm
    ht, ha]

/-- **The absolute ramification index is recovered from `G_K^ab`**: the recovered ramification
index `d / f` of `G_K^ab` is the absolute ramification index of `K`. -/
theorem ramificationIndex_absoluteGaloisGroupAbelianization :
    ramificationIndex (Field.absoluteGaloisGroupAbelianization K) =
      absoluteRamificationIndex K p := by
  -- The fundamental identity `e · f = [K : ℚ_[p]]`.
  have hef : absoluteRamificationIndex K p * inertiaDegree ℚ_[p] K = Module.finrank ℚ_[p] K := by
    rw [absoluteRamificationIndex_eq_ramificationIndex]
    exact TauCeti.ramificationIndex_mul_inertiaDegree ℚ_[p] K
  rw [ramificationIndex_def, localDegree_absoluteGaloisGroupAbelianization K p,
    residueDegree_absoluteGaloisGroupAbelianization K p, ← hef, Nat.cast_mul,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr inertiaDegree_pos.ne')]

end Invariants

section Recovery

variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
  {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FinitePadicExtension K p]
  {K' : Type} [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  [FinitePadicExtension K' p']

/-- **The numerical invariants are recovered from `G^ab`** [Hoshi 2021, Prop. 3.6; Hyeon 2025,
Prop. 3.1]. If finite extensions `K` of `ℚ_[p]` and `K'` of `ℚ_[p']` have isomorphic abelianized
absolute Galois groups, then `p = p'`, and `K` and `K'` have the same degree over `ℚ_[p]`, the
same residue field cardinality, the same absolute ramification index and the same number of
`p`-power roots of unity. The isomorphism need not be continuous. -/
theorem eq_of_mulEquiv_absoluteGaloisGroupAbelianization
    (α : Field.absoluteGaloisGroupAbelianization K ≃* Field.absoluteGaloisGroupAbelianization K') :
    p = p' ∧ Module.finrank ℚ_[p] K = Module.finrank ℚ_[p'] K' ∧
      Nat.card 𝓀[K] = Nat.card 𝓀[K'] ∧
      absoluteRamificationIndex K p = absoluteRamificationIndex K' p' ∧
      Nat.card (pPowerRootsOfUnity p K) = Nat.card (pPowerRootsOfUnity p' K') := by
  obtain rfl : p = p' := by
    rw [← residuePrime_absoluteGaloisGroupAbelianization K p,
      ← residuePrime_absoluteGaloisGroupAbelianization K' p', α.residuePrime_congr]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [← localDegree_absoluteGaloisGroupAbelianization K p,
      ← localDegree_absoluteGaloisGroupAbelianization K' p, α.localDegree_congr]
  · rw [natCard_residueField ℚ_[p] K, natCard_residueField ℚ_[p] K',
      ← residueDegree_absoluteGaloisGroupAbelianization K p,
      ← residueDegree_absoluteGaloisGroupAbelianization K' p, α.residueDegree_congr]
  · exact_mod_cast (ramificationIndex_absoluteGaloisGroupAbelianization K p).symm.trans
      (α.ramificationIndex_congr.trans (ramificationIndex_absoluteGaloisGroupAbelianization K' p))
  · rw [← pow_logPrimaryTorsion_absoluteGaloisGroupAbelianization K p,
      ← pow_logPrimaryTorsion_absoluteGaloisGroupAbelianization K' p, α.logPrimaryTorsion_congr]

/-- **The numerical invariants are recovered from `G_K`**: a continuous isomorphism of absolute
Galois groups `G_K ≃ₜ* G_{K'}` induces one of their abelianizations, so it forces the equalities
of `TauCeti.LocalAnabelian.eq_of_mulEquiv_absoluteGaloisGroupAbelianization`. -/
theorem eq_of_continuousMulEquiv_absoluteGaloisGroup
    (α : Field.absoluteGaloisGroup K ≃ₜ* Field.absoluteGaloisGroup K') :
    p = p' ∧ Module.finrank ℚ_[p] K = Module.finrank ℚ_[p'] K' ∧
      Nat.card 𝓀[K] = Nat.card 𝓀[K'] ∧
      absoluteRamificationIndex K p = absoluteRamificationIndex K' p' ∧
      Nat.card (pPowerRootsOfUnity p K) = Nat.card (pPowerRootsOfUnity p' K') :=
  eq_of_mulEquiv_absoluteGaloisGroupAbelianization α.topologicalAbelianizationCongr.toMulEquiv

/-- **The numerical invariants are recovered from `G_K^n`**, `n ≥ 1`: a continuous isomorphism
`G_K^n ≃ₜ* G_{K'}^n` of maximal `n`-step solvable quotients induces one of their abelianizations,
which are `G_K^ab` and `G_{K'}^ab`, so it forces the equalities of
`TauCeti.LocalAnabelian.eq_of_mulEquiv_absoluteGaloisGroupAbelianization`. -/
theorem eq_of_continuousMulEquiv_solvableQuotient {n : ℕ} (hn : 1 ≤ n)
    (α : SolvableQuotient (Field.absoluteGaloisGroup K) n ≃ₜ*
      SolvableQuotient (Field.absoluteGaloisGroup K') n) :
    p = p' ∧ Module.finrank ℚ_[p] K = Module.finrank ℚ_[p'] K' ∧
      Nat.card 𝓀[K] = Nat.card 𝓀[K'] ∧
      absoluteRamificationIndex K p = absoluteRamificationIndex K' p' ∧
      Nat.card (pPowerRootsOfUnity p K) = Nat.card (pPowerRootsOfUnity p' K') :=
  eq_of_mulEquiv_absoluteGaloisGroupAbelianization
    ((SolvableQuotient.iteratedEquiv _ hn).symm.trans
      ((α.solvableQuotientCongr 1).trans (SolvableQuotient.iteratedEquiv _ hn))).toMulEquiv

end Recovery

end TauCeti.LocalAnabelian
