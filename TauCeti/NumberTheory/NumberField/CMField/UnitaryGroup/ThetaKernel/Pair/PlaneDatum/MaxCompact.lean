/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum.StandardRow
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws

/-!
# The standard compact subgroup on the plane datum

For a character `ν` with a tame part on `P`, the points `(1, k)` with `k` in the standard compact
subgroup `K_∞ × K₀` of `G(t′)` act on the plane datum of `ν` through its Fock vector alone, by the
real Weil action of `(1, k_∞)` (`TauCeti.WeilData.pairWeilRep_one_planeDatum_of_mem_maxCompact`).

## References

Adapted from `New.Exchange.pairWeil_stdRowDatum_eq_self` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean),
which treats the finite part `K₀`; here the infinite part `K_∞` acts on the Fock vector as well.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' p b m' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] [Fintype b] [DecidableEq b] [Fintype m'] [DecidableEq m']
  [DecidableEq (InfinitePlace E)] {s : n → ℤˣ} {s' : n' → ℤˣ} {t' : m' → ℤˣ}
  {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'}
  {D : IsotropicSplitting S'.gram S.gram p} (hD : IsotropicSplitting.IsBaseAdapted S' S D)
  {P : Finset (HeightOneSpectrum (𝓞 E))}
  (hc : indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E))) *
    star (indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E)))) = 0)
  (σ : b ⊕ m' ≃ n') {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

set_option hygiene false in
local notation "PS" => (P : Set (HeightOneSpectrum (𝓞 E)))

/-- **The standard compact subgroup acts on the plane datum through the Fock vector.** Let `ν` be
a character of the norm-one ideles, trivial on the principal ones, with a weight and a tame part
on a finite set `P` of finite places containing no place together with its conjugate, and let
`χ` be its integral character on `𝒪_P`. Let `a = ν⁻¹ υ_1^m` have weight `γ` and `c` weight `γ′`
on the ideles with trivial finite part. For `k = (k_∞, k_f)` in the standard compact subgroup
`K_∞ × K₀` of `G(t′)`, `ω_{a,c}(1, k)` sends the plane datum of `v` and `y` to the plane datum of
`ω_∞(1, k_∞) v` and `y`, with `ω_∞` the real Weil action of the pair with weights `γ`, `γ′`. -/
theorem pairWeilRep_one_planeDatum_of_mem_maxCompact {e : InfinitePlace E → ℤ}
    {ψ : (v : P) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (hν : Φ.HasWeightTamePart e ψ ν)
    (hS : ∀ v ∈ P, v.conjPlace ∉ P)
    (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (m : ℕ) (c : normOneAutomorphicCharacters E) {γ γ' : InfinitePlace E → ℤ}
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 →
        (((circleNormOneAutomorphicCharacter ν hprin)⁻¹ *
          normOneAutomorphicRestriction W.υ ^ m).val u : ℂ) = Φ.normOneWeightCharacter γ u)
    (hc' : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 →
        (c.val u : ℂ) = Φ.normOneWeightCharacter γ' u)
    (hχ : IsLocallyConstant (semilocalIntegerCharacter P.finite_toSet ν))
    (y : Matrix b n (piIntegers E PS)) {k : adelicUnitaryGroup E t'}
    (hk : k ∈ adelicUnitaryGroup.maxCompact E t')
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    W.pairWeilRep s' t'
        ((circleNormOneAutomorphicCharacter ν hprin)⁻¹ * normOneAutomorphicRestriction W.υ ^ m) c
        h₄ h₇ (1, k)
        (W.planeDatum hD hc (readsAt_restrictAt P.finite_toSet) σ y
          (semilocalIntegerCharacter P.finite_toSet ν) hχ v) =
      W.planeDatum hD hc (readsAt_restrictAt P.finite_toSet) σ y
        (semilocalIntegerCharacter P.finite_toSet ν) hχ
        (realPairWeil Φ s' t' γ γ' (1, infinitePart E t' k) v) := by
  -- `(1, k)` is the finite point `(1, k_f)` after the real point `(1, k_∞)`.
  have hsplit : ((1 : adelicUnitaryGroup E s'), k) =
      (1, ofFinite E t' (adelicUnitaryGroup.finitePart E t' k)) *
        (ofInfinite E s' 1, ofInfinite E t' (infinitePart E t' k)) := by
    rw [Prod.mk_mul_mk, map_one, mul_one, ofFinite_finitePart_mul_ofInfinite_infinitePart]
  -- The plane row datum of `ν` is its standard row datum at the plane row of `y`.
  have hrow : IsotropicSplitting.planeRowDatum hD (readsAt_restrictAt P.finite_toSet) σ y
      (semilocalIntegerCharacter P.finite_toSet ν) hχ =
        hν.standardRowDatum hS σ
          ((IsotropicSplitting.planeRow hD (readsAt_restrictAt P.finite_toSet) σ y).submatrix
            id σ.symm) := by
    rw [hν.standardRowDatum_def hS]
    refine Subtype.ext (LocallyConstant.ext fun x ↦ ?_)
    rw [IsotropicSplitting.planeRowDatum_apply, Subring.standardRowSchwartzBruhat_apply,
      submatrix_submatrix, Equiv.symm_comp_self, Function.comp_id, submatrix_id_id]
  rw [hsplit, map_mul, mul_apply_eq_comp, planeDatum_def, localDatum_def,
    W.pairWeilRep_ofInfinite_realIntegrated _ _ h₄ h₇ ha hc', ← localDatum_def, planeDatum_def,
    hrow]
  exact W.pairWeilRep_ofFinite_localDatum_standardRowDatum_eq_self h₄ h₇ hν hS hprin m c σ _
    ((mem_maxCompact_iff k).1 hk).2 _

end TauCeti.WeilData
