/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.MixedModel.ConeIntegral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.RealLine.Embedding
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary.MaxCompact
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.InfiniteUnits
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.LocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Fourier
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.RealLine.MixedModel

/-!
# Cone integrals of pairs of one-line splittings

Let `A` split `S′` over `S` and `X` split `T′` over `T`, both along one line and base-adapted. This
file defines the cone integral of a Fock vector of `Hom(S′, T′)` for such a pair, the test vector
of the large theta integral in §6.8 of the Siegel-Weil formulas, and proves the cone identity that
turns the archimedean part of the Tate integral of the plane constant term into the theta
integrals of the cone integrand.

The real line models of `A` and `X` depend on families of slices with the mixed law; they do not
depend on the scale of such a family (`TauCeti.IsotropicSplitting.IsAdapted.mixedModel_congr`), so
the cone integral does not depend on the families
(`TauCeti.IsotropicSplitting.IsBaseAdapted.pairConeIntegral_eq`).

## Main definitions

* `TauCeti.IsotropicSplitting.coneCompactCharacter`, `TauCeti.IsotropicSplitting.coneCompactHom`:
  the character and the unitary action of the standard compact subgroup of `G(t′)` in the cone
  integral.
* `TauCeti.IsotropicSplitting.pairConeIntegralWith`: the cone integral of side `β` for given
  families with the mixed laws.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.pairConeIntegral`: the cone integral for chosen
  families.

## Main results

* `TauCeti.IsotropicSplitting.integral_pairTheta_realLineTerm_eq_mul_integral` and
  `TauCeti.IsotropicSplitting.integral_pairTheta_realDualLineTerm_eq_mul_integral`: the integral
  over `G(t) × K × E_∞ˣ` of the theta kernel of the real (dual) line terms, against the
  archimedean Tate integrand, is `(∏_w λ_w²)^r` times the integral of the theta integrals of the
  cone integrand.
* `TauCeti.IsotropicSplitting.integrable_pairTheta_realLineTerm_mul_cpow` and
  `TauCeti.IsotropicSplitting.integrable_pairTheta_realDualLineTerm_mul_cpow`: the integrands are
  integrable for `0 < re σ`.

## References

Adapted from `New.Exchange.coneKernel`, `New.Exchange.coneKernel_eq` and
`New.Exchange.integrable_theta_cone` in `src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
There the real line model is fixed with the splitting; here the families with the mixed laws are
parameters.
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open WeilData

section MixedModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T S : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
  [DecidableEq (InfinitePlace E)]

/-- **The real mixed model does not see the scale of the mixed law**: if `S = c • T` with `c ≠ 0`,
both with the mixed law of `D` and nonzero at `0`, their real mixed models at an adapted point
agree. -/
theorem IsAdapted.mixedModel_eq_of_eq_smul (hT : D.IsMixedLaw W T) (hS : D.IsMixedLaw W S)
    (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0) (hS0 : S 0 ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (hST : S = c • T) :
    hg.mixedModel W h₄ h₇ hS hS0 = hg.mixedModel W h₄ h₇ hT hT0 := by
  have hS0' : S 0 = c • T 0 := by rw [hST, Pi.smul_apply]
  have key : ∀ LS : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s) →L[ℂ]
      Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀),
      (∀ v f, S 0 (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f)) =
        W.realIntegrated s₀ (LS v) (S 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f)))) →
      LS = (hg.exists_apply_zero_dataWeilRep_realIntegrated_eq W h₄ h₇ hT).choose := by
    intro LS hLS
    refine ContinuousLinearMap.ext fun v ↦
      hg.eq_of_realIntegrated_apply_zero_dataWeilRep_projReal W h₄ h₇ hT hT0 ?_
    obtain ⟨-, hLT⟩ := (hg.exists_apply_zero_dataWeilRep_realIntegrated_eq W h₄ h₇ hT).choose_spec
    have h := hLS v (W.dataVacuum s)
    rw [hS0', _root_.smul_apply, _root_.smul_apply, map_smul, hLT] at h
    exact (smul_right_injective _ hc h).symm
  have hL := key _ (hg.exists_apply_zero_dataWeilRep_realIntegrated_eq W h₄ h₇ hS).choose_spec.2
  have h_slice : (hg.mixedModel W h₄ h₇ hS hS0).slice = (hg.mixedModel W h₄ h₇ hT hT0).slice := by
    funext a
    rw [IsAdapted.mixedModel_slice, IsAdapted.mixedModel_slice, hL]
  -- the other fields are the same terms
  generalize hM : hg.mixedModel W h₄ h₇ hS hS0 = M at h_slice
  generalize hN : hg.mixedModel W h₄ h₇ hT hT0 = N at h_slice
  have hML : M.L = N.L := by rw [← hM, ← hN, IsAdapted.mixedModel_L, IsAdapted.mixedModel_L]
  have hMK : M.K = N.K := by rw [← hM, ← hN, IsAdapted.mixedModel_K, IsAdapted.mixedModel_K]
  have hMI : M.I = N.I := by rw [← hM, ← hN, IsAdapted.mixedModel_I, IsAdapted.mixedModel_I]
  cases M
  cases N
  simp only at hML hMK hMI h_slice
  subst hML hMK hMI h_slice
  rfl

omit [DecidableEq (InfinitePlace E)] in
include h₄ h₇ in
/-- A family with the mixed law of `D` that is nonzero at `0` is a nonzero multiple of any other
such family. -/
theorem IsMixedLaw.exists_ne_zero_eq_smul (hT : D.IsMixedLaw W T) (hT0 : T 0 ≠ 0)
    (hS : D.IsMixedLaw W S) (hS0 : S 0 ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ S = c • T := by
  obtain ⟨c, hc⟩ := hS.exists_eq_smul W h₄ h₇ hT hT0
  refine ⟨c, fun h0 ↦ hS0 ?_, hc⟩
  rw [hc, h0, zero_smul, Pi.zero_apply]

/-- The real mixed model at an adapted point does not depend on the family with the mixed law. -/
theorem IsAdapted.mixedModel_congr (hT : D.IsMixedLaw W T) (hS : D.IsMixedLaw W S)
    (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0) (hS0 : S 0 ≠ 0) :
    hg.mixedModel W h₄ h₇ hS hS0 = hg.mixedModel W h₄ h₇ hT hT0 := by
  obtain ⟨c, hc, hST⟩ := IsMixedLaw.exists_ne_zero_eq_smul W h₄ h₇ hT hT0 hS hS0
  exact hg.mixedModel_eq_of_eq_smul W h₄ h₇ hT hS hT0 hS0 hc hST

omit [DecidableEq (InfinitePlace E)] in
include h₄ h₇ in
/-- Every splitting has a family with the mixed law that is nonzero at `0`: the slices of theta
functionals of the two spaces. -/
theorem exists_isMixedLaw_ne_zero (D : IsotropicSplitting V.gram V₀.gram p) :
    ∃ T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀,
      D.IsMixedLaw W T ∧ T 0 ≠ 0 := by
  obtain ⟨ν, θ, -, -, hθ⟩ := W.exists_isProbabilityMeasure_isThetaFunctional V
  obtain ⟨ν₀, θ₀, _, _, hθ₀⟩ := W.exists_isProbabilityMeasure_isThetaFunctional V₀
  let μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E p).rationalVectors.range) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  refine ⟨D.slice W μ θ θ₀, D.isMixedLaw_slice W μ hθ.isLatticeInvariant hθ₀, ?_⟩
  rw [slice_zero]
  exact D.zeroTerm_ne_zero W μ hθ.isLatticeInvariant h₄ h₇ hθ₀ hθ.ne_zero

end MixedModel

section RealLine

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ}
  {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} (A : IsotropicSplitting S'.gram S.gram Unit)
  (X : IsotropicSplitting T'.gram T.gram Unit) {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)] (hA : IsBaseAdapted S' S A) (hX : IsBaseAdapted T' T X)

/-- The mixed model of the real terms along the line does not depend on the families with the
mixed laws. -/
theorem realLineModel_congr
    {T₁ T₁' : ((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
    {T₂ T₂' : ((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s) →L[ℂ] W.spaceOfData (pairSigns t s)}
    (hT₁ : (A.homSource T').IsMixedLaw W T₁) (hT₁0 : T₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W T₂) (hT₂0 : T₂ 0 ≠ 0)
    (hT₁' : (A.homSource T').IsMixedLaw W T₁') (hT₁0' : T₁' 0 ≠ 0)
    (hT₂' : (X.homTarget S).IsMixedLaw W T₂') (hT₂0' : T₂' 0 ≠ 0) :
    A.realLineModel X W h₄ h₇ hA hX hT₁' hT₁0' hT₂' hT₂0' =
      A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 := by
  rw [realLineModel_def, realLineModel_def,
    IsAdapted.mixedModel_congr W h₄ h₇ hT₁ hT₁' _ hT₁0 hT₁0',
    IsAdapted.mixedModel_congr W h₄ h₇ hT₂ hT₂' _ hT₂0 hT₂0']

/-- The mixed model of the real dual terms along the line does not depend on the families with the
mixed laws. -/
theorem realDualLineModel_congr
    {T₃ T₃' : ((Unit × n' → InfiniteAdeleRing E) × (Unit × n' → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s')}
    {T₄ T₄' : ((m × Unit → InfiniteAdeleRing E) × (m × Unit → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t s') →L[ℂ] W.spaceOfData (pairSigns t s)}
    (hT₃ : (X.homTarget S').IsMixedLaw W T₃) (hT₃0 : T₃ 0 ≠ 0)
    (hT₄ : (A.homSource T).IsMixedLaw W T₄) (hT₄0 : T₄ 0 ≠ 0)
    (hT₃' : (X.homTarget S').IsMixedLaw W T₃') (hT₃0' : T₃' 0 ≠ 0)
    (hT₄' : (A.homSource T).IsMixedLaw W T₄') (hT₄0' : T₄' 0 ≠ 0) :
    A.realDualLineModel X W h₄ h₇ hA hX hT₃' hT₃0' hT₄' hT₄0' =
      A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0 := by
  rw [realDualLineModel_def, realDualLineModel_def,
    IsAdapted.mixedModel_congr W h₄ h₇ hT₃ hT₃' _ hT₃0 hT₃0',
    IsAdapted.mixedModel_congr W h₄ h₇ hT₄ hT₄' _ hT₄0 hT₄0']

end RealLine

section Cone

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ}
  {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} {A : IsotropicSplitting S'.gram S.gram Unit}
  {X : IsotropicSplitting T'.gram T.gram Unit} {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)] (hA : IsBaseAdapted S' S A) (hX : IsBaseAdapted T' T X)

/-- The character of the standard compact subgroup of `G(t′)` in the cone integral: the
determinant character with the weights `#n′ / 2 - μ_w` of the components at the infinite
places. -/
def coneCompactCharacter (μ : InfinitePlace E → ℤ) (k : adelicUnitaryGroup.maxCompact E t') :
    ℂ :=
  (Fock.piPairCharacter t' s' (InfinitePlace E) (fun w ↦ (Fintype.card n' : ℤ) / 2 - μ w) 0
    (fun w ↦ fockUnitaryAt Φ w t' (adelicUnitaryGroup.infinitePart E t' k), 1) : ℂ)

/-- The unitary operator by which the standard compact subgroup of `G(t′)` acts in the cone
integral: the components at the infinite places act on the Fock space of `Hom(S′, T′)`. -/
def coneCompactHom (k : adelicUnitaryGroup.maxCompact E t') :
    Fock.unitaryGroup (Fock.blockSign (InfinitePlace E) (pairSigns t' s')) :=
  Fock.piPairHom t' s' (InfinitePlace E)
    (fun w ↦ fockUnitaryAt Φ w t' (adelicUnitaryGroup.infinitePart E t' k), 1)

/-- The standard compact subgroup of `G(t′)` is locally compact: it is compact and Hausdorff. -/
instance _root_.TauCeti.adelicUnitaryGroup.instLocallyCompactSpaceMaxCompact :
    LocallyCompactSpace (adelicUnitaryGroup.maxCompact E t') :=
  have : WeaklyLocallyCompactSpace (adelicUnitaryGroup.maxCompact E t') :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  have : T2Space (adelicUnitaryGroup.maxCompact E t') := inferInstance
  WeaklyLocallyCompactSpace.locallyCompactSpace

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [DecidableEq (InfinitePlace E)] in
/-- The character of the cone integral is continuous on the standard compact subgroup. -/
theorem continuous_coneCompactCharacter (μ : InfinitePlace E → ℤ) :
    Continuous (coneCompactCharacter (Φ := Φ) (s' := s') (t' := t') μ) :=
  (Fock.continuous_piPairCharacter _ _ _ _ _).comp ((continuous_pi fun w ↦
    (continuous_fockUnitaryAt Φ w t').comp ((adelicUnitaryGroup.continuous_infinitePart t').comp
      continuous_subtypeVal)).prodMk continuous_const)

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- The unitary action of the cone integral is continuous on the standard compact subgroup. -/
theorem continuous_coneCompactHom :
    Continuous (coneCompactHom (Φ := Φ) (s' := s') (t' := t')) :=
  (Fock.continuous_piPairHom _ _ _).comp ((continuous_pi fun w ↦
    (continuous_fockUnitaryAt Φ w t').comp ((adelicUnitaryGroup.continuous_infinitePart t').comp
      continuous_subtypeVal)).prodMk continuous_const)

variable (A X)

/-- The **cone integral** of a pair of one-line splittings, for given families with the mixed
laws: the cone integral of side `β` (`true`: the real line terms, `false`: the real dual line
terms) with weight `μ` and exponent `z` of a Fock vector of `Hom(S′, T′)`, over the standard
compact subgroup of `G(t′)` with its Haar measure. -/
def pairConeIntegralWith
    {T₁ : ((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
    {T₂ : ((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s) →L[ℂ] W.spaceOfData (pairSigns t s)}
    {T₃ : ((Unit × n' → InfiniteAdeleRing E) × (Unit × n' → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s')}
    {T₄ : ((m × Unit → InfiniteAdeleRing E) × (m × Unit → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t s') →L[ℂ] W.spaceOfData (pairSigns t s)}
    (hT₁ : (A.homSource T').IsMixedLaw W T₁) (hT₁0 : T₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W T₂) (hT₂0 : T₂ 0 ≠ 0)
    (hT₃ : (X.homTarget S').IsMixedLaw W T₃) (hT₃0 : T₃ 0 ≠ 0)
    (hT₄ : (A.homSource T).IsMixedLaw W T₄) (hT₄0 : T₄ 0 ≠ 0)
    (μ : InfinitePlace E → ℤ) (β : Bool) (z : ℝ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)) :=
  cond β
    ((A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0).coneIntegral (X.realLineEmbedding W)
      Measure.haar (coneCompactCharacter (Φ := Φ) (s' := s') μ)
      (coneCompactHom (Φ := Φ) (s' := s')) μ z v)
    ((A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0).coneIntegral
      (A.realDualLineEmbedding W) Measure.haar (coneCompactCharacter (Φ := Φ) (s' := s') μ)
      (coneCompactHom (Φ := Φ) (s' := s')) μ z v)

end Cone


section CanonicalCone

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ}
  {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} {A : IsotropicSplitting S'.gram S.gram Unit}
  {X : IsotropicSplitting T'.gram T.gram Unit} {Φ : CMType E} {ζ₄ ζ₇ : E}
  [DecidableEq (InfinitePlace E)]

/-- The **cone integral of a pair of one-line splittings**: `pairConeIntegralWith` for families
with the mixed laws chosen by `exists_isMixedLaw_ne_zero` (it does not depend on the choice,
`IsBaseAdapted.pairConeIntegral_eq`). -/
def _root_.TauCeti.IsotropicSplitting.IsBaseAdapted.pairConeIntegral
    (hA : IsBaseAdapted S' S A) (hX : IsBaseAdapted T' T X) (W : WeilData Φ)
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (μ : InfinitePlace E → ℤ) (β : Bool)
    (z : ℝ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)) :=
  A.pairConeIntegralWith X W h₄ h₇ hA hX
    (exists_isMixedLaw_ne_zero W h₄ h₇ (A.homSource T')).choose_spec.1
    (exists_isMixedLaw_ne_zero W h₄ h₇ (A.homSource T')).choose_spec.2
    (exists_isMixedLaw_ne_zero W h₄ h₇ (X.homTarget S)).choose_spec.1
    (exists_isMixedLaw_ne_zero W h₄ h₇ (X.homTarget S)).choose_spec.2
    (exists_isMixedLaw_ne_zero W h₄ h₇ (X.homTarget S')).choose_spec.1
    (exists_isMixedLaw_ne_zero W h₄ h₇ (X.homTarget S')).choose_spec.2
    (exists_isMixedLaw_ne_zero W h₄ h₇ (A.homSource T)).choose_spec.1
    (exists_isMixedLaw_ne_zero W h₄ h₇ (A.homSource T)).choose_spec.2 μ β z v

/-- The cone integral of a pair of one-line splittings is `pairConeIntegralWith` for any families
with the mixed laws that are nonzero at `0`. -/
theorem _root_.TauCeti.IsotropicSplitting.IsBaseAdapted.pairConeIntegral_eq
    (hA : IsBaseAdapted S' S A) (hX : IsBaseAdapted T' T X) {W : WeilData Φ}
    {h₄ : IsPrimitiveRoot ζ₄ 4} {h₇ : IsPrimitiveRoot ζ₇ 7}
    {T₁ : ((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
    {T₂ : ((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s) →L[ℂ] W.spaceOfData (pairSigns t s)}
    {T₃ : ((Unit × n' → InfiniteAdeleRing E) × (Unit × n' → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s')}
    {T₄ : ((m × Unit → InfiniteAdeleRing E) × (m × Unit → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t s') →L[ℂ] W.spaceOfData (pairSigns t s)}
    (hT₁ : (A.homSource T').IsMixedLaw W T₁) (hT₁0 : T₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W T₂) (hT₂0 : T₂ 0 ≠ 0)
    (hT₃ : (X.homTarget S').IsMixedLaw W T₃) (hT₃0 : T₃ 0 ≠ 0)
    (hT₄ : (A.homSource T).IsMixedLaw W T₄) (hT₄0 : T₄ 0 ≠ 0)
    (μ : InfinitePlace E → ℤ) (β : Bool) (z : ℝ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    hA.pairConeIntegral hX W h₄ h₇ μ β z v =
      A.pairConeIntegralWith X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 hT₃ hT₃0 hT₄ hT₄0 μ β z v := by
  rw [IsBaseAdapted.pairConeIntegral, pairConeIntegralWith, pairConeIntegralWith,
    realLineModel_congr A X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0,
    realDualLineModel_congr A X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0]

end CanonicalCone


section ConeIdentity

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ}
  {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} (A : IsotropicSplitting S'.gram S.gram Unit)
  (X : IsotropicSplitting T'.gram T.gram Unit) {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)] (hA : IsBaseAdapted S' S A) (hX : IsBaseAdapted T' T X)

omit [DecidableEq (InfinitePlace E)] in
/-- The real line coordinate `a` read as an infinite adele is `Φ⁻¹(λ a)`, for the real scales
`λ_w` of the Weil data. -/
theorem _root_.TauCeti.WeilData.realCoord_eq_infiniteAdeleUnitsEquiv_symm
    (a : InfinitePlace E → ℂˣ) :
    W.realCoord (fun x : InfinitePlace E × Unit ↦ (a x.1 : ℂ)) () =
      (Φ.infiniteAdeleUnitsEquiv.symm
        ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * a) :
          InfiniteAdeleRing E) := by
  apply Φ.infiniteAdeleHomeomorphPi.injective
  funext w
  rw [CMType.infiniteAdeleHomeomorphPi_apply, CMType.infiniteAdeleHomeomorphPi_apply,
    ← CMType.coe_infiniteAdeleUnitsEquiv_apply, ContinuousMulEquiv.apply_symm_apply]
  simp [CMType.infiniteAdeleToComplex_apply]

variable {A X W h₄ h₇ hA hX} in
/-- The value of the mixed model of the real line terms on the line `realLineEmbedding a` is the
real line term at `Φ⁻¹(λ a)`. -/
theorem realLineModel_slice_realLineEmbedding
    {T₁ : ((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
    {T₂ : ((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s) →L[ℂ] W.spaceOfData (pairSigns t s)}
    (hT₁ : (A.homSource T').IsMixedLaw W T₁) (hT₁0 : T₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W T₂) (hT₂0 : T₂ 0 ≠ 0) (a : InfinitePlace E → ℂˣ) :
    (A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0).slice
        (X.realLineEmbedding W fun w ↦ (a w : ℂ)) =
      A.realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 (scalar Unit
        (Φ.infiniteAdeleUnitsEquiv.symm
          ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * a) :
            InfiniteAdeleRing E)) := by
  rw [← realLineModel_slice_eq_realLineTerm, realLineEmbedding_def,
    W.realCoord_eq_infiniteAdeleUnitsEquiv_symm]

variable {A X W h₄ h₇ hA hX} in
/-- The value of the mixed model of the real dual line terms on the line `realDualLineEmbedding a`
is the real dual line term at `Φ⁻¹(λ a)`. -/
theorem realDualLineModel_slice_realDualLineEmbedding
    {T₃ : ((Unit × n' → InfiniteAdeleRing E) × (Unit × n' → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s')}
    {T₄ : ((m × Unit → InfiniteAdeleRing E) × (m × Unit → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t s') →L[ℂ] W.spaceOfData (pairSigns t s)}
    (hT₃ : (X.homTarget S').IsMixedLaw W T₃) (hT₃0 : T₃ 0 ≠ 0)
    (hT₄ : (A.homSource T).IsMixedLaw W T₄) (hT₄0 : T₄ 0 ≠ 0) (a : InfinitePlace E → ℂˣ) :
    (A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0).slice
        (A.realDualLineEmbedding W fun w ↦ (a w : ℂ)) =
      A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0 (scalar Unit
        (Φ.infiniteAdeleUnitsEquiv.symm
          ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * a) :
            InfiniteAdeleRing E)) := by
  rw [← realDualLineModel_slice_eq_realDualLineTerm, realDualLineEmbedding_def,
    W.realCoord_eq_infiniteAdeleUnitsEquiv_symm]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- The real Weil action of `(1, k_∞)` for `k` in the standard compact subgroup is the action of the
cone integral: the character `coneCompactCharacter` times the unitary `coneCompactHom`. -/
theorem realPairWeil_one_infinitePart_eq (μ γ' : InfinitePlace E → ℤ)
    (k : adelicUnitaryGroup.maxCompact E t')
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    realPairWeil Φ s' t' (fun w ↦ (Fintype.card n' : ℤ) / 2 - μ w) γ'
        (1, adelicUnitaryGroup.infinitePart E t' k) v =
      coneCompactCharacter (Φ := Φ) (s' := s') μ k •
        Fock.weilRep _ (coneCompactHom (Φ := Φ) (s' := s') k) v := by
  have h1 : (fun w ↦ fockUnitaryAt Φ w s' (1 : infiniteAdelicUnitaryGroup E s')) = 1 :=
    funext fun w ↦ map_one _
  rw [realPairWeil_apply, Fock.piPairWeil_def, h1, coneCompactCharacter, coneCompactHom,
    _root_.smul_apply]
  congr 2
  simp [Fock.piPairCharacter_apply, Fock.pairCharacter_apply]

end ConeIdentity


section RealScale

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  (μ : InfinitePlace E → ℤ)

/-- The coordinates of `Φ⁻¹(λ a)` are `λ_w a_w`. -/
theorem infiniteAdeleToComplex_infiniteAdeleUnitsEquiv_symm_realScale_mul
    (a : InfinitePlace E → ℂˣ) (w : InfinitePlace E) :
    Φ.infiniteAdeleToComplex w (Φ.infiniteAdeleUnitsEquiv.symm
      ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * a) :
        InfiniteAdeleRing E) = (W.realScale w : ℂ) * a w := by
  rw [← CMType.coe_infiniteAdeleUnitsEquiv_apply, ContinuousMulEquiv.apply_symm_apply]
  simp

/-- The character and the power of the norm at `Φ⁻¹(λ a)`: the angular factors do not see the
positive scales `λ_w`, and the norm is multiplied by `∏ λ_w²`. -/
theorem prod_div_norm_zpow_mul_cpow_realScale (a : InfinitePlace E → ℂˣ) (σ : ℂ) :
    (∏ w, (Φ.infiniteAdeleToComplex w (Φ.infiniteAdeleUnitsEquiv.symm
        ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * a) :
          InfiniteAdeleRing E) /
        ‖Φ.infiniteAdeleToComplex w (Φ.infiniteAdeleUnitsEquiv.symm
          ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * a) :
            InfiniteAdeleRing E)‖) ^ (2 * μ w)) *
      (((∏ w, ‖Φ.infiniteAdeleToComplex w (Φ.infiniteAdeleUnitsEquiv.symm
        ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * a) :
          InfiniteAdeleRing E)‖ ^ 2 : ℝ) : ℂ) ^ σ) =
    (((∏ w, W.realScale w ^ 2 : ℝ) : ℂ) ^ σ) *
      ((∏ w, ((a w : ℂ) / ‖(a w : ℂ)‖) ^ (2 * μ w)) *
        (((∏ w, ‖(a w : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ σ)) := by
  simp only [infiniteAdeleToComplex_infiniteAdeleUnitsEquiv_symm_realScale_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (W.realScale_pos _).le]
  have h_ang (w : InfinitePlace E) : (W.realScale w : ℂ) * a w / ((W.realScale w * ‖(a w : ℂ)‖ :
      ℝ) : ℂ) = (a w : ℂ) / ‖(a w : ℂ)‖ := by
    rw [Complex.ofReal_mul, mul_div_mul_left _ _ (W.ofReal_realScale_ne_zero w)]
  simp only [h_ang, mul_pow, Finset.prod_mul_distrib]
  rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow (by positivity)]
  ring

end RealScale

section Generic

open ReproducingModel GlobalNumberFields.HeckeCharacter IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
open scoped NNReal ENNReal

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {F : Type*} [Ring F] [TopologicalSpace F] [Nontrivial F] {O : Subring F}
  {P : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [DecidableEq (InfinitePlace E)] {s : n → ℤˣ} {t : m → ℤˣ} {S : FramedHermitianSpace E s}
  {T : FramedHermitianSpace E t} (a₀ : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ} (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
  [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
  (m₁ : Measure (adelicUnitaryGroup E t)) [IsFiniteMeasure m₁]
  (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0) (h : ReadsAt O P π)
  {Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ}
  (hΨ : ∀ x, Ψ.val x ≠ 0 → ∃ L : Matrix m n F, L * (of (Function.curry x))ᵀ = 1)
  {ι' q Kc : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype q] [DecidableEq q] {ε' : ι' → ℤˣ}
  (hM : Fock.MixedModel q ε' (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
  {emb : (InfinitePlace E → ℂ) → (q → ℂ)} (hemb_meas : Measurable emb) {c : ℝ≥0}
  (hemb : ∀ x, ‖x‖ₑ ≤ c * ‖emb x‖ₑ)
  [TopologicalSpace Kc] [CompactSpace Kc] [MeasurableSpace Kc] [OpensMeasurableSpace Kc]
  (κ : Measure Kc) [IsFiniteMeasure κ] {χ : Kc → ℂ} {u : Kc → Fock.unitaryGroup ε'}
  (hχ : Continuous χ) (hu : Continuous u) (μ : InfinitePlace E → ℤ) {v : Fock.FockSpace ε'}
  (hv : Fock.HasFiniteMoments v)

include hθ hΨ hemb_meas hemb hχ hu hv in
/-- The theta kernel of the cone integrand is integrable over `G(t) × Kc × (Φ → ℂˣ)`. -/
theorem integrable_pairTheta_localDatum_coneIntegrand {z : ℝ} (hz : 0 < z)
    (g : adelicUnitaryGroup E s) :
    Integrable (fun p : adelicUnitaryGroup E t × Kc × (InfinitePlace E → ℂˣ) ↦
      W.pairTheta a₀ a₀ h₄ h₇ θ (W.localDatum _ hc h Ψ (hM.coneIntegrand emb χ u μ z v p.2))
        (g, p.1))
      (m₁.prod (κ.prod (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar))) :=
  W.integrable_pairTheta_localDatum a₀ a₀ h₄ h₇ hθ m₁ hc h hΨ
    (hM.stronglyMeasurable_coneIntegrand emb hemb_meas hχ.stronglyMeasurable
      hu.stronglyMeasurable μ z v).aestronglyMeasurable
    (hM.lintegral_moment_coneIntegrand_ne_top emb κ hemb hχ hu μ hz hv) g

include hθ hΨ hemb_meas hemb hχ hu hv in
/-- **The cone identity.** Let `Λ` read the values of the mixed model on the line `emb`:
`slice(emb a) = Λ(Φ⁻¹(λ a))`. For `r > 0`, the integral over `G(t) × Kc × E_∞ˣ` of the theta kernel
of `Λ(y)(χ(k) ω(u(k)) v)` times `∏_w (y_w / |y_w|)^{2 μ_w} (∏_w |y_w|²)^r` is `(∏_w λ_w²)^r` times
the integral over `K × (Φ → ℂˣ)` of the theta integrals of the cone integrand. -/
theorem integral_pairTheta_mul_eq_mul_integral_localThetaIntegral_coneIntegrand
    (Λ : (InfiniteAdeleRing E)ˣ →
      Fock.FockSpace ε' →L[ℂ] Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (hΛ : ∀ a : InfinitePlace E → ℂˣ, hM.slice (emb fun w ↦ (a w : ℂ)) =
      Λ (Φ.infiniteAdeleUnitsEquiv.symm
        ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * a)))
    {r : ℝ} (hr : 0 < r) (g : adelicUnitaryGroup E s) :
    ∫ y : adelicUnitaryGroup E t × Kc × (InfiniteAdeleRing E)ˣ,
      W.pairTheta a₀ a₀ h₄ h₇ θ
          (W.localDatum _ hc h Ψ (Λ y.2.2 (χ y.2.1 • Fock.weilRep ε' (u y.2.1) v))) (g, y.1) *
        (∏ w, (Φ.infiniteAdeleToComplex w y.2.2 / ‖Φ.infiniteAdeleToComplex w y.2.2‖) ^
          (2 * μ w)) *
        (((∏ w, ‖Φ.infiniteAdeleToComplex w y.2.2‖ ^ 2 : ℝ) : ℂ) ^ (r : ℂ))
      ∂m₁.prod (κ.prod (GlobalNumberFields.infiniteIdeleHaar E)) =
    (((∏ w, W.realScale w ^ 2 : ℝ) : ℂ) ^ (r : ℂ)) *
      ∫ p, W.localThetaIntegral a₀ h₄ h₇ hθ m₁ hc h Ψ (hM.coneIntegrand emb χ u μ r v p) g
        ∂κ.prod (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar) := by
  rw [Φ.integral_prod_infiniteIdeleHaar m₁ κ
    (fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w))]
  have hpt (y : adelicUnitaryGroup E t × Kc × (InfinitePlace E → ℂˣ)) :
      W.pairTheta a₀ a₀ h₄ h₇ θ (W.localDatum _ hc h Ψ
          (Λ (Φ.infiniteAdeleUnitsEquiv.symm
            ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * y.2.2))
            (χ y.2.1 • Fock.weilRep ε' (u y.2.1) v))) (g, y.1) *
        (∏ w, (Φ.infiniteAdeleToComplex w (Φ.infiniteAdeleUnitsEquiv.symm
            ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * y.2.2) :
              InfiniteAdeleRing E) /
          ‖Φ.infiniteAdeleToComplex w (Φ.infiniteAdeleUnitsEquiv.symm
            ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * y.2.2) :
              InfiniteAdeleRing E)‖) ^ (2 * μ w)) *
        (((∏ w, ‖Φ.infiniteAdeleToComplex w (Φ.infiniteAdeleUnitsEquiv.symm
            ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * y.2.2) :
              InfiniteAdeleRing E)‖ ^ 2 : ℝ) : ℂ) ^ (r : ℂ)) =
      (((∏ w, W.realScale w ^ 2 : ℝ) : ℂ) ^ (r : ℂ)) *
        W.pairTheta a₀ a₀ h₄ h₇ θ (W.localDatum _ hc h Ψ (hM.coneIntegrand emb χ u μ r v y.2))
          (g, y.1) := by
    rw [mul_assoc, prod_div_norm_zpow_mul_cpow_realScale, Fock.MixedModel.coneIntegrand_def,
      localDatum_smul_right, pairTheta_smul, ← hΛ, Fock.coe_coneCharacter_apply_eq_prod_mul_rpow,
      Complex.ofReal_cpow (by positivity)]
    ring
  rw [integral_congr_ae (.of_forall hpt), integral_const_mul,
    integral_prod_symm _ (integrable_pairTheta_localDatum_coneIntegrand W a₀ h₄ h₇ hθ m₁ hc h hΨ
      hM hemb_meas hemb κ hχ hu μ hv hr g)]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [WeilData.localThetaIntegral_apply, WeilData.pairTheta_apply]


include hθ hΨ hemb_meas hemb hχ hu hv in
/-- Integrability of the integrand of the cone identity for complex exponents `σ` with
`0 < re σ`: in the coordinates `Φ⁻¹(λ a)` it is a bounded multiple of the theta kernel of the cone
integrand at `re σ`. -/
theorem integrable_pairTheta_mul_cpow
    (Λ : (InfiniteAdeleRing E)ˣ →
      Fock.FockSpace ε' →L[ℂ] Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (hΛ : ∀ a : InfinitePlace E → ℂˣ, hM.slice (emb fun w ↦ (a w : ℂ)) =
      Λ (Φ.infiniteAdeleUnitsEquiv.symm
        ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * a)))
    {σ : ℂ} (hσ : 0 < σ.re) (g : adelicUnitaryGroup E s) :
    Integrable (fun y : adelicUnitaryGroup E t × Kc × (InfiniteAdeleRing E)ˣ ↦
      W.pairTheta a₀ a₀ h₄ h₇ θ
          (W.localDatum _ hc h Ψ (Λ y.2.2 (χ y.2.1 • Fock.weilRep ε' (u y.2.1) v))) (g, y.1) *
        (∏ w, (Φ.infiniteAdeleToComplex w y.2.2 / ‖Φ.infiniteAdeleToComplex w y.2.2‖) ^
          (2 * μ w)) *
        (((∏ w, ‖Φ.infiniteAdeleToComplex w y.2.2‖ ^ 2 : ℝ) : ℂ) ^ σ))
      (m₁.prod (κ.prod (GlobalNumberFields.infiniteIdeleHaar E))) := by
  rw [Φ.integrable_prod_infiniteIdeleHaar_iff m₁ κ
    (fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w))]
  have hN (a : InfinitePlace E → ℂˣ) : 0 < ∏ w, ‖(a w : ℂ)‖ ^ 2 :=
    Finset.prod_pos fun w _ ↦ pow_pos (norm_pos_iff.2 (a w).ne_zero) 2
  have hmeas : Measurable fun y : adelicUnitaryGroup E t × Kc × (InfinitePlace E → ℂˣ) ↦
      (((∏ w, W.realScale w ^ 2 : ℝ) : ℂ) ^ σ) *
        (((∏ w, ‖(y.2.2 w : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (σ - σ.re)) :=
    (((by fun_prop : Continuous fun a : InfinitePlace E → ℂˣ ↦
      ((∏ w, ‖(a w : ℂ)‖ ^ 2 : ℝ) : ℂ)).measurable.comp measurable_snd.snd).pow_const
        _).const_mul _
  refine ((integrable_pairTheta_localDatum_coneIntegrand W a₀ h₄ h₇ hθ m₁ hc h hΨ hM hemb_meas
    hemb κ hχ hu μ hv hσ g).bdd_mul (c := ‖((∏ w, W.realScale w ^ 2 : ℝ) : ℂ) ^ σ‖)
      hmeas.aestronglyMeasurable (.of_forall fun y ↦ ?_)).congr (.of_forall fun y ↦ ?_)
  · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hN y.2.2)]
    simp
  · have hsplit : (((∏ w, ‖(y.2.2 w : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ σ) =
        (((∏ w, ‖(y.2.2 w : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (σ - σ.re)) *
          (((∏ w, ‖(y.2.2 w : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (σ.re : ℂ)) := by
      rw [← Complex.cpow_add _ _ (by exact_mod_cast (hN y.2.2).ne'), sub_add_cancel]
    simp only
    rw [mul_assoc (W.pairTheta _ _ _ _ _ _ _), prod_div_norm_zpow_mul_cpow_realScale, ← hΛ,
      Fock.MixedModel.coneIntegrand_def, localDatum_smul_right, pairTheta_smul,
      Fock.coe_coneCharacter_apply_eq_prod_mul_rpow, Complex.ofReal_cpow (hN y.2.2).le, hsplit]
    ring

end Generic


section LineCone

open ReproducingModel GlobalNumberFields.HeckeCharacter IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
open scoped NNReal ENNReal

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ}
  {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} (A : IsotropicSplitting S'.gram S.gram Unit)
  (X : IsotropicSplitting T'.gram T.gram Unit) {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)] (hA : IsBaseAdapted S' S A) (hX : IsBaseAdapted T' T X)
  {F : Type*} [Ring F] [TopologicalSpace F] [Nontrivial F] {O : Subring F}
  {P : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F} (a₀ : normOneAutomorphicCharacters E)
  {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ} (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
  [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
  (m₁ : Measure (adelicUnitaryGroup E t)) [IsFiniteMeasure m₁]
  (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0) (h : ReadsAt O P π)
  {Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ}
  (hΨ : ∀ x, Ψ.val x ≠ 0 → ∃ L : Matrix m n F, L * (of (Function.curry x))ᵀ = 1)
  {T₁ : ((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
  {T₂ : ((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s) →L[ℂ] W.spaceOfData (pairSigns t s)}
  {T₃ : ((Unit × n' → InfiniteAdeleRing E) × (Unit × n' → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s')}
  {T₄ : ((m × Unit → InfiniteAdeleRing E) × (m × Unit → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t s') →L[ℂ] W.spaceOfData (pairSigns t s)}
  (hT₁ : (A.homSource T').IsMixedLaw W T₁) (hT₁0 : T₁ 0 ≠ 0)
  (hT₂ : (X.homTarget S).IsMixedLaw W T₂) (hT₂0 : T₂ 0 ≠ 0)
  (hT₃ : (X.homTarget S').IsMixedLaw W T₃) (hT₃0 : T₃ 0 ≠ 0)
  (hT₄ : (A.homSource T).IsMixedLaw W T₄) (hT₄0 : T₄ 0 ≠ 0)
  (μ : InfinitePlace E → ℤ)
  {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))}
  (hv : Fock.HasFiniteMoments v)

omit [DecidableEq (InfinitePlace E)] [MeasurableSpace (adelicUnitaryGroup E t)]
  [OpensMeasurableSpace (adelicUnitaryGroup E t)] in
include hX in
/-- The line of the real line model is bounded below: `‖a‖ₑ ≤ √#m′ ‖emb a‖ₑ`. -/
theorem enorm_le_sqrt_card_mul_enorm_realLineEmbedding {q : Type*} [Fintype q]
    (a : InfinitePlace E → ℂ) :
    ‖a‖ₑ ≤ NNReal.sqrt (Fintype.card m') * ‖(X.realLineEmbedding W a : _ ⊕ q → ℂ)‖ₑ := by
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_sqrt, coe_nnNorm, coe_nnNorm,
    NNReal.coe_natCast]
  exact norm_le_sqrt_card_mul_norm_realLineEmbedding W hX a

omit [DecidableEq (InfinitePlace E)] in
include hA in
/-- The line of the real dual line model is bounded below: `‖a‖ₑ ≤ √#n′ ‖emb a‖ₑ`. -/
theorem enorm_le_sqrt_card_mul_enorm_realDualLineEmbedding {q : Type*} [Fintype q]
    (a : InfinitePlace E → ℂ) :
    ‖a‖ₑ ≤ NNReal.sqrt (Fintype.card n') * ‖(A.realDualLineEmbedding W a : _ ⊕ q → ℂ)‖ₑ := by
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_sqrt, coe_nnNorm, coe_nnNorm,
    NNReal.coe_natCast]
  exact norm_le_sqrt_card_mul_norm_realDualLineEmbedding W hA a

include hθ hΨ hv hT₁ hT₁0 hT₂ hT₂0 in
/-- **The cone identity for the real line terms.** The integral over `G(t) × K × E_∞ˣ` of the
theta kernel of the real line terms at `y` of `χ(k) ω(k) v`, times
`∏_w (y_w / |y_w|)^{2 μ_w} (∏_w |y_w|²)^r`, is `(∏_w λ_w²)^r` times the integral of the theta
integrals of the cone integrand. -/
theorem integral_pairTheta_realLineTerm_eq_mul_integral {r : ℝ} (hr : 0 < r)
    (g : adelicUnitaryGroup E s) :
    ∫ y : adelicUnitaryGroup E t × adelicUnitaryGroup.maxCompact E t' × (InfiniteAdeleRing E)ˣ,
      W.pairTheta a₀ a₀ h₄ h₇ θ (W.localDatum _ hc h Ψ
          (A.realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0
            (scalar Unit (y.2.2 : InfiniteAdeleRing E))
            (coneCompactCharacter (Φ := Φ) (s' := s') μ y.2.1 •
              Fock.weilRep _ (coneCompactHom (Φ := Φ) (s' := s') y.2.1) v))) (g, y.1) *
        (∏ w, (Φ.infiniteAdeleToComplex w y.2.2 / ‖Φ.infiniteAdeleToComplex w y.2.2‖) ^
          (2 * μ w)) *
        (((∏ w, ‖Φ.infiniteAdeleToComplex w y.2.2‖ ^ 2 : ℝ) : ℂ) ^ (r : ℂ))
      ∂m₁.prod (Measure.haar.prod (GlobalNumberFields.infiniteIdeleHaar E)) =
    (((∏ w, W.realScale w ^ 2 : ℝ) : ℂ) ^ (r : ℂ)) *
      ∫ p, W.localThetaIntegral a₀ h₄ h₇ hθ m₁ hc h Ψ
        ((A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0).coneIntegrand
          (X.realLineEmbedding W)
          (coneCompactCharacter (Φ := Φ) (s' := s') μ) (coneCompactHom (Φ := Φ) (s' := s'))
          μ r v p) g
        ∂Measure.haar.prod (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar) :=
  integral_pairTheta_mul_eq_mul_integral_localThetaIntegral_coneIntegrand W a₀ h₄ h₇ hθ m₁ hc h
    hΨ (A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0)
    (continuous_realLineEmbedding X W).measurable
    (enorm_le_sqrt_card_mul_enorm_realLineEmbedding X W hX) Measure.haar
    (continuous_coneCompactCharacter μ) continuous_coneCompactHom μ hv
    (fun y ↦ A.realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0
      (scalar Unit (y : InfiniteAdeleRing E)))
    (fun a ↦ realLineModel_slice_realLineEmbedding hT₁ hT₁0 hT₂ hT₂0 a) hr g

include hθ hΨ hv hT₁ hT₁0 hT₂ hT₂0 in
/-- Integrability of the integrand of the cone identity for the real line terms, for complex `σ`
with `0 < re σ`. -/
theorem integrable_pairTheta_realLineTerm_mul_cpow {σ : ℂ} (hσ : 0 < σ.re)
    (g : adelicUnitaryGroup E s) :
    Integrable (fun y : adelicUnitaryGroup E t × adelicUnitaryGroup.maxCompact E t' ×
        (InfiniteAdeleRing E)ˣ ↦
      W.pairTheta a₀ a₀ h₄ h₇ θ (W.localDatum _ hc h Ψ
          (A.realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0
            (scalar Unit (y.2.2 : InfiniteAdeleRing E))
            (coneCompactCharacter (Φ := Φ) (s' := s') μ y.2.1 •
              Fock.weilRep _ (coneCompactHom (Φ := Φ) (s' := s') y.2.1) v))) (g, y.1) *
        (∏ w, (Φ.infiniteAdeleToComplex w y.2.2 / ‖Φ.infiniteAdeleToComplex w y.2.2‖) ^
          (2 * μ w)) *
        (((∏ w, ‖Φ.infiniteAdeleToComplex w y.2.2‖ ^ 2 : ℝ) : ℂ) ^ σ))
      (m₁.prod (Measure.haar.prod (GlobalNumberFields.infiniteIdeleHaar E))) :=
  integrable_pairTheta_mul_cpow W a₀ h₄ h₇ hθ m₁ hc h hΨ
    (A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0)
    (continuous_realLineEmbedding X W).measurable
    (enorm_le_sqrt_card_mul_enorm_realLineEmbedding X W hX) Measure.haar
    (continuous_coneCompactCharacter μ) continuous_coneCompactHom μ hv
    (fun y ↦ A.realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0
      (scalar Unit (y : InfiniteAdeleRing E)))
    (fun a ↦ realLineModel_slice_realLineEmbedding hT₁ hT₁0 hT₂ hT₂0 a) hσ g

include hθ hΨ hv hT₃ hT₃0 hT₄ hT₄0 in
/-- **The cone identity for the real dual line terms.** The integral over `G(t) × K × E_∞ˣ` of
the theta kernel of the real dual line terms at `y` of `χ(k) ω(k) v`, times
`∏_w (y_w / |y_w|)^{2 μ_w} (∏_w |y_w|²)^r`, is `(∏_w λ_w²)^r` times the integral of the theta
integrals of the cone integrand. -/
theorem integral_pairTheta_realDualLineTerm_eq_mul_integral {r : ℝ} (hr : 0 < r)
    (g : adelicUnitaryGroup E s) :
    ∫ y : adelicUnitaryGroup E t × adelicUnitaryGroup.maxCompact E t' × (InfiniteAdeleRing E)ˣ,
      W.pairTheta a₀ a₀ h₄ h₇ θ (W.localDatum _ hc h Ψ
          (A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0
            (scalar Unit (y.2.2 : InfiniteAdeleRing E))
            (coneCompactCharacter (Φ := Φ) (s' := s') μ y.2.1 •
              Fock.weilRep _ (coneCompactHom (Φ := Φ) (s' := s') y.2.1) v))) (g, y.1) *
        (∏ w, (Φ.infiniteAdeleToComplex w y.2.2 / ‖Φ.infiniteAdeleToComplex w y.2.2‖) ^
          (2 * μ w)) *
        (((∏ w, ‖Φ.infiniteAdeleToComplex w y.2.2‖ ^ 2 : ℝ) : ℂ) ^ (r : ℂ))
      ∂m₁.prod (Measure.haar.prod (GlobalNumberFields.infiniteIdeleHaar E)) =
    (((∏ w, W.realScale w ^ 2 : ℝ) : ℂ) ^ (r : ℂ)) *
      ∫ p, W.localThetaIntegral a₀ h₄ h₇ hθ m₁ hc h Ψ
        ((A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0).coneIntegrand
          (A.realDualLineEmbedding W)
          (coneCompactCharacter (Φ := Φ) (s' := s') μ) (coneCompactHom (Φ := Φ) (s' := s'))
          μ r v p) g
        ∂Measure.haar.prod (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar) :=
  integral_pairTheta_mul_eq_mul_integral_localThetaIntegral_coneIntegrand W a₀ h₄ h₇ hθ m₁ hc h
    hΨ (A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0)
    (continuous_realDualLineEmbedding A W).measurable
    (enorm_le_sqrt_card_mul_enorm_realDualLineEmbedding A W hA) Measure.haar
    (continuous_coneCompactCharacter μ) continuous_coneCompactHom μ hv
    (fun y ↦ A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0
      (scalar Unit (y : InfiniteAdeleRing E)))
    (fun a ↦ realDualLineModel_slice_realDualLineEmbedding hT₃ hT₃0 hT₄ hT₄0 a) hr g

include hθ hΨ hv hT₃ hT₃0 hT₄ hT₄0 in
/-- Integrability of the integrand of the cone identity for the real dual line terms, for complex
`σ` with `0 < re σ`. -/
theorem integrable_pairTheta_realDualLineTerm_mul_cpow {σ : ℂ} (hσ : 0 < σ.re)
    (g : adelicUnitaryGroup E s) :
    Integrable (fun y : adelicUnitaryGroup E t × adelicUnitaryGroup.maxCompact E t' ×
        (InfiniteAdeleRing E)ˣ ↦
      W.pairTheta a₀ a₀ h₄ h₇ θ (W.localDatum _ hc h Ψ
          (A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0
            (scalar Unit (y.2.2 : InfiniteAdeleRing E))
            (coneCompactCharacter (Φ := Φ) (s' := s') μ y.2.1 •
              Fock.weilRep _ (coneCompactHom (Φ := Φ) (s' := s') y.2.1) v))) (g, y.1) *
        (∏ w, (Φ.infiniteAdeleToComplex w y.2.2 / ‖Φ.infiniteAdeleToComplex w y.2.2‖) ^
          (2 * μ w)) *
        (((∏ w, ‖Φ.infiniteAdeleToComplex w y.2.2‖ ^ 2 : ℝ) : ℂ) ^ σ))
      (m₁.prod (Measure.haar.prod (GlobalNumberFields.infiniteIdeleHaar E))) :=
  integrable_pairTheta_mul_cpow W a₀ h₄ h₇ hθ m₁ hc h hΨ
    (A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0)
    (continuous_realDualLineEmbedding A W).measurable
    (enorm_le_sqrt_card_mul_enorm_realDualLineEmbedding A W hA) Measure.haar
    (continuous_coneCompactCharacter μ) continuous_coneCompactHom μ hv
    (fun y ↦ A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0
      (scalar Unit (y : InfiniteAdeleRing E)))
    (fun a ↦ realDualLineModel_slice_realDualLineEmbedding hT₃ hT₃0 hT₄ hT₄0 a) hσ g

end LineCone

end IsotropicSplitting

end TauCeti
