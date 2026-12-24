/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.LocalDatum.ConeIntegral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.RealLine.InfiniteUnits
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Fourier
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MaxCompact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair

/-!
# Cone integrals of pairs of one-line splittings

Let `A` split `S′` over `S` and `X` split `T′` over `T`, both along one line and base-adapted. This
file defines the cone integral of a Fock vector of `Hom(S′, T′)` for such a pair, the test vector
of the large theta integral of the Siegel-Weil formulas, and proves the cone identity that turns
the archimedean part of the Tate integral of the plane constant term into the theta integrals of
the cone integrand.

The real line models of `A` and `X` depend on families of slices with the mixed law; they do not
depend on the choice of such families (`TauCeti.IsotropicSplitting.realLineModel_congr`), so the
cone integral does not depend on the families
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

* `TauCeti.IsotropicSplitting.IsBaseAdapted.pairConeIntegral_true` and
  `TauCeti.IsotropicSplitting.IsBaseAdapted.pairConeIntegral_false`: the cone integral of either
  side as the cone integral of the real (dual) line model for any families with the mixed laws.
* `TauCeti.IsotropicSplitting.integral_pairTheta_realLineTerm_eq_mul_integral` and
  `TauCeti.IsotropicSplitting.integral_pairTheta_realDualLineTerm_eq_mul_integral`: the integral
  over `G(t) × K × E_∞ˣ` of the theta kernel of the real (dual) line terms, against the
  archimedean Tate integrand, is `(∏_w λ_w²)^r` times the integral of the theta integrals of the
  cone integrand.
* `TauCeti.IsotropicSplitting.integrable_pairTheta_realLineTerm_mul_cpow` and
  `TauCeti.IsotropicSplitting.integrable_pairTheta_realDualLineTerm_mul_cpow`: the integrands are
  integrable for `0 < re σ`, for any two characters of the theta kernel.

## References

Adapted from `New.Exchange.coneKernel`, `New.Exchange.coneKernel_eq` and
`New.Exchange.integrable_theta_cone` in `src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
There the real line model is fixed with the splitting; here the families with the mixed laws are
parameters.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open WeilData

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

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [DecidableEq (InfinitePlace E)] in
/-- The defining formula of `coneCompactCharacter`. -/
theorem coneCompactCharacter_def (μ : InfinitePlace E → ℤ)
    (k : adelicUnitaryGroup.maxCompact E t') :
    coneCompactCharacter (Φ := Φ) (s' := s') μ k =
      (Fock.piPairCharacter t' s' (InfinitePlace E) (fun w ↦ (Fintype.card n' : ℤ) / 2 - μ w) 0
        (fun w ↦ fockUnitaryAt Φ w t' (adelicUnitaryGroup.infinitePart E t' k), 1) : ℂ) :=
  (rfl)

/-- The unitary operator by which the standard compact subgroup of `G(t′)` acts in the cone
integral: the components at the infinite places act on the Fock space of `Hom(S′, T′)`. -/
def coneCompactHom (k : adelicUnitaryGroup.maxCompact E t') :
    Fock.unitaryGroup (Fock.blockSign (InfinitePlace E) (pairSigns t' s')) :=
  Fock.piPairHom t' s' (InfinitePlace E)
    (fun w ↦ fockUnitaryAt Φ w t' (adelicUnitaryGroup.infinitePart E t' k), 1)


omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- The defining formula of `coneCompactHom`. -/
theorem coneCompactHom_def (k : adelicUnitaryGroup.maxCompact E t') :
    coneCompactHom (Φ := Φ) (s' := s') k = Fock.piPairHom t' s' (InfinitePlace E)
      (fun w ↦ fockUnitaryAt Φ w t' (adelicUnitaryGroup.infinitePart E t' k), 1) :=
  (rfl)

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

/-- The cone integral of side `true` is that of the real line model. -/
theorem pairConeIntegralWith_true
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
    (μ : InfinitePlace E → ℤ) (z : ℝ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    A.pairConeIntegralWith X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 hT₃ hT₃0 hT₄ hT₄0 μ true z v =
      (A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0).coneIntegral (X.realLineEmbedding W)
        Measure.haar (coneCompactCharacter (Φ := Φ) (s' := s') μ)
        (coneCompactHom (Φ := Φ) (s' := s')) μ z v :=
  (rfl)

/-- The cone integral of side `false` is that of the real dual line model. -/
theorem pairConeIntegralWith_false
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
    (μ : InfinitePlace E → ℤ) (z : ℝ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    A.pairConeIntegralWith X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 hT₃ hT₃0 hT₄ hT₄0 μ false z v =
      (A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0).coneIntegral
        (A.realDualLineEmbedding W) Measure.haar (coneCompactCharacter (Φ := Φ) (s' := s') μ)
        (coneCompactHom (Φ := Φ) (s' := s')) μ z v :=
  (rfl)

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
    ((A.homSource T').exists_isMixedLaw_ne_zero W h₄ h₇).choose_spec.1
    ((A.homSource T').exists_isMixedLaw_ne_zero W h₄ h₇).choose_spec.2
    ((X.homTarget S).exists_isMixedLaw_ne_zero W h₄ h₇).choose_spec.1
    ((X.homTarget S).exists_isMixedLaw_ne_zero W h₄ h₇).choose_spec.2
    ((X.homTarget S').exists_isMixedLaw_ne_zero W h₄ h₇).choose_spec.1
    ((X.homTarget S').exists_isMixedLaw_ne_zero W h₄ h₇).choose_spec.2
    ((A.homSource T).exists_isMixedLaw_ne_zero W h₄ h₇).choose_spec.1
    ((A.homSource T).exists_isMixedLaw_ne_zero W h₄ h₇).choose_spec.2 μ β z v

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

/-- The cone integral of side `true` of a pair of one-line splittings is the cone integral of the
real line model, for any families with the mixed laws that are nonzero at `0`. -/
theorem _root_.TauCeti.IsotropicSplitting.IsBaseAdapted.pairConeIntegral_true
    (hA : IsBaseAdapted S' S A) (hX : IsBaseAdapted T' T X) {W : WeilData Φ}
    {h₄ : IsPrimitiveRoot ζ₄ 4} {h₇ : IsPrimitiveRoot ζ₇ 7}
    {T₁ : ((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
    {T₂ : ((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s) →L[ℂ] W.spaceOfData (pairSigns t s)}
    (hT₁ : (A.homSource T').IsMixedLaw W T₁) (hT₁0 : T₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W T₂) (hT₂0 : T₂ 0 ≠ 0)
    (μ : InfinitePlace E → ℤ) (z : ℝ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    hA.pairConeIntegral hX W h₄ h₇ μ true z v =
      (A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0).coneIntegral (X.realLineEmbedding W)
        Measure.haar (coneCompactCharacter (Φ := Φ) (s' := s') μ)
        (coneCompactHom (Φ := Φ) (s' := s')) μ z v := by
  rw [IsBaseAdapted.pairConeIntegral, pairConeIntegralWith_true,
    realLineModel_congr A X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0]

/-- The cone integral of side `false` of a pair of one-line splittings is the cone integral of the
real dual line model, for any families with the mixed laws that are nonzero at `0`. -/
theorem _root_.TauCeti.IsotropicSplitting.IsBaseAdapted.pairConeIntegral_false
    (hA : IsBaseAdapted S' S A) (hX : IsBaseAdapted T' T X) {W : WeilData Φ}
    {h₄ : IsPrimitiveRoot ζ₄ 4} {h₇ : IsPrimitiveRoot ζ₇ 7}
    {T₃ : ((Unit × n' → InfiniteAdeleRing E) × (Unit × n' → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s')}
    {T₄ : ((m × Unit → InfiniteAdeleRing E) × (m × Unit → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t s') →L[ℂ] W.spaceOfData (pairSigns t s)}
    (hT₃ : (X.homTarget S').IsMixedLaw W T₃) (hT₃0 : T₃ 0 ≠ 0)
    (hT₄ : (A.homSource T).IsMixedLaw W T₄) (hT₄0 : T₄ 0 ≠ 0)
    (μ : InfinitePlace E → ℤ) (z : ℝ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    hA.pairConeIntegral hX W h₄ h₇ μ false z v =
      (A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0).coneIntegral
        (A.realDualLineEmbedding W) Measure.haar (coneCompactCharacter (Φ := Φ) (s' := s') μ)
        (coneCompactHom (Φ := Φ) (s' := s')) μ z v := by
  rw [IsBaseAdapted.pairConeIntegral, pairConeIntegralWith_false,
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

section Generic

open ReproducingModel GlobalNumberFields.HeckeCharacter IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
open scoped NNReal ENNReal

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {F : Type*} [Ring F] [TopologicalSpace F] [Nontrivial F] {O : Subring F}
  {P : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [DecidableEq (InfinitePlace E)] {s : n → ℤˣ} {t : m → ℤˣ} {S : FramedHermitianSpace E s}
  {T : FramedHermitianSpace E t} (a₀ b₀ : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E}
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
      W.pairTheta a₀ b₀ h₄ h₇ θ (W.localDatum _ hc h Ψ (hM.coneIntegrand emb χ u μ z v p.2))
        (g, p.1))
      (m₁.prod (κ.prod (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar))) :=
  W.integrable_pairTheta_localDatum a₀ b₀ h₄ h₇ hθ m₁ hc h hΨ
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
    rw [mul_assoc, W.prod_div_norm_zpow_mul_cpow_realScale, Fock.MixedModel.coneIntegrand_def,
      localDatum_smul_right, pairTheta_smul, ← hΛ, Fock.coe_coneCharacter_apply_eq_prod_mul_rpow,
      Complex.ofReal_cpow (by positivity)]
    ring
  rw [integral_congr_ae (.of_forall hpt), integral_const_mul,
    ← W.localThetaIntegral_coneIntegral_eq_integral_prod a₀ h₄ h₇ hθ m₁ hc h hΨ hM hemb_meas hemb
      κ hχ hu μ hr hv g,
    W.localThetaIntegral_coneIntegral a₀ h₄ h₇ hθ m₁ hc h hΨ hM hemb_meas hemb κ hχ hu μ hr hv g]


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
      W.pairTheta a₀ b₀ h₄ h₇ θ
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
  refine ((integrable_pairTheta_localDatum_coneIntegrand W a₀ b₀ h₄ h₇ hθ m₁ hc h hΨ hM hemb_meas
    hemb κ hχ hu μ hv hσ g).bdd_mul (c := ‖((∏ w, W.realScale w ^ 2 : ℝ) : ℂ) ^ σ‖)
      hmeas.aestronglyMeasurable (.of_forall fun y ↦ ?_)).congr (.of_forall fun y ↦ ?_)
  · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hN y.2.2)]
    simp
  · have hsplit : (((∏ w, ‖(y.2.2 w : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ σ) =
        (((∏ w, ‖(y.2.2 w : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (σ - σ.re)) *
          (((∏ w, ‖(y.2.2 w : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (σ.re : ℂ)) := by
      rw [← Complex.cpow_add _ _ (by exact_mod_cast (hN y.2.2).ne'), sub_add_cancel]
    simp only
    rw [mul_assoc (W.pairTheta _ _ _ _ _ _ _), W.prod_div_norm_zpow_mul_cpow_realScale, ← hΛ,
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
  {P : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F} (a₀ b₀ : normOneAutomorphicCharacters E)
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
    (enorm_le_sqrt_card_mul_enorm_realLineEmbedding W hX) Measure.haar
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
      W.pairTheta a₀ b₀ h₄ h₇ θ (W.localDatum _ hc h Ψ
          (A.realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0
            (scalar Unit (y.2.2 : InfiniteAdeleRing E))
            (coneCompactCharacter (Φ := Φ) (s' := s') μ y.2.1 •
              Fock.weilRep _ (coneCompactHom (Φ := Φ) (s' := s') y.2.1) v))) (g, y.1) *
        (∏ w, (Φ.infiniteAdeleToComplex w y.2.2 / ‖Φ.infiniteAdeleToComplex w y.2.2‖) ^
          (2 * μ w)) *
        (((∏ w, ‖Φ.infiniteAdeleToComplex w y.2.2‖ ^ 2 : ℝ) : ℂ) ^ σ))
      (m₁.prod (Measure.haar.prod (GlobalNumberFields.infiniteIdeleHaar E))) :=
  integrable_pairTheta_mul_cpow W a₀ b₀ h₄ h₇ hθ m₁ hc h hΨ
    (A.realLineModel X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0)
    (continuous_realLineEmbedding X W).measurable
    (enorm_le_sqrt_card_mul_enorm_realLineEmbedding W hX) Measure.haar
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
    (enorm_le_sqrt_card_mul_enorm_realDualLineEmbedding W hA) Measure.haar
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
      W.pairTheta a₀ b₀ h₄ h₇ θ (W.localDatum _ hc h Ψ
          (A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0
            (scalar Unit (y.2.2 : InfiniteAdeleRing E))
            (coneCompactCharacter (Φ := Φ) (s' := s') μ y.2.1 •
              Fock.weilRep _ (coneCompactHom (Φ := Φ) (s' := s') y.2.1) v))) (g, y.1) *
        (∏ w, (Φ.infiniteAdeleToComplex w y.2.2 / ‖Φ.infiniteAdeleToComplex w y.2.2‖) ^
          (2 * μ w)) *
        (((∏ w, ‖Φ.infiniteAdeleToComplex w y.2.2‖ ^ 2 : ℝ) : ℂ) ^ σ))
      (m₁.prod (Measure.haar.prod (GlobalNumberFields.infiniteIdeleHaar E))) :=
  integrable_pairTheta_mul_cpow W a₀ b₀ h₄ h₇ hθ m₁ hc h hΨ
    (A.realDualLineModel X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0)
    (continuous_realDualLineEmbedding A W).measurable
    (enorm_le_sqrt_card_mul_enorm_realDualLineEmbedding W hA) Measure.haar
    (continuous_coneCompactCharacter μ) continuous_coneCompactHom μ hv
    (fun y ↦ A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0
      (scalar Unit (y : InfiniteAdeleRing E)))
    (fun a ↦ realDualLineModel_slice_realDualLineEmbedding hT₃ hT₃0 hT₄ hT₄0 a) hσ g

end LineCone

end IsotropicSplitting

end TauCeti
