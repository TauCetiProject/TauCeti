/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.MovedFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FiniteData
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.Data.Matrix.Countable
import TauCeti.MeasureTheory.Measure.Count.Basic
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Moving the frames of a pair theta kernel

The operator on the space of maps differs from the pair operator by a character. This accounts
for the inverse character in the change of frame of the theta kernel. Independently normalized
functionals introduce a single phase, uniform in the characters and the datum.

Moving the frames by `p = (k, k′)` conjugates the rational points of `T` by `k′`
(`TauCeti.FramedHermitianSpace.rationalPoints_smul`), and left translation by `k′` carries the
quotient measure of `[op k′ • T]` to that of `[T]`. So the theta integrals of the moved spaces are
those of `S` and `T` translated by `k`, up to the inverse pair character of `p` and one phase,
uniform in the characters and the datum; in particular for the theta integrals with finite data
`I_large` and `I_small`.

## Main results

* `TauCeti.WeilData.exists_norm_eq_one_pairTheta_of_smul`: the kernels of the moved spaces.
* `TauCeti.FramedHermitianSpace.identDistrib_cutoffMeasure_mul_left_smul`: for a left invariant
  `μ` and a measurable `Γ_T`-invariant `F`, `h ↦ F(k′ h)` on `[op k′ • T]` and `F` on `[T]` have
  the same distribution.
* `TauCeti.WeilData.exists_norm_eq_one_thetaIntegral_smul`: the theta integrals of the moved
  spaces.
* `TauCeti.WeilData.exists_norm_eq_one_thetaLarge_smul`,
  `TauCeti.WeilData.exists_norm_eq_one_thetaSmall_smul`: the cases `I_large` and `I_small`.

## Attribution

For the compatibility of splittings underlying the change of frame, see
Harris, Kudla and Sweet, *Theta dichotomy for unitary groups* (JAMS 1996), §1.
Compare `New.Space.pairTheta_move` in `src/Lib/Weil/DualPair/FiniteAction.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
from https://github.com/lsernau/grh-lean at `72fead1`). These proofs were derived independently
from the pair character and transport API. Here the functional is a parameter, and uniqueness
up to phase allows independent choices on the two spaces.

The theta integrals of the moved spaces are adapted from
`New.Exchange.exists_circle_thetaIntegral_localDatum_eq_mul` and
`New.Exchange.exists_thetaLarge_eq_mul_thetaLarge` in
`src/New/Determinant/Exchange/RemovingPlanes.lean` of the same repository and commit. There the
spaces differ also by a rational change of basis and the two theta functionals are the canonical
ones; here the frames are moved by the adelic groups, the theta functionals are any two, and the
datum and the characters are arbitrary.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open MeasureTheory MulOpposite ProbabilityTheory
open scoped NumberField.AdeleRing
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- Precomposing the functional by the operator on the space of maps translates the pair
kernel on the left and removes the character of the translating element. -/
theorem pairTheta_comp_dataWeilRep (a b : normOneAutomorphicCharacters E)
    (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (f : W.spaceOfData (pairSigns s' s))
    (p q : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇
      (θ ∘L W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' p)) f q =
      (pairCharacter s s' a b p : ℂ)⁻¹ * W.pairTheta a b h₄ h₇ θ f (p * q) := by
  rw [pairTheta_mul, pairTheta_apply, pairTheta_apply, pairWeilRep_apply W a b h₄ h₇ p,
    map_smul, smul_eq_mul, inv_mul_cancel_left₀ (Units.ne_zero _),
    ContinuousLinearMap.comp_apply]

/-- For any choices of normalized theta functionals, moving both frames translates the kernel
up to the inverse pair character and a phase independent of the characters and the datum. -/
theorem exists_norm_eq_one_pairTheta_of_smul (S : FramedHermitianSpace E s)
    (T : FramedHermitianSpace E s') (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {ν' : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      ((op p.1 • S).hom (op p.2 • T)).rationalVectors.range)}
    [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {θ θ' : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (S.hom T).rationalVectors ν θ)
    (hθ' : IsThetaFunctional ((op p.1 • S).hom (op p.2 • T)).rationalVectors ν' θ') :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E)
      (f : W.spaceOfData (pairSigns s' s)) (q : adelicUnitaryGroup E s × adelicUnitaryGroup E s'),
      W.pairTheta a b h₄ h₇ θ' f q =
        c * ((pairCharacter s s' a b p : ℂ)⁻¹ * W.pairTheta a b h₄ h₇ θ f (p * q)) := by
  -- The element acting on the space of maps moves both frames at once.
  have h := W.isThetaFunctional_comp_dataWeilRep h₄ h₇ (S.hom T) hθ
    (adelicUnitaryGroup.onHom E s s' p)
  rw [FramedHermitianSpace.smul_onHom_hom] at h
  obtain ⟨c, hc, rfl⟩ := ((h ν').isThetaFunctional_iff_exists_smul
    (W.isSelfDualLattice_rationalVectors _)).mp hθ'
  refine ⟨c, hc, fun a b f q ↦ ?_⟩
  rw [← pairTheta_comp_dataWeilRep, pairTheta_apply, pairTheta_apply,
    _root_.smul_apply, smul_eq_mul]

end TauCeti.WeilData

/-! ### Theta integrals of moved spaces -/

namespace TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {t : ι → ℤˣ} (T : FramedHermitianSpace E t)
  [MeasurableSpace (adelicUnitaryGroup E t)] [BorelSpace (adelicUnitaryGroup E t)]

/-- **Integration over `[op k′ • T]` and `[T]`.** For a left invariant s-finite measure `μ` on
`G(t)`, `k′ ∈ G(t)` and a measurable `F` on `G(t)` invariant under left multiplication by the
rational points `Γ_T`, the function `h ↦ F(k′ h)` for the quotient measure of `μ` by the rational
points of the moved space `op k′ • T` has the same distribution as `F` for the quotient measure of
`μ` by `Γ_T`. -/
theorem identDistrib_cutoffMeasure_mul_left_smul (k : adelicUnitaryGroup E t)
    {μ : Measure (adelicUnitaryGroup E t)} [SFinite μ] [μ.IsMulLeftInvariant]
    [HasOrbitCutoff (Measure.count : Measure T.rationalPoints) (adelicUnitaryGroup E t)]
    {Z : Type*} [MeasurableSpace Z] {F : adelicUnitaryGroup E t → Z} (hF : Measurable F)
    (hF_inv : ∀ γ ∈ T.rationalPoints, ∀ g, F (γ * g) = F g) :
    IdentDistrib (fun g ↦ F (k * g)) F ((op k • T).rationalPoints.cutoffMeasure μ)
      (T.rationalPoints.cutoffMeasure μ) := by
  have : MeasurableMul₂ (adelicUnitaryGroup E t) := ContinuousMul.measurableMul₂
  have : MeasurableSMul₂ T.rationalPoints (adelicUnitaryGroup E t) :=
    ⟨measurable_fst.subtypeVal.mul measurable_snd⟩
  have : MeasurableSMul₂ (op k • T).rationalPoints (adelicUnitaryGroup E t) :=
    ⟨measurable_fst.subtypeVal.mul measurable_snd⟩
  have : Countable T.rationalPoints := T.rationalPoints_def ▸ Set.countable_range _
  -- Conjugation by `k` is a bijection `Γ_{op k • T} = k⁻¹ Γ_T k ≃ Γ_T`, so it carries counting
  -- measure to counting measure.
  let σ : (op k • T).rationalPoints ≃ T.rationalPoints :=
    (MulAut.conj k).toEquiv.subtypeEquiv fun g ↦ by
      simp only [rationalPoints_smul, unop_op, Subgroup.mem_map_equiv, MulAut.conj_symm_apply,
        inv_inv, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
  have : Countable (op k • T).rationalPoints := σ.injective.countable
  let σm : (op k • T).rationalPoints ≃ᵐ T.rationalPoints :=
    ⟨σ, measurable_of_countable _, measurable_of_countable _⟩
  have hσ : MeasurePreserving σm (Measure.count : Measure (op k • T).rationalPoints)
      Measure.count :=
    σ.measurePreserving_count
  let L : adelicUnitaryGroup E t ≃ᵐ adelicUnitaryGroup E t := MeasurableEquiv.mulLeft k
  have hL (γ : (op k • T).rationalPoints) (g : adelicUnitaryGroup E t) :
      L (γ • g) = σm γ • L g := by
    simp [L, σm, σ, Subgroup.smul_def, mul_assoc]
  have hL' (γ : T.rationalPoints) (g : adelicUnitaryGroup E t) :
      L.symm (γ • g) = σm.symm γ • L.symm g := by
    rw [MeasurableEquiv.symm_apply_eq, hL, MeasurableEquiv.apply_symm_apply,
      MeasurableEquiv.apply_symm_apply]
  have : HasOrbitCutoff (Measure.count : Measure (op k • T).rationalPoints)
      (adelicUnitaryGroup E t) :=
    hσ.symm.map_eq ▸ ((Measure.isOrbitCutoff_orbitCutoff _).map σm.symm.measurable L.symm
      hL').hasOrbitCutoff
  exact identDistrib_cutoffMeasure_comp hσ (measurePreserving_mul_left μ k) hL hF
    fun γ g ↦ hF_inv γ γ.property g

end TauCeti.FramedHermitianSpace

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  [MeasurableSpace (adelicUnitaryGroup E s')] [BorelSpace (adelicUnitaryGroup E s')]

/-- **Theta integrals of moved spaces.** Let `θ`, `θ′` be theta functionals of `Hom(S, T)` and of
the moved `Hom(op p.1 • S, op p.2 • T)`, for `p ∈ G(s) × G(s′)`, and `μ` a left invariant s-finite
measure on `G(s′)`. There is `c` of modulus one such that for all characters `a`, `b`, every datum
`f` and every `g`, the theta integral over `[op p.2 • T]` of the kernel of `θ′` at `g` is
`c χ_{a,b}(p)⁻¹` times the theta integral over `[T]` of the kernel of `θ` at `p.1 g`, where
`χ_{a,b}` is the pair character. -/
theorem exists_norm_eq_one_thetaIntegral_smul (S : FramedHermitianSpace E s)
    (T : FramedHermitianSpace E s') (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {ν' : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      ((op p.1 • S).hom (op p.2 • T)).rationalVectors.range)}
    [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {θ θ' : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (S.hom T).rationalVectors ν θ)
    (hθ' : IsThetaFunctional ((op p.1 • S).hom (op p.2 • T)).rationalVectors ν' θ')
    (μ : Measure (adelicUnitaryGroup E s')) [SFinite μ] [μ.IsMulLeftInvariant]
    [HasOrbitCutoff (Measure.count : Measure T.rationalPoints) (adelicUnitaryGroup E s')] :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E)
      (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s),
      (W.pairThetaKernel a b h₄ h₇ hθ'.isLatticeInvariant).thetaIntegral
          ((op p.2 • T).rationalPoints.cutoffMeasure μ) f g =
        c * ((pairCharacter s s' a b p : ℂ)⁻¹ *
          (W.pairThetaKernel a b h₄ h₇ hθ.isLatticeInvariant).thetaIntegral
            (T.rationalPoints.cutoffMeasure μ) f (p.1 * g)) := by
  obtain ⟨c, hc, h⟩ := W.exists_norm_eq_one_pairTheta_of_smul h₄ h₇ S T p hθ hθ'
  refine ⟨c, hc, fun a b f g ↦ ?_⟩
  simp only [FramedHermitianSpace.ThetaKernel.thetaIntegral_def, pairThetaKernel_omega,
    pairThetaKernel_theta]
  -- The kernel of `θ′` at `(g, h)` is that of `θ` at `(p.1 g, p.2 h)`, up to the constants.
  have h_kernel (x : adelicUnitaryGroup E s') :
      θ' (W.pairWeilRep s s' a b h₄ h₇ (g, x) f) =
        c * ((pairCharacter s s' a b p : ℂ)⁻¹ *
          θ (W.pairWeilRep s s' a b h₄ h₇ (p.1 * g, p.2 * x) f)) := by
    simpa only [pairTheta_apply, Prod.mul_def] using h a b f (g, x)
  simp only [h_kernel, integral_const_mul]
  -- Left translation by `p.2` carries the quotient measure of the moved space to that of `T`.
  have h_cont : Continuous fun x ↦ θ (W.pairWeilRep s s' a b h₄ h₇ (p.1 * g, x) f) := by
    simpa only [Function.comp_def, pairTheta_apply] using (W.continuous_pairTheta a b h₄ h₇ θ).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
        Continuous fun x : adelicUnitaryGroup E s' ↦ (f, (p.1 * g, x)))
  rw [(T.identDistrib_cutoffMeasure_mul_left_smul p.2 h_cont.measurable fun γ hγ x ↦ by
    simpa only [one_mul] using W.apply_pairWeilRep_mul_of_mem_rationalPoints
      hθ.isLatticeInvariant (one_mem S.rationalPoints) hγ (p.1 * g) x f).integral_eq]

variable [DecidableEq (InfinitePlace E)] {A : Set (HeightOneSpectrum (𝓞 E))} (hAf : A.Finite)
  (hA : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)

/-- **Large theta integrals of moved spaces.** Under the hypotheses of
`TauCeti.WeilData.exists_norm_eq_one_thetaIntegral_smul` for `X` and `V`, there is `c` of modulus
one such that for every character `ν` of `U(1)` the large theta integral `I_large(v, f)` of
`(op p.1 • X, op p.2 • V)` at `g` is `c χ(p)⁻¹` times that of `(X, V)` at `p.1 g`, where `χ` is the
pair character of `ν⁻¹ υ₁^{⌊n/2⌋}` on both groups. -/
theorem exists_norm_eq_one_thetaLarge_smul (X : FramedHermitianSpace E s)
    (V : FramedHermitianSpace E s') (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    {ν₀ : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (X.hom V).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
    {ν₀' : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      ((op p.1 • X).hom (op p.2 • V)).rationalVectors.range)}
    [IsProbabilityMeasure ν₀'] [ν₀'.IsAddRightInvariant]
    {θ θ' : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (X.hom V).rationalVectors ν₀ θ)
    (hθ' : IsThetaFunctional ((op p.1 • X).hom (op p.2 • V)).rationalVectors ν₀' θ')
    (μ : Measure (adelicUnitaryGroup E s')) [SFinite μ] [μ.IsMulLeftInvariant]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s')] :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (ν : normOneAutomorphicCharacters E)
      (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
      (f : LocallyConstant.compactlySupported ℂ (n' × n → ∀ w : A, w.val.adicCompletion E) ℂ)
      (g : adelicUnitaryGroup E s),
      W.thetaLarge h₄ h₇ ν hAf hA hθ'.isLatticeInvariant μ v f g =
        c * ((pairCharacter s s' (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) p : ℂ)⁻¹ *
          W.thetaLarge h₄ h₇ ν hAf hA hθ.isLatticeInvariant μ v f (p.1 * g)) := by
  obtain ⟨c, hc, h⟩ := W.exists_norm_eq_one_thetaIntegral_smul h₄ h₇ X V p hθ hθ' μ
  exact ⟨c, hc, fun ν v f g ↦ by rw [thetaLarge_def, thetaLarge_def]; exact h _ _ _ g⟩

/-- **Small theta integrals of moved spaces.** Under the hypotheses of
`TauCeti.WeilData.exists_norm_eq_one_thetaIntegral_smul` for `X` and `U`, there is `c` of modulus
one such that for every character `ν` of `U(1)` the small theta integral `I_small(y, f′)` of
`(op p.1 • X, op p.2 • U)` at `g` is `c χ(p)⁻¹` times that of `(X, U)` at `p.1 g`, where `χ` is the
pair character of `ν υ₁^{⌊n/2⌋}` and `υ₁^{#n′}`. -/
theorem exists_norm_eq_one_thetaSmall_smul (X : FramedHermitianSpace E s)
    (U : FramedHermitianSpace E s') (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    {ν₀ : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (X.hom U).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
    {ν₀' : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      ((op p.1 • X).hom (op p.2 • U)).rationalVectors.range)}
    [IsProbabilityMeasure ν₀'] [ν₀'.IsAddRightInvariant]
    {θ θ' : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (X.hom U).rationalVectors ν₀ θ)
    (hθ' : IsThetaFunctional ((op p.1 • X).hom (op p.2 • U)).rationalVectors ν₀' θ')
    (μ : Measure (adelicUnitaryGroup E s')) [SFinite μ] [μ.IsMulLeftInvariant]
    [HasOrbitCutoff (Measure.count : Measure U.rationalPoints) (adelicUnitaryGroup E s')] :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (ν : normOneAutomorphicCharacters E)
      (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
      (f' : LocallyConstant.compactlySupported ℂ (n × n' → ∀ w : A, w.val.adicCompletion E) ℂ)
      (g : adelicUnitaryGroup E s),
      W.thetaSmall h₄ h₇ ν hAf hA hθ'.isLatticeInvariant μ y f' g =
        c * ((pairCharacter s s' (ν * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (normOneAutomorphicRestriction W.υ ^ Fintype.card n') p : ℂ)⁻¹ *
          W.thetaSmall h₄ h₇ ν hAf hA hθ.isLatticeInvariant μ y f' (p.1 * g)) := by
  obtain ⟨c, hc, h⟩ := W.exists_norm_eq_one_thetaIntegral_smul h₄ h₇ X U p hθ hθ' μ
  exact ⟨c, hc, fun ν y f' g ↦ by rw [thetaSmall_def, thetaSmall_def]; exact h _ _ _ g⟩

end TauCeti.WeilData
