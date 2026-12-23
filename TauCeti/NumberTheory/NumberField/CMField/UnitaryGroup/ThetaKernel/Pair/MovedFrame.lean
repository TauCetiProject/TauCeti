/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.MovedFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FiniteData
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.RationalVectors
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors.Transport
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.MovedSpace
import TauCeti.MeasureTheory.Group.OrbitCutoff.Conj
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.OrbitCutoff
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete

/-!
# Moving the frames of a pair theta kernel

The operator on the space of maps differs from the pair operator by a character. This accounts
for the inverse character in the change of frame of the theta kernel. Independently normalized
functionals introduce a single phase, uniform in the characters and the datum.

More generally, let `k ∈ G(s)` carry the rational vectors of `S` into those of `S₁`, and
`k′ ∈ G(s′)` those of `T` into those of `T₁`. Then `ω(k, k′)` carries the rational maps of
`Hom(S, T)` into those of `Hom(S₁, T₁)`, so the kernels of any theta functionals of the two spaces
of maps differ by the pair character of `(k, k′)`, a translation by `(k, k′)` and one phase,
uniform in the characters and the datum. Since `k′` conjugates the rational points of `T₁` to
those of `T`, the theta integrals over `[T₁]` are those over `[T]` translated by `k`, and so are
the theta integrals with finite data `I_large` and `I_small`. Moving the frames by
`p = (k, k′)`, `X₁ = op k • X`, is the special case where the rational vectors correspond exactly.

As everywhere in the pair Weil representation, the statements assume primitive 4th and 7th roots
of unity `h₄`, `h₇` in the field.

## Main results

* `TauCeti.WeilData.exists_norm_eq_one_pairTheta_of_mapsTo`,
  `TauCeti.WeilData.exists_norm_eq_one_pairTheta_of_smul`: the kernels of the two spaces.
* `TauCeti.WeilData.exists_norm_eq_one_thetaIntegral_of_mapsTo`,
  `TauCeti.WeilData.exists_norm_eq_one_thetaIntegral_smul`: their theta integrals.
* `TauCeti.WeilData.exists_norm_eq_one_thetaLarge_of_mapsTo`,
  `TauCeti.WeilData.exists_norm_eq_one_thetaSmall_of_mapsTo`,
  `TauCeti.WeilData.exists_norm_eq_one_thetaLarge_smul`,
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
two theta functionals are the canonical ones; here they are any two, the spaces are related by
any elements of the adelic groups preserving rational vectors, and the datum and the characters
are arbitrary.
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

/-- **Kernels under a change of spaces.** Let `k ∈ G(s)` carry the rational vectors of `S` into
those of `S₁`, and `k′ ∈ G(s′)` those of `T` into those of `T₁`. For theta functionals `θ` of
`Hom(S, T)` and `θ₁` of `Hom(S₁, T₁)` there is `c` of modulus one such that the kernel of `θ₁` at
`q` is `c χ_{a,b}(k, k′)` times the kernel of `θ` at `(k, k′)⁻¹ q`, for all characters `a`, `b`,
every datum and every `q`, where `χ_{a,b}` is the pair character. -/
theorem exists_norm_eq_one_pairTheta_of_mapsTo
    {S S₁ : FramedHermitianSpace E s} {T T₁ : FramedHermitianSpace E s'}
    {k : adelicUnitaryGroup E s}
    (hk : Set.MapsTo (k • ·)
      (S.rationalVectors.range : Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      S₁.rationalVectors.range)
    {k' : adelicUnitaryGroup E s'}
    (hk' : Set.MapsTo (k' • ·)
      (T.rationalVectors.range : Set ((n' → InfiniteAdeleRing E) × (n' → 𝔸ᶠ[E])))
      T₁.rationalVectors.range)
    {ρ : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ρ] [ρ.IsAddRightInvariant]
    {ρ₁ : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (S₁.hom T₁).rationalVectors.range)} [IsProbabilityMeasure ρ₁] [ρ₁.IsAddRightInvariant]
    {θ θ₁ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (S.hom T).rationalVectors ρ θ)
    (hθ₁ : IsThetaFunctional (S₁.hom T₁).rationalVectors ρ₁ θ₁) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E)
      (f : W.spaceOfData (pairSigns s' s)) (q : adelicUnitaryGroup E s × adelicUnitaryGroup E s'),
      W.pairTheta a b h₄ h₇ θ₁ f q =
        c * ((pairCharacter s s' a b (k, k') : ℂ) * W.pairTheta a b h₄ h₇ θ f ((k, k')⁻¹ * q)) := by
  -- `θ₁ ∘ ω(k, k′)` is a theta functional of `Hom(S, T)`, so `θ = c (θ₁ ∘ ω(k, k′))`.
  obtain ⟨c, hc, rfl⟩ := ((W.isThetaFunctional_comp_dataWeilRep_of_mapsTo h₄ h₇ hθ₁
    (FramedHermitianSpace.mapsTo_onHom_smul_rationalVectors_hom S T hk hk')
      ρ).isThetaFunctional_iff_exists_smul (W.isSelfDualLattice_rationalVectors _)).mp hθ
  have hc₀ : c ≠ 0 := by
    rintro rfl
    simp at hc
  refine ⟨c⁻¹, by rw [norm_inv, hc, inv_one], fun a b f q ↦ ?_⟩
  have h := W.pairTheta_comp_dataWeilRep h₄ h₇ a b θ₁ f (k, k') ((k, k')⁻¹ * q)
  rw [mul_inv_cancel_left] at h
  have hχ : (pairCharacter s s' a b (k, k') : ℂ) ≠ 0 := Units.ne_zero _
  rw [pairTheta_apply W a b h₄ h₇ (c • _), _root_.smul_apply, smul_eq_mul, ← pairTheta_apply, h]
  field_simp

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
  -- `p⁻¹` carries the rational vectors of `S` and `T` into those of the moved spaces.
  have hk : Set.MapsTo (p.1⁻¹ • ·)
      (S.rationalVectors.range : Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      (op p.1 • S).rationalVectors.range := by
    rintro _ ⟨γ, rfl⟩
    exact ⟨γ, by rw [FramedHermitianSpace.rationalVectors_smul, MulOpposite.unop_op]⟩
  have hk' : Set.MapsTo (p.2⁻¹ • ·)
      (T.rationalVectors.range : Set ((n' → InfiniteAdeleRing E) × (n' → 𝔸ᶠ[E])))
      (op p.2 • T).rationalVectors.range := by
    rintro _ ⟨γ, rfl⟩
    exact ⟨γ, by rw [FramedHermitianSpace.rationalVectors_smul, MulOpposite.unop_op]⟩
  obtain ⟨c, hc, h⟩ := W.exists_norm_eq_one_pairTheta_of_mapsTo h₄ h₇ hk hk' hθ hθ'
  refine ⟨c, hc, fun a b f q ↦ ?_⟩
  rw [h, show ((p.1⁻¹, p.2⁻¹) : adelicUnitaryGroup E s × adelicUnitaryGroup E s') = p⁻¹ from rfl,
    map_inv, Units.val_inv_eq_inv_val, inv_inv]

/-! ### Theta integrals of moved spaces -/

variable [MeasurableSpace (adelicUnitaryGroup E s')] [BorelSpace (adelicUnitaryGroup E s')]

/-- **Theta integrals under a change of spaces.** Under the hypotheses of
`TauCeti.WeilData.exists_norm_eq_one_pairTheta_of_mapsTo`, let `μ` be a left invariant s-finite
measure on `G(s′)`. There is `c` of modulus one such that for all characters `a`, `b`, every datum
`f` and every `g`, the theta integral over `[T₁]` of the kernel of `θ₁` at `g` is
`c χ_{a,b}(k, k′)` times the theta integral over `[T]` of the kernel of `θ` at `k⁻¹ g`. -/
theorem exists_norm_eq_one_thetaIntegral_of_mapsTo
    {S S₁ : FramedHermitianSpace E s} {T T₁ : FramedHermitianSpace E s'}
    {k : adelicUnitaryGroup E s}
    (hk : Set.MapsTo (k • ·)
      (S.rationalVectors.range : Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      S₁.rationalVectors.range)
    {k' : adelicUnitaryGroup E s'}
    (hk' : Set.MapsTo (k' • ·)
      (T.rationalVectors.range : Set ((n' → InfiniteAdeleRing E) × (n' → 𝔸ᶠ[E])))
      T₁.rationalVectors.range)
    {ρ : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ρ] [ρ.IsAddRightInvariant]
    {ρ₁ : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (S₁.hom T₁).rationalVectors.range)} [IsProbabilityMeasure ρ₁] [ρ₁.IsAddRightInvariant]
    {θ θ₁ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (S.hom T).rationalVectors ρ θ)
    (hθ₁ : IsThetaFunctional (S₁.hom T₁).rationalVectors ρ₁ θ₁)
    (μ : Measure (adelicUnitaryGroup E s')) [SFinite μ] [μ.IsMulLeftInvariant] :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E)
      (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s),
      (W.pairThetaKernel a b h₄ h₇ hθ₁.isLatticeInvariant).thetaIntegral
          (T₁.rationalPoints.cutoffMeasure μ) f g =
        c * ((pairCharacter s s' a b (k, k') : ℂ) *
          (W.pairThetaKernel a b h₄ h₇ hθ.isLatticeInvariant).thetaIntegral
            (T.rationalPoints.cutoffMeasure μ) f (k⁻¹ * g)) := by
  obtain ⟨c, hc, h⟩ := W.exists_norm_eq_one_pairTheta_of_mapsTo h₄ h₇ hk hk' hθ hθ₁
  refine ⟨c, hc, fun a b f g ↦ ?_⟩
  simp only [FramedHermitianSpace.ThetaKernel.thetaIntegral_def, pairThetaKernel_omega,
    pairThetaKernel_theta]
  -- The kernel of `θ₁` at `(g, h)` is that of `θ` at `(k⁻¹ g, k′⁻¹ h)`, up to the constants.
  have h_kernel (x : adelicUnitaryGroup E s') :
      θ₁ (W.pairWeilRep s s' a b h₄ h₇ (g, x) f) =
        c * ((pairCharacter s s' a b (k, k') : ℂ) *
          θ (W.pairWeilRep s s' a b h₄ h₇ (k⁻¹ * g, k'⁻¹ * x) f)) := by
    simpa only [pairTheta_apply, Prod.inv_mk, Prod.mk_mul_mk] using h a b f (g, x)
  simp only [h_kernel, integral_const_mul]
  -- Translation by `k′⁻¹` carries the quotient measure of `[T₁]` to that of `[T]`, since
  -- `Γ_{T₁} = k′ Γ_T k′⁻¹`.
  have h_cont : Continuous fun x ↦ θ (W.pairWeilRep s s' a b h₄ h₇ (k⁻¹ * g, x) f) := by
    simpa only [Function.comp_def, pairTheta_apply] using (W.continuous_pairTheta a b h₄ h₇ θ).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
        Continuous fun x : adelicUnitaryGroup E s' ↦ (f, (k⁻¹ * g, x)))
  have h_inv : ∀ γ ∈ T.rationalPoints, ∀ x,
      θ (W.pairWeilRep s s' a b h₄ h₇ (k⁻¹ * g, γ * x) f) =
        θ (W.pairWeilRep s s' a b h₄ h₇ (k⁻¹ * g, x) f) := fun γ hγ x ↦ by
    simpa only [one_mul] using W.apply_pairWeilRep_mul_of_mem_rationalPoints
      hθ.isLatticeInvariant (one_mem S.rationalPoints) hγ (k⁻¹ * g) x f
  have h_id := T.rationalPoints.identDistrib_cutoffMeasure_map_conj k'⁻¹ h_cont.measurable h_inv
    (μ := μ)
  rw [← FramedHermitianSpace.rationalPoints_eq_map_conj_of_mapsTo
    (FramedHermitianSpace.mapsTo_rationalVectors_inv hk')] at h_id
  rw [h_id.integral_eq]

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
    (μ : Measure (adelicUnitaryGroup E s')) [SFinite μ] [μ.IsMulLeftInvariant] :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E)
      (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s),
      (W.pairThetaKernel a b h₄ h₇ hθ'.isLatticeInvariant).thetaIntegral
          ((op p.2 • T).rationalPoints.cutoffMeasure μ) f g =
        c * ((pairCharacter s s' a b p : ℂ)⁻¹ *
          (W.pairThetaKernel a b h₄ h₇ hθ.isLatticeInvariant).thetaIntegral
            (T.rationalPoints.cutoffMeasure μ) f (p.1 * g)) := by
  have hk : Set.MapsTo (p.1⁻¹ • ·)
      (S.rationalVectors.range : Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      (op p.1 • S).rationalVectors.range := by
    rintro _ ⟨γ, rfl⟩
    exact ⟨γ, by rw [FramedHermitianSpace.rationalVectors_smul, MulOpposite.unop_op]⟩
  have hk' : Set.MapsTo (p.2⁻¹ • ·)
      (T.rationalVectors.range : Set ((n' → InfiniteAdeleRing E) × (n' → 𝔸ᶠ[E])))
      (op p.2 • T).rationalVectors.range := by
    rintro _ ⟨γ, rfl⟩
    exact ⟨γ, by rw [FramedHermitianSpace.rationalVectors_smul, MulOpposite.unop_op]⟩
  obtain ⟨c, hc, h⟩ := W.exists_norm_eq_one_thetaIntegral_of_mapsTo h₄ h₇ hk hk' hθ hθ' μ
  refine ⟨c, hc, fun a b f g ↦ ?_⟩
  rw [h, show ((p.1⁻¹, p.2⁻¹) : adelicUnitaryGroup E s × adelicUnitaryGroup E s') = p⁻¹ from rfl,
    map_inv, Units.val_inv_eq_inv_val, inv_inv]

variable [DecidableEq (InfinitePlace E)] {A : Set (HeightOneSpectrum (𝓞 E))} (hAf : A.Finite)
  (hA : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)

/-- **Large theta integrals under a change of spaces.** Under the hypotheses of
`TauCeti.WeilData.exists_norm_eq_one_thetaIntegral_of_mapsTo` for `(X, V)` and `(X₁, V₁)`, there is
`c` of modulus one such that for every character `ν` of `U(1)` the large theta integral
`I_large(v, f)` of `(X₁, V₁)` at `g` is `c χ(k, k′)` times that of `(X, V)` at `k⁻¹ g`, where `χ` is
the pair character of `ν⁻¹ υ₁^{⌊n/2⌋}` on both groups. -/
theorem exists_norm_eq_one_thetaLarge_of_mapsTo
    {X X₁ : FramedHermitianSpace E s} {V V₁ : FramedHermitianSpace E s'}
    {k : adelicUnitaryGroup E s}
    (hk : Set.MapsTo (k • ·)
      (X.rationalVectors.range : Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      X₁.rationalVectors.range)
    {k' : adelicUnitaryGroup E s'}
    (hk' : Set.MapsTo (k' • ·)
      (V.rationalVectors.range : Set ((n' → InfiniteAdeleRing E) × (n' → 𝔸ᶠ[E])))
      V₁.rationalVectors.range)
    {ρ : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (X.hom V).rationalVectors.range)} [IsProbabilityMeasure ρ] [ρ.IsAddRightInvariant]
    {ρ₁ : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (X₁.hom V₁).rationalVectors.range)} [IsProbabilityMeasure ρ₁] [ρ₁.IsAddRightInvariant]
    {θ θ₁ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (X.hom V).rationalVectors ρ θ)
    (hθ₁ : IsThetaFunctional (X₁.hom V₁).rationalVectors ρ₁ θ₁)
    (μ : Measure (adelicUnitaryGroup E s')) [SFinite μ] [μ.IsMulLeftInvariant] :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (ν : normOneAutomorphicCharacters E)
      (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
      (f : LocallyConstant.compactlySupported ℂ (n' × n → ∀ w : A, w.val.adicCompletion E) ℂ)
      (g : adelicUnitaryGroup E s),
      W.thetaLarge h₄ h₇ ν hAf hA hθ₁.isLatticeInvariant μ v f g =
        c * ((pairCharacter s s' (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (ν⁻¹ * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) (k, k') : ℂ) *
          W.thetaLarge h₄ h₇ ν hAf hA hθ.isLatticeInvariant μ v f (k⁻¹ * g)) := by
  obtain ⟨c, hc, h⟩ := W.exists_norm_eq_one_thetaIntegral_of_mapsTo h₄ h₇ hk hk' hθ hθ₁ μ
  exact ⟨c, hc, fun ν v f g ↦ by rw [thetaLarge_def, thetaLarge_def]; exact h _ _ _ g⟩

/-- **Small theta integrals under a change of spaces.** Under the hypotheses of
`TauCeti.WeilData.exists_norm_eq_one_thetaIntegral_of_mapsTo` for `(X, U)` and `(X₁, U₁)`, there is
`c` of modulus one such that for every character `ν` of `U(1)` the small theta integral
`I_small(y, f′)` of `(X₁, U₁)` at `g` is `c χ(k, k′)` times that of `(X, U)` at `k⁻¹ g`, where
`χ` is the pair character of `ν υ₁^{⌊n/2⌋}` and `υ₁^{#n′}`. -/
theorem exists_norm_eq_one_thetaSmall_of_mapsTo
    {X X₁ : FramedHermitianSpace E s} {U U₁ : FramedHermitianSpace E s'}
    {k : adelicUnitaryGroup E s}
    (hk : Set.MapsTo (k • ·)
      (X.rationalVectors.range : Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      X₁.rationalVectors.range)
    {k' : adelicUnitaryGroup E s'}
    (hk' : Set.MapsTo (k' • ·)
      (U.rationalVectors.range : Set ((n' → InfiniteAdeleRing E) × (n' → 𝔸ᶠ[E])))
      U₁.rationalVectors.range)
    {ρ : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (X.hom U).rationalVectors.range)} [IsProbabilityMeasure ρ] [ρ.IsAddRightInvariant]
    {ρ₁ : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (X₁.hom U₁).rationalVectors.range)} [IsProbabilityMeasure ρ₁] [ρ₁.IsAddRightInvariant]
    {θ θ₁ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (X.hom U).rationalVectors ρ θ)
    (hθ₁ : IsThetaFunctional (X₁.hom U₁).rationalVectors ρ₁ θ₁)
    (μ : Measure (adelicUnitaryGroup E s')) [SFinite μ] [μ.IsMulLeftInvariant] :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (ν : normOneAutomorphicCharacters E)
      (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
      (f' : LocallyConstant.compactlySupported ℂ (n × n' → ∀ w : A, w.val.adicCompletion E) ℂ)
      (g : adelicUnitaryGroup E s),
      W.thetaSmall h₄ h₇ ν hAf hA hθ₁.isLatticeInvariant μ y f' g =
        c * ((pairCharacter s s' (ν * normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
          (normOneAutomorphicRestriction W.υ ^ Fintype.card n') (k, k') : ℂ) *
          W.thetaSmall h₄ h₇ ν hAf hA hθ.isLatticeInvariant μ y f' (k⁻¹ * g)) := by
  obtain ⟨c, hc, h⟩ := W.exists_norm_eq_one_thetaIntegral_of_mapsTo h₄ h₇ hk hk' hθ hθ₁ μ
  exact ⟨c, hc, fun ν y f' g ↦ by rw [thetaSmall_def, thetaSmall_def]; exact h _ _ _ g⟩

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
    (μ : Measure (adelicUnitaryGroup E s')) [SFinite μ] [μ.IsMulLeftInvariant] :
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
    (μ : Measure (adelicUnitaryGroup E s')) [SFinite μ] [μ.IsMulLeftInvariant] :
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
