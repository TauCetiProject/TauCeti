/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.DeterminantTransfer
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Level.DefiniteClassSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.Definite
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ModularIntegral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Equivariance
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVolume
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.OrbitCutoff

/-!
# Moving an exchange identity to explicit products of determinants

Let `E` be a CM field with Weil data `W`. Fix bijections `j : m ⊕ l ≃ n`, `f : p ⊕ l ≃ b` and
`e : p ⊕ a ≃ m`, and hermitian spaces `X`, `V`, `V′` with adelic frames of signs `blockSigns j`,
`(1, …, 1)` and `blockSigns f`, of ranks `n`, `a` and `b`. Suppose that for some Fock vector `v`
of `(X, V)` the theta integral over `[U(V)]` of the datum `v ⊗ (lift Φ₁ · vac)` modulo `𝔪` is, at
every point, `c` times the integral over `U(V′)` of the kernel modulo `𝔪` with data `Ψ₁` and the
matched polynomial `Q₀` of the standard frame. Then, up to a number `κ` that depends only on `v`,
the same holds with the stacked product of determinants of any `η` on the left and its matched
polynomial on the right. For the cutoff measure of a Haar measure on `U(V)` and `Φ₁` fixed by the
integral points, the left side is a class sum over `Γ_{V,f} \ G_f(V) / K₀`.

## Main results

* `TauCeti.WeilData.exists_mul_thetaIntegral_stackedDetProd_eq`: the identity for the explicit
  products of determinants.
* `TauCeti.WeilData.exists_mul_doubleCosetClassSum_stackedDetProd_eq`: the same with a class sum
  on the left.

## Attribution

Adapted from `New.Rows.exists_stdClassSum_eq_of_exchange` in
`src/New/Determinant/Exchange/ExplicitMatching.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `V` is the standard definite space, the
measures are the quotient measures, `Φ₁` and `Ψ₁` are matched functions for a tame character, and
the left side is a class sum from the start.
-/

public section

open MeasureTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped Kronecker

namespace TauCeti.WeilData

open ReproducingModel adelicUnitaryGroup FramedHermitianSpace Fock

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {a b l m n p : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype l]
  [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p]
  [DecidableEq p] [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {j : m ⊕ l ≃ n} {f : p ⊕ l ≃ b}
  {X : FramedHermitianSpace E (blockSigns j)} {V : FramedHermitianSpace E (1 : a → ℤˣ)}
  {V' : FramedHermitianSpace E (blockSigns f)}
  {θ : W.spaceOfData (pairSigns (1 : a → ℤˣ) (blockSigns j)) →L[ℂ] ℂ}
  {θ' : W.spaceOfData (pairSigns (blockSigns j) (blockSigns f)) →L[ℂ] ℂ}

section Translate

variable {k k' : Type*} [Fintype k] [DecidableEq k] [Fintype k'] [DecidableEq k'] {s : k → ℤˣ}
  {s' : k' → ℤˣ} {θ₀ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  {α₁ α₂ : normOneAutomorphicCharacters E} {e₁ e₂ : InfinitePlace E → ℤ}

/-- **Real translates in the second variable move the polynomial.** If `a`, `b` have weights `e`,
`e′` and the family `x` of real points of `U(s′)` carries the Fock vector of `Q₀` to that of `Q`,
`ω_∞(x) v_{Q₀} = v_Q` for the weights `(e, 0)`, then
`θ^{a,b}[Ψ, Q₀](y, g x) = θ^{a,b}[Ψ, Q](y, g)`. -/
theorem modKernel_mul_ofInfinite_eq {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (α₁.val u : ℂ) = Φ.normOneWeightCharacter e₁ u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (α₂.val u : ℂ) = Φ.normOneWeightCharacter e₂ u)
    (Ψ : (k' × k → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    {Q₀ Q : MvPolynomial (InfinitePlace E × k' × k) ℂ} (x : InfinitePlace E → unitaryGroup s')
    (hQ : piPairWeil s' s (InfinitePlace E) e₁ 0 (x, 1) (polyVector _ Q₀) = polyVector _ Q)
    (y : adelicUnitaryGroup E s) (g : adelicUnitaryGroup E s') :
    W.modKernel α₁ α₂ h₄ h₇ θ₀ h𝔪 Ψ Q₀ (y, g * ofInfinite E s' ((fockUnitaryEquiv Φ s').symm x)) =
      W.modKernel α₁ α₂ h₄ h₇ θ₀ h𝔪 Ψ Q (y, g) := by
  have hp : ((y, g * ofInfinite E s' ((fockUnitaryEquiv Φ s').symm x)) :
      adelicUnitaryGroup E s × adelicUnitaryGroup E s') =
      (y, g) * (ofInfinite E s 1, ofInfinite E s' ((fockUnitaryEquiv Φ s').symm x)) := by
    simp
  have hw : realPairWeil Φ s s' e₁ e₂ (1, (fockUnitaryEquiv Φ s').symm x) =
      piPairWeil s' s (InfinitePlace E) e₁ 0 (x, 1) := by
    have hx : (fun w ↦ fockUnitaryAt Φ w s' ((fockUnitaryEquiv Φ s').symm x)) = x :=
      funext fun w ↦ by rw [← fockUnitaryEquiv_apply, ContinuousMulEquiv.apply_symm_apply]
    rw [realPairWeil_apply, hx, show (fun w ↦ fockUnitaryAt Φ w s 1) = 1 from
      funext fun _ ↦ map_one _]
    simp [piPairWeil_def, piPairCharacter_apply, Fock.pairCharacter_apply]
  rw [hp, modKernel_mul, W.pairWeilRep_ofInfinite_modDatum h𝔪 ha hb, hw, hQ, ← modKernel_apply]

end Translate

/-- **Transfer of an exchange identity to explicit products of determinants.** Let `ι τ` index
`p × m` matrices at each infinite place `τ`, let `α`, `α′` have weight `γ τ = #l - #ι(τ)` and `β`
weight `0`, and let `Q₀` be the matched polynomial of the standard frame `(1 0)`. For every Fock
vector `v` of `(X, V)` there is `κ` with the following property. If for some `c`, at every
`y ∈ U(X)`, `I_V(v ⊗ (lift Φ₁ · vac))(y) = c ∫ θ^{α′,β′}[Ψ₁, Q₀](x, y) dμ′(x)`, where `I_V` is
the theta integral over `[U(V)]` for the characters `α` on `X` and `β` on `V`, then for every
family `η` and `g`, `κ I_V(v_η ⊗ (lift Φ₁ · vac))(g) = c ∫ θ^{α′,β′}[Ψ₁, P_η](x, g) dμ′(x)`, where
`v_η` is the Fock vector of the stacked product of determinants of `η` and `P_η` its matched
polynomial. -/
theorem exists_mul_thetaIntegral_stackedDetProd_eq
    (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
    (hθ' : IsLatticeInvariant (V'.hom X).rationalVectors θ')
    [MeasurableSpace (adelicUnitaryGroup E (1 : a → ℤˣ))]
    [OpensMeasurableSpace (adelicUnitaryGroup E (1 : a → ℤˣ))]
    [MeasurableMul₂ (adelicUnitaryGroup E (1 : a → ℤˣ))] [Countable V.rationalPoints]
    {μ : Measure (adelicUnitaryGroup E (1 : a → ℤˣ))} [SFinite μ] [μ.IsMulRightInvariant]
    [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E (1 : a → ℤˣ)) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints)
      (adelicUnitaryGroup E (1 : a → ℤˣ))]
    [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]
    (hV : V.HasRapidDecay (1 : adelicUnitaryGroup E (1 : a → ℤˣ) → ℂ))
    [MeasurableSpace (adelicUnitaryGroup E (blockSigns f))]
    [OpensMeasurableSpace (adelicUnitaryGroup E (blockSigns f))]
    (μ' : Measure (adelicUnitaryGroup E (blockSigns f))) [IsFiniteMeasure μ']
    (e : p ⊕ a ≃ m) {ι : InfinitePlace E → Type*} [∀ τ, Fintype (ι τ)] {γ : InfinitePlace E → ℤ}
    (hγ : ∀ τ, γ τ = Fintype.card l - Fintype.card (ι τ))
    (v : FockSpace (blockSign (InfinitePlace E) (pairSigns (1 : a → ℤˣ) (blockSigns j)))) :
    ∃ κ : ℂ, ∀ {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree), 𝔪.support.Nonempty →
      ∀ {α β α' β' : normOneAutomorphicCharacters E} {γ' : InfinitePlace E → ℤ},
      (∀ u : normOneIdeles (maximalRealSubfield E) E,
        IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (α.val u : ℂ) = Φ.normOneWeightCharacter γ u) →
      (∀ u : normOneIdeles (maximalRealSubfield E) E,
        IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (β.val u : ℂ) = Φ.normOneWeightCharacter 0 u) →
      (∀ u : normOneIdeles (maximalRealSubfield E) E,
        IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 →
          (α'.val u : ℂ) = Φ.normOneWeightCharacter γ u) →
      (∀ u : normOneIdeles (maximalRealSubfield E) E,
        IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 →
          (β'.val u : ℂ) = Φ.normOneWeightCharacter γ' u) →
      ∀ (Φ₁ : (a × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
        {Ψ₁ : (n × b → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ},
      (∀ y, Ψ₁ y ≠ 0 →
        ∃ L : Matrix b n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
          L * of (Function.curry y) = 1) → ∀ c : ℂ,
      (∀ y, (W.pairThetaKernel α β h₄ h₇ hθ).thetaIntegral (V.rationalPoints.cutoffMeasure μ)
          (W.modDatum h𝔪 Φ₁ v) y =
        c * ∫ x, W.modKernel α' β' h₄ h₇ θ' h𝔪 Ψ₁
          (matchedPoly j f fun τ (_ : ι τ) ↦ (1 : Matrix m m ℂ).submatrix (e ∘ Sum.inl) id)
          (x, y) ∂μ') →
      ∀ (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (g : adelicUnitaryGroup E (blockSigns j)),
        κ * (W.pairThetaKernel α β h₄ h₇ hθ).thetaIntegral (V.rationalPoints.cutoffMeasure μ)
          (W.modDatum h𝔪 Φ₁ (polyVector _ (MvPolynomial.rename
            (Prod.map id (Prod.map id (j ∘ Sum.inl))) (stackedDetProd e η)))) g =
        c * ∫ x, W.modKernel α' β' h₄ h₇ θ' h𝔪 Ψ₁ (matchedPoly j f η) (x, g) ∂μ' := by
  obtain ⟨κ, hκ⟩ := exists_forall_mul_apply_stackedDetProd_eq_apply_matchedPoly hγ j f e v
  refine ⟨κ, fun {𝔪} h𝔪 h𝔪_ne {α β α' β' γ'} hα hβ hα' hβ' Φ₁ {Ψ₁} hΨ₁ c h_exch η g ↦ ?_⟩
  obtain ⟨L, hL⟩ := W.exists_continuousLinearMap_thetaIntegral_modDatum h₄ h₇ α β hθ h𝔪
    (V.rationalPoints.cutoffMeasure μ) hV Φ₁
  obtain ⟨ℓ', hℓ'⟩ := W.exists_linearMap_eq_integral_modKernel h₄ h₇ α' β' hθ' h𝔪 h𝔪_ne hΨ₁ μ' g
  -- The family of functionals `x ↦ L (g x)`, for `x` in the real points of `U(X)`.
  let r : (InfinitePlace E → unitaryGroup (blockSigns j)) → adelicUnitaryGroup E (blockSigns j) :=
    fun x ↦ ofInfinite E _ ((fockUnitaryEquiv Φ (blockSigns j)).symm x)
  have h_equiv (x : InfinitePlace E → unitaryGroup (blockSigns j))
      (z : (InfinitePlace E → unitaryGroup (1 : a → ℤˣ)) ×
        (InfinitePlace E → unitaryGroup (blockSigns j))) (w) :
      L (g * r x) (piPairWeil 1 (blockSigns j) (InfinitePlace E) γ 0 z w) =
        L (g * r (x * z.2)) w := by
    have hz : piPairWeil 1 (blockSigns j) (InfinitePlace E) γ 0 z =
        realPairWeil Φ (blockSigns j) 1 γ 0 ((fockUnitaryEquiv Φ (blockSigns j)).symm z.2,
          (fockUnitaryEquiv Φ (1 : a → ℤˣ)).symm z.1) := by
      rw [realPairWeil_apply, neg_zero]
      congr 1
      refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_) <;>
        · dsimp only
          rw [← fockUnitaryEquiv_apply, ContinuousMulEquiv.apply_symm_apply]
    have hI := (W.pairThetaKernel α β h₄ h₇ hθ).thetaIntegral_omega (μ := μ)
      (W.modDatum h𝔪 Φ₁ w) (ofInfinite E _ ((fockUnitaryEquiv Φ (blockSigns j)).symm z.2))
      (ofInfinite E _ ((fockUnitaryEquiv Φ (1 : a → ℤˣ)).symm z.1)) (g * r x)
    rw [pairThetaKernel_omega] at hI
    rw [hz, ← hL, ← W.pairWeilRep_ofInfinite_modDatum (h₄ := h₄) (h₇ := h₇) h𝔪 hα hβ, hI,
      hL]
    simp only [r, map_mul, mul_assoc]
  -- If `x` carries the Fock vector of `Q₀` to that of `Q`, the hypothesis at `g x` is the identity.
  have h_match (x : InfinitePlace E → unitaryGroup (blockSigns j))
      (Q : MvPolynomial (InfinitePlace E × n × b) ℂ)
      (hQ : piPairWeil (blockSigns j) (blockSigns f) (InfinitePlace E) γ 0 (x, 1)
        (polyVector _ (matchedPoly j f fun τ (_ : ι τ) ↦
          (1 : Matrix m m ℂ).submatrix (e ∘ Sum.inl) id)) = polyVector _ Q) :
      L (g * r x) v = (c • ℓ') Q := by
    rw [← hL, h_exch, LinearMap.smul_apply, hℓ', smul_eq_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    exact W.modKernel_mul_ofInfinite_eq h₄ h₇ h𝔪 hα' hβ' Ψ₁ x hQ y g
  have h := hκ (fun x ↦ L (g * r x)) (c • ℓ') h_equiv h_match η
  simp only [r, map_one, mul_one, LinearMap.smul_apply, hℓ', smul_eq_mul] at h
  rw [hL, h]

/-- **The exchange identity with stacked determinants, as a class sum.** In the setting of
`exists_mul_thetaIntegral_stackedDetProd_eq`, with the cutoff measure of `ν × vol` on `[U(V)]`
and `Φ₁` fixed by the integral points, `α(det k) Φ₁([k]⁻¹ ·) = Φ₁`, the left side is `κ` times the
class sum over `Γ_{V,f} \ G_f(V) / K₀` of `k ↦ θ^{α,β}[Φ₁, P_η](g, k)`. -/
theorem exists_mul_doubleCosetClassSum_stackedDetProd_eq
    (hθ : IsLatticeInvariant (X.hom V).rationalVectors θ)
    (hθ' : IsLatticeInvariant (V'.hom X).rationalVectors θ')
    (ν : Measure (infiniteAdelicUnitaryGroup E (1 : a → ℤˣ))) [ν.IsHaarMeasure]
    [MeasurableSpace (adelicUnitaryGroup E (blockSigns f))]
    [OpensMeasurableSpace (adelicUnitaryGroup E (blockSigns f))]
    (μ' : Measure (adelicUnitaryGroup E (blockSigns f))) [IsFiniteMeasure μ']
    (e : p ⊕ a ≃ m) {ι : InfinitePlace E → Type*} [∀ τ, Fintype (ι τ)] {γ : InfinitePlace E → ℤ}
    (hγ : ∀ τ, γ τ = Fintype.card l - Fintype.card (ι τ))
    (v : FockSpace (blockSign (InfinitePlace E) (pairSigns (1 : a → ℤˣ) (blockSigns j)))) :
    ∃ κ : ℂ, ∀ {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree), 𝔪.support.Nonempty →
      ∀ {α β α' β' : normOneAutomorphicCharacters E} {γ' : InfinitePlace E → ℤ},
      (∀ u : normOneIdeles (maximalRealSubfield E) E,
        IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (α.val u : ℂ) = Φ.normOneWeightCharacter γ u) →
      (∀ u : normOneIdeles (maximalRealSubfield E) E,
        IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (β.val u : ℂ) = Φ.normOneWeightCharacter 0 u) →
      (∀ u : normOneIdeles (maximalRealSubfield E) E,
        IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 →
          (α'.val u : ℂ) = Φ.normOneWeightCharacter γ u) →
      (∀ u : normOneIdeles (maximalRealSubfield E) E,
        IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 →
          (β'.val u : ℂ) = Φ.normOneWeightCharacter γ' u) →
      ∀ {Φ₁ : (a × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ},
      (∀ (k : finiteAdelicUnitaryGroup E a) (hk : k ∈ integralAdelicUnitaryGroup E a),
        ((α.val (det E 1 (ofFinite E (1 : a → ℤˣ) k)) : ℂ) • fun r ↦ Φ₁
          (((↑(integralAdelicUnitaryReduction E a 𝔪.finitePart ⟨k, hk⟩)⁻¹ :
            Matrix a a (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)) ⊗ₖ
              (1 : Matrix n n _)) *ᵥ r)) = Φ₁) →
      ∀ {Ψ₁ : (n × b → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ},
      (∀ y, Ψ₁ y ≠ 0 →
        ∃ L : Matrix b n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart),
          L * of (Function.curry y) = 1) → ∀ c : ℂ,
      (∀ y, (W.pairThetaKernel α β h₄ h₇ hθ).thetaIntegral
          (V.rationalPoints.cutoffMeasure (prodHaar E 1 ν)) (W.modDatum h𝔪 Φ₁ v) y =
        c * ∫ x, W.modKernel α' β' h₄ h₇ θ' h𝔪 Ψ₁
          (matchedPoly j f fun τ (_ : ι τ) ↦ (1 : Matrix m m ℂ).submatrix (e ∘ Sum.inl) id)
          (x, y) ∂μ') →
      ∀ (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (g : adelicUnitaryGroup E (blockSigns j)),
        κ * doubleCosetClassSum V.finiteRationalPoints (integralAdelicUnitaryGroup E a)
          (fun k ↦ W.modKernel α β h₄ h₇ θ h𝔪 Φ₁ (MvPolynomial.rename
            (Prod.map id (Prod.map id (j ∘ Sum.inl))) (stackedDetProd e η)) (g, ofFinite E 1 k)) =
        c * ∫ x, W.modKernel α' β' h₄ h₇ θ' h𝔪 Ψ₁ (matchedPoly j f η) (x, g) ∂μ' := by
  have : (prodHaar E 1 ν).IsMulRightInvariant :=
    Subgroup.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure V.rationalPoints
  obtain ⟨κ, hκ⟩ := W.exists_mul_thetaIntegral_stackedDetProd_eq h₄ h₇ hθ hθ'
    (μ := prodHaar E 1 ν) (hasRapidDecay_iff_of_definite.2 ⟨1, by simp⟩) μ' e hγ v
  refine ⟨κ * ν.real Set.univ, fun {𝔪} h𝔪 h𝔪_ne {α β α' β' γ'} hα hβ hα' hβ' {Φ₁} hΦ₁ {Ψ₁} hΨ₁ c
    h_exch η g ↦ ?_⟩
  -- The real points of `U(V)` fix the Fock vector of the stacked product.
  have hP (y : infiniteAdelicUnitaryGroup E (1 : a → ℤˣ)) :
      realPairWeil Φ (blockSigns j) 1 γ 0 (1, y) (polyVector _ (MvPolynomial.rename
        (Prod.map id (Prod.map id (j ∘ Sum.inl))) (stackedDetProd e η))) =
      polyVector _ (MvPolynomial.rename
        (Prod.map id (Prod.map id (j ∘ Sum.inl))) (stackedDetProd e η)) := by
    have h := piPairWeil_posBlockHom_polyVector_stackedDetProd j γ 0 e η
      (fun w ↦ fockUnitaryAt Φ w 1 y) 1
    rw [realPairWeil_apply, neg_zero]
    convert h using 2 <;> simp [hγ]
  have h := hκ h𝔪 h𝔪_ne hα hβ hα' hβ' Φ₁ hΨ₁ c h_exch η g
  rw [ThetaKernel.thetaIntegral_def] at h
  simp only [pairThetaKernel_omega, pairThetaKernel_theta, ← pairTheta_apply,
    ← modKernel_apply] at h
  rw [W.integral_cutoffMeasure_modKernel_eq_doubleCosetClassSum h₄ h₇ h𝔪 hθ hα hΦ₁ hP ν g,
    Complex.real_smul, ← mul_assoc] at h
  exact h

end TauCeti.WeilData
