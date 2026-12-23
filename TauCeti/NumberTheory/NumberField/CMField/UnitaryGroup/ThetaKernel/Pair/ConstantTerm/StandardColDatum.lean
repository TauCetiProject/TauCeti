/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.HomLocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ConstantTerm.FullRank

/-!
# The constant term of the theta integral of a standard column datum

Let `E` be a CM field with Weil data, `D` a base-adapted splitting of a hermitian space `V` with an
adelic frame over `V₀` along `p`, and `T` a hermitian space with an adelic frame. Let `π` read a
set of places `A` disjoint from its conjugate, `χ` a multiplicative character of `O` and `r` an
integral `n′ × n₀` matrix. The local datum `f = v ⊗ (Ψ ∘ π)·vac` of `Hom(V, T)` with
`Ψ(M) = χ⁻¹(det (r Iᵀ Mᵀ))` on integral `M`, for the block `I` of the adapted frame, has the
matrix slices `c · (v[a] ⊗ (Ψ₀ ∘ π)·vac₀)` or `0`, with `Ψ₀(w) = χ⁻¹(det (r wᵀ))`
(`TauCeti.IsotropicSplitting.IsBaseAdapted.apply_localDatum_homSource_standardColDatum`). Since
`Ψ₀` lives on matrices of full rank, only the rational matrix `ξ = 0` contributes to the constant
term of its theta integral along `D`
(`TauCeti.IsotropicSplitting.radicalThetaTerm_eq_zero_of_homSlice_eq_smul`), and the constant term
is a theta integral of `(V₀, T)`.

## Main results

* `IsBaseAdapted.quotientMean_centerCoeff_zero_thetaIntegral_localDatum_eq_mul_thetaIntegral`, in
  `TauCeti.IsotropicSplitting`: the constant term along `D`, at the Levi element `m(1, g₀)`, of
  the theta integral of `f` for the characters `(a υ₁^{|p|}, b)` is `c` times the theta integral
  of `(V₀, T)` for `(a, b)` at `g₀` of the local datum `v₀ ⊗ (Ψ₀ ∘ π)·vac₀`, where
  `ev(vac) = c vac₀` for the zero term `ev` and `v₀` is the value of `v` at `0` in the real mixed
  model of the induced splitting.

## Attribution

Adapted from `New.Exchange.integral_thetaSmall_lineRadical_eq_mul_thetaSmall` in
`src/New/Determinant/Exchange/RemovingPlanes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the
splitting is along one hyperbolic plane, the forms are the canonical theta functionals and the
datum is read at the ramified places of a split tame character; here the splitting has any rank,
`θ` is any lattice invariant form, `θ₀` any theta functional, and `π` reads any set of places
disjoint from its conjugate.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n₀ n' p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n']
  [DecidableEq n'] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} (T : FramedHermitianSpace E s')
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
  {F : Type*} [CommRing F] [Nontrivial F] [TopologicalSpace F] {O : Subring F}
  {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F} [DecidableEq (InfinitePlace E)]

include hθ hθ₀ in
open scoped Classical in
/-- **The constant term of the theta integral of a standard column datum.** Let `D` be a
base-adapted splitting of `V` over `V₀` along `p`, and `T` a hermitian space with an adelic
frame. Let `π` read `A`, with `A` disjoint from its conjugate, `χ` a multiplicative character of
`O`, `r` an integral `n′ × n₀` matrix and `P` the integral matrix `Iᵀ` for the block `I` of the
adapted frame, and let `Ψ(M) = χ⁻¹(det (r P Mᵀ))` and `Ψ₀(w) = χ⁻¹(det (r wᵀ))` on integral
matrices, both `0` elsewhere. Suppose the zero term `ev` of `Hom(V, T)` along `D` is nonzero, with
`ev(vac) = c vac₀`, and the local datum `f = v ⊗ (Ψ ∘ π)·vac` is target-bounded. Then the
constant term along `D`, at the Levi element `m(1, g₀)`, of the theta integral of `f` for the
characters `(a υ₁^{|p|}, b)` is `c` times the theta integral of `(V₀, T)` for `(a, b)` and `θ₀` at
`g₀` of the local datum `v₀ ⊗ (Ψ₀ ∘ π)·vac₀`, where `v₀` is the value of `v` at `0` in the real
mixed model of the induced splitting. -/
theorem IsBaseAdapted.quotientMean_centerCoeff_zero_thetaIntegral_localDatum_eq_mul_thetaIntegral
    (hD : IsBaseAdapted V V₀ D) (hT0 : (D.homSource T).slice W μ θ θ₀ 0 ≠ 0)
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
    {c : ℂ} (hcD : (D.homSource T).slice W μ θ θ₀ 0 (W.dataVacuum (pairSigns s' s)) =
      c • W.dataVacuum _)
    (χ : MulChar O ℂ) (r : Matrix n' n₀ O) {P : Matrix n₀ n O}
    (hP : P.map Subtype.val = (adaptedFrame hD h).Iᵀ)
    (Ψ : LocallyConstant.compactlySupported ℂ (n' × n → F) ℂ)
    (Ψ₀ : LocallyConstant.compactlySupported ℂ (n' × n₀ → F) ℂ)
    (hΨ : ∀ M : Matrix n' n F, Ψ.val (fun q ↦ M q.1 q.2) = O.standardColDatum χ (r * P) Mᵀ)
    (hΨ₀ : ∀ w : Matrix n' n₀ F, Ψ₀.val (fun q ↦ w q.1 q.2) = O.standardColDatum χ r wᵀ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
    [MeasurableSpace (adelicUnitaryGroup E s')] [OpensMeasurableSpace (adelicUnitaryGroup E s')]
    (ν : Measure (adelicUnitaryGroup E s')) [IsFiniteMeasure ν]
    (hf : (W.pairThetaKernel (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇
      hθ).IsTargetBounded (W.localDatum _ hc h Ψ v))
    (g₀ : adelicUnitaryGroup E s₀) :
    (principalMatrixProdSubgroup E n₀ p).quotientMean (fun x ↦
        D.centerCoeff 0 ((W.pairThetaKernel (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p)
            b h₄ h₇ hθ).thetaIntegral ν (W.localDatum _ hc h Ψ v))
          (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
            (((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * x.1,
              ((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * x.2) 0 * D.adelicLevi (1, g₀))) =
      c * (W.pairThetaKernel a b h₄ h₇ hθ₀.isLatticeInvariant).thetaIntegral ν
        (W.localDatum _ hc h Ψ₀ (((isAdapted_homSource D T hD).mixedModel W h₄ h₇
          ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) hT0).slice 0 v)) g₀ := by
  set f := W.localDatum _ hc h Ψ v
  set v₀ := ((isAdapted_homSource D T hD).mixedModel W h₄ h₇
    ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) hT0).slice
  -- The matrix slices of `f` are multiples of local data of the standard column datum of `r`.
  have h_slice (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
      D.homSlice T W μ θ θ₀ X f =
        (if ∀ q, (W.coordEquiv.symm (adelicUncurry E n' p X)).2 q ∈ integralAdeles (𝓞 E) E
          then c else 0) •
          W.localDatum _ hc h Ψ₀ (v₀ (W.coordEquiv.symm (adelicUncurry E n' p X)).1 v) := by
    have := hD.apply_localDatum_homSource_standardColDatum W h₄ h₇
      ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) hT0 hc h hcD χ r hP Ψ Ψ₀ hΨ hΨ₀
      (W.coordEquiv.symm (adelicUncurry E n' p X)).1
      (W.coordEquiv.symm (adelicUncurry E n' p X)).2 v
    rw [Prod.mk.eta, ContinuousAddEquiv.apply_symm_apply] at this
    rwa [homSlice_eq_slice_adelicMulVec]
  -- The Levi element `m(1, g₀)` acts on the matrix slices through `ω(g₀, k)`.
  have h_levi (k : adelicUnitaryGroup E s')
      (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
      D.homSlice T W μ θ θ₀ X (W.pairWeilRep s s'
          (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇
          (D.adelicLevi (1, g₀), k) f) =
        W.pairWeilRep s₀ s' a b h₄ h₇ (g₀, k) (D.homSlice T W μ θ θ₀
          ((((k : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
              X.1,
            (((k : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
              X.2) f) := by
    simpa using D.homSlice_pairWeilRep_adelicLevi T W μ hθ h₄ h₇ hθ₀ a b 1 g₀ k X f
  -- The standard column datum of `r` lives on matrices of full rank.
  have h_rank (w : n' × n₀ → F) (hw : Ψ₀.val w ≠ 0) :
      ∃ L : Matrix n' n₀ F, L * (of (Function.curry w))ᵀ = 1 := by
    have hw' := hΨ₀ (of (Function.curry w))
    simp only [of_apply, Function.curry_apply, Prod.mk.eta] at hw'
    obtain ⟨y₀, t, hy, ht⟩ :=
      O.exists_leftInverse_of_standardColDatum_ne_zero χ r (by rwa [← hw'])
    refine ⟨t.map Subtype.val, ?_⟩
    rw [← hy]
    simpa [ht] using (Matrix.map_mul (f := O.subtype) (L := t) (M := y₀)).symm
  rw [D.quotientMean_centerCoeff_zero_thetaIntegral_eq_integral_tsum_radicalThetaTerm T W μ _ b h₄
    h₇ hθ hθ₀ ν hf, ThetaKernel.thetaIntegral_def, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  dsimp only
  rw [tsum_eq_single 0 fun ξ hξ ↦ ?_]
  · rw [D.radicalThetaTerm_zero T W μ _ b h₄ h₇ hθ hθ₀, ← homSlice_zero, h_levi, h_slice]
    simp [pairThetaKernel_theta, pairThetaKernel_omega]
  · exact D.radicalThetaTerm_eq_zero_of_homSlice_eq_smul W T μ _ b h₄ h₇ hθ hθ₀ a b hc h hξ
      ((h_levi k _).trans ((congrArg _ (h_slice _)).trans (map_smul _ _ _))) h_rank

end IsotropicSplitting

end TauCeti
