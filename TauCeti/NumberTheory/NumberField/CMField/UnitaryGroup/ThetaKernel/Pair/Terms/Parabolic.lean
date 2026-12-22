/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.HomLocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Terms
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Unipotent

/-!
# Terms of the theta kernel on the parabolic subgroup of a splitting

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, and `T` a
second framed hermitian space. The elements `n(c, z) m(m, g₀)` form the parabolic subgroup of
`G(s)` stabilizing the isotropic space of `D`. This file computes the term `θ_ξ(f; g, h)` of the
theta kernel of `(V, T)` at a rational matrix `ξ` for `g = n(c, z) m(m, g₀)`: with `X = x_T⁻¹ ξ`,
it is the product of `ψ(½ tr(z ξ* J_T ξ))`, a character and a power of the absolute value of
`det m`, and the value of `θ₀` at `ϱ(X c* ε₀) ω(g₀, h) f[h⁻¹ X m]`. So the dependence on `f` is
only through its matrix slice at `h⁻¹ X m`.

For a local datum `v ⊗ (Ψ ∘ π)·vac` with `Ψ` standard in the adapted frame of `D`, that slice is
a multiple of the local datum of a value of `v` in the real mixed model and of a slice of `Ψ`, or
zero if the finite part of `h⁻¹ X m` is not integral.

## Main results

* `TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_mul`: the term at `n(c, z) g`.
* `TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_mul_adelicLevi`: the term at
  `n(c, z) m(m, g₀)`.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.homSlice_localDatum`: the matrix slices of a local
  datum standard in the adapted frame.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.thetaTerm_localDatum`: its terms at
  `n(c, z) m(m, g₀)`.

## Attribution

Ported from `New.Exchange.thetaTerm_localDatum_of_eq_stdDatum` in
`src/New/Determinant/Exchange/LargeTriple.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). There the formula is stated for local data of
the form `ε 1_O(y) χ⁻¹(det (y (K | I) N))`; here the first two results hold for every datum, and
the last two for any function of `y (K | I)`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

/-! ### The terms of a general datum -/

include hθ hθ₀ in
/-- **The term of the kernel at a unipotent translate.** For adelic matrices `c`, `z`, with
`X = x_T⁻¹ ξ`,
`θ_ξ(f; n(c, z) g, h) = ψ(½ tr(z ξ* J_T ξ)) θ₀(ϱ(X c* ε₀) (ω_{a,b}(g, h) f)[X])`, where `ε₀` is
`diag(s₀)` at the infinite places and `1` at the finite places. Here `θ` is invariant under the
rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a finite
right-invariant measure on its core quotient, and `μ` is right-invariant. -/
theorem thetaTerm_adelicUnipotent_mul
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (f : W.spaceOfData (pairSigns s' s))
    (g : adelicUnitaryGroup E s) (ξ : Matrix n' p E) (h : adelicUnitaryGroup E s') :
    D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c z * g) ξ h =
      (adeleAddChar E (⅟2 * (z.1 * (ξᴴ * T.gram * ξ).map (algebraMap E _)).trace,
        ⅟2 * (z.2 * (ξᴴ * T.gram * ξ).map (algebraMap E _)).trace) : ℂ) *
      θ₀ (W.dataHeisenbergRep (pairSigns s' s₀) (adelicUncurry E n' n₀
          ((((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) * c.1ᴴ *
              diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)),
            (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) * c.2ᴴ))
        (D.homSlice T W μ θ θ₀
          (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
            ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _))
          (W.pairWeilRep s s' a b h₄ h₇ (g, h) f))) := by
  have h_split (u : adelicUnitaryGroup E s) : W.pairWeilRep s s' a b h₄ h₇ (u * g, h) f =
      W.pairWeilRep s s' a b h₄ h₇ (u, 1) (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
    rw [show (u * g, h) = (u, 1) * (g, h) by simp, map_mul, mul_apply_eq_comp]
  -- The Gram matrix of the frame coordinates of `ξ` is the image of `ξ* J_T ξ`.
  have hG := congrArg (Matrix.prodEquiv _ _ _ _) (T.pairing_rationalFrameCoords ξ ξ)
  rw [Equiv.apply_symm_apply, prodEquiv_map_algebraMap] at hG
  simp only [rationalFrameCoords_fst, rationalFrameCoords_snd, Prod.mk.injEq,
    ← coe_units_inv] at hG
  rw [thetaTerm_def, h_split, D.homSlice_pairWeilRep_adelicUnipotent T W μ hθ hθ₀ h₄ h₇ a b,
    map_smul, smul_eq_mul, hG.1, hG.2, adeleAddChar_apply, Circle.coe_mul]

include hθ hθ₀ in
/-- **The terms of the kernel on the parabolic subgroup.** For adelic matrices `c`, `z`,
`m ∈ GL_p(𝔸)` and `g₀ ∈ G(s₀)`, with `X = x_T⁻¹ ξ` and `d` the idele `det m`, the term
`θ_ξ(f; n(c, z) m(m, g₀), h)` for the characters `a υ_1^{|p|}`, `b` is
`ψ(½ tr(z ξ* J_T ξ)) b_{|n′|}(d)⁻¹ |d|^{|n′|/2} θ₀(ϱ(X c* ε₀) ω_{a,b}(g₀, h) f[h⁻¹ X m])`. Here
`υ_1` is the restriction of the splitting character `υ` to the norm-one ideles,
`b_{|n′|} = b(· / conj ·) υ^{−|n′|}`, and the hypotheses on `θ`, `θ₀` and `μ` are those of
`TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_mul`. -/
theorem thetaTerm_adelicUnipotent_mul_adelicLevi
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀)
    (f : W.spaceOfData (pairSigns s' s)) (ξ : Matrix n' p E) (h : adelicUnitaryGroup E s') :
    D.thetaTerm T W μ θ θ₀ (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇ f
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c z * D.adelicLevi (m, g₀))
          ξ h =
      (adeleAddChar E (⅟2 * (z.1 * (ξᴴ * T.gram * ξ).map (algebraMap E _)).trace,
        ⅟2 * (z.2 * (ξᴴ * T.gram * ξ).map (algebraMap E _)).trace) : ℂ) *
      ((((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card n')
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
            IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : ℂ)⁻¹ *
        (√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : NNReal) : ℝ) : ℂ) ^
            Fintype.card n') *
      θ₀ (W.dataHeisenbergRep (pairSigns s' s₀) (adelicUncurry E n' n₀
          ((((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) * c.1ᴴ *
              diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)),
            (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) * c.2ᴴ))
        (W.pairWeilRep s₀ s' a b h₄ h₇ (g₀, h) (D.homSlice T W μ θ θ₀
          ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
              (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) *
                (m.1 : Matrix p p _),
            (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
              (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) *
                (m.2 : Matrix p p _)) f)))) := by
  rw [D.thetaTerm_adelicUnipotent_mul T W μ _ b h₄ h₇ hθ hθ₀,
    D.homSlice_pairWeilRep_adelicLevi T W μ hθ h₄ h₇ hθ₀, map_smul, map_smul, smul_eq_mul]

/-! ### The terms of a local datum standard in the adapted frame -/

section LocalDatum

variable {D T} [DecidableEq (InfinitePlace E)] {F : Type*} [Ring F] [TopologicalSpace F]
  {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F} (hD : IsBaseAdapted V V₀ D)
  (hT0 : (D.homSource T).slice W μ θ θ₀ 0 ≠ 0)
  (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (hπ : ReadsAt O A π)
  {κ : ℂ} (hκ : (D.homSource T).slice W μ θ θ₀ 0 (W.dataVacuum (pairSigns s' s)) =
    κ • W.dataVacuum _)
  (Ψ : LocallyConstant.compactlySupported ℂ (n' × n → F) ℂ)
  (Ψ₀ : LocallyConstant.compactlySupported ℂ (n' × n₀ → F) ℂ)
  (G : Matrix n' (p ⊕ n₀) F → ℂ)

include hκ in
open scoped Classical in
/-- **The matrix slices of a local datum standard in the adapted frame.** Let `D` be base-adapted
and let the slice of the induced splitting at `0` be nonzero and map the vacuum to `κ` times the
vacuum. Let `π` read the components at `A`, disjoint from its conjugate, let `x` be the real and `y`
the finite coordinates of the adelic matrix `X`, and suppose that `Ψ` agrees with the standard datum
of `G` for the adapted frame on the matrices `M` with `M K = π(y)`, and that `Ψ₀(w) = G(π(y) | w)`
for integral `w` and `Ψ₀(w) = 0` for other `w`. Then `(v ⊗ (Ψ ∘ π)·vac)[X]` is
`κ v[x] ⊗ (Ψ₀ ∘ π)·vac` if `y` is integral, and `0` otherwise, where `v[x]` is the value of `v` at
`x` in the real mixed model of the induced splitting. -/
theorem IsBaseAdapted.homSlice_localDatum
    {X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]}
    {x : InfinitePlace E × (n' × p) → ℂ} {y : n' × p → 𝔸ᶠ[E]}
    (hX : adelicUncurry E n' p X = W.coordEquiv (x, y))
    (h_std : ∀ M : Matrix n' n F, M * (adaptedFrame hD hπ).K = of (fun i c ↦ π (y (i, c))) →
      Ψ.val (fun q ↦ M q.1 q.2) = (adaptedFrame hD hπ).stdDatum G M)
    (hΨ₀ : ∀ w, Ψ₀.val w = if ∀ q, w q ∈ O then
      G (fromCols (of fun i c ↦ π (y (i, c))) (of fun i d ↦ w (i, d))) else 0)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    D.homSlice T W μ θ θ₀ X (W.localDatum _ hc hπ Ψ v) =
      (if ∀ q, y q ∈ integralAdeles (𝓞 E) E then κ else 0) •
        W.localDatum _ hc hπ Ψ₀ (((isAdapted_homSource D T hD).mixedModel W h₄ h₇
          ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) hT0).slice x v) := by
  rw [homSlice_eq_slice_adelicMulVec, hX]
  exact hD.apply_localDatum_homSource W h₄ h₇ ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀)
    hT0 hc hπ hκ Ψ Ψ₀ G x y h_std hΨ₀ v

include hκ in
open scoped Classical in
/-- **The terms of a local datum standard in the adapted frame, on the parabolic subgroup.** Let
`x` be the real and `y` the finite coordinates of `h⁻¹ X m`, where `X = x_T⁻¹ ξ`. Under the
hypotheses of `TauCeti.IsotropicSplitting.IsBaseAdapted.homSlice_localDatum`, the term
`θ_ξ(v ⊗ (Ψ ∘ π)·vac; n(c, z) m(m, g₀), h)` for the characters `a υ_1^{|p|}`, `b` is the product of
`ψ(½ tr(z ξ* J_T ξ))`, of `b_{|n′|}(d)⁻¹ |d|^{|n′|/2}` for `d = det m`, of `κ` if `y` is integral
and `0` otherwise, and of `θ₀(ϱ(X c* ε₀) ω_{a,b}(g₀, h) (v[x] ⊗ (Ψ₀ ∘ π)·vac))`. -/
theorem IsBaseAdapted.thetaTerm_localDatum
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀)
    (ξ : Matrix n' p E) (h : adelicUnitaryGroup E s')
    {x : InfinitePlace E × (n' × p) → ℂ} {y : n' × p → 𝔸ᶠ[E]}
    (hX : adelicUncurry E n' p
      ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
          (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) *
            (m.1 : Matrix p p _),
        (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
          (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) *
            (m.2 : Matrix p p _)) = W.coordEquiv (x, y))
    (h_std : ∀ M : Matrix n' n F, M * (adaptedFrame hD hπ).K = of (fun i c ↦ π (y (i, c))) →
      Ψ.val (fun q ↦ M q.1 q.2) = (adaptedFrame hD hπ).stdDatum G M)
    (hΨ₀ : ∀ w, Ψ₀.val w = if ∀ q, w q ∈ O then
      G (fromCols (of fun i c ↦ π (y (i, c))) (of fun i d ↦ w (i, d))) else 0)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    D.thetaTerm T W μ θ θ₀ (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇
        (W.localDatum _ hc hπ Ψ v)
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c z * D.adelicLevi (m, g₀))
          ξ h =
      (adeleAddChar E (⅟2 * (z.1 * (ξᴴ * T.gram * ξ).map (algebraMap E _)).trace,
        ⅟2 * (z.2 * (ξᴴ * T.gram * ξ).map (algebraMap E _)).trace) : ℂ) *
      ((((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card n')
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
            IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : ℂ)⁻¹ *
        (√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : NNReal) : ℝ) : ℂ) ^
            Fintype.card n') *
      ((if ∀ q, y q ∈ integralAdeles (𝓞 E) E then κ else 0) *
      θ₀ (W.dataHeisenbergRep (pairSigns s' s₀) (adelicUncurry E n' n₀
          ((((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) * c.1ᴴ *
              diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)),
            (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) * c.2ᴴ))
        (W.pairWeilRep s₀ s' a b h₄ h₇ (g₀, h) (W.localDatum _ hc hπ Ψ₀
          (((isAdapted_homSource D T hD).mixedModel W h₄ h₇
            ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀) hT0).slice x v)))))) := by
  rw [D.thetaTerm_adelicUnipotent_mul_adelicLevi T W μ a b h₄ h₇ hθ hθ₀,
    hD.homSlice_localDatum W μ h₄ h₇ hθ hθ₀ hT0 hc hπ hκ Ψ Ψ₀ G hX h_std hΨ₀ v, map_smul,
    map_smul, map_smul, smul_eq_mul]

end LocalDatum

end IsotropicSplitting

end TauCeti
