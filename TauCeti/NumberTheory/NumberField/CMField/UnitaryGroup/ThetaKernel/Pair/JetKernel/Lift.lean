/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Petersson
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Edge
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.JetKernel
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Highest.Cyclic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.DefiniteHarmonic

/-!
# Theta lifts of a definite pair as lifts by the jet kernel

Let `S`, `T` be hermitian spaces of ranks `n`, `n'` over a CM field with adelic frames whose signs
are all `+1`, and let `k` be the jet kernel of the pair (`TauCeti.WeilData.jetKernel`) for a family
`μ` of Young diagrams and characters of weights `γ`, `γ'`. An algebraic modular form `φ` of weight
`(μ, γ')` on `S` and a linear form on its coefficients give a function on `U(S)` (adelic points),
and its theta lift is an integral over the compact quotient by the rational points.

If the datum is a Schur coefficient polynomial times a finite datum `f`, the theta kernel is a
matrix coefficient of the weight representation in the real variable. Schur orthogonality then turns
the integral into a class integral over the finite points, and this is the lift of `φ` by `k` and
`f`. For `n < n'` the joint harmonic of the pair is such a polynomial, for the two highest vectors.

## Main results

* `TauCeti.WeilData.lift_pairThetaKernel_prodSchurCoeffPoly_eq_jetKernel_lift`: the theta lift with
  a Schur coefficient polynomial, with its constant.
* `TauCeti.WeilData.exists_lift_pairThetaKernel_jointHarmonic_eq_jetKernel_lift`: the theta lift
  with the joint harmonic, up to a nonzero constant.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93.

## Attribution

Adapted from `New.theta_pairWeil_jointHarmonic_eq` and `New.exists_lift_ofAlgForm_eq_smul` in
`src/Lib/Weil/CompactLift/DefiniteThetaLift.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0), which
descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC). There the spaces are the standard definite spaces, only the joint harmonic is treated and the
constant may be zero. Here the frames and the invariant form `θ` are arbitrary, the formula holds
for every Schur coefficient polynomial and any two ranks, and the constant is not zero.
-/

public section

open Matrix Module NumberField NumberField.IsCMField MeasureTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.DualWeylModule Representation

namespace TauCeti.WeilData

open adelicUnitaryGroup ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : ℕ} [DecidableEq (InfinitePlace E)] (μ : InfinitePlace E → YoungDiagram)
  {a b : normOneAutomorphicCharacters E} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {γ γ' : InfinitePlace E → ℤ}
  [∀ w, DecidableEq (BoundedSSYT n (μ w))] [∀ w, DecidableEq (BoundedSSYT n' (μ w))]
  {S : FramedHermitianSpace E (1 : Fin n → ℤˣ)} {T : FramedHermitianSpace E (1 : Fin n' → ℤˣ)}
  {θ : W.spaceOfData (pairSigns (1 : Fin n' → ℤˣ) (1 : Fin n → ℤˣ)) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
  (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
    IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
  (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
    IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)

/-- **Theta values as coefficients of the jet kernel.** For `g ∈ G(S)`, `h ∈ G(T)` and a finite
datum `f`, `c ^ |μ| · θ(ω_{a,b}(g, h)(v_{P_{A,x}} ⊗ f))` is the pairing of `A` with
`ρ_γ(h_∞⁻¹) k(ω(g_f, h_f) f) ρ_{γ'}(g_∞) x`, where `k` is the jet kernel at the scale `c` and `|μ|`
is the total number of boxes. -/
theorem pow_mul_theta_pairWeilRep_prodSchurCoeffPoly_eq_jetKernel (c : ℂ)
    (A : (∀ w, BoundedSSYT n' (μ w)) → ℂ) (x : WeylCoord (fun _ : InfinitePlace E ↦ n) μ)
    (f : W.finitePart (pairSigns (1 : Fin n' → ℤˣ) (1 : Fin n → ℤˣ)))
    (g : adelicUnitaryGroup E (1 : Fin n → ℤˣ)) (h : adelicUnitaryGroup E (1 : Fin n' → ℤˣ)) :
    c ^ (∑ w, (μ w).card) * θ (W.pairWeilRep 1 1 a b h₄ h₇ (g, h)
        (W.realIntegrated (pairSigns 1 1)
          (Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns 1 1))
            (prodSchurCoeffPoly μ A x.coords)) f)) =
      A ⬝ᵥ (Φ.schurWeightRep n' μ γ (infinitePart E 1 h)⁻¹
        ((W.jetKernel μ a b h₄ h₇ hθ ha hb c).toHom
          ((W.jetKernel μ a b h₄ h₇ hθ ha hb c).ω
            (adelicUnitaryGroup.finitePart E 1 g, adelicUnitaryGroup.finitePart E 1 h) f)
          (Φ.schurWeightRep n μ γ' (infinitePart E 1 g) x))).coords := by
  rw [W.pow_mul_map_pairWeilRep_realIntegrated_polyVector_prodSchurCoeffPoly μ a b h₄ h₇ ha hb]
  simp only [jetKernel_omega, CMType.coords_schurWeightRep_apply, coords_jetKernel_toHom_apply,
    coe_finitePairWeilRep_apply, dotProduct_mulVec]

/-- **Theta integrals as lifts by the jet kernel.** Let `φ` be an algebraic modular form of weight
`(μ, γ')` on `S`, `ℓ` a linear form on its coefficients, `K` a level and `c ≠ 0`. The theta lift of
`g ↦ ℓ(ρ_{γ'}(g_∞)⁻¹ φ(g_f))` with the datum `v_{P_{A,x}} ⊗ f` is
`ℓ(x) / (c ^ |μ| d [K₀ : K])` times the function `h ↦ A ⬝ ρ_γ(h_∞)⁻¹ (k.lift f φ)(h_f)`. Here `k` is
the jet kernel at the scale `c`, its lift is taken at the level `K`, `d` is the dimension of the
coefficients and the real points of `S` have volume one. The diagrams may have more than `n` rows;
then both sides are zero. -/
theorem lift_pairThetaKernel_prodSchurCoeffPoly_eq_jetKernel_lift {c : ℂ} (hc : c ≠ 0)
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} (hK : IsUnitaryLevel K)
    (A : (∀ w, BoundedSSYT n' (μ w)) → ℂ) (x : WeylCoord (fun _ : InfinitePlace E ↦ n) μ)
    (ℓ : WeylCoord (fun _ : InfinitePlace E ↦ n) μ →ₗ[ℂ] ℂ)
    (f : W.finitePart (pairSigns (1 : Fin n' → ℤˣ) (1 : Fin n → ℤˣ)))
    (φ : (coind S.finiteRationalEmbedding
      (S.coefficientRep (Φ.schurWeightRep n μ γ'))).smoothVectors.toSubmodule)
    (h : adelicUnitaryGroup E (1 : Fin n' → ℤˣ)) :
    (W.pairThetaKernel a b h₄ h₇ hθ).lift
        (S.rationalPoints.cutoffMeasure
          (prodHaar E 1 (haarProb (infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)))))
        (W.realIntegrated (pairSigns 1 1)
          (Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns 1 1))
            (prodSchurCoeffPoly μ A x.coords)) f)
        (adelicFunction (Φ.schurWeightRep n μ γ') ℓ φ.val.val) h =
      ℓ x / (c ^ (∑ w, (μ w).card) *
          (finrank ℂ (WeylCoord (fun _ : InfinitePlace E ↦ n) μ) *
            K.relIndex (integralAdelicUnitaryGroup E (Fin n)))) *
        adelicFunction (Φ.schurWeightRep n' μ γ)
          (dotProductEquiv ℂ _ A ∘ₗ (WeylCoord.toCoords _ μ).toLinearMap)
          ((W.jetKernel μ a b h₄ h₇ hθ ha hb c).lift
            (hK.hasFiniteType_range_finiteRationalEmbedding S) f φ).val.val h := by
  by_cases hμ : ∀ w, (μ w).colLen 0 ≤ n
  swap
  · -- Without tableaux the coefficients of `φ` are zero.
    have := BoundedSSYT.isEmpty_pi_of_not_forall_colLen_le hμ
    have : Subsingleton (WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :=
      (WeylCoord.toCoords _ μ).toEquiv.subsingleton
    have hℓ : ℓ = 0 := LinearMap.ext fun y ↦ by rw [Subsingleton.elim y 0, map_zero, map_zero]
    simp [hℓ, FramedHermitianSpace.ThetaKernel.lift_def]
  let k := W.jetKernel μ a b h₄ h₇ hθ ha hb c
  -- The coefficient of `k` at `A` and `h`, as a linear form in the vector of rank `n`.
  let M : WeylCoord (fun _ : InfinitePlace E ↦ n') μ →ₗ[ℂ] ℂ :=
    (dotProductEquiv ℂ _ A ∘ₗ (WeylCoord.toCoords _ μ).toLinearMap) ∘ₗ
      Φ.schurWeightRep n' μ γ (infinitePart E 1 h)⁻¹
  let L (g : finiteAdelicUnitaryGroup E (Fin n)) :
      WeylCoord (fun _ : InfinitePlace E ↦ n) μ →ₗ[ℂ] ℂ :=
    (c ^ (∑ w, (μ w).card))⁻¹ • (M ∘ₗ k.toHom (k.ω (g, adelicUnitaryGroup.finitePart E 1 h) f))
  have hφ : φ.val ∈ S.algebraicModularForms (Φ.schurWeightRep n μ γ') := by
    rw [S.algebraicModularForms_def]
    exact φ.property
  -- The integrand of the lift and its composite with the linear form are invariant and smooth.
  have hopen := k.isOpen_rightTranslationStabilizer_integrand f φ.property
    (adelicUnitaryGroup.finitePart E 1 h)
  have hval (g : adelicUnitaryGroup E (1 : Fin n → ℤˣ)) :
      (W.pairThetaKernel a b h₄ h₇ hθ).θ ((W.pairThetaKernel a b h₄ h₇ hθ).ω (g, h)
        (W.realIntegrated (pairSigns 1 1)
          (Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns 1 1))
            (prodSchurCoeffPoly μ A x.coords)) f)) =
      L (adelicUnitaryGroup.finitePart E 1 g) (Φ.schurWeightRep n μ γ' (infinitePart E 1 g) x) := by
    have := W.pow_mul_theta_pairWeilRep_prodSchurCoeffPoly_eq_jetKernel μ h₄ h₇ hθ ha hb c A x f g h
    rw [← eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hc)] at this
    simpa [L, M, k] using this
  rw [FramedHermitianSpace.ThetaKernel.lift_def,
    S.integral_mul_adelicFunction_representation_eq_classIntegral
      (Φ.schurWeightRep n μ γ')
      (Φ.continuous_schurWeightRep_apply n μ γ') (Φ.isIrreducible_schurWeightRep hμ γ') ℓ x hφ
      ((W.pairThetaKernel a b h₄ h₇ hθ).isAutomorphicFunction_theta_omega _ h) hval
      (Subgroup.isOpen_mono (rightTranslationStabilizer_le_comp _
        ((c ^ (∑ w, (μ w).card))⁻¹ • M)) hopen) hK]
  have hmap := map_classIntegral (hK.hasFiniteType_range_finiteRationalEmbedding S)
    ((c ^ (∑ w, (μ w).card))⁻¹ • M).toAddMonoidHom
    (fun _ hγ g ↦ k.integrand_mul_left f φ.val (adelicUnitaryGroup.finitePart E 1 h) hγ g) hopen
  rw [adelicFunction_apply, CoindKernel.lift_apply]
  rw [← S.finiteRationalPoints_def] at hmap ⊢
  have hL : (fun g ↦ L g (φ.val.val g)) = ⇑((c ^ (∑ w, (μ w).card))⁻¹ • M).toAddMonoidHom ∘
      fun g ↦ k.toHom (k.ω (g, adelicUnitaryGroup.finitePart E 1 h) f) (φ.val.val g) :=
    funext fun g ↦ by simp [L]
  rw [hL, ← hmap]
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply, smul_eq_mul, M,
    LinearMap.comp_apply]
  ring

/-- **The theta lift at the joint harmonic is the lift by the jet kernel.** Let `n < n'`, let the
diagrams `μ w` have at most `n` rows, and let `κ_w p` be the number of columns of height `p` of
`μ w`. Let `l' w` and `l w` be the doubled Harish-Chandra parameters of `(κ_w, e_a w)` in rank `n'`
and of `(κ_w, e_b w + κ_w n)` in rank `n`, and let `c ≠ 0`. For an algebraic modular form `φ` write
`F_φ(g) = ⟨v⁺, ρ(g_∞)⁻¹ φ(g_f)⟩`, with `v⁺` the highest vector. Then there is one `β ≠ 0` such that
the theta lift of `F_φ` with the datum `Φ ⊗ f`, `Φ` the joint harmonic for the signs `+1`, is
`β / [K₀ : K]` times `F` of the lift of `φ` and `f` by the jet kernel at the scale `c`. The factor
`β` serves all characters of weights `e_a`, `e_b`, spaces `S`, `T`, invariant forms `θ`, levels `K`,
finite data `f` and forms `φ` of weight `(μ, e_b)`. -/
theorem exists_lift_pairThetaKernel_jointHarmonic_eq_jetKernel_lift
    {ea eb : InfinitePlace E → ℤ} {l' : InfinitePlace E → Fin n' → ℤ}
    {l : InfinitePlace E → Fin n → ℤ} (hn : n < n') (hμ : ∀ w, (μ w).colLen 0 ≤ n)
    (hl' : ∀ w, IsDoubledHCParameter
      (fun p ↦ Finset.card {j : Fin ((μ w).rowLen 0) | (μ w).colLen j = p}) (ea w) (l' w))
    (hl : ∀ w, IsDoubledHCParameter
      (fun p ↦ Finset.card {j : Fin ((μ w).rowLen 0) | (μ w).colLen j = p})
      (eb w + Finset.card {j : Fin ((μ w).rowLen 0) | (μ w).colLen j = n}) (l w))
    {c : ℂ} (hc : c ≠ 0) :
    ∃ β : ℂ, β ≠ 0 ∧ ∀ {a b : normOneAutomorphicCharacters E}
      {S : FramedHermitianSpace E (1 : Fin n → ℤˣ)} {T : FramedHermitianSpace E (1 : Fin n' → ℤˣ)}
      {θ : W.spaceOfData (pairSigns (1 : Fin n' → ℤˣ) (1 : Fin n → ℤˣ)) →L[ℂ] ℂ}
      (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
      (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
        IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter ea u)
      (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
        IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter eb u)
      {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} (hK : IsUnitaryLevel K)
      (f : W.finitePart (pairSigns (1 : Fin n' → ℤˣ) (1 : Fin n → ℤˣ)))
      (φ : (coind S.finiteRationalEmbedding
        (S.coefficientRep (Φ.schurWeightRep n μ eb))).smoothVectors.toSubmodule)
      (h : adelicUnitaryGroup E (1 : Fin n' → ℤˣ)),
      (W.pairThetaKernel a b h₄ h₇ hθ).lift
          (S.rationalPoints.cutoffMeasure
            (prodHaar E 1 (haarProb (infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)))))
          (W.realIntegrated (pairSigns 1 1)
            (Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns 1 1))
              (jointHarmonic ea eb l l' 1 1)) f)
          (adelicFunction (Φ.schurWeightRep n μ eb)
            (innerSL ℂ (.ofCoords (highestVector ℂ hμ l))).toLinearMap φ.val.val) h =
        β / K.relIndex (integralAdelicUnitaryGroup E (Fin n)) *
          adelicFunction (Φ.schurWeightRep n' μ ea)
            (innerSL ℂ (.ofCoords
              (highestVector ℂ (fun w ↦ (hμ w).trans hn.le) l'))).toLinearMap
            ((W.jetKernel μ a b h₄ h₇ hθ ha hb c).lift
              (hK.hasFiniteType_range_finiteRationalEmbedding S) f φ).val.val h := by
  obtain ⟨β, hβ, hJ⟩ := exists_jointHarmonic_eq_smul_prodSchurCoeffPoly hn hμ hl' hl
  have hd : (finrank ℂ (WeylCoord (fun _ : InfinitePlace E ↦ n) μ) : ℂ) ≠ 0 :=
    (Φ.isIrreducible_schurWeightRep hμ eb).natCast_finrank_ne_zero
  refine ⟨β / (c ^ (∑ w, (μ w).card) * finrank ℂ (WeylCoord (fun _ : InfinitePlace E ↦ n) μ)),
    div_ne_zero hβ (mul_ne_zero (pow_ne_zero _ hc) hd), fun hθ ha hb K hK f φ h ↦ ?_⟩
  -- The highest vector is real of norm one.
  have hv : innerSL ℂ (.ofCoords (highestVector ℂ hμ l) : WeylCoord (fun _ : InfinitePlace E ↦ n) μ)
      (.ofCoords (highestVector ℂ hμ l)) = 1 := by
    rw [innerSL_apply_apply, WeylCoord.inner_eq, WeylCoord.toCoords_apply]
    exact star_highestVector_dotProduct_prodGramMatrix_mulVec_self ℂ hμ fun w ↦ (hl w).injective
  -- The linear form of the highest vector of rank `n'`, in coordinates.
  have hv' : (innerSL ℂ (.ofCoords (highestVector ℂ (fun w ↦ (hμ w).trans hn.le) l') :
      WeylCoord (fun _ : InfinitePlace E ↦ n') μ)).toLinearMap =
      dotProductEquiv ℂ _ (highestVector (N := fun _ ↦ n') ℂ (fun w ↦ (hμ w).trans hn.le) l' ᵥ*
        prodGramMatrix ℂ (fun _ ↦ n') μ) ∘ₗ (WeylCoord.toCoords _ μ).toLinearMap := by
    ext y
    simp [WeylCoord.inner_eq, dotProduct_mulVec]
  have key := W.lift_pairThetaKernel_prodSchurCoeffPoly_eq_jetKernel_lift μ h₄ h₇ hθ ha hb hc hK
    (highestVector (N := fun _ ↦ n') ℂ (fun w ↦ (hμ w).trans hn.le) l' ᵥ*
      prodGramMatrix ℂ (fun _ ↦ n') μ) (.ofCoords (highestVector ℂ hμ l))
    (innerSL ℂ (.ofCoords (highestVector ℂ hμ l))).toLinearMap f φ h
  rw [← hv', ContinuousLinearMap.coe_coe, hv] at key
  rw [hJ, map_smul, map_smul, _root_.smul_apply,
    FramedHermitianSpace.ThetaKernel.lift_smul_datum, key]
  field

end TauCeti.WeilData
