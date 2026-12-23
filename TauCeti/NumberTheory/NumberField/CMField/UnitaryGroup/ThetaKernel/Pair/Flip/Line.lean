/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Flip.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Scalar
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.UnitaryGenerator

/-!
# Kernels modulo an ideal under the flip of a line

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, with Weil
data `(j, α, υ)`, `ν` a unit of `Ô` with `conj ν · ν = -1`, and `L_r` the line of sign `r`
attached to `ν` (`TauCeti.FramedHermitianSpace.signed`). The flip of the pair `(L_r, S)` for the
unit `c = conj ν` (if `r = 1`) or `c = -ν` (if `r = -1`) (`TauCeti.WeilData.lineFlipUnit`) has the
line `L_{-r}`, moved by the scalar `conj α / α` (`TauCeti.WeilData.lineFlipMove`), as flipped space
(`TauCeti.WeilData.op_lineFlipMove_smul_signed`). The scalar does not depend on `r`.

For a conjugation-free modulus `𝔪`, a generator `t` of `𝔪` (`Modulus.generator`) gives the unitary
generator `z = t / conj t` (`Modulus.unitaryGenerator`), equal to `t` above the support of `𝔪`.
With the flip scalar `f = (conj α / α) z⁻¹` of rank one (`TauCeti.WeilData.lineFlipScalar`), the
kernels modulo `𝔪` of `(L_r, S)` at `(k, h)` and of `(S, L_{-r})` at `(h, k f)` are related by a
discrete Fourier transform, for any characters `b` and `a′`
(`TauCeti.WeilData.exists_modKernel_line_eq_mul_modKernel_line`).

## Main results

* `TauCeti.WeilData.exists_modKernel_line_eq_mul_modKernel_line`:
  `θ^𝔪_{1,b}[Ψ, P](k, h) = C θ′^𝔪_{a′,υ₁}[Ψ̂, P′](h, k f)` with `|C|² · #(R_𝔪^n) = 1`.

## Attribution

Adapted from `New.exists_modKernel_flip_line`, `New.Modulus.flipScalar` and `New.Weil.normNegOne`
in `src/Lib/Weil/DualPair/Flip.lean` and `src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.IsCMField Matrix Matrix.GeneralLinearGroup TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter MeasureTheory
open MulOpposite (op)
open scoped NumberField.AdeleRing ComplexConjugate nonZeroDivisors

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

variable {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)

section Line

variable {ν : (integralAdeles (𝓞 E) E)ˣ} (hν : star ν * ν = -1)

/-- The unit `c` used to flip the line of sign `r`: `conj ν` if `r = 1` and `-ν` if `r = -1`, so
that the line of sign `-r`, moved by the scalar `conj α / α`, is the flipped line. -/
def lineFlipUnit (ν : (integralAdeles (𝓞 E) E)ˣ) (r : Unit → ℤˣ) : (integralAdeles (𝓞 E) E)ˣ :=
  if r () = 1 then star ν else -ν

/-- The unit flipping the line of sign `r = 1` is `conj ν`. -/
theorem lineFlipUnit_of_eq_one (ν : (integralAdeles (𝓞 E) E)ˣ) {r : Unit → ℤˣ} (h : r () = 1) :
    lineFlipUnit ν r = star ν := by
  rw [lineFlipUnit, ite_eq_left h]

/-- The unit flipping the line of sign `r = -1` is `-ν`. -/
theorem lineFlipUnit_of_eq_neg_one (ν : (integralAdeles (𝓞 E) E)ˣ) {r : Unit → ℤˣ}
    (h : r () = -1) : lineFlipUnit ν r = -ν := by
  rw [lineFlipUnit, ite_eq_right (by rw [h]; decide)]

include hν in
/-- `conj c · c = -1` for the unit `c` flipping a line. -/
theorem star_lineFlipUnit_mul_self (r : Unit → ℤˣ) :
    star (lineFlipUnit ν r) * lineFlipUnit ν r = -1 := by
  rcases Int.units_eq_one_or (r ()) with h | h
  · rw [lineFlipUnit_of_eq_one ν h, star_star, mul_comm, hν]
  · rw [lineFlipUnit_of_eq_neg_one ν h]
    refine Units.ext ?_
    have h := congrArg Units.val hν
    simp only [Units.val_mul, Units.coe_star, Units.val_neg, Units.val_one, star_neg, neg_mul,
      mul_neg, neg_neg] at h ⊢
    exact h

/-- The scalar `conj α / α` moving the line of sign `-r` to the flipped space of the line of sign
`r`. -/
def lineFlipMove : finiteAdelicUnitaryGroup E Unit :=
  haveI : IsStarNormal (star W.α) := ⟨Commute.all _ _⟩
  finiteAdelicUnitaryGroup.scalar E Unit
    (unitarySubgroupUnitsEquiv ⟨star W.α * W.α⁻¹, by
      have h := Unitary.mul_star_inv_mem (star W.α)
      rwa [star_star] at h⟩)

/-- The scalar matrix of the move of a line is `conj α / α`. -/
@[simp]
theorem coe_lineFlipMove :
    (W.lineFlipMove : GL Unit 𝔸ᶠ[E]) = GeneralLinearGroup.scalar Unit (star W.α * W.α⁻¹) := by
  rw [lineFlipMove, finiteAdelicUnitaryGroup.coe_scalar]
  -- the unitary `conj α / α`, viewed as a unit, is the unit `conj α / α`
  exact congrArg _ (Units.ext (rfl))

include hν in
/-- **The flipped line, moved.** For `c = lineFlipUnit ν r`, the line of sign `-r` moved by the
scalar `conj α / α` is the flipped space of the line of sign `r`. -/
theorem op_lineFlipMove_smul_signed (r : Unit → ℤˣ) :
    op (adelicUnitaryGroup.ofFinite E (-r) W.lineFlipMove) •
        FramedHermitianSpace.signed E ((ν : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E])
          (coe_star_mul_self_eq_neg_one hν) (-r) =
      W.pairFlipSpace (star_lineFlipUnit_mul_self hν r)
        (FramedHermitianSpace.signed E ((ν : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E])
          (coe_star_mul_self_eq_neg_one hν) r) := by
  refine FramedHermitianSpace.ext ?_ (Prod.ext ?_ (Units.ext ?_))
  · rw [FramedHermitianSpace.gram_smul, FramedHermitianSpace.gram_signed, gram_pairFlipSpace,
      FramedHermitianSpace.gram_signed, diagonal_neg]
    congr 1
    funext i
    rw [Pi.neg_apply, Units.val_neg, Int.cast_neg]
  · rw [FramedHermitianSpace.frame_smul_ofFinite_fst, FramedHermitianSpace.frame_fst_signed,
      frame_fst_pairFlipSpace, FramedHermitianSpace.frame_fst_signed]
  · rw [FramedHermitianSpace.frame_smul_ofFinite_snd, Units.val_mul,
      FramedHermitianSpace.val_frame_snd_signed, coe_lineFlipMove, GeneralLinearGroup.coe_scalar,
      scalar_apply, val_frame_snd_pairFlipSpace, FramedHermitianSpace.val_frame_snd_signed,
      diagonal_mul_diagonal, ← diagonal_smul]
    congr 1
    funext i
    have hν' := coe_star_mul_self_eq_neg_one hν
    rw [Pi.smul_apply, smul_eq_mul, pairFlipScalar_def, Pi.neg_apply]
    rcases Int.units_eq_one_or (r ()) with h | h
    · rw [Subsingleton.elim i (), h, ite_eq_right (by decide : ¬(-1 : ℤˣ) = 1), ite_eq_left rfl,
        lineFlipUnit_of_eq_one ν h]
      simp only [Units.val_mul, Units.coe_star, star_mul', star_star, coe_star_integralAdeles]
      ring
    · rw [Subsingleton.elim i (), h, neg_neg, ite_eq_left rfl,
        ite_eq_right (by decide : ¬(-1 : ℤˣ) = 1), lineFlipUnit_of_eq_neg_one ν h]
      simp only [Units.val_mul, Units.coe_star, Units.val_neg, star_mul', star_star, star_neg,
        NegMemClass.coe_neg]
      linear_combination (star (W.α : 𝔸ᶠ[E]) * ((W.α⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E])) * hν'

/-- The **flip scalar of a line** modulo `𝔪`: `conj α / α` times the inverse of the unitary
generator `t / conj t` of `𝔪`, a scalar of `G_f` of rank one. -/
def lineFlipScalar (𝔪 : Modulus E) : finiteAdelicUnitaryGroup E Unit :=
  W.lineFlipMove * (finiteAdelicUnitaryGroup.scalar E Unit 𝔪.unitaryGenerator)⁻¹

/-- The flip scalar of a line modulo `𝔪` is the move `conj α / α` times the inverse of the scalar
of the unitary generator of `𝔪`. -/
theorem lineFlipScalar_def (𝔪 : Modulus E) :
    W.lineFlipScalar 𝔪 =
      W.lineFlipMove * (finiteAdelicUnitaryGroup.scalar E Unit 𝔪.unitaryGenerator)⁻¹ :=
  (rfl)

/-- The flip scalar of a line modulo `𝔪` is the scalar `(conj α / α) z⁻¹`, for the unitary
generator `z` of `𝔪`. -/
theorem coe_lineFlipScalar (𝔪 : Modulus E) :
    (W.lineFlipScalar 𝔪 : GL Unit 𝔸ᶠ[E]) = GeneralLinearGroup.scalar Unit
      (star W.α * W.α⁻¹ * (Unitary.toUnits 𝔪.unitaryGenerator)⁻¹) := by
  rw [lineFlipScalar_def, Subgroup.coe_mul, InvMemClass.coe_inv, coe_lineFlipMove,
    finiteAdelicUnitaryGroup.coe_scalar, ← map_inv, ← map_mul]

/-- The move `conj α / α` commutes with `G_f` of rank one. -/
theorem lineFlipMove_mul_comm (k : finiteAdelicUnitaryGroup E Unit) :
    W.lineFlipMove * k = k * W.lineFlipMove :=
  (finiteAdelicUnitaryGroup.commute_scalar _ k).eq

variable {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} [DecidableEq (InfinitePlace E)]
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

omit [DecidableEq (InfinitePlace E)] in
/-- On the line of sign `-r`, the move `conj α / α` times `k z⁻¹` moved from the line of sign `r`
is `k` times the flip scalar of the line, where `z = t / conj t` is the unitary generator of
`𝔪`. -/
theorem ofFinite_lineFlipMove_mul_negEquiv (r : Unit → ℤˣ) (𝔪 : Modulus E)
    (k : finiteAdelicUnitaryGroup E Unit) :
    adelicUnitaryGroup.ofFinite E (-r) W.lineFlipMove * adelicUnitaryGroup.negEquiv E r
        (adelicUnitaryGroup.ofFinite E r k * (adelicUnitaryGroup.ofFinite E r
          (finiteAdelicUnitaryGroup.scalar E Unit 𝔪.unitaryGenerator))⁻¹) =
      adelicUnitaryGroup.ofFinite E (-r) (k * W.lineFlipScalar 𝔪) := by
  rw [← map_inv, ← map_mul, adelicUnitaryGroup.negEquiv_ofFinite, ← map_mul, lineFlipScalar_def,
    ← mul_assoc, ← mul_assoc, lineFlipMove_mul_comm]

include hν h𝔪 in
/-- **Kernels modulo `𝔪` under the flip of a line.** Let `L_r` be the line of sign `r` attached
to a unit `ν` of `Ô` with `conj ν · ν = -1`, and `S` a space of signs `s` and rank `n`. For theta
functionals `θ` of `Hom(L_r, S)` and `θ′` of `Hom(S, L_{-r})`, characters `b`, `a′` and
`k ∈ G_f(1)`, there are an additive character `ψ` of `R_𝔪 = Ô / 𝔪 Ô` and `C` with
`|C|² · #(R_𝔪^n) = 1` such that `θ^𝔪_{1,b}[Ψ, P](k, h) = C θ′^𝔪_{a′,υ₁}[Ψ̂, P′](h, k f)` for all
`Ψ`, `P` and `h`, where `Ψ̂(y) = Σ_x Ψ(x) ψ(y · x)`, `P′` is the signed transpose of `P` and `f` is
the flip scalar `lineFlipScalar` of `𝔪`. -/
theorem exists_modKernel_line_eq_mul_modKernel_line (r : Unit → ℤˣ)
    (S : FramedHermitianSpace E s)
    {μ : Measure (((n × Unit → InfiniteAdeleRing E) × (n × Unit → 𝔸ᶠ[E])) ⧸
      ((FramedHermitianSpace.signed E ((ν : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E])
        (coe_star_mul_self_eq_neg_one hν) r).hom S).rationalVectors.range)}
    [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s r) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional ((FramedHermitianSpace.signed E ((ν : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E])
        (coe_star_mul_self_eq_neg_one hν) r).hom S).rationalVectors μ θ)
    {μ' : Measure (((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) ⧸
      (S.hom (FramedHermitianSpace.signed E ((ν : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E])
        (coe_star_mul_self_eq_neg_one hν) (-r))).rationalVectors.range)}
    [IsProbabilityMeasure μ'] [μ'.IsAddRightInvariant]
    {θ' : W.spaceOfData (pairSigns (-r) s) →L[ℂ] ℂ}
    (hθ' : IsThetaFunctional (S.hom (FramedHermitianSpace.signed E
      ((ν : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) (coe_star_mul_self_eq_neg_one hν)
        (-r))).rationalVectors μ' θ')
    (b a' : normOneAutomorphicCharacters E) (k : finiteAdelicUnitaryGroup E Unit)
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)] :
    ∃ ψ : AddChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) ℂ, ∃ C : ℂ,
      ‖C‖ ^ 2 * Fintype.card (n × Unit → integralAdeles (𝓞 E) E ⧸
        completedIdeal E 𝔪.finitePart) = 1 ∧
      ∀ (Ψ : (n × Unit → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
        (P : MvPolynomial (InfinitePlace E × n × Unit) ℂ) (h : adelicUnitaryGroup E s),
        W.modKernel 1 b h₄ h₇ θ h𝔪 Ψ P (adelicUnitaryGroup.ofFinite E r k, h) =
          C * W.modKernel a' (normOneAutomorphicRestriction W.υ) h₄ h₇ θ' h𝔪
            (fun y ↦ ∑ x, Ψ x * ψ (y ⬝ᵥ fun q : Unit × n ↦ x q.swap))
            (Fock.pairFlipPoly s r (InfinitePlace E) ℂ P)
            (h, adelicUnitaryGroup.ofFinite E (-r) (k * W.lineFlipScalar 𝔪)) := by
  have hc := star_lineFlipUnit_mul_self hν r
  obtain ⟨C, hC, hpair⟩ := W.exists_modKernel_eq_mul_modKernel_pairFlip hc h𝔪
    𝔪.toFractionalIdeal_generator b h₄ h₇ (fun v hv ↦ 𝔪.generator_apply_of_notMem hv) _ S
    (W.op_lineFlipMove_smul_signed hν r) hθ hθ'
    (finiteAdelicUnitaryGroup.coe_scalar 𝔪.unitaryGenerator)
    (fun v hv ↦ 𝔪.unitsProj_toUnits_unitaryGenerator_of_notMem hv)
    (by rw [Unitary.val_toUnits_apply]; exact h𝔪.indicatorOne_mul_unitaryGenerator)
  -- passing from `b⁻¹ υ₁^{|n|}` to `a′` costs the character `μ = a′ / (b⁻¹ υ₁^{|n|})` at `k f`
  set μ := a' / (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n) with hμ
  set ω : ℂ := ((μ.val (adelicUnitaryGroup.det E (-r)
    (adelicUnitaryGroup.ofFinite E (-r) (k * W.lineFlipScalar 𝔪))) : ℂˣ) : ℂ) with hω
  have hω1 : ‖ω‖ = 1 := norm_val_apply_normOneAutomorphicCharacters _ _
  -- the character `ψ = ψ_𝔪(conj c ·)` of the transform
  set ψ : AddChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) ℂ :=
    Circle.coeHom.compAddChar ((completedIdealAddChar W.selfDualAddChar
      W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot
        𝔪.toFractionalIdeal_generator).mulShift
        (Ideal.Quotient.mk _ (star ((lineFlipUnit ν r : (integralAdeles (𝓞 E) E)ˣ) :
          integralAdeles (𝓞 E) E)))) with hψ
  refine ⟨ψ, C * ω⁻¹, by rwa [norm_mul, norm_inv, hω1, inv_one, mul_one], fun Ψ P h ↦ ?_⟩
  rw [hpair 1 Ψ P (adelicUnitaryGroup.ofFinite E r k) h, ofFinite_lineFlipMove_mul_negEquiv,
    inv_one, one_mul, Fintype.card_unit, pow_one]
  -- the transform: `ψ_𝔪(y · (conj c x^♭)) = ψ(y · x^♭)` for `ψ = ψ_𝔪(conj c ·)`
  have hF : (fun y ↦ ∑ x, Ψ x * (completedIdealAddChar W.selfDualAddChar
      W.forall_selfDualAddChar_mul_eq_one_iff 𝔪.finitePart_ne_bot 𝔪.toFractionalIdeal_generator
      (y ⬝ᵥ fun q : Unit × n ↦ Ideal.Quotient.mk _ (star ((lineFlipUnit ν r :
        (integralAdeles (𝓞 E) E)ˣ) : integralAdeles (𝓞 E) E)) * x q.swap) : ℂ)) =
      fun y ↦ ∑ x, Ψ x * ψ (y ⬝ᵥ fun q : Unit × n ↦ x q.swap) := by
    funext y
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [hψ, MonoidHom.coe_compAddChar, Function.comp_apply, AddChar.mulShift_apply]
    rw [dotProduct, dotProduct, Finset.mul_sum]
    congr 3
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  rw [hF]
  have htw := W.modKernel_twist (b⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n)
    (normOneAutomorphicRestriction W.υ) h₄ h₇ θ' h𝔪
    (fun y ↦ ∑ x, Ψ x * ψ (y ⬝ᵥ fun q : Unit × n ↦ x q.swap))
    (Fock.pairFlipPoly s r (InfinitePlace E) ℂ P)
    μ 1 (h, adelicUnitaryGroup.ofFinite E (-r) (k * W.lineFlipScalar 𝔪))
  have hpc : (pairCharacter s (-r) μ 1
      (h, adelicUnitaryGroup.ofFinite E (-r) (k * W.lineFlipScalar 𝔪)) : ℂ) = ω := by
    rw [pairCharacter_apply, hω]
    simp
  rw [hμ, mul_div_cancel, mul_one, ← hμ, hpc] at htw
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (hω1 ▸ one_ne_zero)
  rw [htw, ← mul_assoc, mul_assoc C, inv_mul_cancel₀ hω0, mul_one]

end Line

end TauCeti.WeilData
