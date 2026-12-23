/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FlipModulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace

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

namespace TauCeti.GlobalNumberFields.Modulus

variable {E : Type*} [Field E] [NumberField E] (𝔪 : Modulus E)

/-- A **generator** of the finite part of a modulus `𝔪`: a finite idele `t` with `t Ô = 𝔪_f Ô`
and `t_v = 1` at the places `v` outside the support of `𝔪`. -/
def generator : (𝔸ᶠ[E])ˣ :=
  (exists_toFractionalIdeal_eq_and_apply_eq_one (FractionalIdeal.mk0 E
    ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_bot⟩)).choose

/-- The generator of `𝔪` defines the finite part of `𝔪`. -/
theorem toFractionalIdeal_generator :
    toFractionalIdeal 𝔪.generator = FractionalIdeal.mk0 E
      ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_bot⟩ :=
  (exists_toFractionalIdeal_eq_and_apply_eq_one _).choose_spec.1

/-- The generator of `𝔪` is `1` outside the support of `𝔪`. -/
theorem generator_apply_of_notMem {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))) :
    (𝔪.generator : 𝔸ᶠ[E]) v = 1 := by
  refine (exists_toFractionalIdeal_eq_and_apply_eq_one _).choose_spec.2 v ?_
  rw [FractionalIdeal.coe_mk0]
  exact (FractionalIdeal.count_coeIdeal_eq_zero_iff 𝔪.finitePart_ne_bot).2
    (by rwa [Finset.mem_coe, mem_support_iff] at hv)

end TauCeti.GlobalNumberFields.Modulus

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

variable {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)

/-- The **unitary generator** `z = t / conj t` of `𝔪`, for the generator `t` of `𝔪`: a unit with
`conj z · z = 1`, equal to `t` above the support `S` of `𝔪` and trivial off `S ∪ conj S` when `𝔪`
is conjugation-free. -/
def _root_.TauCeti.GlobalNumberFields.Modulus.unitaryGenerator (𝔪 : Modulus E) : (𝔸ᶠ[E])ˣ :=
  𝔪.generator * (star 𝔪.generator)⁻¹

/-- `conj z · z = 1` for the unitary generator `z` of `𝔪`. -/
theorem _root_.TauCeti.GlobalNumberFields.Modulus.star_unitaryGenerator_mul_self
    (𝔪 : Modulus E) : star 𝔪.unitaryGenerator * 𝔪.unitaryGenerator = 1 := by
  rw [Modulus.unitaryGenerator, star_mul', star_inv, star_star, mul_assoc,
    ← mul_assoc (𝔪.generator⁻¹), inv_mul_cancel, one_mul, mul_inv_cancel]

/-- The unitary generator of `𝔪` is trivial off `S ∪ conj S`, for the support `S` of `𝔪`. -/
theorem _root_.TauCeti.GlobalNumberFields.Modulus.unitsProj_unitaryGenerator_of_notMem
    (𝔪 : Modulus E) {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))) :
    FiniteAdeleRing.unitsProj E v 𝔪.unitaryGenerator = 1 := by
  rw [Set.mem_union, not_or, Set.mem_preimage] at hv
  have h1 : FiniteAdeleRing.unitsProj E v 𝔪.generator = 1 :=
    Units.ext (by rw [coe_unitsProj_apply, 𝔪.generator_apply_of_notMem hv.1, Units.val_one])
  have h2 : FiniteAdeleRing.unitsProj E v (star 𝔪.generator) = 1 :=
    unitsProj_star_eq_one_iff.2 (Units.ext (by
      rw [coe_unitsProj_apply, 𝔪.generator_apply_of_notMem hv.2, Units.val_one]))
  rw [Modulus.unitaryGenerator, map_mul, map_inv, h1, h2, inv_one, mul_one]

include h𝔪 in
/-- Above the support `S` of a conjugation-free modulus `𝔪`, the unitary generator of `𝔪` is its
generator: `e_S z = e_S t`. -/
theorem indicatorOne_mul_unitaryGenerator :
    indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) *
        (𝔪.unitaryGenerator : 𝔸ᶠ[E]) =
      indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) *
        (𝔪.generator : 𝔸ᶠ[E]) := by
  refine FiniteAdeleRing.ext E fun v ↦ ?_
  rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply]
  by_cases hv : v ∈ (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
  · have h2 : FiniteAdeleRing.unitsProj E v (star 𝔪.generator) = 1 :=
      unitsProj_star_eq_one_iff.2 (Units.ext (by
        rw [coe_unitsProj_apply, 𝔪.generator_apply_of_notMem (h𝔪.conjPlace_notMem hv),
          Units.val_one]))
    have h : FiniteAdeleRing.unitsProj E v 𝔪.unitaryGenerator =
        FiniteAdeleRing.unitsProj E v 𝔪.generator := by
      rw [Modulus.unitaryGenerator, map_mul, map_inv, h2, inv_one, mul_one]
    rw [← coe_unitsProj_apply, ← coe_unitsProj_apply, h]
  · rw [indicatorOne_apply_of_notMem hv, zero_mul, zero_mul]

section Line

variable {ν : (integralAdeles (𝓞 E) E)ˣ} (hν : star ν * ν = -1)

/-- The unit `c` used to flip the line of sign `r`: `conj ν` if `r = 1` and `-ν` if `r = -1`, so
that the flipped line, moved by the scalar `conj α / α`, is the line of sign `-r`. -/
def lineFlipUnit (ν : (integralAdeles (𝓞 E) E)ˣ) (r : Unit → ℤˣ) : (integralAdeles (𝓞 E) E)ˣ :=
  if r () = 1 then star ν else -ν

include hν in
/-- `conj c · c = -1` for the unit `c` flipping a line. -/
theorem star_lineFlipUnit_mul_self (r : Unit → ℤˣ) :
    star (lineFlipUnit ν r) * lineFlipUnit ν r = -1 := by
  unfold lineFlipUnit
  split_ifs
  · rw [star_star, mul_comm, hν]
  · refine Units.ext ?_
    have h := congrArg Units.val hν
    simp only [Units.val_mul, Units.coe_star, Units.val_neg, Units.val_one, star_neg, neg_mul,
      mul_neg, neg_neg] at h ⊢
    exact h

/-- The scalar `conj α / α` moving the flipped line of sign `r` to the line of sign `-r`. -/
def lineFlipMove : finiteAdelicUnitaryGroup E Unit :=
  ⟨GeneralLinearGroup.scalar Unit (star W.α * W.α⁻¹), by
    rw [mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff',
      GeneralLinearGroup.coe_scalar, scalar_apply, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp only [Pi.star_apply, Units.val_mul, Units.coe_star, star_mul', star_star]
    have hα : (W.α : 𝔸ᶠ[E]) * ((W.α⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) = 1 := W.α.mul_inv
    have hα' := congrArg star hα
    rw [star_mul', star_one] at hα'
    linear_combination star (W.α : 𝔸ᶠ[E]) * star ((W.α⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * hα + hα'⟩

/-- The scalar matrix of the move of a line is `conj α / α`, by definition. -/
theorem coe_lineFlipMove :
    (W.lineFlipMove : GL Unit 𝔸ᶠ[E]) = GeneralLinearGroup.scalar Unit (star W.α * W.α⁻¹) :=
  (rfl)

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
        lineFlipUnit, ite_eq_left h]
      simp only [Units.val_mul, Units.coe_star, star_mul', star_star, coe_star_integralAdeles]
      ring
    · rw [Subsingleton.elim i (), h, neg_neg, ite_eq_left rfl,
        ite_eq_right (by decide : ¬(-1 : ℤˣ) = 1), lineFlipUnit,
        ite_eq_right (by rw [h]; decide)]
      simp only [Units.val_mul, Units.coe_star, Units.val_neg, star_mul', star_star, star_neg,
        NegMemClass.coe_neg]
      linear_combination (star (W.α : 𝔸ᶠ[E]) * ((W.α⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E])) * hν'

/-- The scalar `z` of the unitary generator of `𝔪`, an element of `G_f`. -/
def _root_.TauCeti.GlobalNumberFields.Modulus.unitaryGeneratorScalar (𝔪 : Modulus E) (ι : Type*)
    [Fintype ι] [DecidableEq ι] : finiteAdelicUnitaryGroup E ι :=
  ⟨GeneralLinearGroup.scalar ι 𝔪.unitaryGenerator, by
    rw [mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff',
      GeneralLinearGroup.coe_scalar, scalar_apply, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [Pi.star_apply, ← Units.coe_star, ← Units.val_mul,
      𝔪.star_unitaryGenerator_mul_self, Units.val_one]⟩

/-- The matrix of `unitaryGeneratorScalar` is the scalar of the unitary generator, by
definition. -/
theorem _root_.TauCeti.GlobalNumberFields.Modulus.coe_unitaryGeneratorScalar (𝔪 : Modulus E)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (𝔪.unitaryGeneratorScalar ι : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι 𝔪.unitaryGenerator :=
  (rfl)

/-- The **flip scalar of a line** modulo `𝔪`: `conj α / α` times the inverse of the unitary
generator `t / conj t` of `𝔪`, a scalar of `G_f` of rank one. -/
def lineFlipScalar (𝔪 : Modulus E) : finiteAdelicUnitaryGroup E Unit :=
  W.lineFlipMove * (𝔪.unitaryGeneratorScalar Unit)⁻¹

/-- The flip scalar of a line commutes with `G_f` of rank one. -/
theorem lineFlipMove_mul_comm (k : finiteAdelicUnitaryGroup E Unit) :
    W.lineFlipMove * k = k * W.lineFlipMove := by
  refine Subtype.ext (Units.ext ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, coe_lineFlipMove,
    GeneralLinearGroup.coe_scalar]
  exact (Matrix.scalar_commute _ (fun _ ↦ Commute.all _ _) _).eq

variable {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} [DecidableEq (InfinitePlace E)]
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

omit [DecidableEq (InfinitePlace E)] in
/-- On the line of sign `-r`, the move `conj α / α` times `k t⁻¹` moved from the line of sign `r`
is `k` times the flip scalar of the line, where `t / conj t` is the unitary generator of `𝔪`. -/
theorem ofFinite_lineFlipMove_mul_negEquiv (r : Unit → ℤˣ) (𝔪 : Modulus E)
    (k : finiteAdelicUnitaryGroup E Unit) :
    adelicUnitaryGroup.ofFinite E (-r) W.lineFlipMove * adelicUnitaryGroup.negEquiv E r
        (adelicUnitaryGroup.ofFinite E r k *
          (adelicUnitaryGroup.ofFinite E r (𝔪.unitaryGeneratorScalar Unit))⁻¹) =
      adelicUnitaryGroup.ofFinite E (-r) (k * W.lineFlipScalar 𝔪) := by
  have hneg (g : finiteAdelicUnitaryGroup E Unit) : adelicUnitaryGroup.negEquiv E r
      (adelicUnitaryGroup.ofFinite E r g) = adelicUnitaryGroup.ofFinite E (-r) g :=
    Subtype.ext (by rw [adelicUnitaryGroup.coe_negEquiv, adelicUnitaryGroup.coe_ofFinite,
      adelicUnitaryGroup.coe_ofFinite])
  rw [← map_inv, ← map_mul, hneg, ← map_mul, lineFlipScalar, ← mul_assoc, ← mul_assoc,
    lineFlipMove_mul_comm]

include hν h𝔪 in
/-- **Kernels modulo `𝔪` under the flip of a line.** Let `L_r` be the line of sign `r` attached
to a unit `ν` of `Ô` with `conj ν · ν = -1`, and `S` a space of signs `s` and rank `n`. For theta
functionals `θ` of `Hom(L_r, S)` and `θ′` of `Hom(S, L_{-r})`, characters `b`, `a′` and
`k ∈ G_f(1)`, there are an additive character `ψ` of `R_𝔪 = Ô / 𝔪 Ô` and `C` with
`|C|² · #(R_𝔪^n) = 1` such that `θ^𝔪_{1,b}[Ψ, P](k, h) = C θ^𝔪_{a′,υ₁}[Ψ̂, P′](h, k f)` for all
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
    (W.op_lineFlipMove_smul_signed hν r) hθ hθ' (𝔪.coe_unitaryGeneratorScalar Unit)
    (fun v hv ↦ 𝔪.unitsProj_unitaryGenerator_of_notMem hv)
    (indicatorOne_mul_unitaryGenerator h𝔪)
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
