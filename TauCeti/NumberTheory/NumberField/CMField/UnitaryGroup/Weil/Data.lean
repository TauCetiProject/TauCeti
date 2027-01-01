/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AddChar
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.Different
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.Different.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

/-!
# Weil data of a CM field

Let `E` be a CM field with complex conjugation `x ↦ conj x`, a CM type `Φ`, finite adeles `𝔸_f`,
integral finite adeles `Ô`, different `𝔇`, and let `ψ_f` be the standard character of `𝔸_f`
(`TauCeti.GlobalNumberFields.finiteAdeleAddChar`). **Weil data** `(j, α, υ)` for `E` and `Φ`
consist of

* an element `j ∈ E` with `conj j = −j` and `Im φ(j) > 0` for every embedding `φ ∈ Φ`;
* a finite idele `α` such that `ord_w(j α (conj α)) = −ord_w(𝔇)` at every finite place `w`, that
  is, such that `j α (conj α)` generates the inverse different;
* a splitting character `υ` of `E` for `Φ`
  (`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting`);

such that `c₀ = (1 − j⁻¹)/2` is an algebraic integer and `υ(ϖ_w) = −1` for every uniformiser `ϖ_w`
at a finite place `w = conj w`.

These data fix the Weil representation of the unitary groups of hermitian spaces over `E`: `j`
turns a hermitian form into the symplectic form of a Heisenberg group, `α` scales the lattice
`α Ô^n` on which the finite part of the vacuum lives, and `υ` splits the metaplectic cover. This
file records the scalars built from them:

* `c₀ = (1 − j⁻¹)/2`, an algebraic integer with `c₀ + conj c₀ = 1` (`TauCeti.WeilData.traceOne`);
* the finite idele `t = j α (conj α)` (`TauCeti.WeilData.scaleIdele`), a generator of `𝔇⁻¹`;
* the character `ψ₀(z) = ψ_f(t z)` of `𝔸_f`, for which `Ô` is self-dual: `z ∈ Ô`
  exactly when `ψ₀(z u) = 1` for every `u ∈ Ô`
  (`TauCeti.WeilData.forall_selfDualAddChar_mul_eq_one_iff`);
* the real scale `κ_w = (2π Im Φ_w(j))^{−1/2}` at an infinite place `w`
  (`TauCeti.WeilData.realScale`), where `Im Φ_w(j) = |j|_w`;
* the Hecke character `χ_𝔸(x) = υ(x) |x|^{−1/2}` (`TauCeti.WeilData.adelicChar`);
* the **adelic vacuum** on `𝔸^n`,
  `vac(x) = exp(−π Σ_{i,w} Im Φ_w(j) |x_{i,w}|²) · ψ_f(−¼ x_f* x_f)` if `x_f ∈ α Ô^n` and `0`
  otherwise (`TauCeti.WeilData.vacuum`);
* the **semicharacter** `semi(z) = ψ₀(½ c₀ z* z)` on `𝔸_f^n` (`TauCeti.WeilData.semichar`).

The definition of Weil data makes sense for every CM field. Splitting characters exist only under
a condition on the roots of unity of `E`: by
`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.prod_embedding_div_norm_eq_one` the phases
of every global unit multiply to one, which fails for `i ∈ ℚ(i)`.

## Main definitions

* `TauCeti.WeilData Φ`: Weil data for `E` and the CM type `Φ`.
* `TauCeti.WeilData.traceOne`, `TauCeti.WeilData.scaleIdele`, `TauCeti.WeilData.selfDualAddChar`,
  `TauCeti.WeilData.realScale`, `TauCeti.WeilData.adelicChar`, `TauCeti.WeilData.vacuum`,
  `TauCeti.WeilData.semichar`: the scalars, characters and functions above.
* `TauCeti.WeilData.frobeniusValue`: the value `χ(ϖ) q^{m/2}` at a uniformiser `ϖ` of the
  character `χ(x) = ν(x / conj x) υ(x)^{-m}` of a space of rank `m`, nonzero by
  `TauCeti.WeilData.frobeniusValue_ne_zero`.

## Main results

* `TauCeti.WeilData.im_embedding_j`: `Im Φ_w(j) = |j|_w`, so it is positive.
* `TauCeti.WeilData.upsilon_ofInfiniteIdele_mul_ofFiniteIdele`: `υ` at an idele with infinite
  part `a` and finite part `b` is the product of the phases of `a` and `υ_f(b)`.
* `TauCeti.WeilData.traceOne_add_star`: `c₀ + conj c₀ = 1`.
* `TauCeti.WeilData.toFractionalIdeal_scaleIdele`: `j α (conj α)` generates `𝔇⁻¹`.
* `TauCeti.WeilData.valued_scaleIdele_mul_valuation_eq_one`: at every finite place, `j α (conj α)`
  has the inverse valuation of a generator of `𝔇`.
* `TauCeti.WeilData.genIndex_α_sq_mul_abs_norm_j`: `[α]² |N(j)| = |D_E|⁻¹`, from
  `j 𝔞 conj(𝔞) = 𝔇⁻¹` for the ideal `𝔞` of `α`.
* `TauCeti.WeilData.toFractionalIdeal_mul_star_eq_dual` and
  `TauCeti.WeilData.isIntegral_trace_mul_star_of_mem_weil_lattice`: if `j` generates the
  extended base inverse different, the Weil lattice times its conjugate is the relative inverse
  different, so its Hermitian trace pairing is integral over `ℤ`.
* `TauCeti.WeilData.forall_selfDualAddChar_mul_eq_one_iff`: `Ô` is self-dual for `ψ₀`.
* `TauCeti.WeilData.isUnit_of_forall_selfDualAddChar_mul_eq_one_iff`,
  `TauCeti.WeilData.isUnit_of_forall_map_selfDualAddChar_eq`: a finite adele `c` with
  `ψ₀(c z) = 1 ↔ ψ₀(z) = 1` for all `z` is a unit; so is `b` when a ring endomorphism `σ` of `ℂ`
  satisfies `σ(ψ₀(z)) = ψ₀(b * star b * z)`.
* `TauCeti.WeilData.exists_selfDualAddChar_mul_ne_one`: `ψ₀` separates the finite adeles: a
  nonzero `x` has a multiple `c x` with `ψ₀(c x) ≠ 1`.
* `TauCeti.WeilData.forall_selfDualAddChar_star_dotProduct_eq_one_iff`: `Ôⁿ` is self-dual for
  the pairing `ψ₀(y* z)`.
* `TauCeti.WeilData.selfDualAddChar_eq_one_of_mem`, `TauCeti.WeilData.selfDualAddChar_star`,
  `TauCeti.WeilData.selfDualAddChar_sub_star`: `ψ₀` is trivial on `Ô`, `ψ₀(conj z) = ψ₀(−z)`, and
  `ψ₀(w − conj w) = ψ₀(w)²`.
* `TauCeti.WeilData.selfDualAddChar_algebraMap_div_two_mul_sq`: `ψ₀(½ x z)² = ψ₀(x z)` for
  `x ∈ E`.
* `TauCeti.WeilData.semichar_sq_of_forall_mem`, `TauCeti.WeilData.semichar_add_of_forall_mem`: on
  `Ôⁿ` the semicharacter takes the values `±1` and satisfies
  `semi(a + b) = semi(a) semi(b) ψ₀(½ b* a)`.
* `TauCeti.WeilData.semichar_sumElim_comp_symm`: the semicharacter is multiplicative along a
  splitting `n₁ ⊕ n₂ ≃ n` of the coordinates.
* `TauCeti.WeilData.finitePart_adelicChar_apply`,
  `TauCeti.WeilData.integralUnits_le_ker_finitePart_adelicChar`,
  `TauCeti.WeilData.norm_finitePart_adelicChar_sq`,
  `TauCeti.WeilData.finitePart_adelicChar_star` and
  `TauCeti.WeilData.conj_finitePart_adelicChar_mul_finitePart`: at the idele with finite part `x`
  and infinite part `1`, `χ_𝔸(x) = υ(x) [x]^{1/2}`, where `[x] = |x|⁻¹` is the generalised index;
  `χ_𝔸` is trivial on `Ô^×`, `|χ_𝔸(x)|² = [x]`, `χ_𝔸(conj x) = conj χ_𝔸(x)` and
  `conj χ_𝔸(x) · (υ |·|^{1/2})(x) = 1`.
* `TauCeti.WeilData.vacuum_zero`, `TauCeti.WeilData.norm_vacuum_of_forall_mem`,
  `TauCeti.WeilData.vacuum_of_not_forall_mem`, `TauCeti.WeilData.continuous_vacuum`: the vacuum
  is `1` at `0`, a Gaussian in absolute value on `𝔸_∞^n × α Ô^n`, zero off it, and continuous.

## References

* S. S. Kudla, *Splitting metaplectic covers of dual reductive pairs*, Israel J. Math. 87 (1994).
* M. Harris, S. S. Kudla and W. J. Sweet, *Theta dichotomy for unitary groups*, J. Amer. Math. Soc.
  9 (1996), §1.

## Attribution

The data and the scalars built from them follow `New.WeilData`, `New.WeilData.traceOne`,
`New.vacuumFn` and `New.stdLattice.semichar` in `src/Lib/Weil/Construction/WeilData.lean` and
`src/Lib/Weil/Construction/FiniteMultiplier.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
The conjugation law `TauCeti.WeilData.finitePart_adelicChar_star` follows `New.chiFin_star` in
`src/Lib/Weil/Construction/FiniteMultiplier.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from grh-lean). The relative trace pairing follows
`New.Parameters.sum_mul_conj_mem_quadInt` in
`grh/src/New/Derivatives/Vacuum/TightFrames.lean` of grh-lean (commit `72fead1`). The
Frobenius value `TauCeti.WeilData.frobeniusValue` follows `New.AutChar.frobValue` in
`grh/src/Lib/Weil/Unramified/HeckeTransfer.lean` of grh-lean (commit `72fead1`), at a uniformiser
given as an argument. The index of `α`, `TauCeti.WeilData.genIndex_α_sq_mul_abs_norm_j`, is a step
of `New.Parameters.norm_gal_vacuumRoot` in `src/New/Derivatives/Field/WeilData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from grh-lean), here derived from the ideal identity `j 𝔞 conj(𝔞) = 𝔇⁻¹` of the Weil data
instead of a generator of the different.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing nonZeroDivisors Real ComplexConjugate

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **Weil data** `(j, α, υ)` for a CM field `E` and a CM type `Φ`: an element `j ∈ E` with
`conj j = −j` and `Im φ(j) > 0` for `φ ∈ Φ`, such that `(1 − j⁻¹)/2` is an algebraic integer; a
finite idele `α` such that `j α (conj α)` generates the inverse different `𝔇⁻¹`, that is,
`ord_w(j α (conj α)) = −ord_w(𝔇)` at every finite place `w`; and a splitting character `υ` of `E`
for `Φ` with `υ(ϖ_w) = −1` at every uniformiser `ϖ_w` of a finite place `w = conj w`. -/
@[ext]
structure WeilData (Φ : CMType E) where
  /-- The element `j` of `E`. -/
  j : E
  /-- `j` is purely imaginary: `conj j = −j`. -/
  star_j : star j = -j
  /-- `j` has positive imaginary part under every embedding of `Φ`. -/
  im_embedding_j_pos (φ : E →+* ℂ) (hφ : φ ∈ Φ) : 0 < (φ j).im
  /-- `(1 − j⁻¹)/2` is an algebraic integer. -/
  isIntegral_one_sub_inv_j_div_two : IsIntegral ℤ ((1 - j⁻¹) / 2)
  /-- The finite idele `α`. -/
  α : (FiniteAdeleRing (𝓞 E) E)ˣ
  /-- The fractional ideal of `j α (conj α)` is the inverse different `𝔇⁻¹`. -/
  spanSingleton_mul_toFractionalIdeal :
    FractionalIdeal.spanSingleton (𝓞 E)⁰ j *
        (toFractionalIdeal (α * star α) : FractionalIdeal (𝓞 E)⁰ E) =
      FractionalIdeal.dual ℤ ℚ 1
  /-- The splitting character `υ`. -/
  υ : HeckeCharacter E
  /-- `υ` is a splitting character of `E` for `Φ`. -/
  isSplitting : υ.IsSplitting Φ
  /-- `υ(ϖ_w) = −1` at every uniformiser `ϖ_w` of a finite place `w` fixed by conjugation. -/
  finiteComponent_eq_neg_one (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace = w)
    (ϖ : (w.adicCompletion E)ˣ) (hϖ : IsUniformizer (w.adicCompletion E) ϖ) :
    HeckeCharacter.finiteComponent υ w ϖ = -1

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ)

/-! ### The element `j` -/

/-- `j` is purely imaginary under every complex embedding. -/
@[simp]
theorem re_embedding_j (φ : E →+* ℂ) : (φ W.j).re = 0 :=
  re_complexEmbedding_eq_zero_of_complexConj_eq_neg (by rw [← star_eq_complexConj, W.star_j]) φ

/-- **`Im Φ_w(j) = |j|_w`**: `Φ_w(j)` is purely imaginary with positive imaginary part. -/
@[simp]
theorem im_embedding_j (w : InfinitePlace E) : (Φ.embedding w W.j).im = w W.j := by
  have him := W.im_embedding_j_pos _ (Φ.embedding_mem w)
  rw [← Φ.norm_embedding_apply w, Complex.norm_eq_sqrt_sq_add_sq, W.re_embedding_j]
  simp [Real.sqrt_sq him.le]

/-- `j` has positive absolute value at every infinite place. -/
theorem apply_j_pos (w : InfinitePlace E) : 0 < w W.j :=
  W.im_embedding_j w ▸ W.im_embedding_j_pos _ (Φ.embedding_mem w)

/-- `j ≠ 0`. -/
theorem j_ne_zero : W.j ≠ 0 := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact fun h ↦ (W.apply_j_pos w).ne' (by simp [h])

/-- `j / 2` is purely imaginary. -/
theorem half_j_mem_skewAdjoint : W.j / 2 ∈ skewAdjoint E := by
  simpa [smul_eq_mul, div_eq_mul_inv] using
    (IsSelfAdjoint.ofNat (R := E) 2).inv₀.smul_mem_skewAdjoint W.star_j

/-! ### The algebraic integer `c₀` -/

/-- The element `c₀ = (1 − j⁻¹)/2` of `E`. -/
def traceOne : E := (1 - W.j⁻¹) / 2

/-- The defining formula of `c₀`. -/
theorem traceOne_def : W.traceOne = (1 - W.j⁻¹) / 2 := (rfl)

/-- `c₀ = (1 − j⁻¹)/2` is an algebraic integer. -/
theorem isIntegral_traceOne : IsIntegral ℤ W.traceOne :=
  W.isIntegral_one_sub_inv_j_div_two

/-- `c₀` is integral at every finite place. -/
theorem algebraMap_traceOne_mem_integralAdeles :
    algebraMap E (FiniteAdeleRing (𝓞 E) E) W.traceOne ∈ integralAdeles (𝓞 E) E :=
  (algebraMap_mem_integralAdeles_iff _).2 ⟨⟨W.traceOne, W.isIntegral_traceOne⟩, rfl⟩

/-- **`c₀ + conj c₀ = 1`**, as `j⁻¹` is purely imaginary. -/
theorem traceOne_add_star : W.traceOne + star W.traceOne = 1 := by
  simp only [traceOne_def, star_div₀, star_sub, star_inv₀, W.star_j, star_one, star_ofNat]
  ring

/-! ### The self-dual character `ψ₀` -/

/-- The finite idele `t = j α (conj α)` that scales `ψ_f` to `ψ₀`; it generates the inverse
different `𝔇⁻¹` (`TauCeti.WeilData.toFractionalIdeal_scaleIdele`). -/
def scaleIdele : (FiniteAdeleRing (𝓞 E) E)ˣ :=
  unitEmbedding (𝓞 E) E (Units.mk0 W.j W.j_ne_zero) * (W.α * star W.α)

/-- The finite adele underlying `t` is `j α (conj α)`. -/
@[simp]
theorem coe_scaleIdele :
    (W.scaleIdele : FiniteAdeleRing (𝓞 E) E) =
      algebraMap E _ W.j * W.α * star (W.α : FiniteAdeleRing (𝓞 E) E) := by
  rw [scaleIdele, Units.val_mul, Units.val_mul, Units.coe_star, unitEmbedding_apply, Units.val_mk0,
    mul_assoc]

/-- **`t = j α (conj α)` generates the inverse different**: its fractional ideal is `𝔇⁻¹`. -/
theorem toFractionalIdeal_scaleIdele :
    toFractionalIdeal W.scaleIdele = Units.mk0 (FractionalIdeal.dual ℤ ℚ 1)
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero) := by
  refine Units.ext ?_
  rw [scaleIdele, map_mul, toFractionalIdeal_unitEmbedding, Units.val_mul, coe_toPrincipalIdeal,
    Units.val_mk0, Units.val_mk0, W.spanSingleton_mul_toFractionalIdeal]

/-- If `δ` generates the different `𝔇`, then `t = j α (conj α)` has the valuation of `δ⁻¹` at every
finite place. -/
theorem valued_scaleIdele_mul_valuation_eq_one {δ : 𝓞 E}
    (hδ : differentIdeal ℤ (𝓞 E) = Ideal.span {δ}) (w : HeightOneSpectrum (𝓞 E)) :
    Valued.v ((W.scaleIdele : FiniteAdeleRing (𝓞 E) E) w) * w.valuation E (δ : E) = 1 := by
  have hδ_ne : (δ : E) ≠ 0 := algebraMap_ne_zero_of_differentIdeal_eq_span (K := ℚ) (L := E) hδ
  let uδ : (FiniteAdeleRing (𝓞 E) E)ˣ := unitEmbedding (𝓞 E) E (Units.mk0 (δ : E) hδ_ne)
  have hprod : toFractionalIdeal (W.scaleIdele * uδ) = 1 := by
    have hdiff : FractionalIdeal.spanSingleton (𝓞 E)⁰ (δ : E) =
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E))⁻¹ := by
      rw [← coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (B := 𝓞 E) E, hδ,
        FractionalIdeal.coeIdeal_span_singleton]
    refine Units.ext ?_
    calc
      ((toFractionalIdeal (W.scaleIdele * uδ) : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
          FractionalIdeal (𝓞 E)⁰ E)
        = FractionalIdeal.dual ℤ ℚ 1 * FractionalIdeal.spanSingleton (𝓞 E)⁰ (δ : E) := by
          simp [uδ, W.toFractionalIdeal_scaleIdele, toFractionalIdeal_unitEmbedding]
      _ = 1 := by
          rw [hdiff, mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)]
  simpa [uδ, FiniteAdeleRing.mul_apply, unitEmbedding_apply, FiniteAdeleRing.algebraMap_apply,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation', -coe_scaleIdele]
    using adicOrd_eq_zero_iff.mp (toFractionalIdeal_eq_one_iff.mp hprod w)

open NumberField.FiniteAdeleRing in
/-- Taking absolute norms in `j 𝔞 conj(𝔞) = 𝔇⁻¹`, where `𝔞` is the ideal of `α`: the index of `α`
satisfies `[α]² |N(j)| = |D_E|⁻¹`. -/
theorem genIndex_α_sq_mul_abs_norm_j :
    genIndex E (W.α : 𝔸ᶠ[E]) ^ 2 * |Algebra.norm ℚ W.j| = (|discr E| : ℚ)⁻¹ := by
  have h := congrArg FractionalIdeal.absNorm W.spanSingleton_mul_toFractionalIdeal
  rw [map_mul, FractionalIdeal.absNorm_span_singleton, ← genIndex_units, Units.val_mul, map_mul,
    Units.coe_star, IsCMField.genIndex_star, absNorm_dual_one] at h
  rw [← h]
  ring

section RelativeTrace

variable {K : Type*} [Field K] [NumberField K] [Algebra K E]

/-- If the imaginary scalar generates the extension of the base field's absolute inverse different,
the product of the Weil lattice with its conjugate is the relative inverse different. -/
theorem toFractionalIdeal_mul_star_eq_dual
    (hbase : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)).extendedHom E (𝓞 E) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ W.j) :
    (toFractionalIdeal (W.α * star W.α) : FractionalIdeal (𝓞 E)⁰ E) =
      FractionalIdeal.dual (𝓞 K) K 1 := by
  have h := W.spanSingleton_mul_toFractionalIdeal
  rw [FractionalIdeal.dual_eq_dual_mul_dual ℤ ℚ K (𝓞 K) (𝓞 E) E, hbase,
    mul_comm (FractionalIdeal.dual (𝓞 K) K _)] at h
  exact mul_left_cancel₀ (by simpa using W.j_ne_zero) h

/-- The relative trace of `x * star y`, for `x` and `y` in the Weil lattice `E ∩ α Ô`,
is a base integer when the imaginary scalar generates the extended absolute inverse different
of the base. -/
theorem isIntegral_trace_mul_star_of_mem_weil_lattice
    (hbase : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)).extendedHom E (𝓞 E) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ W.j)
    {x y : E} (hx : x ∈ (toFractionalIdeal W.α : FractionalIdeal (𝓞 E)⁰ E))
    (hy : y ∈ (toFractionalIdeal W.α : FractionalIdeal (𝓞 E)⁰ E)) :
    IsIntegral ℤ (Algebra.trace K E (x * star y)) := by
  let : FiniteDimensional K E := FiniteDimensional.right ℚ K E
  have hxy := FractionalIdeal.mul_mem_mul hx (star_mem_toFractionalIdeal_iff.2 hy)
  rw [← Units.val_mul, ← map_mul, W.toFractionalIdeal_mul_star_eq_dual hbase] at hxy
  obtain ⟨a, ha⟩ := FractionalIdeal.trace_mem_range_of_mem_dual_one hxy
  exact ha ▸ a.isIntegral_coe

end RelativeTrace

/-- The character `ψ₀(z) = ψ_f(t z)` of the finite adeles, where `t = j α (conj α)`. -/
def selfDualAddChar : AddChar (FiniteAdeleRing (𝓞 E) E) Circle :=
  (finiteAdeleAddChar E).mulShift (W.scaleIdele : _)

/-- The defining formula `ψ₀(z) = ψ_f(t z)`, where `t = j α (conj α)`
(`TauCeti.WeilData.coe_scaleIdele`). -/
theorem selfDualAddChar_apply (z : FiniteAdeleRing (𝓞 E) E) :
    W.selfDualAddChar z = finiteAdeleAddChar E (W.scaleIdele * z) :=
  (rfl)

/-- The self-dual character `ψ₀` is locally constant. -/
theorem isLocallyConstant_selfDualAddChar : IsLocallyConstant W.selfDualAddChar := by
  change IsLocallyConstant fun z ↦ W.selfDualAddChar z -- eta-expand for `simp`
  simp only [selfDualAddChar_apply]
  exact isLocallyConstant_finiteAdeleAddChar.comp_continuous (continuous_const.mul continuous_id)

/-- `t = j α (conj α)` is purely imaginary: `conj t = −t`. -/
theorem star_coe_scaleIdele :
    star (W.scaleIdele : FiniteAdeleRing (𝓞 E) E) = -W.scaleIdele := by
  rw [coe_scaleIdele, star_mul, star_mul, star_star, ← algebraMap_star_comm, W.star_j, map_neg]
  ring

/-- `t⁻¹` is purely imaginary too: `conj t⁻¹ = −t⁻¹`. -/
theorem star_coe_scaleIdele_inv :
    star (↑W.scaleIdele⁻¹ : FiniteAdeleRing (𝓞 E) E) = -↑W.scaleIdele⁻¹ := by
  have h : star W.scaleIdele = -W.scaleIdele := Units.ext W.star_coe_scaleIdele
  rw [← Units.coe_star_inv, h, inv_neg, Units.val_neg]

/-- `ψ₀` is trivial on the elements `z + conj z`: `t = j α (conj α)` is purely imaginary, so
`t (z + conj z)` is purely imaginary, and `ψ_f` is trivial on purely imaginary finite adeles. -/
theorem selfDualAddChar_add_star (z : FiniteAdeleRing (𝓞 E) E) :
    W.selfDualAddChar (z + star z) = 1 := by
  rw [selfDualAddChar_apply]
  refine GlobalNumberFields.finiteAdeleAddChar_eq_one_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_mul, star_add, star_star, W.star_coe_scaleIdele]
  ring

/-- `ψ₀` is continuous. -/
@[fun_prop, continuity]
theorem continuous_selfDualAddChar : Continuous W.selfDualAddChar :=
  continuous_finiteAdeleAddChar.comp (continuous_const.mul continuous_id)

/-- **`Ô` is self-dual for `ψ₀`**: a finite adele `z` is integral exactly when `ψ₀(z u) = 1` for
every `u ∈ Ô`, because `t = j α (conj α)` generates the inverse different. -/
theorem forall_selfDualAddChar_mul_eq_one_iff (z : FiniteAdeleRing (𝓞 E) E) :
    (∀ u ∈ integralAdeles (𝓞 E) E, W.selfDualAddChar (z * u) = 1) ↔
      z ∈ integralAdeles (𝓞 E) E := by
  simp_rw [selfDualAddChar_apply, ← mul_assoc]
  rw [forall_finiteAdeleAddChar_mul_eq_one_iff,
    mem_finiteAdelicIdeal_iff W.scaleIdele W.toFractionalIdeal_scaleIdele,
    Units.inv_mul_cancel_left]

/-- **A finite adele preserving the kernel of `ψ₀` is a unit**: if `ψ₀(c z) = 1` exactly when
`ψ₀(z) = 1`, for every finite adele `z`, then `c` is a unit. -/
theorem isUnit_of_forall_selfDualAddChar_mul_eq_one_iff {c : FiniteAdeleRing (𝓞 E) E}
    (h : ∀ z, W.selfDualAddChar (c * z) = 1 ↔ W.selfDualAddChar z = 1) : IsUnit c := by
  refine FiniteAdeleRing.isUnit_of_forall_mul_mem_integralAdeles_iff fun z ↦ ?_
  rw [← W.forall_selfDualAddChar_mul_eq_one_iff, ← W.forall_selfDualAddChar_mul_eq_one_iff]
  simp_rw [mul_assoc c, h]

/-- **The scaling of `ψ₀` forces a unit**: if a ring endomorphism `σ` of `ℂ` satisfies
`σ(ψ₀(z)) = ψ₀(b * star b * z)` for every finite adele `z`, then `b` is a unit. -/
theorem isUnit_of_forall_map_selfDualAddChar_eq {σ : ℂ →+* ℂ} {b : FiniteAdeleRing (𝓞 E) E}
    (h : ∀ z, σ (W.selfDualAddChar z) = W.selfDualAddChar (b * star b * z)) : IsUnit b :=
  -- `ψ₀` and `z ↦ ψ₀(b * star b * z)` have the same kernel, as `σ` is injective
  isUnit_of_mul_isUnit_left (y := star b) <| W.isUnit_of_forall_selfDualAddChar_mul_eq_one_iff
    fun z ↦ by
      rw [← Circle.coe_inj, ← h, Circle.coe_one, map_eq_one_iff σ σ.injective,
        Circle.coe_eq_one]

/-- Scaling the self-dual character forces every component of `b * star b` to be a local unit. -/
theorem valued_mul_star_eq_one_of_forall_map_selfDualAddChar_eq {σ : ℂ →+* ℂ} {b : 𝔸ᶠ[E]}
    (h : ∀ z, σ (W.selfDualAddChar z) = W.selfDualAddChar (b * star b * z)) :
    ∀ w, Valued.v ((b * star b) w) = 1 := by
  obtain ⟨hc, a, ha⟩ := exists_isUnit_of_forall_mul_mem_integralAdeles_iff
    (c := b * star b) fun z ↦ by
      rw [← W.forall_selfDualAddChar_mul_eq_one_iff, ← W.forall_selfDualAddChar_mul_eq_one_iff]
      simp_rw [mul_assoc (b * star b), ← Circle.coe_eq_one, ← h,
        map_eq_one_iff σ σ.injective]
  let v : 𝔸ᶠ[E]ˣ := Units.map (integralAdeles (𝓞 E) E).val.toRingHom a
  have hv : v ∈ integralUnits (𝓞 E) E := by
    rw [← range_units_map_val_eq_integralUnits]
    exact ⟨a, rfl⟩
  have hvb : (v : 𝔸ᶠ[E]) = b * star b := by
    unfold v
    rw [Units.coe_map]
    exact congrArg Subtype.val ha
  rw [← hvb]
  exact mem_integralUnits_iff.mp hv

/-- **`ψ₀` separates the finite adeles.** A nonzero finite adele `x` has a multiple `c x` with
`ψ₀(c x) ≠ 1`, since `Ô` is self-dual for `ψ₀`. -/
theorem exists_selfDualAddChar_mul_ne_one {x : FiniteAdeleRing (𝓞 E) E} (hx : x ≠ 0) :
    ∃ c : FiniteAdeleRing (𝓞 E) E, W.selfDualAddChar (c * x) ≠ 1 := by
  by_contra! h
  refine hx <| eq_zero_of_forall_algebraMap_mul_mem_integralAdeles fun ξ ↦
    (W.forall_selfDualAddChar_mul_eq_one_iff _).1 fun u _ ↦ ?_
  rw [mul_comm, ← mul_assoc]
  exact h _

/-- `ψ₀` is trivial on `Ô`, which is self-dual for it. -/
theorem selfDualAddChar_eq_one_of_mem {z : FiniteAdeleRing (𝓞 E) E}
    (hz : z ∈ integralAdeles (𝓞 E) E) : W.selfDualAddChar z = 1 := by
  simpa using (W.forall_selfDualAddChar_mul_eq_one_iff 1).2 (one_mem _) z hz

/-- `ψ₀(conj z) = ψ₀(−z)`, since `ψ_f` is invariant under conjugation and `conj t = −t`. -/
theorem selfDualAddChar_star (z : FiniteAdeleRing (𝓞 E) E) :
    W.selfDualAddChar (star z) = W.selfDualAddChar (-z) := by
  rw [selfDualAddChar_apply, selfDualAddChar_apply, ← finiteAdeleAddChar_star, star_mul,
    star_star, star_coe_scaleIdele, mul_neg, mul_neg, mul_comm]

/-- `ψ₀(w − conj w) = ψ₀(w)²`. -/
theorem selfDualAddChar_sub_star (w : FiniteAdeleRing (𝓞 E) E) :
    W.selfDualAddChar (w - star w) = W.selfDualAddChar w ^ 2 := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, ← star_neg, selfDualAddChar_star, neg_neg, sq]

/-- **Halving under `ψ₀`**: `ψ₀(½ x z)² = ψ₀(x z)` for `x ∈ E`. -/
theorem selfDualAddChar_algebraMap_div_two_mul_sq (x : E) (z : FiniteAdeleRing (𝓞 E) E) :
    W.selfDualAddChar (algebraMap E _ (x / 2) * z) ^ 2 =
      W.selfDualAddChar (algebraMap E _ x * z) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc,
    ← map_ofNat (algebraMap E (FiniteAdeleRing (𝓞 E) E)) 2, ← map_mul,
    mul_div_cancel₀ _ two_ne_zero]

/-! ### The real scales and the Hecke character `χ_𝔸` -/

/-- The real scale `κ_w = (2π Im Φ_w(j))^{−1/2}` at an infinite place `w`. -/
def realScale (w : InfinitePlace E) : ℝ := (2 * π * (Φ.embedding w W.j).im) ^ (-(2⁻¹ : ℝ))

/-- `κ_w = (2π |j|_w)^{−1/2}`. -/
theorem realScale_eq (w : InfinitePlace E) :
    W.realScale w = (2 * π * w W.j) ^ (-(2⁻¹ : ℝ)) := by
  rw [realScale, im_embedding_j]

/-- The real scales are positive. -/
theorem realScale_pos (w : InfinitePlace E) : 0 < W.realScale w := by
  rw [realScale_eq]
  exact Real.rpow_pos_of_pos (by have := W.apply_j_pos w; positivity) _

/-- `κ_w² = (2π |j|_w)⁻¹`. -/
theorem realScale_sq (w : InfinitePlace E) : W.realScale w ^ 2 = (2 * π * w W.j)⁻¹ := by
  have h : 0 < 2 * π * w W.j := by have := W.apply_j_pos w; positivity
  rw [realScale_eq, ← Real.rpow_natCast, ← Real.rpow_mul h.le]
  norm_num [Real.rpow_neg_one]

/-- The inverse real scale is `√(2π |j|_w)`. -/
theorem inv_realScale (w : InfinitePlace E) : (W.realScale w)⁻¹ = √(2 * π * w W.j) := by
  rw [realScale_eq, Real.rpow_neg (by positivity), inv_inv, Real.sqrt_eq_rpow]
  norm_num

/-- `|j|_w κ_w² = (2π)⁻¹`: the real scales normalise the infinite datum. -/
theorem apply_j_mul_realScale_sq (w : InfinitePlace E) :
    w W.j * W.realScale w ^ 2 = (2 * π)⁻¹ := by
  have := (W.apply_j_pos w).ne'
  rw [realScale_sq]
  field_simp

/-- The real scales are nonzero, as complex numbers. -/
theorem ofReal_realScale_ne_zero (w : InfinitePlace E) : (W.realScale w : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (W.realScale_pos w).ne'

/-- The Hecke character `χ_𝔸(x) = υ(x) |x|^{−1/2}`. -/
def adelicChar : HeckeCharacter E := W.υ * HeckeCharacter.normPow E (-(2⁻¹ : ℂ))

/-- The defining formula `χ_𝔸 = υ |·|^{−1/2}`. -/
theorem adelicChar_def : W.adelicChar = W.υ * HeckeCharacter.normPow E (-(2⁻¹ : ℂ)) := (rfl)

/-- The defining formula `χ_𝔸(x) = υ(x) |x|^{−1/2}`. -/
@[simp]
theorem adelicChar_apply (c : IdeleClassGroup (𝓞 E) E) :
    (W.adelicChar c : ℂ) = W.υ c * (((ideleClassNorm c : NNReal) : ℝ) : ℂ) ^ (-(2⁻¹ : ℂ)) := by
  simp [adelicChar]

/-- `|χ_𝔸(x)| = |x|^{−1/2}`. -/
theorem norm_adelicChar_apply (c : IdeleClassGroup (𝓞 E) E) :
    ‖(W.adelicChar c : ℂ)‖ = ((ideleClassNorm c : NNReal) : ℝ) ^ (-(2⁻¹ : ℝ)) := by
  rw [adelicChar, _root_.mul_apply, Units.val_mul, norm_mul,
    W.isSplitting.norm_apply, one_mul, HeckeCharacter.norm_normPow_apply]
  simp

/-! ### The character `χ_𝔸` on finite ideles -/

open NumberField.FiniteAdeleRing

/-- **`χ_𝔸` on finite ideles.** At the idele with finite part `x` and infinite part `1`,
`χ_𝔸(x) = υ(x) [x]^{1/2}`, where `[x] = |x|⁻¹` is the generalised index of `x`. -/
theorem finitePart_adelicChar_apply (x : 𝔸ᶠ[E]ˣ) :
    (W.adelicChar.finitePart x : ℂ) =
      W.υ.finitePart x * ((genIndex E (x : 𝔸ᶠ[E]) : ℝ) ^ (2⁻¹ : ℝ) : ℝ) :=
  W.υ.finitePart_mul_normPow_neg_half_apply x

/-- `χ_𝔸` is trivial at the ideles with finite part a unit of `Ô` and infinite part `1`. -/
theorem integralUnits_le_ker_finitePart_adelicChar :
    integralUnits (𝓞 E) E ≤ W.adelicChar.finitePart.toMonoidHom.ker :=
  W.isSplitting.integralUnits_le_ker_finitePart_mul_normPow _

/-- `χ_𝔸(x) = 1` for a unit `x` of `Ô`, as a finite idele with infinite part `1`. -/
theorem finitePart_adelicChar_eq_one_of_mem_integralUnits {x : 𝔸ᶠ[E]ˣ}
    (hx : x ∈ integralUnits (𝓞 E) E) :
    W.adelicChar.finitePart x = 1 :=
  MonoidHom.mem_ker.1 (W.integralUnits_le_ker_finitePart_adelicChar hx)

/-- `|χ_𝔸(x)|² = [x]` on finite ideles. -/
theorem norm_finitePart_adelicChar_sq (x : 𝔸ᶠ[E]ˣ) :
    ‖(W.adelicChar.finitePart x : ℂ)‖ ^ 2 = genIndex E (x : 𝔸ᶠ[E]) :=
  W.isSplitting.norm_finitePart_mul_normPow_neg_half_sq x

/-- `χ_𝔸(conj x) = conj χ_𝔸(x)` on finite ideles. It is a pre-order `simp` lemma so that it
fires before `TauCeti.GlobalNumberFields.HeckeCharacter.finitePart_apply` unfolds its left-hand
side. -/
@[simp↓]
theorem finitePart_adelicChar_star (x : 𝔸ᶠ[E]ˣ) :
    (W.adelicChar.finitePart (star x) : ℂ) = conj (W.adelicChar.finitePart x : ℂ) := by
  rw [adelicChar, W.isSplitting.finitePart_mul_normPow_star, map_neg, map_inv₀, map_ofNat]

/-- `conj χ_𝔸(x) · (υ |·|^{1/2})(x) = 1` on finite ideles. -/
theorem conj_finitePart_adelicChar_mul_finitePart (x : 𝔸ᶠ[E]ˣ) :
    conj (W.adelicChar.finitePart x : ℂ) *
      ((W.υ * HeckeCharacter.normPow E 2⁻¹).finitePart x : ℂ) = 1 := by
  have hnorm : (HeckeCharacter.normPow E 2⁻¹).finitePart (star x) =
      (HeckeCharacter.normPow E 2⁻¹).finitePart x :=
    Units.ext (by rw [HeckeCharacter.finitePart_normPow_apply,
      HeckeCharacter.finitePart_normPow_apply, Units.coe_star, IsCMField.genIndex_star])
  rw [← W.finitePart_adelicChar_star, ← Units.val_mul, Units.val_eq_one]
  simp only [adelicChar_def, map_mul, HeckeCharacter.normPow_neg, map_inv, _root_.mul_apply,
    inv_apply, W.isSplitting.finitePart_star_eq_inv, hnorm]
  rw [mul_mul_mul_comm, inv_mul_cancel, inv_mul_cancel, mul_one]

/-! ### The adelic vacuum and the semicharacter -/

variable {n : Type*} [Fintype n]

open scoped Classical in
/-- The **adelic vacuum** on `𝔸^n`: `exp(−π Σ_{i,w} Im Φ_w(j) |x_{i,w}|²) · ψ_f(−¼ x_f* x_f)` if the
finite part `x_f` lies in `α Ô^n`, and `0` otherwise, where `Im Φ_w(j) = |j|_w`
(`TauCeti.WeilData.im_embedding_j`) and `x_f* x_f = Σ_i conj x_{i,f} x_{i,f}`. -/
def vacuum (x : n → AdeleRing (𝓞 E) E) : ℂ :=
  Real.exp (-(π * ∑ i, ∑ w : InfinitePlace E, w W.j * ‖(x i).1 w‖ ^ 2)) *
    if ∀ i, W.α⁻¹ • (x i).2 ∈ integralAdeles (𝓞 E) E then
      (finiteAdeleAddChar E (algebraMap E _ (-4⁻¹) * ∑ i, star (x i).2 * (x i).2) : ℂ)
    else 0

/-- The vacuum on `𝔸_∞^n × α Ô^n`. -/
theorem vacuum_of_forall_mem {x : n → AdeleRing (𝓞 E) E}
    (hx : ∀ i, W.α⁻¹ • (x i).2 ∈ integralAdeles (𝓞 E) E) :
    W.vacuum x = Real.exp (-(π * ∑ i, ∑ w : InfinitePlace E, w W.j * ‖(x i).1 w‖ ^ 2)) *
      (finiteAdeleAddChar E (algebraMap E _ (-4⁻¹) * ∑ i, star (x i).2 * (x i).2) : ℂ) := by
  simp only [vacuum, hx, implies_true, ↓reduceIte]

/-- The vacuum vanishes off `𝔸_∞^n × α Ô^n`. -/
theorem vacuum_of_not_forall_mem {x : n → AdeleRing (𝓞 E) E}
    (hx : ¬∀ i, W.α⁻¹ • (x i).2 ∈ integralAdeles (𝓞 E) E) :
    W.vacuum x = 0 := by
  simp only [vacuum, hx, ↓reduceIte, mul_zero]

/-- On `𝔸_∞^n × α Ô^n` the vacuum has the absolute value of a Gaussian. -/
theorem norm_vacuum_of_forall_mem {x : n → AdeleRing (𝓞 E) E}
    (hx : ∀ i, W.α⁻¹ • (x i).2 ∈ integralAdeles (𝓞 E) E) :
    ‖W.vacuum x‖ = Real.exp (-(π * ∑ i, ∑ w : InfinitePlace E, w W.j * ‖(x i).1 w‖ ^ 2)) := by
  rw [W.vacuum_of_forall_mem hx, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- The vacuum takes the value `1` at `0`. -/
@[simp]
theorem vacuum_zero : W.vacuum (0 : n → AdeleRing (𝓞 E) E) = 1 := by
  rw [W.vacuum_of_forall_mem fun i ↦ by simp]
  simp

/-- The vacuum is continuous: `α Ô^n` is open and closed. -/
@[fun_prop, continuity]
theorem continuous_vacuum : Continuous (W.vacuum (n := n)) := by
  classical
  -- the set of the `x` with `x_f ∈ α Ô^n` is open and closed, so the cut-off is continuous
  have hS : IsClopen
      {x : n → AdeleRing (𝓞 E) E | ∀ i, W.α⁻¹ • (x i).2 ∈ integralAdeles (𝓞 E) E} := by
    simp only [Set.ofPred_forall]
    refine isClopen_iInter_of_finite fun i ↦ ?_
    have hc : Continuous fun x : n → AdeleRing (𝓞 E) E ↦ W.α⁻¹ • (x i).2 := by fun_prop
    exact ⟨(isClosed_integralAdeles (𝓞 E) E).preimage hc,
      (isOpen_integralAdeles (𝓞 E) E).preimage hc⟩
  unfold vacuum
  refine Continuous.mul (by fun_prop) (Continuous.if (fun a ha ↦ ?_) ?_ continuous_const)
  · rw [hS.frontier_eq] at ha
    exact ha.elim
  exact continuous_subtypeVal.comp (continuous_finiteAdeleAddChar.comp (by fun_prop))

/-- The **semicharacter** `semi(z) = ψ₀(½ c₀ z* z)` on `𝔸_f^n`, where `z* z = Σ_i conj z_i z_i`. -/
def semichar (z : n → FiniteAdeleRing (𝓞 E) E) : Circle :=
  W.selfDualAddChar (algebraMap E _ (W.traceOne / 2) * ∑ i, star (z i) * z i)

/-- The defining formula `semi(z) = ψ₀(½ c₀ z* z)`. -/
theorem semichar_apply (z : n → FiniteAdeleRing (𝓞 E) E) :
    W.semichar z = W.selfDualAddChar (algebraMap E _ (W.traceOne / 2) * ∑ i, star (z i) * z i) :=
  (rfl)

/-- The semicharacter `semi(z) = ψ₀(½ c₀ z* z)` is locally constant. -/
theorem isLocallyConstant_semichar : IsLocallyConstant (W.semichar (n := n)) := by
  change IsLocallyConstant fun z ↦ W.semichar z -- eta-expand for `simp`
  simp only [semichar_apply]
  exact W.isLocallyConstant_selfDualAddChar.comp_continuous (by fun_prop)

/-- **The semicharacter as a value of `ψ_f`**: `semi(z) = ψ_f(−¼ (α z)* (α z))` for every
`z ∈ 𝔸_f^n`. Indeed `½ j c₀ = (j − 1)/4`, and `ψ_f` is trivial on the skew-adjoint finite adele
`¼ j (α z)* (α z)`. -/
theorem semichar_eq_finiteAdeleAddChar (z : n → 𝔸ᶠ[E]) :
    W.semichar z =
      finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] (-4⁻¹) * ∑ i, star (W.α • z i) * (W.α • z i)) := by
  set S := ∑ i, star (z i) * z i
  have hS : IsSelfAdjoint S :=
    isSelfAdjoint_sum Finset.univ fun i _ ↦ IsSelfAdjoint.star_mul_self (z i)
  set a : 𝔸ᶠ[E] := (W.α : 𝔸ᶠ[E])
  have hαz : ∑ i, star (W.α • z i) * (W.α • z i) = a * star a * S := by
    simpa only [dotProduct, Pi.star_apply, Pi.smul_apply, Units.smul_def] using
      Matrix.star_smul_dotProduct_smul a z z
  -- `j c₀ / 2 = j / 4 - 1 / 4` in `E`
  have hj : W.j * (W.traceOne / 2) = W.j / 4 + -4⁻¹ := by
    rw [traceOne_def]
    field_simp [W.j_ne_zero]
    ring
  have hsplit : (W.scaleIdele : 𝔸ᶠ[E]) * (algebraMap E 𝔸ᶠ[E] (W.traceOne / 2) * S) =
      algebraMap E 𝔸ᶠ[E] (W.j / 4) * (a * star a * S) +
        algebraMap E 𝔸ᶠ[E] (-4⁻¹) * (a * star a * S) := by
    rw [← add_mul, ← map_add, ← hj, map_mul, coe_scaleIdele]
    ring
  have hquad : IsSelfAdjoint (a * star a * S) := (IsSelfAdjoint.mul_star_self a).mul hS
  have hj4 : W.j / 4 ∈ skewAdjoint E := by
    simpa [smul_eq_mul, div_eq_mul_inv] using
      (IsSelfAdjoint.ofNat (R := E) 4).inv₀.smul_mem_skewAdjoint W.star_j
  have hskew : algebraMap E 𝔸ᶠ[E] (W.j / 4) * (a * star a * S) ∈ skewAdjoint 𝔸ᶠ[E] := by
    simpa [Algebra.smul_def] using hquad.smul_mem_skewAdjoint hj4
  rw [semichar_apply, selfDualAddChar_apply, hsplit, AddChar.map_add_eq_mul,
    finiteAdeleAddChar_eq_one_of_mem_skewAdjoint hskew, one_mul, hαz]

/-- The semicharacter takes the value `1` at `0`. -/
@[simp]
theorem semichar_zero : W.semichar (0 : n → FiniteAdeleRing (𝓞 E) E) = 1 := by
  simp [semichar]

/-- The semicharacter of a join is the product of the semicharacters. -/
theorem semichar_sumElim_comp_symm {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {e : n₁ ⊕ n₂ ≃ n} (z₁ : n₁ → 𝔸ᶠ[E]) (z₂ : n₂ → 𝔸ᶠ[E]) :
    W.semichar (Sum.elim z₁ z₂ ∘ e.symm) = W.semichar z₁ * W.semichar z₂ := by
  simp only [semichar_apply, ← AddChar.map_add_eq_mul, ← mul_add, Function.comp_apply]
  rw [Equiv.sum_comp e.symm fun i ↦ star (Sum.elim z₁ z₂ i) * Sum.elim z₁ z₂ i]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- The semicharacter is continuous. -/
@[fun_prop, continuity]
theorem continuous_semichar : Continuous (W.semichar (n := n)) :=
  (W.continuous_selfDualAddChar.comp (by fun_prop)).congr fun z ↦ (W.semichar_apply z).symm

/-- `ψ₀(½ c₀ z)² = ψ₀(c₀ z) = 1` for `z ∈ Ô`, as `c₀` is integral. -/
theorem selfDualAddChar_traceOne_div_two_mul_sq_of_mem {z : FiniteAdeleRing (𝓞 E) E}
    (hz : z ∈ integralAdeles (𝓞 E) E) :
    W.selfDualAddChar (algebraMap E _ (W.traceOne / 2) * z) ^ 2 = 1 := by
  rw [selfDualAddChar_algebraMap_div_two_mul_sq]
  exact W.selfDualAddChar_eq_one_of_mem (mul_mem W.algebraMap_traceOne_mem_integralAdeles hz)

/-- On `Ôⁿ` the semicharacter takes the values `±1`: `semi(z)² = ψ₀(c₀ z* z) = 1`. -/
theorem semichar_sq_of_forall_mem {z : n → FiniteAdeleRing (𝓞 E) E}
    (hz : ∀ i, z i ∈ integralAdeles (𝓞 E) E) : W.semichar z ^ 2 = 1 :=
  W.selfDualAddChar_traceOne_div_two_mul_sq_of_mem
    (dotProduct_mem (forall_star_apply_mem_integralAdeles_iff.2 hz) hz)

/-- **The semicharacter law** on `Ôⁿ`: `semi(a + b) = semi(a) semi(b) ψ₀(½ b* a)` for integral
vectors `a` and `b`. -/
theorem semichar_add_of_forall_mem {a b : n → FiniteAdeleRing (𝓞 E) E}
    (ha : ∀ i, a i ∈ integralAdeles (𝓞 E) E) (hb : ∀ i, b i ∈ integralAdeles (𝓞 E) E) :
    W.semichar (a + b) =
      W.semichar a * W.semichar b * W.selfDualAddChar (algebraMap E _ 2⁻¹ * (star b ⬝ᵥ a)) := by
  -- With `u = b* a`, `(a + b)* (a + b) = a* a + b* b + (u + conj u)`, and for `c = ½ c₀` the
  -- quotient of `ψ₀(c (u + conj u))` by `ψ₀(½ u)` is `ψ₀(w − conj w) = ψ₀(w)²` with
  -- `w = c conj u`, because `c − ½ = −conj c`; it is `1` because `u` is integral.
  set u := star b ⬝ᵥ a
  set c := algebraMap E (FiniteAdeleRing (𝓞 E) E) (W.traceOne / 2)
  have hu : u ∈ integralAdeles (𝓞 E) E :=
    dotProduct_mem (forall_star_apply_mem_integralAdeles_iff.2 hb) ha
  have hstar : star u = ∑ i, star (a i) * b i := by
    simp only [u, dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
  have hsum : ∑ i, star ((a + b) i) * (a + b) i =
      ∑ i, star (a i) * a i + ∑ i, star (b i) * b i + (u + star u) := by
    rw [hstar]
    simp only [u, dotProduct, Pi.add_apply, Pi.star_apply, star_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hc : c - algebraMap E _ 2⁻¹ = -star c := by
    rw [← algebraMap_star_comm, ← map_sub, ← map_neg, star_div₀, star_ofNat]
    congr 1
    linear_combination (2⁻¹ : E) * W.traceOne_add_star
  have hw : W.selfDualAddChar (c * star u - star (c * star u)) = 1 := by
    rw [selfDualAddChar_sub_star]
    exact W.selfDualAddChar_traceOne_div_two_mul_sq_of_mem (star_mem_integralAdeles_iff.2 hu)
  have hsplit : c * (u + star u) =
      algebraMap E _ 2⁻¹ * u + (c * star u - star (c * star u)) := by
    rw [star_mul, star_star, mul_comm u (star c)]
    linear_combination u * hc
  rw [semichar_apply, semichar_apply, semichar_apply, hsum, mul_add, mul_add, hsplit]
  simp only [AddChar.map_add_eq_mul, hw, mul_one]

/-- **`Ôⁿ` is self-dual for `ψ₀`**: a vector `y` lies in `Ôⁿ` exactly when `ψ₀(y* z) = 1` for
every `z ∈ Ôⁿ`. -/
theorem forall_selfDualAddChar_star_dotProduct_eq_one_iff (y : n → FiniteAdeleRing (𝓞 E) E) :
    (∀ z ∈ piIntegralAdeles (𝓞 E) E n, W.selfDualAddChar (star y ⬝ᵥ z) = 1) ↔
      y ∈ piIntegralAdeles (𝓞 E) E n := by
  classical
  rw [mem_piIntegralAdeles]
  refine ⟨fun h i ↦ ?_, fun hy z hz ↦ W.selfDualAddChar_eq_one_of_mem
    (dotProduct_mem (forall_star_apply_mem_integralAdeles_iff.2 hy) (mem_piIntegralAdeles.1 hz))⟩
  -- test on the vectors `u eᵢ`, `u ∈ Ô`
  rw [← star_mem_integralAdeles_iff, ← W.forall_selfDualAddChar_mul_eq_one_iff]
  intro u hu
  have hz : (Pi.single i u : n → FiniteAdeleRing (𝓞 E) E) ∈ piIntegralAdeles (𝓞 E) E n :=
    mem_piIntegralAdeles.2 fun k ↦ by
      by_cases hk : k = i <;> simp [hk, hu]
  simpa only [dotProduct_single, Pi.star_apply] using h _ hz

/-- **`υ` on the infinite and the finite part.** At the idele with infinite part `a` and finite
part `b`, `υ` is the product over the infinite places `w` of the phases `Φ_w(a_w) / |a_w|` times
the finite restriction `υ_f(b)`. -/
theorem upsilon_ofInfiniteIdele_mul_ofFiniteIdele (a : (InfiniteAdeleRing E)ˣ)
    (b : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    (W.υ (IdeleGroup.ofInfiniteIdele (𝓞 E) E a * IdeleGroup.ofFiniteIdele (𝓞 E) E b) : ℂ) =
      (∏ w : InfinitePlace E, Φ.completionEmbedding w
          (w.ideleInfiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 E) E a)) /
        ‖(w.ideleInfiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 E) E a) : w.Completion)‖) *
        W.υ.finitePart b := by
  rw [map_mul, Units.val_mul, W.isSplitting.apply_of_mem_integralUnits _
    (by rw [IdeleGroup.toFiniteIdele_ofInfiniteIdele]; exact one_mem _),
    CMType.coe_idelePhase_apply, GlobalNumberFields.HeckeCharacter.finitePart_apply]

end WeilData

end TauCeti

namespace TauCeti.WeilData

open scoped WithZero

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (D : WeilData Φ)

/-! ### Frobenius values -/

/-- The **Frobenius value** `χ(ϖ) q^{m/2}` at a uniformiser `ϖ` of the completion of `E` at a
finite place `w`, for the character `χ(x) = ν(x / conj x) υ(x)^{-m}` of a space of rank `m` with
character `ν` of the norm-one ideles; `q` is the norm of `w`. -/
def frobeniusValue (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) (m : ℕ)
    (w : HeightOneSpectrum (𝓞 E)) (ϖ : {u : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (u : w.adicCompletion E)}) :
    ℂ :=
  (ν (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w ϖ.val)) : ℂ) *
    ((D.υ.finiteComponent w ϖ.val : ℂˣ) : ℂ)⁻¹ ^ m *
      (Real.sqrt (Nat.card (𝓞 E ⧸ w.asIdeal))) ^ m

/-- The Frobenius value is `ν(ϖ / conj ϖ) υ_w(ϖ)^{-m} q^{m/2}`. -/
theorem frobeniusValue_def (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) (m : ℕ)
    (w : HeightOneSpectrum (𝓞 E)) (ϖ : {u : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (u : w.adicCompletion E)}) :
    D.frobeniusValue ν m w ϖ =
      (ν (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w ϖ.val)) : ℂ) *
        ((D.υ.finiteComponent w ϖ.val : ℂˣ) : ℂ)⁻¹ ^ m *
          (Real.sqrt (Nat.card (𝓞 E ⧸ w.asIdeal))) ^ m :=
  (rfl)

/-- The Frobenius value of the trivial character in rank `n` is `υ_w(ϖ)^{-n} q^{n/2}`. -/
theorem frobeniusValue_one (n : ℕ) (w : HeightOneSpectrum (𝓞 E))
    (ϖ : {u : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (u : w.adicCompletion E)}) :
    D.frobeniusValue 1 n w ϖ =
      ((D.υ.finiteComponent w ϖ.val : ℂˣ) : ℂ)⁻¹ ^ n *
        (Real.sqrt (Nat.card (𝓞 E ⧸ w.asIdeal)) : ℂ) ^ n := by
  rw [D.frobeniusValue_def, _root_.one_apply, Circle.coe_one, one_mul]

/-- A Frobenius value is nonzero: each of its three factors is. -/
theorem frobeniusValue_ne_zero (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) (m : ℕ)
    (w : HeightOneSpectrum (𝓞 E)) (ϖ : {u : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (u : w.adicCompletion E)}) :
    D.frobeniusValue ν m w ϖ ≠ 0 := by
  rw [frobeniusValue_def]
  exact mul_ne_zero (mul_ne_zero (Circle.coe_ne_zero _)
    (pow_ne_zero _ (inv_ne_zero (Units.ne_zero _)))) (pow_ne_zero _ w.sqrt_natCard_quotient_ne_zero)

end TauCeti.WeilData
