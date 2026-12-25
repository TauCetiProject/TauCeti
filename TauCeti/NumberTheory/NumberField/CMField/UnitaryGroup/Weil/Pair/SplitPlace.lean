/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
public import TauCeti.LinearAlgebra.Matrix.Residue.Kernel
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent.Kronecker
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel.WeightedSum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.WeilAction
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Determinant

/-!
# The Weil representation of a pair at a split place, and its Hecke polynomials

Let `E` be a CM field with Weil data, containing a primitive fourth and a primitive seventh root of
unity, and let `ω_{a,b}` be the Weil representation of a pair `G(s) × G(s')` of unitary groups of
ranks `n` and `n'` (`TauCeti.WeilData.pairWeilRep`). Let `w` be a split finite place, of norm `q`,
and `f` a vector of the space of data which is a vacuum at `w`, that is `P^{w} f = f`.

Through `ι_w`, the groups `GL_n(E_w)` and `GL_{n'}(E_w)` act on `f` by moving a name: `(g, h)` sends
`f` to a character value times the vector named by the indicator of the `n' × n` matrices `x` with
`h⁻¹ x_w g` integral. The Hecke polynomials of the two groups at `f` are weighted sums of such
vectors over the subspaces of `𝔽_w^{n'}` and of `𝔽_w^n`. Suppose that `n ≤ n'` and that the
characters `x ↦ a(x / conj x)` and `x ↦ b(x / conj x)` are unramified at `w`, and let `α` and `β` be
the Frobenius values of the pair for `a` and `b`. By the `q`-binomial theorem, the polynomial of the
second group at `X / α` is `(X; q)_{n' - n}` times the polynomial of the first group at
`X q ^ (n' - n) / β`. This is the relation of Satake parameters of the unramified theta
correspondence at a split place, as an identity on the vectors fixed by `P^{w}`.

## Main definitions

* `TauCeti.WeilData.splitPlaceCharacter`: the character of `E_wˣ` by which the determinants act.
* `TauCeti.WeilData.splitPlaceBoxIndicator`: the indicator of the `x` with `h⁻¹ x_w g` integral.

## Main results

* `TauCeti.WeilData.pairWeilRep_ofSplitPlace`: the action of `(ι_w(g), ι_w(h))` on `f`.
* `TauCeti.WeilData.sum_submodule_smul_pairWeilRep_ofSplitPlace`: the identity of the two Hecke
  polynomials at `f`, as sums over subspaces.
* `TauCeti.WeilData.splitPlaceCharacter_eq_frobeniusValue`: the value of the character at a
  uniformizer.

## Attribution

Adapted from `New.SiegelWeil.pairWeil_ofSplitPlace`,
`New.SiegelWeil.sum_heckePolyCoeff_smul_pairWeil` and `New.SiegelWeil.heckePolyOp_pairWeilTarget` in
`src/Lib/Weil/Unramified/HeckeTransfer.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC).

## References

* S. Rallis, *Langlands' functoriality and the Weil representation*, Amer. J. Math. 104 (1982),
  469–515.
* A. Mínguez, *Correspondance de Howe explicite : paires duales de type II*, Ann. Sci. Éc. Norm.
  Supér. 41 (2008), 717–741.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open HeckeRing.GLn IsLocalRing Matrix Matrix.GeneralLinearGroup Module
open NumberField NumberField.FiniteAdeleRing NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped ComplexConjugate Kronecker NumberField NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  {w : HeightOneSpectrum (𝓞 E)}

/-- The **character at a finite place `w` of a pair**: for an automorphic character `a` of `U(1)`
and the rank `m` of the other space, the product of the components at `w` of the Hecke character
`x ↦ a(x / conj x)` and of the `m`-th power of the conjugate of `χ_𝔸 = υ |·| ^ (-1/2)`, the adelic
character of the Weil data (`TauCeti.WeilData.splitPlaceCharacter_apply`). At a uniformizer it is
the Frobenius value (`TauCeti.WeilData.splitPlaceCharacter_eq_frobeniusValue`). -/
def splitPlaceCharacter (a : normOneAutomorphicCharacters E) (m : ℕ) (w : HeightOneSpectrum (𝓞 E)) :
    (w.adicCompletion E)ˣ →* ℂˣ :=
  ((ofNormOneHom a).finiteComponent w).toMonoidHom *
    ((Units.map (starRingEnd ℂ).toMonoidHom).comp (W.adelicChar.finiteComponent w).toMonoidHom) ^ m

/-- The formula `x ↦ a(x / conj x) · conj χ_𝔸(x) ^ m`, where `x` stands for the idele with
component `x` at `w` and `1` elsewhere. -/
theorem splitPlaceCharacter_apply (m : ℕ) (x : (w.adicCompletion E)ˣ) :
    (W.splitPlaceCharacter a m w x : ℂ) =
      a.val (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w x)) *
        conj (W.adelicChar.finitePart (unitsOfAdicCompletion E w x) : ℂ) ^ m := by
  simp only [splitPlaceCharacter, _root_.mul_apply, _root_.pow_apply, MonoidHom.comp_apply,
    ContinuousMonoidHom.coe_toMonoidHom, Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map,
    MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe, ofNormOneHom_apply,
    finiteComponent_ofNormOne_apply, finitePart_unitsOfAdicCompletion]

/-- If `x ↦ a(x / conj x)` is unramified at `w`, so is the character at `w` of the pair, as `χ_𝔸` is
unramified at every finite place. -/
theorem splitPlaceCharacter_unitsMap_eq_one (m : ℕ) (ha : (ofNormOneHom a).conductorExponent w = 0)
    (u : (w.adicCompletionIntegers E)ˣ) :
    W.splitPlaceCharacter a m w (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u) =
      1 := by
  have hv : Valued.v ((Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u :
      (w.adicCompletion E)ˣ) : w.adicCompletion E) = 1 :=
    (Valuation.integer.integers (Valued.v : Valuation (w.adicCompletion E) _)).valuation_unit u
  have hu : unitsOfAdicCompletion E w
      (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u) ∈ integralUnits (𝓞 E) E := by
    rwa [unitsOfAdicCompletion_mem_integralUnits_iff]
  have ha' := ((ofNormOneHom a).conductorExponent_eq_zero_iff w).mp ha _
    ((mem_unitFiltration_zero_adicCompletion_iff w).mpr hv)
  rw [ofNormOneHom_apply, finiteComponent_ofNormOne_apply] at ha'
  ext
  rw [splitPlaceCharacter_apply, ha', W.finitePart_adelicChar_eq_one_of_mem_integralUnits hu]
  simp

/-- **The value at a uniformizer is the Frobenius value**: if `a` has the values of the unitary
character `ν` of the norm-one ideles, the character at `w` of the pair has at a uniformizer `ϖ` the
value `ν(ϖ / conj ϖ) υ_w(ϖ) ^ (-m) q ^ (m / 2)`. -/
theorem splitPlaceCharacter_eq_frobeniusValue
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (hν : ∀ x, (a.val x : ℂ) = ν x) (m : ℕ)
    (ϖ : {u : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ))).IsUniformizer
        (u : w.adicCompletion E)}) :
    (W.splitPlaceCharacter a m w ϖ.val : ℂ) = W.frobeniusValue ν m w ϖ := by
  have hv : Valued.v (ϖ.val : w.adicCompletion E) = WithZero.exp (-1 : ℤ) :=
    isUniformizer_adicCompletion_iff.1 ϖ.property
  have hυ : conj (W.υ.finiteComponent w ϖ.val : ℂ) = (W.υ.finiteComponent w ϖ.val : ℂ)⁻¹ := by
    refine (Complex.inv_eq_conj ?_).symm
    rw [finiteComponent_apply]
    exact W.isSplitting.norm_apply _
  have hq : ((genIndex E (unitsOfAdicCompletion E w ϖ.val : 𝔸ᶠ[E]) : ℝ) ^ (2⁻¹ : ℝ) : ℝ) =
      √(Nat.card (𝓞 E ⧸ w.asIdeal)) := by
    rw [genIndex_unitsOfAdicCompletion, hv, WithZero.log_exp, neg_neg, zpow_one,
      Real.sqrt_eq_rpow, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    norm_num
  rw [splitPlaceCharacter_apply, frobeniusValue_def, hν, W.finitePart_adelicChar_apply,
    finitePart_unitsOfAdicCompletion, hq, map_mul, hυ, Complex.conj_ofReal, mul_pow, mul_assoc]

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

open scoped Classical in
/-- The name of a translate of the vacuum at a split place `w`: for `g ∈ GL_n(E_w)` and
`h ∈ GL_{n'}(E_w)`, the function on finite adelic `n' × n` matrices `x` that is `1` when `h⁻¹ x_w g`
has entries in `𝒪_w`, for the component `x_w` of `x` at `w`, and `0` otherwise. -/
def splitPlaceBoxIndicator (w : HeightOneSpectrum (𝓞 E)) (g : GL n (w.adicCompletion E))
    (h : GL n' (w.adicCompletion E)) (x : n' × n → 𝔸ᶠ[E]) : ℂ :=
  if ∀ i j, (((h⁻¹ : GL n' _) : Matrix n' n' (w.adicCompletion E)) *
      Matrix.of (fun i j ↦ x (i, j) w) * (g : Matrix n n (w.adicCompletion E))) i j ∈
    w.adicCompletionIntegers E then 1 else 0

omit [IsCMField E] in
open scoped Classical in
/-- The defining formula of `TauCeti.WeilData.splitPlaceBoxIndicator`. -/
theorem splitPlaceBoxIndicator_apply (g : GL n (w.adicCompletion E))
    (h : GL n' (w.adicCompletion E)) (x : n' × n → 𝔸ᶠ[E]) :
    splitPlaceBoxIndicator w g h x =
      if ∀ i j, (((h⁻¹ : GL n' _) : Matrix n' n' (w.adicCompletion E)) *
          Matrix.of (fun i j ↦ x (i, j) w) * (g : Matrix n n (w.adicCompletion E))) i j ∈
        w.adicCompletionIntegers E then 1 else 0 :=
  (rfl)

/-- The indicator of the matrices integral at `w`, composed with the inverse of the action
`x ↦ ι_w(h) x ι_w(g)⁻¹`, is `splitPlaceBoxIndicator w g h`. -/
theorem indicator_integralBox_inv_onHom_smul (hw : w.conjPlace ≠ w)
    (g : GL n (w.adicCompletion E)) (h : GL n' (w.adicCompletion E)) (x : n' × n → 𝔸ᶠ[E]) :
    (integralBox (K := E) (ι := n' × n) {w} : Set (n' × n → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ))
        ((adelicUnitaryGroup.finitePart E (pairSigns s' s) (adelicUnitaryGroup.onHom E s s'
          (adelicUnitaryGroup.ofFinite E s (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw g),
            adelicUnitaryGroup.ofFinite E s'
              (finiteAdelicUnitaryGroup.ofSplitPlace E n' w hw h))))⁻¹ • x) =
      splitPlaceBoxIndicator w g h x := by
  classical
  rw [← map_inv, ← map_inv, Prod.inv_mk, ← map_inv, ← map_inv, ← map_inv, ← map_inv,
    splitPlaceBoxIndicator, Set.indicator_apply]
  refine if_congr ?_ rfl rfl
  rw [SetLike.mem_coe, mem_integralBox_iff_forall_mem, Prod.forall]
  refine forall₂_congr fun i j ↦ ?_
  simp only [Set.mem_singleton_iff, forall_eq]
  have hval : ((adelicUnitaryGroup.finitePart E (pairSigns s' s) (adelicUnitaryGroup.onHom E s s'
      (adelicUnitaryGroup.ofFinite E s (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw g⁻¹),
        adelicUnitaryGroup.ofFinite E s'
          (finiteAdelicUnitaryGroup.ofSplitPlace E n' w hw h⁻¹))) • x) (i, j)) w =
      (((h⁻¹ : GL n' _) : Matrix n' n' (w.adicCompletion E)) *
        Matrix.of (fun i j ↦ x (i, j) w) * (g : Matrix n n (w.adicCompletion E))) i j := by
    rw [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec,
      adelicUnitaryGroup.coe_finitePart_onHom_ofFinite, mul_mul_apply_eq_sum_kronecker_transpose]
    rw [← map_inv, inv_inv, mulVec, dotProduct, ← proj_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, proj_apply, kroneckerMap_apply, transpose_apply, of_apply,
      finiteAdelicUnitaryGroup.ofSplitPlace_apply_self, Prod.mk.eta]
  rw [hval]

/-- The action `x ↦ ι_w(h) x ι_w(g)⁻¹` is supported at `w` and `conj w`. -/
private theorem onHom_ofSplitPlace_mem_supportedOn (hw : w.conjPlace ≠ w)
    (g : GL n (w.adicCompletion E)) (h : GL n' (w.adicCompletion E)) :
    adelicUnitaryGroup.finitePart E (pairSigns s' s) (adelicUnitaryGroup.onHom E s s'
        (adelicUnitaryGroup.ofFinite E s (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw g),
          adelicUnitaryGroup.ofFinite E s'
            (finiteAdelicUnitaryGroup.ofSplitPlace E n' w hw h))) ∈
      finiteAdelicUnitaryGroup.supportedOn E (n' × n)
        ({w} ∪ conjPlace ⁻¹' {w} : Set (HeightOneSpectrum (𝓞 E))) := by
  rw [Function.Involutive.singleton_union_preimage conjPlace_conjPlace w,
    finiteAdelicUnitaryGroup.mem_supportedOn_iff]
  intro u hu
  have hg := finiteAdelicUnitaryGroup.mem_supportedOn_iff.1
    (finiteAdelicUnitaryGroup.ofSplitPlace_mem_supportedOn hw g) u hu
  have hh := finiteAdelicUnitaryGroup.mem_supportedOn_iff.1
    (finiteAdelicUnitaryGroup.ofSplitPlace_mem_supportedOn hw h) u hu
  rw [finiteAdelicUnitaryGroup.proj_eq_map] at hg hh ⊢
  rw [adelicUnitaryGroup.coe_finitePart_onHom_ofFinite_eq_kroneckerHom, map_kroneckerHom,
    map_inverseTranspose, hg, hh, map_one, Prod.mk_one_one, map_one]

/-- The function `splitPlaceBoxIndicator w g h` names an operator on the space of data. -/
theorem splitPlaceBoxIndicator_mem_range_schrodingerCombination (hw : w.conjPlace ≠ w)
    (g : GL n (w.adicCompletion E)) (h : GL n' (w.adicCompletion E)) :
    splitPlaceBoxIndicator w g h ∈
      LinearMap.range (W.schrodingerCombination (n := n' × n) {w}) := by
  have hB : IsSchwartzBruhatAbove {w}
      ((integralBox (K := E) (ι := n' × n) {w} : Set (n' × n → 𝔸ᶠ[E])).indicator
        fun _ ↦ (1 : ℂ)) := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox {w}
  have hmem := W.mem_range_schrodingerCombination (indicatorOne_singleton_mul_star_eq_zero_iff.2 hw)
    (hB.comp_smul (((adelicUnitaryGroup.finitePart E (pairSigns 1 1) (adelicUnitaryGroup.onHom E 1 1
      (adelicUnitaryGroup.ofFinite E 1 (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw g),
        adelicUnitaryGroup.ofFinite E 1
          (finiteAdelicUnitaryGroup.ofSplitPlace E n' w hw h))))⁻¹ :
            finiteAdelicUnitaryGroup E (n' × n)) : GL (n' × n) 𝔸ᶠ[E]))
  convert hmem using 1
  exact funext fun x ↦ (indicator_integralBox_inv_onHom_smul (s := 1) (s' := 1) hw g h x).symm

/-- **The Weil action at a split place on a vector fixed by the vacuum projection.** Let `w` be a
split place and `f` a vector with `P^{w} f = f`. For `g ∈ GL_n(E_w)` and `h ∈ GL_{n'}(E_w)`, the
pair `(ι_w(g), ι_w(h))` sends `f` to `χ_a(det h) χ_b(det g)⁻¹` times the vector named by the
function `splitPlaceBoxIndicator w g h`, the indicator of the `x` with `h⁻¹ x_w g` integral. Here
`χ_a` and `χ_b` are the characters `splitPlaceCharacter` of `a` and `b` for the ranks `|n|` and
`|n'|`. -/
theorem pairWeilRep_ofSplitPlace (hw : w.conjPlace ≠ w) (g : GL n (w.adicCompletion E))
    (h : GL n' (w.adicCompletion E)) {f : W.spaceOfData (pairSigns s' s)}
    (hf : W.projOn (pairSigns s' s) {w} f = f) :
    W.pairWeilRep s s' a b h₄ h₇
        (adelicUnitaryGroup.ofFinite E s (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw g),
          adelicUnitaryGroup.ofFinite E s' (finiteAdelicUnitaryGroup.ofSplitPlace E n' w hw h)) f =
      ((W.splitPlaceCharacter a (Fintype.card n) w (GeneralLinearGroup.det h) *
          (W.splitPlaceCharacter b (Fintype.card n') w (GeneralLinearGroup.det g))⁻¹ : ℂˣ) : ℂ) •
        W.schrodingerOp (pairSigns s' s) (indicatorOne_singleton_mul_star_eq_zero_iff.2 hw)
          ⟨splitPlaceBoxIndicator w g h,
            W.splitPlaceBoxIndicator_mem_range_schrodingerCombination hw g h⟩ f := by
  have hB : IsSchwartzBruhatAbove {w}
      ((integralBox (K := E) (ι := n' × n) {w} : Set (n' × n → 𝔸ᶠ[E])).indicator
        fun _ ↦ (1 : ℂ)) := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox {w}
  have hc := indicatorOne_singleton_mul_star_eq_zero_iff.2 hw
  have hf' : W.schrodingerOp (pairSigns s' s) hc ⟨_, W.mem_range_schrodingerCombination hc hB⟩ f =
      f := by
    rw [schrodingerOp_indicator, hf]
  rw [pairWeilRep_apply, ← adelicUnitaryGroup.ofFinite_finitePart_onHom_ofFinite]
  nth_rw 1 [← hf']
  rw [W.dataWeilRep_ofFinite_schrodingerOp h₄ h₇ hc hB
    (onHom_ofSplitPlace_mem_supportedOn hw g h), smul_smul]
  congr 1
  · rw [adelicUnitaryGroup.coe_finitePart_onHom_ofFinite_eq_kroneckerHom,
      IsIdempotentElem.cutGL_kroneckerHom, IsIdempotentElem.cutGL_inverseTranspose,
      finiteAdelicUnitaryGroup.cutGL_indicatorOne_ofSplitPlace,
      finiteAdelicUnitaryGroup.cutGL_indicatorOne_ofSplitPlace, det_kroneckerHom,
      det_inverseTranspose, det_ofAdicCompletionGL, det_ofAdicCompletionGL, pairCharacter_apply,
      adelicUnitaryGroup.det_ofFinite_ofSplitPlace, adelicUnitaryGroup.det_ofFinite_ofSplitPlace]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, splitPlaceCharacter_apply, map_mul, map_pow,
      map_inv, map_inv₀, Units.val_pow_eq_pow_val, mul_inv, inv_pow]
    ring
  · congr 2
    exact Subtype.ext (funext fun x ↦ indicator_integralBox_inv_onHom_smul hw g h x)

local notation3 "𝔽_w" => ResidueField (w.adicCompletionIntegers E)

/-- Let `x ↦ a(x / conj x)` be unramified at `w`, and let `α` be the value at the uniformizer `π` of
the character `splitPlaceCharacter` of `a` for the rank `|n|`. Let `γ ∈ GL_{n'}(E_w)` be the image
of an integral matrix `A` with `A B = ϖ 1` for an integral `B`, whose reduction has kernel `U`. Then
the element `ι_w(γᵀ)` of the second group sends a vector `f` with `P^{w} f = f` to `α ^ dim U` times
the vector named by `splitPlaceBoxIndicator w 1 γᵀ`, the indicator of the `x` with `(γᵀ)⁻¹ x_w`
integral. -/
private theorem pairWeilRep_ofSplitPlace_transpose (hw : w.conjPlace ≠ w)
    (ha : (ofNormOneHom a).conductorExponent w = 0)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {U : Submodule 𝔽_w (n' → 𝔽_w)}
    {γ : GL n' (w.adicCompletion E)}
    (hγ : ∃ A B : Matrix n' n' (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    {f : W.spaceOfData (pairSigns s' s)} (hf : W.projOn (pairSigns s' s) {w} f = f) :
    W.pairWeilRep s s' a b h₄ h₇ (1, adelicUnitaryGroup.ofFinite E s'
        (finiteAdelicUnitaryGroup.ofSplitPlace E n' w hw (transposeMulEquiv n' γ).unop)) f =
      (W.splitPlaceCharacter a (Fintype.card n) w π : ℂ) ^ finrank 𝔽_w U •
        W.schrodingerOp (pairSigns s' s) (indicatorOne_singleton_mul_star_eq_zero_iff.2 hw)
          ⟨splitPlaceBoxIndicator w 1 (transposeMulEquiv n' γ).unop,
            W.splitPlaceBoxIndicator_mem_range_schrodingerCombination hw _ _⟩ f := by
  obtain ⟨A, B, hA, hAB, rfl⟩ := hγ
  have h := W.pairWeilRep_ofSplitPlace a b h₄ h₇ hw 1 (transposeMulEquiv n' γ).unop hf
  rw [map_one, map_one] at h
  rw [h, map_one, map_one, inv_one, mul_one, det_unop_transposeMulEquiv,
    map_det_eq_pow_finrank_residueKer hϖ hπ _ (W.splitPlaceCharacter_unitsMap_eq_one a _ ha) hA hAB,
    Units.val_pow_eq_pow_val]

/-- **A coset representative of the first group at a split place.** Let `x ↦ b(x / conj x)` be
unramified at `w`, and let `β` be the value at the uniformizer `π` of the character
`splitPlaceCharacter` of `b` for the rank `|n'|`. Let `γ ∈ GL_n(E_w)` be the image of an integral
matrix `A` with `A B = ϖ 1` for an integral `B`, whose reduction has kernel `U`. Then the element
`ι_w(γ⁻¹)` of the first group sends a vector `f` with `P^{w} f = f` to `β ^ dim U` times the vector
named by `splitPlaceBoxIndicator w γ⁻¹ 1`, the indicator of the `x` with `x_w γ⁻¹` integral. -/
theorem pairWeilRep_ofSplitPlace_inv (hw : w.conjPlace ≠ w)
    (hb : (ofNormOneHom b).conductorExponent w = 0)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {U : Submodule 𝔽_w (n → 𝔽_w)}
    {γ : GL n (w.adicCompletion E)}
    (hγ : ∃ A B : Matrix n n (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    {f : W.spaceOfData (pairSigns s' s)} (hf : W.projOn (pairSigns s' s) {w} f = f) :
    W.pairWeilRep s s' a b h₄ h₇ (adelicUnitaryGroup.ofFinite E s
        (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw γ⁻¹), 1) f =
      (W.splitPlaceCharacter b (Fintype.card n') w π : ℂ) ^ finrank 𝔽_w U •
        W.schrodingerOp (pairSigns s' s) (indicatorOne_singleton_mul_star_eq_zero_iff.2 hw)
          ⟨splitPlaceBoxIndicator w γ⁻¹ 1,
            W.splitPlaceBoxIndicator_mem_range_schrodingerCombination hw _ _⟩ f := by
  obtain ⟨A, B, hA, hAB, rfl⟩ := hγ
  have h := W.pairWeilRep_ofSplitPlace a b h₄ h₇ hw γ⁻¹ (1 : GL n' _) hf
  rw [map_one, map_one] at h
  rw [h, map_one, map_one, one_mul, map_inv, map_inv, inv_inv,
    map_det_eq_pow_finrank_residueKer hϖ hπ _ (W.splitPlaceCharacter_unitsMap_eq_one b _ hb) hA hAB,
    Units.val_pow_eq_pow_val]

/-- **The Hecke polynomials of the two groups on a vacuum vector** agree up to the factor `(X; q)_k`
and a change of variable. Let `w` be a split place of norm `q`, let `x ↦ a(x / conj x)` and
`x ↦ b(x / conj x)` be unramified at `w`, let the ranks satisfy `|n'| = |n| + k`, and let `f` be a
vector with `P^{w} f = f`. For each subspace `U` of `𝔽_w^n`, and of `𝔽_w^{n'}`, let `γ_U`,
respectively `γ'_U`, be the image of an integral matrix `A` with `A B = ϖ 1` for an integral `B`,
whose reduction has kernel `U`. Put `c_X(U) = (-X) ^ dim U * q ^ (dim U choose 2)`. Then, for every
`X`,

`∑_U c_{X / α}(U) ω(1, ι_w(γ'_Uᵀ)) f = (X; q)_k ∑_U c_{X q ^ k / β}(U) ω(ι_w(γ_U⁻¹), 1) f`,

where `α` and `β` are the values at a uniformizer of the characters `splitPlaceCharacter` of `a` and
`b` for the ranks `|n|` and `|n'|`. The elements `γ'_Uᵀ` represent the left cosets of the minuscule
double cosets of `GL_{n'}(𝒪_w)`, and the `γ_U⁻¹` those of the inverse double cosets of `GL_n(𝒪_w)`,
so the two sums are the Hecke polynomials of the two groups, at `X / α` for the second group and at
`X q ^ k / β` for the first, applied to `f`. -/
theorem sum_submodule_smul_pairWeilRep_ofSplitPlace
    [Fintype (Submodule 𝔽_w (n → 𝔽_w))] [Fintype (Submodule 𝔽_w (n' → 𝔽_w))] (hw : w.conjPlace ≠ w)
    (ha : (ofNormOneHom a).conductorExponent w = 0)
    (hb : (ofNormOneHom b).conductorExponent w = 0)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π)
    {γ : Submodule 𝔽_w (n → 𝔽_w) → GL n (w.adicCompletion E)}
    (hγ : ∀ U, ∃ A B : Matrix n n (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    {γ' : Submodule 𝔽_w (n' → 𝔽_w) → GL n' (w.adicCompletion E)}
    (hγ' : ∀ U, ∃ A B : Matrix n' n' (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ' U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    {k : ℕ} (hk : Fintype.card n' = Fintype.card n + k) {f : W.spaceOfData (pairSigns s' s)}
    (hf : W.projOn (pairSigns s' s) {w} f = f) (X : ℂ) :
    ∑ U : Submodule 𝔽_w (n' → 𝔽_w),
        ((-(X / W.splitPlaceCharacter a (Fintype.card n) w π)) ^ finrank 𝔽_w U *
        (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ (finrank 𝔽_w U).choose 2) •
          W.pairWeilRep s s' a b h₄ h₇ (1, adelicUnitaryGroup.ofFinite E s'
            (finiteAdelicUnitaryGroup.ofSplitPlace E n' w hw
              (transposeMulEquiv n' (γ' U)).unop)) f =
      qPochhammer X (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) k •
        ∑ U : Submodule 𝔽_w (n → 𝔽_w), ((-(X * (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ k /
            W.splitPlaceCharacter b (Fintype.card n') w π)) ^ finrank 𝔽_w U *
          (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ (finrank 𝔽_w U).choose 2) •
            W.pairWeilRep s s' a b h₄ h₇ (adelicUnitaryGroup.ofFinite E s
              (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw (γ U)⁻¹), 1) f := by
  classical
  have hq : Nat.card 𝔽_w = Nat.card (𝓞 E ⧸ w.asIdeal) :=
    Nat.card_congr (w.residueFieldEquivAdicCompletionIntegers (K := E)).symm.toEquiv
  -- write both sides through the vectors named by the moved boxes
  have hT (U) := W.pairWeilRep_ofSplitPlace_transpose a b h₄ h₇ hw ha hϖ hπ (hγ' U) hf
  have hS (U) := W.pairWeilRep_ofSplitPlace_inv a b h₄ h₇ hw hb hϖ hπ (hγ U) hf
  simp only [hT, hS, smul_smul]
  have hweight (c : ℂˣ) (Y : ℂ) (d : ℕ) (q : ℂ) :
      (-(Y / c)) ^ d * q * (c : ℂ) ^ d = (-Y) ^ d * q := by
    rw [mul_right_comm, ← mul_pow, neg_mul, div_mul_cancel₀ _ c.ne_zero]
  simp only [hweight]
  -- both sides are named by functions; compare these
  simp only [← _root_.smul_apply, ← map_smul, ← _root_.sum_apply, ← map_sum]
  congr 2
  refine Subtype.ext (funext fun x ↦ ?_)
  have h := sum_submodule_mul_ite_transpose_inv_mul_mem_range hϖ hγ hγ' hk X
    (Matrix.of fun i j ↦ x (i, j) w)
  have hrange (z : w.adicCompletion E) :
      z ∈ (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)).range ↔
        z ∈ w.adicCompletionIntegers E :=
    ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.property, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
  rw [hq] at h
  simpa [splitPlaceBoxIndicator_apply, Finset.sum_apply, hrange] using h

end TauCeti.WeilData
