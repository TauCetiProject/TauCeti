/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.NumberTheory.NumberField.CMType.IdeleWeight
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Topology.Algebra.Group.CharacterExtension

/-!
# Characters of the CM norm-one torus with given weight and tame part

Let `E` be a CM field with CM type `Φ`, and `U` the ideles of `E` whose norm to the maximal real
subfield is one. A character `χ : U → S¹` has *weight* `e` and *tame part* `ψ`, a family of
characters of the residue-field units at the places of a finite set `Q`, if on every `x ∈ U` with
integral finite part
`χ(x) = ∏_w Φ_w(x_w)^{e(w)} · ∏_{v ∈ Q} ψ_v(x mod v)`.

A character of weight `e` and tame part `ψ`, trivial on the rational points of `U`, exists as
soon as the right-hand side is `1` at the integers `u` of `E` with `u ū = 1`; these are the
rational points of `U` with integral finite part. Weights add and tame parts multiply under
products of characters. The critical pairs of `TauCeti.CriticalPair` are stated with this
predicate.

## Main definitions

* `TauCeti.CMType.HasWeightTamePart`: `χ` has weight `e` and tame part `ψ`.

## Main results

* `TauCeti.CMType.hasWeightTamePart_iff`: the defining formula of `HasWeightTamePart`.
* `TauCeti.CMType.exists_hasWeightTamePart`: existence of an automorphic character of given
  weight and tame part.
* `TauCeti.CMType.HasWeightTamePart.mul`: weights add and tame parts multiply (also `pow`, `zpow`).
* `TauCeti.CMType.HasWeightTamePart.zpow_mul_of_weight_one`: twisting by the `n`-th power of a
  weight-one character with trivial tame part adds `n` to each weight and preserves the tame part.
* `TauCeti.CMType.HasWeightTamePart.extendTamePart`: a tame part on `Q` is also one on any finite
  `S ⊇ Q`, with the trivial character at the places of `S` outside `Q`.
  `TauCeti.CMType.extendTamePart_mul` and its siblings: the extension commutes with `1`, products,
  inverses and powers.
* `TauCeti.CMType.HasWeightTamePart.mul_union`: characters with tame parts on `Q` and `Q'` have a
  product with a tame part on `Q ∪ Q'`, nontrivial at every place if `Q` and `Q'` are disjoint and
  both tame parts are nontrivial at every place (`TauCeti.CMType.extendTamePart_mul_ne_one`).
* `TauCeti.CMType.HasWeightTamePart.apply_eq_one_of_integralUnitsReduction_eq_one`: a character
  with a weight and a tame part on `Q` is trivial at every norm-one idele with infinite part `1`
  whose finite part is an everywhere-integral finite idele reducing to `1` at the places of `Q`.

## References

* Ported from `New.AutChar.HasWeight`, `New.AutChar.HasWeight.mul` and
  `New.AutChar.exists_hasWeight_of_prod_eq_one` in `src/Lib/ClassField/HeckeCharacter/Basic.lean`
  of [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at `bc0e48a9c6` (Apache 2.0), which descends from lsernau/grh-lean.
* `TauCeti.CMType.HasWeightTamePart.mul_union` and `TauCeti.CMType.extendTamePart_mul_ne_one` are
  adapted from `New.Data.isTameFor_of_hasWeight` in
  `src/New/OneLift/ComparisonOperator/ExchangeData.lean` of leanprover-community/riemann-hypothesis
  at `bc0e48a9c6`, where tame parts are families over all finite places.
* `TauCeti.CMType.HasWeightTamePart.zpow` has the statement of `New.AutChar.HasWeight.zpow` in
  `grh/src/Lib/ClassField/HeckeCharacter/Basic.lean` of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`; the proof is independent.
* `TauCeti.CMType.HasWeightTamePart.apply_eq_one_of_integralUnitsReduction_eq_one` is adapted
  from the unramifiedness step of `New.Exchange.lineFinFactor_mul_finPart` in
  `src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` of
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at `bc0e48a9c6` (Apache 2.0), which descends from lsernau/grh-lean.
* A. Raghuram, *Notes on the Arithmetic of Hecke L-Functions*, arXiv:2207.03399, §4.
-/

public section

open NumberField IsDedekindDomain
open IsDedekindDomain.FiniteAdeleRing (integralUnits)
open TauCeti.GlobalNumberFields

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Q : Finset (HeightOneSpectrum (𝓞 E))}

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- The character `χ` of the norm-one ideles has weight `e` and tame part `ψ` (read in the CM type
`Φ`): on every norm-one idele `x` with integral finite part, `χ(x)` is the weight character of `e`
at `x` times the product over `v ∈ Q` of `ψ_v(x mod v)`. -/
def HasWeightTamePart (Φ : CMType E) (e : InfinitePlace E → ℤ)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle)
    (χ : U →ₜ* Circle) : Prop :=
  ∀ (x : U) (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E),
    χ x = Φ.normOneWeightCharacter e x *
      ∏ v : Q, ψ v (v.val.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩)

variable {Φ : CMType E} {e e' : InfinitePlace E → ℤ}
  {ψ ψ' : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}

/-- `χ` has weight `e` and tame part `ψ` exactly when it is given by the weight character of `e`
times the tame characters `ψ_v` at every norm-one idele with integral finite part. -/
theorem hasWeightTamePart_iff {χ : U →ₜ* Circle} : Φ.HasWeightTamePart e ψ χ ↔
    ∀ (x : U) (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E),
      χ x = Φ.normOneWeightCharacter e x *
        ∏ v : Q, ψ v (v.val.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩) :=
  .rfl

/-- A character of weight `e` and tame part `ψ` is the weight character of `e` times the tame
characters `ψ_v` at a norm-one idele with integral finite part. -/
theorem HasWeightTamePart.apply {χ : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ χ) (x : U)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E) :
    χ x = Φ.normOneWeightCharacter e x *
      ∏ v : Q, ψ v (v.val.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩) :=
  h x hx

/-- At a norm-one idele whose finite part is integral and reduces to one at every place of `Q`,
`χ` is the weight character of `e`. -/
theorem HasWeightTamePart.apply_of_integralUnitsReduction_eq_one {χ : U →ₜ* Circle}
    (h : Φ.HasWeightTamePart e ψ χ) (x : U)
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E)
    (hred : ∀ v : Q,
      v.val.integralUnitsReduction ⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hx⟩ = 1) :
    χ x = Φ.normOneWeightCharacter e x := by
  rw [h.apply x hx]
  simp [hred]

/-- At a norm-one idele with trivial finite part, `χ` is the weight character of `e`. -/
theorem HasWeightTamePart.apply_of_toFiniteIdele_eq_one {χ : U →ₜ* Circle}
    (h : Φ.HasWeightTamePart e ψ χ) (x : U) (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1) :
    χ x = Φ.normOneWeightCharacter e x := by
  have hx' : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E :=
    hx ▸ (integralUnits (𝓞 E) E).one_mem
  refine h.apply_of_integralUnitsReduction_eq_one x hx' fun v ↦ ?_
  simp [show (⟨_, hx'⟩ : integralUnits (𝓞 E) E) = 1 from Subtype.ext hx]

/-- The trivial character has weight `0` and trivial tame part. -/
theorem hasWeightTamePart_one : Φ.HasWeightTamePart (Q := Q) 0 1 1 := by
  intro x hx
  simp

/-- The product of characters of weights `e`, `e'` and tame parts `ψ`, `ψ'` has weight `e + e'`
and tame part `ψ ψ'`. -/
theorem HasWeightTamePart.mul {χ χ' : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ χ)
    (h' : Φ.HasWeightTamePart e' ψ' χ') : Φ.HasWeightTamePart (e + e') (ψ * ψ') (χ * χ') := by
  intro x hx
  rw [mul_apply, h x hx, h' x hx, normOneWeightCharacter_add,
    mul_apply]
  simp only [Pi.mul_apply, mul_apply, Finset.prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

/-- The inverse of a character of weight `e` and tame part `ψ` has weight `-e` and tame part
`ψ⁻¹`. -/
theorem HasWeightTamePart.inv {χ : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ χ) :
    Φ.HasWeightTamePart (-e) ψ⁻¹ χ⁻¹ := by
  intro x hx
  rw [inv_apply, h x hx, normOneWeightCharacter_neg,
    inv_apply]
  simp only [Pi.inv_apply, inv_apply, Finset.prod_inv_distrib, mul_inv]

/-- The `n`-th power of a character of weight `e` and tame part `ψ` has weight `n • e` and tame
part `ψ ^ n`. -/
theorem HasWeightTamePart.pow {χ : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ χ) (n : ℕ) :
    Φ.HasWeightTamePart (n • e) (ψ ^ n) (χ ^ n) := by
  induction n with
  | zero => simpa using hasWeightTamePart_one
  | succ n ih => simpa only [succ_nsmul, pow_succ] using ih.mul h

/-- The `n`-th power of a character of weight `e` and tame part `ψ`, for an integer `n`, has
weight `n • e` and tame part `ψ ^ n`. -/
theorem HasWeightTamePart.zpow {χ : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ χ) (n : ℤ) :
    Φ.HasWeightTamePart (n • e) (ψ ^ n) (χ ^ n) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast] using h.pow n
  | negSucc n => simpa only [negSucc_zsmul, zpow_negSucc] using (h.pow (n + 1)).inv

/-- If `υ` has weight one and trivial tame part and `χ` has weight `e` and tame part `ψ`, then
`υ ^ n * χ` has weight `n + e(w)` at every infinite place `w` and tame part `ψ`. -/
theorem HasWeightTamePart.zpow_mul_of_weight_one {υ χ : U →ₜ* Circle}
    (hυ : Φ.HasWeightTamePart (Q := Q) 1 1 υ) (hχ : Φ.HasWeightTamePart e ψ χ) (n : ℤ) :
    Φ.HasWeightTamePart (fun w ↦ n + e w) ψ (υ ^ n * χ) := by
  have hw : n • (1 : InfinitePlace E → ℤ) + e = fun w ↦ n + e w := funext fun _ ↦ by simp
  simpa only [hw, one_zpow, one_mul] using (hυ.zpow n).mul hχ

open scoped Classical in
/-- A tame part `ψ` on `Q`, extended to a finite set `S` of places by the trivial character at the
places of `S` outside `Q`: the restriction to `S` of `Function.updateFinset 1 Q ψ`. -/
noncomputable def extendTamePart {S : Finset (HeightOneSpectrum (𝓞 E))}
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle) :
    (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle :=
  Finset.restrict (π := fun v : HeightOneSpectrum (𝓞 E) ↦
    (IsLocalRing.ResidueField (v.adicCompletionIntegers E))ˣ →* Circle) S
    (Function.updateFinset 1 Q ψ)

omit [IsCMField E] in
/-- At a place of `Q` the extended tame part is `ψ`. -/
@[simp] theorem extendTamePart_of_mem {S : Finset (HeightOneSpectrum (𝓞 E))} (v : S)
    (hv : v.val ∈ Q) : extendTamePart (S := S) ψ v = ψ ⟨v.val, hv⟩ := by
  simp [extendTamePart, Function.updateFinset, hv]

omit [IsCMField E] in
/-- Off `Q` the extended tame part is trivial. -/
@[simp] theorem extendTamePart_of_notMem {S : Finset (HeightOneSpectrum (𝓞 E))} (v : S)
    (hv : v.val ∉ Q) : extendTamePart (S := S) ψ v = 1 := by
  simp [extendTamePart, Function.updateFinset, hv]

omit [IsCMField E] in
/-- The extension of the trivial tame part is trivial. -/
@[simp] theorem extendTamePart_one {S : Finset (HeightOneSpectrum (𝓞 E))} :
    extendTamePart (Q := Q) (S := S) 1 = 1 := by
  funext v
  by_cases hv : v.val ∈ Q <;> simp [hv]

omit [IsCMField E] in
/-- The extension of a product of tame parts is the product of the extensions. -/
@[simp] theorem extendTamePart_mul {S : Finset (HeightOneSpectrum (𝓞 E))} :
    extendTamePart (S := S) (ψ * ψ') = extendTamePart (S := S) ψ * extendTamePart (S := S) ψ' := by
  funext v
  by_cases hv : v.val ∈ Q <;> simp [hv]

omit [IsCMField E] in
/-- The extension of the inverse of a tame part is the inverse of the extension. -/
@[simp] theorem extendTamePart_inv {S : Finset (HeightOneSpectrum (𝓞 E))} :
    extendTamePart (S := S) ψ⁻¹ = (extendTamePart (S := S) ψ)⁻¹ := by
  funext v
  by_cases hv : v.val ∈ Q <;> simp [hv]

omit [IsCMField E] in
/-- The extension of a power of a tame part is the power of the extension. -/
@[simp] theorem extendTamePart_pow {S : Finset (HeightOneSpectrum (𝓞 E))} (n : ℕ) :
    extendTamePart (S := S) (ψ ^ n) = extendTamePart (S := S) ψ ^ n := by
  funext v
  by_cases hv : v.val ∈ Q <;> simp [hv]

omit [IsCMField E] in
/-- The extension of an integer power of a tame part is the power of the extension. -/
@[simp] theorem extendTamePart_zpow {S : Finset (HeightOneSpectrum (𝓞 E))} (n : ℤ) :
    extendTamePart (S := S) (ψ ^ n) = extendTamePart (S := S) ψ ^ n := by
  funext v
  by_cases hv : v.val ∈ Q <;> simp [hv]

/-- A character with tame part `ψ` on `Q` has, on any finite set `S ⊇ Q` of places, the tame part
`ψ` extended by the trivial character. -/
theorem HasWeightTamePart.extendTamePart {χ : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ χ)
    {S : Finset (HeightOneSpectrum (𝓞 E))} (hQS : Q ⊆ S) :
    Φ.HasWeightTamePart e (CMType.extendTamePart (S := S) ψ) χ := by
  refine hasWeightTamePart_iff.2 fun x hx ↦ ?_
  rw [h.apply x hx]
  congr 1
  -- the product over `S` is supported on the image of `Q`, where the factors are those of `ψ`
  refine Fintype.prod_of_injective (fun v : Q ↦ (⟨v.val, hQS v.property⟩ : S))
    (fun v w hvw ↦ Subtype.ext (Subtype.mk.inj hvw)) _ _ (fun v hv ↦ ?_) fun v ↦ ?_
  · have hvQ : v.val ∉ Q := fun hvQ ↦ hv ⟨⟨v.val, hvQ⟩, Subtype.ext rfl⟩
    simp [hvQ]
  · simp [v.property]

open scoped Classical in
/-- The product of characters of weights `e`, `e'` with tame parts `ψ` on `Q` and `ψ'` on `Q'`
has weight `e + e'` and, on `Q ∪ Q'`, the product of the extended tame parts. -/
theorem HasWeightTamePart.mul_union {Q' : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ' : (v : Q') → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {χ χ' : U →ₜ* Circle} (h : Φ.HasWeightTamePart e ψ χ) (h' : Φ.HasWeightTamePart e' ψ' χ') :
    Φ.HasWeightTamePart (e + e')
      (CMType.extendTamePart (S := Q ∪ Q') ψ * CMType.extendTamePart ψ') (χ * χ') :=
  (h.extendTamePart Finset.subset_union_left).mul (h'.extendTamePart Finset.subset_union_right)

omit [IsCMField E] in
open scoped Classical in
/-- If `Q` and `Q'` are disjoint and the tame parts `ψ` on `Q` and `ψ'` on `Q'` are nontrivial at
every place, then the product of their extensions to `Q ∪ Q'` is nontrivial at every place. -/
theorem extendTamePart_mul_ne_one {Q' : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ' : (v : Q') → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    (hQQ' : Disjoint Q Q') (hψ : ∀ v, ψ v ≠ 1) (hψ' : ∀ v, ψ' v ≠ 1) (v : (Q ∪ Q' : Finset _)) :
    (extendTamePart (S := Q ∪ Q') ψ * extendTamePart (S := Q ∪ Q') ψ') v ≠ 1 := by
  rcases Finset.mem_union.1 v.property with hv | hv
  · have hv' : v.val ∉ Q' := Finset.disjoint_left.1 hQQ' hv
    simpa [hv, hv'] using hψ ⟨v.val, hv⟩
  · have hv' : v.val ∉ Q := Finset.disjoint_right.1 hQQ' hv
    simpa [hv, hv'] using hψ' ⟨v.val, hv⟩

/-- **Existence of a character of given weight and tame part.** Suppose that
`∏_w Φ_w(u)^{e(w)} · ∏_{v ∈ Q} ψ_v(u mod v) = 1` for every integer `u` of `E` with `u ū = 1`,
that is, for every `u ∈ Eˣ` whose principal idele has norm one and integral finite part. Then some
continuous character of the norm-one ideles, trivial on the principal ones, has weight `e` and
tame part `ψ`. -/
theorem exists_hasWeightTamePart (Φ : CMType E) (e : InfinitePlace E → ℤ)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle)
    (h : ∀ (u : Eˣ), IdeleGroup.unitEmbedding (𝓞 E) E u ∈ U →
      ∀ hu : FiniteAdeleRing.unitEmbedding (𝓞 E) E u ∈ integralUnits (𝓞 E) E,
        (∏ w, Φ.embedding w u ^ e w) *
          ∏ v : Q, (ψ v (v.val.integralUnitsReduction ⟨_, hu⟩) : ℂ) = 1) :
    ∃ χ : U →ₜ* Circle,
      (∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1) ∧
        Φ.HasWeightTamePart e ψ χ := by
  -- The norm-one ideles with integral finite part form an open subgroup `H`, on which the
  -- prescribed formula defines a continuous character `χ₀`.
  let toFin : U →* (FiniteAdeleRing (𝓞 E) E)ˣ :=
    (IdeleGroup.toFiniteIdele (𝓞 E) E).comp (Subgroup.subtype _)
  let H : Subgroup U := (integralUnits (𝓞 E) E).comap toFin
  have hH : IsOpen (H : Set U) := (isOpen_integralUnits (𝓞 E) E).preimage
    ((IdeleGroup.continuous_toFiniteIdele (𝓞 E) E).comp continuous_subtypeVal)
  let g : H →* integralUnits (𝓞 E) E := (toFin.comp H.subtype).codRestrict _ fun x ↦ x.property
  have hg : Continuous g := ((IdeleGroup.continuous_toFiniteIdele (𝓞 E) E).comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  let χ₀ : H →* Circle := (Φ.normOneWeightCharacter e).toMonoidHom.comp H.subtype *
    ∏ v : Q, ((ψ v).comp v.val.integralUnitsReduction).comp g
  have hχ₀ (x : H) : χ₀ x = Φ.normOneWeightCharacter e x *
      ∏ v : Q, ψ v (v.val.integralUnitsReduction (g x)) := by
    simp [χ₀]
  have hc : Continuous χ₀ := by
    refine Continuous.congr ?_ fun x ↦ (hχ₀ x).symm
    exact ((Φ.normOneWeightCharacter e).continuous.comp continuous_subtypeVal).mul
      (continuous_finsetProd _ fun v _ ↦
        (v.val.continuous_comp_integralUnitsReduction (ψ v)).comp hg)
  -- By hypothesis `χ₀` kills the principal ideles in `H`, so it extends to all of `U`.
  let P : Subgroup U := (IdeleGroup.principalSubgroup (𝓞 E) E).comap (Subgroup.subtype _)
  have hP : P.subgroupOf H ≤ χ₀.ker := by
    rintro ⟨⟨x, hxU⟩, hxH⟩ hxP
    obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp (Subgroup.mem_subgroupOf.mp hxP)
    -- Membership in `H` says that the finite idele `toFin x` is integral.
    have hgx : g ⟨⟨_, hxU⟩, hxH⟩ = ⟨FiniteAdeleRing.unitEmbedding (𝓞 E) E u,
        IdeleGroup.toFiniteIdele_unitEmbedding (𝓞 E) E u ▸ hxH⟩ :=
      Subtype.ext (IdeleGroup.toFiniteIdele_unitEmbedding (𝓞 E) E u)
    rw [MonoidHom.mem_ker, hχ₀, hgx, ← Circle.coe_eq_one, Circle.coe_mul,
      coe_normOneWeightCharacter_unitEmbedding, Circle.coe_prod]
    exact h u hxU _
  obtain ⟨χ, hχc, hχH, hχP⟩ :=
    (MonoidHom.exists_continuous_domRestrict_eq_iff_of_isOpen (N := P) χ₀ hH).mpr ⟨hc, hP⟩
  refine ⟨⟨χ, hχc⟩, fun x hx ↦ hχP hx, fun x hx ↦ ?_⟩
  -- On `H` the extension is `χ₀`; `χ.domRestrict H` and `g` evaluate definitionally to `χ x`
  -- and to the finite idele of `x`.
  exact (DFunLike.congr_fun hχH ⟨x, hx⟩).trans (hχ₀ ⟨x, hx⟩)

end TauCeti.CMType

namespace TauCeti.CMType

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Q : Finset (HeightOneSpectrum (𝓞 E))}
  {Φ : CMType E} {e : InfinitePlace E → ℤ}
  {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}

/-- A character `χ` with a weight and a tame part on `Q` is trivial at every norm-one idele `x`
with infinite part `1` whose finite part is an everywhere-integral finite idele `a` reducing to `1`
at every place of `Q`. -/
theorem HasWeightTamePart.apply_eq_one_of_integralUnitsReduction_eq_one
    {χ : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
    (h : Φ.HasWeightTamePart e ψ χ) (x : normOneIdeles (maximalRealSubfield E) E)
    (a : integralUnits (𝓞 E) E)
    (hx : (x : IdeleGroup (𝓞 E) E) = IdeleGroup.ofFiniteIdele (𝓞 E) E a)
    (hred : ∀ v ∈ Q, v.integralUnitsReduction a = 1) : χ x = 1 := by
  have hfin : IdeleGroup.toFiniteIdele (𝓞 E) E x.val ∈ integralUnits (𝓞 E) E := by
    rw [hx, IdeleGroup.toFiniteIdele_ofFiniteIdele]
    exact a.property
  have ha : (⟨IdeleGroup.toFiniteIdele (𝓞 E) E x.val, hfin⟩ : integralUnits (𝓞 E) E) = a :=
    Subtype.ext (by simp only [hx, IdeleGroup.toFiniteIdele_ofFiniteIdele])
  rw [h.apply_of_integralUnitsReduction_eq_one x hfin fun v ↦ by rw [ha]; exact hred v v.property,
    normOneWeightCharacter_def, normOneWeightCharacter_apply]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  have hw : InfinitePlace.normOneCircleCoord w x = 1 := Circle.ext (by
    rw [InfinitePlace.coe_normOneCircleCoord, hx, InfinitePlace.ideleInfiniteCoord_ofFiniteIdele]
    simp)
  rw [hw, one_zpow]

end TauCeti.CMType
