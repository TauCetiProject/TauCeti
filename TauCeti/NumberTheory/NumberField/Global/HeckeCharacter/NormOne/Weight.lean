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
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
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
* `TauCeti.CMType.HasWeightTamePart.apply_eq_one_of_integralUnitsReduction_eq_one`: a character
  with a weight and a tame part on `Q` is trivial at every norm-one idele with infinite part `1`
  whose finite part is an everywhere-integral finite idele reducing to `1` at the places of `Q`.
* `TauCeti.CMType.exists_hasWeightTamePart_torsionOrder_mul`: characters with trivial tame part
  exist in every weight that is a multiple of the number of roots of unity of `E`.

## References

* Ported from `New.AutChar.HasWeight`, `New.AutChar.HasWeight.mul` and
  `New.AutChar.exists_hasWeight_of_prod_eq_one` in `src/Lib/ClassField/HeckeCharacter/Basic.lean`
  of [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at `bc0e48a9c6` (Apache 2.0), which descends from lsernau/grh-lean.
* `TauCeti.CMType.HasWeightTamePart.zpow` has the statement of `New.AutChar.HasWeight.zpow` in
  `grh/src/Lib/ClassField/HeckeCharacter/Basic.lean` of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`; the proof is independent.
* `TauCeti.CMType.HasWeightTamePart.apply_eq_one_of_integralUnitsReduction_eq_one` is adapted
  from the unramifiedness step of `New.Exchange.lineFinFactor_mul_finPart` in
  `src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` of
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at `bc0e48a9c6` (Apache 2.0), which descends from lsernau/grh-lean.
* `TauCeti.CMType.HasWeightTamePart.coe_apply_of_toFiniteIdele_eq_one` and
  `TauCeti.CMType.exists_hasWeightTamePart_torsionOrder_mul` are adapted from steps of
  the proof of `New.AutChar.exists_pair_heckeCoeff_ne` in `grh/src/Lib/GaloisRep/Main/AllRanks.lean`
  of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at
  `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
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

/-- At a norm-one idele `x` with trivial finite part, the value of `χ` in `ℂ` is the product of
the powers `e` (read in `Φ`) of the default archimedean coordinates of `x`. -/
theorem HasWeightTamePart.coe_apply_of_toFiniteIdele_eq_one {χ : U →ₜ* Circle}
    (h : Φ.HasWeightTamePart e ψ χ) (x : U) (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1) :
    ((χ x : Circle) : ℂ) = ∏ w, InfinitePlace.Completion.extensionEmbedding w
      (w.ideleInfiniteCoord x.val : w.Completion) ^ Φ.weightToDefault e w := by
  rw [h.apply_of_toFiniteIdele_eq_one x hx, CMType.normOneWeightCharacter_def,
    normOneWeightCharacter_apply]
  -- The coercion `Circle → ℂ` is not syntactically `Circle.coeHom`, so `map_prod` only applies
  -- after restating the product through it.
  rw [show ((∏ w, w.normOneCircleCoord x ^ Φ.weightToDefault e w : Circle) : ℂ) =
      ∏ w, ((w.normOneCircleCoord x : ℂ) ^ Φ.weightToDefault e w) from
    map_prod Circle.coeHom _ _]
  exact Finset.prod_congr rfl fun w _ ↦ congrArg (· ^ _) (w.coe_normOneCircleCoord x)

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

/-- **Characters of weight a multiple of the number of roots of unity.** For every
`d : InfinitePlace E → ℤ`, some character of the norm-one ideles, trivial on the principal ones,
has trivial tame part and weight `t • d` (read in `Φ`), where `t` is the number of roots of unity
of `E`: such weights are trivial on the integers `u` of `E` with `u ū = 1`, which are roots of
unity. -/
theorem exists_hasWeightTamePart_torsionOrder_mul (Φ : CMType E)
    (d : InfinitePlace E → ℤ) :
    ∃ μ : U →ₜ* Circle,
      (∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ x = 1) ∧
        Φ.HasWeightTamePart (Q := ∅) (fun v ↦ (Units.torsionOrder E : ℤ) * d v) 1 μ := by
  refine CMType.exists_hasWeightTamePart Φ _ 1 fun u hU hu ↦ ?_
  -- `u` is the image of a unit of `𝓞 E`, a root of unity since its idele has norm one.
  obtain ⟨u', rfl⟩ := MonoidHom.mem_range.mp
    ((FiniteAdeleRing.comap_unitEmbedding_integralUnits (𝓞 E) E).le hu)
  have htor := u'.ideleNormMap_unitEmbedding_ringOfIntegers_eq_one_iff.mp (MonoidHom.mem_ker.mp hU)
  have hpow : ((u' : 𝓞 E) : E) ^ Units.torsionOrder E = 1 := by
    simpa using congrArg (fun x : (𝓞 E)ˣ ↦ ((x : 𝓞 E) : E)) (Units.pow_torsionOrder_eq_one E htor)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  rw [zpow_mul, zpow_natCast]
  simp [← map_pow, hpow]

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
