/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Over
public import TauCeti.NumberTheory.GaussSum.Basic
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Stickelberger.GaussProduct
public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport

import Mathlib.Algebra.Algebra.ZMod
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.MulChar.Cyclic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Galois
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.StickelbergerPhi.Relation
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Compatible degree-one prime Gauss data

At a rational prime `p` coprime to `m` and a degree-one prime ideal `P` of `𝓞 K` lying over `(p)`
with `Ideal.absNorm P = p`, `TauCeti.DegreeOneGaussData` bundles:
- a prime ideal `P` of `𝓞 K` lying over `(p)` with `Ideal.absNorm P = p` and `p.Coprime m`, and
- a primitive generator `gen` of `(ZMod p)ˣ`.

It attaches to this data the canonical multiplicative character
`d.char = Ideal.invPowerResidueMulChar d.P m : MulChar (ZMod p) (𝓞 K)` pulled back from
`(Ideal.powerResidueSymbol d.P m)⁻¹`, together with the primitive `m`-th root of unity
`d.root = d.char (d.gen : ZMod p) : 𝓞 K`, satisfying the compatibility congruence
`d.char⁻¹ (d.gen : ZMod p) ≡ (d.gen : ZMod p) ^ ((p - 1) / m) (mod d.P)`.

`TauCeti.nonempty_degreeOneGaussData_of_dvd_sub_one` establishes existence at every prime `p` with
`m ∣ p - 1`. The comparison, transport, and generator-reindexing lemmas connect
`DegreeOneGaussData` to `Ideal.powerResidueSymbol`, native Gauss sums,
`TauCeti.stickelbergerGaussProduct`, field isomorphisms `K ≃+* K'`, `Gal(K/ℚ)`, and changes of
generator of `(ZMod p)ˣ`.

## Main definitions

* `Ideal.invPowerResidueMulChar`: pullback of `(Ideal.powerResidueSymbol P m)⁻¹` to `ZMod p`.
* `TauCeti.DegreeOneGaussData` and `TauCeti.DegreeOneGaussData.ofIdeal`: compatible degree-one
  Gauss data and its constructor from a degree-one prime ideal `P` and generator `g`.
* `TauCeti.DegreeOneGaussData.char` and `TauCeti.DegreeOneGaussData.root`: the canonical inverse
  power residue character and primitive `m`-th root of unity attached to `d`.
* `TauCeti.DegreeOneGaussData.map`, `TauCeti.DegreeOneGaussData.smul`, and
  `TauCeti.DegreeOneGaussData.withGen`: field transport, Galois transport, and generator
  reindexing.

## Main results

* `Ideal.inv_powerResidueSymbol_algebraMap_eq_of_zpowers`,
  `Ideal.gaussSum_inv_powerResidueSymbol_traceChar_eq_gaussSum_zmodChar`, and
  `TauCeti.algebraMap_stickelbergerGaussProduct_of_zpowers`: degree-one comparison identifying
  `(Ideal.powerResidueSymbol P m)⁻¹`, its native Gauss sum, and `stickelbergerGaussProduct` with a
  generator-normalized character over `ZMod p`.
* `TauCeti.nonempty_degreeOneGaussData_of_dvd_sub_one`: existence of compatible degree-one Gauss
  data whenever `m ∣ p - 1`.
* `TauCeti.DegreeOneGaussData.ext`, `TauCeti.DegreeOneGaussData.char_eq_invPowerResidueMulChar`,
  `TauCeti.DegreeOneGaussData.gaussSum_inv_powerResidueSymbol_eq`, and
  `TauCeti.DegreeOneGaussData.algebraMap_stickelbergerGaussProduct`: extensionality, comparison
  with the inverse power residue symbol, its Gauss sum, and `stickelbergerGaussProduct`.
* `TauCeti.DegreeOneGaussData.smul_char`, `TauCeti.DegreeOneGaussData.withGen_root_eq_of_zpow`,
  and `TauCeti.DegreeOneGaussData.smul_withGen_root_eq`: character power formula under `Gal(K/ℚ)`
  and invariance of `root` under congruent or simultaneous Galois/generator reindexing.
-/

public section

open NumberField IsCyclotomicExtension.Rat
open scoped Pointwise

namespace Ideal

section DegreeOne

/-- At a unit `v`, the inverse character `χ⁻¹` evaluates to the unit-group inverse
`(χ.toUnitHom v)⁻¹`. -/
private theorem inv_apply_coe_eq_coe_inv {M R : Type*} [CommMonoid M] [CommMonoidWithZero R]
    (χ : MulChar M R) (v : Mˣ) :
    χ⁻¹ (v : M) = ((χ.toUnitHom v)⁻¹ : Rˣ) := by
  rw [MulChar.inv_apply_eq_inv, ← MulChar.coe_toUnitHom, Ring.inverse_unit]

/-- Pullback of the inverse `m`-th power residue symbol `(· / P)_m⁻¹` to `ZMod p` along
`algebraMap (ZMod p) (𝓞 K ⧸ P)`. -/
noncomputable def invPowerResidueMulChar {K : Type*} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity (𝓞 K) m]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) (𝓞 K ⧸ P)] : MulChar (ZMod p) (𝓞 K) :=
  MulChar.ofUnitHom <| (Ideal.powerResidueSymbol P m)⁻¹.toUnitHom.comp
    (Units.map (algebraMap (ZMod p) (𝓞 K ⧸ P)).toMonoidHom)

/-- Evaluation of `Ideal.invPowerResidueMulChar` at any residue `t : ZMod p`. -/
@[simp]
theorem invPowerResidueMulChar_apply {K : Type*} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity (𝓞 K) m]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) (𝓞 K ⧸ P)] (t : ZMod p) :
    P.invPowerResidueMulChar m t =
      (P.powerResidueSymbol m)⁻¹ (algebraMap (ZMod p) (𝓞 K ⧸ P) t) := by
  let _ := Ideal.Quotient.field P
  obtain rfl | ht := eq_or_ne t 0
  · rw [MulChar.map_zero, map_zero, MulChar.map_zero]
  obtain ⟨u, rfl⟩ := ht.isUnit
  simp [invPowerResidueMulChar]

/-- `Ideal.invPowerResidueMulChar` is independent of the `Algebra (ZMod p) (𝓞 K ⧸ P)` instance. -/
private theorem invPowerResidueMulChar_congr_inst {K : Type*} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity (𝓞 K) m]
    {p : ℕ} [Fact p.Prime] (inst₁ inst₂ : Algebra (ZMod p) (𝓞 K ⧸ P)) :
    @invPowerResidueMulChar K _ _ P _ m _ _ p _ inst₁ =
      @invPowerResidueMulChar K _ _ P _ m _ _ p _ inst₂ := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _
  rfl

/-- **Degree-one comparison for the inverse power residue symbol.** Let `P` be a maximal ideal
of `𝓞 K` of prime norm `p` coprime to `m`, and let `g` be a generator of `(ZMod p)ˣ`. A
character `χ : MulChar (ZMod p) (𝓞 K)` with `χ (g : ZMod p) ^ m = 1` and
`Ideal.Quotient.mk P (χ⁻¹ (g : ZMod p)) =`
`algebraMap (ZMod p) (𝓞 K ⧸ P) ((g : ZMod p) ^ ((p - 1) / m))`
agrees with `(Ideal.powerResidueSymbol P m)⁻¹` via `algebraMap (ZMod p) (𝓞 K ⧸ P)`. -/
theorem inv_powerResidueSymbol_algebraMap_eq_of_zpowers {m : ℕ} [NeZero m]
    {K : Type*} [Field K] [NumberField K] [HasEnoughRootsOfUnity (𝓞 K) m]
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : (Ideal.absNorm P).Coprime m)
    {p : ℕ} [hp : Fact p.Prime] [Algebra (ZMod p) (𝓞 K ⧸ P)]
    (hNP : Ideal.absNorm P = p) {χ : MulChar (ZMod p) (𝓞 K)} {g : (ZMod p)ˣ}
    (hg : Subgroup.zpowers g = ⊤) (hχm : χ (g : ZMod p) ^ m = 1)
    (hχP : Ideal.Quotient.mk P (χ⁻¹ (g : ZMod p)) =
      algebraMap (ZMod p) (𝓞 K ⧸ P) ((g : ZMod p) ^ ((p - 1) / m)))
    (t : ZMod p) :
    (Ideal.powerResidueSymbol P m)⁻¹ (algebraMap (ZMod p) (𝓞 K ⧸ P) t) = χ t := by
  let _ := Ideal.Quotient.field P
  have hu : (χ.toUnitHom g) ^ m = 1 :=
    Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one, MulChar.coe_toUnitHom]
      using hχm)
  have hχinv_pow : χ⁻¹ (g : ZMod p) ^ m = 1 := by
    rw [inv_apply_coe_eq_coe_inv, ← Units.val_pow_eq_pow_val, inv_pow, hu, inv_one, Units.val_one]
  have h_gen :
      Ideal.powerResidueSymbol P m (algebraMap (ZMod p) (𝓞 K ⧸ P) (g : ZMod p)) =
        χ⁻¹ (g : ZMod p) := by
    rw [Ideal.powerResidueSymbol_eq_iff hP hχinv_pow, hNP, ← map_pow]
    exact hχP
  let φ₁ : (ZMod p)ˣ →* (𝓞 K)ˣ :=
    (Ideal.powerResidueSymbol P m)⁻¹.toUnitHom.comp
      (Units.map (algebraMap (ZMod p) (𝓞 K ⧸ P)).toMonoidHom)
  let φ₂ : (ZMod p)ˣ →* (𝓞 K)ˣ := χ.toUnitHom
  have h_unit : φ₁ g = φ₂ g := by
    have h1 :
        (Ideal.powerResidueSymbol P m).toUnitHom
            (Units.map (algebraMap (ZMod p) (𝓞 K ⧸ P)).toMonoidHom g) =
          (χ.toUnitHom g)⁻¹ :=
      Units.ext (by simpa [inv_apply_coe_eq_coe_inv] using h_gen)
    apply Units.ext
    rw [MonoidHom.comp_apply, MulChar.coe_toUnitHom, inv_apply_coe_eq_coe_inv, h1, inv_inv,
      MulChar.coe_toUnitHom]
  obtain rfl | ht := eq_or_ne t 0
  · rw [map_zero, MulChar.map_zero, MulChar.map_zero]
  lift t to (ZMod p)ˣ using ht.isUnit
  have hφ := (MonoidHom.eq_iff_eq_on_generator (fun u ↦ hg ▸ Subgroup.mem_top u) φ₁ φ₂).2 h_unit
  simpa only [φ₁, φ₂, MonoidHom.comp_apply, MulChar.coe_toUnitHom, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using
    congrArg (fun f : (ZMod p)ˣ →* (𝓞 K)ˣ ↦ (f t : 𝓞 K)) hφ

/-- **Degree-one comparison for the native Gauss sum.** If `(Ideal.powerResidueSymbol P m)⁻¹`
agrees with `χ : MulChar (ZMod p) (𝓞 K)` on `algebraMap (ZMod p) (𝓞 K ⧸ P)` and
`Ideal.absNorm P = p`, then the native Gauss sum over `𝓞 K ⧸ P` against `AddChar.traceChar`
equals the Gauss sum of `χ` over `ZMod p` against `AddChar.zmodChar`. -/
theorem gaussSum_inv_powerResidueSymbol_traceChar_eq_gaussSum_zmodChar {m : ℕ} [NeZero m]
    {K : Type*} [Field K] [NumberField K] [HasEnoughRootsOfUnity (𝓞 K) m]
    (P : Ideal (𝓞 K)) [P.IsMaximal] {p : ℕ} [hp : Fact p.Prime]
    [Fintype (𝓞 K ⧸ P)] [Algebra (ZMod p) (𝓞 K ⧸ P)]
    (hNP : Ideal.absNorm P = p) {χ : MulChar (ZMod p) (𝓞 K)}
    {L : Type*} [CommRing L] (f : 𝓞 K →+* L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (hχ : ∀ t : ZMod p,
      (Ideal.powerResidueSymbol P m)⁻¹ (algebraMap (ZMod p) (𝓞 K ⧸ P) t) = χ t) :
    gaussSum ((Ideal.powerResidueSymbol P m)⁻¹.ringHomComp f) (AddChar.traceChar (𝓞 K ⧸ P) hζ) =
      gaussSum (χ.ringHomComp f) (AddChar.zmodChar p hζ.pow_eq_one) := by
  let _ := Ideal.Quotient.field P
  let eQ : ZMod p ≃ₐ[ZMod p] (𝓞 K ⧸ P) := P.zmodAlgEquivQuot hp.out hNP
  have heQ (t : ZMod p) : eQ t = algebraMap (ZMod p) (𝓞 K ⧸ P) t :=
    Ideal.zmodAlgEquivQuot_apply P hp.out hNP t
  rw [gaussSum, gaussSum]
  refine (Fintype.sum_equiv eQ.toEquiv _ _ fun t ↦ ?_).symm
  simp only [MulChar.ringHomComp_apply, AlgEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    heQ, hχ t, AddChar.traceChar_apply, AddChar.zmodChar_apply]
  rw [← heQ, Algebra.trace_eq_of_algEquiv eQ t, Algebra.trace_self, LinearMap.id_apply]

end DegreeOne

end Ideal

namespace TauCeti

section DegreeOne

variable {m : ℕ} [NeZero m] {K : Type*} [Field K] [NumberField K]
  [HasEnoughRootsOfUnity (𝓞 K) m] {p : ℕ} [hp : Fact p.Prime]

/-- **Degree-one compositum formula for `stickelbergerGaussProduct`.** Under the hypotheses of
`algebraMap_stickelbergerGaussProduct` and `Ideal.inv_powerResidueSymbol_algebraMap_eq_of_zpowers`,
`stickelbergerGaussProduct` embeds into `L` as the Galois-weighted product of the `ZMod p` Gauss
sums `gaussSum (χ.ringHomComp _) (AddChar.zmodChar p hζ.pow_eq_one)`. -/
theorem algebraMap_stickelbergerGaussProduct_of_zpowers (m : ℕ) [NeZero m]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K] [IsGalois ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : (Ideal.absNorm P).Coprime m)
    {L : Type*} [Field L] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
    [IsCyclotomicExtension {p} K L] [Algebra (ZMod p) (𝓞 K ⧸ P)]
    (hcop : ((NumberField.discr K).natAbs).Coprime p)
    {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (hNP : Ideal.absNorm P = p) {χ : MulChar (ZMod p) (𝓞 K)} {g : (ZMod p)ˣ}
    (hg : Subgroup.zpowers g = ⊤) (hχm : χ (g : ZMod p) ^ m = 1)
    (hχP : Ideal.Quotient.mk P (χ⁻¹ (g : ZMod p)) =
      algebraMap (ZMod p) (𝓞 K ⧸ P) ((g : ZMod p) ^ ((p - 1) / m)))
    (x : stickelbergerDenominatorIdeal m) :
    algebraMap K L
        (stickelbergerGaussProduct m K P hP (Multiplicative.ofAdd x) : K) =
      ∏ a : (ZMod m)ˣ,
        ((IsCyclotomicExtension.galEquivProd ℚ K L p hcop hζ).symm
          ((galEquivZMod m K).symm a, 1)
            (gaussSum
              (χ.ringHomComp ((algebraMap K L).comp (algebraMap (𝓞 K) K)))
              (AddChar.zmodChar p hζ.pow_eq_one))) ^
          (x : MonoidAlgebra ℤ (ZMod m)ˣ).coeff a := by
  let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  rw [algebraMap_stickelbergerGaussProduct m K P hP hcop hζ x]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Ideal.gaussSum_inv_powerResidueSymbol_traceChar_eq_gaussSum_zmodChar P hNP _ hζ
    (Ideal.inv_powerResidueSymbol_algebraMap_eq_of_zpowers P hP hNP hg hχm hχP)]

/-- **Compatible degree-one Gauss data.** Bundles a degree-one prime ideal `P` of `𝓞 K` lying
over `(p)` (`Ideal.absNorm P = p` and `p.Coprime m`) together with a generator `gen` of
`(ZMod p)ˣ`. Its canonical inverse power-residue character `char` and primitive `m`-th root
`root = char gen` are derived from `Ideal.invPowerResidueMulChar`. -/
structure DegreeOneGaussData (m : ℕ) [NeZero m] (K : Type*) [Field K] [NumberField K]
    [HasEnoughRootsOfUnity (𝓞 K) m] (p : ℕ) [Fact p.Prime] where
  /-- The degree-one prime ideal `P` of `𝓞 K` lying over `(p)`. -/
  P : Ideal (𝓞 K)
  /-- `P` is a maximal ideal of `𝓞 K`. -/
  isMaximal : P.IsMaximal := by infer_instance
  /-- `P` lies over `(p) ⊆ ℤ`. -/
  liesOver : P.LiesOver (Ideal.span {(p : ℤ)}) := by infer_instance
  /-- `P` has degree one over `ℚ`: `Ideal.absNorm P = p`. -/
  absNorm_eq : Ideal.absNorm P = p
  /-- `p` is coprime to `m`. -/
  coprime : p.Coprime m
  /-- A primitive generator of `(ZMod p)ˣ`. -/
  gen : (ZMod p)ˣ
  /-- `gen` generates `(ZMod p)ˣ`. -/
  zpowers_gen : Subgroup.zpowers gen = ⊤

namespace DegreeOneGaussData

/-- Two compatible degree-one Gauss data with the same prime ideal `P` and generator `gen` are
equal. -/
@[ext]
theorem ext {d₁ d₂ : DegreeOneGaussData m K p} (hP : d₁.P = d₂.P) (hgen : d₁.gen = d₂.gen) :
    d₁ = d₂ := by
  cases d₁
  cases d₂
  dsimp only at hP hgen
  subst hP hgen
  rfl

/-- The canonical character `ZMod p →* 𝓞 K` attached to `d`, pulled back from
`(Ideal.powerResidueSymbol d.P m)⁻¹`. -/
noncomputable def char (d : DegreeOneGaussData m K p) : MulChar (ZMod p) (𝓞 K) :=
  letI := d.isMaximal
  letI := d.liesOver
  letI : Algebra (ZMod p) (𝓞 K ⧸ d.P) :=
    Ideal.Quotient.zmodAlgebraOfLiesOver d.P Ideal.IsPrime.ne_top' p hp.out
  d.P.invPowerResidueMulChar m

/-- The primitive `m`-th root of unity `d.char (d.gen : ZMod p) : 𝓞 K`. -/
noncomputable def root (d : DegreeOneGaussData m K p) : 𝓞 K :=
  d.char (d.gen : ZMod p)

/-- Generator evaluation: `d.char (d.gen : ZMod p) = d.root`. -/
theorem char_gen (d : DegreeOneGaussData m K p) : d.char (d.gen : ZMod p) = d.root := by
  rw [root]

/-- The ideal `d.P` has norm coprime to `m`. -/
theorem absNorm_coprime (d : DegreeOneGaussData m K p) : (Ideal.absNorm d.P).Coprime m :=
  d.absNorm_eq.symm ▸ d.coprime

/-- In degree-one Gauss data, `m ∣ p - 1`. -/
theorem dvd_sub_one (d : DegreeOneGaussData m K p) : m ∣ p - 1 := by
  have := d.isMaximal
  simpa only [d.absNorm_eq] using NumberField.dvd_absNorm_sub_one d.absNorm_coprime

private theorem invPowerResidueMulChar_isPrimitiveRoot (P : Ideal (𝓞 K)) [P.IsMaximal]
    (hNP : Ideal.absNorm P = p) (hcop : p.Coprime m)
    (g : (ZMod p)ˣ) (hg : Subgroup.zpowers g = ⊤) [Algebra (ZMod p) (𝓞 K ⧸ P)] :
    IsPrimitiveRoot (P.invPowerResidueMulChar m (g : ZMod p)) m := by
  let _ := Ideal.Quotient.field P
  let eQ : ZMod p ≃ₐ[ZMod p] (𝓞 K ⧸ P) := P.zmodAlgEquivQuot hp.out hNP
  let eU : (ZMod p)ˣ ≃* (𝓞 K ⧸ P)ˣ := Units.mapEquiv eQ.toRingEquiv.toMulEquiv
  have hug : ∀ u : (𝓞 K ⧸ P)ˣ, u ∈ Subgroup.zpowers (eU g) := by
    have hz : Subgroup.zpowers (eU g) = ⊤ := by
      rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers eU.toMonoidHom g, hg]
      exact eq_top_iff.mpr fun u _ ↦
        Subgroup.mem_map.mpr ⟨eU.symm u, Subgroup.mem_top _, eU.apply_symm_apply u⟩
    exact fun u ↦ hz ▸ Subgroup.mem_top u
  have hg_eq : ((eU g : (𝓞 K ⧸ P)ˣ) : 𝓞 K ⧸ P) = eQ (g : ZMod p) := by
    simp [eU, Units.coe_mapEquiv]
  rw [IsPrimitiveRoot.iff_orderOf, Ideal.invPowerResidueMulChar_apply,
    ← Ideal.zmodAlgEquivQuot_apply P hp.out hNP (g : ZMod p), ← hg_eq,
    MulChar.orderOf_apply_eq_orderOf _ hug, orderOf_inv,
    Ideal.orderOf_powerResidueSymbol (hNP ▸ hcop)]

/-- `d.root` is a primitive `m`-th root of unity in `𝓞 K`. -/
theorem isPrimitiveRoot_root (d : DegreeOneGaussData m K p) : IsPrimitiveRoot d.root m := by
  let _ := d.isMaximal
  let _ := d.liesOver
  let _ : Algebra (ZMod p) (𝓞 K ⧸ d.P) :=
    Ideal.Quotient.zmodAlgebraOfLiesOver d.P Ideal.IsPrime.ne_top' p hp.out
  exact invPowerResidueMulChar_isPrimitiveRoot d.P d.absNorm_eq d.coprime d.gen d.zpowers_gen

/-- Every compatible degree-one character agrees with `d.P.invPowerResidueMulChar m`. -/
theorem char_eq_invPowerResidueMulChar (d : DegreeOneGaussData m K p)
    [inst : Algebra (ZMod p) (𝓞 K ⧸ d.P)] :
    let _ := d.isMaximal
    d.char = d.P.invPowerResidueMulChar m := by
  have := d.isMaximal
  exact Ideal.invPowerResidueMulChar_congr_inst d.P m _ inst

/-- Comparison of `d.char` with `(Ideal.powerResidueSymbol d.P m)⁻¹` via `algebraMap`. -/
theorem inv_powerResidueSymbol_algebraMap_eq (d : DegreeOneGaussData m K p)
    [Algebra (ZMod p) (𝓞 K ⧸ d.P)] (t : ZMod p) :
    let _ := d.isMaximal
    (Ideal.powerResidueSymbol d.P m)⁻¹ (algebraMap (ZMod p) (𝓞 K ⧸ d.P) t) = d.char t := by
  dsimp only
  have := d.isMaximal
  rw [← Ideal.invPowerResidueMulChar_apply, d.char_eq_invPowerResidueMulChar]

/-- Compatibility congruence expressed via `algebraMap (ZMod p) (𝓞 K ⧸ d.P)`. -/
theorem mk_char_inv_gen_eq_algebraMap (d : DegreeOneGaussData m K p)
    [Algebra (ZMod p) (𝓞 K ⧸ d.P)] :
    Ideal.Quotient.mk d.P (d.char⁻¹ (d.gen : ZMod p)) =
      algebraMap (ZMod p) (𝓞 K ⧸ d.P) ((d.gen : ZMod p) ^ ((p - 1) / m)) := by
  have := d.isMaximal
  let _ := Ideal.Quotient.field d.P
  let u_g : (𝓞 K ⧸ d.P)ˣ := Units.map (algebraMap (ZMod p) (𝓞 K ⧸ d.P)).toMonoidHom d.gen
  have h1' : ((Ideal.powerResidueSymbol d.P m).toUnitHom u_g)⁻¹ = d.char.toUnitHom d.gen := by
    apply Units.ext
    rw [MulChar.coe_toUnitHom, ← Ideal.inv_apply_coe_eq_coe_inv]
    simpa [u_g] using d.inv_powerResidueSymbol_algebraMap_eq (d.gen : ZMod p)
  have h1 : d.char⁻¹ (d.gen : ZMod p) =
      Ideal.powerResidueSymbol d.P m (algebraMap (ZMod p) (𝓞 K ⧸ d.P) (d.gen : ZMod p)) := by
    rw [Ideal.inv_apply_coe_eq_coe_inv, ← h1', inv_inv, MulChar.coe_toUnitHom]
    simp [u_g]
  rw [h1, Ideal.mk_powerResidueSymbol d.absNorm_coprime, d.absNorm_eq, ← map_pow]

/-- Compatibility congruence: `d.char⁻¹ d.gen ≡ d.gen ^ ((p - 1) / m) (mod d.P)`. -/
theorem mk_char_inv_gen (d : DegreeOneGaussData m K p) :
    Ideal.Quotient.mk d.P (d.char⁻¹ (d.gen : ZMod p)) =
      (((d.gen : ZMod p) ^ ((p - 1) / m)).val : 𝓞 K ⧸ d.P) := by
  have := d.isMaximal
  have := d.liesOver
  let _ : Algebra (ZMod p) (𝓞 K ⧸ d.P) :=
    Ideal.Quotient.zmodAlgebraOfLiesOver d.P Ideal.IsPrime.ne_top' p hp.out
  rw [d.mk_char_inv_gen_eq_algebraMap]
  nth_rw 1 [← ZMod.natCast_zmod_val ((d.gen : ZMod p) ^ ((p - 1) / m))]
  rw [map_natCast]

/-- **Root-reduction equality.** The primitive `m`-th root of unity `d.root` reduces modulo `d.P`
to `(d.gen : ZMod p)⁻¹ ^ ((p - 1) / m)`. -/
theorem mk_root_eq_algebraMap (d : DegreeOneGaussData m K p) [Algebra (ZMod p) (𝓞 K ⧸ d.P)] :
    Ideal.Quotient.mk d.P d.root =
      algebraMap (ZMod p) (𝓞 K ⧸ d.P) (((d.gen : ZMod p)⁻¹) ^ ((p - 1) / m)) := by
  have := d.isMaximal; let _ := Ideal.Quotient.field d.P
  have hmk_mul : Ideal.Quotient.mk d.P d.root *
      algebraMap (ZMod p) (𝓞 K ⧸ d.P) ((d.gen : ZMod p) ^ ((p - 1) / m)) = 1 := by
    rw [← d.mk_char_inv_gen_eq_algebraMap, ← map_mul, ← d.char_gen,
      Ideal.inv_apply_coe_eq_coe_inv, ← MulChar.coe_toUnitHom, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, map_one]
  have hrhs_mul : algebraMap (ZMod p) (𝓞 K ⧸ d.P) (((d.gen : ZMod p)⁻¹) ^ ((p - 1) / m)) *
      algebraMap (ZMod p) (𝓞 K ⧸ d.P) ((d.gen : ZMod p) ^ ((p - 1) / m)) = 1 := by
    rw [← map_mul, ← mul_pow, inv_mul_cancel₀ d.gen.ne_zero, one_pow, map_one]
  have hne : algebraMap (ZMod p) (𝓞 K ⧸ d.P) ((d.gen : ZMod p) ^ ((p - 1) / m)) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ ((map_ne_zero_iff _ (RingHom.injective _)).mpr d.gen.ne_zero)
  exact mul_right_cancel₀ hne (hmk_mul.trans hrhs_mul.symm)

/-- Comparison between the native Gauss sum over `𝓞 K ⧸ d.P` and the `ZMod p` Gauss sum of
`d.char`. -/
theorem gaussSum_inv_powerResidueSymbol_eq (d : DegreeOneGaussData m K p)
    [Fintype (𝓞 K ⧸ d.P)] [Algebra (ZMod p) (𝓞 K ⧸ d.P)]
    {L : Type*} [CommRing L] (f : 𝓞 K →+* L) {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    let _ := d.isMaximal
    gaussSum ((Ideal.powerResidueSymbol d.P m)⁻¹.ringHomComp f)
        (AddChar.traceChar (𝓞 K ⧸ d.P) hζ) =
      gaussSum (d.char.ringHomComp f) (AddChar.zmodChar p hζ.pow_eq_one) :=
  have := d.isMaximal
  Ideal.gaussSum_inv_powerResidueSymbol_traceChar_eq_gaussSum_zmodChar d.P d.absNorm_eq f hζ
    d.inv_powerResidueSymbol_algebraMap_eq

/-- Degree-one compositum formula for `stickelbergerGaussProduct` attached to `d`. -/
theorem algebraMap_stickelbergerGaussProduct (d : DegreeOneGaussData m K p)
    [IsCyclotomicExtension {m} ℚ K] [IsGalois ℚ K]
    {L : Type*} [Field L] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
    [IsCyclotomicExtension {p} K L] [Algebra (ZMod p) (𝓞 K ⧸ d.P)]
    (hcop : ((NumberField.discr K).natAbs).Coprime p)
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (x : stickelbergerDenominatorIdeal m) :
    let _ := d.isMaximal
    algebraMap K L
        (stickelbergerGaussProduct m K d.P d.absNorm_coprime (Multiplicative.ofAdd x) : K) =
      ∏ a : (ZMod m)ˣ,
        ((IsCyclotomicExtension.galEquivProd ℚ K L p hcop hζ).symm
          ((galEquivZMod m K).symm a, 1)
            (gaussSum
              (d.char.ringHomComp ((algebraMap K L).comp (algebraMap (𝓞 K) K)))
              (AddChar.zmodChar p hζ.pow_eq_one))) ^
          (x : MonoidAlgebra ℤ (ZMod m)ˣ).coeff a :=
  have := d.isMaximal; have := d.liesOver
  algebraMap_stickelbergerGaussProduct_of_zpowers m K d.P d.absNorm_coprime hcop hζ
    d.absNorm_eq d.zpowers_gen (d.char_gen.symm ▸ d.isPrimitiveRoot_root.pow_eq_one)
    d.mk_char_inv_gen_eq_algebraMap x

private theorem char_unitHom_pow_eq_one (d : DegreeOneGaussData m K p) :
    (d.char.toUnitHom d.gen) ^ m = 1 :=
  Units.ext (by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, MulChar.coe_toUnitHom, d.char_gen] using
      d.isPrimitiveRoot_root.pow_eq_one)

private theorem char_pow_eq_one (d : DegreeOneGaussData m K p) (t : (ZMod p)ˣ) :
    d.char (t : ZMod p) ^ m = 1 := by
  have hord : orderOf d.char = m := by
    rw [← d.char.orderOf_apply_eq_orderOf (fun x ↦ d.zpowers_gen ▸ Subgroup.mem_top x),
      d.char_gen, ← d.isPrimitiveRoot_root.eq_orderOf]
  have hpow : d.char ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp hord.dvd
  rw [← MulChar.pow_apply_coe, hpow, MulChar.one_apply_coe]

/-- Construct compatible degree-one Gauss data from a prime ideal `P` of `𝓞 K` lying over `(p)`
with norm `p` coprime to `m` and any generator `g` of `(ZMod p)ˣ`. -/
noncomputable def ofIdeal (m : ℕ) [NeZero m] {K : Type*} [Field K] [NumberField K]
    [HasEnoughRootsOfUnity (𝓞 K) m] {p : ℕ} [Fact p.Prime]
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})]
    (hNP : Ideal.absNorm P = p) (hcop : p.Coprime m)
    (g : (ZMod p)ˣ) (hg : Subgroup.zpowers g = ⊤) :
    DegreeOneGaussData m K p :=
  { P, absNorm_eq := hNP, coprime := hcop, gen := g, zpowers_gen := hg }

/-- The underlying prime ideal of `ofIdeal` is `P`. -/
@[simp] theorem ofIdeal_P (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})]
    (hNP : Ideal.absNorm P = p) (hcop : p.Coprime m)
    (g : (ZMod p)ˣ) (hg : Subgroup.zpowers g = ⊤) :
    (ofIdeal m P hNP hcop g hg).P = P := by
  rw [ofIdeal]

/-- The generator of `ofIdeal` is `g`. -/
@[simp] theorem ofIdeal_gen (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})]
    (hNP : Ideal.absNorm P = p) (hcop : p.Coprime m)
    (g : (ZMod p)ˣ) (hg : Subgroup.zpowers g = ⊤) :
    (ofIdeal m P hNP hcop g hg).gen = g := by
  rw [ofIdeal]

/-- The character attached to `ofIdeal` is `P.invPowerResidueMulChar m`. -/
theorem ofIdeal_char (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})]
    (hNP : Ideal.absNorm P = p) (hcop : p.Coprime m)
    (g : (ZMod p)ˣ) (hg : Subgroup.zpowers g = ⊤) [Algebra (ZMod p) (𝓞 K ⧸ P)] :
    (ofIdeal m P hNP hcop g hg).char = P.invPowerResidueMulChar m := by
  unfold ofIdeal
  exact DegreeOneGaussData.char_eq_invPowerResidueMulChar _

/-- **Existence of compatible degree-one Gauss data.** In any `m`-th cyclotomic extension
`K / ℚ`, compatible degree-one Gauss data exists at every rational prime `p ≡ 1 (mod m)`. -/
theorem _root_.TauCeti.nonempty_degreeOneGaussData_of_dvd_sub_one {m : ℕ} [NeZero m]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {p : ℕ} [hp : Fact p.Prime] (hm : m ∣ p - 1) :
    Nonempty (DegreeOneGaussData m K p) := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hcop : p.Coprime m := Nat.coprime_of_dvd' fun k _ hkp hkm ↦ by
    have := Nat.dvd_sub hkp (hkm.trans hm); rwa [Nat.sub_sub_self hp1] at this
  have hpm : ¬ p ∣ m := (Nat.Prime.coprime_iff_not_dvd hp.out).1 hcop
  have hp_mod : (p : ZMod m) = 1 := by
    have hmod : p ≡ 1 [MOD m] := ((Nat.modEq_iff_dvd' hp1).2 hm).symm
    simpa only [← ZMod.natCast_eq_natCast_iff, Nat.cast_one] using hmod
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp.out).irreducible
  obtain ⟨P, _, _⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (Ideal.span {(p : ℤ)})
    (S := 𝓞 K)
  have hNP : Ideal.absNorm P = p := by
    rw [NumberField.absNorm_eq_pow_orderOf (n := m) (k := 0) (m := m) (by simp) hpm P, hp_mod,
      orderOf_one, pow_one]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  exact ⟨DegreeOneGaussData.ofIdeal m P hNP hcop g (eq_top_iff.mpr fun x _ ↦ hg x)⟩

/-- **Transport of compatible degree-one Gauss data** along a field isomorphism
`e : K ≃+* K'`. -/
noncomputable def map {K' : Type*} [Field K'] [NumberField K']
    [HasEnoughRootsOfUnity (𝓞 K') m] (e : K ≃+* K') (d : DegreeOneGaussData m K p) :
    DegreeOneGaussData m K' p :=
  letI := d.isMaximal
  letI := d.liesOver
  let eO := NumberField.RingOfIntegers.mapRingEquiv e
  { P := d.P.map eO
    isMaximal := Ideal.map_isMaximal_of_equiv eO (p := d.P)
    liesOver := Ideal.map_equiv_liesOver d.P (Ideal.span {(p : ℤ)}) eO.toIntAlgEquiv
    absNorm_eq := by rw [Ideal.absNorm_map_of_ringEquiv eO d.P, d.absNorm_eq]
    coprime := d.coprime
    gen := d.gen
    zpowers_gen := d.zpowers_gen }

/-- Transporting `DegreeOneGaussData` along `e` maps the prime ideal `d.P` to `d.P.map eO`. -/
@[simp] theorem map_P {K' : Type*} [Field K'] [NumberField K'] [HasEnoughRootsOfUnity (𝓞 K') m]
    (e : K ≃+* K') (d : DegreeOneGaussData m K p) :
    (d.map e).P = d.P.map (NumberField.RingOfIntegers.mapRingEquiv e) := by
  rw [map]

/-- Transporting `DegreeOneGaussData` along `e` preserves the generator `d.gen`. -/
@[simp] theorem map_gen {K' : Type*} [Field K'] [NumberField K'] [HasEnoughRootsOfUnity (𝓞 K') m]
    (e : K ≃+* K') (d : DegreeOneGaussData m K p) : (d.map e).gen = d.gen := by
  rw [map]

/-- Transporting `DegreeOneGaussData` along `e` postcomposes `d.char` with `mapRingEquiv e`. -/
@[simp] theorem map_char {K' : Type*} [Field K'] [NumberField K']
    [HasEnoughRootsOfUnity (𝓞 K') m] (e : K ≃+* K') (d : DegreeOneGaussData m K p) :
    (d.map e).char = d.char.ringHomComp (NumberField.RingOfIntegers.mapRingEquiv e).toRingHom := by
  have := d.isMaximal; have := d.liesOver
  let eO := NumberField.RingOfIntegers.mapRingEquiv e
  have := (d.map e).isMaximal; have := (d.map e).liesOver
  let _ : Algebra (ZMod p) (𝓞 K ⧸ d.P) :=
    Ideal.Quotient.zmodAlgebraOfLiesOver d.P Ideal.IsPrime.ne_top' p hp.out
  let _ : Algebra (ZMod p) (𝓞 K' ⧸ (d.map e).P) :=
    Ideal.Quotient.zmodAlgebraOfLiesOver (d.map e).P Ideal.IsPrime.ne_top' p hp.out
  let eQ : 𝓞 K ⧸ d.P ≃+* 𝓞 K' ⧸ (d.map e).P := Ideal.quotientEquiv d.P (d.map e).P eO (map_P e d)
  refine MulChar.ext fun t ↦ ?_
  rw [(d.map e).char_eq_invPowerResidueMulChar, Ideal.invPowerResidueMulChar_apply,
    MulChar.ringHomComp_apply, d.char_eq_invPowerResidueMulChar, Ideal.invPowerResidueMulChar_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  have hQ : eQ (algebraMap (ZMod p) (𝓞 K ⧸ d.P) t) =
      algebraMap (ZMod p) (𝓞 K' ⧸ (d.map e).P) t := by
    rw [← ZMod.natCast_zmod_val (t : ZMod p), map_natCast, map_natCast, map_natCast]
  rw [← hQ]
  exact (MulChar.map_inv_apply_of_map_apply (f := eO.toRingHom)
    (Ideal.map_powerResidueSymbol_quotientEquiv d.P eO (d.map e).P (map_P e d)) _).symm

/-- Transporting `DegreeOneGaussData` along `e` maps the root `d.root` via `mapRingEquiv e`. -/
@[simp] theorem map_root {K' : Type*} [Field K'] [NumberField K']
    [HasEnoughRootsOfUnity (𝓞 K') m] (e : K ≃+* K') (d : DegreeOneGaussData m K p) :
    (d.map e).root = NumberField.RingOfIntegers.mapRingEquiv e d.root := by
  rw [← (d.map e).char_gen, map_char, map_gen, MulChar.ringHomComp_apply, d.char_gen]
  rfl

/-- Transporting `DegreeOneGaussData` along `RingEquiv.refl K` is the identity. -/
@[simp] theorem map_refl (d : DegreeOneGaussData m K p) :
    d.map (RingEquiv.refl K) = d := by
  refine ext ?_ (by simp)
  rw [map_P, NumberField.RingOfIntegers.mapRingEquiv_refl, ← Ideal.map_coe,
    RingEquiv.toRingHom_refl, Ideal.map_id]

/-- Transporting `DegreeOneGaussData` along a composite of field isomorphisms composes. -/
@[simp] theorem map_trans {K' K'' : Type*} [Field K'] [NumberField K']
    [HasEnoughRootsOfUnity (𝓞 K') m] [Field K''] [NumberField K'']
    [HasEnoughRootsOfUnity (𝓞 K'') m] (e₁ : K ≃+* K') (e₂ : K' ≃+* K'')
    (d : DegreeOneGaussData m K p) :
    (d.map e₁).map e₂ = d.map (e₁.trans e₂) := by
  refine ext ?_ (by simp)
  rw [map_P, map_P, map_P, NumberField.RingOfIntegers.mapRingEquiv_trans,
    ← Ideal.map_coe (NumberField.RingOfIntegers.mapRingEquiv e₁),
    ← Ideal.map_coe (NumberField.RingOfIntegers.mapRingEquiv e₂),
    ← Ideal.map_coe ((NumberField.RingOfIntegers.mapRingEquiv e₁).trans
      (NumberField.RingOfIntegers.mapRingEquiv e₂)),
    RingEquiv.toRingHom_trans, Ideal.map_map]

/-- Transporting `stickelbergerGaussProduct` along `e : K ≃+* K'` matches `d.map e`. -/
theorem map_stickelbergerGaussProduct {K' : Type*} [Field K'] [NumberField K']
    [IsCyclotomicExtension {m} ℚ K] [IsCyclotomicExtension {m} ℚ K']
    (e : K ≃+* K') (d : DegreeOneGaussData m K p)
    (x : stickelbergerDenominatorIdeal m) :
    let _ := d.isMaximal; let _ := (d.map e).isMaximal
    e (stickelbergerGaussProduct m K d.P d.absNorm_coprime (Multiplicative.ofAdd x) : K) =
      (stickelbergerGaussProduct m K' (d.map e).P (d.map e).absNorm_coprime
        (Multiplicative.ofAdd x) : K') :=
  have := d.isMaximal; have := (d.map e).isMaximal
  TauCeti.map_stickelbergerGaussProduct m (e := (e : K →+* K'))
    d.P d.absNorm_coprime (d.map e).absNorm_coprime (by rw [map_P]; rfl) x

/-- **Galois transport of compatible degree-one Gauss data** by `τ : Gal(K/ℚ)`. -/
noncomputable def smul (τ : Gal(K/ℚ)) (d : DegreeOneGaussData m K p) :
    DegreeOneGaussData m K p := d.map τ.toRingEquiv

/-- Galois transport `d.smul τ` acts on the underlying prime ideal by `τ • d.P`. -/
@[simp] theorem smul_P (τ : Gal(K/ℚ)) (d : DegreeOneGaussData m K p) :
    (d.smul τ).P = τ • d.P := by simp [smul]

/-- Galois transport `d.smul τ` preserves the generator `d.gen`. -/
@[simp] theorem smul_gen (τ : Gal(K/ℚ)) (d : DegreeOneGaussData m K p) :
    (d.smul τ).gen = d.gen := by simp [smul]

private theorem mapRingEquiv_toRingEquiv_eq_smul (τ : Gal(K/ℚ)) (z : 𝓞 K) :
    NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv z = τ • z :=
  FaithfulSMul.algebraMap_injective (𝓞 K) K <| by
    rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
      NumberField.RingOfIntegers.mapRingEquiv_apply, AlgEquiv.coe_toRingEquiv,
      NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_smul_eq_apply]

/-- Galois transport `d.smul τ` acts on the primitive `m`-th root `d.root` by `τ • d.root`. -/
@[simp] theorem smul_root (τ : Gal(K/ℚ)) (d : DegreeOneGaussData m K p) :
    (d.smul τ).root = τ • d.root := by
  rw [smul, map_root, mapRingEquiv_toRingEquiv_eq_smul]

/-- Galois transport `d.smul τ` raises `d.char` to the cyclotomic power
`(galEquivZMod m K τ : ZMod m).val`. -/
theorem smul_char [IsCyclotomicExtension {m} ℚ K] (τ : Gal(K/ℚ))
    (d : DegreeOneGaussData m K p) :
    (d.smul τ).char = d.char ^ (galEquivZMod m K τ : ZMod m).val := by
  refine MulChar.ext fun t ↦ ?_
  rw [smul, map_char, MulChar.ringHomComp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    mapRingEquiv_toRingEquiv_eq_smul,
    IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq m K τ (char_pow_eq_one d t),
    MulChar.pow_apply_coe]

/-- Galois transport by `1 : Gal(K/ℚ)` is the identity. -/
@[simp] theorem smul_one (d : DegreeOneGaussData m K p) :
    d.smul 1 = d := by
  ext <;> simp

/-- Galois transport by `τ₁` then `τ₂` equals transport by `τ₂ * τ₁`. -/
@[simp] theorem smul_smul (τ₁ τ₂ : Gal(K/ℚ)) (d : DegreeOneGaussData m K p) :
    (d.smul τ₁).smul τ₂ = d.smul (τ₂ * τ₁) := by
  ext <;> simp [mul_smul]

/-- **Generator reindexing at a fixed prime ideal.** Replacing `d.gen` by another generator `g'`
of `(ZMod p)ˣ` preserves `d.P` and `d.char`, updating `root` to `d.char g'`. -/
noncomputable def withGen (d : DegreeOneGaussData m K p) (g' : (ZMod p)ˣ)
    (hg' : Subgroup.zpowers g' = ⊤) : DegreeOneGaussData m K p :=
  have := d.isMaximal; have := d.liesOver
  ofIdeal m d.P d.absNorm_eq d.coprime g' hg'

/-- Reindexing the generator preserves `d.P`. -/
@[simp] theorem withGen_P (d : DegreeOneGaussData m K p) (g' : (ZMod p)ˣ)
    (hg' : Subgroup.zpowers g' = ⊤) : (d.withGen g' hg').P = d.P := by
  rw [withGen, ofIdeal_P]

/-- Reindexing the generator updates `gen` to `g'`. -/
@[simp] theorem withGen_gen (d : DegreeOneGaussData m K p) (g' : (ZMod p)ˣ)
    (hg' : Subgroup.zpowers g' = ⊤) : (d.withGen g' hg').gen = g' := by
  rw [withGen, ofIdeal_gen]

/-- Reindexing the generator preserves `d.char`. -/
@[simp] theorem withGen_char (d : DegreeOneGaussData m K p) (g' : (ZMod p)ˣ)
    (hg' : Subgroup.zpowers g' = ⊤) : (d.withGen g' hg').char = d.char := by
  have := d.isMaximal; have := d.liesOver
  let _ : Algebra (ZMod p) (𝓞 K ⧸ d.P) :=
    Ideal.Quotient.zmodAlgebraOfLiesOver d.P Ideal.IsPrime.ne_top' p hp.out
  exact (ofIdeal_char d.P d.absNorm_eq d.coprime g' hg').trans
    d.char_eq_invPowerResidueMulChar.symm

/-- Reindexing the generator updates `root` to `d.char g'`. -/
@[simp] theorem withGen_root (d : DegreeOneGaussData m K p) (g' : (ZMod p)ˣ)
    (hg' : Subgroup.zpowers g' = ⊤) : (d.withGen g' hg').root = d.char (g' : ZMod p) := by
  rw [← (d.withGen g' hg').char_gen, withGen_gen, withGen_char]

/-- Reindexing by the current generator `d.gen` is the identity. -/
@[simp] theorem withGen_self (d : DegreeOneGaussData m K p) :
    d.withGen d.gen d.zpowers_gen = d := by
  ext <;> simp

/-- Reindexing the generator twice keeps the second generator. -/
@[simp] theorem withGen_withGen (d : DegreeOneGaussData m K p) (g₁ g₂ : (ZMod p)ˣ)
    (hg₁ : Subgroup.zpowers g₁ = ⊤) (hg₂ : Subgroup.zpowers g₂ = ⊤) :
    (d.withGen g₁ hg₁).withGen g₂ hg₂ = d.withGen g₂ hg₂ := by
  ext <;> simp

private theorem invPowerResidueMulChar_eq_of_P_eq {P₁ P₂ : Ideal (𝓞 K)}
    (hmax₁ : P₁.IsMaximal) (hmax₂ : P₂.IsMaximal)
    (hlo₁ : P₁.LiesOver (Ideal.span {(p : ℤ)})) (hlo₂ : P₂.LiesOver (Ideal.span {(p : ℤ)}))
    (hP : P₁ = P₂) :
    @Ideal.invPowerResidueMulChar K _ _ P₁ hmax₁ m _ _ p _
      (Ideal.Quotient.zmodAlgebraOfLiesOver P₁ Ideal.IsPrime.ne_top' p hp.out) =
      @Ideal.invPowerResidueMulChar K _ _ P₂ hmax₂ m _ _ p _
        (Ideal.Quotient.zmodAlgebraOfLiesOver P₂ Ideal.IsPrime.ne_top' p hp.out) := by
  subst hP
  exact Ideal.invPowerResidueMulChar_congr_inst P₁ m _ _

/-- Any two compatible degree-one data over the same prime ideal have the same character,
independently of the chosen generator. -/
theorem char_eq_of_P_eq (d₁ d₂ : DegreeOneGaussData m K p) (hP : d₁.P = d₂.P) :
    d₁.char = d₂.char := by
  have := d₁.isMaximal; have := d₁.liesOver
  let _ : Algebra (ZMod p) (𝓞 K ⧸ d₁.P) :=
    Ideal.Quotient.zmodAlgebraOfLiesOver d₁.P Ideal.IsPrime.ne_top' p hp.out
  have h12 := invPowerResidueMulChar_eq_of_P_eq (m := m) d₁.isMaximal d₂.isMaximal
    d₁.liesOver d₂.liesOver hP
  have := d₂.isMaximal; have := d₂.liesOver
  let _ : Algebra (ZMod p) (𝓞 K ⧸ d₂.P) :=
    Ideal.Quotient.zmodAlgebraOfLiesOver d₂.P Ideal.IsPrime.ne_top' p hp.out
  exact (d₁.char_eq_invPowerResidueMulChar.trans h12).trans d₂.char_eq_invPowerResidueMulChar.symm

/-- Changing the generator to `g' = d.gen ^ k` with `k ≡ 1 (mod m)` preserves `d.root`. -/
theorem withGen_root_eq_of_zpow (d : DegreeOneGaussData m K p) (g' : (ZMod p)ˣ)
    (hg' : Subgroup.zpowers g' = ⊤) {k : ℤ} (hg'k : g' = d.gen ^ k) (hk : (k : ZMod m) = 1) :
    (d.withGen g' hg').root = d.root := by
  have h1 : d.char.toUnitHom d.gen ^ k = d.char.toUnitHom d.gen := by
    rw [zpow_eq_zpow_emod' k (char_unitHom_pow_eq_one d),
      (ZMod.intCast_eq_intCast_iff' k 1 m).mp (by simpa using hk),
      ← zpow_eq_zpow_emod' 1 (char_unitHom_pow_eq_one d), zpow_one]
  rw [withGen_root, ← MulChar.coe_toUnitHom, hg'k, map_zpow, h1, MulChar.coe_toUnitHom,
    d.char_gen]

/-- **Simultaneous Galois and generator reindexing.** Applying `τ : Gal(K/ℚ)` to `d.P` while
replacing `d.gen` by a generator `g'` with `g' ^ k = d.gen` and
`(k : ZMod m) = galEquivZMod m K τ` preserves the primitive `m`-th root `d.root`. -/
theorem smul_withGen_root_eq [IsCyclotomicExtension {m} ℚ K] (τ : Gal(K/ℚ))
    (d : DegreeOneGaussData m K p) (g' : (ZMod p)ˣ) (hg' : Subgroup.zpowers g' = ⊤)
    {k : ℤ} (hgk : g' ^ k = d.gen) (hk : (k : ZMod m) = galEquivZMod m K τ) :
    ((d.smul τ).withGen g' hg').root = d.root := by
  have hm_pow : d.char.toUnitHom g' ^ m = 1 := by
    simpa using char_unitHom_pow_eq_one (d.withGen g' hg')
  have hpow : d.char.toUnitHom g' ^ ((galEquivZMod m K τ : ZMod m).val : ℤ) =
      d.char.toUnitHom g' ^ k := by
    rw [zpow_eq_zpow_emod' _ hm_pow, zpow_eq_zpow_emod' k hm_pow,
      (ZMod.intCast_eq_intCast_iff' _ k m).mp (by simp [hk])]
  rw [withGen_root, smul_char, MulChar.pow_apply_coe, ← MulChar.coe_toUnitHom,
    ← Units.val_pow_eq_pow_val, ← zpow_natCast, hpow, ← map_zpow, hgk, MulChar.coe_toUnitHom,
    d.char_gen]

end DegreeOneGaussData

end DegreeOne

end TauCeti
