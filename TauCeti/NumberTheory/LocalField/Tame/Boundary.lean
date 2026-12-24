/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Henselian
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.RingTheory.Henselian.Teichmuller.Basic
public import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.SymbolGroup
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.RingTheory.MilnorK.UniqueDivisibility

/-!
# The tame boundary on `K₂` of a local field

Let `K` be a nonarchimedean local field with residue field `𝓀[K]` of cardinality `q`. The **tame
boundary** is the homomorphism `∂ : K₂(K) → 𝓀[K]ˣ`, on Matsumoto's presentation
`TauCeti.SymbolGroup K` of `K₂(K)`, which is the tame symbol of the normalized valuation of `K`. For
a uniformizer `π` and units `u`, `w` of `𝒪[K]` with residues `a`, `b`, it is given by

`∂{π ^ r u, π ^ s w} = (-1) ^ (r s) · a ^ s · b ^ (-r)`.

So `∂` kills the symbols of two units and `∂{u, π} = a`; these two properties determine it.

The kernel of `∂` is the **tame kernel**. Multiplication by `m` is bijective on it for every `m`
invertible in `𝓀[K]`. Since `q - 1` is such an `m` and kills `𝓀[K]ˣ`, there is no nonzero
homomorphism from `𝓀[K]ˣ` to the tame kernel, and so `∂` has exactly one section. It is
`a ↦ {ω(a), π}`, where `ω(a) ∈ 𝒪[K]ˣ` is the Teichmüller representative of `a`; in particular this
symbol does not depend on the uniformizer `π`. The section gives a canonical decomposition of
`K₂(K)` as the direct sum of the tame kernel and a cyclic group of order `q - 1`.

## Main definitions

* `TauCeti.SymbolGroup.tameBoundary K`: the tame boundary `∂ : K₂(K) → 𝓀[K]ˣ`, written additively.
* `TauCeti.SymbolGroup.tameKernel K`: its kernel.
* `TauCeti.SymbolGroup.tameSection K`: the section `a ↦ {ω(a), π}` of the tame boundary.

## Main results

* `TauCeti.SymbolGroup.tameBoundary_symbol_zpow_mul_zpow_mul`: the coordinate formula for `∂`.
* `TauCeti.SymbolGroup.eq_tameBoundary_iff`: the characterization of `∂` by its values on `{u, w}`
  and `{u, π}`.
* `TauCeti.SymbolGroup.bijective_nsmul_tameKernel`: the tame kernel is uniquely `m`-divisible for
  `m` invertible in the residue field.
* `TauCeti.SymbolGroup.tameSection_ofMul`: `tameSection K` sends `a` to `{ω(a), π}` for every
  uniformizer `π`.
* `TauCeti.SymbolGroup.eq_tameSection_iff`: it is the only section of `∂`.
* `TauCeti.SymbolGroup.isCompl_tameKernel_range_tameSection`: `K₂(K)` is the direct sum of the tame
  kernel and the image of the section.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, Lemma 6.3, whose tame symbol
  is the inverse of the one used here.
-/

public section

noncomputable section

open IsLocalRing ValuativeRel

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace SymbolGroup

/-- The valuation rings of `K` attached to the normalized valuation and to `valuation K` have the
same elements, so their residue fields are isomorphic. -/
private def residueFieldEquiv :
    ResidueField (valuation K).discreteNormalization.valuationSubring ≃+* 𝓀[K] :=
  ResidueField.mapEquiv <| (RingEquiv.refl K).restrict
    (valuation K).discreteNormalization.valuationSubring 𝒪[K] fun x ↦ by
      rw [Valuation.valuationSubring_discreteNormalization, Valuation.mem_valuationSubring_iff,
        RingEquiv.refl_apply, Valuation.mem_integer_iff]

/-- The **tame boundary** `∂ : K₂(K) → 𝓀[K]ˣ` of a nonarchimedean local field `K`: the tame symbol
of the normalized valuation on the symbol group of `K`, with values in the residue field of
`𝒪[K]`. It sends `{u, π}` to the residue of `u`, for a unit `u` of `𝒪[K]` and a uniformizer `π`. -/
def tameBoundary : SymbolGroup K →+ Additive 𝓀[K]ˣ :=
  (Units.map (residueFieldEquiv K : _ →* 𝓀[K])).toAdditive.comp
    (valuation K).discreteNormalization.tameSymbolHom

/-- The **tame kernel** of a nonarchimedean local field `K`: the kernel of the tame boundary
`K₂(K) → 𝓀[K]ˣ`. -/
def tameKernel : AddSubgroup (SymbolGroup K) :=
  (tameBoundary K).ker

variable {K}

/-- A class lies in the tame kernel exactly when the tame boundary kills it. -/
@[simp]
theorem mem_tameKernel_iff {x : SymbolGroup K} : x ∈ tameKernel K ↔ tameBoundary K x = 0 :=
  AddMonoidHom.mem_ker

/-- The tame kernel is the kernel of the tame boundary. -/
theorem tameKernel_def : tameKernel K = (tameBoundary K).ker :=
  (rfl)

/-- The unit of the valuation ring of the normalized valuation given by a unit of `𝒪[K]`. -/
private def toUnitGroup (u : 𝒪[K]ˣ) :
    (valuation K).discreteNormalization.valuationSubring.unitGroup :=
  ⟨Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u, by
    rw [Valuation.valuationSubring_discreteNormalization, Valuation.mem_unitGroup_iff]
    exact Valuation.Integers.valuation_unit (Valuation.integer.integers _) u⟩

private theorem coe_toUnitGroup (u : 𝒪[K]ˣ) :
    (toUnitGroup u : Kˣ) = Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u :=
  rfl

private theorem toUnitGroup_surjective : Function.Surjective (toUnitGroup (K := K)) := by
  rintro ⟨x, hx⟩
  rw [Valuation.valuationSubring_discreteNormalization, Valuation.mem_unitGroup_iff] at hx
  have hv := Valuation.integer.integers (valuation K)
  obtain ⟨y, hy⟩ := hv.exists_of_le_one hx.le
  obtain ⟨u, rfl⟩ := hv.isUnit_of_one' (hy ▸ hx)
  exact ⟨u, Subtype.ext (Units.ext hy)⟩

/-- The residue of `toUnitGroup u`, read in `𝓀[K]`, is the residue of `u`. -/
private theorem unitsMap_residueFieldEquiv (u : 𝒪[K]ˣ) :
    Units.map (residueFieldEquiv K : _ →* 𝓀[K])
        ((valuation K).discreteNormalization.valuationSubring.unitGroupToResidueFieldUnits
          (toUnitGroup u)) =
      Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u := by
  ext
  rw [Units.coe_map, Units.coe_map, MonoidHom.coe_ofClass, MonoidHom.coe_ofClass,
    ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, ← residue_def]
  exact ResidueField.map_residue _ _

private theorem ord_eq_one {π : Kˣ} (hπ : IsUniformizer K π) :
    (valuation K).discreteNormalization.ord (π : K) = 1 := by
  rw [← toAdd_normalizedValuation_eq_ord, (isUniformizer_def π).1 hπ, toAdd_ofAdd]

/-- **The coordinate formula for the tame boundary.** For a uniformizer `π` and units `u`, `w` of
`𝒪[K]` with residues `a`, `b`, the tame boundary of `{π ^ r u, π ^ s w}` is
`(-1) ^ (r s) · a ^ s · b ^ (-r)`. -/
theorem tameBoundary_symbol_zpow_mul_zpow_mul {π : Kˣ} (hπ : IsUniformizer K π) (r s : ℤ)
    (u w : 𝒪[K]ˣ) :
    tameBoundary K (symbol (π ^ r * Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u)
        (π ^ s * Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) w)) =
      .ofMul (tameCoordinate r s (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u)
        (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) w)) := by
  rw [← coe_toUnitGroup, ← coe_toUnitGroup, tameBoundary, AddMonoidHom.comp_apply,
    Valuation.tameSymbolHom_symbol, Valuation.tameSymbol_zpow_mul_zpow_mul _ (ord_eq_one hπ),
    ← unitsMap_residueFieldEquiv, ← unitsMap_residueFieldEquiv]
  exact congrArg Additive.ofMul (map_tameCoordinate (residueFieldEquiv K).toRingHom r s _ _)

/-- The tame boundary vanishes on the symbol of two units of `𝒪[K]`. -/
@[simp]
theorem tameBoundary_symbol_units (u w : 𝒪[K]ˣ) :
    tameBoundary K (symbol (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u)
      (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) w)) = 0 := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  simpa using tameBoundary_symbol_zpow_mul_zpow_mul hπ 0 0 u w

/-- The tame boundary sends `{u, π}` to the residue of `u`, for a unit `u` of `𝒪[K]` and a
uniformizer `π`. -/
theorem tameBoundary_symbol_uniformizer {π : Kˣ} (hπ : IsUniformizer K π) (u : 𝒪[K]ˣ) :
    tameBoundary K (symbol (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u) π) =
      .ofMul (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u) := by
  simpa using tameBoundary_symbol_zpow_mul_zpow_mul hπ 0 1 u 1

/-- Two homomorphisms out of `K₂(K)` agree if they agree on the symbols `{u, w}` and `{u, π}`, for
units `u`, `w` of `𝒪[K]` and one uniformizer `π`. -/
theorem addMonoidHom_ext_of_isUniformizer {A : Type*} [AddMonoid A] {φ ψ : SymbolGroup K →+ A}
    {π : Kˣ} (hπ : IsUniformizer K π)
    (huw : ∀ u w : 𝒪[K]ˣ, φ (symbol (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u)
        (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) w)) =
      ψ (symbol (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u)
        (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) w)))
    (huπ : ∀ u : 𝒪[K]ˣ, φ (symbol (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u) π) =
      ψ (symbol (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u) π)) : φ = ψ := by
  refine (valuation K).discreteNormalization.symbolGroup_hom_ext (ord_eq_one hπ)
    (fun u w ↦ ?_) fun u ↦ ?_
  · obtain ⟨u, rfl⟩ := toUnitGroup_surjective u
    obtain ⟨w, rfl⟩ := toUnitGroup_surjective w
    exact huw u w
  · obtain ⟨u, rfl⟩ := toUnitGroup_surjective u
    exact huπ u

/-- **Characterization of the tame boundary.** For a uniformizer `π`, a homomorphism
`K₂(K) → 𝓀[K]ˣ` is the tame boundary exactly when it kills the symbols `{u, w}` of two units of
`𝒪[K]` and sends `{u, π}` to the residue of `u`. -/
theorem eq_tameBoundary_iff {π : Kˣ} (hπ : IsUniformizer K π)
    (φ : SymbolGroup K →+ Additive 𝓀[K]ˣ) :
    φ = tameBoundary K ↔
      (∀ u w : 𝒪[K]ˣ, φ (symbol (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u)
        (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) w)) = 0) ∧
      ∀ u : 𝒪[K]ˣ, φ (symbol (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u) π) =
        .ofMul (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u) := by
  refine ⟨?_, fun ⟨huw, huπ⟩ ↦ addMonoidHom_ext_of_isUniformizer hπ (fun u w ↦ ?_) fun u ↦ ?_⟩
  · rintro rfl
    exact ⟨tameBoundary_symbol_units, tameBoundary_symbol_uniformizer hπ⟩
  · rw [huw, tameBoundary_symbol_units]
  · rw [huπ, tameBoundary_symbol_uniformizer hπ]

/-! ### Divisibility of the tame kernel -/

variable (K) in
/-- **The tame kernel is uniquely divisible away from the residue characteristic**: if `m` is
invertible in the residue field of `K`, multiplication by `m` is bijective on the tame kernel. -/
theorem bijective_nsmul_tameKernel {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0) :
    Function.Bijective fun x : tameKernel K ↦ m • x := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  have h : tameKernel K = (valuation K).discreteNormalization.tameSymbolHom.ker := by
    ext x
    rw [mem_tameKernel_iff, tameBoundary, AddMonoidHom.comp_apply, AddMonoidHom.mem_ker]
    refine map_eq_zero_iff (MonoidHom.toAdditive _) (Units.map_injective ?_)
    exact (residueFieldEquiv K).injective
  rw [h]
  exact Valuation.bijective_nsmul_ker_tameSymbolHom _ _ (ord_eq_one hπ)
    ((valuation K).natCast_residueField_discreteNormalization_ne_zero_iff.2 hm)

/-! ### The canonical section -/

/-- A homomorphism `𝓀[K]ˣ → K₂(K)` with values in the tame kernel is zero, since `𝓀[K]ˣ` is killed
by `q - 1` and the tame kernel has no `(q - 1)`-torsion. -/
theorem eq_zero_of_tameBoundary_comp_eq_zero {φ : Additive 𝓀[K]ˣ →+ SymbolGroup K}
    (hφ : (tameBoundary K).comp φ = 0) : φ = 0 := by
  have hq : ((Nat.card 𝓀[K] - 1 : ℕ) : 𝓀[K]) ≠ 0 := by
    rw [natCast_natCard_sub_one_eq_neg_one]
    exact neg_ne_zero.2 one_ne_zero
  refine AddMonoidHom.ext fun a ↦ ?_
  have ha : φ a ∈ tameKernel K := mem_tameKernel_iff.2 (DFunLike.congr_fun hφ a)
  refine congrArg Subtype.val ((bijective_nsmul_tameKernel K hq).injective
    (a₁ := ⟨φ a, ha⟩) (a₂ := 0) (Subtype.ext ?_))
  simp only [AddSubgroup.coe_nsmul, smul_zero, ZeroMemClass.coe_zero]
  rw [← map_nsmul, ← Nat.card_units, ← ofMul_toMul a, ← ofMul_pow, pow_card_eq_one', ofMul_one,
    map_zero]

/-- The homomorphism `a ↦ {ω(a), x}`, for `ω(a)` the Teichmüller representative of `a`. -/
private def teichmullerSymbol (x : Kˣ) : Additive 𝓀[K]ˣ →+ SymbolGroup K :=
  AddMonoidHom.mk' (fun a ↦ symbol
    (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) (teichmuller 𝒪[K] a.toMul)) x) fun a b ↦ by
      rw [toMul_add, map_mul, map_mul, symbol_mul_left]

private theorem tameBoundary_comp_teichmullerSymbol {π : Kˣ} (hπ : IsUniformizer K π) :
    (tameBoundary K).comp (teichmullerSymbol π) = .id _ := by
  refine AddMonoidHom.ext fun a ↦ ?_
  exact (tameBoundary_symbol_uniformizer hπ _).trans
    (congrArg Additive.ofMul (unitsMap_residue_teichmuller 𝒪[K] a.toMul))

variable (K) in
/-- **The canonical section of the tame boundary**: the homomorphism `𝓀[K]ˣ → K₂(K)` sending `a` to
`{ω(a), π}`, where `ω(a)` is the Teichmüller representative of `a` and `π` is any uniformizer. The
symbol does not depend on `π`; see `TauCeti.SymbolGroup.tameSection_ofMul`. -/
def tameSection : Additive 𝓀[K]ˣ →+ SymbolGroup K :=
  teichmullerSymbol (exists_isUniformizer (K := K)).choose

variable (K) in
/-- The canonical section is a section of the tame boundary. -/
@[simp]
theorem tameBoundary_comp_tameSection : (tameBoundary K).comp (tameSection K) = .id _ :=
  tameBoundary_comp_teichmullerSymbol (exists_isUniformizer (K := K)).choose_spec

/-- The tame boundary of `tameSection K a` is `a`. -/
@[simp]
theorem tameBoundary_tameSection (a : Additive 𝓀[K]ˣ) : tameBoundary K (tameSection K a) = a :=
  DFunLike.congr_fun (tameBoundary_comp_tameSection K) a

/-- **The tame boundary has only one section.** -/
theorem eq_tameSection_iff {s : Additive 𝓀[K]ˣ →+ SymbolGroup K} :
    s = tameSection K ↔ (tameBoundary K).comp s = .id _ := by
  refine ⟨fun h ↦ h ▸ tameBoundary_comp_tameSection K, fun h ↦ sub_eq_zero.1 ?_⟩
  refine eq_zero_of_tameBoundary_comp_eq_zero ?_
  rw [AddMonoidHom.comp_sub, h, tameBoundary_comp_tameSection, sub_self]

/-- The canonical section sends `a` to `{ω(a), π}`, for every uniformizer `π` of `K`. -/
theorem tameSection_ofMul {π : Kˣ} (hπ : IsUniformizer K π) (a : 𝓀[K]ˣ) :
    tameSection K (.ofMul a) =
      symbol (Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) (teichmuller 𝒪[K] a)) π :=
  (DFunLike.congr_fun (eq_tameSection_iff.2 (tameBoundary_comp_teichmullerSymbol hπ)) _).symm

variable (K) in
/-- The tame boundary `K₂(K) → 𝓀[K]ˣ` is surjective. -/
theorem tameBoundary_surjective : Function.Surjective (tameBoundary K) :=
  fun a ↦ ⟨tameSection K a, tameBoundary_tameSection a⟩

variable (K) in
/-- **The canonical decomposition of `K₂` of a local field**: `K₂(K)` is the direct sum of the tame
kernel and the image of the canonical section, a cyclic group of order `q - 1`. -/
theorem isCompl_tameKernel_range_tameSection :
    IsCompl (tameKernel K) (tameSection K).range := by
  refine ⟨AddSubgroup.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ ↦ ?_)⟩
  · rintro _ hx ⟨a, rfl⟩
    rw [mem_tameKernel_iff, tameBoundary_tameSection] at hx
    rw [hx, map_zero]
  · exact AddSubgroup.mem_sup.2 ⟨x - tameSection K (tameBoundary K x), by simp, _, ⟨_, rfl⟩,
      sub_add_cancel _ _⟩

end SymbolGroup

end TauCeti
