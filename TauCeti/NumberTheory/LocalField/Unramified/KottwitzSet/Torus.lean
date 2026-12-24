/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.NewtonSlopes
public import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.RingTheory.LocalRing.Frobenius.Lift

/-!
# Kottwitz's set `B(T)` of an unramified torus

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension and `σ` the Frobenius of `Breve E` over `E`. Let `T = Spec H` be a torus over `E` which
splits over `Breve E`: the group-like elements span `Breve E ⊗[E] H`, and the group `X` that they
form, the group of characters of `T` over `Breve E`, is finitely generated and torsion-free. Such
tori are called unramified. Let `X_* = Hom(X, ℤ)` be the group of cocharacters.

This file proves two theorems of Kottwitz.

* **The Kottwitz map is a bijection** from `B(T)` to the coinvariants of `σ` on `X_*`. It sends the
  class of `b` to the class of the cocharacter `χ ↦ v(χ(b))`, where `v` is the normalized valuation
  of `Breve E`. The inverse sends the class of `λ` to the class of `λ(π)`, for any uniformizer `π`
  of `E`.
* **The Newton point is an average.** The Newton point of the class that corresponds to `λ` is the
  average of `λ` over the powers of `σ`. It gives the slopes of every representation of `T`: in the
  isocrystal attached to a representation `V` and to `b`, the weight space of `χ` has the slope
  `⟨ν, χ⟩`.

The bijection rests on Lang's theorem for the units of `Breve E`: for `n ≠ 0`, every unit of the
valuation ring has the form `z / σⁿ z`.

If `σ` acts on `X` by inversion, as for the norm-one torus of the unramified quadratic extension of
`E`, then `B(T)` is `X_* / 2 X_*`, although all Newton points vanish. So the Newton point does not
determine the class.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.ordHom`: the normalized valuation of `Breve E` on units.
* `TauCeti.MaxUnramifiedCompletion.torusKottwitzEquiv`: the bijection from `B(T)` to the
  coinvariants of `σ` on `X_*`.
* `TauCeti.MaxUnramifiedCompletion.torusNewtonPoint`: the Newton point of a class in `B(T)`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.ker_ordHom_subset_range_commutatorMap`: Lang's theorem for the
  units of `Breve E`.
* `TauCeti.MaxUnramifiedCompletion.torusNewtonPoint_torusKottwitzEquiv_symm_mk`: the Newton point of
  the class that corresponds to `λ` is the average of `λ`.
* `TauCeti.MaxUnramifiedCompletion.isSlopeCocharacter_torusNewtonPoint`: the Newton point of a class
  gives the slopes of the representations of `T`.
* `TauCeti.MaxUnramifiedCompletion.kottwitzSet_mk_eq_mk_iff_of_inv`,
  `TauCeti.MaxUnramifiedCompletion.torusNewtonPoint_eq_zero_of_inv`: if `σ` acts on `X` by
  inversion, the classes are determined by their cocharacters modulo `2`, and all Newton points
  vanish.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Section 2.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  255–339, Sections 4 and 7.
-/

public section

open Function Representation ValuativeRel WithConv
open MonoidHom (commutatorMap)
open TauCeti.MultiplicativeType
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-! ### The normalized valuation on units -/

/-- **The normalized valuation of `Breve E`**, as a homomorphism from the units to `ℤ`. It has the
value `1` at the uniformizers. -/
noncomputable def ordHom : (Breve E)ˣ →* Multiplicative ℤ :=
  (valuation (Breve E)).discreteNormalization.powChar (.ofAdd (-1))

variable {E}

/-- The value of `ordHom E` is the order for the normalized discrete valuation. -/
theorem toAdd_ordHom_apply (u : (Breve E)ˣ) :
    (ordHom E u).toAdd =
      Valuation.ord (valuation (Breve E)).discreteNormalization (u : Breve E) := by
  simp [ordHom, Valuation.ord_def]

/-- The units of `Breve E` with normalized valuation `0` are those of valuation `1`. -/
theorem ordHom_eq_one_iff {u : (Breve E)ˣ} :
    ordHom E u = 1 ↔ valuation (Breve E) (u : Breve E) = 1 := by
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_ordHom_apply, toAdd_one,
    Valuation.ord_eq_iff_valuation_eq_exp_neg _ (by simp), neg_zero, WithZero.exp_zero,
    Valuation.discreteNormalization_eq_one_iff]

/-- The normalized valuation is invariant under Frobenius. -/
theorem ordHom_comp_frobenius :
    (ordHom E).comp (Units.map (frobenius E : Breve E →* Breve E)) = ordHom E :=
  MonoidHom.ext fun u ↦ Multiplicative.toAdd.injective <| by
    rw [MonoidHom.comp_apply, toAdd_ordHom_apply, toAdd_ordHom_apply]
    exact Valuation.ord_discreteNormalization_eq_of_valuation_eq _ (frobenius_valuation_eq _)

/-- The uniformizers of `E` have normalized valuation `1` in `Breve E`. -/
theorem ordHom_algebraMap {π : Eˣ} (hπ : IsUniformizer E π) :
    ordHom E (Units.map (algebraMap E (Breve E) : E →* Breve E) π) = .ofAdd 1 := by
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_ordHom_apply]
  exact (isUniformizer_algebraMap hπ).ord_discreteNormalization

variable (E) in
/-- The normalized valuation of `Breve E` is surjective. -/
theorem ordHom_surjective : Surjective (ordHom E) := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer E
  exact fun m ↦ ⟨Units.map (algebraMap E (Breve E) : E →* Breve E) π ^ m.toAdd, by
    rw [map_zpow, ordHom_algebraMap hπ, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩

/-- **Lang's theorem for the units of `Breve E`**: for `n ≠ 0`, every unit of the valuation ring of
`Breve E` has the form `z / σⁿ z`. -/
theorem ker_ordHom_subset_range_commutatorMap {n : ℕ} (hn : n ≠ 0) :
    ((ordHom E).ker : Set (Breve E)ˣ) ⊆
      Set.range (commutatorMap (Units.map (frobenius E : Breve E →* Breve E))^[n]) := by
  intro u hu
  have hu1 := ordHom_eq_one_iff.mp hu
  let ι : 𝒪[Breve E] →* Breve E := 𝒪[Breve E].subtype
  obtain ⟨w, hw⟩ : ∃ w : 𝒪[Breve E]ˣ, ι w = u :=
    ⟨(((Valuation.integer.integers (valuation (Breve E))).isUnit_iff_valuation_eq_one
      (x := ⟨(u : Breve E), hu1.le⟩)).mpr hu1).unit, rfl⟩
  obtain ⟨p, f, hp, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  have : Fact p.Prime := ⟨hp⟩
  have := breveIsAdicComplete E
  have := breveIsDiscreteValuationRing E
  let φ : 𝒪[Breve E] →+* 𝒪[Breve E] := integerFrobenius E
  obtain ⟨z, hz⟩ := IsLocalRing.exists_units_map_eq_mul (φ := φ ^ n) (f := f * n) (p := p)
    (IsNoetherian.noetherian _) (mul_ne_zero hf hn) (fun x ↦ by
      rw [(IsLocalRing.residue 𝒪[Breve E]).map_pow_endomorphism_apply hφ, ← pow_mul]) w⁻¹
  -- `ι` and the coercion of units intertwine the Frobenius maps
  have hι : Semiconj ι φ (frobenius E) := coe_integerFrobenius_apply
  have hval : Semiconj Units.val (Units.map (frobenius E : Breve E →* Breve E)) (frobenius E) :=
    fun _ ↦ rfl
  refine ⟨Units.map ι z, ?_⟩
  rw [MonoidHom.commutatorMap_apply, div_eq_iff_eq_mul]
  refine Units.ext ?_
  rw [Units.val_mul, (hval.iterate_right n).eq, Units.coe_map, ← (hι.iterate_right n).eq,
    ← RingHom.coe_pow, hz, ← hw, ← map_mul, Units.mul_inv_cancel_left]

/-! ### The Kottwitz map -/

variable {H : Type*} [CommRing H] [HopfAlgebra E H]
  (hsplit : SplitsOver E (Breve E) H)
  [Group.FG (CharacterGroup E (Breve E) H)]

section Kottwitz

variable [IsMulTorsionFree (CharacterGroup E (Breve E) H)]

/-- **The Kottwitz map of an unramified torus.** Let `T = Spec H` be a torus over `E` which splits
over `Breve E`: the group `X` of its characters over `Breve E` spans `Breve E ⊗[E] H` and is
finitely generated and torsion-free. Then Kottwitz's set `B(T)` is in bijection with the
coinvariants of Frobenius on the group `Hom(X, ℤ)` of cocharacters. The class of `b` goes to the
class of the cocharacter `χ ↦ v(χ(b))`, for the normalized valuation `v` of `Breve E`. -/
noncomputable def torusKottwitzEquiv :
    KottwitzSet E H ≃ (cocharacterAut H (frobenius E)).zpowersRepresentation.Coinvariants :=
  twistedConjClassesEquiv hsplit ordHom_comp_frobenius (ordHom_surjective E) fun _ hn ↦
    ker_ordHom_subset_range_commutatorMap hn

/-- The Kottwitz map sends the class of `b` to the class of the cocharacter of `b`. -/
@[simp]
theorem torusKottwitzEquiv_mk (b : WithConv (H →ₐ[E] Breve E)) :
    torusKottwitzEquiv hsplit (.mk _ b) =
      Coinvariants.mk (cocharacterAut H (frobenius E)).zpowersRepresentation
        (cocharacterOfPoint hsplit (ordHom E) b).toAdd :=
  twistedConjClassesEquiv_mk hsplit _ _ _ b

/-- The class in `B(T)` that corresponds to the class of a cocharacter `λ` is the class of `λ(π)`,
for every uniformizer `π` of `E`. -/
theorem torusKottwitzEquiv_symm_mk {π : Eˣ} (hπ : IsUniformizer E π)
    (l : CocharacterGroup E (Breve E) H) :
    (torusKottwitzEquiv hsplit).symm
        (Coinvariants.mk (cocharacterAut H (frobenius E)).zpowersRepresentation l) =
      .mk _ (pointOfCocharacter hsplit (Units.map (algebraMap E (Breve E) : E →* Breve E) π)
        (.ofAdd l)) :=
  twistedConjClassesEquiv_symm_mk hsplit _ _ _ (ordHom_algebraMap hπ) l

end Kottwitz

/-! ### The Newton point -/

/-- **The Newton point of a class in `B(T)`**, for a group `T` which is diagonalizable over
`Breve E`: the average over the powers of Frobenius of the cocharacter `χ ↦ v(χ(b))` of a
representative `b`. -/
noncomputable def torusNewtonPoint :
    KottwitzSet E H → RationalCocharacterGroup E (Breve E) H :=
  newtonCocharacter hsplit ordHom_comp_frobenius

/-- The Newton point of the class of `b` is the average of the cocharacter of `b`. -/
@[simp]
theorem torusNewtonPoint_mk (b : WithConv (H →ₐ[E] Breve E)) :
    torusNewtonPoint hsplit (.mk _ b) =
      cocharacterAverage (frobenius E) (cocharacterOfPoint hsplit (ordHom E) b).toAdd :=
  newtonCocharacter_mk hsplit _ b

variable [IsMulTorsionFree (CharacterGroup E (Breve E) H)]

/-- **The Newton point is the average of the Kottwitz invariant.** The Newton point of the class in
`B(T)` that corresponds to the class of a cocharacter `λ` is the average of `λ` over the powers of
Frobenius. -/
theorem torusNewtonPoint_torusKottwitzEquiv_symm_mk (l : CocharacterGroup E (Breve E) H) :
    torusNewtonPoint hsplit ((torusKottwitzEquiv hsplit).symm
        (Coinvariants.mk (cocharacterAut H (frobenius E)).zpowersRepresentation l)) =
      cocharacterAverage (frobenius E) l :=
  newtonCocharacter_twistedConjClassesEquiv_symm_mk hsplit _ _ _ l

omit [IsMulTorsionFree (CharacterGroup E (Breve E) H)] in
/-- **The slopes of the representations of an unramified torus.** Let `b` be a point of `T` with
values in `Breve E`, let `ν` be the Newton point of the class of `b`, and let `π` be a uniformizer
of `E`. For every representation `V` of `T`, the space `Breve E ⊗[E] V` has a basis of weight
vectors `eᵢ`, of weights `χᵢ`, on which some iterate `Φ ^ r`, with `r > 0`, of the Frobenius
`Φ = b ∘ (σ ⊗ id)` acts by `eᵢ ↦ π ^ (r * ⟨ν, χᵢ⟩) • eᵢ`. -/
theorem isSlopeCocharacter_torusNewtonPoint (V : Type*) [AddCommGroup V] [Module E V]
    [Comodule E H V] {π : Eˣ} (hπ : IsUniformizer E π) (b : WithConv (H →ₐ[E] Breve E)) :
    IsSlopeCocharacter V (frobenius E) (algebraMap E (Breve E) π) b
      (torusNewtonPoint hsplit (.mk _ b)) :=
  isSlopeCocharacter_newtonCocharacter hsplit ordHom_comp_frobenius
    (fun _ hn ↦ ker_ordHom_subset_range_commutatorMap hn) (ordHom_algebraMap hπ) b

/-! ### Frobenius acting by inversion -/

section Inv

/-- **`B(T)` for a torus on whose characters Frobenius acts by inversion**, such as the norm-one
torus of the unramified quadratic extension of `E`: two points have the same class exactly when
their cocharacters agree modulo `2`. -/
theorem kottwitzSet_mk_eq_mk_iff_of_inv
    (hinv : ∀ χ : CharacterGroup E (Breve E) H, frobenius E • χ = χ⁻¹)
    (b c : WithConv (H →ₐ[E] Breve E)) :
    (.mk _ b : KottwitzSet E H) = .mk _ c ↔
      ∃ m, m + m + (cocharacterOfPoint hsplit (ordHom E) b).toAdd =
        (cocharacterOfPoint hsplit (ordHom E) c).toAdd :=
  twistedConjClasses_mk_eq_mk_iff_of_inv hsplit ordHom_comp_frobenius (ordHom_surjective E)
    (fun _ hn ↦ ker_ordHom_subset_range_commutatorMap hn) hinv b c

omit [IsMulTorsionFree (CharacterGroup E (Breve E) H)] in
/-- If Frobenius acts on the characters by inversion, all Newton points vanish. -/
theorem torusNewtonPoint_eq_zero_of_inv
    (hinv : ∀ χ : CharacterGroup E (Breve E) H, frobenius E • χ = χ⁻¹)
    (c : KottwitzSet E H) : torusNewtonPoint hsplit c = 0 :=
  newtonCocharacter_eq_zero_of_inv hsplit ordHom_comp_frobenius hinv c

end Inv

end TauCeti.MaxUnramifiedCompletion
