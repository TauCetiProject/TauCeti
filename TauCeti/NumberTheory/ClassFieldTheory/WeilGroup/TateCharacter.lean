/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Discretization
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Norm
public import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard
import TauCeti.Algebra.Ring.Card
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# The Tate character of the Weil group

Let `K` be a nonarchimedean local field with residue field of order `q`, and let `Λ` be a semiring
in which `q` is invertible, for instance an algebra over `ℤ[1/p]` or over `ℤ_ℓ` with `ℓ ≠ p`, where
`p` is the residue characteristic. The **Tate character** of the Weil group `W_K` is the
homomorphism

  `W_K → Λˣ`, `w ↦ q ^ (-deg w)`,

where `deg` is the geometric degree `TauCeti.ClassFieldTheory.weilGeometricDegree`. It is trivial on
inertia, its value at an arithmetic Frobenius lift is `q`, and its value at a geometric Frobenius
lift is `q⁻¹`. Over `ℤ_ℓ` it is the `ℓ`-adic cyclotomic character. It is the character of the Tate
twist in the duality for the cohomology of the Weil group and in the definition of Weil–Deligne
parameters.

For another unit `u` in the place of `q`, the character `w ↦ u ^ (-deg w)` is
`TauCeti.GaloisRep.weilUnramifiedHom K u`, see
`TauCeti.GaloisRep.weilUnramifiedHom_apply_eq_zpow_neg`.

The Tate character is trivial on wild inertia. Let `Δ` be a subgroup of the tame quotient that
consists of classes of elements of `W_K`. Then the restriction of the Tate character to the
discretized Weil group `W_K⁰` attached to `Δ` descends to `Δ`.

## Main definitions

* `TauCeti.ClassFieldTheory.weilTateCharacter`: the Tate character of `W_K`.
* `TauCeti.ClassFieldTheory.WeilDiscretization.tateCharacter`: the Tate character of `Δ`.

## Main results

* `TauCeti.ClassFieldTheory.coe_weilTateCharacter_of_isArithFrobeniusLift` and
  `TauCeti.ClassFieldTheory.weilTateCharacter_of_weilGeometricDegree_eq_ofAdd_one`: the values at
  Frobenius lifts.
* `TauCeti.ClassFieldTheory.eq_weilTateCharacter`: the Tate character is the only homomorphism that
  is trivial on inertia and has the value `q` at an arithmetic Frobenius lift.
* `TauCeti.ClassFieldTheory.weilTateCharacter_comp_weilTransfer`: the Tate character of `K`
  restricts to the Tate character of a finite separable extension of `K`, along an embedding into
  the separable closure of `K`.
* `TauCeti.ClassFieldTheory.weilTateCharacter_eq_weilUnramifiedHom_residueCardUnit`: over an algebra
  over a field of characteristic zero it is the character in the definition of
  `TauCeti.LocalCrossedWeilDeligneParameter`.
* `TauCeti.ClassFieldTheory.weilTateCharacter_padicInt`: over `ℤ_ℓ` the Tate character is the
  cyclotomic character.
* `TauCeti.ClassFieldTheory.coe_weilAbsNorm_eq_weilTateCharacter`: over `ℝ` it is the Weil norm.
* `TauCeti.ClassFieldTheory.WeilDiscretization.tateCharacter_eq_of_coe_eq`: the values of the Tate
  character of `Δ`. So it is an admissible character in the duality
  `TauCeti.ClassFieldTheory.WeilDiscretization.derivedDualityIsoQuotient` if the isomorphism of `Δ`
  with the tame group used there takes `F` to the class of an arithmetic Frobenius lift and `τ` to
  the class of an element of inertia.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3, Proposition VIII.2.2 and Definition VIII.2.4.
* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §4.1.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti.ClassFieldTheory

open GaloisRep

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

section Semiring

variable {Λ : Type*} [Semiring Λ] (hq : IsUnit (Nat.card 𝓀[K] : Λ))

variable (K) in
/-- **The Tate character of the Weil group**: the homomorphism `w ↦ q ^ (-deg w)` with values in the
units of a semiring `Λ` in which the order `q` of the residue field is invertible, for the geometric
degree `deg`. -/
def weilTateCharacter (hq : IsUnit (Nat.card 𝓀[K] : Λ)) : WeilGroup K →* Λˣ :=
  weilUnramifiedHom K hq.unit

/-- The Tate character is the unramified homomorphism with value `q` at arithmetic Frobenius. -/
theorem weilTateCharacter_eq_weilUnramifiedHom :
    weilTateCharacter K hq = weilUnramifiedHom K hq.unit :=
  (rfl)

/-- The Tate character is the composite of the negative of the geometric degree with the
homomorphism `n ↦ q ^ n`. So it commutes with precomposition, by `MonoidHom.comp_assoc` and
`MonoidHom.inv_comp`. -/
theorem weilTateCharacter_eq_zpowersHom_comp :
    weilTateCharacter K hq = (zpowersHom Λˣ hq.unit).comp (weilGeometricDegree K)⁻¹ := by
  ext w
  simp [weilTateCharacter_eq_weilUnramifiedHom]

/-- The defining formula of the Tate character, for the geometric degree. -/
theorem weilTateCharacter_apply (w : WeilGroup K) :
    weilTateCharacter K hq w = hq.unit ^ (-(weilGeometricDegree K w).toAdd) := by
  rw [weilTateCharacter_eq_weilUnramifiedHom, weilUnramifiedHom_apply_eq_zpow_neg]

/-- The Tate character is trivial on inertia. -/
@[simp]
theorem weilTateCharacter_inertiaToWeil (σ : inertiaSubgroup K) :
    weilTateCharacter K hq (inertiaToWeil K σ) = 1 := by
  simp [weilTateCharacter_apply]

/-- The Tate character is trivial on wild inertia, the kernel of `W_K → G_K / P_K`. -/
theorem ker_weilToTameQuotient_le_ker_weilTateCharacter :
    (weilToTameQuotient K).ker ≤ (weilTateCharacter K hq).ker := fun w hw ↦ by
  rw [MonoidHom.mem_ker, weilTateCharacter_eq_weilUnramifiedHom, weilUnramifiedHom_apply,
    MonoidHom.mem_ker.1 (ker_weilToTameQuotient_le_ker_weilDegree K hw), toAdd_one, zpow_zero]

/-- The value of the Tate character at an arithmetic Frobenius lift is `q`. -/
theorem coe_weilTateCharacter_of_isArithFrobeniusLift {w : WeilGroup K}
    (hw : IsArithFrobeniusLift K (weilToAbsolute K w)) :
    (weilTateCharacter K hq w : Λ) = Nat.card 𝓀[K] := by
  rw [weilTateCharacter_eq_weilUnramifiedHom, weilUnramifiedHom_apply_of_isArithFrobeniusLift _ hw,
    IsUnit.unit_spec]

/-- The value of the Tate character at a geometric Frobenius lift is `q⁻¹`. -/
theorem weilTateCharacter_of_weilGeometricDegree_eq_ofAdd_one {w : WeilGroup K}
    (hw : weilGeometricDegree K w = .ofAdd 1) : weilTateCharacter K hq w = hq.unit⁻¹ := by
  simp [weilTateCharacter_apply, hw, -weilGeometricDegree_apply]

/-- **Uniqueness of the Tate character**: a homomorphism that is trivial on inertia and has the
value `q` at one arithmetic Frobenius lift is the Tate character. -/
theorem eq_weilTateCharacter {χ : WeilGroup K →* Λˣ} (hχ : ∀ σ, χ (inertiaToWeil K σ) = 1)
    {w : WeilGroup K} (hw : IsArithFrobeniusLift K (weilToAbsolute K w))
    (hχw : (χ w : Λ) = Nat.card 𝓀[K]) : χ = weilTateCharacter K hq := by
  refine eq_weilUnramifiedHom _ χ (fun v hv ↦ ?_) hw (Units.ext (by rw [hχw, IsUnit.unit_spec]))
  obtain ⟨σ, rfl⟩ := (range_inertiaToWeil K).ge (Subgroup.mem_comap.2 hv)
  exact hχ σ

/-- The Tate character is continuous, for every topology on the units. -/
theorem continuous_weilTateCharacter [TopologicalSpace Λˣ] :
    Continuous (weilTateCharacter K hq) := by
  rw [weilTateCharacter_eq_weilUnramifiedHom, ← coe_weilUnramifiedCharacter]
  exact map_continuous (weilUnramifiedCharacter K hq.unit)

/-- Conjugation by an element of the absolute Galois group preserves the Tate character. -/
@[simp]
theorem weilTateCharacter_weilConj (d : Field.absoluteGaloisGroup K) (w : WeilGroup K) :
    weilTateCharacter K hq (weilConj K d w) = weilTateCharacter K hq w := by
  simp [weilTateCharacter_apply]

/-- The inverse of conjugation by an element of the absolute Galois group preserves the Tate
character. -/
@[simp]
theorem weilTateCharacter_weilConj_symm (d : Field.absoluteGaloisGroup K) (w : WeilGroup K) :
    weilTateCharacter K hq ((weilConj K d).symm w) = weilTateCharacter K hq w := by
  simp [weilTateCharacter_apply]

/-- **Change of coefficients**: a homomorphism of semirings `Λ → Λ'` takes the Tate character with
values in `Λ` to the one with values in `Λ'`. -/
theorem map_comp_weilTateCharacter {Λ' : Type*} [Semiring Λ'] (f : Λ →+* Λ')
    (hq' : IsUnit (Nat.card 𝓀[K] : Λ')) :
    (Units.map (f : Λ →* Λ')).comp (weilTateCharacter K hq) = weilTateCharacter K hq' := by
  rw [weilTateCharacter_eq_weilUnramifiedHom, comp_weilUnramifiedHom,
    weilTateCharacter_eq_weilUnramifiedHom]
  congr 1
  ext
  simp

/-- **Restriction to a finite separable extension.** Let `L` be a finite separable extension of `K`
with an embedding `ι` into the separable closure of `K`. The Tate character of `K` restricts along
`ι` to the Tate character of `L`: the degree is multiplied by the residue degree `f`, and the
residue field of `L` has `q ^ f` elements. -/
theorem weilTateCharacter_comp_weilTransfer {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (ι : L →ₐ[K] SeparableClosure K) (hq' : IsUnit (Nat.card 𝓀[L] : Λ)) :
    (weilTateCharacter K hq).comp (weilTransfer K L ι) = weilTateCharacter L hq' := by
  have h : hq'.unit = hq.unit ^ inertiaDegree K L := by
    ext
    simp [natCard_residueField K L]
  rw [weilTateCharacter_eq_weilUnramifiedHom, weilUnramifiedHom_comp_weilTransfer, ← h,
    weilTateCharacter_eq_weilUnramifiedHom]

end Semiring

/-- Over an algebra over a field `k` of characteristic zero, the order of the residue field is the
unit `TauCeti.residueCardUnit`, and the Tate character is the unramified homomorphism of this
unit. -/
theorem weilTateCharacter_eq_weilUnramifiedHom_residueCardUnit (k : Type*) [Field k] [CharZero k]
    {Λ : Type*} [CommRing Λ] [Algebra k Λ] (hq : IsUnit (Nat.card 𝓀[K] : Λ)) :
    weilTateCharacter K hq = weilUnramifiedHom K (residueCardUnit K k Λ) := by
  rw [weilTateCharacter_eq_weilUnramifiedHom]
  congr 1
  ext
  simp

/-- **Over `ℤ_ℓ` the Tate character is the cyclotomic character**, if the order of the residue field
is a unit of `ℤ_ℓ`, that is, if `ℓ` is not the residue characteristic. -/
theorem weilTateCharacter_padicInt {ℓ : ℕ} [Fact ℓ.Prime] (hq : IsUnit (Nat.card 𝓀[K] : ℤ_[ℓ])) :
    weilTateCharacter K hq =
      (localCyclotomicCharacter ℓ K : _ →* ℤ_[ℓ]ˣ).comp (weilToAbsolute K) := by
  have hℓ : ℓ.Coprime (ringChar 𝓀[K]) :=
    (PadicInt.norm_natCast_eq_one_iff.1 (PadicInt.isUnit_iff.1 hq)).coprime_dvd_right
      (ringChar_dvd_natCard 𝓀[K])
  refine MonoidHom.ext fun w ↦ Units.ext (PadicInt.ext ?_)
  rw [MonoidHom.comp_apply, coe_localCyclotomicCharacter_weilToAbsolute hℓ]
  simp [weilTateCharacter_eq_weilUnramifiedHom, PadicInt.coe_units_zpow]

variable (K) in
/-- **Over `ℝ` the Tate character is the Weil norm.** -/
theorem coe_weilAbsNorm_eq_weilTateCharacter (hq : IsUnit (Nat.card 𝓀[K] : ℝ)) (w : WeilGroup K) :
    (weilAbsNorm K w : ℝˣ) = weilTateCharacter K hq w := by
  ext
  simp [weilTateCharacter_eq_weilUnramifiedHom, Units.val_zpow_eq_zpow_val]

/-! ### The Tate character of the discrete tame group -/

namespace WeilDiscretization

variable {Δ : Subgroup (tameQuotient K)} (hΔ : Δ ≤ (weilToTameQuotient K).range)
  {Λ : Type*} [Semiring Λ] (hq : IsUnit (Nat.card 𝓀[K] : Λ))

/-- **The Tate character of the discrete tame group.** Let `Δ` be a subgroup of the tame quotient
that consists of classes of elements of the Weil group. The Tate character is trivial on wild
inertia, so its restriction to `W_K⁰` descends to `Δ`. -/
def tateCharacter : Δ →* Λˣ :=
  (toTame Δ).liftOfSurjective (toTame_surjective hΔ)
    ⟨(weilTateCharacter K hq).comp (toWeil Δ), fun w hw ↦
      ker_weilToTameQuotient_le_ker_weilTateCharacter hq <| by
        rw [MonoidHom.mem_ker, ← coe_toTame, MonoidHom.mem_ker.1 hw, OneMemClass.coe_one]⟩

/-- The Tate character of `Δ` at the class of an element of `W_K⁰`. -/
@[simp]
theorem tateCharacter_toTame (w : WeilDiscretization Δ) :
    tateCharacter hΔ hq (toTame Δ w) = weilTateCharacter K hq (toWeil Δ w) := by
  rw [tateCharacter, MonoidHom.liftOfRightInverse_comp_apply, MonoidHom.comp_apply]

/-- The value of the Tate character of `Δ` at the tame class of `w ∈ W_K` is the value of the Tate
character of `W_K` at `w`. In particular it is `q` at the class of an arithmetic Frobenius lift, and
`1` at the class of an element of inertia. -/
theorem tateCharacter_eq_of_coe_eq {δ : Δ} {w : WeilGroup K}
    (h : (δ : tameQuotient K) = weilToTameQuotient K w) :
    tateCharacter hΔ hq δ = weilTateCharacter K hq w := by
  obtain ⟨v, rfl⟩ := toTame_surjective hΔ δ
  rw [tateCharacter_toTame]
  rw [coe_toTame, MonoidHom.eq_iff] at h
  exact (MonoidHom.eq_iff _).2 (ker_weilToTameQuotient_le_ker_weilTateCharacter hq h)

end WeilDiscretization

end TauCeti.ClassFieldTheory
