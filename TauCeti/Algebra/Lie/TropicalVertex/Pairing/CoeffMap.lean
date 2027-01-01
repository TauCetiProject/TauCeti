/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Rat
public import TauCeti.Algebra.Lie.Graded.RestrictScalars
public import TauCeti.Algebra.Lie.RestrictScalars
public import TauCeti.Algebra.Lie.TropicalVertex.Pairing.Map

/-!
# Coefficient maps of the tropical vertex Lie algebra

Let `P` be a tropical pairing with degree map `T` and character map `S`, let `φ : R →+* R'` be a
ring homomorphism of `ℚ`-algebras and let `χ` be a multiplicative map from the positive monoid
to `R'`. The coefficient map `P.coeffMap φ χ` sends the logarithmic field `r z^n ∂_m` to
`φ(r) χ(n) z^{T n} ∂_{S m}`. Since `φ` need not be `R`-linear, it is a graded Lie homomorphism
over `ℚ`, between the rational scalar restrictions of the two gradings. Its induced map of
completed BCH groups is `TauCeti.GradedLieHom.completedMap`, a homomorphism into the tropical
vertex group over `R'`.

Its underlying additive map is the map `TauCeti.TropicalPairing.liftAddHom` of the transported
characters, which also underlies `TauCeti.TropicalPairing.gradedLieHom`. For `φ` the identity and
`χ` trivial, the coefficient map is the map `TauCeti.TropicalPairing.gradedLieHom` of the pairing.

The construction follows `TauCeti.TropicalPairing.gradedLieHom`, which is adapted from
[Mei](https://github.com/yuma-mizuno-lean/Mei) (Apache 2.0).

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(i), arXiv:1503.06183v5.
* M. Gross, R. Pandharipande, and B. Siebert, *The tropical vertex*,
  Duke Math. J. 153 (2010), arXiv:0902.0779.
-/

public section

noncomputable section

namespace TauCeti.TropicalPairing

open TropicalVertex

variable {R R' Γ Λ Γ' Λ' : Type*} [CommRing R] [CommRing R']
  [AddCommMonoid Γ] [AddCommMonoid Λ] [AddCommMonoid Γ'] [AddCommMonoid Λ']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}
  {U : Submodule R (Λ →+ R)} (P : TropicalPairing d e ρ ρ' U)

section Characters

variable (φ : R →+* R') (χ : Multiplicative d.monoid →* R')

variable (d) in
/-- The value of `χ` at a degree, with value zero outside the positive monoid. Fields of
degrees outside the monoid vanish, so the value there never matters. -/
private def twist (n : Γ) : R' := by
  classical
  exact if h : n ∈ d.monoid then χ (.ofAdd ⟨n, h⟩) else 0

private theorem twist_of_mem {n : Γ} (hn : n ∈ d.monoid) :
    twist d χ n = χ (.ofAdd ⟨n, hn⟩) := by
  simp [twist, hn]

private theorem twist_add {n j : Γ} (hn : n ∈ d.monoid) (hj : j ∈ d.monoid) :
    twist d χ (n + j) = twist d χ n * twist d χ j := by
  rw [twist_of_mem χ hn, twist_of_mem χ hj, twist_of_mem χ (d.monoid.add_mem hn hj), ← map_mul,
    ← ofAdd_add, AddSubmonoid.mk_add_mk]

/-- The character of a transported field: the image character of the pairing, pushed forward
along `φ` and scaled by `χ`. -/
def coeffCharacter (n : Γ) :
    restrictedCharacters d ρ U n →+ characters e ρ' R' (P.degreeMap n) where
  toFun m := ⟨twist d χ n • φ.toAddMonoidHom.comp (P.mapCharacter n m).val,
    Submodule.smul_mem _ _
      (comp_mem_characters e ρ' φ.toAddMonoidHom (P.mapCharacter n m).property)⟩
  map_zero' := Subtype.ext (by ext; simp)
  map_add' m m' := Subtype.ext (by ext; simp [mul_add])

/-- In a positive degree the transported character is `χ n • (φ ∘ S m)`. -/
@[simp]
theorem coe_coeffCharacter {n : Γ} (hn : n ∈ d.monoid) (m : restrictedCharacters d ρ U n) :
    (P.coeffCharacter φ χ n m).val = χ (.ofAdd ⟨n, hn⟩) •
      φ.toAddMonoidHom.comp
        (P.characterMap ⟨m.val.val, (mem_restrictedCharacters d ρ U).mp m.property⟩) := by
  simp only [coeffCharacter, AddMonoidHom.coe_mk, ZeroHom.coe_mk, twist_of_mem χ hn,
    coe_mapCharacter]

/-- The transported characters carry brackets of characters of positive degrees to brackets. -/
private theorem coeffCharacter_bracketCharacter {n j : Γ}
    (m : restrictedCharacters d ρ U n) (a : restrictedCharacters d ρ U j) :
    (P.coeffCharacter φ χ (n + j) ⟨⟨bracketCharacter ρ n j m.val.val a.val.val,
        bracketCharacter_mem d ρ m.val.property a.val.property⟩,
        bracketCharacter_mem_restrictedCharacters d ρ U m.property a.property⟩).val =
      bracketCharacter ρ' (P.degreeMap n) (P.degreeMap j) (P.coeffCharacter φ χ n m).val
        (P.coeffCharacter φ χ j a).val := by
  by_cases hn : n ∈ d.monoid
  swap
  · obtain rfl := restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero d ρ U (Or.inl hn) m
    simp only [bracketCharacter_def, ZeroMemClass.coe_zero, map_zero, smul_zero,
      IsZeroApply.zero_apply, zero_smul, sub_zero]
    exact congrArg Subtype.val (map_zero (P.coeffCharacter φ χ (n + j)))
  by_cases hj : j ∈ d.monoid
  swap
  · obtain rfl := restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero d ρ U (Or.inl hj) a
    simp only [bracketCharacter_def, ZeroMemClass.coe_zero, map_zero, smul_zero,
      IsZeroApply.zero_apply, zero_smul, sub_zero]
    exact congrArg Subtype.val (map_zero (P.coeffCharacter φ χ (n + j)))
  rw [coe_coeffCharacter P φ χ (d.monoid.add_mem hn hj), coe_coeffCharacter P φ χ hn,
    coe_coeffCharacter P φ χ hj]
  rw [P.characterMap_bracketCharacter hn hj ((mem_restrictedCharacters d ρ U).mp m.property)
    ((mem_restrictedCharacters d ρ U).mp a.property)]
  ext v
  simp only [bracketCharacter_apply, AddMonoidHom.smul_apply, AddMonoidHom.comp_apply,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, smul_eq_mul, map_sub, map_mul]
  rw [← twist_of_mem χ hn, ← twist_of_mem χ hj, ← twist_of_mem χ (d.monoid.add_mem hn hj),
    twist_add χ hn hj]
  ring

/-- With the identity ring map and the trivial character, the lifted map of transported
characters is the map of the pairing. -/
theorem liftAddHom_coeffCharacter_id_one [DecidableEq Γ] (x : characterSubalgebra d ρ U) :
    P.liftAddHom (P.coeffCharacter (RingHom.id R) 1) x = P.gradedLieHom x := by
  induction x using characterSubalgebra_induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single n m =>
    rw [liftAddHom_restrictedSingle, gradedLieHom_restrictedSingle]
    by_cases hn : n ∈ d.monoid
    · refine single_congr (R := R) e ρ' rfl ?_
      rw [coe_coeffCharacter _ _ _ hn]
      ext
      simp
    · simp [restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero d ρ U (Or.inl hn) m]

end Characters

variable [DecidableEq Γ] [Algebra ℚ R] [Algebra ℚ R'] (φ : R →+* R')
  (χ : Multiplicative d.monoid →* R')

open scoped TropicalVertex

/-- The coefficient map of a tropical pairing along a ring homomorphism `φ` and a multiplicative
map `χ` on the positive monoid, sending `r z^n ∂_m` to `φ(r) χ(n) z^{T n} ∂_{S m}`. It is a graded
Lie homomorphism over `ℚ`, with the cutoff modulus of the pairing. -/
def coeffMap :
    GradedLieHom P.degreeMap (fun n ↦ (restrictedGrading d ρ U n).restrictScalars ℚ)
      (fun n ↦ (grading (R := R') e ρ' n).restrictScalars ℚ) where
  toLieHom :=
    { (P.liftAddHom (P.coeffCharacter φ χ)).toRatLinearMap with
      map_lie' := fun {x y} ↦ by
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, AddMonoidHom.coe_toRatLinearMap]
        exact P.liftAddHom_lie _ (fun _ _ ↦ P.coeffCharacter_bracketCharacter φ χ) x y }
  map_mem {n x} hx := by
    obtain ⟨m, rfl⟩ :=
      (mem_restrictedGrading_iff d ρ U).mp ((Submodule.restrictScalars_mem ℚ _ _).mp hx)
    rw [Submodule.restrictScalars_mem, LieHom.coe_mk, AddHom.toFun_eq_coe,
      LinearMap.coe_toAddHom, AddMonoidHom.coe_toRatLinearMap, liftAddHom_restrictedSingle]
    exact single_mem_grading _ _

/-- The coefficient map is the lifted map of the transported characters. -/
theorem coeffMap_apply (x : characterSubalgebra d ρ U) :
    P.coeffMap φ χ x = P.liftAddHom (P.coeffCharacter φ χ) x := (rfl)

/-- A single field maps to the field of the image degree and the transported character. -/
@[simp]
theorem coeffMap_restrictedSingle (n : Γ) (m : restrictedCharacters d ρ U n) :
    P.coeffMap φ χ (restrictedSingle d ρ U n m) =
      single e ρ' (P.degreeMap n) (P.coeffCharacter φ χ n m) :=
  P.liftAddHom_restrictedSingle _ n m

/-- With the identity ring map and the trivial character, the coefficient map is the map of the
pairing. -/
@[simp]
theorem coeffMap_id_one : P.coeffMap (RingHom.id R) 1 = P.gradedLieHom.restrictScalars ℚ := by
  refine GradedLieHom.ext fun x ↦ ?_
  rw [coeffMap_apply, GradedLieHom.restrictScalars_apply (R := ℚ),
    liftAddHom_coeffCharacter_id_one]

end TauCeti.TropicalPairing
