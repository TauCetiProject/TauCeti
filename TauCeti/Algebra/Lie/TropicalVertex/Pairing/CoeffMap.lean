/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Rat
public import TauCeti.Algebra.Lie.Graded.RestrictScalars
public import TauCeti.Algebra.Lie.RestrictScalars
public import TauCeti.Algebra.Lie.TropicalVertex.Pairing.Coefficient
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist

/-!
# Coefficient maps of the tropical vertex Lie algebra

Let `P` be a tropical pairing with degree map `T` and character map `S`, let `φ : R →+* R'` be a
ring homomorphism of `ℚ`-algebras and let `χ` be a multiplicative map from the positive monoid
to `R'`. The coefficient map `P.coeffMap φ χ` sends the logarithmic field `r z^n ∂_m` to
`φ(r) χ(n) z^{T n} ∂_{S m}`. Since `φ` need not be `R`-linear, it is a graded Lie homomorphism
over `ℚ`, between the rational scalar restrictions of the two gradings. Its induced map of
completed BCH groups is `TauCeti.GradedLieHom.completedMap`, a homomorphism into the tropical
vertex group over `R'`.

For coefficient monoids `Q ⊆ Γ` and `Q' ⊆ Γ'` containing the positive monoids, with `T` carrying
`Q` into `Q'`, and `χ` defined on `Q`, the matching map `R[Q] → R'[Q']` sends `r z^q` to
`φ(r) χ(q) z^{T q}`. It is `AddMonoidAlgebra.mapRingHom` along `φ`, followed by the twist
`AddMonoidAlgebra.charTwistAlgHom` by `χ` and the monomial map
`AddMonoidAlgebra.mapDomainAddSubmonoidAlgHom` of `T`. When the pairing preserves evaluation on
`Q`, this map intertwines the tropical vertex actions, the coefficient map using the restriction
of `χ` to the positive monoid. For `φ` the identity and `χ` trivial, the coefficient map is the
map `TauCeti.TropicalPairing.gradedLieHom` of the pairing.

The construction and the intertwining proof follow `TauCeti.TropicalPairing.gradedLieHom` and
`TauCeti.TropicalPairing.mapDomainAddSubmonoidAlgHom_action`, which are adapted from
[Mei](https://github.com/yuma-mizuno-lean/Mei) (Apache 2.0).

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(i), arXiv:1503.06183v5.
* M. Gross, R. Pandharipande, and B. Siebert, *The tropical vertex*,
  Duke Math. J. 153 (2010), arXiv:0902.0779.
-/

public section

noncomputable section

open scoped DirectSum

namespace TauCeti.TropicalPairing

open TropicalVertex AddMonoidAlgebra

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

end Characters

variable (φ : R →+* R') (χ : Multiplicative d.monoid →* R')

private def coeffAddHom : characterSubalgebra d ρ U →+ tropicalVertexLieAlgebra R' e ρ' := by
  classical
  let component (n : Γ) : restrictedGrading d ρ U n →+ restrictedCharacters d ρ U n :=
    ((characterComponent d ρ U n).comp (restrictedGrading d ρ U n).subtype).toAddMonoidHom
  exact (DirectSum.toAddMonoid fun n ↦ (single e ρ' (P.degreeMap n)).toAddMonoidHom.comp
      ((P.coeffCharacter φ χ n).comp (component n))).comp
    (DirectSum.decomposeAddEquiv (restrictedGrading d ρ U)).toAddMonoidHom

private theorem coeffAddHom_restrictedSingle (n : Γ) (m : restrictedCharacters d ρ U n) :
    P.coeffAddHom φ χ (restrictedSingle d ρ U n m) =
      single e ρ' (P.degreeMap n) (P.coeffCharacter φ χ n m) := by
  classical
  have hm : restrictedSingle d ρ U n m ∈ restrictedGrading d ρ U n :=
    (mem_restrictedGrading_iff d ρ U).mpr ⟨m, rfl⟩
  simp only [coeffAddHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    DirectSum.decomposeAddEquiv_apply, DirectSum.decompose_of_mem _ hm, DirectSum.toAddMonoid_of,
    LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, Submodule.subtype_apply,
    characterComponent_restrictedSingle]

private theorem coeffAddHom_lie_restrictedSingle (n j : Γ)
    (m : restrictedCharacters d ρ U n) (a : restrictedCharacters d ρ U j) :
    P.coeffAddHom φ χ ⁅restrictedSingle d ρ U n m, restrictedSingle d ρ U j a⁆ =
      ⁅P.coeffAddHom φ χ (restrictedSingle d ρ U n m),
        P.coeffAddHom φ χ (restrictedSingle d ρ U j a)⁆ := by
  by_cases hn : n ∈ d.monoid
  swap
  · simp [restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero d ρ U (Or.inl hn) m]
  by_cases hj : j ∈ d.monoid
  swap
  · simp [restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero d ρ U (Or.inl hj) a]
  rw [lie_restrictedSingle_restrictedSingle, coeffAddHom_restrictedSingle,
    coeffAddHom_restrictedSingle, coeffAddHom_restrictedSingle, lie_single_single]
  refine single_congr e ρ' (P.degreeMap.map_add n j) ?_
  dsimp only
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

private theorem coeffAddHom_lie (x y : characterSubalgebra d ρ U) :
    P.coeffAddHom φ χ ⁅x, y⁆ = ⁅P.coeffAddHom φ χ x, P.coeffAddHom φ χ y⁆ := by
  induction x using characterSubalgebra_induction_on with
  | zero => simp
  | add x x' hx hx' => simp [add_lie, hx, hx']
  | single n m =>
    induction y using characterSubalgebra_induction_on with
    | zero => simp
    | add y y' hy hy' => simp [lie_add, hy, hy']
    | single j a => exact P.coeffAddHom_lie_restrictedSingle φ χ n j m a

variable [Algebra ℚ R] [Algebra ℚ R']

open scoped TropicalVertex

/-- The coefficient map of a tropical pairing along a ring homomorphism `φ` and a multiplicative
map `χ` on the positive monoid, sending `r z^n ∂_m` to `φ(r) χ(n) z^{T n} ∂_{S m}`. It is a graded
Lie homomorphism over `ℚ`, with the cutoff modulus of the pairing. -/
def coeffMap :
    GradedLieHom P.degreeMap (fun n ↦ (restrictedGrading d ρ U n).restrictScalars ℚ)
      (fun n ↦ (grading (R := R') e ρ' n).restrictScalars ℚ) where
  toLieHom :=
    { (P.coeffAddHom φ χ).toRatLinearMap with
      map_lie' := fun {x y} ↦ P.coeffAddHom_lie φ χ x y }
  map_mem {n x} hx := by
    obtain ⟨m, rfl⟩ :=
      (mem_restrictedGrading_iff d ρ U).mp ((Submodule.restrictScalars_mem ℚ _ _).mp hx)
    rw [Submodule.restrictScalars_mem]
    simp [AddMonoidHom.toRatLinearMap, P.coeffAddHom_restrictedSingle φ χ]

/-- A single field maps to the field of the image degree and the transported character. -/
@[simp]
theorem coeffMap_restrictedSingle (n : Γ) (m : restrictedCharacters d ρ U n) :
    P.coeffMap φ χ (restrictedSingle d ρ U n m) =
      single e ρ' (P.degreeMap n) (P.coeffCharacter φ χ n m) :=
  P.coeffAddHom_restrictedSingle φ χ n m

/-- With the identity ring map and the trivial character, the coefficient map is the map of the
pairing. -/
@[simp]
theorem coeffMap_id_one [DecidableEq Γ] :
    P.coeffMap (RingHom.id R) 1 = P.gradedLieHom.restrictScalars ℚ := by
  refine GradedLieHom.ext fun x ↦ ?_
  induction x using characterSubalgebra_induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single n m =>
    rw [coeffMap_restrictedSingle, GradedLieHom.restrictScalars_apply (R := ℚ),
      gradedLieHom_restrictedSingle]
    by_cases hn : n ∈ d.monoid
    · refine single_congr (R := R) e ρ' rfl ?_
      rw [coe_coeffCharacter _ _ _ hn]
      ext
      simp
    · simp [restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero d ρ U (Or.inl hn) m]

/-- If evaluation is preserved on the coefficient monoid, the coefficient map intertwines the
tropical vertex actions with the map `r z^q ↦ φ(r) χ(q) z^{T q}` of coefficient algebras. -/
theorem mapDomainAddSubmonoidAlgHom_charTwistAlgHom_mapRingHom_action
    {Q : AddSubmonoid Γ} {Q' : AddSubmonoid Γ'} (hT : Q.map P.degreeMap.toAddMonoidHom ≤ Q')
    (hQ : d.monoid ≤ Q) (hQ' : e.monoid ≤ Q') (χ : Multiplicative Q →* R')
    (heval : ∀ (m : U) (q : Q), P.characterMap m (ρ' (P.degreeMap q.val)) = m.val (ρ q.val))
    (x : characterSubalgebra d ρ U) (a : R[Q]) :
    mapDomainAddSubmonoidAlgHom R' P.degreeMap.toAddMonoidHom hT
        (charTwistAlgHom χ (mapRingHom Q φ (action d ρ Q hQ x.val a))) =
      action e ρ' Q' hQ' (P.coeffMap φ (χ.comp (AddSubmonoid.inclusion hQ).toMultiplicative) x)
        (mapDomainAddSubmonoidAlgHom R' P.degreeMap.toAddMonoidHom hT
          (charTwistAlgHom χ (mapRingHom Q φ a))) := by
  induction x using characterSubalgebra_induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single n m =>
    rw [coe_restrictedSingle, coeffMap_restrictedSingle]
    by_cases hn : n ∈ d.monoid
    swap
    · simp [restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero d ρ U (Or.inl hn) m]
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single q r =>
      simp only [action_single_apply d ρ Q hQ (hQ hn), mapRingHom_single,
        charTwistAlgHom_single, mapDomainAddSubmonoidAlgHom_single,
        action_single_apply e ρ' Q' hQ' (hQ' (P.degreeMap.map_mem hn)),
        coe_coeffCharacter P φ _ hn]
      congr 1
      · exact Subtype.ext (by simp)
      · simp only [heval, ofAdd_add, map_mul, MonoidHom.coe_comp, Function.comp_apply,
          AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, AddMonoidHom.smul_apply,
          AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
          smul_eq_mul]
        rw [show AddSubmonoid.inclusion hQ ⟨n, hn⟩ = ⟨n, hQ hn⟩ from
          Subtype.ext (AddSubmonoid.coe_inclusion hQ _)]
        ring

end TauCeti.TropicalPairing
