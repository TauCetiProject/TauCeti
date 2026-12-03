/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Invariant

/-!
# Brauer's permutation lemma needs a cyclic acting group

Brauer's permutation lemma
(`TauCeti.natCard_fixedBy_irreducibleCharacters_eq_natCard_fixedBy_conjClasses`) says that a
single automorphism fixes as many irreducible characters as conjugacy classes; for a cyclic
acting group this counts the invariant characters
(`TauCeti.natCard_invariantIrreducibleCharacters_zpowers`). For a noncyclic group the two counts
can differ. Here `A = C₂ × C₂ = Multiplicative (ZMod 2 × ZMod 2)` acts on
`Γ = 𝔽₂³ = Multiplicative (Fin 3 → ZMod 2)` by `a = 1 + E₁₂` and `b = 1 + E₁₃`:
`(x, y) • v = v + (x v₂ + y v₃) e₁`.

* `A` fixes the two vectors of `𝔽₂ e₁`, but the four characters `χ_w : v ↦ (-1)^(w ⬝ v)` with
  `w₁ = 0`.
* Each nonidentity element of `A` fixes four vectors and four characters, as the lemma requires.
* The irreducible characters of `Γ` over `ℂ` are exactly the eight `χ_w`.
* `A` has five orbits on the conjugacy classes and five on the irreducible characters of `Γ`, both
  computed by Burnside's lemma as `(8 + 4 + 4 + 4) / 4`, as the orbit form of the lemma requires.
-/

public section

open MulAction

namespace TauCeti.Examples.RepresentationTheory.BrauerPermutationNoncyclic

/-- The acting group `A = C₂ × C₂`. -/
abbrev A : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- The group `Γ = 𝔽₂³`. -/
abbrev Γ : Type := Multiplicative (Fin 3 → ZMod 2)

/-- The action of `A` on `Γ`: `(x, y) • v = v + (x v₂ + y v₃) e₁`, so that `(1, 0)` acts by
`1 + E₁₂` and `(0, 1)` by `1 + E₁₃`. -/
def actFun (s : A) (v : Γ) : Γ :=
  .ofAdd (v.toAdd + (s.toAdd.1 * v.toAdd 1 + s.toAdd.2 * v.toAdd 2) • Pi.single 0 1)

/-- `A` acts on `Γ` by automorphisms. -/
local instance instMulDistribMulActionAΓ : MulDistribMulAction A Γ where
  smul := actFun
  one_smul := by decide
  mul_smul := by decide
  smul_mul := by decide
  smul_one := by decide

/-- The action is `actFun`. -/
private theorem smul_def (s : A) (v : Γ) : s • v = actFun s v :=
  rfl

/-- **`A` fixes exactly the two vectors of `𝔽₂ e₁`.** -/
theorem forall_smul_eq_iff (v : Γ) : (∀ s : A, s • v = v) ↔ v.toAdd 1 = 0 ∧ v.toAdd 2 = 0 := by
  simp only [smul_def]
  revert v
  decide

/-- `A` fixes two vectors. -/
example : Nat.card (FixedPoints.subgroup A Γ) = 2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ by
    rw [FixedPoints.mem_subgroup, forall_smul_eq_iff]), Nat.card_eq_fintype_card]
  decide

/-- The sign `ZMod 2 → ℤˣ`, `x ↦ (-1)^x`, as a homomorphism. -/
def sign : Multiplicative (ZMod 2) →* ℤˣ where
  toFun x := if x.toAdd = 0 then 1 else -1
  map_one' := by decide
  map_mul' := by decide

/-- The pairing `v ↦ w ⬝ v` with `w`, as a homomorphism `Γ →* Multiplicative (ZMod 2)`. -/
def pairing (w : Fin 3 → ZMod 2) : Γ →* Multiplicative (ZMod 2) where
  toFun v := .ofAdd (w ⬝ᵥ v.toAdd)
  map_one' := by simp
  map_mul' x y := by simp [dotProduct_add]

/-- The linear character `χ_w : v ↦ (-1)^(w ⬝ v)` of `Γ` over `ℂ`. -/
noncomputable def χ (w : Fin 3 → ZMod 2) : Γ →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (sign.comp (pairing w))

/-- `χ_w x` is the sign `(-1)^(w ⬝ x)` mapped into `ℂˣ`. -/
private theorem χ_apply (w : Fin 3 → ZMod 2) (x : Γ) :
    χ w x = Units.map (Int.castRingHom ℂ).toMonoidHom (sign (pairing w x)) := by
  simp [χ]

/-- Values of `χ_w` agree in `ℂ` exactly when the signs agree in `ℤˣ`. -/
private theorem coe_χ_eq_coe_χ_iff {w w' : Fin 3 → ZMod 2} {x y : Γ} :
    ((χ w x : ℂˣ) : ℂ) = χ w' y ↔ sign (pairing w x) = sign (pairing w' y) := by
  rw [χ_apply, χ_apply, Units.val_inj,
    (Units.map_injective (f := (Int.castRingHom ℂ).toMonoidHom) Int.cast_injective).eq_iff]

/-- The characters `χ_w` are distinct. -/
theorem χ_injective : Function.Injective χ := by
  have key : ∀ w w' : Fin 3 → ZMod 2, (∀ x : Γ, sign (pairing w x) = sign (pairing w' x)) →
      w = w' := by
    decide
  exact fun w w' h ↦ key w w' fun x ↦ coe_χ_eq_coe_χ_iff.1 (by rw [h])

/-- The functions `g ↦ χ_w g` with values in `ℂ` are distinct. -/
theorem coe_χ_injective : Function.Injective fun w (g : Γ) ↦ ((χ w g : ℂˣ) : ℂ) := fun _ _ h ↦
  χ_injective (MonoidHom.ext fun g ↦ Units.ext (congrFun h g))

/-- **`χ_w` is invariant under `A` exactly when `w₁ = 0`.** -/
theorem forall_χ_smul_eq_iff (w : Fin 3 → ZMod 2) :
    (∀ (s : A) (g : Γ), ((χ w (s • g) : ℂˣ) : ℂ) = χ w g) ↔ w 0 = 0 := by
  simp only [coe_χ_eq_coe_χ_iff, smul_def]
  revert w
  decide

/-- The irreducible characters of `Γ` over `ℂ` are exactly the eight `χ_w`: these are distinct
irreducible characters, and `Γ` is abelian of order `8`, with eight conjugacy classes. -/
theorem irreducibleCharacters_eq :
    irreducibleCharacters ℂ Γ = Set.range fun w g ↦ ((χ w g : ℂˣ) : ℂ) := by
  have hsub : (Set.range fun w g ↦ ((χ w g : ℂˣ) : ℂ)) ⊆ irreducibleCharacters ℂ Γ := by
    rintro _ ⟨w, rfl⟩
    exact (χ w).coe_mem_irreducibleCharacters
  have hcl : Nat.card (ConjClasses Γ) = 8 := by
    rw [← Nat.card_congr (ConjClasses.mkEquiv (α := Γ))]
    simp [Γ, Nat.card_eq_fintype_card, ZMod.card]
  have : Invertible (Nat.card Γ : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm
  rw [← Nat.card_coe_set_eq, card_irreducibleCharacters, hcl,
    Set.ncard_range_of_injective coe_χ_injective]
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- **`A` fixes four irreducible characters but only two vectors**: the invariant irreducible
characters are the four `χ_w` with `w₁ = 0`. -/
example : Nat.card (invariantIrreducibleCharacters ℂ A Γ) = 4 := by
  have : invariantIrreducibleCharacters ℂ A Γ =
      (fun w g ↦ ((χ w g : ℂˣ) : ℂ)) '' {w | w 0 = 0} := by
    ext ψ
    rw [mem_invariantIrreducibleCharacters_iff, irreducibleCharacters_eq]
    constructor
    · rintro ⟨⟨w, rfl⟩, h⟩
      exact ⟨w, (forall_χ_smul_eq_iff w).1 h, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, rfl⟩, (forall_χ_smul_eq_iff w).2 hw⟩
  rw [this, Nat.card_image_of_injective coe_χ_injective, Nat.card_eq_fintype_card]
  decide

/-- **Each nonidentity element of `A` fixes four vectors.** -/
example (s : A) (hs : s ≠ 1) : Fintype.card {v : Γ // s • v = v} = 4 := by
  simp only [smul_def]
  revert s
  decide

/-- **Each nonidentity element of `A` fixes four characters `χ_w`**, as Brauer's permutation lemma
requires. -/
example (s : A) (hs : s ≠ 1) :
    Fintype.card {w : Fin 3 → ZMod 2 // ∀ g : Γ, ((χ w (s • g) : ℂˣ) : ℂ) = χ w g} = 4 := by
  simp only [coe_χ_eq_coe_χ_iff, smul_def]
  revert s
  decide

/-! ### Orbit counts

Burnside's lemma turns Brauer's permutation lemma into an equality of orbit counts for every group
of automorphisms (`TauCeti.natCard_orbits_irreducibleCharacters_eq_natCard_orbits_conjClasses`).
Here both counts are `(8 + 4 + 4 + 4) / 4 = 5`: they are computed below independently, from the
fixed points of each element of `A` on the classes and on the characters. -/

/-- The image `A'` of `A` in `MulAut Γ`, through which `A` acts on the conjugacy classes and the
irreducible characters of `Γ`. -/
noncomputable abbrev A' : Subgroup (MulAut Γ) :=
  (MulDistribMulAction.toMulAut A Γ).range

/-- `A` acts on `Γ` through `MulDistribMulAction.toMulAut` by `actFun`. -/
private theorem toMulAut_apply_eq (s : A) (v : Γ) :
    MulDistribMulAction.toMulAut A Γ s v = actFun s v := by
  rw [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply, smul_def]

/-- `A` acts faithfully on `Γ`. -/
theorem toMulAut_injective : Function.Injective (MulDistribMulAction.toMulAut A Γ) := by
  have key : ∀ s t : A, (∀ v : Γ, actFun s v = actFun t v) → s = t := by decide
  exact fun s t h ↦ key s t fun v ↦ DFunLike.congr_fun h v

/-- **Burnside's lemma for `A'`**, as a sum over `A`. -/
theorem natCard_orbits_mul_four (X : Type*) [MulAction (MulAut Γ) X] [Finite X] :
    Nat.card (orbitRel.Quotient A' X) * 4 =
      ∑ s : A, Nat.card (fixedBy X (MulDistribMulAction.toMulAut A Γ s)) := by
  classical
  have : Fintype (orbitRel.Quotient A' X) := Fintype.ofFinite _
  have : Fintype X := Fintype.ofFinite X
  have : Fintype A' := Fintype.ofFinite A'
  let e := MonoidHom.ofInjective toMulAut_injective
  have hA' : Fintype.card A' = 4 := by
    rw [← Fintype.card_congr e.toEquiv]
    decide
  rw [← Fintype.card_eq_nat_card, ← hA', ← sum_card_fixedBy_eq_card_orbits_mul_card_group,
    ← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : fixedBy X (e s) = fixedBy X (MulDistribMulAction.toMulAut A Γ s) := by
    ext x
    rw [mem_fixedBy, mem_fixedBy, Subgroup.smul_def, MonoidHom.ofInjective_apply]
  rw [Fintype.card_eq_nat_card, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, hs]

/-- **`A` has five orbits on the conjugacy classes of `Γ`**: the identity fixes the eight classes
and each nonidentity element four, and `(8 + 4 + 4 + 4) / 4 = 5`. -/
theorem natCard_orbits_conjClasses : Nat.card (orbitRel.Quotient A' (ConjClasses Γ)) = 5 := by
  classical
  have hfix (s : A) : Nat.card (fixedBy (ConjClasses Γ) (MulDistribMulAction.toMulAut A Γ s)) =
      Fintype.card {v : Γ // s • v = v} := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr ((Equiv.subtypeEquiv
      (Equiv.ofBijective _ ConjClasses.mk_bijective) fun v ↦ ?_).symm)
    rw [mem_fixedBy, Equiv.ofBijective_apply, MulAut.smul_conjClasses_mk, toMulAut_apply_eq,
      ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq, smul_def]
  have h := natCard_orbits_mul_four (ConjClasses Γ)
  simp only [hfix, smul_def] at h
  have h20 : (∑ s : A, Fintype.card {v : Γ // actFun s v = v}) = 20 := by decide
  omega

/-- The irreducible characters of `Γ` are indexed by `w ∈ 𝔽₂³`, through `w ↦ χ_w`. -/
private noncomputable def equivIrreducibleCharacters :
    (Fin 3 → ZMod 2) ≃ irreducibleCharacters ℂ Γ :=
  (Equiv.ofInjective _ coe_χ_injective).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [irreducibleCharacters_eq])

/-- `equivIrreducibleCharacters w` is the character `χ_w`. -/
private theorem coe_equivIrreducibleCharacters_apply (w : Fin 3 → ZMod 2) (g : Γ) :
    (equivIrreducibleCharacters w : Γ → ℂ) g = ((χ w g : ℂˣ) : ℂ) :=
  rfl

/-- **`A` has five orbits on the irreducible characters of `Γ`**: the identity fixes the eight
characters and each nonidentity element four, and `(8 + 4 + 4 + 4) / 4 = 5`. -/
theorem natCard_orbits_irreducibleCharacters :
    Nat.card (orbitRel.Quotient A' (irreducibleCharacters ℂ Γ)) = 5 := by
  classical
  have hfix (s : A) :
      Nat.card (fixedBy (irreducibleCharacters ℂ Γ) (MulDistribMulAction.toMulAut A Γ s)) =
        Fintype.card {w : Fin 3 → ZMod 2 //
          ∀ g : Γ, sign (pairing w (actFun s g)) = sign (pairing w g)} := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr ((Equiv.subtypeEquiv equivIrreducibleCharacters fun w ↦ ?_).symm)
    rw [mem_fixedBy_irreducibleCharacters_iff, funext_iff]
    refine forall_congr' fun g ↦ ?_
    rw [Function.comp_apply, coe_equivIrreducibleCharacters_apply,
      coe_equivIrreducibleCharacters_apply, toMulAut_apply_eq, ← coe_χ_eq_coe_χ_iff]
  have h := natCard_orbits_mul_four (irreducibleCharacters ℂ Γ)
  simp only [hfix] at h
  have h20 : (∑ s : A, Fintype.card {w : Fin 3 → ZMod 2 //
      ∀ g : Γ, sign (pairing w (actFun s g)) = sign (pairing w g)}) = 20 := by decide
  omega

/-- The two orbit counts agree, as the orbit form of Brauer's permutation lemma requires. -/
example : Nat.card (orbitRel.Quotient A' (irreducibleCharacters ℂ Γ)) =
    Nat.card (orbitRel.Quotient A' (ConjClasses Γ)) :=
  natCard_orbits_irreducibleCharacters_eq_natCard_orbits_conjClasses A'

end TauCeti.Examples.RepresentationTheory.BrauerPermutationNoncyclic
