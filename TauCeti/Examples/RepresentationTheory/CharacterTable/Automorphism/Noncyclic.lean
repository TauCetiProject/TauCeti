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
@[expose] def actFun (s : A) (v : Γ) : Γ :=
  .ofAdd (v.toAdd + (s.toAdd.1 * v.toAdd 1 + s.toAdd.2 * v.toAdd 2) • Pi.single 0 1)

/-- `A` acts on `Γ` by automorphisms. -/
local instance instMulDistribMulActionAΓ : MulDistribMulAction A Γ where
  smul := actFun
  one_smul := by decide
  mul_smul := by decide
  smul_mul := by decide
  smul_one := by decide

/-- The action is `actFun`. -/
theorem smul_def (s : A) (v : Γ) : s • v = actFun s v :=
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
@[expose] def sign : Multiplicative (ZMod 2) →* ℤˣ where
  toFun x := if x.toAdd = 0 then 1 else -1
  map_one' := rfl
  map_mul' := by decide

/-- The pairing `v ↦ w ⬝ v` with `w`, as a homomorphism `Γ →* Multiplicative (ZMod 2)`. -/
@[expose] def pairing (w : Fin 3 → ZMod 2) : Γ →* Multiplicative (ZMod 2) where
  toFun v := .ofAdd (w ⬝ᵥ v.toAdd)
  map_one' := by simp
  map_mul' x y := by simp [dotProduct_add]

/-- The linear character `χ_w : v ↦ (-1)^(w ⬝ v)` of `Γ` over `ℂ`. -/
@[expose] noncomputable def χ (w : Fin 3 → ZMod 2) : Γ →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (sign.comp (pairing w))

/-- Values of `χ_w` agree in `ℂ` exactly when the signs agree in `ℤˣ`. -/
theorem coe_χ_eq_coe_χ_iff {w w' : Fin 3 → ZMod 2} {x y : Γ} :
    ((χ w x : ℂˣ) : ℂ) = χ w' y ↔ sign (pairing w x) = sign (pairing w' y) := by
  have hf : Function.Injective (Units.map (Int.castRingHom ℂ).toMonoidHom) := fun u v h ↦
    Units.ext (by simpa using congrArg Units.val h)
  exact Units.val_inj.trans hf.eq_iff

/-- The characters `χ_w` are distinct. -/
theorem χ_injective : Function.Injective χ := by
  have key : ∀ w w' : Fin 3 → ZMod 2, (∀ x : Γ, sign (pairing w x) = sign (pairing w' x)) →
      w = w' := by
    decide
  exact fun w w' h ↦ key w w' fun x ↦ coe_χ_eq_coe_χ_iff.1 (by rw [h])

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
  have hinj : Function.Injective fun w (g : Γ) ↦ ((χ w g : ℂˣ) : ℂ) := fun w w' h ↦
    χ_injective (MonoidHom.ext fun g ↦ Units.ext (congrFun h g))
  have hcl : Nat.card (ConjClasses Γ) = 8 := by
    rw [← Nat.card_congr (Equiv.ofBijective (ConjClasses.mk (α := Γ))
      ⟨fun x y h ↦ isConj_iff_eq.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h),
        ConjClasses.mk_surjective⟩)]
    simp [Γ, Nat.card_eq_fintype_card, ZMod.card]
  have : Invertible (Nat.card Γ : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm
  rw [← Nat.card_coe_set_eq, card_irreducibleCharacters, hcl, Set.ncard_range_of_injective hinj]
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
  have hinj : Function.Injective fun w (g : Γ) ↦ ((χ w g : ℂˣ) : ℂ) := fun w w' h ↦
    χ_injective (MonoidHom.ext fun g ↦ Units.ext (congrFun h g))
  rw [this, Nat.card_image_of_injective hinj, Nat.card_eq_fintype_card]
  rfl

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

end TauCeti.Examples.RepresentationTheory.BrauerPermutationNoncyclic
