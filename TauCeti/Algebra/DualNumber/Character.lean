/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.Units

/-!
# First-order deformations of characters

Let `R` be a commutative ring and `δ : G →* Rˣ` a character of a monoid `G`. A *first-order
deformation* of `δ` is a character `δ' : G →* R[ε]ˣ` with values in the units of the dual numbers
that reduces to `δ` modulo `ε`. For an additive character `ψ : G → R`, the character

```text
δ (1 + ε ψ) : g ↦ δ(g) (1 + ε ψ(g))
```

(`MonoidHom.dualNumberDeformation`) is such a deformation, and every deformation of `δ` has this
form for a unique `ψ` (`MonoidHom.dualNumberDeformationEquiv`). So the first-order deformations
of `δ` are parametrized by the additive characters `Hom(G, R)`, the tangent space of the
deformation problem of `δ`. Products of deformations add the parameters
(`MonoidHom.dualNumberDeformation_mul_dualNumberDeformation`), and the coefficient change
`ε ↦ c ε` multiplies them by `c` (`MonoidHom.unitsMap_map_comp_dualNumberDeformation`).

This is the normalization `ψ ↦ δ (1 + ε ψ)` under which the extensions of a character `δ` of a
`p`-adic group by itself, and the first-order deformations of the rank-one `(φ, Γ)`-module
`R(δ)`, are identified with `Hom(Kˣ, E)` or `Hom(T(K), E)`.

## Main definitions

* `MonoidHom.dualNumberDeformation δ ψ`: the deformation `δ (1 + ε ψ)`.
* `MonoidHom.dualNumberDeformationEquiv δ`: the bijection between the additive characters and the
  characters with values in `R[ε]ˣ` that reduce to `δ`.

## Main results

* `MonoidHom.unitsMap_fstHom_comp_dualNumberDeformation`: `δ (1 + ε ψ)` reduces to `δ`.
* `MonoidHom.exists_dualNumberDeformation_eq`, `MonoidHom.dualNumberDeformation_inj`: every
  character with values in `R[ε]ˣ` is `δ (1 + ε ψ)` for a unique pair `(δ, ψ)`.
* `MonoidHom.dualNumberDeformation_apply_eq_one_iff`, `MonoidHom.ker_dualNumberDeformation`:
  `δ (1 + ε ψ)` is trivial exactly where both `δ` and `ψ` are.

## References

* Y. Ding, *p-adic Hodge parameters in the crystabelline representations of `GL_n`*,
  Publ. Math. IHÉS 142 (2025), §2.3.1, (2.11), and §3.1.1.
-/

public section

noncomputable section

open TrivSqZeroExt TauCeti

namespace MonoidHom

variable {G R : Type*} [Monoid G] [CommRing R]

/-- The **first-order deformation** `δ (1 + ε ψ)` of a character `δ : G →* Rˣ` in the direction of
an additive character `ψ`: the character `g ↦ δ(g) (1 + ε ψ(g))` with values in the units of the
dual numbers `R[ε]`. -/
def dualNumberDeformation (δ : G →* Rˣ) (ψ : Additive G →+ R) : G →* (DualNumber R)ˣ :=
  (dualNumberUnitsMulEquiv R).symm.toMonoidHom.comp
    (δ.prod (AddMonoidHom.toMultiplicativeRight ψ))

/-- `δ (1 + ε ψ)` is the scalar unit `δ(g)` times the principal unit `1 + ε ψ(g)`. -/
theorem dualNumberDeformation_apply (δ : G →* Rˣ) (ψ : Additive G →+ R) (g : G) :
    δ.dualNumberDeformation ψ g =
      Units.map (algebraMap R (DualNumber R) : R →* DualNumber R) (δ g) *
        dualNumberUnit (ψ (Additive.ofMul g)) := by
  ext : 1
  simp [dualNumberDeformation, algebraMap_eq_inl]

/-- The scalar part of `δ (1 + ε ψ)` is `δ`. -/
@[simp]
theorem fst_dualNumberDeformation_apply (δ : G →* Rˣ) (ψ : Additive G →+ R) (g : G) :
    (δ.dualNumberDeformation ψ g : DualNumber R).fst = δ g := by
  simp [dualNumberDeformation_apply, algebraMap_eq_inl]

/-- The `ε`-part of `δ (1 + ε ψ)` is `δ ψ`. -/
@[simp]
theorem snd_dualNumberDeformation_apply (δ : G →* Rˣ) (ψ : Additive G →+ R) (g : G) :
    (δ.dualNumberDeformation ψ g : DualNumber R).snd = δ g * ψ (Additive.ofMul g) := by
  simp [dualNumberDeformation_apply, algebraMap_eq_inl]

/-- Under the splitting of `R[ε]ˣ` into scalar and principal units, `δ (1 + ε ψ)` is the pair
`(δ, ψ)`. -/
@[simp]
theorem dualNumberUnitsMulEquiv_dualNumberDeformation_apply (δ : G →* Rˣ) (ψ : Additive G →+ R)
    (g : G) :
    dualNumberUnitsMulEquiv R (δ.dualNumberDeformation ψ g) =
      (δ g, Multiplicative.ofAdd (ψ (Additive.ofMul g))) := by
  simp [dualNumberDeformation]

/-- `δ (1 + ε ψ)` reduces to `δ` modulo `ε`. -/
@[simp]
theorem unitsMap_fstHom_comp_dualNumberDeformation (δ : G →* Rˣ) (ψ : Additive G →+ R) :
    (Units.map (fstHom R R R : DualNumber R →* R)).comp (δ.dualNumberDeformation ψ) = δ := by
  ext g
  simp

/-- The deformation in the direction `0` is the trivial deformation: `δ` read in `R[ε]`. -/
@[simp]
theorem dualNumberDeformation_zero (δ : G →* Rˣ) :
    δ.dualNumberDeformation 0 =
      (Units.map (algebraMap R (DualNumber R) : R →* DualNumber R)).comp δ := by
  ext g : 1
  simp [dualNumberDeformation_apply]

/-- Multiplying first-order deformations multiplies the characters and adds the directions:
`δ (1 + ε ψ) · δ' (1 + ε ψ') = δ δ' (1 + ε (ψ + ψ'))`. -/
@[simp]
theorem dualNumberDeformation_mul_dualNumberDeformation (δ δ' : G →* Rˣ)
    (ψ ψ' : Additive G →+ R) :
    δ.dualNumberDeformation ψ * δ'.dualNumberDeformation ψ' =
      (δ * δ').dualNumberDeformation (ψ + ψ') := by
  ext g : 1
  apply Units.ext
  apply TrivSqZeroExt.ext
  · simp
  · simp only [mul_apply, Units.val_mul, DualNumber.snd_mul, fst_dualNumberDeformation_apply,
      snd_dualNumberDeformation_apply, add_apply]
    ring

/-- The trivial deformation of a scalar unit character, multiplied by `δ (1 + ε ψ)`, gives the
deformation of the product in the same direction. -/
theorem unitsMap_algebraMap_comp_mul_dualNumberDeformation (χ δ : G →* Rˣ)
    (ψ : Additive G →+ R) :
    (Units.map (algebraMap R (DualNumber R) : R →* DualNumber R)).comp χ *
        δ.dualNumberDeformation ψ = (χ * δ).dualNumberDeformation ψ := by
  rw [← dualNumberDeformation_zero, dualNumberDeformation_mul_dualNumberDeformation, zero_add]

/-- The coefficient change `R[ε] → R[ε]` induced by an `R`-linear map `f : R → R` (for instance
`ε ↦ c ε`) carries `δ (1 + ε ψ)` to `δ (1 + ε f(ψ))`. -/
theorem unitsMap_map_comp_dualNumberDeformation (f : R →ₗ[R] R) (δ : G →* Rˣ)
    (ψ : Additive G →+ R) :
    (Units.map (TrivSqZeroExt.map f : DualNumber R →* DualNumber R)).comp
        (δ.dualNumberDeformation ψ) =
      δ.dualNumberDeformation (f.toAddMonoidHom.comp ψ) := by
  ext g : 1
  apply Units.ext
  apply TrivSqZeroExt.ext
  · simp
  · simp [← smul_eq_mul]

/-- **Every character with values in `R[ε]ˣ` is a first-order deformation** of its reduction
modulo `ε`. -/
theorem exists_dualNumberDeformation_eq (δ' : G →* (DualNumber R)ˣ) :
    ∃ ψ : Additive G →+ R,
      ((Units.map (fstHom R R R : DualNumber R →* R)).comp δ').dualNumberDeformation ψ = δ' := by
  refine ⟨MonoidHom.toAdditiveLeft
    ((MonoidHom.snd _ _).comp ((dualNumberUnitsMulEquiv R).toMonoidHom.comp δ')), ?_⟩
  ext g : 1
  apply (dualNumberUnitsMulEquiv R).injective
  refine Prod.ext ?_ ?_ <;> simp

/-- **The pair `(δ, ψ)` is determined by `δ (1 + ε ψ)`.** -/
@[simp]
theorem dualNumberDeformation_inj {δ δ' : G →* Rˣ} {ψ ψ' : Additive G →+ R} :
    δ.dualNumberDeformation ψ = δ'.dualNumberDeformation ψ' ↔ δ = δ' ∧ ψ = ψ' := by
  refine ⟨fun h ↦ ?_, fun ⟨hδ, hψ⟩ ↦ hδ ▸ hψ ▸ rfl⟩
  have hδ : δ = δ' := by
    rw [← unitsMap_fstHom_comp_dualNumberDeformation δ ψ, h,
      unitsMap_fstHom_comp_dualNumberDeformation]
  refine ⟨hδ, ?_⟩
  subst hδ
  ext g
  have hg := congrArg (fun χ : G →* (DualNumber R)ˣ ↦ (χ g : DualNumber R).snd) h
  simp only [snd_dualNumberDeformation_apply] at hg
  exact (Units.mul_right_inj (δ g)).1 hg

/-- For fixed `δ`, the deformation `δ (1 + ε ψ)` determines `ψ`. -/
theorem dualNumberDeformation_injective (δ : G →* Rˣ) :
    Function.Injective δ.dualNumberDeformation :=
  fun _ _ h ↦ (dualNumberDeformation_inj.1 h).2

/-- **The first-order deformations of a character are parametrized by the additive characters.**
The characters `G →* R[ε]ˣ` reducing to `δ` modulo `ε` are exactly the `δ (1 + ε ψ)`, each for a
unique `ψ`. -/
def dualNumberDeformationEquiv (δ : G →* Rˣ) :
    (Additive G →+ R) ≃
      {δ' : G →* (DualNumber R)ˣ // (Units.map (fstHom R R R : DualNumber R →* R)).comp δ' = δ} :=
  Equiv.ofBijective (fun ψ ↦ ⟨δ.dualNumberDeformation ψ, by simp⟩)
    ⟨fun _ _ h ↦ δ.dualNumberDeformation_injective (congrArg Subtype.val h), fun ⟨δ', hδ'⟩ ↦
      let ⟨ψ, hψ⟩ := exists_dualNumberDeformation_eq δ'
      ⟨ψ, Subtype.ext (hδ' ▸ hψ)⟩⟩

@[simp]
theorem coe_dualNumberDeformationEquiv_apply (δ : G →* Rˣ) (ψ : Additive G →+ R) :
    (δ.dualNumberDeformationEquiv ψ : G →* (DualNumber R)ˣ) = δ.dualNumberDeformation ψ :=
  (rfl)

/-- The deformation in the direction attached to a lift `δ'` of `δ` is `δ'`. -/
@[simp]
theorem dualNumberDeformation_dualNumberDeformationEquiv_symm_apply (δ : G →* Rˣ)
    (δ' : {δ' : G →* (DualNumber R)ˣ //
      (Units.map (fstHom R R R : DualNumber R →* R)).comp δ' = δ}) :
    δ.dualNumberDeformation (δ.dualNumberDeformationEquiv.symm δ') = δ' :=
  congrArg Subtype.val (δ.dualNumberDeformationEquiv.apply_symm_apply δ')

/-- `δ (1 + ε ψ)` is trivial at `g` exactly when `δ(g) = 1` and `ψ(g) = 0`. -/
theorem dualNumberDeformation_apply_eq_one_iff (δ : G →* Rˣ) (ψ : Additive G →+ R) (g : G) :
    δ.dualNumberDeformation ψ g = 1 ↔ δ g = 1 ∧ ψ (Additive.ofMul g) = 0 := by
  rw [Units.ext_iff, TrivSqZeroExt.ext_iff, Units.ext_iff]
  simp only [fst_dualNumberDeformation_apply, snd_dualNumberDeformation_apply, Units.val_one,
    fst_one, snd_one]
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [h₁, one_mul] at h₂
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂, mul_zero]
    exact ⟨rfl, rfl⟩

/-- The kernel of `δ (1 + ε ψ)` is the intersection of the kernels of `δ` and of `ψ`. -/
theorem ker_dualNumberDeformation {G : Type*} [Group G] (δ : G →* Rˣ) (ψ : Additive G →+ R) :
    (δ.dualNumberDeformation ψ).ker = δ.ker ⊓ (AddMonoidHom.toMultiplicativeRight ψ).ker := by
  ext g
  simp [dualNumberDeformation_apply_eq_one_iff]

end MonoidHom
