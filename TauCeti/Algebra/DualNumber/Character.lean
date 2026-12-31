/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.Units

/-!
# First-order deformations of characters

Let `R` be a commutative ring and `δ : G →* Rˣ` a character of a monoid `G` (a `MulOneClass`
suffices). A *first-order
deformation* of `δ` is a character `δ' : G →* R[ε]ˣ` with values in the units of the dual numbers
that reduces to `δ` modulo `ε`. For an additive character `ψ : G → R`, the character

```text
δ (1 + ε ψ) : g ↦ δ(g) (1 + ε ψ(g))
```

(`MonoidHom.dualNumberDeformation`) is such a deformation, and every deformation of `δ` has this
form for a unique `ψ` (`MonoidHom.dualNumberDeformationEquiv`). So the first-order deformations
of `δ` are parametrized by the additive characters `Hom(G, R)`, the tangent space of the
deformation problem of `δ`. Products of deformations add the parameters
(`MonoidHom.dualNumberDeformation_mul_dualNumberDeformation`), inverses negate them
(`MonoidHom.inv_dualNumberDeformation`), restriction along `H →* G` restricts them
(`MonoidHom.dualNumberDeformation_comp`), and the coefficient change
`ε ↦ c ε` multiplies them by `c` (`MonoidHom.unitsMap_map_comp_dualNumberDeformation`).
Restricting `ψ` and the deformation by matching conditions gives
`MonoidHom.dualNumberDeformationSubtypeEquiv`.

This is the normalization `ψ ↦ δ (1 + ε ψ)` under which, for a `p`-adic field `K`, the
self-extensions of a locally analytic character `δ` of `Kˣ` (resp. of the diagonal torus `T(K)`)
are identified with `Hom(Kˣ, E)` (resp. `Hom(T(K), E)`); separately, the first-order deformations
of the rank-one `(φ, Γ)`-module `R(δ)` attached to a character `δ` of `Kˣ` are identified with
`Hom(Kˣ, E)`. In these `p`-adic applications `Hom(Kˣ, E)` and `Hom(T(K), E)` denote the
continuous, equivalently locally `ℚ_p`-analytic, additive characters rather than all of them;
the restriction to continuous characters is
`MonoidHom.continuousDualNumberDeformationEquiv`.

## Main definitions

* `MonoidHom.dualNumberDeformation δ ψ`: the deformation `δ (1 + ε ψ)`.
* `MonoidHom.dualNumberDeformationEquiv δ`: the bijection between the additive characters and the
  characters with values in `R[ε]ˣ` that reduce to `δ`.
* `MonoidHom.dualNumberDeformationSubtypeEquiv δ h`: its restriction to directions and lifts
  satisfying conditions `P` and `Q` with `P ψ ↔ Q (δ (1 + ε ψ))`.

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

variable {G R : Type*} [MulOneClass G] [CommRing R]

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
  -- Under the splitting of `R[ε]ˣ`, both sides are the pair `(δ δ', ψ + ψ')`.
  ext g : 1
  apply (dualNumberUnitsMulEquiv R).injective
  simp only [mul_apply, map_mul, dualNumberUnitsMulEquiv_dualNumberDeformation_apply,
    Prod.mk_mul_mk, add_apply, ofAdd_add]

/-- The trivial deformation of a scalar unit character, multiplied by `δ (1 + ε ψ)`, gives the
deformation of the product in the same direction. -/
@[simp]
theorem unitsMap_algebraMap_comp_mul_dualNumberDeformation (χ δ : G →* Rˣ)
    (ψ : Additive G →+ R) :
    (Units.map (algebraMap R (DualNumber R) : R →* DualNumber R)).comp χ *
        δ.dualNumberDeformation ψ = (χ * δ).dualNumberDeformation ψ := by
  rw [← dualNumberDeformation_zero, dualNumberDeformation_mul_dualNumberDeformation, zero_add]

/-- `δ (1 + ε ψ)`, multiplied by the trivial deformation of a scalar unit character, gives the
deformation of the product in the same direction. -/
@[simp]
theorem dualNumberDeformation_mul_unitsMap_algebraMap_comp (δ χ : G →* Rˣ)
    (ψ : Additive G →+ R) :
    δ.dualNumberDeformation ψ *
        (Units.map (algebraMap R (DualNumber R) : R →* DualNumber R)).comp χ =
      (δ * χ).dualNumberDeformation ψ := by
  rw [← dualNumberDeformation_zero, dualNumberDeformation_mul_dualNumberDeformation, add_zero]

/-- The inverse of `δ (1 + ε ψ)` is `δ⁻¹ (1 - ε ψ)`. -/
@[simp]
theorem inv_dualNumberDeformation (δ : G →* Rˣ) (ψ : Additive G →+ R) :
    (δ.dualNumberDeformation ψ)⁻¹ = δ⁻¹.dualNumberDeformation (-ψ) := by
  -- Under the splitting of `R[ε]ˣ`, both sides are the pair `(δ⁻¹, -ψ)`.
  ext g : 1
  apply (dualNumberUnitsMulEquiv R).injective
  simp only [inv_apply, map_inv, dualNumberUnitsMulEquiv_dualNumberDeformation_apply,
    Prod.inv_mk, neg_apply, ofAdd_neg]

/-- Restricting `δ (1 + ε ψ)` along a homomorphism `f : H →* G` gives the deformation of the
restricted character in the restricted direction. -/
@[simp]
theorem dualNumberDeformation_comp {H : Type*} [MulOneClass H] (δ : G →* Rˣ)
    (ψ : Additive G →+ R) (f : H →* G) :
    (δ.dualNumberDeformation ψ).comp f =
      (δ.comp f).dualNumberDeformation (ψ.comp (MonoidHom.toAdditive f)) := by
  ext h : 1
  apply (dualNumberUnitsMulEquiv R).injective
  simp

/-- The coefficient change `R[ε] → R[ε]` induced by an `R`-linear map `f : R → R` (for instance
`ε ↦ c ε`) carries `δ (1 + ε ψ)` to `δ (1 + ε f(ψ))`. -/
@[simp]
theorem unitsMap_map_comp_dualNumberDeformation (δ : G →* Rˣ) (f : R →ₗ[R] R)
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
  -- The splitting of `R[ε]ˣ` sends `δ (1 + ε ψ)` to the pair `(δ, ψ)`.
  have h' (g : G) := congrArg (dualNumberUnitsMulEquiv R) (DFunLike.congr_fun h g)
  simp only [dualNumberUnitsMulEquiv_dualNumberDeformation_apply, Prod.mk.injEq,
    EmbeddingLike.apply_eq_iff_eq] at h'
  exact ⟨MonoidHom.ext fun g ↦ (h' g).1, AddMonoidHom.ext fun x ↦ (h' x.toMul).2⟩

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

/-- The direction attached to a lift `δ'` of `δ` is the normalized infinitesimal coefficient
`ψ(g) = δ(g)⁻¹ · b` of `δ'(g) = δ(g) + b ε`. -/
@[simp]
theorem dualNumberDeformationEquiv_symm_apply (δ : G →* Rˣ)
    (δ' : {δ' : G →* (DualNumber R)ˣ //
      (Units.map (fstHom R R R : DualNumber R →* R)).comp δ' = δ}) (x : Additive G) :
    δ.dualNumberDeformationEquiv.symm δ' x =
      ((δ x.toMul)⁻¹ : Rˣ) * ((δ' : G →* (DualNumber R)ˣ) x.toMul : DualNumber R).snd := by
  have h := congrArg (fun χ : G →* (DualNumber R)ˣ ↦ (χ x.toMul : DualNumber R).snd)
    (δ.dualNumberDeformation_dualNumberDeformationEquiv_symm_apply δ')
  simp only [snd_dualNumberDeformation_apply, ofMul_toMul] at h
  rw [← h, Units.inv_mul_cancel_left]

/-- The restriction of `δ.dualNumberDeformationEquiv` to the directions satisfying `P` and the
lifts satisfying `Q`, when `δ (1 + ε ψ)` satisfies `Q` exactly when `ψ` satisfies `P`. -/
def dualNumberDeformationSubtypeEquiv (δ : G →* Rˣ) {P : (Additive G →+ R) → Prop}
    {Q : (G →* (DualNumber R)ˣ) → Prop} (h : ∀ ψ, P ψ ↔ Q (δ.dualNumberDeformation ψ)) :
    {ψ // P ψ} ≃ {δ' : G →* (DualNumber R)ˣ //
      Q δ' ∧ (Units.map (fstHom R R R : DualNumber R →* R)).comp δ' = δ} :=
  (δ.dualNumberDeformationEquiv.subtypeEquiv (q := fun δ' ↦ Q δ'.val) h).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter _ Q).trans (Equiv.subtypeEquivRight fun _ ↦ and_comm)

@[simp]
theorem coe_dualNumberDeformationSubtypeEquiv_apply (δ : G →* Rˣ)
    {P : (Additive G →+ R) → Prop} {Q : (G →* (DualNumber R)ˣ) → Prop}
    (h : ∀ ψ, P ψ ↔ Q (δ.dualNumberDeformation ψ)) (ψ : {ψ // P ψ}) :
    (δ.dualNumberDeformationSubtypeEquiv h ψ : G →* (DualNumber R)ˣ) =
      δ.dualNumberDeformation ψ :=
  (rfl)

/-- The inverse of the restricted equivalence is the unrestricted inverse. -/
@[simp]
theorem coe_dualNumberDeformationSubtypeEquiv_symm_apply (δ : G →* Rˣ)
    {P : (Additive G →+ R) → Prop} {Q : (G →* (DualNumber R)ˣ) → Prop}
    (h : ∀ ψ, P ψ ↔ Q (δ.dualNumberDeformation ψ))
    (δ' : {δ' : G →* (DualNumber R)ˣ //
      Q δ' ∧ (Units.map (fstHom R R R : DualNumber R →* R)).comp δ' = δ}) :
    ((δ.dualNumberDeformationSubtypeEquiv h).symm δ' : Additive G →+ R) =
      δ.dualNumberDeformationEquiv.symm ⟨δ', δ'.property.right⟩ :=
  (rfl)

/-- `δ (1 + ε ψ)` is trivial at `g` exactly when `δ(g) = 1` and `ψ(g) = 0`. -/
@[simp]
theorem dualNumberDeformation_apply_eq_one_iff (δ : G →* Rˣ) (ψ : Additive G →+ R) (g : G) :
    δ.dualNumberDeformation ψ g = 1 ↔ δ g = 1 ∧ ψ (Additive.ofMul g) = 0 := by
  rw [← (dualNumberUnitsMulEquiv R).map_eq_one_iff,
    dualNumberUnitsMulEquiv_dualNumberDeformation_apply, Prod.mk_eq_one, ofAdd_eq_one]

/-- The kernel of `δ (1 + ε ψ)` is the intersection of the kernels of `δ` and of `ψ`. -/
theorem ker_dualNumberDeformation {G : Type*} [Group G] (δ : G →* Rˣ) (ψ : Additive G →+ R) :
    (δ.dualNumberDeformation ψ).ker = δ.ker ⊓ (AddMonoidHom.toMultiplicativeRight ψ).ker := by
  ext g
  simp [dualNumberDeformation_apply_eq_one_iff]

end MonoidHom
