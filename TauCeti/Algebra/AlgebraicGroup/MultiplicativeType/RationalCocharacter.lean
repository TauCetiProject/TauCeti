/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Basic
public import TauCeti.RepresentationTheory.Cyclic.CharacterGroup
public import TauCeti.RepresentationTheory.Smooth.Averaging.BaseChange
import TauCeti.Algebra.Coalgebra.GroupLike.Finite
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.LinearAlgebra.Contraction.FractionRing
import TauCeti.RepresentationTheory.Dual

/-!
# The Galois action on cocharacters and rational cocharacters

Let `L / k` be an extension with automorphism group `Γ`, and let `T` be a group of multiplicative
type over `k` that splits over `L`, for instance a torus, with coordinate Hopf algebra `H`. Its
characters over `L` form the `Γ`-module `X(T)` of group-like elements of `L ⊗[k] H`, and its
rational cocharacters form the `Γ`-module `X_*(T) ⊗ ℚ`, where `X_*(T) = Hom(X(T), ℤ)` carries the
contragredient action and `ℚ` the trivial one. This file defines that module and describes its
action and its invariants by the pairing with characters.

For a single automorphism `σ` it also defines the action of `σ` on `Hom(X(T), ℤ)`, the induced maps
on its coinvariants, and the average of a cocharacter `λ` over the powers of `σ`. If `σⁿ λ = λ` for
some `n ≠ 0`, this is the rational cocharacter `(λ + σ λ + ⋯ + σⁿ⁻¹ λ) / n`; if there is no such
`n`, it is `0` by convention. It is invariant under `σ`.

For the integral cocharacters over an algebraic closure, with the action of the absolute Galois
group, see `TauCeti.MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation`.

## Main declarations

* `TauCeti.MultiplicativeType.cocharacterAut`: the action of `σ` on `X_*(T)`.
* `TauCeti.MultiplicativeType.cocharacterCoinvariantsMap`: the map on the coinvariants of `σ` on
  `X_*(T)` induced by a morphism of groups.
* `TauCeti.MultiplicativeType.cocharacterIntertwiningMap`: the map on `X_*(T)` induced by a
  morphism of groups, as an intertwining map for the action of `Γ`.
* `TauCeti.MultiplicativeType.cocharacterAverage`: the average of a cocharacter over the powers of
  `σ`, which is `0` if the cocharacter is not periodic under `σ`.
* `TauCeti.cocharacterRepresentation k L H`: the action of `Γ` on `X_*(T)`.
* `TauCeti.rationalCocharacterRepresentation k L H`: the action of `Γ` on `X_*(T) ⊗ ℚ`.
* `TauCeti.dualTensorHom_rationalCocharacterRepresentation_apply`: this action is adjoint to the
  action on characters.
* `TauCeti.mem_invariants_rationalCocharacterRepresentation_iff`: a rational cocharacter is
  invariant exactly when pairing with it is a `Γ`-invariant function on `X(T)`.
* `TauCeti.rationalAverage_cocharacterRepresentation_mem_invariants`: if `Γ` is finite, averages of
  cocharacters over `Γ` are invariant.
* `TauCeti.dualTensorHom_rationalAverage_cocharacterRepresentation_mk`: if `Γ` is finite, the
  average of a cocharacter `λ` over `Γ` pairs with a character `χ` as the average of the integers
  `⟨λ, γ χ⟩`.
* `TauCeti.MultiplicativeType.rationalCocharacterRepresentation_cocharacterAverage`: averages are
  invariant under `σ`; `TauCeti.MultiplicativeType.dualTensorHom_cocharacterAverage_smul`: so are
  their pairings with the characters.
* `TauCeti.MultiplicativeType.cocharacterAverage_eq_zero_of_smul_eq_inv`: averages vanish if `σ`
  acts on `X(T)` by inversion.
* `TauCeti.MultiplicativeType.dualTensorHom_cocharacterAverage_apply`: the pairing of the average of
  a cocharacter with a character is an average over the powers of `σ`.
* `TauCeti.MultiplicativeType.exists_isPeriodicPt_groupLike`: if `X(T)` is finitely generated, some
  power `σⁿ` with `n ≠ 0` acts trivially on it.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17.
-/

public section

open Function Representation
open scoped TensorProduct

namespace TauCeti

variable (k L H : Type*) [CommSemiring k] [CommSemiring L] [Algebra k L] [CommSemiring H]
  [HopfAlgebra k H]

open MultiplicativeType

/-- The Galois action on the cocharacters `X_*(T) = Hom(X(T), ℤ)` over `L` of a group `T` of
multiplicative type with coordinate Hopf algebra `H`: contragredient to the action on the characters
of `T` over `L`. -/
noncomputable def cocharacterRepresentation :
    Representation ℤ (L ≃ₐ[k] L) (CocharacterGroup k L H) :=
  (Representation.ofMulDistribMulAction (L ≃ₐ[k] L) (CharacterGroup k L H)).dual

/-- The Galois action on cocharacters is the contragredient of the action on characters. -/
theorem cocharacterRepresentation_def : cocharacterRepresentation k L H =
    (Representation.ofMulDistribMulAction (L ≃ₐ[k] L) (CharacterGroup k L H)).dual :=
  (rfl)

/-- The Galois action on the rational cocharacters `X_*(T) ⊗ ℚ` of a group `T` of multiplicative
type with coordinate Hopf algebra `H`: contragredient to the action on the characters of `T` over
`L`, and trivial on `ℚ`. -/
noncomputable def rationalCocharacterRepresentation :
    Representation ℤ (L ≃ₐ[k] L) (RationalCocharacterGroup k L H) :=
  (cocharacterRepresentation k L H).tprod (Representation.trivial ℤ (L ≃ₐ[k] L) ℚ)

/-- The Galois action on rational cocharacters is the tensor product of the action on cocharacters
with the trivial representation on `ℚ`. -/
theorem rationalCocharacterRepresentation_def : rationalCocharacterRepresentation k L H =
    (cocharacterRepresentation k L H).tprod (Representation.trivial ℤ (L ≃ₐ[k] L) ℚ) :=
  (rfl)

variable {k L H}

/-- The image `σ λ` of a cocharacter `λ` pairs with a character `χ` as `λ` does with `σ⁻¹ χ`. -/
@[simp]
theorem _root_.AlgEquiv.cocharacterRepresentation_apply_ofMul (σ : L ≃ₐ[k] L)
    (l : CocharacterGroup k L H) (χ : CharacterGroup k L H) :
    cocharacterRepresentation k L H σ l (.ofMul χ) = l (.ofMul (σ⁻¹ • χ)) := by
  rw [cocharacterRepresentation_def, dual_apply, Module.Dual.transpose_apply,
    LinearMap.comp_apply, ofMulDistribMulAction_apply_apply, toMul_ofMul]

/-- A cocharacter is Galois invariant exactly when it is a Galois-invariant function on
characters. -/
theorem mem_invariants_cocharacterRepresentation_iff {l : CocharacterGroup k L H} :
    l ∈ (cocharacterRepresentation k L H).invariants ↔
      ∀ (σ : L ≃ₐ[k] L) (χ : CharacterGroup k L H), l (.ofMul (σ • χ)) = l (.ofMul χ) := by
  rw [cocharacterRepresentation_def, TauCeti.Representation.mem_invariants_dual_iff]
  simp only [ofMulDistribMulAction_apply_apply, Additive.forall, toMul_ofMul]

/-- **The Galois action is adjoint to the action on characters**: pairing `σ x` with the character
`χ` is pairing `x` with `σ⁻¹ χ`. -/
@[simp]
theorem dualTensorHom_rationalCocharacterRepresentation_apply (σ : L ≃ₐ[k] L)
    (x : RationalCocharacterGroup k L H) (χ : CharacterGroup k L H) :
    dualTensorHom ℤ _ ℚ (rationalCocharacterRepresentation k L H σ x) (.ofMul χ) =
      dualTensorHom ℤ _ ℚ x (.ofMul (σ⁻¹ • χ)) := by
  rw [rationalCocharacterRepresentation_def, cocharacterRepresentation_def,
    Representation.dualTensorHom_dual_tprod_apply, Representation.trivial_apply,
    Representation.ofMulDistribMulAction_apply_apply, toMul_ofMul]

/-- A rational cocharacter is Galois invariant exactly when pairing with it is a Galois-invariant
function on characters. -/
theorem mem_invariants_rationalCocharacterRepresentation_iff
    {x : RationalCocharacterGroup k L H} :
    x ∈ (rationalCocharacterRepresentation k L H).invariants ↔
      ∀ (σ : L ≃ₐ[k] L) (χ : CharacterGroup k L H),
        dualTensorHom ℤ _ ℚ x (.ofMul (σ • χ)) = dualTensorHom ℤ _ ℚ x (.ofMul χ) := by
  rw [rationalCocharacterRepresentation_def, cocharacterRepresentation_def,
    Representation.mem_invariants_dual_tprod_iff (dualTensorHom_injective_of_isFractionRing _ _ _)]
  simp only [Representation.trivial_apply, Representation.ofMulDistribMulAction_apply_apply,
    Additive.forall, toMul_ofMul]

/-- If `Γ` is finite, the averages of cocharacters over `Γ` are Galois-invariant rational
cocharacters. -/
theorem rationalAverage_cocharacterRepresentation_mem_invariants [Finite (L ≃ₐ[k] L)]
    (c : (cocharacterRepresentation k L H).Coinvariants) :
    (cocharacterRepresentation k L H).rationalAverage c ∈
      (rationalCocharacterRepresentation k L H).invariants := by
  rw [rationalCocharacterRepresentation_def]
  exact rationalAverage_mem_invariants _ c

/-- **The pairing of a Galois average with characters.** If `Γ` is finite, the average of a
cocharacter `λ` over `Γ` pairs with a character `χ` as the average of the integers `⟨λ, γ χ⟩`. -/
theorem dualTensorHom_rationalAverage_cocharacterRepresentation_mk [Fintype (L ≃ₐ[k] L)]
    (l : CocharacterGroup k L H) (χ : CharacterGroup k L H) :
    dualTensorHom ℤ _ ℚ ((cocharacterRepresentation k L H).rationalAverage
        (Coinvariants.mk _ l)) (.ofMul χ) =
      (∑ γ : L ≃ₐ[k] L, l (.ofMul (γ • χ)) : ℤ) / Nat.card (L ≃ₐ[k] L) := by
  have h := (ofMulDistribMulAction (L ≃ₐ[k] L)
    (CharacterGroup k L H)).dualTensorHom_rationalAverage_mk l (.ofMul χ)
  rw [← cocharacterRepresentation_def] at h
  simpa only [ofMulDistribMulAction_apply_apply, toMul_ofMul] using h

/-! ### The action of an automorphism on cocharacters, and averages -/

namespace MultiplicativeType

variable (H) in
/-- The action of an automorphism `σ` of `L` over `k` on the group `Hom(X, ℤ)` of cocharacters over
`L`, where `X` is the group of characters over `L`: it sends `λ` to `λ ∘ σ⁻¹`. -/
noncomputable def cocharacterAut (σ : L ≃ₐ[k] L) :
    CocharacterGroup k L H ≃+ CocharacterGroup k L H :=
  (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ).intDualAddEquiv

/-- The defining formula of `TauCeti.MultiplicativeType.cocharacterAut`. -/
theorem cocharacterAut_def (σ : L ≃ₐ[k] L) :
    cocharacterAut H σ =
      (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ).intDualAddEquiv :=
  (rfl)

/-- The image `σ λ` of a cocharacter `λ` pairs with a character `χ` as `λ` does with `σ⁻¹ χ`. -/
@[simp]
theorem cocharacterAut_apply_ofMul (σ : L ≃ₐ[k] L) (l : CocharacterGroup k L H)
    (χ : CharacterGroup k L H) : cocharacterAut H σ l (.ofMul χ) = l (.ofMul (σ⁻¹ • χ)) := by
  rw [cocharacterAut, MulEquiv.intDualAddEquiv_apply_ofMul,
    MulDistribMulAction.toMulEquiv_symm_apply]

/-- The image of a cocharacter `λ` under the inverse of the action of `σ` pairs with a character `χ`
as `λ` does with `σ χ`. -/
@[simp]
theorem cocharacterAut_symm_apply_ofMul (σ : L ≃ₐ[k] L) (l : CocharacterGroup k L H)
    (χ : CharacterGroup k L H) : (cocharacterAut H σ).symm l (.ofMul χ) = l (.ofMul (σ • χ)) := by
  rw [cocharacterAut, MulEquiv.intDualAddEquiv_symm_apply_ofMul,
    MulDistribMulAction.toMulEquiv_apply]

/-- The `n`-th iterate of the action of `σ` on cocharacters sends `λ` to `λ ∘ σ⁻ⁿ`. -/
@[simp]
theorem iterate_cocharacterAut_apply_ofMul (σ : L ≃ₐ[k] L) (n : ℕ) (l : CocharacterGroup k L H)
    (χ : CharacterGroup k L H) :
    (cocharacterAut H σ)^[n] l (.ofMul χ) = l (.ofMul (σ⁻¹ ^ n • χ)) := by
  induction n generalizing χ with
  | zero => rw [iterate_zero_apply, pow_zero, one_smul]
  | succ n ih => rw [iterate_succ_apply', cocharacterAut_apply_ofMul, ih, smul_smul, ← pow_succ]

/-- If `σⁿ` acts trivially on the characters, it acts trivially on the cocharacters. -/
theorem isPeriodicPt_cocharacterAut {σ : L ≃ₐ[k] L} {n : ℕ}
    (hσ : ∀ χ : CharacterGroup k L H,
      IsPeriodicPt (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ) n χ)
    (l : CocharacterGroup k L H) : IsPeriodicPt (cocharacterAut H σ) n l := by
  rw [cocharacterAut]
  exact MulEquiv.isPeriodicPt_intDualAddEquiv _ hσ l

/-- The action of `σ` on cocharacters is contragredient to the action on characters. -/
theorem cocharacterAut_apply (σ : L ≃ₐ[k] L) (l : CocharacterGroup k L H) :
    cocharacterAut H σ l = cocharacterRepresentation k L H σ l :=
  LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, cocharacterAut_apply_ofMul, AlgEquiv.cocharacterRepresentation_apply_ofMul]

/-- The action of `σ` on rational cocharacters is the scalar extension of its action on
cocharacters. -/
theorem rationalCocharacterRepresentation_eq_rTensor (σ : L ≃ₐ[k] L) :
    rationalCocharacterRepresentation k L H σ =
      (cocharacterAut H σ).toAddMonoidHom.toIntLinearMap.rTensor ℚ := by
  have h : cocharacterRepresentation k L H σ =
      (cocharacterAut H σ).toAddMonoidHom.toIntLinearMap :=
    LinearMap.ext fun l ↦ (cocharacterAut_apply σ l).symm
  have htriv : Representation.trivial ℤ (L ≃ₐ[k] L) ℚ σ = LinearMap.id :=
    LinearMap.ext fun q ↦ Representation.trivial_apply ℤ σ q
  rw [rationalCocharacterRepresentation_def, tprod_apply, h, htriv, ← LinearMap.rTensor_def]

/-- The map on characters induced by a morphism of coordinate rings commutes with `σ`. -/
theorem semiconj_characterMap {H' : Type*} [CommSemiring H'] [HopfAlgebra k H'] (φ : H →ₐc[k] H')
    (σ : L ≃ₐ[k] L) :
    Semiconj (characterMap L φ) (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ)
      (MulDistribMulAction.toMulEquiv (CharacterGroup k L H') σ) := fun χ ↦ by
  rw [MulDistribMulAction.toMulEquiv_apply, MulDistribMulAction.toMulEquiv_apply,
    characterMap_smul]

/-- If `σ` acts trivially on the characters, it acts trivially on the cocharacters. -/
theorem cocharacterAut_eq_refl_of_smul_eq {σ : L ≃ₐ[k] L}
    (htriv : ∀ χ : CharacterGroup k L H, σ • χ = χ) : cocharacterAut H σ = .refl _ :=
  AddEquiv.ext fun l ↦ by
    simpa [IsPeriodicPt, IsFixedPt] using isPeriodicPt_cocharacterAut (σ := σ) (n := 1)
      (by simpa [IsPeriodicPt, IsFixedPt] using htriv) l

/-- If `σ` acts on the characters by inversion, it acts on the cocharacters by `-1`. -/
theorem cocharacterAut_eq_neg_of_smul_eq_inv {σ : L ≃ₐ[k] L}
    (hinv : ∀ χ : CharacterGroup k L H, σ • χ = χ⁻¹) : cocharacterAut H σ = AddEquiv.neg _ := by
  refine AddEquiv.ext fun l ↦ LinearMap.ext fun x ↦ ?_
  have h : σ⁻¹ • x.toMul = x.toMul⁻¹ := by rw [inv_smul_eq_iff, hinv, inv_inv]
  rw [← ofMul_toMul x, cocharacterAut_apply_ofMul, h, ofMul_inv, map_neg,
    AddEquiv.neg_apply, LinearMap.neg_apply]

/-- If `σ` acts on the cocharacters by `-1`, it fixes only the trivial cocharacter. -/
theorem eq_zero_of_cocharacterAut_eq_neg {σ : L ≃ₐ[k] L}
    (hneg : cocharacterAut H σ = AddEquiv.neg _) {l : CocharacterGroup k L H}
    (hl : cocharacterAut H σ l = l) : l = 0 := by
  rw [hneg, AddEquiv.neg_apply] at hl
  exact LinearMap.ext fun x ↦ neg_eq_self.mp (DFunLike.congr_fun hl x)

/-- The map on cocharacters induced by a morphism of coordinate rings commutes with `σ`. -/
@[simp]
theorem cocharacterMap_cocharacterAut {H' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    (φ : H →ₐc[k] H') (σ : L ≃ₐ[k] L) (l : CocharacterGroup k L H') :
    cocharacterMap L φ (cocharacterAut H' σ l) = cocharacterAut H σ (cocharacterMap L φ l) := by
  rw [cocharacterMap_def, cocharacterAut, cocharacterAut,
    MulEquiv.dualMap_intDualAddEquiv (semiconj_characterMap φ σ)]

variable (L) in
/-- The map on cocharacters over `L` induced by a morphism `φ : H →ₐc[k] H'` of coordinate rings, as
an intertwining map for the action of all automorphisms of `L` over `k`. -/
noncomputable def cocharacterIntertwiningMap {H' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    (φ : H →ₐc[k] H') :
    (cocharacterRepresentation k L H').IntertwiningMap (cocharacterRepresentation k L H) :=
  (cocharacterMap L φ).intertwiningMap_of_isIntertwiningMap _ _ fun σ l ↦ by
    rw [← cocharacterAut_apply, cocharacterMap_cocharacterAut, cocharacterAut_apply]

@[simp]
theorem _root_.BialgHom.cocharacterIntertwiningMap_apply {H' : Type*} [CommSemiring H']
    [HopfAlgebra k H'] (φ : H →ₐc[k] H') (l : CocharacterGroup k L H') :
    cocharacterIntertwiningMap L φ l = cocharacterMap L φ l :=
  (rfl)

variable (k L H) in
/-- The identity of the coordinate ring induces the identity on cocharacters. -/
@[simp]
theorem cocharacterIntertwiningMap_id :
    cocharacterIntertwiningMap L (BialgHom.id k H) = .id (cocharacterRepresentation k L H) :=
  DFunLike.ext _ _ fun l ↦ by
    rw [BialgHom.cocharacterIntertwiningMap_apply, cocharacterMap_id, LinearMap.id_apply,
      IntertwiningMap.id_apply]

/-- The map on cocharacters induced by a composite of morphisms of coordinate rings is the composite
of the induced maps, in the opposite order. -/
@[simp]
theorem _root_.BialgHom.cocharacterIntertwiningMap_comp {H' H'' : Type*} [CommSemiring H']
    [HopfAlgebra k H'] [CommSemiring H''] [HopfAlgebra k H''] (ψ : H' →ₐc[k] H'')
    (φ : H →ₐc[k] H') :
    cocharacterIntertwiningMap L (ψ.comp φ) =
      (cocharacterIntertwiningMap L φ).comp (cocharacterIntertwiningMap L ψ) :=
  DFunLike.ext _ _ fun l ↦ by
    rw [BialgHom.cocharacterIntertwiningMap_apply, cocharacterMap_comp, LinearMap.comp_apply,
      IntertwiningMap.comp_apply, BialgHom.cocharacterIntertwiningMap_apply,
      BialgHom.cocharacterIntertwiningMap_apply]

/-- The map on the coinvariants of `σ` on cocharacters induced by a morphism `φ : H →ₐc[k] H'` of
coordinate rings, that is, by a morphism of affine groups from `Spec H'` to `Spec H`. -/
noncomputable def cocharacterCoinvariantsMap {H' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    (φ : H →ₐc[k] H') (σ : L ≃ₐ[k] L) :
    (cocharacterAut H' σ).zpowersRepresentation.Coinvariants →+
      (cocharacterAut H σ).zpowersRepresentation.Coinvariants :=
  (Coinvariants.map _ _ ((cocharacterMap L φ).toAddMonoidHom.zpowersIntertwiningMap fun l ↦ by
    rw [LinearMap.toAddMonoidHom_coe, cocharacterMap_cocharacterAut])).toAddMonoidHom

/-- The induced map sends the class of a cocharacter `λ` to the class of its image. -/
@[simp]
theorem cocharacterCoinvariantsMap_mk {H' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    (φ : H →ₐc[k] H') (σ : L ≃ₐ[k] L) (l : CocharacterGroup k L H') :
    cocharacterCoinvariantsMap φ σ (Coinvariants.mk (cocharacterAut H' σ).zpowersRepresentation l) =
      Coinvariants.mk (cocharacterAut H σ).zpowersRepresentation (cocharacterMap L φ l) := by
  rw [cocharacterCoinvariantsMap, LinearMap.toAddMonoidHom_coe, Coinvariants.map_mk,
    AddMonoidHom.coe_zpowersIntertwiningMap, LinearMap.toAddMonoidHom_coe]

variable (H) in
/-- The identity of the coordinate ring induces the identity on coinvariants. -/
@[simp]
theorem cocharacterCoinvariantsMap_id (σ : L ≃ₐ[k] L) :
    cocharacterCoinvariantsMap (BialgHom.id k H) σ = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun x ↦ by
    obtain ⟨l, rfl⟩ := Coinvariants.mk_surjective _ x
    rw [cocharacterCoinvariantsMap_mk, cocharacterMap_id, LinearMap.id_apply, AddMonoidHom.id_apply]

/-- The map on coinvariants induced by a composite of morphisms of coordinate rings is the composite
of the induced maps, in the opposite order. -/
@[simp]
theorem cocharacterCoinvariantsMap_comp {H' H'' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    [CommSemiring H''] [HopfAlgebra k H''] (ψ : H' →ₐc[k] H'') (φ : H →ₐc[k] H') (σ : L ≃ₐ[k] L) :
    cocharacterCoinvariantsMap (ψ.comp φ) σ =
      (cocharacterCoinvariantsMap φ σ).comp (cocharacterCoinvariantsMap ψ σ) :=
  AddMonoidHom.ext fun x ↦ by
    obtain ⟨l, rfl⟩ := Coinvariants.mk_surjective _ x
    rw [AddMonoidHom.comp_apply, cocharacterCoinvariantsMap_mk, cocharacterCoinvariantsMap_mk,
      cocharacterCoinvariantsMap_mk, cocharacterMap_comp, LinearMap.comp_apply]

/-- The average of a cocharacter `λ` over `L` under the powers of an automorphism `σ` of `L` over
`k`: the rational cocharacter `(λ + σ λ + ⋯ + σⁿ⁻¹ λ) / n`, for any `n ≠ 0` with `σⁿ λ = λ`
(`TauCeti.MultiplicativeType.cocharacterAverage_eq`). It is `0` when there is no such `n`. -/
noncomputable def cocharacterAverage (σ : L ≃ₐ[k] L) (l : CocharacterGroup k L H) :
    RationalCocharacterGroup k L H :=
  (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ).intDualAverage l

/-- If `σⁿ` fixes `λ` and `n ≠ 0`, the average of `λ` is the sum of the `σⁱ λ` for `i < n`, divided
by `n`. -/
theorem cocharacterAverage_eq {σ : L ≃ₐ[k] L} {n : ℕ} (hn : n ≠ 0) {l : CocharacterGroup k L H}
    (hl : IsPeriodicPt (cocharacterAut H σ) n l) :
    cocharacterAverage σ l =
      (∑ i ∈ Finset.range n, (cocharacterAut H σ)^[i] l) ⊗ₜ (n : ℚ)⁻¹ := by
  rw [cocharacterAut] at hl ⊢
  rw [cocharacterAverage, MulEquiv.intDualAverage_eq _ hn hl]

/-- At a positive period of a cocharacter, vanishing of its rational average is equivalent to
vanishing of its integral orbit sum, with repetitions if the period is nonminimal. -/
theorem cocharacterAverage_eq_zero_iff_sum_eq_zero {σ : L ≃ₐ[k] L} {n : ℕ} (hn : n ≠ 0)
    {l : CocharacterGroup k L H} (hl : IsPeriodicPt (cocharacterAut H σ) n l) :
    cocharacterAverage σ l = 0 ↔
      ∑ i ∈ Finset.range n, (cocharacterAut H σ)^[i] l = 0 := by
  rw [cocharacterAut] at hl ⊢
  rw [cocharacterAverage, MulEquiv.intDualAverage_eq_zero_iff_sum_eq_zero _ hn hl]

/-- The average of a cocharacter `λ` is `0` if `λ` is not periodic under `σ`. -/
theorem cocharacterAverage_of_notMem_periodicPts {σ : L ≃ₐ[k] L} {l : CocharacterGroup k L H}
    (hl : l ∉ periodicPts (cocharacterAut H σ)) : cocharacterAverage σ l = 0 := by
  rw [cocharacterAut] at hl
  rw [cocharacterAverage, MulEquiv.intDualAverage_of_notMem_periodicPts _ hl]

/-- If `σ` acts on the characters by inversion, the average of every cocharacter is `0`. -/
theorem cocharacterAverage_eq_zero_of_smul_eq_inv {σ : L ≃ₐ[k] L}
    (hinv : ∀ χ : CharacterGroup k L H, σ • χ = χ⁻¹) (l : CocharacterGroup k L H) :
    cocharacterAverage σ l = 0 := by
  have h := cocharacterAut_eq_neg_of_smul_eq_inv hinv
  rw [cocharacterAverage_eq two_ne_zero (by
    rw [IsPeriodicPt, IsFixedPt, iterate_succ_apply, iterate_one, h]
    simp), Finset.sum_range_succ, Finset.sum_range_one, h]
  simp

/-- The averages of `λ` and `m + λ - σ m` agree if `m` is periodic under `σ`. -/
theorem cocharacterAverage_add_sub {σ : L ≃ₐ[k] L} {m : CocharacterGroup k L H}
    (hm : m ∈ periodicPts (cocharacterAut H σ)) (l : CocharacterGroup k L H) :
    cocharacterAverage σ (m + l - cocharacterAut H σ m) = cocharacterAverage σ l := by
  rw [cocharacterAut] at hm ⊢
  rw [cocharacterAverage, MulEquiv.intDualAverage_add_sub _ hm, cocharacterAverage]

/-- The average is additive on the cocharacters which are periodic under `σ`. -/
theorem cocharacterAverage_add {σ : L ≃ₐ[k] L} {l m : CocharacterGroup k L H}
    (hl : l ∈ periodicPts (cocharacterAut H σ)) (hm : m ∈ periodicPts (cocharacterAut H σ)) :
    cocharacterAverage σ (l + m) = cocharacterAverage σ l + cocharacterAverage σ m := by
  rw [cocharacterAut] at hl hm
  rw [cocharacterAverage, MulEquiv.intDualAverage_add _ hl hm, cocharacterAverage,
    cocharacterAverage]

/-- **Naturality of the average.** If `λ` is periodic under `σ`, the map on cocharacters induced by
a morphism of coordinate rings carries the average of `λ` to the average of the image of `λ`. -/
theorem rTensor_cocharacterMap_cocharacterAverage {H' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    (φ : H →ₐc[k] H') {σ : L ≃ₐ[k] L} {l : CocharacterGroup k L H'}
    (hl : l ∈ periodicPts (cocharacterAut H' σ)) :
    (cocharacterMap L φ).rTensor ℚ (cocharacterAverage σ l) =
      cocharacterAverage σ (cocharacterMap L φ l) := by
  rw [cocharacterAut] at hl
  rw [cocharacterMap_def, cocharacterAverage, cocharacterAverage,
    MulEquiv.rTensor_dualMap_intDualAverage (semiconj_characterMap φ σ) hl]

/-- The average of a cocharacter over the powers of `σ` is invariant under `σ`. -/
@[simp]
theorem rationalCocharacterRepresentation_cocharacterAverage (σ : L ≃ₐ[k] L)
    (l : CocharacterGroup k L H) :
    rationalCocharacterRepresentation k L H σ (cocharacterAverage σ l) =
      cocharacterAverage σ l := by
  rw [rationalCocharacterRepresentation_eq_rTensor, cocharacterAut, cocharacterAverage,
    MulEquiv.rTensor_intDualAddEquiv_intDualAverage]

/-- The average of a cocharacter over the powers of `σ` has the same pairing with `σ χ` as with
`χ`. -/
@[simp]
theorem dualTensorHom_cocharacterAverage_smul (σ : L ≃ₐ[k] L) (l : CocharacterGroup k L H)
    (χ : CharacterGroup k L H) :
    dualTensorHom ℤ _ ℚ (cocharacterAverage σ l) (.ofMul (σ • χ)) =
      dualTensorHom ℤ _ ℚ (cocharacterAverage σ l) (.ofMul χ) := by
  conv_lhs => rw [← rationalCocharacterRepresentation_cocharacterAverage,
    dualTensorHom_rationalCocharacterRepresentation_apply, inv_smul_smul]

/-- If `σⁿ` fixes `λ` and `n ≠ 0`, the pairing of the average of `λ` with a character `χ`
is the average of the values of `λ` at the `σʲ χ` for `j < n`. -/
theorem dualTensorHom_cocharacterAverage_apply {σ : L ≃ₐ[k] L} {n : ℕ} (hn : n ≠ 0)
    {l : CocharacterGroup k L H} (hl : IsPeriodicPt (cocharacterAut H σ) n l)
    (χ : CharacterGroup k L H) :
    dualTensorHom ℤ _ ℚ (cocharacterAverage σ l) (.ofMul χ) =
      (∑ j ∈ Finset.range n, l (.ofMul (σ ^ j • χ)) : ℤ) / n := by
  have hl' := hl
  rw [cocharacterAut] at hl'
  -- as the average is invariant, `χ` can be replaced by `σ⁻¹ χ`
  rw [← rationalCocharacterRepresentation_cocharacterAverage,
    dualTensorHom_rationalCocharacterRepresentation_apply,
    cocharacterAverage, MulEquiv.dualTensorHom_intDualAverage_apply _ hn hl',
    ← Finset.sum_range_reflect]
  -- reversing the sum over a period turns `σ⁻¹` into `σ`
  refine congrArg (fun m : ℤ ↦ (m : ℚ) / n) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hj' : j < n := Finset.mem_range.mp hj
  have hσ : σ⁻¹ ^ (n - 1 - j) * σ⁻¹ = σ⁻¹ ^ n * σ ^ j := by
    rw [← pow_succ, show n - 1 - j + 1 = n - j by lia, inv_pow_sub σ hj'.le, inv_pow]
  conv_rhs => rw [← hl.eq]
  rw [← MulEquiv.iterate_intDualAddEquiv_apply_ofMul, ← cocharacterAut,
    iterate_cocharacterAut_apply_ofMul, iterate_cocharacterAut_apply_ofMul, smul_smul, smul_smul,
    hσ]

section Periodic

variable {k L H : Type*} [CommRing k] [CommRing L] [IsDomain L] [Algebra k L] [CommRing H]
  [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)] [Group.FG (CharacterGroup k L H)]

variable (H) in
/-- If the group of characters over `L` is finitely generated, every automorphism of `L` over `k`
has a power, with nonzero exponent, which acts trivially on it. -/
theorem exists_isPeriodicPt_groupLike (σ : L ≃ₐ[k] L) :
    ∃ n ≠ 0, ∀ χ : CharacterGroup k L H,
      IsPeriodicPt (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ) n χ := by
  obtain ⟨n, hn, h⟩ := MulDistribMulAction.exists_forall_pow_smul_eq
    (X := CharacterGroup k L H) ScalarAut.finite_orbit_groupLike σ
  exact ⟨n, hn, fun χ ↦ MulDistribMulAction.isPeriodicPt_toMulEquiv_iff.mpr (h χ)⟩

/-- If the group of characters over `L` is finitely generated, every cocharacter over `L` is
periodic under every automorphism of `L` over `k`. -/
theorem mem_periodicPts_cocharacterAut (σ : L ≃ₐ[k] L)
    (l : CocharacterGroup k L H) : l ∈ periodicPts (cocharacterAut H σ) :=
  have ⟨n, hn, h⟩ := exists_isPeriodicPt_groupLike H σ
  ⟨n, Nat.pos_of_ne_zero hn, isPeriodicPt_cocharacterAut h l⟩

/-- A cocharacter has zero average exactly when its class in the integral
coinvariants of `σ` is torsion. -/
theorem cocharacterAverage_eq_zero_iff_isOfFinAddOrder (σ : L ≃ₐ[k] L)
    (l : CocharacterGroup k L H) :
    cocharacterAverage σ l = 0 ↔
      IsOfFinAddOrder (Coinvariants.mk (cocharacterAut H σ).zpowersRepresentation l) := by
  have hp := mem_periodicPts_cocharacterAut (H := H) σ
  rw [cocharacterAut] at hp ⊢
  rw [cocharacterAverage, MulEquiv.intDualAverage_eq_zero_iff_isOfFinAddOrder _ hp]

end Periodic

end MultiplicativeType

end TauCeti
