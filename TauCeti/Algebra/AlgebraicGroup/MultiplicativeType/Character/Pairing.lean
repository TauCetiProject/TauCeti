/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Space
import TauCeti.Algebra.Coalgebra.Comodule.Weight.BaseChange

/-!
# The cocharacter of a morphism from the multiplicative group

Let `T = Spec H` be an affine group over a commutative ring `k`, let `L` be a `k`-algebra and let
`X` be the group of characters of `T` over `L`. There are two descriptions of a cocharacter of `T`:
a morphism of groups `𝔾ₘ → T` over an `L`-algebra `K` which is a domain, that is, a morphism of
bialgebras `l : K ⊗[k] H → K[T, T⁻¹]`, and an element of `Hom(X, ℤ)`. This file defines the map from
the first to the second. It sends `l` to the homomorphism `χ ↦ n` with `l χ = Tⁿ`, where `χ` is
extended to a character over `K`.

If `T` splits over `L`, that is, if the characters over `L` span `L ⊗[k] H`, the map is injective,
so `l` is determined by its pairings with the characters over `L`.

The pairings are the weights of `l`: for a representation `V` of `T`, a vector of `L ⊗[k] V` of
weight `χ` gives a vector of `K ⊗[k] V` whose weight for `l` is the pairing of `l` with `χ`.

## Main definitions

* `TauCeti.MultiplicativeType.cocharacterOfBialgHom`: the element of `Hom(X, ℤ)` attached to `l`.

## Main results

* `TauCeti.MultiplicativeType.apply_groupLikeScalarTowerHom`,
  `TauCeti.MultiplicativeType.cocharacterOfBialgHom_apply_eq_iff`: the defining property.
* `TauCeti.MultiplicativeType.rTensor_mem_cocharacterWeightSpace`: the weights of a cocharacter over
  `K` on the weight spaces over `L`.
* `TauCeti.MultiplicativeType.cocharacterOfBialgHom_comp_map`: naturality in `T`.
* `TauCeti.MultiplicativeType.cocharacterOfBialgHom_injective`: injectivity for groups which split
  over `L`.
-/

public section

open LaurentPolynomial
open scoped TensorProduct

namespace TauCeti.MultiplicativeType

variable {k : Type*} (L : Type*) {K H : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
  [CommRing K] [IsDomain K] [Algebra k K] [Algebra L K] [IsScalarTower k L K] [CommSemiring H]
  [HopfAlgebra k H]

/-- The homomorphism `X → ℤ` attached to a morphism `𝔾ₘ → Spec H` over `K`, given by the morphism
of bialgebras `l : K ⊗[k] H → K[T, T⁻¹]`. Here `X` is the group of characters of `Spec H` over `L`,
and the value at `χ` is the exponent `n` with `l χ = Tⁿ`; see
`TauCeti.MultiplicativeType.apply_groupLikeScalarTowerHom`. -/
noncomputable def cocharacterOfBialgHom (l : K ⊗[k] H →ₐc[K] K[T;T⁻¹]) : CocharacterGroup k L H :=
  AddMonoidHom.toIntLinearMap <| AddMonoidHom.mk'
    (fun χ ↦ (MultiplicativeGroup.exists_eq_groupLikeT_zpow
      (l.mapGroupLike (groupLikeScalarTowerHom χ.toMul))).choose) fun χ ψ ↦ by
    have h (φ : GroupLike K K[T;T⁻¹]) :=
      (MultiplicativeGroup.exists_eq_groupLikeT_zpow φ).choose_spec
    refine MultiplicativeGroup.groupLikeT_zpow_injective K ?_
    simp only [zpow_add, ← h, toMul_add, map_mul]

/-- The morphism `l` sends a character `χ` over `L` to `Tⁿ`, where `n` is the pairing of `χ` with
the cocharacter attached to `l`. -/
theorem apply_groupLikeScalarTowerHom (l : K ⊗[k] H →ₐc[K] K[T;T⁻¹]) (χ : CharacterGroup k L H) :
    l (groupLikeScalarTowerHom χ).val = T (cocharacterOfBialgHom L l (.ofMul χ)) := by
  have := congrArg GroupLike.val (MultiplicativeGroup.exists_eq_groupLikeT_zpow
    (l.mapGroupLike (groupLikeScalarTowerHom χ))).choose_spec
  rwa [MultiplicativeGroup.groupLikeT_zpow_val, BialgHom.val_mapGroupLike] at this

variable {L}

/-- The pairing of `χ` with the cocharacter attached to `l` is the exponent `n` with `l χ = Tⁿ`. -/
theorem cocharacterOfBialgHom_apply_eq_iff {l : K ⊗[k] H →ₐc[K] K[T;T⁻¹]} {χ : CharacterGroup k L H}
    {n : ℤ} :
    cocharacterOfBialgHom L l (.ofMul χ) = n ↔ l (groupLikeScalarTowerHom χ).val = T n := by
  rw [apply_groupLikeScalarTowerHom, ← MultiplicativeGroup.groupLikeT_zpow_val,
    ← MultiplicativeGroup.groupLikeT_zpow_val, GroupLike.val_injective.eq_iff,
    (MultiplicativeGroup.groupLikeT_zpow_injective K).eq_iff]

section Weight

variable {V : Type*} [AddCommMonoid V] [Module k V] [Comodule k H V]

attribute [local instance] Comodule.baseChange

/-- The image in `K ⊗[k] V` of a vector of `L ⊗[k] V` of weight `χ`, for a character `χ` over `L`,
is a weight vector for each cocharacter `l` over `K`. Its weight is the pairing of `l` with `χ`. -/
theorem rTensor_mem_cocharacterWeightSpace {l : K ⊗[k] H →ₐc[K] K[T;T⁻¹]}
    {χ : CharacterGroup k L H} {x : L ⊗[k] V}
    (hx : x ∈ GroupLike.weightSpace (M := L ⊗[k] V) χ) :
    (IsScalarTower.toAlgHom k L K).toLinearMap.rTensor V x ∈
      l.cocharacterWeightSpace (K ⊗[k] V) (cocharacterOfBialgHom L l (.ofMul χ)) := by
  have hx' := Comodule.rTensor_mem_groupLikeWeightSpace (K := K)
    (ψ := groupLikeScalarTowerHom χ)
    (by rw [val_groupLikeScalarTowerHom, AlgHom.rTensor_toLinearMap_apply]) hx
  rw [GroupLike.mem_weightSpace] at hx'
  rw [l.mem_cocharacterWeightSpace, hx', TensorProduct.map_tmul, ← apply_groupLikeScalarTowerHom,
    LinearMap.id_apply, CoalgHom.coe_toLinearMap, BialgHom.coe_toCoalgHom]

end Weight

/-- **Naturality.** For a morphism `φ : H → H'` of coordinate rings, the cocharacter attached to the
composite of `𝔾ₘ → Spec H'` with `Spec H' → Spec H` is the image of the cocharacter of the first. -/
@[simp]
theorem cocharacterOfBialgHom_comp_map {H' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    (l : K ⊗[k] H' →ₐc[K] K[T;T⁻¹]) (φ : H →ₐc[k] H') :
    cocharacterOfBialgHom L (l.comp (Bialgebra.TensorProduct.map (.id K K) φ)) =
      cocharacterMap L φ (cocharacterOfBialgHom L l) := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
  have hχ : characterMap L φ χ = (Bialgebra.TensorProduct.map (.id L L) φ).mapGroupLike χ :=
    GroupLike.val_injective <| by rw [val_characterMap_apply, BialgHom.val_mapGroupLike]
  rw [cocharacterMap_apply_ofMul, cocharacterOfBialgHom_apply_eq_iff,
    ← apply_groupLikeScalarTowerHom, BialgHom.comp_apply, ← BialgHom.val_mapGroupLike,
    ← BialgHom.groupLikeScalarTowerHom_mapGroupLike, hχ]

/-- If `Spec H` splits over `L`, a morphism `𝔾ₘ → Spec H` over `K` is determined by its pairings
with the characters over `L`. -/
theorem cocharacterOfBialgHom_injective (hsplit : SplitsOver k L H) :
    Function.Injective (cocharacterOfBialgHom (k := k) (K := K) (H := H) L) := fun l l' h ↦ by
  let F : L ⊗[k] H →ₗ[L] K ⊗[k] H :=
    (Algebra.TensorProduct.map (Algebra.ofId L K) (AlgHom.id k H)).toLinearMap
  have hF (χ : CharacterGroup k L H) : F χ.val = (groupLikeScalarTowerHom χ).val := by
    rw [val_groupLikeScalarTowerHom]
    -- `Algebra.ofId L K` and `IsScalarTower.toAlgHom k L K` are both `algebraMap L K`
    rfl
  have hext : (l : K ⊗[k] H →ₗ[K] K[T;T⁻¹]).restrictScalars L ∘ₗ F =
      (l' : K ⊗[k] H →ₗ[K] K[T;T⁻¹]).restrictScalars L ∘ₗ F := by
    refine LinearMap.ext_on hsplit ?_
    rintro _ ⟨χ, rfl⟩
    simp only [LinearMap.comp_apply, hF, LinearMap.restrictScalars_apply, BialgHom.coe_toLinearMap,
      apply_groupLikeScalarTowerHom, h]
  refine BialgHom.ext fun x ↦ ?_
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    have := LinearMap.congr_fun hext (1 ⊗ₜ x)
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
    congr 1
    simpa [F] using this

end TauCeti.MultiplicativeType
