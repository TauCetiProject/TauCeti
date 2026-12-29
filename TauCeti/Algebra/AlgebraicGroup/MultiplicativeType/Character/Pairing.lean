/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Space
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.Algebra.Coalgebra.Comodule.Weight.BaseChange
import TauCeti.Algebra.Group.TypeTags.IntDual

/-!
# The cocharacter of a morphism from the multiplicative group

Let `T = Spec H` be an affine group over a commutative ring `k`, let `L` be a `k`-algebra and let
`X` be the group of characters of `T` over `L`. There are two descriptions of a cocharacter of `T`:
a morphism of groups `𝔾ₘ → T` over an `L`-algebra `K` with connected spectrum, for instance over a
domain, that is, a morphism of bialgebras `l : K ⊗[k] H → K[T, T⁻¹]`, and an element of `Hom(X, ℤ)`.
This file defines the map from the first to the second. It sends `l` to the homomorphism `χ ↦ n`
with `l χ = Tⁿ`, where `χ` is extended to a character over `K`.

If `T` splits over `L`, that is, if the characters over `L` span `L ⊗[k] H`, the map is injective,
so `l` is determined by its pairings with the characters over `L`. If also `L` has no zero divisors
and `L ⊗[k] H` is torsion-free, for instance if `L` is a field, the map is bijective.

The pairings are the weights of `l`: for a representation `V` of `T`, a vector of `L ⊗[k] V` of
weight `χ` gives a vector of `K ⊗[k] V` whose weight for `l` is the pairing of `l` with `χ`.

## Main definitions

* `TauCeti.MultiplicativeType.cocharacterOfBialgHom`: the element of `Hom(X, ℤ)` attached to `l`.

## Main results

* `TauCeti.MultiplicativeType.apply_groupLikeScalarTowerHom`,
  `TauCeti.MultiplicativeType.cocharacterOfBialgHom_apply_eq_iff`: the defining property.
* `TauCeti.MultiplicativeType.splitPointsMulEquiv_pointsHom_apply`: a character `χ` takes the value
  `u ^ n` at the point `l(u)`, where `n` is the pairing of `χ` with the cocharacter `l` over `k`.
* `TauCeti.MultiplicativeType.rTensor_mem_cocharacterWeightSpace`: the weights of a cocharacter over
  `K` on the weight spaces over `L`.
* `TauCeti.MultiplicativeType.cocharacterOfBialgHom_comp_map`: naturality in `T`.
* `TauCeti.MultiplicativeType.cocharacterOfBialgHom_powCocharacter`,
  `TauCeti.MultiplicativeType.cocharacterOfBialgHom_oppositeCocharacter`: powers and the opposite.
* `TauCeti.MultiplicativeType.cocharacterOfBialgHom_injective`,
  `TauCeti.MultiplicativeType.cocharacterOfBialgHom_surjective`: injectivity and surjectivity for
  groups which split over `L`.
-/

public section

open LaurentPolynomial TauCeti.Cocharacter WithConv
open scoped TensorProduct

namespace TauCeti.MultiplicativeType

variable {k : Type*} (L : Type*) {K H : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
  [CommRing K] [ConnectedSpace (PrimeSpectrum K)] [Algebra k K] [Algebra L K] [IsScalarTower k L K]
  [CommSemiring H] [HopfAlgebra k H]

/-- The homomorphism `X → ℤ` attached to a morphism `𝔾ₘ → Spec H` over `K`, given by the morphism
of bialgebras `l : K ⊗[k] H → K[T, T⁻¹]`. Here `X` is the group of characters of `Spec H` over `L`,
and the value at `χ` is the exponent `n` with `l χ = Tⁿ`; see
`TauCeti.MultiplicativeType.apply_groupLikeScalarTowerHom`. -/
noncomputable def cocharacterOfBialgHom (l : K ⊗[k] H →ₐc[K] K[T;T⁻¹]) : CocharacterGroup k L H :=
  (MonoidHom.intDualMulEquiv <| (MonoidAlgebra.groupLikeEquiv K).toMonoidHom.comp <|
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ).toBialgHom.comp l).mapGroupLike.comp
      groupLikeScalarTowerHom).toAdd

variable {L}

/-- The pairing of `χ` with the cocharacter attached to `l` is the exponent `n` with `l χ = Tⁿ`. -/
theorem cocharacterOfBialgHom_apply_eq_iff {l : K ⊗[k] H →ₐc[K] K[T;T⁻¹]} {χ : CharacterGroup k L H}
    {n : ℤ} :
    cocharacterOfBialgHom L l (.ofMul χ) = n ↔ l (groupLikeScalarTowerHom χ).val = T n := by
  rw [cocharacterOfBialgHom, MonoidHom.toAdd_intDualMulEquiv_apply_ofMul,
    ← Multiplicative.ofAdd.injective.eq_iff, ofAdd_toAdd, MonoidHom.comp_apply,
    MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    MonoidAlgebra.groupLikeEquiv_apply_eq_iff, BialgHom.val_mapGroupLike, BialgHom.comp_apply,
    ← AddMonoidAlgebra.toMultiplicativeBialgEquiv_single (R := K)]
  -- `T n` is by definition the monomial `single n 1`
  exact (AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ).injective.eq_iff

variable (L) in
/-- The morphism `l` sends a character `χ` over `L` to `Tⁿ`, where `n` is the pairing of `χ` with
the cocharacter attached to `l`. -/
theorem apply_groupLikeScalarTowerHom (l : K ⊗[k] H →ₐc[K] K[T;T⁻¹]) (χ : CharacterGroup k L H) :
    l (groupLikeScalarTowerHom χ).val = T (cocharacterOfBialgHom L l (.ofMul χ)) :=
  cocharacterOfBialgHom_apply_eq_iff.1 rfl

/-- For a morphism `l` over `L` itself, the character `χ` is sent to `Tⁿ`, where `n` is the pairing
of `χ` with the cocharacter attached to `l`. -/
theorem apply_characterGroup_val {L : Type*} [CommRing L] [ConnectedSpace (PrimeSpectrum L)]
    [Algebra k L] (l : L ⊗[k] H →ₐc[L] L[T;T⁻¹]) (χ : CharacterGroup k L H) :
    l χ.val = T (cocharacterOfBialgHom L l (.ofMul χ)) := by
  rw [← apply_groupLikeScalarTowerHom, groupLikeScalarTowerHom_self]

/-- **The values of a cocharacter.** Let `L` be a domain such that `L ⊗[k] H` is torsion-free over
`L`, and suppose that `Spec H` splits over `L`. For a cocharacter `l` of `Spec H` over `k`, the
character `χ` over `L` takes the value `u ^ n` at the point `l(u)`, where `n` is the pairing of `χ`
with `l`. -/
theorem splitPointsMulEquiv_pointsHom_apply {L : Type*} [CommRing L] [IsDomain L] [Algebra k L]
    [Module.IsTorsionFree L (L ⊗[k] H)] {A : Type*} [CommSemiring A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] (hsplit : SplitsOver k L H) (l : H →ₐc[k] k[T;T⁻¹]) (u : Aˣ)
    (χ : CharacterGroup k L H) :
    splitPointsMulEquiv A hsplit (pointsHom A l u) χ =
      u ^ cocharacterOfBialgHom L (l.baseChangeCocharacter L) (.ofMul χ) := by
  refine Units.ext ?_
  rw [val_splitPointsMulEquiv_apply, ← AlgHom.baseChangePointsMulEquiv_apply_ofConv,
    baseChangePointsMulEquiv_pointsHom, pointsHom_apply, BialgHom.mapDomain_apply, ofConv_toConv,
    AlgHom.comp_apply, BialgHom.coe_toAlgHom, apply_characterGroup_val, laurentEval_T]

/-- The cocharacter attached to the `n`-th power of `l` is `n` times that of `l`. -/
@[simp]
theorem cocharacterOfBialgHom_powCocharacter (l : K ⊗[k] H →ₐc[K] K[T;T⁻¹]) (n : ℤ) :
    cocharacterOfBialgHom L (l.powCocharacter n) = n • cocharacterOfBialgHom L l := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
  rw [cocharacterOfBialgHom_apply_eq_iff, BialgHom.powCocharacter_apply,
    apply_groupLikeScalarTowerHom, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  -- `T n` is by definition the monomial `single n 1`
  exact AddMonoidAlgebra.mapDomain_single

/-- The cocharacter attached to the opposite of `l` is the negative of that of `l`. -/
@[simp]
theorem cocharacterOfBialgHom_oppositeCocharacter (l : K ⊗[k] H →ₐc[K] K[T;T⁻¹]) :
    cocharacterOfBialgHom L l.oppositeCocharacter = -cocharacterOfBialgHom L l := by
  rw [← BialgHom.powCocharacter_neg_one, cocharacterOfBialgHom_powCocharacter, neg_one_smul]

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
  have hx' := Comodule.rTensor_mem_groupLikeWeightSpace (IsScalarTower.toAlgHom k L K)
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
  let F : L ⊗[k] H →ₐ[L] K ⊗[k] H :=
    Algebra.TensorProduct.map (Algebra.ofId L K) (AlgHom.id k H)
  have hF (χ : CharacterGroup k L H) : F χ.val = (groupLikeScalarTowerHom χ).val := by
    rw [val_groupLikeScalarTowerHom]
    -- `Algebra.ofId L K` and `IsScalarTower.toAlgHom k L K` are both `algebraMap L K`
    rfl
  have hext : ((l : K ⊗[k] H →ₐ[K] K[T;T⁻¹]).restrictScalars L).comp F =
      ((l' : K ⊗[k] H →ₐ[K] K[T;T⁻¹]).restrictScalars L).comp F :=
    AlgHom.ext_of_span_groupLike hsplit fun χ ↦ by
      simp only [AlgHom.comp_apply, hF, AlgHom.restrictScalars_apply, BialgHom.coe_toAlgHom,
        apply_groupLikeScalarTowerHom, h]
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_))
  simpa [F] using DFunLike.congr_fun hext (1 ⊗ₜ x)

/-- If `L` has no zero divisors, `L ⊗[k] H` is torsion-free and `Spec H` splits over `L`, every
homomorphism from the characters over `L` to `ℤ` comes from a morphism `𝔾ₘ → Spec H` over `K`. -/
theorem cocharacterOfBialgHom_surjective {L : Type*} [CommRing L] [NoZeroDivisors L] [Algebra k L]
    [Algebra L K] [IsScalarTower k L K] [Module.IsTorsionFree L (L ⊗[k] H)]
    (hsplit : SplitsOver k L H) :
    Function.Surjective (cocharacterOfBialgHom (k := k) (K := K) (H := H) L) := fun c ↦ by
  -- Over `L`, identify `L ⊗[k] H` with the group algebra of the characters and apply `c`.
  let l₀ : L ⊗[k] H →ₐc[L] L[T;T⁻¹] :=
    ((BialgHom.id L (MonoidAlgebra L (CharacterGroup k L H))).cocharacter
      (MonoidHom.intDualMulEquiv.symm (.ofAdd c))).comp
        (GroupLike.evaluationBialgEquiv L (L ⊗[k] H) hsplit).symm.toBialgHom
  let e := Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L H K
  refine ⟨(l₀.baseChangeCocharacter K).comp e.symm.toBialgHom, LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
  have he : e.symm (groupLikeScalarTowerHom χ).val = 1 ⊗ₜ χ.val := by
    rw [val_groupLikeScalarTowerHom, ← TensorProduct.baseChangeTowerBialgEquiv_one_tmul k L H K]
    exact e.symm_apply_apply _
  have hl₀ : l₀ χ.val = T (c (.ofMul χ)) := by
    simp only [l₀, BialgHom.comp_apply, BialgEquiv.toBialgHom_eq_ofClass, BialgHom.coe_ofClass,
      GroupLike.evaluationBialgEquiv_symm_val, BialgHom.cocharacter_id_single,
      MonoidHom.intDualMulEquiv_symm_apply_apply, toAdd_ofAdd]
    -- `T n` is by definition `AddMonoidAlgebra.single n 1`
    rfl
  rw [cocharacterOfBialgHom_apply_eq_iff]
  simp only [BialgHom.comp_apply, BialgEquiv.toBialgHom_eq_ofClass, BialgHom.coe_ofClass, he,
    BialgHom.baseChangeCocharacter_tmul, hl₀]
  simp

end TauCeti.MultiplicativeType
