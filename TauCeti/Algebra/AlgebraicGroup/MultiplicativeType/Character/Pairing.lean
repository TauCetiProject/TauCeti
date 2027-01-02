/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Space
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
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

* `TauCeti.MultiplicativeType.cocharacterOfBialgHomEquiv`: the bijection for groups which split over
  `L`, if `L` has no zero divisors and `L ⊗[k] H` is torsion-free.

## Main results

* `TauCeti.MultiplicativeType.apply_groupLikeScalarTowerHom`,
  `TauCeti.MultiplicativeType.cocharacterOfBialgHom_apply_eq_iff`: the defining property.
* `TauCeti.MultiplicativeType.rTensor_mem_cocharacterWeightSpace`: the weights of a cocharacter over
  `K` on the weight spaces over `L`.
* `TauCeti.MultiplicativeType.cocharacterOfBialgHom_comp_map`: naturality in `T`.
* `TauCeti.MultiplicativeType.cocharacterOfBialgHom_powCocharacter`,
  `TauCeti.MultiplicativeType.cocharacterOfBialgHom_oppositeCocharacter`,
  `TauCeti.MultiplicativeType.cocharacterOfBialgHom_convMul`: powers, the opposite and products.
* `TauCeti.MultiplicativeType.cocharacterOfBialgHom_cocharacter`: if `L` is a domain, `L ⊗[k] H` is
  torsion-free over `L` and the group splits over `L`, then `Spec (L ⊗[k] H)` is diagonalizable, and
  a homomorphism `X → ℤ` is attached to the cocharacter that it defines on this group.
* `TauCeti.MultiplicativeType.cocharacterOfBialgHom_injective`,
  `TauCeti.MultiplicativeType.cocharacterOfBialgHom_surjective`: injectivity and surjectivity for
  groups which split over `L`; surjectivity also needs that `L` has no zero divisors and that
  `L ⊗[k] H` is torsion-free.
-/

public section

open LaurentPolynomial WithConv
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

/-- The cocharacter attached to the trivial morphism is zero. -/
@[simp]
theorem cocharacterOfBialgHom_trivialCocharacter :
    cocharacterOfBialgHom L (trivialCocharacter K (K ⊗[k] H)) = 0 := by
  simpa using cocharacterOfBialgHom_powCocharacter (L := L) (trivialCocharacter K (K ⊗[k] H)) 0

/-- For a commutative group, the cocharacter attached to a convolution product is the sum of the
cocharacters attached to the factors. -/
@[simp]
theorem cocharacterOfBialgHom_convMul [Coalgebra.IsCocomm k H]
    (l l' : WithConv (K ⊗[k] H →ₐc[K] K[T;T⁻¹])) :
    cocharacterOfBialgHom L (l * l').ofConv =
      cocharacterOfBialgHom L l.ofConv + cocharacterOfBialgHom L l'.ofConv := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
  rw [cocharacterOfBialgHom_apply_eq_iff, LinearMap.add_apply, T_add,
    ← apply_groupLikeScalarTowerHom, ← apply_groupLikeScalarTowerHom]
  have h := (groupLikeScalarTowerHom χ).isGroupLikeElem_val.ofConv_convMul_apply
    (toConv l.ofConv.toLinearMap) (toConv l'.ofConv.toLinearMap)
  rw [← BialgHom.toLinearMap_convMul] at h
  simpa using h

variable (k L K H) in
/-- For a commutative group, the map from the morphisms `𝔾ₘ → Spec H` to `Hom(X, ℤ)` as a
homomorphism, from convolution to addition. -/
noncomputable def cocharacterOfBialgHomMonoidHom [Coalgebra.IsCocomm k H] :
    WithConv (K ⊗[k] H →ₐc[K] K[T;T⁻¹]) →* Multiplicative (CocharacterGroup k L H) where
  toFun l := .ofAdd (cocharacterOfBialgHom L l.ofConv)
  map_one' := congrArg Multiplicative.ofAdd cocharacterOfBialgHom_trivialCocharacter
  map_mul' l l' := congrArg Multiplicative.ofAdd (cocharacterOfBialgHom_convMul l l')

@[simp]
theorem cocharacterOfBialgHomMonoidHom_apply [Coalgebra.IsCocomm k H]
    (l : WithConv (K ⊗[k] H →ₐc[K] K[T;T⁻¹])) :
    cocharacterOfBialgHomMonoidHom k L K H l = .ofAdd (cocharacterOfBialgHom L l.ofConv) :=
  (rfl)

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
  rw [cocharacterMap_apply_ofMul, cocharacterOfBialgHom_apply_eq_iff,
    ← apply_groupLikeScalarTowerHom, BialgHom.comp_apply, ← BialgHom.val_mapGroupLike,
    ← BialgHom.groupLikeScalarTowerHom_mapGroupLike, characterMap_def]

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

/-- Let `L` be a domain such that `L ⊗[k] H` is torsion-free over `L` and `Spec H` splits over `L`,
so that `Spec (L ⊗[k] H)` is the diagonalizable group of the characters over `L`. A homomorphism `ψ`
from the characters over `L` to `ℤ` is attached to the cocharacter that `ψ` defines on this
group. -/
@[simp]
theorem cocharacterOfBialgHom_cocharacter {L : Type*} [CommRing L] [IsDomain L] [Algebra k L]
    [Module.IsTorsionFree L (L ⊗[k] H)] (hsplit : SplitsOver k L H)
    (ψ : CharacterGroup k L H →* Multiplicative ℤ) :
    cocharacterOfBialgHom L
        ((GroupLike.evaluationBialgEquiv L (L ⊗[k] H) hsplit).symm.toBialgHom.cocharacter ψ) =
      (MonoidHom.intDualMulEquiv ψ).toAdd := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
  rw [cocharacterOfBialgHom_apply_eq_iff, GroupLike.groupLikeScalarTowerHom_self,
    ← BialgHom.cocharacter_id_comp]
  simp only [BialgHom.comp_apply, BialgEquiv.toBialgHom_eq_ofClass, BialgHom.coe_ofClass,
    GroupLike.evaluationBialgEquiv_symm_val, BialgHom.cocharacter_id_single,
    MonoidHom.toAdd_intDualMulEquiv_apply_ofMul]
  -- `T n` is by definition `AddMonoidAlgebra.single n 1`
  rfl

/-- If `L` has no zero divisors, `L ⊗[k] H` is torsion-free and `Spec H` splits over `L`, every
homomorphism from the characters over `L` to `ℤ` comes from a morphism `𝔾ₘ → Spec H` over `K`. -/
theorem cocharacterOfBialgHom_surjective {L : Type*} [CommRing L] [NoZeroDivisors L] [Algebra k L]
    [Algebra L K] [IsScalarTower k L K] [Module.IsTorsionFree L (L ⊗[k] H)]
    (hsplit : SplitsOver k L H) :
    Function.Surjective (cocharacterOfBialgHom (k := k) (K := K) (H := H) L) := fun c ↦ by
  have : Nontrivial K := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have : Nontrivial L := (algebraMap L K).domain_nontrivial
  have : IsDomain L := {}
  -- Over `L`, identify `L ⊗[k] H` with the group algebra of the characters and apply `c`.
  let l₀ : L ⊗[k] H →ₐc[L] L[T;T⁻¹] :=
    (GroupLike.evaluationBialgEquiv L (L ⊗[k] H) hsplit).symm.toBialgHom.cocharacter
      (MonoidHom.intDualMulEquiv.symm (.ofAdd c))
  let e := Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L H K
  refine ⟨(l₀.baseChangeCocharacter K).comp e.symm.toBialgHom, LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
  have he : e.symm (groupLikeScalarTowerHom χ).val = 1 ⊗ₜ χ.val := by
    rw [val_groupLikeScalarTowerHom, ← TensorProduct.baseChangeTowerBialgEquiv_one_tmul k L H K]
    exact e.symm_apply_apply _
  have hl₀ : l₀ χ.val = T (c (.ofMul χ)) := by
    have h := apply_groupLikeScalarTowerHom L l₀ χ
    rwa [GroupLike.groupLikeScalarTowerHom_self, cocharacterOfBialgHom_cocharacter,
      MulEquiv.apply_symm_apply, toAdd_ofAdd] at h
  rw [cocharacterOfBialgHom_apply_eq_iff]
  simp only [BialgHom.comp_apply, BialgEquiv.toBialgHom_eq_ofClass, BialgHom.coe_ofClass, he,
    BialgHom.baseChangeCocharacter_tmul, hl₀]
  simp

section Equiv

variable {L : Type*} [CommRing L] [NoZeroDivisors L] [Algebra k L] [Algebra L K]
  [IsScalarTower k L K] [Module.IsTorsionFree L (L ⊗[k] H)]

variable (K) in
/-- **The two descriptions of the cocharacters of `Spec H` agree** if `L` has no zero divisors,
`L ⊗[k] H` is torsion-free and `Spec H` splits over `L`: the morphisms `𝔾ₘ → Spec H` over `K` are
the homomorphisms to `ℤ` from the group of characters over `L`. -/
noncomputable def cocharacterOfBialgHomEquiv (hsplit : SplitsOver k L H) :
    (K ⊗[k] H →ₐc[K] K[T;T⁻¹]) ≃ CocharacterGroup k L H :=
  Equiv.ofBijective (cocharacterOfBialgHom L)
    ⟨cocharacterOfBialgHom_injective hsplit, cocharacterOfBialgHom_surjective hsplit⟩

@[simp]
theorem cocharacterOfBialgHomEquiv_apply (hsplit : SplitsOver k L H)
    (l : K ⊗[k] H →ₐc[K] K[T;T⁻¹]) :
    cocharacterOfBialgHomEquiv K hsplit l = cocharacterOfBialgHom L l :=
  (rfl)

/-- The cocharacter attached to the morphism that corresponds to `c` is `c`. -/
@[simp]
theorem cocharacterOfBialgHom_cocharacterOfBialgHomEquiv_symm (hsplit : SplitsOver k L H)
    (c : CocharacterGroup k L H) :
    cocharacterOfBialgHom L ((cocharacterOfBialgHomEquiv K hsplit).symm c) = c :=
  (cocharacterOfBialgHomEquiv K hsplit).apply_symm_apply c

/-- The morphism that corresponds to the cocharacter attached to `l` is `l`. -/
@[simp]
theorem cocharacterOfBialgHomEquiv_symm_cocharacterOfBialgHom (hsplit : SplitsOver k L H)
    (l : K ⊗[k] H →ₐc[K] K[T;T⁻¹]) :
    (cocharacterOfBialgHomEquiv K hsplit).symm (cocharacterOfBialgHom L l) = l := by
  rw [← cocharacterOfBialgHomEquiv_apply hsplit, Equiv.symm_apply_apply]

/-- If `L` has no zero divisors, `L ⊗[k] H` is torsion-free and the commutative group `Spec H`
splits over `L`, the homomorphism from the morphisms `𝔾ₘ → Spec H` to `Hom(X, ℤ)` is bijective. -/
theorem cocharacterOfBialgHomMonoidHom_bijective [Coalgebra.IsCocomm k H]
    (hsplit : SplitsOver k L H) :
    Function.Bijective (cocharacterOfBialgHomMonoidHom k L K H) := by
  have h : ⇑(cocharacterOfBialgHomMonoidHom k L K H) =
      Multiplicative.ofAdd ∘ cocharacterOfBialgHomEquiv K hsplit ∘ ofConv := funext fun l ↦ by simp
  rw [h]
  exact Multiplicative.ofAdd.bijective.comp
    ((cocharacterOfBialgHomEquiv K hsplit).bijective.comp ofConv_bijective)

end Equiv

end TauCeti.MultiplicativeType
