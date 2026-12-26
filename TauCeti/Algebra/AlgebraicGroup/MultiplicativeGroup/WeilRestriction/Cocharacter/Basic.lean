/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Character
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.CharacterLattice
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import TauCeti.Algebra.Bialgebra.Hom.Convolution

/-!
# The cocharacters of the multiplicative group of a Weil restriction

Let `B` be a finite projective algebra over a commutative ring `K` and let `L` be a commutative
`K`-algebra. Each `K`-algebra map `τ : B →ₐ[K] L` gives a character `χ_τ` of `Res_{B/K} 𝔾ₘ` over `L`
(`TauCeti.Algebra.WeilRestriction.multiplicativeGroupCharacter`). Suppose that there are finitely
many `τ`. A family of cocharacters `μ τ` of a commutative group `G` over `L` then gives a
homomorphism `Res_{B/K} 𝔾ₘ → G` over `L`, the product of the composites `μ τ ∘ χ_τ`; on points it is
`s ↦ ∏ τ, μ τ (χ_τ(s))`.

If `L` is a field that splits `B`, then `Res_{B/K} 𝔾ₘ` is over `L` the split torus with basis of
characters `χ_τ`. Its dual basis of cocharacters `λ_τ` recovers the family from the homomorphism, so
homomorphisms `Res_{B/K} 𝔾ₘ → G` over `L` are the same as families of cocharacters of `G` indexed by
`τ`.

Groups are given by their coordinate algebras, so a homomorphism `Res_{B/K} 𝔾ₘ → Spec C` is a
bialgebra map out of `C`.

## Main definitions

* `TauCeti.Algebra.WeilRestriction.cocharacterProd`: the homomorphism attached to a family of
  cocharacters.
* `TauCeti.Algebra.WeilRestriction.multiplicativeGroupCocharacter`: the cocharacter `λ_τ`.
* `TauCeti.Algebra.WeilRestriction.multiplicativeGroupHomEquiv`: homomorphisms from
  `Res_{B/K} 𝔾ₘ` over `L` are families of cocharacters, multiplicatively.

## Main results

* `TauCeti.Algebra.WeilRestriction.mapDomain_cocharacterProd`: the product formula on points.
* `TauCeti.Algebra.WeilRestriction.multiplicativeGroupCocharacter_comp_groupLikeMulEquivBialgHom`:
  the cocharacters `λ_τ` are dual to the characters `χ_τ`.
* `TauCeti.Algebra.WeilRestriction.bialgHom_ext_multiplicativeGroupCocharacter`: a homomorphism from
  `Res_{B/K} 𝔾ₘ` over `L` is determined by its composites with the `λ_τ`.
* `TauCeti.Algebra.WeilRestriction.scalarConj_cocharacterProd` and
  `TauCeti.Algebra.WeilRestriction.scalarConjCocharacter_multiplicativeGroupCocharacter`: the action
  of the automorphisms of `L` over `K`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
-/

public section

open WithConv TauCeti.Cocharacter
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.Algebra.WeilRestriction

/-! ### The product of a family of cocharacters -/

section Prod

variable {K B L : Type*} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B] [CommRing L] [Algebra K L]
  {C : Type*} [Semiring C] [Bialgebra L C] [Coalgebra.IsCocomm L C]

/-- **The homomorphism `Res_{B/K} 𝔾ₘ → G` over `L` attached to a family of cocharacters.** For
cocharacters `μ τ : 𝔾ₘ → G` of a commutative group `G = Spec C` over `L`, indexed by the maps
`τ : B →ₐ[K] L`, it is the product over `τ` of the composites `μ τ ∘ χ_τ`. The product is a
`finprod`: if infinitely many of the composites are nontrivial, `cocharacterProd μ` is the trivial
homomorphism. There are finitely many `τ` if `L` is a field that splits `B`. -/
noncomputable def cocharacterProd (μ : (B →ₐ[K] L) → (C →ₐc[L] L[T;T⁻¹])) :
    C →ₐc[L] L ⊗[K] WeilRestriction K B B[T;T⁻¹] :=
  (∏ᶠ τ, toConv ((MultiplicativeGroup.groupLikeMulEquivBialgHom
    (multiplicativeGroupCharacter τ)).ofConv.comp (μ τ))).ofConv

/-- The product `∏ τ, μ τ ∘ χ_τ`, as a point. -/
private theorem toConv_toAlgHom_cocharacterProd (μ : (B →ₐ[K] L) → (C →ₐc[L] L[T;T⁻¹])) :
    toConv (cocharacterProd μ).toAlgHom =
      ∏ᶠ τ, pointsHom _ (μ τ) (GroupLike.toUnits L (multiplicativeGroupCharacter τ)) := by
  rw [← ofConv_toConv (cocharacterProd μ), ← BialgHom.convToAlgHom_apply, cocharacterProd,
    toConv_ofConv, MonoidHom.map_finprod_of_injective _ BialgHom.convToAlgHom_injective]
  refine finprod_congr fun τ ↦ ?_
  simp [pointsHom_apply, BialgHom.mapDomain_apply,
    ← MultiplicativeGroup.toAlgHom_groupLikeMulEquivBialgHom]

/-- **The product formula.** On a point `y` of `Res_{B/K} 𝔾ₘ` with values in an `L`-algebra `A`, the
homomorphism `cocharacterProd μ` is the product of the values of the cocharacters `μ τ` at the
units `χ_τ(y)`. -/
theorem mapDomain_cocharacterProd [Fintype (B →ₐ[K] L)]
    (μ : (B →ₐ[K] L) → (C →ₐc[L] L[T;T⁻¹])) {A : Type*} [CommSemiring A] [Algebra L A]
    (y : WithConv (L ⊗[K] WeilRestriction K B B[T;T⁻¹] →ₐ[L] A)) :
    BialgHom.mapDomain (cocharacterProd μ) y =
      ∏ τ, pointsHom A (μ τ) ((multiplicativeGroupCharacter τ).characterValue A y) := by
  trans AlgHom.mapValue y.ofConv (toConv (cocharacterProd μ).toAlgHom)
  · ext; simp
  rw [toConv_toAlgHom_cocharacterProd, finprod_eq_prod_of_fintype, map_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [mapValue_pointsHom]
  exact congrArg _ (Units.ext <| by simp)

/-- Composing `∏ τ, μ τ` with a homomorphism of targets composes each cocharacter with it. -/
theorem cocharacterProd_comp [Finite (B →ₐ[K] L)] {C' : Type*} [Semiring C'] [Bialgebra L C']
    [Coalgebra.IsCocomm L C'] (μ : (B →ₐ[K] L) → (C →ₐc[L] L[T;T⁻¹])) (f : C' →ₐc[L] C) :
    (cocharacterProd μ).comp f = cocharacterProd fun τ ↦ (μ τ).comp f := by
  apply WithConv.toConv_injective
  trans BialgHom.convPrecomp _ f (toConv (cocharacterProd μ))
  · simp
  rw [cocharacterProd, toConv_ofConv, MonoidHom.map_finprod _ (Set.toFinite _), cocharacterProd,
    toConv_ofConv]
  simp [BialgHom.comp_assoc]

/-- **Scalar conjugation of the product.** The conjugate of `cocharacterProd μ` by an automorphism
`σ` of `L` over `K` is the homomorphism attached to the family `τ ↦ σ (μ (σ⁻¹ ∘ τ))`, because `σ`
permutes the characters `χ_τ`. -/
theorem scalarConj_cocharacterProd {H : Type*} [Semiring H] [Bialgebra K H]
    [Coalgebra.IsCocomm K H] (σ : L ≃ₐ[K] L)
    (μ : (B →ₐ[K] L) → (L ⊗[K] H →ₐc[L] L[T;T⁻¹])) :
    (cocharacterProd μ).scalarConj σ =
      cocharacterProd fun τ ↦ (μ (σ⁻¹ • τ)).scalarConjCocharacter σ := by
  let φ : L ⊗[K] WeilRestriction K B B[T;T⁻¹] →ₐ[K] L ⊗[K] WeilRestriction K B B[T;T⁻¹] :=
    Algebra.TensorProduct.map (σ : L →ₐ[K] L) (AlgHom.id K _)
  have hφ (x) : φ x = σ • x := ScalarAut.algebraTensorProductMap_eq_smul σ x
  apply BialgHom.coe_toAlgHom_injective
  apply WithConv.toConv_injective
  apply (AlgHom.baseChangePointsMulEquiv (k := K)).symm.injective
  trans AlgHom.mapValue φ ((AlgHom.baseChangePointsMulEquiv (k := K)).symm
      (toConv (cocharacterProd μ).toAlgHom))
  · ext h
    simp [hφ]
  have hφi : Function.Injective φ := fun x y h ↦ smul_left_cancel σ (by rwa [hφ, hφ] at h)
  rw [toConv_toAlgHom_cocharacterProd, toConv_toAlgHom_cocharacterProd,
    MulEquiv.map_finprod, MulEquiv.map_finprod,
    (AlgHom.mapValue (H := H) φ).map_finprod_of_injective (AlgHom.mapValue_injective hφi)]
  refine (finprod_congr fun τ ↦ ?_).trans (finprod_comp_equiv (MulAction.toPerm σ))
  rw [BialgHom.mapValue_baseChangePointsMulEquiv_symm_pointsHom σ, MulAction.toPerm_apply,
    inv_smul_smul]
  · congr 2
    ext
    simp [hφ, ← smul_multiplicativeGroupCharacter]
  · intro s
    simp [φ, Algebra.TensorProduct.algebraMap_apply]

end Prod

/-! ### The cocharacters dual to the characters `χ_τ` -/

section Cocharacter

variable {K B L : Type*} [CommRing K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Module.Projective K B] [Field L] [Algebra K L] [Algebra.IsFiniteSplit L (L ⊗[K] B)]

/-- **The cocharacter `λ_τ` of `Res_{B/K} 𝔾ₘ` over `L`** attached to a `K`-algebra map
`τ : B →ₐ[K] L`. These cocharacters are the basis dual to the characters `χ_τ`: the composite
`χ_ρ ∘ λ_τ` is the identity of `𝔾ₘ` if `ρ = τ` and is trivial otherwise. -/
noncomputable def multiplicativeGroupCocharacter (τ : B →ₐ[K] L) :
    L ⊗[K] WeilRestriction K B B[T;T⁻¹] →ₐc[L] L[T;T⁻¹] :=
  (multiplicativeGroupSplitting K B L).symm.toBialgHom.cocharacter
    (FunLike.evalAddMonoidHom ((B →ₐ[K] L) →₀ ℤ) τ).toMultiplicative

/-- The composite of `λ_τ` with the character `∏ ρ, χ_ρ ^ m ρ` is `t ↦ t ^ m τ`. -/
theorem multiplicativeGroupCocharacter_apply_prod_multiplicativeGroupCharacter (τ : B →ₐ[K] L)
    (m : (B →ₐ[K] L) →₀ ℤ) :
    multiplicativeGroupCocharacter τ (m.prod fun ρ n ↦ multiplicativeGroupCharacter ρ ^ n).val =
      LaurentPolynomial.T (m τ) := by
  rw [multiplicativeGroupCocharacter, ← BialgHom.cocharacter_id_comp, BialgHom.comp_apply,
    ← multiplicativeGroupSplitting_single_one, BialgEquiv.coe_toBialgHom,
    BialgEquiv.symm_apply_apply, BialgHom.cocharacter_id_single]
  simp

/-- The cocharacters `λ_τ` are dual to the characters `χ_ρ`. -/
@[simp]
theorem multiplicativeGroupCocharacter_apply_multiplicativeGroupCharacter
    [DecidableEq (B →ₐ[K] L)] (τ ρ : B →ₐ[K] L) :
    multiplicativeGroupCocharacter τ (multiplicativeGroupCharacter ρ).val =
      LaurentPolynomial.T (if τ = ρ then 1 else 0) := by
  have h := multiplicativeGroupCocharacter_apply_prod_multiplicativeGroupCharacter τ (.single ρ 1)
  rwa [Finsupp.prod_single_index (zpow_zero _), zpow_one, Finsupp.single_apply] at h

/-- **Duality of the characters `χ_ρ` and the cocharacters `λ_τ`.** The composite `χ_ρ ∘ λ_τ` is the
identity of `𝔾ₘ` if `τ = ρ` and is trivial otherwise. -/
theorem multiplicativeGroupCocharacter_comp_groupLikeMulEquivBialgHom
    [DecidableEq (B →ₐ[K] L)] (τ ρ : B →ₐ[K] L) :
    (multiplicativeGroupCocharacter τ).comp
        (MultiplicativeGroup.groupLikeMulEquivBialgHom (multiplicativeGroupCharacter ρ)).ofConv =
      if τ = ρ then BialgHom.id L L[T;T⁻¹]
        else (1 : WithConv (L[T;T⁻¹] →ₐc[L] L[T;T⁻¹])).ofConv := by
  apply BialgHom.coe_toAlgHom_injective
  apply LaurentPolynomial.algHom_ext
  split_ifs with h <;> simp [h]

variable {C : Type*} [Semiring C] [Bialgebra L C] [Coalgebra.IsCocomm L C]

/-- The product `∏ τ, μ τ` restricts along `λ_τ` to `μ τ`. -/
@[simp]
theorem multiplicativeGroupCocharacter_comp_cocharacterProd
    (μ : (B →ₐ[K] L) → (C →ₐc[L] L[T;T⁻¹])) (τ : B →ₐ[K] L) :
    (multiplicativeGroupCocharacter τ).comp (cocharacterProd μ) = μ τ := by
  classical
  have := Algebra.IsFiniteSplit.finite_algHom K L B
  have := Fintype.ofFinite (B →ₐ[K] L)
  apply WithConv.toConv_injective
  trans BialgHom.convPostcomp C (multiplicativeGroupCocharacter τ) (toConv (cocharacterProd μ))
  · simp
  rw [cocharacterProd, toConv_ofConv, finprod_eq_prod_of_fintype, map_prod,
    Finset.prod_eq_single τ]
  · simp [← BialgHom.comp_assoc, multiplicativeGroupCocharacter_comp_groupLikeMulEquivBialgHom]
  · intro ρ _ hρ
    rw [BialgHom.convPostcomp_apply, ofConv_toConv, ← BialgHom.comp_assoc,
      multiplicativeGroupCocharacter_comp_groupLikeMulEquivBialgHom, ite_eq_right hρ.symm]
    simpa using map_one (BialgHom.convPrecomp L[T;T⁻¹] (μ ρ))
  · simp

/-- **The product decomposition of the identity.** Over a field that splits `B`, the identity of
`Res_{B/K} 𝔾ₘ` is the product over `τ` of the composites `λ_τ ∘ χ_τ`. -/
@[simp]
theorem cocharacterProd_multiplicativeGroupCocharacter :
    cocharacterProd (fun τ : B →ₐ[K] L ↦ multiplicativeGroupCocharacter τ) =
      BialgHom.id L (L ⊗[K] WeilRestriction K B B[T;T⁻¹]) := by
  have := Algebra.IsFiniteSplit.finite_algHom K L B
  have := Fintype.ofFinite (B →ₐ[K] L)
  let e := multiplicativeGroupSplitting K B L
  -- it suffices to evaluate at the characters `∏ τ, χ_τ ^ m τ`, which span
  have key (m : (B →ₐ[K] L) →₀ ℤ) :
      cocharacterProd (fun τ : B →ₐ[K] L ↦ multiplicativeGroupCocharacter τ)
        (e (.single (.ofAdd m) 1)) = e (.single (.ofAdd m) 1) := by
    rw [multiplicativeGroupSplitting_single_one]
    set χ := m.prod fun τ n ↦ multiplicativeGroupCharacter τ ^ n with hχ
    trans (χ.characterValue _ (toConv (cocharacterProd fun τ : B →ₐ[K] L ↦
      multiplicativeGroupCocharacter τ).toAlgHom) : L ⊗[K] WeilRestriction K B B[T;T⁻¹])
    · simp
    have h (τ : B →ₐ[K] L) (u : (L ⊗[K] WeilRestriction K B B[T;T⁻¹])ˣ) :
        χ.characterValue _ (pointsHom _ (multiplicativeGroupCocharacter τ) u) = u ^ m τ :=
      Units.ext <| by
        simp [pointsHom_apply, BialgHom.mapDomain_apply, hχ, laurentEval_T,
          multiplicativeGroupCocharacter_apply_prod_multiplicativeGroupCharacter]
    rw [toConv_toAlgHom_cocharacterProd, finprod_eq_prod_of_fintype, map_prod,
      Finset.prod_congr rfl fun τ _ ↦ h τ _, hχ,
      Finsupp.prod_fintype _ _ fun _ ↦ zpow_zero _]
    simp only [← map_zpow, ← map_prod, GroupLike.val_toUnits_apply]
  have he : (cocharacterProd fun τ : B →ₐ[K] L ↦ multiplicativeGroupCocharacter τ).comp
      e.toBialgHom = e.toBialgHom :=
    MonoidAlgebra.bialgHom_ext (fun m ↦ key m.toAdd) (Subsingleton.elim _ _)
  refine BialgHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := EquivLike.surjective e x
  simpa using DFunLike.congr_fun he x

/-- Every homomorphism `F` from `Res_{B/K} 𝔾ₘ` over `L` is the product of its restrictions along the
cocharacters `λ_τ`. -/
@[simp]
theorem cocharacterProd_multiplicativeGroupCocharacter_comp
    (F : C →ₐc[L] L ⊗[K] WeilRestriction K B B[T;T⁻¹]) :
    cocharacterProd (fun τ : B →ₐ[K] L ↦ (multiplicativeGroupCocharacter τ).comp F) = F := by
  rw [← cocharacterProd_comp, cocharacterProd_multiplicativeGroupCocharacter, BialgHom.id_comp]

/-- **Uniqueness.** Homomorphisms `F G : Res_{B/K} 𝔾ₘ → Spec C` over `L` are equal if `F ∘ λ_τ` and
`G ∘ λ_τ` are equal for every `τ : B →ₐ[K] L`. The target need not be commutative. -/
theorem bialgHom_ext_multiplicativeGroupCocharacter {C : Type*} [Semiring C] [Bialgebra L C]
    {F G : C →ₐc[L] L ⊗[K] WeilRestriction K B B[T;T⁻¹]}
    (h : ∀ τ : B →ₐ[K] L, (multiplicativeGroupCocharacter τ).comp F =
      (multiplicativeGroupCocharacter τ).comp G) : F = G := by
  have := Algebra.IsFiniteSplit.finite_algHom K L B
  have := Fintype.ofFinite (B →ₐ[K] L)
  let y := toConv (AlgHom.id L (L ⊗[K] WeilRestriction K B B[T;T⁻¹]))
  suffices hy : BialgHom.mapDomain F y = BialgHom.mapDomain G y from
    BialgHom.ext fun x ↦ by simpa [y] using congr($(hy).ofConv x)
  -- the universal point is a product of values of the `λ_τ`, on which `F` and `G` agree
  have hprod : y = ∏ τ : B →ₐ[K] L, pointsHom _ (multiplicativeGroupCocharacter τ)
      (GroupLike.toUnits L (multiplicativeGroupCharacter τ)) := by
    rw [← finprod_eq_prod_of_fintype, ← toConv_toAlgHom_cocharacterProd,
      cocharacterProd_multiplicativeGroupCocharacter, BialgHom.id_toAlgHom]
  rw [hprod]
  refine Finset.prod_induction _ (fun z ↦ BialgHom.mapDomain F z = BialgHom.mapDomain G z)
    (fun a b ha hb ↦ by rw [map_mul, map_mul, ha, hb]) (by rw [map_one, map_one]) fun τ _ ↦ ?_
  rw [pointsHom_apply, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    ← BialgHom.mapDomain_comp, h]

variable (K B L C) in
/-- **Homomorphisms from `Res_{B/K} 𝔾ₘ` over a field that splits `B`.** They correspond to families
of cocharacters indexed by the maps `τ : B →ₐ[K] L`, by composition with the cocharacters `λ_τ`. The
correspondence is multiplicative. -/
noncomputable def multiplicativeGroupHomEquiv :
    WithConv (C →ₐc[L] L ⊗[K] WeilRestriction K B B[T;T⁻¹]) ≃*
      ((B →ₐ[K] L) → WithConv (C →ₐc[L] L[T;T⁻¹])) where
  toFun F τ := toConv ((multiplicativeGroupCocharacter τ).comp F.ofConv)
  invFun μ := toConv (cocharacterProd fun τ ↦ (μ τ).ofConv)
  left_inv F := WithConv.ofConv_injective <|
    cocharacterProd_multiplicativeGroupCocharacter_comp F.ofConv
  right_inv μ := funext fun τ ↦ WithConv.ofConv_injective <|
    multiplicativeGroupCocharacter_comp_cocharacterProd _ τ
  map_mul' F G := funext fun τ ↦ by
    simpa using map_mul (BialgHom.convPostcomp C (multiplicativeGroupCocharacter τ)) F G

/-- The family attached to `F` consists of the composites of `F` with the cocharacters `λ_τ`. -/
@[simp]
theorem multiplicativeGroupHomEquiv_apply
    (F : WithConv (C →ₐc[L] L ⊗[K] WeilRestriction K B B[T;T⁻¹])) (τ : B →ₐ[K] L) :
    multiplicativeGroupHomEquiv K B L C F τ =
      toConv ((multiplicativeGroupCocharacter τ).comp F.ofConv) := (rfl)

/-- The homomorphism attached to a family of cocharacters is `cocharacterProd`. -/
@[simp]
theorem multiplicativeGroupHomEquiv_symm_apply (μ : (B →ₐ[K] L) → WithConv (C →ₐc[L] L[T;T⁻¹])) :
    (multiplicativeGroupHomEquiv K B L C).symm μ =
      toConv (cocharacterProd fun τ ↦ (μ τ).ofConv) := (rfl)

/-- **Automorphisms of `L` permute the cocharacters `λ_τ`**: `σ` sends `λ_τ` to `λ_{σ ∘ τ}`. -/
@[simp]
theorem scalarConjCocharacter_multiplicativeGroupCocharacter (σ : L ≃ₐ[K] L) (τ : B →ₐ[K] L) :
    (multiplicativeGroupCocharacter τ).scalarConjCocharacter σ =
      multiplicativeGroupCocharacter (σ • τ) := by
  have h := scalarConj_cocharacterProd σ fun τ : B →ₐ[K] L ↦ multiplicativeGroupCocharacter τ
  rw [cocharacterProd_multiplicativeGroupCocharacter, AlgEquiv.scalarConj_bialgHom_id] at h
  have h' := congrArg (multiplicativeGroupCocharacter (σ • τ)).comp h
  rwa [multiplicativeGroupCocharacter_comp_cocharacterProd, BialgHom.comp_id, inv_smul_smul,
    eq_comm] at h'

end Cocharacter

end TauCeti.Algebra.WeilRestriction
