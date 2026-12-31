/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.WeilRestriction
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Polynomial.Laurent.Smooth
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.CharacterLattice
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.RingTheory.Etale.FlatUnramified

/-!
# The integral model of the multiplicative group and of its Weil restrictions

For a commutative ring `O` with an algebra map to a commutative ring `K`, the multiplicative group
`𝔾_{m,O}`, with coordinate algebra `O[T;T⁻¹]`, is a smooth affine `O`-model of `𝔾_{m,K}`. Its
integral points are the units of `K` coming from `O`.

Let `O → O'` be a finite projective extension and `K' = K ⊗[O] O'`. Then `Res_{O'/O} 𝔾ₘ` is a smooth
affine `O`-model of `Res_{K'/K} 𝔾ₘ`, and its integral points are the image of `O'ˣ` in
`K'ˣ = (Res_{K'/K} 𝔾ₘ)(K)`. If `K` is a field, `O` is a local ring with residue field `κ` and `O'`
is unramified over `O`, then `K'` and `κ' = κ ⊗[O] O'` are finite étale algebras over `K` and `κ`,
so the generic fiber `Res_{K'/K} 𝔾ₘ` and the special fiber `Res_{κ'/κ} 𝔾ₘ` are tori. The model is
then reductive, and the image of `O'ˣ` is a hyperspecial subgroup of `K'ˣ = (Res_{K'/K} 𝔾ₘ)(K)`.
When `K'` is a field of degree greater than one over `K`, the torus `Res_{K'/K} 𝔾ₘ` is not split.

The model of the split torus `𝔾_m^n` in `TauCeti.IntegralModel.SmoothModel.splitTorus` has the group
algebra of a multiplicative group of characters as coordinate algebra. Here the coordinate algebra
is the ring of Laurent polynomials, the one used for the Weil restriction of `𝔾ₘ`.

## Main declarations

* `TauCeti.IntegralModel.SmoothModel.multiplicativeGroup`: the model `𝔾_{m,O}` of `𝔾_{m,K}`.
* `TauCeti.IntegralModel.SmoothModel.multiplicativeGroupPointsMulEquiv`: the identification
  `𝔾ₘ(O) = Oˣ`.
* `TauCeti.IntegralModel.SmoothModel.mem_integralPoints_multiplicativeGroup_iff`: its integral
  points are the units of `K` coming from `O`.
* `TauCeti.IntegralModel.SmoothModel.isReductive_multiplicativeGroup`: over a local ring `O` and for
  a field `K` the model `𝔾_{m,O}` is reductive, with special fiber
  `TauCeti.IntegralModel.SmoothModel.specialFiberMultiplicativeGroupIso`.
* `TauCeti.IntegralModel.SmoothModel.mem_integralPoints_weilRestriction_multiplicativeGroup_iff`:
  the integral points of `Res_{O'/O} 𝔾ₘ` are the units of `K'` coming from `O'`.
* `TauCeti.IntegralModel.SmoothModel.isReductive_weilRestriction_multiplicativeGroup`: for an
  unramified extension `O'` of a local ring `O` the model `Res_{O'/O} 𝔾ₘ` is reductive.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984),
  §1.5.
* J. Tits, *Reductive groups over local fields*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), §3.8.1.
-/

public section

open CategoryTheory TauCeti.Algebra
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.IntegralModel.SmoothModel

universe u

section Model

variable (O K : Type u) [CommRing O] [CommRing K] [Algebra O K]

/-- The smooth model `𝔾_{m,O}` of `𝔾_{m,K}`, with coordinate algebra `O[T;T⁻¹]` and generic fiber
identified by `K ⊗[O] O[T;T⁻¹] ≅ K[T;T⁻¹]`. -/
noncomputable def multiplicativeGroup : SmoothModel O K (.of K K[T;T⁻¹]) where
  coord := .of O O[T;T⁻¹]
  smooth := inferInstanceAs (Algebra.Smooth O O[T;T⁻¹])
  genericFiberIso := ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk
    (AddMonoidAlgebra.scalarTensorBialgEquiv O K (G := ℤ)))

/-- The coordinate algebra of the model `𝔾_{m,O}` is `O[T;T⁻¹]`. -/
@[simp]
theorem multiplicativeGroup_coord : (multiplicativeGroup O K).coord = .of O O[T;T⁻¹] := (rfl)

/-- The generic fiber isomorphism of the model `𝔾_{m,O}` is the base change isomorphism of Laurent
polynomial algebras, transported along `multiplicativeGroup_coord`. -/
@[simp]
theorem toBialgHom_multiplicativeGroup_genericFiberIso_hom :
    FiniteTypeCommHopfAlgCat.toBialgHom (multiplicativeGroup O K).genericFiberIso.hom =
      (AddMonoidAlgebra.scalarTensorBialgEquiv O K (G := ℤ)).toBialgHom.comp
        (FiniteTypeCommHopfAlgCat.toBialgHom (eqToHom
          (congrArg (FiniteTypeCommHopfAlgCat.baseChange (K := K))
            (multiplicativeGroup_coord O K)))) :=
  -- `multiplicativeGroup_coord` holds by `rfl`, so the transport `eqToHom` is the identity
  (BialgHom.comp_id _).symm

/-- **The special fiber of the model `𝔾_{m,O}` is `𝔾ₘ` over the residue field**: for a local ring
`O` with residue field `κ`, `κ ⊗[O] O[T;T⁻¹] ≅ κ[T;T⁻¹]`. -/
noncomputable def specialFiberMultiplicativeGroupIso [IsLocalRing O] :
    (multiplicativeGroup O K).specialFiber ≅
      .of (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[T;T⁻¹] :=
  ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk
    (AddMonoidAlgebra.scalarTensorBialgEquiv O (IsLocalRing.ResidueField O) (G := ℤ)))

/-- The Hopf map underlying `SmoothModel.specialFiberMultiplicativeGroupIso` is the base change
isomorphism of Laurent polynomial algebras, transported along `multiplicativeGroup_coord`. -/
@[simp]
theorem toBialgHom_specialFiberMultiplicativeGroupIso_hom [IsLocalRing O] :
    FiniteTypeCommHopfAlgCat.toBialgHom (specialFiberMultiplicativeGroupIso O K).hom =
      (AddMonoidAlgebra.scalarTensorBialgEquiv O (IsLocalRing.ResidueField O)
        (G := ℤ)).toBialgHom.comp
          (FiniteTypeCommHopfAlgCat.toBialgHom (eqToHom
            (congrArg (FiniteTypeCommHopfAlgCat.baseChange (K := IsLocalRing.ResidueField O))
              (multiplicativeGroup_coord O K)))) :=
  -- `multiplicativeGroup_coord` holds by `rfl`, so the transport `eqToHom` is the identity
  (BialgHom.comp_id _).symm

/-- The identification `𝔾ₘ(O) = Oˣ` of the `O`-points of the model `𝔾_{m,O}` with the units of `O`,
given by `MultiplicativeGroup.pointsMulEquiv`. -/
noncomputable def multiplicativeGroupPointsMulEquiv :
    WithConv ((multiplicativeGroup O K).coord →ₐ[O] O) ≃* Oˣ :=
  MultiplicativeGroup.pointsMulEquiv

/-- The identification `𝔾ₘ(O) = Oˣ` is `MultiplicativeGroup.pointsMulEquiv`, transported along
`multiplicativeGroup_coord`. -/
theorem multiplicativeGroupPointsMulEquiv_apply
    (x : WithConv ((multiplicativeGroup O K).coord →ₐ[O] O)) :
    multiplicativeGroupPointsMulEquiv O K x = MultiplicativeGroup.pointsMulEquiv
      (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom
        (eqToHom (multiplicativeGroup_coord O K).symm)) x) :=
  -- `multiplicativeGroup_coord` holds by `rfl`, so the transport `eqToHom` is the identity
  congrArg _ (WithConv.ofConv_injective (AlgHom.ext fun a ↦
    (BialgHom.mapDomain_apply_apply (BialgHom.id O _) x a).symm))

variable {O K}

-- Not a `simp` lemma: `MultiplicativeGroup.pointsMulEquiv_apply` rewrites the left-hand side.
/-- The homomorphism `𝔾ₘ(O) → 𝔾ₘ(K)` from the integral points of the model is `Oˣ → Kˣ`. -/
theorem pointsMulEquiv_integralPointsHom_multiplicativeGroup
    (x : WithConv ((multiplicativeGroup O K).coord →ₐ[O] O)) :
    MultiplicativeGroup.pointsMulEquiv ((multiplicativeGroup O K).integralPointsHom x) =
      Units.map (algebraMap O K : O →* K) (multiplicativeGroupPointsMulEquiv O K x) := by
  ext
  have h := (multiplicativeGroup O K).integralPointsHom_apply x (LaurentPolynomial.T 1)
  rw [toBialgHom_multiplicativeGroup_genericFiberIso_hom] at h
  -- `multiplicativeGroupPointsMulEquiv` is defined as `MultiplicativeGroup.pointsMulEquiv`
  have hx : x.ofConv (LaurentPolynomial.T 1) = (multiplicativeGroupPointsMulEquiv O K x : O) :=
    MultiplicativeGroup.ofConv_T_one (A := O) x
  rw [← MultiplicativeGroup.ofConv_T_one, Units.coe_map, ← hx]
  refine Eq.trans (congrArg _ ?_) h
  -- `T` is the monomial `single 1 1` by definition, and `multiplicativeGroup_coord` holds by `rfl`,
  -- so the transport `eqToHom` in `h` is the identity
  exact (AlgEquiv.symm_apply_eq (AddMonoidAlgebra.scalarTensorBialgEquiv O K (G := ℤ) :
    K ⊗[O] O[T;T⁻¹] ≃ₐ[K] K[T;T⁻¹])).mp
      (AddMonoidAlgebra.scalarTensorBialgEquiv_symm_single O K (1 : ℤ) 1)

/-- A `K`-point of `𝔾ₘ` is integral for the model `𝔾_{m,O}` exactly when it is the image of a unit
of `O`. -/
theorem mem_integralPoints_multiplicativeGroup_iff (g : WithConv (K[T;T⁻¹] →ₐ[K] K)) :
    g ∈ (multiplicativeGroup O K).integralPoints ↔
      MultiplicativeGroup.pointsMulEquiv g ∈ (Units.map (algebraMap O K : O →* K)).range := by
  have h : MultiplicativeGroup.pointsMulEquiv.toMonoidHom.comp
      (multiplicativeGroup O K).integralPointsHom =
        (Units.map (algebraMap O K : O →* K)).comp
          (multiplicativeGroupPointsMulEquiv O K).toMonoidHom :=
    MonoidHom.ext pointsMulEquiv_integralPointsHom_multiplicativeGroup
  rw [← range_integralPointsHom, MonoidHom.range_eq_comap_range_of_comp_eq h
    (MulEquiv.injective _) (MulEquiv.surjective _), Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]

end Model

section Reductive

variable (O K : Type u) [CommRing O] [IsLocalRing O] [Field K] [Algebra O K]

/-- The model `𝔾_{m,O}` is a reductive model of `𝔾_{m,K}`. -/
theorem isReductive_multiplicativeGroup : (multiplicativeGroup O K).IsReductive :=
  (isReductive_iff _).mpr ⟨(splitTorusCommHopfAlgProperty_laurentPolynomial K).reductive,
    (reductiveCommHopfAlgProperty _).prop_of_iso (specialFiberMultiplicativeGroupIso O K).symm
      (splitTorusCommHopfAlgProperty_laurentPolynomial _).reductive⟩

/-- The generic and the special fiber of the model `𝔾_{m,O}` are geometrically connected. -/
theorem hasConnectedFibers_multiplicativeGroup : (multiplicativeGroup O K).HasConnectedFibers :=
  (isReductive_multiplicativeGroup O K).hasConnectedFibers

/-- The integral points of the model `𝔾_{m,O}`, which are the units of `K` coming from `O` by
`SmoothModel.mem_integralPoints_multiplicativeGroup_iff`, satisfy `IsHyperspecialSubgroup O`. -/
theorem isHyperspecialSubgroup_multiplicativeGroup :
    IsHyperspecialSubgroup O (multiplicativeGroup O K).integralPoints :=
  (isReductive_multiplicativeGroup O K).isHyperspecialSubgroup

end Reductive

section WeilRestriction

variable (O K : Type u) {O' K' : Type u} [CommRing O] [CommRing O'] [CommRing K] [CommRing K']
  [Algebra O O'] [Algebra O K] [Algebra O' K'] [Algebra K K'] [Algebra O K']
  [IsScalarTower O O' K'] [IsScalarTower O K K'] [Algebra.IsPushout O O' K K']
  [Module.Finite O O'] [Module.Projective O O'] [Module.Finite K K']
  [Module.Projective K K']

/-- **Integral points of `Res_{O'/O} 𝔾ₘ`.** A point of `(Res_{K'/K} 𝔾ₘ)(K) = K'ˣ` is integral for
the model `Res_{O'/O} 𝔾ₘ` exactly when it is the image of a unit of `O'`. -/
theorem mem_integralPoints_weilRestriction_multiplicativeGroup_iff
    (g : WithConv (WeilRestriction K K' K'[T;T⁻¹] →ₐ[K] K)) :
    g ∈ ((multiplicativeGroup O' K').weilRestriction O K).integralPoints ↔
      MultiplicativeGroup.pointsMulEquiv (WeilRestriction.basePointsMulEquiv K K' K'[T;T⁻¹] g) ∈
        (Units.map (algebraMap O' K' : O' →* K')).range :=
  (mem_integralPoints_weilRestriction_iff O K _ g).trans
    (mem_integralPoints_multiplicativeGroup_iff _)

end WeilRestriction

section Unramified

variable (O K : Type u) {O' K' : Type u} [CommRing O] [CommRing O'] [Field K] [CommRing K']
  [Algebra O O'] [Algebra O K] [Algebra O' K'] [Algebra K K'] [Algebra O K']
  [IsScalarTower O O' K'] [IsScalarTower O K K'] [Algebra.IsPushout O O' K K']
  [Module.Finite O O'] [Module.Projective O O'] [Module.Finite K K']
  [IsLocalRing O] [Algebra.FormallyUnramified O O']

attribute [local instance] _root_.Algebra.TensorProduct.rightAlgebra in
/-- **`Res_{O'/O} 𝔾ₘ` is a reductive model** of `Res_{K'/K} 𝔾ₘ` for a finite projective unramified
extension `O'` of a local ring `O` and a field `K` over `O`, with `K' = K ⊗[O] O'`. -/
theorem isReductive_weilRestriction_multiplicativeGroup :
    ((multiplicativeGroup O' K').weilRestriction O K).IsReductive := by
  let κ := IsLocalRing.ResidueField O
  -- finite unramified algebras over a field are étale
  have := Algebra.FormallyUnramified.of_isPushout O O' K K'
  have : Algebra.Etale K K' := Etale.of_formallyUnramified_of_flat_of_isNoetherianRing
  have : Algebra.Etale κ (κ ⊗[O] O') := Etale.of_formallyUnramified_of_flat_of_isNoetherianRing
  refine (isReductive_iff _).mpr
    ⟨(WeilRestriction.torus_multiplicativeGroup K K').reductive, ?_⟩
  -- the special fiber is `Res 𝔾ₘ` for the finite étale algebra `κ ⊗[O] O'` over `κ`, as the
  -- coordinate algebra of the model over `O'` is `O'[T;T⁻¹]` by definition
  refine (reductiveCommHopfAlgProperty _).prop_of_iso ?_
    (WeilRestriction.torus_multiplicativeGroup κ (κ ⊗[O] O')).reductive
  exact ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk (WeilRestriction.mapBialgEquiv κ
    (κ ⊗[O] O') (AddMonoidAlgebra.scalarTensorBialgEquiv O' (κ ⊗[O] O') (G := ℤ)).symm)) ≪≫
      ((multiplicativeGroup O' K').specialFiberWeilRestrictionIso O K (κ ⊗[O] O')).symm

/-- For a finite projective unramified extension `O'` of a local ring `O`, the image of `O'ˣ` is
a hyperspecial subgroup of `(Res_{K'/K} 𝔾ₘ)(K) = K'ˣ`. -/
theorem isHyperspecialSubgroup_weilRestriction_multiplicativeGroup :
    IsHyperspecialSubgroup (H := .of K (WeilRestriction K K' K'[T;T⁻¹])) O
      ((Units.map (algebraMap O' K' : O' →* K')).range.comap
        ((WeilRestriction.basePointsMulEquiv K K' K'[T;T⁻¹]).trans
          MultiplicativeGroup.pointsMulEquiv).toMonoidHom) :=
  (isHyperspecialSubgroup_iff O _).mpr ⟨_, isReductive_weilRestriction_multiplicativeGroup O K,
    Subgroup.ext fun g ↦ mem_integralPoints_weilRestriction_multiplicativeGroup_iff O K g⟩

end Unramified

end TauCeti.IntegralModel.SmoothModel
