/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.KottwitzHom
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.NormCoinvariants
public import TauCeti.RingTheory.DiscreteValuationRing.AlgClosedResidue
import TauCeti.FieldTheory.Galois.Restriction

/-!
# The Kottwitz homomorphism of a torus over `Breve E`

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` the Frobenius of `Breve E` over `E` and `v` the normalized valuation of `Breve E`.
Let `T = Spec H` be a torus over `E`, split by a finite normal extension `M` of `E`, with group
`X_*` of cocharacters over `M`, and let `L` be a finite Galois extension of `Breve E` that contains
`M`. The group `Gal(L/Breve E)`, a quotient of the inertia group of `E`, acts on `X_*` through the
restriction to `M`.

Kottwitz's homomorphism `κ_T : T(Breve E) → (X_*)_{Gal(L/Breve E)}` sends the norm of a point `t`
of `T(L)` to the class of the cocharacter `χ ↦ v(N(χ(t)))`. It is surjective, its kernel consists of
the norms of the points of `T(L)` whose cocharacter vanishes, and it is natural in `T`. It commutes
with the Frobenius, and followed by the map to the coinvariants of `Gal(M/E)` it induces Kottwitz's
isomorphism `TauCeti.MaxUnramifiedCompletion.torusNormKottwitzMulEquiv` for `B(T)`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.torusKottwitzHom`: the homomorphism `κ_T`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.torusKottwitzHom_def`: `κ_T` is the general Kottwitz homomorphism
  `TauCeti.MultiplicativeType.kottwitzHom` for the normalized valuation of `Breve E`.
* `TauCeti.MaxUnramifiedCompletion.torusKottwitzHom_galoisNorm`: the value of `κ_T` at a norm.
* `TauCeti.MaxUnramifiedCompletion.torusKottwitzHom_galoisNorm_pointOfCocharacter`: the value at
  `N(λ(u))` for `u` in `Lˣ` whose norm is a uniformizer is the class of `λ`.
* `TauCeti.MaxUnramifiedCompletion.torusKottwitzHom_eq_ofAdd_mk_cocharacterOfPoint`: the value at a
  point of a torus that splits over `Breve E`.
* `TauCeti.MaxUnramifiedCompletion.torusKottwitzHom_surjective`: `κ_T` is surjective.
* `TauCeti.MaxUnramifiedCompletion.torusKottwitzHom_eq_one_iff`: the kernel of `κ_T`.
* `TauCeti.MaxUnramifiedCompletion.apply_ofMul_eq_toAdd_of_torusKottwitzHom_eq`: a representative of
  `κ_T(b)` pairs with a character defined over `Breve E` to the valuation of its value at `b`.
* `TauCeti.MaxUnramifiedCompletion.normalizedValuation_eq_one_of_torusKottwitzHom_eq_one`: the
  characters defined over `Breve E` take unit values on the kernel of `κ_T`.
* `TauCeti.MaxUnramifiedCompletion.torusKottwitzHom_mapValue_frobenius`: compatibility with the
  Frobenius.
* `TauCeti.MaxUnramifiedCompletion.torusNormKottwitzMulEquiv_mk`: Kottwitz's isomorphism for `B(T)`
  is induced by `κ_T`.
* `TauCeti.MaxUnramifiedCompletion.compMap_torusKottwitzHom_of_tower`: `κ_T` does not change if `L`
  is replaced by a larger field.
* `TauCeti.MaxUnramifiedCompletion.torusKottwitzHom_mapDomain`: naturality in `T`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  255–339, Sections 7.2–7.7.
-/

public section

open Function Representation ValuativeRel WithConv IntermediateField
open TauCeti.MultiplicativeType

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

variable {M L H : Type u} [Field M] [Algebra E M] [Normal E M]
  [Field L] [Algebra E L] [Algebra (Breve E) L] [IsScalarTower E (Breve E) L]
  [FiniteDimensional (Breve E) L] [IsGalois (Breve E) L] [Algebra M L] [IsScalarTower E M L]
  [CommRing H] [HopfAlgebra E H] [Coalgebra.IsCocomm E H] (hsplit : SplitsOver E M H)
  [Group.FG (CharacterGroup E M H)] [IsMulTorsionFree (CharacterGroup E M H)]

/-- **The Kottwitz homomorphism of a torus over `Breve E`.** Let `T = Spec H` be a torus over `E`
that splits over a finite normal extension `M` of `E`, and let `L` be a finite Galois extension of
`Breve E` that contains `M`. This is the homomorphism from `T(Breve E)` to the coinvariants of
`Gal(L/Breve E)` on the cocharacters over `M` which sends the norm of a point `t` of `T(L)` to the
class of the cocharacter `χ ↦ v(N(χ(t)))`; see `torusKottwitzHom_galoisNorm`. -/
noncomputable def torusKottwitzHom :
    WithConv (H →ₐ[E] Breve E) →* Multiplicative (Representation.Coinvariants
      ((cocharacterRepresentation E M H).comp (restrictRestrictAlgEquivMapHom E M (Breve E) L))) :=
  kottwitzHom hsplit
    (fun F ↦ norm_surjective_of_isAlgClosed_residueField_of_tower 𝒪[Breve E] (Breve E) F L)
    (valuation (Breve E)).normalizedValuation

/-- The Kottwitz homomorphism over `Breve E` is the general Kottwitz homomorphism
`TauCeti.MultiplicativeType.kottwitzHom` for the normalized valuation of `Breve E`. -/
theorem torusKottwitzHom_def :
    torusKottwitzHom (L := L) hsplit = kottwitzHom hsplit
      (fun F ↦ norm_surjective_of_isAlgClosed_residueField_of_tower 𝒪[Breve E] (Breve E) F L)
      (valuation (Breve E)).normalizedValuation :=
  (rfl)

/-- The Kottwitz homomorphism sends the norm of a point `t` with values in `L` to the class of the
cocharacter `χ ↦ v(N(χ(t)))`. Every point of `T(Breve E)` is such a norm, by
`galoisNorm_surjective`. -/
@[simp]
theorem torusKottwitzHom_galoisNorm (t : WithConv (H →ₐ[E] L)) :
    torusKottwitzHom (L := L) hsplit (galoisNorm (Breve E) t) =
      .ofAdd (Coinvariants.mk _ (cocharacterOfPoint hsplit
        ((valuation (Breve E)).normalizedValuation.comp (Algebra.normUnits (Breve E))) t).toAdd) :=
  kottwitzHom_galoisNorm hsplit _ _ t

/-- The Kottwitz homomorphism at the point `N(λ(u))` is the class of `λ`, for every `u` in `Lˣ`
whose norm to `Breve E` is a uniformizer. -/
theorem torusKottwitzHom_galoisNorm_pointOfCocharacter {u : Lˣ}
    (hu : (valuation (Breve E)).normalizedValuation (Algebra.normUnits (Breve E) u) = .ofAdd 1)
    (l : CocharacterGroup E M H) :
    torusKottwitzHom (L := L) hsplit
        (galoisNorm (Breve E) (pointOfCocharacter hsplit u (.ofAdd l))) =
      .ofAdd (Coinvariants.mk _ l) :=
  kottwitzHom_galoisNorm_pointOfCocharacter hsplit _ _ hu l

/-- **The Kottwitz homomorphism of a torus that splits over `Breve E`.** If `M` maps to `Breve E`,
compatibly with `L`, the value of `κ_T` at a point `b` of `T(Breve E)` is the class of the
cocharacter `χ ↦ v(χ(b))` of `b`. For `T = G_m` this says that `κ_T = v`. -/
theorem torusKottwitzHom_eq_ofAdd_mk_cocharacterOfPoint [Algebra M (Breve E)]
    [IsScalarTower E M (Breve E)] [IsScalarTower M (Breve E) L] (b : WithConv (H →ₐ[E] Breve E)) :
    torusKottwitzHom (L := L) hsplit b =
      .ofAdd (Coinvariants.mk _
        (cocharacterOfPoint hsplit (valuation (Breve E)).normalizedValuation b).toAdd) :=
  kottwitzHom_eq_ofAdd_mk_cocharacterOfPoint hsplit _ _ b

/-- **The Kottwitz homomorphism is surjective.** -/
theorem torusKottwitzHom_surjective : Surjective (torusKottwitzHom (L := L) hsplit) :=
  kottwitzHom_surjective hsplit _ (Valuation.normalizedValuation_surjective _)

/-- **The kernel of the Kottwitz homomorphism.** A point `b` of `T(Breve E)` lies in the kernel of
`κ_T` exactly when it is the norm of a point `t` of `T(L)` such that `v(N(χ(t))) = 0` for every
character `χ` over `M`, that is, such that every `χ(t)` is a unit of the valuation ring of `L`. -/
theorem torusKottwitzHom_eq_one_iff {b : WithConv (H →ₐ[E] Breve E)} :
    torusKottwitzHom (L := L) hsplit b = 1 ↔ ∃ t : WithConv (H →ₐ[E] L),
      cocharacterOfPoint hsplit
          ((valuation (Breve E)).normalizedValuation.comp (Algebra.normUnits (Breve E))) t = 1 ∧
        galoisNorm (Breve E) t = b :=
  kottwitzHom_eq_one_iff hsplit _ (Valuation.normalizedValuation_surjective _)

/-- **The Kottwitz homomorphism on characters defined over `Breve E`.** Let `χ` be a character
over `M` which is fixed by `Gal(L/Breve E)`, and let `u` be the value of `χ` at a point `b` of
`T(Breve E)`, which exists by `exists_splitPointsMulEquiv_mapValue_toAlgHom_eq_algebraMap`. Every
cocharacter that represents `κ_T(b)` pairs with `χ` to `v(u)`. -/
theorem apply_ofMul_eq_toAdd_of_torusKottwitzHom_eq {b : WithConv (H →ₐ[E] Breve E)}
    {l : CocharacterGroup E M H}
    (hl : torusKottwitzHom (L := L) hsplit b = .ofAdd (Coinvariants.mk _ l))
    {χ : CharacterGroup E M H}
    (hχ : ∀ γ : Gal(L/Breve E), restrictRestrictAlgEquivMapHom E M (Breve E) L γ • χ = χ)
    {u : (Breve E)ˣ} (hu : (splitPointsMulEquiv L hsplit
      (AlgHom.mapValue (IsScalarTower.toAlgHom E (Breve E) L) b) χ : L) =
        algebraMap (Breve E) L u) :
    l (.ofMul χ) = ((valuation (Breve E)).normalizedValuation u).toAdd :=
  apply_ofMul_eq_toAdd_of_kottwitzHom_eq hsplit _ _ hl hχ hu

/-- **Characters defined over `Breve E` have valuation zero on the kernel of the Kottwitz
homomorphism.** If `κ_T(b) = 1`, then every character over `M` which is fixed by `Gal(L/Breve E)`
takes a unit of the valuation ring as its value at `b`. -/
theorem normalizedValuation_eq_one_of_torusKottwitzHom_eq_one {b : WithConv (H →ₐ[E] Breve E)}
    (hb : torusKottwitzHom (L := L) hsplit b = 1) {χ : CharacterGroup E M H}
    (hχ : ∀ γ : Gal(L/Breve E), restrictRestrictAlgEquivMapHom E M (Breve E) L γ • χ = χ)
    {u : (Breve E)ˣ} (hu : (splitPointsMulEquiv L hsplit
      (AlgHom.mapValue (IsScalarTower.toAlgHom E (Breve E) L) b) χ : L) =
        algebraMap (Breve E) L u) :
    (valuation (Breve E)).normalizedValuation u = 1 :=
  eq_one_of_kottwitzHom_eq_one hsplit _ _ hb hχ hu

/-- **Compatibility with the Frobenius.** Let `φ` extend the Frobenius `σ` of `Breve E` to `L`. If
`b` is the norm of a point `t` of `T(L)`, then `κ_T(σ(b))` is the class of the image under `φ` of
the cocharacter of `t`. -/
theorem torusKottwitzHom_mapValue_frobenius_galoisNorm {φ : L ≃ₐ[E] L}
    (hφ : ∀ x, φ (algebraMap (Breve E) L x) = algebraMap (Breve E) L (frobenius E x))
    (t : WithConv (H →ₐ[E] L)) :
    torusKottwitzHom (L := L) hsplit
        (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) (galoisNorm (Breve E) t)) =
      .ofAdd (Coinvariants.mk _ (cocharacterRepresentation E M H (AlgEquiv.restrictNormalHom M φ)
        (cocharacterOfPoint hsplit ((valuation (Breve E)).normalizedValuation.comp
          (Algebra.normUnits (Breve E))) t).toAdd)) :=
  kottwitzHom_mapValue_galoisNorm hsplit _ _ hφ normalizedValuation_comp_frobenius t

/-- **Compatibility with the Frobenius, for an arbitrary point.** Let `φ` extend the Frobenius `σ`
of `Breve E` to `L`. If the cocharacter `λ` represents `κ_T(b)`, then its image under `φ` represents
`κ_T(σ(b))`. -/
theorem torusKottwitzHom_mapValue_frobenius {φ : L ≃ₐ[E] L}
    (hφ : ∀ x, φ (algebraMap (Breve E) L x) = algebraMap (Breve E) L (frobenius E x))
    {b : WithConv (H →ₐ[E] Breve E)} {l : CocharacterGroup E M H}
    (hl : torusKottwitzHom (L := L) hsplit b = .ofAdd (Coinvariants.mk _ l)) :
    torusKottwitzHom (L := L) hsplit
        (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) b) =
      .ofAdd (Coinvariants.mk _
        (cocharacterRepresentation E M H (AlgEquiv.restrictNormalHom M φ) l)) :=
  kottwitzHom_mapValue hsplit _ _ hφ normalizedValuation_comp_frobenius hl

/-- **Kottwitz's isomorphism for `B(T)` is induced by `κ_T`.** The isomorphism
`torusNormKottwitzMulEquiv` sends the class of `b` in `B(T)` to the image of `κ_T(b)` under the map
from the coinvariants of `Gal(L/Breve E)` to those of `Gal(M/E)`. -/
theorem torusNormKottwitzMulEquiv_mk [FiniteDimensional E M]
    (hφ : ∃ φ : L ≃ₐ[E] L,
      ∀ x, φ (algebraMap (Breve E) L x) = algebraMap (Breve E) L (frobenius E x))
    (b : WithConv (H →ₐ[E] Breve E)) :
    torusNormKottwitzMulEquiv hsplit hφ (.mk _ b) =
      .ofAdd (Coinvariants.compMap (cocharacterRepresentation E M H)
        (restrictRestrictAlgEquivMapHom E M (Breve E) L) rfl
          (torusKottwitzHom hsplit b).toAdd) := by
  obtain ⟨t, rfl⟩ := galoisNorm_surjective hsplit
    (fun F ↦ norm_surjective_of_isAlgClosed_residueField_of_tower 𝒪[Breve E] (Breve E) F L) b
  rw [torusNormKottwitzMulEquiv_mk_galoisNorm, torusKottwitzHom_galoisNorm, toAdd_ofAdd,
    Coinvariants.compMap_mk]

/-- **Independence of the auxiliary extension.** If the finite Galois extension `L` of `Breve E` is
replaced by a larger one `L'`, compatibly with the embeddings of `M`, the Kottwitz homomorphism for
`L'` followed by the isomorphism of the coinvariants of `Gal(L'/Breve E)` with those of
`Gal(L/Breve E)` is the Kottwitz homomorphism for `L`. -/
theorem compMap_torusKottwitzHom_of_tower {L' : Type u} [Field L'] [Algebra E L']
    [Algebra (Breve E) L'] [IsScalarTower E (Breve E) L'] [FiniteDimensional (Breve E) L']
    [IsGalois (Breve E) L'] [Algebra M L'] [IsScalarTower E M L'] [Algebra L L']
    [IsScalarTower (Breve E) L L'] [IsScalarTower M L L'] (b : WithConv (H →ₐ[E] Breve E)) :
    Coinvariants.compMap
        ((cocharacterRepresentation E M H).comp (restrictRestrictAlgEquivMapHom E M (Breve E) L))
        (AlgEquiv.restrictNormalHom (F := Breve E) (K₁ := L') L)
        (by rw [MonoidHom.comp_assoc, restrictRestrictAlgEquivMapHom_comp_restrictNormalHom])
        (torusKottwitzHom (L := L') hsplit b).toAdd =
      (torusKottwitzHom (L := L) hsplit b).toAdd :=
  compMap_kottwitzHom_of_tower hsplit _ _ _ b

/-- **Naturality in the torus.** For a morphism `ψ : H →ₐc[E] H'` of coordinate rings, that is, a
homomorphism of tori from `Spec H'` to `Spec H`, the Kottwitz homomorphisms carry the induced map
`T'(Breve E) → T(Breve E)` to the map on coinvariants induced by the map on cocharacters. -/
theorem torusKottwitzHom_mapDomain {H' : Type u} [CommRing H'] [HopfAlgebra E H']
    [Coalgebra.IsCocomm E H'] [Group.FG (CharacterGroup E M H')]
    [IsMulTorsionFree (CharacterGroup E M H')] (hsplit' : SplitsOver E M H') (ψ : H →ₐc[E] H')
    (b : WithConv (H' →ₐ[E] Breve E)) :
    torusKottwitzHom (L := L) hsplit (BialgHom.mapDomain ψ b) =
      .ofAdd (Coinvariants.map _ _
        ((cocharacterIntertwiningMap M ψ).res (restrictRestrictAlgEquivMapHom E M (Breve E) L))
        (torusKottwitzHom hsplit' b).toAdd) :=
  kottwitzHom_mapDomain hsplit _ _ hsplit' ψ b

end TauCeti.MaxUnramifiedCompletion
