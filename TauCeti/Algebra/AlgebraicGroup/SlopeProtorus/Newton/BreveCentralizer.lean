/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Existence

/-!
# The central Newton morphism over the completed maximal unramified extension

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` the arithmetic Frobenius of `Breve E`, and `G` an affine group over `E`, not
necessarily of finite type. The `σ`-centralizer of `b ∈ G(Breve E)` is the functor
`J_b(A) = {g ∈ G(A ⊗[E] Breve E) | b σ(g) = g b}` on commutative `E`-algebras.

The Newton morphism `ν_b : D → G` is defined over `Breve E` for every `b`
(`TauCeti.MaxUnramifiedCompletion.newtonHom`). This file specializes the general construction of
`TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Centralizer` to this case. It gives the
homomorphism `D → J_b` over `E` that descends `ν_b`, on points and with central image, for every
`b`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.newtonCentralizerHom A b`: the homomorphism `D(A) → J_b(A)`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.newtonCentralizerHom_mem_center`: its image is central.
* `TauCeti.MaxUnramifiedCompletion.mapValue_map_newtonCentralizerHom`: it is natural in `A`.
* `TauCeti.MaxUnramifiedCompletion.mapValue_productMap_newtonCentralizerHom`: it descends `ν_b`.
* `TauCeti.MaxUnramifiedCompletion.mapDomain_newtonCentralizerHom`: it is functorial in `G`.
* `TauCeti.MaxUnramifiedCompletion.fixedSubgroupConjEquiv_newtonCentralizerHom`: it is compatible
  with the isomorphism `J_b ≃ J_{g b σ(g)⁻¹}`.
* `TauCeti.MaxUnramifiedCompletion.newtonCentralizerHom_one`: it is trivial for `b = 1`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition V.3.6.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.
-/

public section

open Algebra.TensorProduct Multiplicative ValuativeRel WithConv
open AlgHom (mapValue)
open scoped TensorProduct

namespace TauCeti

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : Type*} [CommSemiring H] [HopfAlgebra E H]
  {A A' : Type*} [CommSemiring A] [Algebra E A] [CommSemiring A'] [Algebra E A']

namespace MaxUnramifiedCompletion

/-- The map from `G(Breve E)` to the points with values in `A ⊗[E] Breve E`. -/
local notation "incl[" E ", " A "]" =>
  mapValue (R := E) (H := H) (includeRight : Breve E →ₐ[E] A ⊗[E] Breve E)

/-- The action of the Frobenius on the points with values in `A ⊗[E] Breve E`. -/
local notation "frob[" E ", " A "]" =>
  mapValue (R := E) (H := H) (map (AlgHom.id E A) (frobenius E : Breve E →ₐ[E] Breve E))

/-- The group of points with values in `A` of the `σ`-centralizer of `b`: the points `g` of `G` with
values in `A ⊗[E] Breve E` such that `b σ(g) = g b`. -/
local notation "J[" E ", " b ", " A "]" =>
  fixedSubgroup (MonoidHom.comp (MulAut.conj (incl[E, A] b) : _ →* _) frob[E, A])

variable (A) in
/-- **The central Newton morphism of the `σ`-centralizer** of `b ∈ G(Breve E)`, on points: the
homomorphism `D(A) → J_b(A)` given by the Newton morphism `ν_b`, for a commutative `E`-algebra `A`.
Here `J_b(A) = {g ∈ G(A ⊗[E] Breve E) | b σ(g) = g b}`. -/
noncomputable def newtonCentralizerHom (b : WithConv (H →ₐ[E] Breve E)) :
    WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] A) →* J[E, b, A] :=
  haveI hπ := (IsDiscreteValuationRing.exists_irreducible 𝒪[E]).choose_spec
  SlopeProtorus.newtonCentralizerHom (L := Breve E) A hπ.algebraMap_breve_ne_zero
    (AlgHomClass.commutes _ _)
    (isInternal_slopeSpace_semilinearEndOfPoint hπ H b)

variable (b : WithConv (H →ₐ[E] Breve E))

/-- The underlying point of `newtonCentralizerHom` is the value of `ν_b` at `z`. In particular it
does not depend on a uniformizer. -/
@[simp]
theorem coe_newtonCentralizerHom_apply
    (z : WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] A)) :
    (newtonCentralizerHom A b z : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      DiagonalizableGroup.pointsHomOfBaseChange (L := Breve E) (newtonHom (E := E) b)
        (includeRight : Breve E →ₐ[E] A ⊗[E] Breve E)
        (mapValue (includeLeft : A →ₐ[E] A ⊗[E] Breve E) z) := by
  rw [newtonCentralizerHom, SlopeProtorus.coe_newtonCentralizerHom_apply,
    newtonHom_eq_of_irreducible b
      (IsDiscreteValuationRing.exists_irreducible 𝒪[E]).choose_spec]

/-- For a representation `V` of `G` and a uniformizer `π` of `E`, the value of
`newtonCentralizerHom` at `z` acts on the image in `(A ⊗[E] Breve E) ⊗[E] V` of a vector of slope
`q` by the scalar `z([q])`. -/
theorem endOfPoint_newtonCentralizerHom {π : 𝒪[E]} (hπ : Irreducible π) {V : Type*}
    [AddCommMonoid V] [Module E V] [Comodule E H V]
    (z : WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] A)) {q : ℚ} {v : Breve E ⊗[E] V}
    (hv : v ∈ (Comodule.semilinearEndOfPoint V (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace
      (algebraMap E (Breve E) π) q) :
    Comodule.endOfPoint V
        (newtonCentralizerHom A b z : WithConv (H →ₐ[E] A ⊗[E] Breve E)).ofConv
        ((includeRight : Breve E →ₐ[E] A ⊗[E] Breve E).toLinearMap.rTensor V v) =
      (z.ofConv (MonoidAlgebra.single (ofAdd q) 1) ⊗ₜ[E] (1 : Breve E)) •
        (includeRight : Breve E →ₐ[E] A ⊗[E] Breve E).toLinearMap.rTensor V v := by
  rw [← weightSpace_newtonHom b hπ] at hv
  rw [coe_newtonCentralizerHom_apply,
    DiagonalizableGroup.endOfPoint_pointsHomOfBaseChange_rTensor (L := Breve E) _ _ _ hv]
  simp

/-- **The image of `D(A) → J_b(A)` is central**: the values of `ν_b` commute with `J_b(A)`. -/
theorem newtonCentralizerHom_mem_center
    (z : WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] A)) :
    newtonCentralizerHom A b z ∈ Subgroup.center J[E, b, A] :=
  SlopeProtorus.newtonCentralizerHom_mem_center (L := Breve E) _ _ _ z

/-- **Naturality in `A`** of the homomorphism `D(A) → J_b(A)`. -/
theorem mapValue_map_newtonCentralizerHom (f : A →ₐ[E] A')
    (z : WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] A)) :
    mapValue (map f (AlgHom.id E (Breve E)))
        (newtonCentralizerHom A b z : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      newtonCentralizerHom A' b (mapValue f z) :=
  SlopeProtorus.mapValue_map_newtonCentralizerHom (L := Breve E) _ _ _ f z

/-- **The homomorphism `D → J_b` descends `ν_b`**: for a `Breve E`-algebra `B`, its composite with
the homomorphism `J_b(B) → G(B)` given by the multiplication `B ⊗[E] Breve E → B` is `ν_b` on
points. -/
theorem mapValue_productMap_newtonCentralizerHom {B : Type*} [CommSemiring B] [Algebra E B]
    [Algebra (Breve E) B] [IsScalarTower E (Breve E) B]
    (z : WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] B)) :
    mapValue (productMap (AlgHom.id E B) (IsScalarTower.toAlgHom E (Breve E) B))
        (newtonCentralizerHom B b z : WithConv (H →ₐ[E] B ⊗[E] Breve E)) =
      (AlgHom.baseChangePointsMulEquiv (K := Breve E)).symm
        (BialgHom.mapDomain (newtonHom (E := E) b)
          ((DiagonalizableGroup.pointsMulEquiv (R := Breve E)).symm
            (DiagonalizableGroup.pointsMulEquiv (R := E) z))) := by
  rw [newtonHom_eq_of_irreducible b
    (IsDiscreteValuationRing.exists_irreducible 𝒪[E]).choose_spec]
  exact SlopeProtorus.mapValue_productMap_newtonCentralizerHom (L := Breve E) _ _ _ z

/-- **Functoriality in the group**: a homomorphism `G → G'`, given by a morphism `f` of coordinate
rings, carries the homomorphism `D → J_b` to the one for the image of `b` in `G'(Breve E)`. -/
theorem mapDomain_newtonCentralizerHom {H' : Type*} [CommSemiring H'] [HopfAlgebra E H']
    (f : H' →ₐc[E] H) (z : WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] A)) :
    BialgHom.mapDomain f
        (newtonCentralizerHom A b z : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      newtonCentralizerHom A (BialgHom.mapDomain (A := Breve E) f b) z :=
  SlopeProtorus.mapDomain_newtonCentralizerHom (L := Breve E) _ _ _ f _ z

/-- **Transport under `σ`-conjugation**: the isomorphism `J_b(A) ≃ J_{g b σ(g)⁻¹}(A)` given by
conjugation with `g ∈ G(Breve E)` carries the homomorphism `D(A) → J_b(A)` to the one for
`g b σ(g)⁻¹`. So the homomorphism `D → J_b` depends only on the class of `b` in Kottwitz's set
`B(G)`, up to these isomorphisms. -/
theorem fixedSubgroupConjEquiv_newtonCentralizerHom (g : WithConv (H →ₐ[E] Breve E))
    (z : WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] A)) :
    (frob[E, A].fixedSubgroupConjEquiv (incl[E, A] b) (incl[E, A] g)
        (newtonCentralizerHom A b z) : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      newtonCentralizerHom A
        (g * b * (mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹) z :=
  SlopeProtorus.fixedSubgroupConjEquiv_newtonCentralizerHom (L := Breve E) _ _ _ g _ z

/-- For `b = 1` the homomorphism `D → J_b` is trivial. -/
@[simp]
theorem newtonCentralizerHom_one :
    newtonCentralizerHom A (1 : WithConv (H →ₐ[E] Breve E)) = 1 :=
  SlopeProtorus.newtonCentralizerHom_one (L := Breve E) _ _ _

end MaxUnramifiedCompletion

end TauCeti
