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
`b`. It also gives the homomorphism `𝔾ₘ → J_b` that descends a multiple `r ν_b` which is a
cocharacter `l`. Its value at a uniformizer `π` of `E` is the central element `(r ν_b)(π)` of
`J_b(E)`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.newtonCentralizerHom A b`: the homomorphism `D(A) → J_b(A)`.
* `TauCeti.MaxUnramifiedCompletion.cocharacterCentralizerHom A b hl`: the homomorphism
  `Aˣ → J_b(A)` given by a cocharacter `l = r ν_b`.
* `TauCeti.MaxUnramifiedCompletion.newtonCentralizerNatTrans` and
  `TauCeti.MaxUnramifiedCompletion.cocharacterCentralizerNatTrans`: these homomorphisms as natural
  transformations of functors of `A`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.newtonCentralizerHom_mem_center`: its image is central.
* `TauCeti.MaxUnramifiedCompletion.mapValue_map_newtonCentralizerHom`: it is natural in `A`.
* `TauCeti.MaxUnramifiedCompletion.mapValue_productMap_newtonCentralizerHom`: it descends `ν_b`.
* `TauCeti.MaxUnramifiedCompletion.mapDomain_newtonCentralizerHom`: it is functorial in `G`.
* `TauCeti.MaxUnramifiedCompletion.twistedCentralizerBaseChangeCongr_newtonCentralizerHom`:
  it is compatible
  with the isomorphism `J_b ≃ J_{g b σ(g)⁻¹}`.
* `TauCeti.MaxUnramifiedCompletion.newtonCentralizerHom_one`: it is trivial for `b = 1`.
* The same results for `cocharacterCentralizerHom`, and
  `TauCeti.MaxUnramifiedCompletion.newtonCentralizerHom_pow`: the comparison of the two
  homomorphisms if `l = n ν_b`.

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

variable (A) in
/-- **The central Newton morphism of the `σ`-centralizer** of `b ∈ G(Breve E)`, on points: the
homomorphism `D(A) → J_b(A)` given by the Newton morphism `ν_b`, for a commutative `E`-algebra `A`.
Here `J_b(A) = {g ∈ G(A ⊗[E] Breve E) | b σ(g) = g b}`. -/
noncomputable def newtonCentralizerHom (b : WithConv (H →ₐ[E] Breve E)) :
    WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] A) →* AlgHom.twistedCentralizerBaseChange
      (frobenius E : Breve E →ₐ[E] Breve E) A b :=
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
    newtonCentralizerHom A b z ∈
      Subgroup.center (AlgHom.twistedCentralizerBaseChange
        (frobenius E : Breve E →ₐ[E] Breve E) A b) :=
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
theorem twistedCentralizerBaseChangeCongr_newtonCentralizerHom (g : WithConv (H →ₐ[E] Breve E))
    (z : WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] A)) :
    (AlgHom.twistedCentralizerBaseChangeCongr (frobenius E : Breve E →ₐ[E] Breve E) A g rfl
        (newtonCentralizerHom A b z) : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      newtonCentralizerHom A
        (g * b * (mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹) z :=
  SlopeProtorus.twistedCentralizerBaseChangeCongr_newtonCentralizerHom
    (L := Breve E) _ _ _ g _ z

/-- For `b = 1` the homomorphism `D → J_b` is trivial. -/
@[simp]
theorem newtonCentralizerHom_one :
    newtonCentralizerHom A (1 : WithConv (H →ₐ[E] Breve E)) = 1 :=
  SlopeProtorus.newtonCentralizerHom_one (L := Breve E) _ _ _

section Cocharacter

open SlopeProtorus (character scale)

variable {b} {r : ℚ} {l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)}
  (hl : (character (Breve E) 1).comp l = (scale (Breve E) r).comp (newtonHom b))

variable (A) in
/-- **The homomorphism to the `σ`-centralizer given by a cocharacter `l = r ν_b`**, on points: for
`b ∈ G(Breve E)` and a cocharacter `l` of `G` over `Breve E` which is a multiple `r ν_b`, this is
the homomorphism `Aˣ → J_b(A)` which sends `u` to `l(u)`, for a commutative `E`-algebra `A`. -/
noncomputable def cocharacterCentralizerHom : Aˣ →* AlgHom.twistedCentralizerBaseChange
      (frobenius E : Breve E →ₐ[E] Breve E) A b :=
  haveI hπ := (IsDiscreteValuationRing.exists_irreducible 𝒪[E]).choose_spec
  SlopeProtorus.cocharacterCentralizerHom (L := Breve E) A hπ.algebraMap_breve_ne_zero
    (AlgHomClass.commutes _ _) (isInternal_slopeSpace_semilinearEndOfPoint hπ H b)
    (newtonHom_eq_of_irreducible b hπ ▸ hl)

/-- The underlying point of `cocharacterCentralizerHom` is the value of `l` at `u`. Here `l` is
regarded as a homomorphism from the diagonalizable group with character group `ℤ`, and `u` as a
point of this group. -/
@[simp]
theorem coe_cocharacterCentralizerHom_apply (u : Aˣ) :
    (cocharacterCentralizerHom A hl u : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      DiagonalizableGroup.pointsHomOfBaseChange (L := Breve E)
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv (Breve E) (Breve E) ℤ).toBialgHom.comp l)
        (includeRight : Breve E →ₐ[E] A ⊗[E] Breve E)
        (mapValue (includeLeft : A →ₐ[E] A ⊗[E] Breve E) (Cocharacter.pointsHom A
          (AddMonoidAlgebra.toMultiplicativeBialgEquiv E E ℤ).symm.toBialgHom u)) :=
  SlopeProtorus.coe_cocharacterCentralizerHom_apply (L := Breve E) _ _ _ _ u

attribute [local instance] Comodule.baseChange in
/-- For a representation `V` of `G`, the value of `cocharacterCentralizerHom` at `u` acts on the
image in `(A ⊗[E] Breve E) ⊗[E] V` of a vector of weight `m` for `l` by the scalar `u ^ m`. -/
theorem endOfPoint_cocharacterCentralizerHom {V : Type*} [AddCommMonoid V] [Module E V]
    [Comodule E H V] (u : Aˣ) {m : ℤ} {v : Breve E ⊗[E] V}
    (hv : v ∈ BialgHom.cocharacterWeightSpace (R := Breve E) (H := Breve E ⊗[E] H) l
      (Breve E ⊗[E] V) m) :
    Comodule.endOfPoint V
        (cocharacterCentralizerHom A hl u : WithConv (H →ₐ[E] A ⊗[E] Breve E)).ofConv
        ((includeRight : Breve E →ₐ[E] A ⊗[E] Breve E).toLinearMap.rTensor V v) =
      (((u ^ m : Aˣ) : A) ⊗ₜ[E] (1 : Breve E)) •
        (includeRight : Breve E →ₐ[E] A ⊗[E] Breve E).toLinearMap.rTensor V v :=
  SlopeProtorus.endOfPoint_cocharacterCentralizerHom (L := Breve E) _ _ _ _ u hv

/-- **The values of the homomorphism `Aˣ → J_b(A)` given by `l = r ν_b` are central.** For `A = E`
and a uniformizer `π` of `E` this says that `(r ν_b)(π)` is central in `J_b(E)`. -/
theorem cocharacterCentralizerHom_mem_center (u : Aˣ) :
    cocharacterCentralizerHom A hl u ∈
      Subgroup.center (AlgHom.twistedCentralizerBaseChange
        (frobenius E : Breve E →ₐ[E] Breve E) A b) :=
  SlopeProtorus.cocharacterCentralizerHom_mem_center (L := Breve E) _ _ _ _ u

/-- **Naturality in `A`** of the homomorphism `Aˣ → J_b(A)`. -/
theorem mapValue_map_cocharacterCentralizerHom (f : A →ₐ[E] A') (u : Aˣ) :
    mapValue (map f (AlgHom.id E (Breve E)))
        (cocharacterCentralizerHom A hl u : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      cocharacterCentralizerHom A' hl (Units.map f.toMonoidHom u) :=
  SlopeProtorus.mapValue_map_cocharacterCentralizerHom (L := Breve E) _ _ _ _ f u

/-- Let `B` be a `Breve E`-algebra and let `ψ : A ⊗[E] Breve E → B` be a homomorphism which is the
structure map on `Breve E`. Then `ψ` carries the value of `cocharacterCentralizerHom` at `u` to the
value of `l` at the image of `u` in `Bˣ`. So the homomorphism `𝔾ₘ → J_b` descends `l`. -/
theorem mapValue_cocharacterCentralizerHom {B : Type*} [CommSemiring B] [Algebra E B]
    [Algebra (Breve E) B] [IsScalarTower E (Breve E) B] (ψ : A ⊗[E] Breve E →ₐ[E] B)
    (hψ : ψ.comp includeRight = IsScalarTower.toAlgHom E (Breve E) B) (u : Aˣ) :
    mapValue ψ (cocharacterCentralizerHom A hl u : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      (AlgHom.baseChangePointsMulEquiv (K := Breve E)).symm (Cocharacter.pointsHom B l
        (Units.map (ψ.comp (includeLeft : A →ₐ[E] A ⊗[E] Breve E)).toMonoidHom u)) :=
  SlopeProtorus.mapValue_cocharacterCentralizerHom (L := Breve E) _ _ _ _ ψ hψ u

/-- If `r ν_b` is the base change of a cocharacter `l₀` of `G` over `E`, then the homomorphism
`Aˣ → J_b(A) ⊆ G(A ⊗[E] Breve E)` sends `u` to the image of `l₀(u) ∈ G(A)`. -/
theorem coe_cocharacterCentralizerHom_baseChangeCocharacter {l₀ : H →ₐc[E] LaurentPolynomial E}
    (hl₀ : (character (Breve E) 1).comp (l₀.baseChangeCocharacter (Breve E)) =
      (scale (Breve E) r).comp (newtonHom b)) (u : Aˣ) :
    (cocharacterCentralizerHom A hl₀ u : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      mapValue (includeLeft : A →ₐ[E] A ⊗[E] Breve E) (Cocharacter.pointsHom A l₀ u) :=
  SlopeProtorus.coe_cocharacterCentralizerHom_baseChangeCocharacter (L := Breve E) _ _ _ _ u

/-- For `b = 1` the homomorphism `𝔾ₘ → J_b` given by `l = r ν_b` is trivial. -/
@[simp]
theorem cocharacterCentralizerHom_one
    (hl : (character (Breve E) 1).comp l =
      (scale (Breve E) r).comp (newtonHom (1 : WithConv (H →ₐ[E] Breve E)))) :
    cocharacterCentralizerHom A hl = 1 :=
  SlopeProtorus.cocharacterCentralizerHom_one (L := Breve E) _ _ _ _

/-- **Functoriality in the group**: a homomorphism `G → G'`, given by a morphism `f` of coordinate
rings, carries the homomorphism `𝔾ₘ → J_b` given by `l = r ν_b` to the one given by the cocharacter
`l' = r ν_{b'}`, for the image `b'` of `b` in `G'(Breve E)`. -/
theorem mapDomain_cocharacterCentralizerHom {H' : Type*} [CommSemiring H'] [HopfAlgebra E H']
    (f : H' →ₐc[E] H) {l' : Breve E ⊗[E] H' →ₐc[Breve E] LaurentPolynomial (Breve E)}
    (hl' : (character (Breve E) 1).comp l' =
      (scale (Breve E) r).comp (newtonHom (BialgHom.mapDomain (A := Breve E) f b))) (u : Aˣ) :
    BialgHom.mapDomain f
        (cocharacterCentralizerHom A hl u : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      cocharacterCentralizerHom A hl' u :=
  SlopeProtorus.mapDomain_cocharacterCentralizerHom (L := Breve E) _ _ _ _ f _ _ u

/-- **Transport under `σ`-conjugation**: the isomorphism `J_b(A) ≃ J_{b'}(A)` given by conjugation
with `g ∈ G(Breve E)`, for `b' = g b σ(g)⁻¹`, carries the homomorphism `Aˣ → J_b(A)` given by
`l = r ν_b` to the one given by the cocharacter `l' = r ν_{b'}`. -/
theorem twistedCentralizerBaseChangeCongr_cocharacterCentralizerHom (g : WithConv (H →ₐ[E] Breve E))
    {l' : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)}
    (hl' : (character (Breve E) 1).comp l' = (scale (Breve E) r).comp
      (newtonHom (g * b * (mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹))) (u : Aˣ) :
    (AlgHom.twistedCentralizerBaseChangeCongr (frobenius E : Breve E →ₐ[E] Breve E) A g rfl
        (cocharacterCentralizerHom A hl u) : WithConv (H →ₐ[E] A ⊗[E] Breve E)) =
      cocharacterCentralizerHom A hl' u :=
  SlopeProtorus.twistedCentralizerBaseChangeCongr_cocharacterCentralizerHom
    (L := Breve E) _ _ _ _ g _ _ u

/-- **Comparison of `ν_b` and `r ν_b` in `J_b`.** Let `l = r ν_b` for a rational number `r`. The
value of `D(A) → J_b(A)` at the multiple `r z` of `z` is the value of `Aˣ → J_b(A)` at `z([1])`, the
image of `z` under the character of `D` of slope `1`. -/
theorem newtonCentralizerHom_mapDomain_scale
    (z : WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] A)) :
    newtonCentralizerHom A b (BialgHom.mapDomain (scale E r) z) = cocharacterCentralizerHom A hl
      (DiagonalizableGroup.pointsMulEquiv (R := E) z (ofAdd 1)) :=
  SlopeProtorus.newtonCentralizerHom_mapDomain_scale (L := Breve E) _ _ _ _ z

/-- **Comparison of `ν_b` and `n ν_b` in `J_b`.** Let `l = n ν_b` for a natural number `n`. The
`n`-th power of the value of `D(A) → J_b(A)` at `z` is the value of `Aˣ → J_b(A)` at `z([1])`, the
image of `z` under the character of `D` of slope `1`. -/
theorem newtonCentralizerHom_pow {n : ℕ}
    (hl : (character (Breve E) 1).comp l = (scale (Breve E) n).comp (newtonHom b))
    (z : WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] A)) :
    newtonCentralizerHom A b z ^ n = cocharacterCentralizerHom A hl
      (DiagonalizableGroup.pointsMulEquiv (R := E) z (ofAdd 1)) :=
  SlopeProtorus.newtonCentralizerHom_pow (L := Breve E) _ _ _ _ z

end Cocharacter

end MaxUnramifiedCompletion

end TauCeti

/-! ### The natural transformations to `J_b` -/

namespace TauCeti.MaxUnramifiedCompletion

open CategoryTheory
open _root_.AlgHom (twistedCentralizerFunctor)
open SlopeProtorus (character scale)

universe u w

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommSemiring H] [HopfAlgebra E H]

/-- The homomorphisms `D(A) → J_b(A)` given by `ν_b`, as a natural transformation of functors on
commutative `E`-algebras `A`. -/
noncomputable def newtonCentralizerNatTrans (b : WithConv (H →ₐ[E] Breve E)) :
    HopfAlgebra.pointsFunctor (R := E) (H := SlopeProtorus.CoordinateRing E) ⟶
      twistedCentralizerFunctor.{u, u, w} (frobenius E : Breve E →ₐ[E] Breve E) b where
  app A := GrpCat.ofHom (newtonCentralizerHom A b)
  -- `GrpCat.comp_apply` does not rewrite here, because the values of the two functors are groups of
  -- points only after unfolding the functors. The term below is checked by unfolding them.
  naturality _ _ φ := GrpCat.ext fun z ↦ Subtype.ext <|
    ((mapValue_map_newtonCentralizerHom b φ.hom z).symm.trans
      (AlgHom.coe_twistedCentralizerFunctor_map_apply _ b φ (newtonCentralizerHom _ b z)).symm)

/-- The component of `newtonCentralizerNatTrans` at `A` is `newtonCentralizerHom A b`. -/
@[simp]
theorem newtonCentralizerNatTrans_app (b : WithConv (H →ₐ[E] Breve E)) (A : CommAlgCat.{w} E) :
    (newtonCentralizerNatTrans b).app A = GrpCat.ofHom (newtonCentralizerHom A b) := (rfl)

variable {b : WithConv (H →ₐ[E] Breve E)} {r : ℚ}
  {l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)}
  (hl : (character (Breve E) 1).comp l = (scale (Breve E) r).comp (newtonHom b))

/-- The homomorphisms `Aˣ → J_b(A)` given by a cocharacter `l = r ν_b`, as a natural transformation
of functors on commutative `E`-algebras `A`. -/
noncomputable def cocharacterCentralizerNatTrans :
    HopfAlgebra.pointsFunctor (R := E) (H := LaurentPolynomial E) ⟶
      twistedCentralizerFunctor.{u, u, w} (frobenius E : Breve E →ₐ[E] Breve E) b where
  app A := GrpCat.ofHom ((cocharacterCentralizerHom A hl).comp
    (MultiplicativeGroup.pointsMulEquiv (R := E) (A := A)).toMonoidHom)
  -- As for `newtonCentralizerNatTrans`, the term is checked by unfolding the two functors.
  naturality _ B φ := GrpCat.ext fun z ↦ Subtype.ext <|
    (congrArg (fun u ↦ (cocharacterCentralizerHom B hl u).val)
      (MultiplicativeGroup.pointsMulEquiv_mapValue φ.hom z)).trans <|
    ((mapValue_map_cocharacterCentralizerHom hl φ.hom _).symm.trans
      (AlgHom.coe_twistedCentralizerFunctor_map_apply _ b φ
        (cocharacterCentralizerHom _ hl _)).symm)

/-- The component of `cocharacterCentralizerNatTrans` at `A` is `cocharacterCentralizerHom A hl`,
for the identification of the `A`-points of `𝔾ₘ` with `Aˣ`. -/
@[simp]
theorem cocharacterCentralizerNatTrans_app (A : CommAlgCat.{w} E) :
    (cocharacterCentralizerNatTrans hl).app A = GrpCat.ofHom ((cocharacterCentralizerHom A hl).comp
      (MultiplicativeGroup.pointsMulEquiv (R := E) (A := A)).toMonoidHom) := (rfl)

end TauCeti.MaxUnramifiedCompletion
