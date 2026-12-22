/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# The left regular comodule of a Hopf algebra

A Hopf algebra `H` is a right comodule over itself in a second way, besides the regular
comodule `TauCeti.Comodule.instSelf` given by the comultiplication. The *left regular* coaction
is

```text
f ↦ ∑ f₍₂₎ ⊗ S(f₍₁₎),
```

the comultiplication followed by the swap of the tensor factors and the antipode on the
coefficient factor. On points it is left translation by the inverse: a point `g` sends a
function `f` to `x ↦ f(g⁻¹ x)`, whereas the regular comodule is right translation
`x ↦ f(x g)`. Coassociativity is the statement that the antipode reverses comultiplication,
`TauCeti.HopfAlgebra.antipode_comul_antidistrib`.

Since left and right translations commute, this is the coaction for which the functions on a
homogeneous space `G/H`, the functions invariant under right translation by a subgroup, form
a subrepresentation. It is the natural target of the pullback of functions along an orbit map
`g ↦ g • v`.

## Main declarations

* `TauCeti.Comodule.leftRegularCoact`: the left regular coaction `f ↦ ∑ f₍₂₎ ⊗ S(f₍₁₎)`.
* `TauCeti.Comodule.leftRegular`: the left regular comodule structure on `H`.
* `TauCeti.Comodule.comul_antipode_eq_rTensor_leftRegularCoact` and
  `TauCeti.Comodule.leftRegularCoact_antipode`: the antipode intertwines the left regular coaction
  with the comultiplication, in both directions when `H` is commutative.
* `TauCeti.Comodule.leftRegularCoact_of_isGroupLikeElem`: the left regular coaction of a
  group-like element `a` is `a ⊗ S a`.
* `TauCeti.Comodule.Hom.antipodeOfLeftRegular` and `TauCeti.Comodule.Hom.antipodeToLeftRegular`:
  composition with the antipode turns comodule morphisms into the left regular comodule into
  morphisms into the regular comodule and, for commutative `H`, back; the two operations are then
  mutually inverse.
* `TauCeti.Comodule.leftRegularCoactAlgHom`: for commutative `H`, the coaction as an algebra
  homomorphism.
* `TauCeti.Comodule.rightTranslationHom`: for commutative `H`, right translation by a base-valued
  point, as an endomorphism of the left regular comodule.
* `TauCeti.Comodule.endOfPoint_leftRegular_tmul`: an algebra-valued point `g` acts by
  `a ⊗ f ↦ a • ∑ g(S f₍₁₎) ⊗ f₍₂₎`.
* `TauCeti.Comodule.lid_endOfPoint_leftRegular`: a base-valued point acts as left translation
  by its inverse.
* `TauCeti.Comodule.lid_endOfPoint_regular`: on the regular comodule, a base-valued point acts
  as right translation.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.7.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

universe u v

noncomputable section

section Coaction

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

variable (R H) in
/-- The left regular coaction of a Hopf algebra on itself, `f ↦ ∑ f₍₂₎ ⊗ S(f₍₁₎)`. On points
it is left translation by the inverse point (`lid_endOfPoint_leftRegular`). -/
def leftRegularCoact : H →ₗ[R] H ⊗[R] H :=
  (HopfAlgebra.antipode R).lTensor H ∘ₗ (TensorProduct.comm R H H).toLinearMap ∘ₗ
    Coalgebra.comul

/-- The left regular coaction of `f` is `∑ f₍₂₎ ⊗ S(f₍₁₎)`. -/
theorem leftRegularCoact_apply (f : H) :
    leftRegularCoact R H f =
      (HopfAlgebra.antipode R).lTensor H (TensorProduct.comm R H H (Coalgebra.comul f)) := by
  simp [leftRegularCoact]

/-- The swap-and-antipode map `a ⊗ (b ⊗ c) ↦ c ⊗ (S b ⊗ S a)`, through which both sides of
the coassociativity law of `leftRegularCoact` factor. -/
private def reverseAntipode : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] (H ⊗[R] H) :=
  (TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) ∘ₗ
      (TensorProduct.comm R H H).toLinearMap).lTensor H ∘ₗ
    (TensorProduct.comm R (H ⊗[R] H) H).toLinearMap ∘ₗ
      (TensorProduct.assoc R H H H).symm.toLinearMap

private theorem reverseAntipode_tmul (a b c : H) :
    reverseAntipode (R := R) (a ⊗ₜ (b ⊗ₜ c)) =
      c ⊗ₜ (HopfAlgebra.antipode R b ⊗ₜ HopfAlgebra.antipode R a) := by
  simp [reverseAntipode]

/-- The left regular coaction is coassociative. -/
theorem leftRegularCoact_coassoc :
    TensorProduct.assoc R H H H ∘ₗ (leftRegularCoact R H).rTensor H ∘ₗ leftRegularCoact R H =
      (Coalgebra.comul (R := R) (A := H)).lTensor H ∘ₗ leftRegularCoact R H := by
  -- Both sides are `reverseAntipode` applied to the two bracketings of the iterated
  -- comultiplication, which agree by coassociativity.
  have hleft : TensorProduct.assoc R H H H ∘ₗ (leftRegularCoact R H).rTensor H ∘ₗ
      leftRegularCoact R H = reverseAntipode ∘ₗ (Coalgebra.comul (R := R) (A := H)).lTensor H ∘ₗ
        Coalgebra.comul := by
    rw [leftRegularCoact]
    simp only [← LinearMap.comp_assoc]
    congr 1
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    induction Coalgebra.comul (R := R) b using TensorProduct.inductionOn with
    | tmul x y => simp [reverseAntipode_tmul]
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
  have hright : (Coalgebra.comul (R := R) (A := H)).lTensor H ∘ₗ leftRegularCoact R H =
      reverseAntipode ∘ₗ (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := H)).rTensor H ∘ₗ Coalgebra.comul := by
    rw [leftRegularCoact]
    simp only [← LinearMap.comp_assoc]
    congr 1
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply]
    induction Coalgebra.comul (R := R) a using TensorProduct.inductionOn with
    | tmul x y => simp [reverseAntipode_tmul]
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
  rw [hleft, hright, ← Coalgebra.coassoc]

/-- The counit law of the left regular coaction. -/
theorem lTensor_counit_comp_leftRegularCoact :
    (Coalgebra.counit (R := R) (A := H)).lTensor H ∘ₗ leftRegularCoact R H =
      (TensorProduct.mk R H R).flip 1 := by
  -- Applying `id ⊗ ε` to `∑ f₍₂₎ ⊗ S(f₍₁₎)` swaps the counit law `∑ ε(f₍₁₎) ⊗ f₍₂₎ = 1 ⊗ f`.
  ext f
  calc _ = TensorProduct.comm R R H (Coalgebra.counit.rTensor H (Coalgebra.comul f)) := by
        rw [LinearMap.comp_apply, leftRegularCoact_apply]
        induction Coalgebra.comul (R := R) f using TensorProduct.inductionOn with
        | tmul x y => simp
        | add x y hx hy => simp only [map_add, hx, hy]
    _ = _ := by simp

/-- The antipode intertwines the left regular coaction with the comultiplication:
`Δ(S f) = ∑ S f₍₂₎ ⊗ S f₍₁₎` is the antipode applied to the first factor of the left regular
coaction of `f`. On points, inversion turns left translation by the inverse into right
translation. -/
theorem comul_antipode_eq_rTensor_leftRegularCoact (f : H) :
    Coalgebra.comul (HopfAlgebra.antipode R f) =
      (HopfAlgebra.antipode R).rTensor H (leftRegularCoact R H f) := by
  rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, leftRegularCoact_apply,
    ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]

/-- The left regular coaction of a group-like element `a` is `a ⊗ S a`: the function `a` has
weight `a⁻¹` under left translation by the inverse. -/
theorem leftRegularCoact_of_isGroupLikeElem {a : H} (ha : IsGroupLikeElem R a) :
    leftRegularCoact R H a = a ⊗ₜ[R] HopfAlgebra.antipode R a := by
  rw [leftRegularCoact_apply, ha.comul_eq_tmul_self, TensorProduct.comm_tmul,
    LinearMap.lTensor_tmul]

variable (R H) in
/-- The left regular comodule structure on a Hopf algebra, with coaction
`f ↦ ∑ f₍₂₎ ⊗ S(f₍₁₎)`.

This is deliberately not a global instance: `H` is already a comodule over itself through the
regular comodule `instSelf`. Downstream code should select it explicitly, typically as a local
instance. -/
@[instance_reducible]
def leftRegular : Comodule R H H where
  coact := leftRegularCoact R H
  coassoc := leftRegularCoact_coassoc
  lTensor_counit_comp_coact := lTensor_counit_comp_leftRegularCoact

/-- The coaction of the left regular comodule is `leftRegularCoact`. -/
@[simp]
theorem leftRegular_coact :
    letI := leftRegular R H
    coact (R := R) (C := H) (M := H) = leftRegularCoact R H := (rfl)

section AntipodeHom

variable {M : Type*} [AddCommMonoid M] [Module R M] [Comodule R H M]

/-- **The antipode, from the left regular comodule to the regular comodule.** Composing a
comodule morphism `g` into the left regular comodule with the antipode gives a comodule morphism
into the regular comodule: on points, inversion turns left translation by the inverse into right
translation.

The regular and the left regular comodule are two structures on the type `H`, so the antipode is
packaged as an operation on morphisms into `H` and not as a morphism from `H` to `H`, whose
statement would carry both instances on one type. -/
def Hom.antipodeOfLeftRegular (g : letI := leftRegular R H; Hom R H M H) : Hom R H M H where
  toLinearMap := HopfAlgebra.antipode R ∘ₗ (letI := leftRegular R H; g.toLinearMap)
  map_coact := by
    -- `Δ (S (g m)) = (S ⊗ id) (ρ (g m))` for the left regular coaction `ρ`, and `g` commutes
    -- with the coactions.
    ext m
    have hg : TensorProduct.map (letI := leftRegular R H; g.toLinearMap) LinearMap.id
        (coact (R := R) (C := H) m) =
        leftRegularCoact R H ((letI := leftRegular R H; g.toLinearMap) m) := by
      let _ := leftRegular R H
      rw [← leftRegular_coact]
      exact g.map_coact_apply m
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, instSelf_coact,
      comul_antipode_eq_rTensor_leftRegularCoact, ← hg, LinearMap.rTensor_def,
      TensorProduct.map_map, LinearMap.id_comp]

/-- The underlying linear map of `Hom.antipodeOfLeftRegular` is the composite with the
antipode. -/
@[simp]
theorem Hom.antipodeOfLeftRegular_toLinearMap (g : letI := leftRegular R H; Hom R H M H) :
    g.antipodeOfLeftRegular.toLinearMap =
      HopfAlgebra.antipode R ∘ₗ (letI := leftRegular R H; g.toLinearMap) := (rfl)

/-- The morphism `Hom.antipodeOfLeftRegular` applies the antipode to the values of `g`. -/
@[simp]
theorem Hom.antipodeOfLeftRegular_apply (g : letI := leftRegular R H; Hom R H M H) (m : M) :
    g.antipodeOfLeftRegular m = HopfAlgebra.antipode R (g m) := (rfl)

end AntipodeHom

end Coaction

section Commutative

variable {R : Type u} {H : Type v} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]

variable (R H) in
/-- For a commutative Hopf algebra the antipode is multiplicative, so the left regular
coaction is an algebra homomorphism. -/
def leftRegularCoactAlgHom : H →ₐ[R] H ⊗[R] H :=
  (Algebra.TensorProduct.map (AlgHom.id R H) (HopfAlgebra.antipodeAlgHom R H)).comp
    ((Algebra.TensorProduct.comm R H H).toAlgHom.comp (Bialgebra.comulAlgHom R H))

/-- The underlying linear map of `leftRegularCoactAlgHom` is the left regular coaction. -/
@[simp]
theorem toLinearMap_leftRegularCoactAlgHom :
    (leftRegularCoactAlgHom R H).toLinearMap = leftRegularCoact R H := by
  apply LinearMap.ext
  intro f
  simp only [leftRegularCoactAlgHom, leftRegularCoact, AlgHom.toLinearMap_apply,
    AlgHom.comp_apply, LinearMap.comp_apply, Bialgebra.comulAlgHom_apply, AlgEquiv.coe_toAlgHom,
    LinearEquiv.coe_toLinearMap]
  induction Coalgebra.comul (R := R) f using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The algebra homomorphism `leftRegularCoactAlgHom` applies as the left regular coaction. -/
@[simp]
theorem leftRegularCoactAlgHom_apply (f : H) :
    leftRegularCoactAlgHom R H f = leftRegularCoact R H f := by
  rw [← AlgHom.toLinearMap_apply, toLinearMap_leftRegularCoactAlgHom]

/-- In a commutative Hopf algebra the antipode also intertwines the comultiplication with the
left regular coaction: the left regular coaction of `S f` is `∑ S f₍₁₎ ⊗ f₍₂₎`. On points,
inversion turns right translation into left translation by the inverse. -/
theorem leftRegularCoact_antipode (f : H) :
    leftRegularCoact R H (HopfAlgebra.antipode R f) =
      (HopfAlgebra.antipode R).rTensor H (Coalgebra.comul f) := by
  rw [leftRegularCoact_apply, TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply]
  induction Coalgebra.comul (R := R) f using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

section AntipodeHom

variable {M : Type*} [AddCommMonoid M] [Module R M] [Comodule R H M]

/-- **The antipode, from the regular comodule to the left regular comodule.** For a commutative
Hopf algebra, composing a comodule morphism `g` into the regular comodule with the antipode gives
a comodule morphism into the left regular comodule: on points, inversion turns right translation
into left translation by the inverse. It is inverse to `Hom.antipodeOfLeftRegular`.

The target is `H` with the left regular structure, so its instance is given explicitly. -/
def Hom.antipodeToLeftRegular (g : Hom R H M H) : letI := leftRegular R H; Hom R H M H :=
  @Hom.mk R H M H _ _ _ _ _ _ _ _ _ (leftRegular R H)
    (HopfAlgebra.antipode R ∘ₗ g.toLinearMap) <| by
    -- `ρ (S (g m)) = (S ⊗ id) (Δ (g m))` for the left regular coaction `ρ`, and `g` commutes
    -- with the coactions.
    ext m
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, leftRegular_coact,
      Hom.coe_toLinearMap, leftRegularCoact_antipode, ← instSelf_coact, ← g.map_coact_apply,
      LinearMap.rTensor_def, TensorProduct.map_map, LinearMap.id_comp]

/-- The underlying linear map of `Hom.antipodeToLeftRegular` is the composite with the
antipode. -/
@[simp]
theorem Hom.antipodeToLeftRegular_toLinearMap (g : Hom R H M H) :
    (letI := leftRegular R H; g.antipodeToLeftRegular.toLinearMap) =
      HopfAlgebra.antipode R ∘ₗ g.toLinearMap := (rfl)

/-- The morphism `Hom.antipodeToLeftRegular` applies the antipode to the values of `g`. -/
@[simp]
theorem Hom.antipodeToLeftRegular_apply (g : Hom R H M H) (m : M) :
    g.antipodeToLeftRegular m = HopfAlgebra.antipode R (g m) := (rfl)

/-- For a commutative Hopf algebra, composing with the antipode into the left regular comodule
and back recovers a morphism into the regular comodule. -/
@[simp]
theorem Hom.antipodeOfLeftRegular_antipodeToLeftRegular (g : Hom R H M H) :
    g.antipodeToLeftRegular.antipodeOfLeftRegular = g :=
  DFunLike.ext _ _ fun m ↦ by
    rw [antipodeOfLeftRegular_apply, antipodeToLeftRegular_apply,
      TauCeti.HopfAlgebra.antipode_antipode]

/-- For a commutative Hopf algebra, composing with the antipode into the regular comodule and
back recovers a morphism into the left regular comodule. -/
@[simp]
theorem Hom.antipodeToLeftRegular_antipodeOfLeftRegular
    (g : letI := leftRegular R H; Hom R H M H) :
    g.antipodeOfLeftRegular.antipodeToLeftRegular = g :=
  DFunLike.ext _ _ fun m ↦ by
    rw [antipodeToLeftRegular_apply, antipodeOfLeftRegular_apply,
      TauCeti.HopfAlgebra.antipode_antipode]

end AntipodeHom

/-- **Right translation is an endomorphism of the left regular comodule.** Right translation by
a point `g`, `(ρ_g f)(x) = f(x g)`, commutes with the left regular coaction
`(a • f)(x) = f(a⁻¹ x)`. -/
def rightTranslationHom (g : WithConv (H →ₐ[R] R)) :
    letI := leftRegular R H
    Hom R H H H :=
  letI := leftRegular R H
  { toLinearMap := (HopfAlgebra.rightTranslationAlgHom g).toLinearMap
    map_coact := by
      ext f
      -- `Δ (ρ_g f) = (id ⊗ ρ_g) (Δ f)`: right translation commutes with the comultiplication.
      rw [LinearMap.comp_apply, LinearMap.comp_apply, leftRegular_coact,
        AlgHom.toLinearMap_apply, leftRegularCoact_apply, leftRegularCoact_apply,
        HopfAlgebra.comul_rightTranslationAlgHom, ← LinearMap.rTensor_comm,
        ← LinearMap.rTensor_def]
      -- Translating the first tensor factor commutes with the antipode on the second.
      exact LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor _ _ _).trans
        (LinearMap.lTensor_comp_rTensor _ _ _).symm) _ }

/-- The endomorphism `rightTranslationHom g` is right translation by `g`. -/
@[simp]
theorem rightTranslationHom_apply (g : WithConv (H →ₐ[R] R)) (f : H) :
    rightTranslationHom g f = HopfAlgebra.rightTranslationAlgHom g f :=
  (rfl)

end Commutative

section Points

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- **The point action of the left regular comodule.** An `A`-point `g` sends `a ⊗ f` to
`a • ∑ g(S f₍₁₎) ⊗ f₍₂₎`: it is left translation by the inverse point, `f ↦ f(g⁻¹ ·)`. -/
theorem endOfPoint_leftRegular_tmul (g : H →ₐ[R] A) (a : A) (f : H) :
    letI := leftRegular R H
    endOfPoint H g (a ⊗ₜ f) =
      a • TensorProduct.map (g.toLinearMap ∘ₗ HopfAlgebra.antipode R) LinearMap.id
        (Coalgebra.comul f) := by
  let := leftRegular R H
  rw [endOfPoint_tmul, leftRegular_coact, leftRegularCoact_apply]
  congr 1
  induction Coalgebra.comul (R := R) f using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Points

section BasePoints

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- **Base-valued points act on the regular comodule by right translation.** Under
`R ⊗[R] H ≃ H`, the action of a rational point `g` on `f` for the regular coaction `Δ` is the
pullback of `f` along right translation by `g`, that is, the function `x ↦ f(x g)`. -/
theorem lid_endOfPoint_regular (g : WithConv (H →ₐ[R] R)) (f : H) :
    TensorProduct.lid R H (endOfPoint H g.ofConv (1 ⊗ₜ f)) =
      HopfAlgebra.rightTranslationAlgHom g f := by
  rw [endOfPoint_tmul, one_smul, instSelf_coact, HopfAlgebra.rightTranslationAlgHom_apply]
  induction Coalgebra.comul (R := R) f using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Base-valued points act on the left regular comodule by left translation by the
inverse.** Under `R ⊗[R] H ≃ H`, the action of a rational point `g` on `f` is the pullback of
`f` along left translation by `g⁻¹`, that is, the function `x ↦ f(g⁻¹ x)`. -/
theorem lid_endOfPoint_leftRegular (g : WithConv (H →ₐ[R] R)) (f : H) :
    letI := leftRegular R H
    TensorProduct.lid R H (endOfPoint H g.ofConv (1 ⊗ₜ f)) =
      HopfAlgebra.leftTranslationAlgEquiv g⁻¹ f := by
  let := leftRegular R H
  rw [endOfPoint_leftRegular_tmul, one_smul, HopfAlgebra.leftTranslationAlgEquiv_apply]
  induction Coalgebra.comul (R := R) f using TensorProduct.inductionOn with
  | tmul x y => simp [WithConv.algHom_inv_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

end BasePoints

end

end TauCeti.Comodule
