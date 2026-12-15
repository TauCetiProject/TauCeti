/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.CharacterDifferential

import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike

/-!
# The conormal module of a diagonalizable group

For a commutative group `M` and a commutative ring `R`, the diagonalizable group `D(M)` over
`Spec R` has coordinate algebra the group algebra `R[M]`, with counit the coefficient sum. Its
conormal module `ω_{D(M)}`, the augmentation ideal `I` of `R[M]` modulo `I²`, is the base change
`R ⊗[ℤ] M` of the character group: the class of `[g] - 1` corresponds to `1 ⊗ g`. The inverse
is induced by the logarithmic derivative `[g] ↦ 1 ⊗ g`, which satisfies the Leibniz rule for the
action of `R[M]` through the counit and therefore kills `I²`.

For finite `M`, the Cartier dual of `D(M)` is the constant group `M`, and the character
differential of the constant point `g` is the class of `[g] - 1`
(`TauCeti.Bialgebra.characterDifferential_toPoints`). So the linearised Hodge–Tate map
`R ⊗[ℤ] M → ω_{D(M)}` of the constant points of the dual is an isomorphism: for a split group of
multiplicative type, the Hodge–Tate map identifies its character group tensored with `R` with its
module of invariant differentials. For `M = ℤ/p^n` this is the generator `dt/t` of
`ω_{μ_{p^n}} = R ⧸ p^n`. The source is `R ⊗[ℤ] M`, built from the constant points only; the full
group of points of the dual is larger when `Spec R` is disconnected.

## Main declarations

* `TauCeti.DiagonalizableGroup.cotangentSpaceEquiv`: the `R`-linear equivalence
  `R ⊗[ℤ] Additive M ≃ₗ[R] CotangentSpace R R[M]`, sending `r ⊗ g` to `r • [[g] - 1]`.
* `TauCeti.DiagonalizableGroup.cotangentSpaceMap_mapDomainBialgHom_cotangentSpaceEquiv`:
  naturality in the character group.
* `TauCeti.DiagonalizableGroup.bijective_liftBaseChange_characterDifferential_toPoints`: the
  linearised character differential of the constant points of the dual of `D(M)` is bijective.
* `TauCeti.DiagonalizableGroup.characterDifferentialEquiv`: the resulting Hodge–Tate isomorphism
  `R ⊗[ℤ] Additive M ≃ₗ[R] ω_{D(M)}`.

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*,
  §9.4 (the Hodge–Tate map of a group of multiplicative type).
* L. Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*,
  J. reine angew. Math. 645 (2010), §9.2.
-/

public section

open Coalgebra TensorProduct TauCeti.Bialgebra

namespace TauCeti.DiagonalizableGroup

variable (R : Type*) [CommRing R] (M : Type*) [CommGroup M]

/-- The logarithmic derivative `R[M] → R ⊗[ℤ] M` at the identity, sending `[g]` to `1 ⊗ g`. -/
private noncomputable def logDerivative : MonoidAlgebra R M →ₗ[R] R ⊗[ℤ] Additive M :=
  (Finsupp.linearCombination R fun g : M ↦ (1 : R) ⊗ₜ[ℤ] Additive.ofMul g) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

private lemma logDerivative_single (g : M) (r : R) :
    logDerivative R M (MonoidAlgebra.single g r) = r ⊗ₜ Additive.ofMul g := by
  simp [logDerivative, smul_tmul']

/-- The logarithmic derivative satisfies the Leibniz rule for the action of `R[M]` on
`R ⊗[ℤ] M` through the counit. -/
private lemma logDerivative_mul (a b : MonoidAlgebra R M) :
    logDerivative R M (a * b) =
      counit (R := R) a • logDerivative R M b + counit (R := R) b • logDerivative R M a := by
  induction a using MonoidAlgebra.induction_on with
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', add_smul, smul_add]; abel
  | smul r a ha =>
    simp only [smul_mul_assoc, map_smul, ha, smul_add, smul_eq_mul, mul_smul,
      smul_comm r (counit (R := R) b)]
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | add b b' hb hb' => simp only [mul_add, map_add, hb, hb', add_smul, smul_add]; abel
    | smul r b hb =>
      simp only [mul_smul_comm, map_smul, hb, smul_add, smul_eq_mul, mul_smul, smul_comm r]
    | of h =>
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one,
        logDerivative_single, MonoidAlgebra.counit_single, CommSemiring.counit_apply, one_smul,
        ofMul_mul, tmul_add, add_comm]

/-- The inverse of `cotangentSpaceEquiv`: the logarithmic derivative, restricted to the
augmentation ideal, kills products and so descends to the cotangent space. -/
private noncomputable def cotangentSpaceToTensor :
    CotangentSpace R (MonoidAlgebra R M) →ₗ[R] R ⊗[ℤ] Additive M :=
  Ideal.Cotangent.lift
    ((logDerivative R M).comp ((AugmentationIdeal R (MonoidAlgebra R M)).subtype.restrictScalars R))
    fun x y ↦ by
      have hx : counit (R := R) (x : MonoidAlgebra R M) = 0 := x.prop
      have hy : counit (R := R) (y : MonoidAlgebra R M) = 0 := y.prop
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.coe_subtype,
        MulMemClass.coe_mul, logDerivative_mul, hx, hy, zero_smul, add_zero]

private lemma cotangentSpaceToTensor_cotangentMap (a : MonoidAlgebra R M) :
    cotangentSpaceToTensor R M (cotangentMap R (MonoidAlgebra R M) a) = logDerivative R M a := by
  rw [cotangentMap_apply, cotangentSpaceToTensor, Ideal.Cotangent.lift_toCotangent]
  simp [MonoidAlgebra.one_def, Algebra.algebraMap_eq_smul_one, logDerivative_single]

/-- The additive map `g ↦ [[g] - 1]` from the character group to the cotangent space of the group
algebra. -/
private noncomputable def cotangentHom : Additive M →+ CotangentSpace R (MonoidAlgebra R M) :=
  (groupLikeCotangentHom R (MonoidAlgebra R M)).comp (MonoidAlgebra.groupLikeOf R M).toAdditive

private lemma cotangentHom_apply (g : Additive M) :
    cotangentHom R M g = cotangentMap R (MonoidAlgebra R M) (.single g.toMul 1) := by
  simp [cotangentHom]

/-- **The conormal module of a diagonalizable group.** For a commutative group `M`, the cotangent
space at the identity of the group algebra `R[M]`, the conormal module `ω_{D(M)}` of the
diagonalizable group `D(M)`, is `R ⊗[ℤ] M`: the pure tensor `r ⊗ g` corresponds to the class of
`r • ([g] - 1)`. -/
noncomputable def cotangentSpaceEquiv :
    R ⊗[ℤ] Additive M ≃ₗ[R] CotangentSpace R (MonoidAlgebra R M) :=
  LinearEquiv.ofLinearMap ((cotangentHom R M).toIntLinearMap.liftBaseChange R)
    (cotangentSpaceToTensor R M)
    (by
      ext c
      obtain ⟨a, rfl⟩ := cotangentMap_surjective R (MonoidAlgebra R M) c
      induction a using MonoidAlgebra.induction_on with
      | add a a' ha ha' => simp only [map_add, ha, ha']
      | smul r a ha => simp only [map_smul, ha]
      | of g =>
        simp [cotangentSpaceToTensor_cotangentMap, logDerivative_single, cotangentHom_apply])
    (by
      ext g
      simp [cotangentHom_apply, cotangentSpaceToTensor_cotangentMap, logDerivative_single])

/-- The equivalence sends `r ⊗ g` to `r • [[g] - 1]`. -/
@[simp]
theorem cotangentSpaceEquiv_tmul (r : R) (g : M) :
    cotangentSpaceEquiv R M (r ⊗ₜ Additive.ofMul g) =
      r • cotangentMap R (MonoidAlgebra R M) (.single g 1) := by
  simp [cotangentSpaceEquiv, cotangentHom_apply]

/-- The inverse equivalence sends the class of `r • ([g] - 1)` to `r ⊗ g`. This characterizes it,
since these classes span the cotangent space. -/
@[simp]
theorem cotangentSpaceEquiv_symm_cotangentMap_single (g : M) (r : R) :
    (cotangentSpaceEquiv R M).symm (cotangentMap R (MonoidAlgebra R M) (.single g r)) =
      r ⊗ₜ Additive.ofMul g :=
  (cotangentSpaceToTensor_cotangentMap R M _).trans (logDerivative_single R M g r)

/-- **Naturality in the character group.** A homomorphism `f : M →* N` of character groups,
which gives the homomorphism `D(N) → D(M)` of diagonalizable groups, acts on conormal modules by
`r ⊗ g ↦ r ⊗ f g`. -/
theorem cotangentSpaceMap_mapDomainBialgHom_cotangentSpaceEquiv {N : Type*} [CommGroup N]
    (f : M →* N) (x : R ⊗[ℤ] Additive M) :
    cotangentSpaceMap (MonoidAlgebra.mapDomainBialgHom R f) (cotangentSpaceEquiv R M x) =
      cotangentSpaceEquiv R N (f.toAdditive.toIntLinearMap.baseChange R x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r g =>
    obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
    simp

section HodgeTate

variable [Finite M]

/-- **The Hodge–Tate map of a split group of multiplicative type is an isomorphism.** For a finite
commutative group `M`, the Cartier dual of the diagonalizable group `D(M)` is the constant group
`M`. The linearised character differential `R ⊗[ℤ] M → ω_{D(M)}` of its constant points,
`r ⊗ g ↦ r • α(g)`, is bijective. -/
theorem bijective_liftBaseChange_characterDifferential_toPoints :
    Function.Bijective (((characterDifferential R (ConstantGroup.coordinateRing R M)).comp
      (ConstantGroup.toPoints R M).toAdditive).toIntLinearMap.liftBaseChange R) := by
  let e : CotangentSpace R (MonoidAlgebra R M) ≃ₗ[R]
      CotangentSpace R (ConvolutionDual R (ConstantGroup.coordinateRing R M)) :=
    (ConvolutionDual.evalBialgEquiv R (MonoidAlgebra R M)).cotangentSpaceEquiv
  have h : ((characterDifferential R (ConstantGroup.coordinateRing R M)).comp
      (ConstantGroup.toPoints R M).toAdditive).toIntLinearMap.liftBaseChange R =
        ((cotangentSpaceEquiv R M).trans e).toLinearMap := by
    refine AlgebraTensorModule.ext fun r g ↦ ?_
    obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
    simp only [LinearMap.liftBaseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
      AddMonoidHom.coe_comp, Function.comp_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
      characterDifferential_toPoints, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      cotangentSpaceEquiv_tmul, map_smul, e, MonoidAlgebra.of_apply]
  rw [h]
  exact ((cotangentSpaceEquiv R M).trans e).bijective

/-- **The Hodge–Tate isomorphism of a split group of multiplicative type**, `R ⊗[ℤ] M ≅ ω_{D(M)}`
for a finite commutative group `M`: the linearised character differential of the constant points of
the constant group `M`. Its target is the conormal module of the Cartier dual of the constant group,
whose coordinate algebra is the double dual of `R[M]`, the coordinate algebra of `D(M)`. -/
noncomputable def characterDifferentialEquiv :
    R ⊗[ℤ] Additive M ≃ₗ[R]
      CotangentSpace R (ConvolutionDual R (ConstantGroup.coordinateRing R M)) :=
  LinearEquiv.ofBijective _ (bijective_liftBaseChange_characterDifferential_toPoints R M)

/-- The Hodge–Tate isomorphism sends `r ⊗ g` to `r` times the character differential of the
constant point `g`. -/
@[simp]
theorem characterDifferentialEquiv_tmul (r : R) (g : M) :
    characterDifferentialEquiv R M (r ⊗ₜ Additive.ofMul g) =
      r • characterDifferential R (ConstantGroup.coordinateRing R M)
        (Additive.ofMul (ConstantGroup.toPoints R M g)) := by
  simp [characterDifferentialEquiv]

end HodgeTate

end TauCeti.DiagonalizableGroup
