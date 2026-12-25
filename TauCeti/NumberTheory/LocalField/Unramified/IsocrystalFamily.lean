/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FrobeniusTorsor.Pullback
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
public import TauCeti.Algebra.Category.CommAlgCat.Perfect
public import TauCeti.NumberTheory.LocalField.Unramified.RamifiedWittVector

import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.Perfect.Basic

/-!
# Families of `G`-isocrystals

Let `E` be a nonarchimedean local field with uniformizer `π` and residue field `𝔽_q`, and let `G` be
an affine group over `E` with coordinate ring `H`. For a perfect `𝔽_q`-algebra `R` let
`L_R = E ⊗ W_π(R)`, the ring of ramified Witt vectors of `R` with `π` inverted, and let `σ_R` be its
Frobenius. In equal characteristic `L_R` is `R((π))`. A **family of `G`-isocrystals** over `R` is a
`G`-torsor over `L_R` with an isomorphism to its pullback along `σ_R`. Families can be pulled back
along maps of perfect algebras, and they form a pseudofunctor
`TauCeti.MaxUnramifiedCompletion.isocrystalPrestack`, with groupoids as values.

Let `R` be the residue field of `Breve E`, an algebraic closure of `𝔽_q`. Then `L_R` is
`Breve E` and `σ_R` is the arithmetic Frobenius. So the families over `R` are the `G`-isocrystals of
Kottwitz.

## Main definitions

* `TauCeti.RamifiedWittVector.functor π`: the functor `A ↦ W_π(A)`, with its Frobenius
  `TauCeti.RamifiedWittVector.frobeniusHom π`.
* `TauCeti.MaxUnramifiedCompletion.coefficientFunctor p π`: the functor `R ↦ L_R`, with its
  Frobenius `coefficientFrobenius p π`.
* `TauCeti.MaxUnramifiedCompletion.isocrystalPrestack p π H`: the pseudofunctor of families of
  `G`-isocrystals.
* `TauCeti.MaxUnramifiedCompletion.tensorWittEquiv π e`: the isomorphism `E ⊗ W_π(k) ≃ Breve E`, for
  a ring `k` isomorphic to the residue field of `Breve E`.
* `TauCeti.MaxUnramifiedCompletion.coefficientEquiv p π`: the isomorphism `L_R ≃ Breve E` for the
  residue field `R` of `Breve E`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.coefficientEquiv_frobenius`: the isomorphism `L_R ≃ Breve E`
  respects the Frobenii.

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985).
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §III.2.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math. 185
  (2017).
-/

public section

open CategoryTheory Bicategory IsLocalRing TensorProduct ValuativeRel

namespace TauCeti

universe u v w

/-! ### The functor of ramified Witt vectors -/

namespace RamifiedWittVector

variable {O : Type u} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] (π : O)
  [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]

/-- The functor `A ↦ W_π(A)` on commutative algebras over `O`. -/
@[expose]
noncomputable def functor : CommAlgCat.{w} O ⥤ CommAlgCat.{w} O where
  obj A := .of O (RamifiedWittVector π A)
  map f := CommAlgCat.ofHom (map f.hom)
  map_id _ := by ext1; simp
  map_comp f g := by ext1; simp [map_comp]

/-- The Frobenius, as an endomorphism of the functor `A ↦ W_π(A)`. -/
@[expose]
noncomputable def frobeniusHom : functor.{u, w} π ⟶ functor π where
  app _ := CommAlgCat.ofHom frobenius
  naturality _ _ f := CommAlgCat.hom_ext <| AlgHom.ext fun x ↦ (map_frobenius f.hom x).symm

end RamifiedWittVector

namespace MaxUnramifiedCompletion

open RamifiedWittVector

variable (p : ℕ) {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] (π : 𝒪[E]) [Fact (𝓂[E] = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors 𝒪[E])]

/-- The functor `R ↦ L_R = E ⊗ W_π(R)` on the perfect algebras of characteristic `p` over the
residue field of `E`. -/
@[expose]
noncomputable def coefficientFunctor :
    CommAlgCat.PerfectFpAlgCat.{w} p 𝓀[E] ⥤ CommAlgCat.{max u w} E :=
  (CommAlgCat.isPerfectFpAlgebra p).ι ⋙ CommAlgCat.restrictScalars (residue 𝒪[E]) ⋙
    functor π ⋙ CommAlgCat.extendScalars 𝒪[E] E

/-- The Frobenius `σ_R` of `L_R`, naturally in `R`. -/
@[expose]
noncomputable def coefficientFrobenius :
    coefficientFunctor.{u, w} p π ⟶ coefficientFunctor.{u, w} p π :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _
    (Functor.whiskerRight (frobeniusHom π) _))

/-- **Families of `G`-isocrystals.** The pseudofunctor sending a perfect algebra `R` over the
residue field of `E` to the groupoid of `G`-torsors over `L_R` with a Frobenius over `σ_R`. -/
noncomputable abbrev isocrystalPrestack (H : Type v) [Semiring H] [Bialgebra E H] :
    LocallyDiscrete (CommAlgCat.PerfectFpAlgCat.{w} p 𝓀[E]) ⥤ᵖ
      Cat.{max u v w, max u v w + 1} :=
  FrobeniusTorsor.pseudofunctor H (coefficientFunctor p π) (coefficientFrobenius p π)

variable [CharP 𝓀[E] p]

variable (E) in
/-- The residue field of `Breve E` is a perfect algebra over that of `E`. -/
theorem isPerfectFpAlgebra_residueField :
    CommAlgCat.isPerfectFpAlgebra p (.of 𝓀[E] 𝓀[Breve E]) := by
  have : Fact p.Prime := ⟨CharP.char_is_prime 𝓀[E] p⟩
  have : CharP 𝓀[Breve E] p := charP_of_injective_algebraMap (algebraMap 𝓀[E] _).injective p
  exact CommAlgCat.isPerfectFpAlgebra_iff_perfectRing.2 (inferInstanceAs (PerfectRing 𝓀[Breve E] p))

variable (E) in
/-- The residue field of `Breve E`, an algebraic closure of that of `E`, as a perfect algebra. -/
noncomputable abbrev geometricPoint : CommAlgCat.PerfectFpAlgCat.{u} p 𝓀[E] :=
  ⟨.of 𝓀[E] 𝓀[Breve E], isPerfectFpAlgebra_residueField p E⟩

variable {A : Type w} [CommRing A] [Algebra 𝒪[E] A]

omit [Fact (π ∈ nonZeroDivisors 𝒪[E])] in
private theorem algebraMap_eq_zero (e : A ≃ₐ[𝒪[E]] 𝓀[Breve E]) : algebraMap 𝒪[E] A π = 0 :=
  e.injective <| by
    rw [e.commutes, (isStrictLift_integer (E := E) Fact.out).algebraMap_eq_zero, map_zero]

/-- The Witt vectors of an algebra isomorphic to the residue field of `Breve E` are a strict lift of
that field, through the zeroth coordinate. -/
theorem isStrictLift_comp_ghostComponent (e : A ≃ₐ[𝒪[E]] 𝓀[Breve E]) :
    IsStrictLift π ((e : A →ₐ[𝒪[E]] 𝓀[Breve E]).comp
      (ghostComponent 0 : RamifiedWittVector π A →ₐ[𝒪[E]] A)) :=
  have := (isStrictLift_integer (π := π) Fact.out).perfectRing
  have := e.symm.toMulEquiv.perfectRing (Nat.card 𝓀[E])
  (isStrictLift_ghostComponent_zero (algebraMap_eq_zero π e)).algEquiv_comp e

section TensorWitt

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private theorem isLocalizationAway_tensorWitt (A : Type w) [CommRing A] [Algebra 𝒪[E] A] :
    IsLocalization.Away (algebraMap 𝒪[E] (RamifiedWittVector π A) π)
      (E ⊗[𝒪[E]] RamifiedWittVector π A) := by
  have : IsLocalization.Away π E :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).2
      Fact.out).isLocalizationAway_fractionRing
  have := IsLocalization.tensorRight (S := RamifiedWittVector π A) (A := E) (.powers π)
  rwa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at this

/-- **`E ⊗ W_π(k)` is `Breve E`**, for `k` isomorphic to the residue field of `Breve E`. -/
noncomputable def tensorWittEquiv (e : A ≃ₐ[𝒪[E]] 𝓀[Breve E]) :
    E ⊗[𝒪[E]] RamifiedWittVector π A ≃ₐ[E] Breve E :=
  haveI := isLocalizationAway_tensorWitt π A
  ((isStrictLift_comp_ghostComponent π e).breveEquiv _).extendScalarsOfIsLocalization E
    (nonZeroDivisors 𝒪[E])

/-- The isomorphism `E ⊗ W_π(k) ≃ Breve E` extends the isomorphism of `W_π(k)` with the ring of
integers of `Breve E`. -/
@[simp]
theorem tensorWittEquiv_tmul (e : A ≃ₐ[𝒪[E]] 𝓀[Breve E]) (c : E) (x : RamifiedWittVector π A) :
    tensorWittEquiv π e (c ⊗ₜ x) =
      c • ((isStrictLift_comp_ghostComponent π e).breveIntegerEquiv x : Breve E) := by
  have := isLocalizationAway_tensorWitt π A
  have h : c ⊗ₜ[𝒪[E]] x = c • (1 : E) ⊗ₜ[𝒪[E]] x := by rw [smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul]
  exact congrArg (c • ·)
    ((isStrictLift_comp_ghostComponent π e).breveEquiv_algebraMap (F := E ⊗[𝒪[E]] _) x)

/-- The isomorphism `E ⊗ W_π(k) ≃ Breve E` carries the Frobenius `id ⊗ F` to the arithmetic
Frobenius. -/
theorem tensorWittEquiv_frobenius (e : A ≃ₐ[𝒪[E]] 𝓀[Breve E])
    (x : E ⊗[𝒪[E]] RamifiedWittVector π A) :
    tensorWittEquiv π e (Algebra.TensorProduct.map (AlgHom.id E E) RamifiedWittVector.frobenius x) =
      frobenius E (tensorWittEquiv π e x) :=
  haveI := isLocalizationAway_tensorWitt π A
  (isStrictLift_comp_ghostComponent π e).breveEquiv_frobenius
    (σ := RamifiedWittVector.frobenius) (fun s ↦ by
      simp [-ghostComponent_frobenius, ghostComponent_zero,
        coeff_frobenius_of_algebraMap_eq_zero (algebraMap_eq_zero π e)])
    (τ := (Algebra.TensorProduct.map (AlgHom.id E E) RamifiedWittVector.frobenius).toRingHom)
    (fun s ↦ by simp [RingHom.algebraMap_toAlgebra]) x

end TensorWitt

variable (E) in
/-- The residue field of `Breve E`, with the action of `𝒪[E]` through the residue field of `E`. -/
private noncomputable def residueFieldEquiv :
    CommAlgCat.restrictScalarsObj (residue 𝒪[E]) (.of 𝓀[E] 𝓀[Breve E]) ≃ₐ[𝒪[E]] 𝓀[Breve E] :=
  @AlgEquiv.ofCommutes 𝒪[E] 𝓀[Breve E] 𝓀[Breve E] _ _ _
    (CommAlgCat.restrictScalarsObj (residue 𝒪[E]) (.of 𝓀[E] 𝓀[Breve E])).algebra _
    (RingEquiv.refl 𝓀[Breve E]) fun r ↦
      (IsScalarTower.algebraMap_apply 𝒪[E] 𝓀[E] 𝓀[Breve E] r).symm

/-- **The coefficient ring of a geometric point is `Breve E`.** -/
noncomputable def coefficientEquiv :
    (coefficientFunctor.{u, u} p π).obj (geometricPoint p E) ≃ₐ[E] Breve E :=
  tensorWittEquiv π (residueFieldEquiv E)

/-- The isomorphism `L_R ≃ Breve E` carries the Frobenius to the arithmetic Frobenius. -/
theorem coefficientEquiv_frobenius
    (x : (coefficientFunctor.{u, u} p π).obj (geometricPoint p E)) :
    coefficientEquiv p π (((coefficientFrobenius p π).app (geometricPoint p E)).hom x) =
      frobenius E (coefficientEquiv p π x) :=
  tensorWittEquiv_frobenius π (residueFieldEquiv E) x

end MaxUnramifiedCompletion

end TauCeti
