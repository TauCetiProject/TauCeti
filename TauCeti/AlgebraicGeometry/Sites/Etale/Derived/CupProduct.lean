/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.CoverCup
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Derived
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Exchange
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Tensor

/-!
# Cup products on derived étale cohomology

Let `Λ` be a commutative ring and `X` a scheme. For a complex `M` in the unbounded derived category
`D(X, Λ)` of étale sheaves of `Λ`-modules, the hypercohomology `Hⁿ(X, M)` is the group of shifted
morphisms `Λ_X ⟶ M⟦n⟧`, where `Λ_X` is the constant sheaf in degree `0`. This file defines the
`Λ`-bilinear cup product

`Hⁱ(X, M) × Hʲ(X, N) → Hⁱ⁺ʲ(X, M ⊗ᴸ N)`

and proves that it is natural in `M` and `N`, graded commutative, associative and unital.

For a morphism of schemes `f : X ⟶ Y`, the pullback `f^* : Hⁿ(Y, M) → Hⁿ(X, f⁻¹ M)` preserves cup
products, `f^* (x ∪ y) = f^* x ∪ f^* y`, through the isomorphism
`f⁻¹ M ⊗ᴸ f⁻¹ N ≅ f⁻¹ (M ⊗ᴸ N)` of `AlgebraicGeometry.Scheme.Hom.derivedPullbackTensorIso`.

For a morphism `p : Y ⟶ X`, regarded as a cover, the same isomorphism gives a cup product

`Hⁱ(Y, p⁻¹ M) × Hʲ(Y, p⁻¹ N) → Hⁱ⁺ʲ(Y, p⁻¹ (M ⊗ᴸ N))`.

An endomorphism `a` of `Y` over `X` acts on these groups by `a^♮`
(`AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction`), and the action preserves cup
products: `a^♮ (x ∪ y) = a^♮ x ∪ a^♮ y`. There is no finiteness or boundedness condition on `X`,
`Λ`, `M` or `N`.

## Main declarations

* `TauCeti.AlgebraicGeometry.Scheme.smallEtaleDerivedCup`: the cup product on `H^*(X, –)`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCohomologyPullback`: the pullback `f^*`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCohomologyPullback_cup`:
  `f^* (x ∪ y) = f^* x ∪ f^* y`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverCup`: the cup product on `H^*(Y, p⁻¹ –)`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction_coverCup`:
  `a^♮ (x ∪ y) = a^♮ x ∪ a^♮ y`.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6, for the action of automorphisms of a cover.
-/

public section

noncomputable section

universe w₁ w₂ u

open CategoryTheory Limits MonoidalCategory DerivedCategory AlgebraicGeometry TauCeti
open TauCeti.AlgebraicGeometry.Scheme

/-- The constant sheaf `Λ` on the small étale site of `X`, in degree `0`. -/
local notation "constΛ[" Λ ", " X "]" =>
  Functor.obj (singleFunctor (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat Λ)) 0)
    (Functor.obj (constantSheaf (Scheme.smallEtaleTopology X) (ModuleCat Λ)) (ModuleCat.of Λ Λ))

/-- The derived category `D(X, Λ)`. -/
local notation "D[" X ", " Λ "]" =>
  DerivedCategory (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat Λ))

namespace TauCeti.AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (Λ : Type u) [CommRing Λ]
  [HasDerivedCategory.{w₁} (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u} Λ))]

section

variable (M N : D[X, Λ]) {i j n : ℤ}

/-- **The cup product on derived étale cohomology**, `Hⁱ(X, M) × Hʲ(X, N) → Hⁿ(X, M ⊗ᴸ N)` for
`n = i + j`, as a `Λ`-bilinear map. Here `Hⁿ(X, M)` is the group of shifted morphisms from the
constant sheaf `Λ` to `M`, and the constant sheaf is identified with the unit of the tensor product
by `CategoryTheory.Sheaf.tensorUnitIsoConstantSheaf`. -/
def smallEtaleDerivedCup (h : i + j = n) :
    ShiftedHom constΛ[Λ, X] M i →ₗ[Λ] ShiftedHom constΛ[Λ, X] N j →ₗ[Λ]
      ShiftedHom constΛ[Λ, X] (((derivedTensor _).obj M).obj N) n :=
  derivedCupOfUnitIso Λ
    (Sheaf.tensorUnitIsoConstantSheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u} Λ)) M N h

/-- The cup product on derived étale cohomology is the general cup product
`TauCeti.derivedCupOfUnitIso` for the constant sheaf `Λ`. -/
lemma smallEtaleDerivedCup_eq_derivedCupOfUnitIso (h : i + j = n) :
    smallEtaleDerivedCup Λ M N h = derivedCupOfUnitIso Λ
      (Sheaf.tensorUnitIsoConstantSheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u} Λ)) M N h :=
  (rfl)

end

variable {M N : D[X, Λ]} {i j n : ℤ}

/-- **Naturality in the coefficients**: `f_* x ∪ g_* y = (f ⊗ᴸ g)_* (x ∪ y)`. -/
theorem smallEtaleDerivedCup_naturality {M' N' : D[X, Λ]} (h : i + j = n)
    (x : ShiftedHom constΛ[Λ, X] M i) (y : ShiftedHom constΛ[Λ, X] N j)
    (f : M ⟶ M') (g : N ⟶ N') :
    smallEtaleDerivedCup Λ M' N' h (x ≫ f⟦i⟧') (y ≫ g⟦j⟧') =
      smallEtaleDerivedCup Λ M N h x y ≫
        (((derivedTensor _).map f).app N ≫ ((derivedTensor _).obj M').map g)⟦n⟧' :=
  derivedCupOfUnitIso_naturality Λ _ h x y f g

/-- **Graded commutativity**: `x ∪ y = (-1)^(i*j) • (y ∪ x)`, through the braiding
`M ⊗ᴸ N ≅ N ⊗ᴸ M`. -/
theorem smallEtaleDerivedCup_comm (h : i + j = n)
    (x : ShiftedHom constΛ[Λ, X] M i) (y : ShiftedHom constΛ[Λ, X] N j) :
    smallEtaleDerivedCup Λ M N h x y ≫ (((derivedTensorBraiding _).hom.app M).app N)⟦n⟧' =
      (i * j).negOnePow • smallEtaleDerivedCup Λ N M ((add_comm j i).trans h) y x :=
  derivedCupOfUnitIso_comm Λ _ h x y

/-- **Associativity**: `(x ∪ y) ∪ z = x ∪ (y ∪ z)`, through the associator
`(M ⊗ᴸ N) ⊗ᴸ P ≅ M ⊗ᴸ (N ⊗ᴸ P)`. -/
theorem smallEtaleDerivedCup_assoc {P : D[X, Λ]} {k ij jk : ℤ}
    (x : ShiftedHom constΛ[Λ, X] M i) (y : ShiftedHom constΛ[Λ, X] N j)
    (z : ShiftedHom constΛ[Λ, X] P k) (hij : i + j = ij) (hjk : j + k = jk) (h : ij + k = n) :
    smallEtaleDerivedCup Λ _ P h (smallEtaleDerivedCup Λ M N hij x y) z ≫
        ((((derivedTensorAssociator _).hom.app M).app N).app P)⟦n⟧' =
      smallEtaleDerivedCup Λ M _ (by rw [← hjk, ← add_assoc, hij, h]) x
        (smallEtaleDerivedCup Λ N P hjk y z) :=
  derivedCupOfUnitIso_assoc Λ _ x y z hij hjk h

/-- **The unit class is a left unit**: `1 ∪ y = y`, through `𝟙 ⊗ᴸ N ≅ N`, where `1` is the class of
degree `0` of the identification of the constant sheaf `Λ` with the unit. -/
theorem smallEtaleDerivedCup_mk₀_left (y : ShiftedHom constΛ[Λ, X] N j) :
    smallEtaleDerivedCup Λ _ N (zero_add j) (ShiftedHom.mk₀ (0 : ℤ) rfl ((singleFunctor _ 0).map
        (Sheaf.tensorUnitIsoConstantSheaf _ (ModuleCat.{u} Λ)).inv)) y ≫
      ((derivedTensorLeftUnitor _).hom.app N)⟦j⟧' = y :=
  derivedCupOfUnitIso_mk₀_left Λ _ y

/-- **The unit class is a right unit**: `x ∪ 1 = x`, through `M ⊗ᴸ 𝟙 ≅ M`, where `1` is the class of
degree `0` of the identification of the constant sheaf `Λ` with the unit. -/
theorem smallEtaleDerivedCup_mk₀_right (x : ShiftedHom constΛ[Λ, X] M i) :
    smallEtaleDerivedCup Λ M _ (add_zero i) x (ShiftedHom.mk₀ (0 : ℤ) rfl ((singleFunctor _ 0).map
        (Sheaf.tensorUnitIsoConstantSheaf _ (ModuleCat.{u} Λ)).inv)) ≫
      ((derivedTensorRightUnitor _).hom.app M)⟦i⟧' = x :=
  derivedCupOfUnitIso_mk₀_right Λ _ x

end TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (Λ : Type u) [CommRing Λ]
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]

section Pullback

variable (f : X ⟶ Y)

/-- **The pullback on derived étale cohomology**, `f^* : Hⁿ(Y, M) → Hⁿ(X, f⁻¹ M)`, as a `Λ`-linear
map: the pullback of shifted morphisms along the exact functor `f⁻¹`, with `Λ_X` identified with
`f⁻¹ Λ_Y` by `smallEtalePullbackConstantSheafIso`. -/
def smallEtaleDerivedCohomologyPullback (M : D[Y, Λ]) (n : ℤ) :
    ShiftedHom constΛ[Λ, Y] M n →ₗ[Λ]
      ShiftedHom constΛ[Λ, X] ((f.smallEtaleDerivedPullback Λ).obj M) n where
  toAddHom := ((f.smallEtalePullback (ModuleCat.{u} Λ)).mapShiftedHomSingle
    (f.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).inv M n).toAddHom
  map_smul' := Functor.mapShiftedHomSingle_smul _ _ M

/-- The pullback on derived étale cohomology is the general pullback
`CategoryTheory.Functor.mapShiftedHomSingle`. -/
lemma smallEtaleDerivedCohomologyPullback_apply {M : D[Y, Λ]} {n : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] M n) :
    f.smallEtaleDerivedCohomologyPullback Λ M n x =
      (f.smallEtalePullback (ModuleCat.{u} Λ)).mapShiftedHomSingle
        (f.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).inv M n x :=
  (rfl)

/-- **Naturality in the coefficient complex.** The pullback commutes with composition by any shifted
morphism `g : M ⟶ M'⟦m⟧` of `D(Y, Λ)` and its inverse image. -/
theorem smallEtaleDerivedCohomologyPullback_naturality {M M' : D[Y, Λ]} {n m n' : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] M n) (g : ShiftedHom M M' m) (h : m + n = n') :
    f.smallEtaleDerivedCohomologyPullback Λ M' n' (x.comp g h) =
      (f.smallEtaleDerivedCohomologyPullback Λ M n x).comp
        (g.map (f.smallEtaleDerivedPullback Λ)) h :=
  Functor.mapShiftedHomSingle_naturality _ _ x g h

/-- **Pullback preserves cup products**: `f^* (x ∪ y) = f^* x ∪ f^* y`, through the isomorphism
`f⁻¹ M ⊗ᴸ f⁻¹ N ≅ f⁻¹ (M ⊗ᴸ N)`. -/
theorem smallEtaleDerivedCohomologyPullback_cup {M N : D[Y, Λ]} {i j n : ℤ} (h : i + j = n)
    (x : ShiftedHom constΛ[Λ, Y] M i) (y : ShiftedHom constΛ[Λ, Y] N j) :
    f.smallEtaleDerivedCohomologyPullback Λ _ n (smallEtaleDerivedCup Λ M N h x y) =
      smallEtaleDerivedCup Λ _ _ h (f.smallEtaleDerivedCohomologyPullback Λ M i x)
          (f.smallEtaleDerivedCohomologyPullback Λ N j y) ≫
        (((f.derivedPullbackTensorIso Λ).hom.app M).app N)⟦n⟧' := by
  rw [derivedPullbackTensorIso_hom]
  exact (Functor.mapShiftedHomSingle_derivedCupOfUnitIso _ Λ _ _ _
    (f.tensorUnitIsoConstantSheaf_hom_comp_pullbackConstantSheafIso_inv Λ) h x y).trans
      (Functor.derivedCoverCup_apply _ Λ _ h _ _)

end Pullback

section Cover

variable (p : Y ⟶ X)

/-- The identification `p⁻¹ ⋙ a⁻¹ ≅ p⁻¹` of inverse images of étale sheaves of `Λ`-modules, for an
endomorphism `a` of `Y` over `X`, is monoidal. -/
instance isMonoidal_smallEtalePullbackOverIso_hom (a : Y ⟶ Y) (ha : a ≫ p = p) :
    NatTrans.IsMonoidal (p.smallEtalePullbackOverIso a ha (ModuleCat.{u} Λ)).hom := by
  have : NatTrans.IsMonoidal (p.smallEtalePullbackOverIso a ha (ModuleCat.{u} Λ)).symm.hom := by
    rw [smallEtalePullbackOverIso_eq_sheafPullbackComp']
    exact .of_oplax _ (Functor.sheafPullbackComp'_inv_app_tensorUnit_comp_η _ _ _ _ _)
      (Functor.sheafPullbackComp'_inv_app_tensor_comp_δ _ _ _ _ _)
  exact inferInstanceAs (NatTrans.IsMonoidal
    (p.smallEtalePullbackOverIso a ha (ModuleCat.{u} Λ)).symm.inv)

variable (M N : D[X, Λ]) {i j n : ℤ}

/-- **The cup product on the derived étale cohomology of a cover.** For `p : Y ⟶ X` and complexes
`M` and `N` in `D(X, Λ)`, the `Λ`-bilinear map
`Hⁱ(Y, p⁻¹ M) × Hʲ(Y, p⁻¹ N) → Hⁿ(Y, p⁻¹ (M ⊗ᴸ N))` for `n = i + j`: the cup product of `Y`
followed by the isomorphism `p⁻¹ M ⊗ᴸ p⁻¹ N ≅ p⁻¹ (M ⊗ᴸ N)`
(`smallEtaleDerivedCoverCup_apply`). -/
def smallEtaleDerivedCoverCup (h : i + j = n) :
    ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) i →ₗ[Λ]
      ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj N) j →ₗ[Λ]
        ShiftedHom constΛ[Λ, Y]
          ((p.smallEtaleDerivedPullback Λ).obj (((derivedTensor _).obj M).obj N)) n :=
  (p.smallEtalePullback (ModuleCat.{u} Λ)).derivedCoverCup Λ
    (Sheaf.tensorUnitIsoConstantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)) M N h

variable {M N}

/-- The cup product on the cohomology of a cover is the cup product of `Y` followed by the
isomorphism `p⁻¹ M ⊗ᴸ p⁻¹ N ≅ p⁻¹ (M ⊗ᴸ N)`. -/
lemma smallEtaleDerivedCoverCup_apply (h : i + j = n)
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) i)
    (y : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj N) j) :
    p.smallEtaleDerivedCoverCup Λ M N h x y =
      smallEtaleDerivedCup Λ _ _ h x y ≫
        (((p.derivedPullbackTensorIso Λ).hom.app M).app N)⟦n⟧' := by
  rw [derivedPullbackTensorIso_hom]
  exact Functor.derivedCoverCup_apply _ Λ _ h x y

/-- **Naturality in the coefficients**, for morphisms `f : M ⟶ M'` and `g : N ⟶ N'` of `D(X, Λ)`:
`f_* x ∪ g_* y = (f ⊗ᴸ g)_* (x ∪ y)`. -/
theorem smallEtaleDerivedCoverCup_naturality {M' N' : D[X, Λ]} (h : i + j = n)
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) i)
    (y : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj N) j)
    (f : M ⟶ M') (g : N ⟶ N') :
    p.smallEtaleDerivedCoverCup Λ M' N' h (x ≫ ((p.smallEtaleDerivedPullback Λ).map f)⟦i⟧')
        (y ≫ ((p.smallEtaleDerivedPullback Λ).map g)⟦j⟧') =
      p.smallEtaleDerivedCoverCup Λ M N h x y ≫ ((p.smallEtaleDerivedPullback Λ).map
        (((derivedTensor _).map f).app N ≫ ((derivedTensor _).obj M').map g))⟦n⟧' :=
  Functor.derivedCoverCup_naturality _ Λ _ h x y f g

/-- **Pullback to a cover preserves cup products**: `p^* (x ∪ y) = p^* x ∪ p^* y`, for the cup
product with values in `H^*(Y, p⁻¹ (M ⊗ᴸ N))`. -/
theorem smallEtaleDerivedCohomologyPullback_cup_eq_coverCup (h : i + j = n)
    (x : ShiftedHom constΛ[Λ, X] M i) (y : ShiftedHom constΛ[Λ, X] N j) :
    p.smallEtaleDerivedCohomologyPullback Λ _ n (smallEtaleDerivedCup Λ M N h x y) =
      p.smallEtaleDerivedCoverCup Λ M N h (p.smallEtaleDerivedCohomologyPullback Λ M i x)
        (p.smallEtaleDerivedCohomologyPullback Λ N j y) := by
  rw [smallEtaleDerivedCoverCup_apply, smallEtaleDerivedCohomologyPullback_cup]

/-- **Endomorphisms of a cover preserve cup products.** For an endomorphism `a` of `Y` over `X`, the
action `a^♮` on `H^*(Y, p⁻¹ –)` satisfies `a^♮ (x ∪ y) = a^♮ x ∪ a^♮ y`. -/
theorem smallEtaleDerivedCoverAction_coverCup (a : Y ⟶ Y) (ha : a ≫ p = p) (h : i + j = n)
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) i)
    (y : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj N) j) :
    p.smallEtaleDerivedCoverAction Λ a ha _ n (p.smallEtaleDerivedCoverCup Λ M N h x y) =
      p.smallEtaleDerivedCoverCup Λ M N h (p.smallEtaleDerivedCoverAction Λ a ha M i x)
        (p.smallEtaleDerivedCoverAction Λ a ha N j y) := by
  simp only [smallEtaleDerivedCoverAction_eq_derivedCoverAction]
  exact Functor.derivedCoverAction_derivedCoverCup _ Λ _
    (Sheaf.tensorUnitIsoConstantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))
    (p.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm
    (p.tensorUnitIsoConstantSheaf_hom_comp_pullbackConstantSheafIso_inv Λ) _ _ h x y

/-- The automorphisms of `Y` over `X` act on `H^*(Y, p⁻¹ –)` compatibly with cup products. -/
theorem smallEtaleDerivedCoverActionHom_coverCup (g : (Aut (Over.mk p))ᵐᵒᵖ) (h : i + j = n)
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) i)
    (y : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj N) j) :
    p.smallEtaleDerivedCoverActionHom Λ _ n g (p.smallEtaleDerivedCoverCup Λ M N h x y) =
      p.smallEtaleDerivedCoverCup Λ M N h (p.smallEtaleDerivedCoverActionHom Λ M i g x)
        (p.smallEtaleDerivedCoverActionHom Λ N j g y) := by
  simp only [smallEtaleDerivedCoverActionHom_apply, smallEtaleDerivedCoverAction_coverCup]

end Cover

end AlgebraicGeometry.Scheme.Hom
