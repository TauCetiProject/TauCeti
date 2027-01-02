/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Cover.Map
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Derived
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Intertwine

/-!
# Morphisms of covers act on derived étale cohomology

Let `p : Y ⟶ X` and `p' : Y' ⟶ X'` be morphisms of schemes and `g : X' ⟶ X`, `h : Y' ⟶ Y`
morphisms with `h ≫ p = p' ≫ g`, and let `Λ` be a ring. For a complex `M` in the derived category
`D(X_ét, Λ)` of sheaves of `Λ`-modules on the small étale site of `X`, the square induces a map on
hypercohomology

`h^♯ : Hⁿ(Y, p⁻¹ M) →+ Hⁿ(Y', p'⁻¹ g⁻¹ M)`,

the derived pullback along `h` followed by the coefficient identification
`h⁻¹ p⁻¹ ≅ (h ≫ p)⁻¹ = (p' ≫ g)⁻¹ ≅ p'⁻¹ g⁻¹` of
`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso` and the identification
`(g⁻¹ ⋙ p'⁻¹)' ≅ p'⁻¹' ∘ g⁻¹'` of derived functors (de Jong–van der Put, §3.6). This is
`AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap`, the instance on small étale sites of the
general construction `CategoryTheory.Functor.derivedCoverMap`, and the analogue for complexes of
`Λ`-modules of `AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap`, which acts on the cohomology of
abelian sheaves. No fibre product is assumed.

The map is natural in `M` for all shifted morphisms `M ⟶ M'⟦m⟧` of `D(X_ét, Λ)`, in particular it
commutes with the connecting morphisms of distinguished triangles, and it is `Λ`-linear when `Λ` is
commutative. For endomorphisms `a` of `Y` over `X` and `a'` of `Y'` over `X'` with `h ∘ a' = a ∘ h`,
it intertwines the actions of `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction`:
`a'^♮ ∘ h^♯ = h^♯ ∘ a^♮`
(`AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction_smallEtaleDerivedCoverMap`).

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap`: the map `h^♯`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap_apply`: `h^♯` is the general map
  `CategoryTheory.Functor.derivedCoverMap`, followed by the identification
  `(g⁻¹ ⋙ p'⁻¹)' M ≅ p'⁻¹' (g⁻¹' M)`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap_naturality`: naturality in `M`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverMap_smul`: `Λ`-linearity.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction_smallEtaleDerivedCoverMap`:
  `a'^♮ ∘ h^♯ = h^♯ ∘ a^♮`.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

universe w₁ w₂ w₃ w₄ u

open CategoryTheory Limits DerivedCategory

/-- The constant sheaf `Λ` on the small étale site of `X`, in degree `0`. -/
local notation "constΛ[" Λ ", " X "]" =>
  Functor.obj
    (singleFunctor (Sheaf (AlgebraicGeometry.Scheme.smallEtaleTopology X) (ModuleCat Λ)) 0)
    (Functor.obj (constantSheaf (AlgebraicGeometry.Scheme.smallEtaleTopology X) (ModuleCat Λ))
      (ModuleCat.of Λ Λ))

/-- The derived category `D(X, Λ)`. -/
local notation "D[" X ", " Λ "]" =>
  DerivedCategory (Sheaf (AlgebraicGeometry.Scheme.smallEtaleTopology X) (ModuleCat Λ))

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y X' Y' : Scheme.{u}} (p : Y ⟶ X) (p' : Y' ⟶ X') (g : X' ⟶ X) (h : Y' ⟶ Y)
  (w : h ≫ p = p' ≫ g) (Λ : Type u)

noncomputable section

section Ring

variable [Ring Λ] [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology X') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Y') (ModuleCat.{u} Λ))]

/-- **Morphisms of covers act on derived étale cohomology.** For a commutative square
`h ≫ p = p' ≫ g` of schemes and a complex `M` in `D(X_ét, Λ)`, the map
`h^♯ : Hⁿ(Y, p⁻¹ M) →+ Hⁿ(Y', p'⁻¹ g⁻¹ M)`: the derived pullback along `h`, followed by the
identification `h⁻¹ p⁻¹ M ≅ p'⁻¹ g⁻¹ M` induced by `smallEtalePullbackSquareIso` (de Jong–van der
Put, §3.6). The constant sheaves `Λ` are identified through `smallEtalePullbackConstantSheafIso`. -/
def smallEtaleDerivedCoverMap (M : D[X, Λ]) (n : ℤ) :
    ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n →+
      ShiftedHom constΛ[Λ, Y']
        ((p'.smallEtaleDerivedPullback Λ).obj ((g.smallEtaleDerivedPullback Λ).obj M)) n where
  toFun x :=
    (p.smallEtalePullback (ModuleCat.{u} Λ)).derivedCoverMap
        (p.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm
        (g.smallEtalePullback (ModuleCat.{u} Λ) ⋙ p'.smallEtalePullback (ModuleCat.{u} Λ))
        ((p'.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm ≪≫
          (p'.smallEtalePullback (ModuleCat.{u} Λ)).mapIso
            (g.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm)
        (h.smallEtalePullback (ModuleCat.{u} Λ))
        (g.smallEtalePullbackSquareIso p h p' (ModuleCat.{u} Λ) w) M n x ≫
      ((Functor.mapDerivedCategoryCompIso (g.smallEtalePullback (ModuleCat.{u} Λ))
        (p'.smallEtalePullback (ModuleCat.{u} Λ))).inv.app M)⟦n⟧'
  map_zero' := by simp
  map_add' x y := by simp

/-- `h^♯` is the general map `CategoryTheory.Functor.derivedCoverMap` of the square of inverse
images with comparison `smallEtalePullbackSquareIso`, followed by the identification
`(g⁻¹ ⋙ p'⁻¹)' M ≅ p'⁻¹' (g⁻¹' M)` of `mapDerivedCategoryCompIso`. -/
lemma smallEtaleDerivedCoverMap_apply (M : D[X, Λ]) {n : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n) :
    smallEtaleDerivedCoverMap p p' g h w Λ M n x =
      (p.smallEtalePullback (ModuleCat.{u} Λ)).derivedCoverMap
          (p.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm
          (g.smallEtalePullback (ModuleCat.{u} Λ) ⋙ p'.smallEtalePullback (ModuleCat.{u} Λ))
          ((p'.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm ≪≫
            (p'.smallEtalePullback (ModuleCat.{u} Λ)).mapIso
              (g.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm)
          (h.smallEtalePullback (ModuleCat.{u} Λ))
          (g.smallEtalePullbackSquareIso p h p' (ModuleCat.{u} Λ) w) M n x ≫
        ((Functor.mapDerivedCategoryCompIso (g.smallEtalePullback (ModuleCat.{u} Λ))
          (p'.smallEtalePullback (ModuleCat.{u} Λ))).inv.app M)⟦n⟧' :=
  (rfl)

/-- **Naturality in the coefficient complex.** `h^♯` commutes with composition by the inverse
images of any shifted morphism `f : M ⟶ M'⟦m⟧` of `D(X_ét, Λ)`, for instance a connecting
morphism of a distinguished triangle. -/
theorem smallEtaleDerivedCoverMap_naturality {M M' : D[X, Λ]} {n m n' : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n)
    (f : ShiftedHom M M' m) (hn : m + n = n') :
    smallEtaleDerivedCoverMap p p' g h w Λ M' n'
        (x.comp (f.map (p.smallEtaleDerivedPullback Λ)) hn) =
      (smallEtaleDerivedCoverMap p p' g h w Λ M n x).comp
        ((f.map (g.smallEtaleDerivedPullback Λ)).map (p'.smallEtaleDerivedPullback Λ)) hn := by
  rw [smallEtaleDerivedCoverMap_apply, smallEtaleDerivedCoverMap_apply,
    Functor.derivedCoverMap_naturality, ← ShiftedHom.comp_mk₀ _ 0 rfl,
    ← ShiftedHom.comp_mk₀ _ 0 rfl, ShiftedHom.comp_assoc _ _ _ hn (zero_add m) (by omega),
    ShiftedHom.comp_assoc _ _ _ (zero_add n) (add_zero m) (by omega)]
  congr 1
  rw [ShiftedHom.map_naturality, ShiftedHom.comp_map]

end Ring

section CommRing

variable [CommRing Λ] [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology X') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Y') (ModuleCat.{u} Λ))]

/-- For a commutative ring `Λ`, `h^♯` is `Λ`-linear. -/
@[simp]
theorem smallEtaleDerivedCoverMap_smul (M : D[X, Λ]) {n : ℤ} (r : Λ)
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n) :
    smallEtaleDerivedCoverMap p p' g h w Λ M n (r • x) =
      r • smallEtaleDerivedCoverMap p p' g h w Λ M n x := by
  rw [smallEtaleDerivedCoverMap_apply, smallEtaleDerivedCoverMap_apply,
    Functor.derivedCoverMap_smul, Linear.smul_comp]

end CommRing

section Intertwine

variable [Ring Λ] [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology X') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Y') (ModuleCat.{u} Λ))]

/-- **Morphisms of covers intertwine the actions on derived étale cohomology**: for a square
`h ≫ p = p' ≫ g` and endomorphisms `a` of `Y` over `X` and `a'` of `Y'` over `X'` with
`h ∘ a' = a ∘ h`, `a'^♮ ∘ h^♯ = h^♯ ∘ a^♮` on `Hⁿ(Y, p⁻¹ M) →+ Hⁿ(Y', p'⁻¹ g⁻¹ M)`
(de Jong–van der Put, §3.6). -/
theorem smallEtaleDerivedCoverAction_smallEtaleDerivedCoverMap (a : Y ⟶ Y) (ha : a ≫ p = p)
    (a' : Y' ⟶ Y') (ha' : a' ≫ p' = p') (hh : a' ≫ h = h ≫ a) (M : D[X, Λ]) {n : ℤ}
    (x : ShiftedHom constΛ[Λ, Y] ((p.smallEtaleDerivedPullback Λ).obj M) n) :
    p'.smallEtaleDerivedCoverAction Λ a' ha' ((g.smallEtaleDerivedPullback Λ).obj M) n
        (smallEtaleDerivedCoverMap p p' g h w Λ M n x) =
      smallEtaleDerivedCoverMap p p' g h w Λ M n (p.smallEtaleDerivedCoverAction Λ a ha M n x) := by
  rw [smallEtaleDerivedCoverMap_apply, smallEtaleDerivedCoverMap_apply,
    smallEtaleDerivedCoverAction_eq_derivedCoverAction,
    smallEtaleDerivedCoverAction_eq_derivedCoverAction,
    Functor.derivedCoverAction_comp_mapDerivedCategoryCompIso_inv _ _
      (g.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (ModuleCat.of Λ Λ)).symm,
    Functor.derivedCoverAction_derivedCoverMap _ _ _ _ _ _ _ _ _ _
      (h.smallEtalePullbackSquareIso a h a' _ hh.symm)]
  intro F
  simpa using map_smallEtalePullbackOverIso_comp_smallEtalePullbackSquareIso p p' g h w a ha a' ha'
    hh (ModuleCat.{u} Λ) F

end Intertwine

end

end AlgebraicGeometry.Scheme.Hom
