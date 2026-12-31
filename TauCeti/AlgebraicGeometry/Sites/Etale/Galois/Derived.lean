/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Derived
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic

/-!
# The Galois action on derived étale cohomology

Let `X` be a scheme over a commutative ring `R`, `Ω` an `R`-algebra and
`X_Ω = X ×_{Spec R} Spec Ω` the scalar extension (`TauCeti.genericFiber R Ω`), with projection
`pr : X_Ω ⟶ X`, and let `Λ` be a ring. For a complex `M` in the derived category
`D(X_ét, Λ)` of sheaves of `Λ`-modules on the small étale site of `X`, an `R`-algebra
automorphism `σ` of `Ω` acts on the hypercohomology `Hⁿ(X_Ω, pr⁻¹ M)` by `ρ(σ) := (σ_X)^♮`,
where `σ_X = id_X × Spec σ` (`TauCeti.genericFiberAut`) and `a ↦ a^♮` is the action
`AlgebraicGeometry.Scheme.Hom.smallEtaleDerivedCoverAction` of endomorphisms of the cover `pr`.
This is a left action, by `Λ`-linear automorphisms when `Λ` is commutative
(`TauCeti.smallEtaleDerivedGaloisLinearAction`), natural in `M` for all shifted morphisms
`M ⟶ M'⟦m⟧` of `D(X_ét, Λ)`, and in particular compatible with the connecting morphisms of
distinguished triangles. For any ring `Λ`, it commutes with right multiplication by `Λ` on the
constant sheaf (`TauCeti.smallEtaleDerivedGaloisAction_singleFunctor_map_comp`). It is the
analogue for complexes of `Λ`-modules of `TauCeti.smallEtaleGaloisAction`, which acts on the
cohomology of abelian sheaves.

For a field `k` and `Ω = k^sep = SeparableClosure k`, composing with restriction from the absolute
Galois group `G_k = Field.absoluteGaloisGroup k` gives the Galois action of `G_k` on
`Hⁿ(X_{k^sep}, pr⁻¹ M)`.

## Main declarations

* `TauCeti.smallEtaleDerivedGaloisAction R Ω toBase Λ M n`: the left action
  `Aut_R(Ω) →* AddMonoid.End (Hⁿ(X_Ω, pr⁻¹ M))`, `σ ↦ (σ_X)^♮`.
* `TauCeti.smallEtaleDerivedGaloisLinearAction R Ω toBase Λ M n`: for commutative `Λ`, the same
  action `Aut_R(Ω) →* Module.End Λ (Hⁿ(X_Ω, pr⁻¹ M))`.
* `TauCeti.smallEtaleDerivedGaloisAction_naturality`: naturality in `M`.
* `TauCeti.smallEtaleDerivedGaloisAction_singleFunctor_map_comp`,
  `TauCeti.smallEtaleDerivedAbsoluteGaloisAction_singleFunctor_map_comp`: compatibility with right
  multiplication by `Λ` on the constant sheaf, for any ring `Λ`.
* `TauCeti.smallEtaleDerivedAbsoluteGaloisAction k toBase Λ M n`: the action of
  `Field.absoluteGaloisGroup k` on `Hⁿ(X_{k^sep}, pr⁻¹ M)` through restriction to `k^sep`, and
  its `Λ`-linear form `TauCeti.smallEtaleDerivedAbsoluteGaloisLinearAction` for commutative `Λ`.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

universe w₁ w₂ u

open CategoryTheory Limits DerivedCategory AlgebraicGeometry

namespace TauCeti

noncomputable section

section General

variable (R Ω : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω]
variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) (Λ : Type u)

section Ring

variable [Ring Λ] [HasDerivedCategory.{w₁} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂}
    (Sheaf (genericFiber R Ω toBase).left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))

/-- **The Galois action on the derived étale cohomology of a scalar extension.** For a scheme `X`
over `R`, an `R`-algebra `Ω`, a ring `Λ` and a complex `M` in `D(X_ét, Λ)`, the left action of
the `R`-algebra automorphisms of `Ω` on `Hⁿ(X_Ω, pr⁻¹ M)`, where `pr : X_Ω ⟶ X` is the
projection of the scalar extension: `σ` acts by `(σ_X)^♮`, the derived pullback along
`σ_X = id_X × Spec σ` followed by the identification `σ_X⁻¹ pr⁻¹ ≅ pr⁻¹`. -/
def smallEtaleDerivedGaloisAction (n : ℤ) :
    (Ω ≃ₐ[R] Ω) →* AddMonoid.End (ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber R Ω toBase).left.smallEtaleTopology (ModuleCat.{u} Λ)).obj
        (ModuleCat.of Λ Λ)))
      (((genericFiberι R Ω toBase).smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj
        M) n) :=
  ((genericFiberι R Ω toBase).smallEtaleDerivedCoverActionHom Λ M n).comp
    (genericFiberAut R Ω toBase)

/-- `σ` acts by the cover action `(σ_X)^♮` of `σ_X = genericFiberMap R σ toBase`. -/
lemma smallEtaleDerivedGaloisAction_apply {n : ℤ} (σ : Ω ≃ₐ[R] Ω)
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber R Ω toBase).left.smallEtaleTopology (ModuleCat.{u} Λ)).obj
        (ModuleCat.of Λ Λ)))
      (((genericFiberι R Ω toBase).smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj
        M) n) :
    smallEtaleDerivedGaloisAction R Ω toBase Λ M n σ x =
      (genericFiberι R Ω toBase).smallEtaleDerivedCoverAction Λ
        (genericFiberMap R (σ : Ω →ₐ[R] Ω) toBase) (genericFiberMap_genericFiberι R _ toBase)
        M n x := by
  simp [smallEtaleDerivedGaloisAction]

/-- **Naturality in the coefficient complex.** The Galois action commutes with composition by the
inverse image of any shifted morphism `f : M ⟶ M'⟦m⟧` of `D(X_ét, Λ)`, for instance a connecting
morphism of a distinguished triangle. -/
theorem smallEtaleDerivedGaloisAction_naturality (σ : Ω ≃ₐ[R] Ω)
    {M' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))} {n m n' : ℤ}
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber R Ω toBase).left.smallEtaleTopology (ModuleCat.{u} Λ)).obj
        (ModuleCat.of Λ Λ)))
      (((genericFiberι R Ω toBase).smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj
        M) n)
    (f : ShiftedHom M M' m) (h : m + n = n') :
    smallEtaleDerivedGaloisAction R Ω toBase Λ M' n' σ (x.comp
        (f.map ((genericFiberι R Ω toBase).smallEtalePullback
          (ModuleCat.{u} Λ)).mapDerivedCategory) h) =
      (smallEtaleDerivedGaloisAction R Ω toBase Λ M n σ x).comp
        (f.map ((genericFiberι R Ω toBase).smallEtalePullback
          (ModuleCat.{u} Λ)).mapDerivedCategory) h := by
  simp only [smallEtaleDerivedGaloisAction_apply]
  exact Scheme.Hom.smallEtaleDerivedCoverAction_naturality _ _ _ _ _ x f h

/-- **Compatibility with the coefficient ring.** For any ring `Λ`, the Galois action commutes
with precomposition by the endomorphism of the constant sheaf `Λ` on `X_Ω` induced by an
endomorphism `g` of `Λ` as a left module over itself, that is, by right multiplication by `g 1`. -/
theorem smallEtaleDerivedGaloisAction_singleFunctor_map_comp (σ : Ω ≃ₐ[R] Ω)
    (g : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ Λ) {n : ℤ}
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber R Ω toBase).left.smallEtaleTopology (ModuleCat.{u} Λ)).obj
        (ModuleCat.of Λ Λ)))
      (((genericFiberι R Ω toBase).smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj
        M) n) :
    smallEtaleDerivedGaloisAction R Ω toBase Λ M n σ ((singleFunctor _ 0).map
        ((constantSheaf (genericFiber R Ω toBase).left.smallEtaleTopology
          (ModuleCat.{u} Λ)).map g) ≫ x) =
      (singleFunctor _ 0).map ((constantSheaf (genericFiber R Ω toBase).left.smallEtaleTopology
          (ModuleCat.{u} Λ)).map g) ≫
        smallEtaleDerivedGaloisAction R Ω toBase Λ M n σ x := by
  simp only [smallEtaleDerivedGaloisAction_apply]
  exact Scheme.Hom.smallEtaleDerivedCoverAction_singleFunctor_map_comp _ _ _ _ _ g x

end Ring

section CommRing

variable [CommRing Λ] [HasDerivedCategory.{w₁} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂}
    (Sheaf (genericFiber R Ω toBase).left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))

/-- For a commutative ring `Λ`, the Galois action `smallEtaleDerivedGaloisAction` on
`Hⁿ(X_Ω, pr⁻¹ M)` by `Λ`-linear maps: `σ` acts by `(σ_X)^♮`. -/
def smallEtaleDerivedGaloisLinearAction (n : ℤ) :
    (Ω ≃ₐ[R] Ω) →* Module.End Λ (ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber R Ω toBase).left.smallEtaleTopology (ModuleCat.{u} Λ)).obj
        (ModuleCat.of Λ Λ)))
      (((genericFiberι R Ω toBase).smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj
        M) n) :=
  ((genericFiberι R Ω toBase).smallEtaleDerivedCoverActionLinearHom Λ M n).comp
    (genericFiberAut R Ω toBase)

/-- The `Λ`-linear Galois action is the Galois action `smallEtaleDerivedGaloisAction`. -/
lemma smallEtaleDerivedGaloisLinearAction_apply {n : ℤ} (σ : Ω ≃ₐ[R] Ω)
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber R Ω toBase).left.smallEtaleTopology (ModuleCat.{u} Λ)).obj
        (ModuleCat.of Λ Λ)))
      (((genericFiberι R Ω toBase).smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj
        M) n) :
    smallEtaleDerivedGaloisLinearAction R Ω toBase Λ M n σ x =
      smallEtaleDerivedGaloisAction R Ω toBase Λ M n σ x := by
  simp [smallEtaleDerivedGaloisLinearAction, smallEtaleDerivedGaloisAction]

end CommRing

end General

section AbsoluteGaloisGroup

variable (k : Type u) [Field k] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of k)) (Λ : Type u)

section Ring

variable [Ring Λ] [HasDerivedCategory.{w₁} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂}
    (Sheaf (genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))

/-- **The Galois action on the derived étale cohomology of `X_{k^sep}`.** For a scheme `X` over a
field `k`, a ring `Λ` and a complex `M` in `D(X_ét, Λ)`, the left action of the absolute Galois
group `G_k = Field.absoluteGaloisGroup k` on `Hⁿ(X_{k^sep}, pr⁻¹ M)`, where
`X_{k^sep} = X ×_{Spec k} Spec k^sep` for the separable closure `k^sep = SeparableClosure k`:
`σ` acts through its restriction `σ|_{k^sep}` by `ρ(σ) = (σ|_{k^sep})_X^♮`. -/
def smallEtaleDerivedAbsoluteGaloisAction (n : ℤ) :
    Field.absoluteGaloisGroup k →* AddMonoid.End (ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology
        (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
        (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n) :=
  (smallEtaleDerivedGaloisAction k (SeparableClosure k) toBase Λ M n).comp
    (absoluteGaloisGroupRestrictEquiv k).toMonoidHom

/-- `σ ∈ G_k` acts on `Hⁿ(X_{k^sep}, pr⁻¹ M)` as its restriction to `k^sep` does. -/
lemma smallEtaleDerivedAbsoluteGaloisAction_apply {n : ℤ} (σ : Field.absoluteGaloisGroup k)
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology
        (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
        (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n) :
    smallEtaleDerivedAbsoluteGaloisAction k toBase Λ M n σ x =
      smallEtaleDerivedGaloisAction k (SeparableClosure k) toBase Λ M n
        (absoluteGaloisGroupRestrictEquiv k σ) x :=
  (rfl)

/-- **Compatibility with the coefficient ring.** For any ring `Λ`, the action of `G_k` commutes
with precomposition by the endomorphism of the constant sheaf `Λ` on `X_{k^sep}` induced by an
endomorphism `g` of `Λ` as a left module over itself, that is, by right multiplication by
`g 1`. -/
theorem smallEtaleDerivedAbsoluteGaloisAction_singleFunctor_map_comp
    (σ : Field.absoluteGaloisGroup k) (g : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ Λ) {n : ℤ}
    (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology
        (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
        (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n) :
    smallEtaleDerivedAbsoluteGaloisAction k toBase Λ M n σ ((singleFunctor _ 0).map
        ((constantSheaf (genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology
          (ModuleCat.{u} Λ)).map g) ≫ x) =
      (singleFunctor _ 0).map
          ((constantSheaf (genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology
            (ModuleCat.{u} Λ)).map g) ≫
        smallEtaleDerivedAbsoluteGaloisAction k toBase Λ M n σ x :=
  smallEtaleDerivedGaloisAction_singleFunctor_map_comp k (SeparableClosure k) toBase Λ M _ g x

end Ring

section CommRing

variable [CommRing Λ] [HasDerivedCategory.{w₁} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂}
    (Sheaf (genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))

/-- For a commutative ring `Λ`, the action `smallEtaleDerivedAbsoluteGaloisAction` of `G_k` on
`Hⁿ(X_{k^sep}, pr⁻¹ M)` by `Λ`-linear maps. -/
def smallEtaleDerivedAbsoluteGaloisLinearAction (n : ℤ) :
    Field.absoluteGaloisGroup k →* Module.End Λ (ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology
        (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
        (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n) :=
  (smallEtaleDerivedGaloisLinearAction k (SeparableClosure k) toBase Λ M n).comp
    (absoluteGaloisGroupRestrictEquiv k).toMonoidHom

/-- The `Λ`-linear action of `G_k` is the action `smallEtaleDerivedAbsoluteGaloisAction`. -/
lemma smallEtaleDerivedAbsoluteGaloisLinearAction_apply {n : ℤ}
    (σ : Field.absoluteGaloisGroup k) (x : ShiftedHom ((singleFunctor _ 0).obj
      ((constantSheaf (genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology
        (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))
      (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
        (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) n) :
    smallEtaleDerivedAbsoluteGaloisLinearAction k toBase Λ M n σ x =
      smallEtaleDerivedAbsoluteGaloisAction k toBase Λ M n σ x :=
  smallEtaleDerivedGaloisLinearAction_apply k (SeparableClosure k) toBase Λ M _ x

end CommRing

end AbsoluteGaloisGroup

end

end TauCeti
