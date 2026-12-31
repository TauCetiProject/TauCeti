/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Restrict

/-!
# Forgetting part of a multiplicative level structure

For positive levels `d ∣ N`, restricting a marking along `μ_d ↪ μ_N` defines a morphism
`multiplicativeLevelForget` of moduli problems over any base. It induces the forgetful morphism
`Y_μ(N) → Y_μ(d)` whenever both problems are representable.

The construction uses `EllipticCurveGeom.muHomRestrict` and follows the natural transformation
`multiplicativeLevelDiamondHom`. No invertibility of the levels on the base is required.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.ModuliProblem

open EllipticCurveGeom

variable {B : Scheme} {d N : ℕ} [NeZero d] [NeZero N]

private noncomputable def forgetApp (h : d ∣ N) (X : EllObj B)
    (α : (multiplicativeLevel B N).obj (op X)) : (multiplicativeLevel B d).obj (op X) :=
  (multiplicativeLevelEquiv X).symm (by
    let β := multiplicativeLevelEquiv X α
    obtain ⟨_, _⟩ := β.property
    exact ⟨muHomRestrict h β.val, inferInstance, inferInstance⟩)

private theorem forgetApp_map (h : d ∣ N) {X Y : EllObj B} (φ : Y ⟶ X)
    (α : (multiplicativeLevel B N).obj (op X)) :
    forgetApp h Y ((multiplicativeLevel B N).map φ.op α) =
      (multiplicativeLevel B d).map φ.op (forgetApp h X α) := by
  apply (multiplicativeLevelEquiv Y).injective
  apply Subtype.ext
  obtain ⟨_, _⟩ := (multiplicativeLevelEquiv X α).property
  simp only [forgetApp, Equiv.apply_symm_apply, multiplicativeLevelEquiv_map,
    muHomPullback_muHomRestrict]

/-- Forget part of a multiplicative level structure by restricting the embedding to `μ_d`. -/
noncomputable def multiplicativeLevelForget (h : d ∣ N) :
    multiplicativeLevel B N ⟶ multiplicativeLevel B d where
  app X := TypeCat.ofHom (forgetApp h X.unop)
  naturality X Y φ := by
    ext α
    exact forgetApp_map h φ.unop α

/-- The underlying embedding of a forgotten level structure is the restricted embedding. -/
@[simp]
theorem multiplicativeLevelEquiv_multiplicativeLevelForget_app (h : d ∣ N) (X : EllObj B)
    (α : (multiplicativeLevel B N).obj (op X)) :
    (multiplicativeLevelEquiv X ((multiplicativeLevelForget h).app (op X) α)).val =
      @muHomRestrict _ _ _ _ _ _ h (multiplicativeLevelEquiv X α).val
        (multiplicativeLevelEquiv X α).property.1 := by
  simp [multiplicativeLevelForget, forgetApp]

/-- Forgetting to the same level acts as the identity. -/
@[simp]
theorem multiplicativeLevelForget_self :
    multiplicativeLevelForget (B := B) (dvd_refl N) = 𝟙 _ := by
  ext X α : 2
  simp

/-- Forgetting in two steps agrees with forgetting directly. -/
@[simp]
theorem multiplicativeLevelForget_comp {e : ℕ} [NeZero e] (h : d ∣ N) (h' : e ∣ d) :
    multiplicativeLevelForget (B := B) h ≫ multiplicativeLevelForget h' =
      multiplicativeLevelForget (h'.trans h) := by
  ext X α : 2
  simp

end TauCeti.AlgebraicGeometry.ModuliProblem
