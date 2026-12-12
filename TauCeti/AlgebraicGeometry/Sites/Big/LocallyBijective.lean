/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Isomorphisms of big Zariski sheaves on affine schemes

A morphism of sheaves of sets on the big Zariski site over a scheme is an isomorphism
if its components at all affine test schemes are bijective.
-/

public section

open CategoryTheory Opposite

universe u w

namespace AlgebraicGeometry.Scheme

/-- An affine chart of the test scheme, equipped with its map to the base. -/
noncomputable abbrev overAffineCoverObj {S : Scheme.{u}} (T : Over S)
    (i : T.left.affineCover.I₀) : Over S :=
  Over.mk (T.left.affineCover.f i ≫ T.hom)

/-- Inclusion of an affine chart as a morphism of test schemes. -/
noncomputable def overAffineCoverHom {S : Scheme.{u}} (T : Over S) (i : T.left.affineCover.I₀) :
    overAffineCoverObj T i ⟶ T :=
  Over.homMk (T.left.affineCover.f i)

/-- The underlying morphism of an affine cover arrow is the affine chart inclusion. -/
@[simp]
theorem overAffineCoverHom_left {S : Scheme.{u}} (T : Over S) (i : T.left.affineCover.I₀) :
    (overAffineCoverHom T i).left = T.left.affineCover.f i :=
  (rfl)

instance {S : Scheme.{u}} (T : Over S) (i : T.left.affineCover.I₀) :
    IsAffine (overAffineCoverObj T i).left :=
  T.left.isAffine_affineCover i

instance {S : Scheme.{u}} (T : Over S) (i : T.left.affineCover.I₀) :
    IsOpenImmersion (overAffineCoverHom T i).left :=
  inferInstanceAs (IsOpenImmersion (T.left.affineCover.f i))

/-- A natural transformation between sheaves of sets on the big Zariski site is invertible
if its components over affine schemes are bijective. -/
theorem isIso_of_isSheaf_of_bijective_app_of_isAffine
    {S : Scheme.{u}} {P F : (Over S)ᵒᵖ ⥤ Type w}
    (hF : Presheaf.IsSheaf (zariskiTopology.over S) F) (η : P ⟶ F)
    (hP : Presheaf.IsSheaf (zariskiTopology.over S) P)
    (h : ∀ (T : Over S) [IsAffine T.left], Function.Bijective (η.app (op T))) : IsIso η := by
  let J := zariskiTopology.over S
  let φ : (⟨P, hP⟩ : Sheaf J (Type w)) ⟶ ⟨F, hF⟩ := ⟨η⟩
  have hcover (T : Over S) (R : Sieve T) (hR : ∀ i, R (overAffineCoverHom T i)) : R ∈ J T := by
    rw [GrothendieckTopology.mem_over_iff, Scheme.mem_grothendieckTopology_iff]
    refine ⟨T.left.affineCover, ?_⟩
    rintro _ _ ⟨i⟩
    exact (Sieve.overEquiv_iff R _).2 (hR i)
  have hbij (T : Over S) (i : T.left.affineCover.I₀) :
      Function.Bijective (η.app (op (overAffineCoverObj T i))) :=
    h (overAffineCoverObj T i)
  have hinj : Sheaf.IsLocallyInjective φ := by
    constructor
    rintro ⟨T⟩ x y hxy
    refine hcover T _ fun i ↦ (hbij T i).injective ?_
    simpa only [← NatTrans.naturality_apply] using
      congrArg (F.map (overAffineCoverHom T i).op) hxy
  have hsurj : Sheaf.IsLocallySurjective φ := by
    constructor
    intro T s
    exact hcover T _ fun i ↦ (hbij T i).surjective (F.map (overAffineCoverHom T i).op s)
  have : IsIso φ := (Sheaf.isLocallyBijective_iff_isIso φ).mp ⟨hinj, hsurj⟩
  exact (sheafToPresheaf J (Type w)).map_isIso φ

end AlgebraicGeometry.Scheme
