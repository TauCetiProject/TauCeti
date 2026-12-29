/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Over
import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# Isomorphisms of big Zariski sheaves on affine schemes

A morphism of sheaves of sets on the big Zariski site over a scheme is an isomorphism
if its components at all affine test schemes are bijective.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u w

namespace TauCeti.AlgebraicGeometry

/-- A natural transformation between sheaves of sets on the big Zariski site is invertible
if its components over affine schemes are bijective. -/
theorem isIso_of_isSheaf_of_bijective_app_of_isAffine
    {S : Scheme.{u}} {P F : (Over S)ᵒᵖ ⥤ Type w}
    (hF : Presheaf.IsSheaf (Scheme.zariskiTopology.over S) F) (η : P ⟶ F)
    (hP : Presheaf.IsSheaf (Scheme.zariskiTopology.over S) P)
    (h : ∀ (T : Over S) [IsAffine T.left], Function.Bijective (η.app (op T))) : IsIso η := by
  let J := Scheme.zariskiTopology.over S
  let φ : (⟨P, hP⟩ : Sheaf J (Type w)) ⟶ ⟨F, hF⟩ := ⟨η⟩
  let E (T : Over S) := T.left.affineOneHypercover.over T
  have hcover (T : Over S) (R : Sieve T) (hR : ∀ i, R ((E T).f i)) : R ∈ J T :=
    J.superset_covering
      ((Sieve.generate_le_iff _ _).mpr (Presieve.ofArrows_le_iff.mpr hR)) (E T).mem₀
  have hbij (T : Over S) (i : (E T).I₀) :
      Function.Bijective (η.app (op ((E T).X i))) := by
    have : IsAffine ((E T).X i).left := T.left.isAffine_affineCover i
    exact h ((E T).X i)
  have hinj : Sheaf.IsLocallyInjective φ := by
    constructor
    rintro ⟨T⟩ x y hxy
    refine hcover T _ fun i ↦ (hbij T i).injective ?_
    simpa only [← NatTrans.naturality_apply] using
      congrArg (F.map ((E T).f i).op) hxy
  have hsurj : Sheaf.IsLocallySurjective φ := by
    constructor
    intro T s
    exact hcover T _ fun i ↦ (hbij T i).surjective (F.map ((E T).f i).op s)
  have : IsIso φ := (Sheaf.isLocallyBijective_iff_isIso φ).mp ⟨hinj, hsurj⟩
  exact (sheafToPresheaf J (Type w)).map_isIso φ

end TauCeti.AlgebraicGeometry
