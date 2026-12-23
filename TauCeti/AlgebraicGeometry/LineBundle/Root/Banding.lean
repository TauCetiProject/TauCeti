/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Root.Automorphisms
public import TauCeti.AlgebraicGeometry.Sites.Big.Kummer
public import TauCeti.CategoryTheory.Sites.Descent.Banding

/-!
# The roots-of-unity band of the root pseudofunctor

The scalar identifications of automorphisms of roots with roots of unity give an abelian
banding of the root pseudofunctor by the sheaf μₙ. The banding exists for all exponents,
including when the root pseudofunctor is not a gerbe.
-/

public section

open CategoryTheory
open _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundle.Root

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- The root pseudofunctor is canonically banded by the sheaf of roots of unity on any topology
on schemes coarser than the fpqc topology. -/
def abelianBanding (L : InvertibleSheaf X) (n : ℕ) (J : GrothendieckTopology Scheme.{u})
    [(𝟭 (Over X)).IsContinuous (J.over X) (Scheme.fpqcTopology.over X)] :
    (pseudofunctor L n).AbelianBanding (J.over X) (Scheme.kummerSequence X J n).X₁ where
  -- The multiplicative group of sections of the Kummer kernel is the group of roots of unity.
  mulEquiv U R := R.rootsOfUnityMulEquivAut
  mapAut_mulEquiv {U V} f R a := by
    -- The pseudofunctor's fibres and coefficient groups are the root groupoids and roots of unity.
    change Root ((InvertibleSheaf.pullback U.hom).obj L) n at R
    change rootsOfUnity n Γ(U.left, ⊤) at a
    change (restriction (Over.w f) L n).mapAut R (R.rootsOfUnityMulEquivAut a) =
      ((restriction (Over.w f) L n).obj R).rootsOfUnityMulEquivAut
        (restrictRootsOfUnity f.left.appTop.hom n a)
    rw [Functor.comp_mapAut, pullback_mapAut_rootsOfUnityMulEquivAut,
      mapIso_mapAut_rootsOfUnityMulEquivAut]
    -- On objects, `restriction` is by definition `pullback` followed by `mapIso`. Rewriting with
    -- `Functor.comp_obj` is not type correct, as the types of both sides depend on this object.
    rfl
  autMulEquivOfIso_mulEquiv e a := autMulEquivOfIso_rootsOfUnityMulEquivAut e a

/-- The fibrewise identification of the band is the scalar automorphism equivalence. -/
-- For simplification on underlying morphisms use `abelianBanding_mulEquiv_apply_hom`, which
-- avoids rewriting a term whose category instance is that of the pseudofunctor's fibre.
lemma abelianBanding_mulEquiv (L : InvertibleSheaf X) (n : ℕ)
    (J : GrothendieckTopology Scheme.{u})
    [(𝟭 (Over X)).IsContinuous (J.over X) (Scheme.fpqcTopology.over X)]
    (U : Over X) (R : Root ((InvertibleSheaf.pullback U.hom).obj L) n) :
    (abelianBanding L n J).mulEquiv U R = R.rootsOfUnityMulEquivAut := (rfl)

/-- A section of μₙ acts on the underlying root line bundle by scalar multiplication. -/
@[simp]
lemma abelianBanding_mulEquiv_apply_hom (L : InvertibleSheaf X) (n : ℕ)
    (J : GrothendieckTopology Scheme.{u})
    [(𝟭 (Over X)).IsContinuous (J.over X) (Scheme.fpqcTopology.over X)]
    (U : Over X) (R : Root ((InvertibleSheaf.pullback U.hom).obj L) n)
    (a : rootsOfUnity n Γ(U.left, ⊤)) :
    ((abelianBanding L n J).mulEquiv U R a).asIso.hom.left.iso.hom.hom =
      R.lineBundle.obj.globalSectionsSmul (a : Γ(U.left, ⊤)ˣ) := by
  rw [abelianBanding_mulEquiv]
  -- The goal still composes in the fibre of the pseudofunctor, which is by definition the groupoid
  -- `Root`; `rw` does not unfold this category instance.
  exact R.rootsOfUnityMulEquivAut_apply_hom a

end

end TauCeti.AlgebraicGeometry.LineBundle.Root
