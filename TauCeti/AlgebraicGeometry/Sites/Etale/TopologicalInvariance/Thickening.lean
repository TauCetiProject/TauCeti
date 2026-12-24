/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Gluing
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.RingTheory.Smooth.Lifting

/-!
# Topological invariance of the small étale site for thickenings

Let `i : Z ⟶ X` be a thickening, that is, a surjective closed immersion. Then base change along `i`
is an equivalence `X.Etale ⥤ Z.Etale`
(`AlgebraicGeometry.Scheme.Hom.isEquivalence_smallEtaleBaseChange_of_isThickening`). This applies to
the reduction `X_red ⟶ X`. There are no finiteness hypotheses, the ideal sheaf of `i` need not be
nilpotent, and no prime is assumed to vanish on `X`. This is Stacks, Tag 04DZ, for surjective closed
immersions.

Full faithfulness holds for every universal homeomorphism
(`AlgebraicGeometry.Scheme.Hom.full_smallEtaleBaseChange`), and essential surjectivity reduces to
affine schemes (`AlgebraicGeometry.Scheme.Hom.essSurj_smallEtaleBaseChange_of_isAffineOpen`). There
it says that étale algebras lift along surjective ring maps
(`Algebra.Etale.exists_tensorProduct_algEquiv_of_surjective`).

## References

* The Stacks Project, [Tag 04DZ](https://stacks.math.columbia.edu/tag/04DZ), topological
  invariance of the small étale site.
-/

public section

universe u

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsThickening i]

/-- **Étale schemes lift along thickenings.** Every étale scheme over `Z` is the base change along
the thickening `i : Z ⟶ X` of an étale `X`-scheme. -/
instance essSurj_smallEtaleBaseChange_of_isThickening : i.smallEtaleBaseChange.EssSurj := by
  -- An affine étale scheme over `Spec B` lifts along `Spec B ⟶ Spec A` for `A → B` surjective.
  have key {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (hφ : Function.Surjective φ)
      {V : Scheme.{u}} [IsAffine V] (v : V ⟶ Spec (.of B)) [Etale v] :
      ∃ (W : Scheme.{u}) (w : W ⟶ Spec (.of A)) (g : V ⟶ W),
        Etale w ∧ IsPullback g v w (Spec.map (CommRingCat.ofHom φ)) := by
    let _ : Algebra A B := φ.toAlgebra
    let _ : Algebra B Γ(V, ⊤) := ((Scheme.ΓSpecIso (.of B)).inv ≫ v.appTop).hom.toAlgebra
    have : Algebra.Etale B Γ(V, ⊤) := (v.etale_iff_algebraEtale rfl).mp ‹_›
    obtain ⟨C, _, _, _, ⟨e⟩⟩ :=
      Algebra.Etale.exists_tensorProduct_algEquiv_of_surjective A B Γ(V, ⊤) hφ
    obtain ⟨g, hg⟩ := exists_isPullback_of_algEquiv_tensorProduct v rfl e.symm
    exact ⟨_, _, g, etale_specAlgebraMap (R := A) (A := C), hg⟩
  refine i.essSurj_smallEtaleBaseChange_of_isAffineOpen fun U hU V _ v _ ↦ ?_
  have : IsAffine U := hU
  have : IsClosedImmersion (i ∣_ U) :=
    IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) inferInstance U
  exact key (i ∣_ U).appTop.hom ((i ∣_ U).app_surjective ⊤ (isAffineOpen_top U)) v

/-- **Topological invariance of the small étale site for thickenings** (Stacks, Tag 04DZ). Base
change along a thickening `i : Z ⟶ X` is an equivalence from étale `X`-schemes to étale
`Z`-schemes. -/
instance isEquivalence_smallEtaleBaseChange_of_isThickening :
    i.smallEtaleBaseChange.IsEquivalence where

end AlgebraicGeometry.Scheme.Hom
