/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Tilting.Basic
public import TauCeti.CategoryTheory.ObjectProperty.CotorsionPair.FiniteResolution
import TauCeti.Algebra.Category.FGModuleCat.Approximation.AdditiveClosure
import TauCeti.Algebra.Category.FGModuleCat.Generator.Basic
import TauCeti.CategoryTheory.Exact.ExtOrthogonal.AdditiveClosure
import TauCeti.CategoryTheory.ObjectProperty.Approximation.Orthogonal
import TauCeti.CategoryTheory.ObjectProperty.Resolving.ExtOrthogonal

/-!
# Perpendicular categories of classical tilting and cotilting modules

For a tilting module `T` over an Artin algebra, the double perpendicular of `add T`
consists of the modules with finite `add T`-coresolutions. A projective dimension bound
on `T` bounds the required coresolution length.
The two perpendiculars form a complete hereditary cotorsion pair with intersection `add T`.

The tilting results only need a left Noetherian ring with right approximations by
`add T` and, after the intersection formula, enough injectives in the finite module category.
For a cotilting module over an Artin algebra, the double perpendicular consists of
the modules with finite `add T`-resolutions. An injective dimension bound on `T`
bounds the required resolution length.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Theorem 5.5.
* O. Iyama and X. Zhang, *Tilting modules over Auslander–Gorenstein algebras*,
  Pacific Journal of Mathematics 298 (2019), 399–416, Theorem 2.1.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Abelian CategoryTheory.ObjectProperty Opposite TauCeti

universe u v

attribute [local instance] hasExt_of_enoughProjectives

variable {A : Type u} [Ring A] {T : FGModuleCat.{u} A}

namespace IsClassicalTilting

variable [IsNoetherianRing A] (hfin : (additiveClosure T).IsContravariantlyFinite)

include hfin

/-- Every object of the tilting perpendicular is a quotient of an object of `add T`
with kernel still in the perpendicular. -/
theorem exists_epi_of_positiveExtRightOrthogonal (hT : T.IsClassicalTilting) :
    ∀ ⦃Y⦄, (additiveClosure T).positiveExtRightOrthogonal.{u} Y →
      ∃ (B : FGModuleCat A) (p : B ⟶ Y), (additiveClosure T) B ∧ Epi p ∧
        (additiveClosure T).positiveExtRightOrthogonal.{u} (Limits.kernel p) := by
  intro Y hY
  exact hfin.exists_epi_of_positiveExtRightOrthogonal
    (additiveClosure_le_positiveExtRightOrthogonal_iff.2 hT.selfExt)
    (FGModuleCat.isSeparator A) hT.coresolution hY

/-- The two perpendicular classes of a tilting module intersect in its additive closure. -/
theorem inf_eq_additiveClosure (hT : T.IsClassicalTilting) :
    (additiveClosure T).positiveExtRightOrthogonal.{u}.positiveExtLeftOrthogonal.{u} ⊓
      (additiveClosure T).positiveExtRightOrthogonal.{u} = additiveClosure T := by
  exact (additiveClosure T)
    |>.positiveExtLeftOrthogonal_positiveExtRightOrthogonal_inf_positiveExtRightOrthogonal_eq.{u}
    (hT.exists_epi_of_positiveExtRightOrthogonal hfin)
    (additiveClosure_le_positiveExtRightOrthogonal_iff.2 hT.selfExt)

variable [EnoughInjectives (FGModuleCat.{u} A)]

/-- The tilting perpendiculars give special approximations in both directions. -/
theorem isCompleteHereditaryCotorsionPair (hT : T.IsClassicalTilting) :
    (additiveClosure T).positiveExtRightOrthogonal.{u}.positiveExtLeftOrthogonal.{u}
      |>.IsCompleteHereditaryCotorsionPair.{u}
        (additiveClosure T).positiveExtRightOrthogonal.{u} := by
  obtain ⟨n, hd⟩ := hT.exists_hasProjectiveDimensionLE
  exact (additiveClosure T).isCompleteHereditaryCotorsionPair_of_hasFiniteCoresolution.{u}
    (hT.exists_epi_of_positiveExtRightOrthogonal hfin) fun M ↦
      hasFiniteResolutionOfLength.le_hasFiniteResolution _
        ((additiveClosure T)
          |>.hasFiniteCoresolutionOfLength_positiveExtRightOrthogonal.{u}
            IsARCoresolving.exists_mono (hasProjectiveDimensionLE_of_additiveClosure hd) M)

/-- A projective dimension bound on the tilting module bounds the length
of the coresolution required for membership in the double perpendicular. -/
theorem hasFiniteCoresolutionOfLength_eq (hT : T.IsClassicalTilting)
    {n : ℕ} (hd : HasProjectiveDimensionLE T n) :
    ((additiveClosure T).op.hasFiniteResolutionOfLength n).unop =
      (additiveClosure T).positiveExtRightOrthogonal.{u}.positiveExtLeftOrthogonal.{u} := by
  exact (additiveClosure T)
    |>.hasFiniteCoresolutionOfLength_eq_positiveExtLeftOrthogonal_positiveExtRightOrthogonal.{u}
    (hT.exists_epi_of_positiveExtRightOrthogonal hfin) IsARCoresolving.exists_mono
    (hasProjectiveDimensionLE_of_additiveClosure hd)

/-- Finite coresolutions by `add T` characterize the double perpendicular. -/
theorem hasFiniteCoresolution_eq (hT : T.IsClassicalTilting) :
    (additiveClosure T).op.hasFiniteResolution.unop =
      (additiveClosure T).positiveExtRightOrthogonal.{u}.positiveExtLeftOrthogonal.{u} := by
  obtain ⟨n, hd⟩ := hT.exists_hasProjectiveDimensionLE
  refine le_antisymm
    ((additiveClosure T)
      |>.hasFiniteCoresolution_le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal.{u}) ?_
  exact fun M hM ↦ hasFiniteResolutionOfLength.le_hasFiniteResolution _
    ((hT.hasFiniteCoresolutionOfLength_eq hfin hd).ge M hM)

end IsClassicalTilting

namespace IsClassicalCotilting

variable {R : Type v} [CommRing R] [IsArtinianRing R] [Small.{u} R]
  [Algebra R A] [Module.Finite R A]
  {E : Type u} [AddCommGroup E] [Module R E] {f : R ⧸ Ring.jacobson R →ₗ[R] E}
  {hf : IsInjectiveEnvelope f}

private theorem exists_mono (hT : T.IsClassicalCotilting hf) :
    letI := IsArtinianRing.of_finite R A
    ∀ ⦃Y⦄, (additiveClosure T).positiveExtLeftOrthogonal.{u} Y →
      ∃ (B : FGModuleCat A) (i : Y ⟶ B), (additiveClosure T) B ∧ Mono i ∧
        (additiveClosure T).positiveExtLeftOrthogonal.{u} (Limits.cokernel i) := by
  have := IsArtinianRing.of_finite R A
  intro Y hY
  have h := isFunctoriallyFinite_iff.1 (isFunctoriallyFinite_additiveClosure R T)
  exact h.2.exists_mono_of_positiveExtLeftOrthogonal
    (additiveClosure_le_positiveExtLeftOrthogonal_iff.2 hT.selfExt)
    hf.isCoseparator_fgModuleCatMatlisDualRegular hT.resolution hY

/-- The two perpendicular classes of a cotilting module intersect in its additive closure. -/
theorem inf_eq_additiveClosure (hT : T.IsClassicalCotilting hf) :
    letI := IsArtinianRing.of_finite R A
    (additiveClosure T).positiveExtLeftOrthogonal.{u}.positiveExtRightOrthogonal.{u} ⊓
      (additiveClosure T).positiveExtLeftOrthogonal.{u} = additiveClosure T := by
  have := IsArtinianRing.of_finite R A
  exact (additiveClosure T)
    |>.positiveExtRightOrthogonal_positiveExtLeftOrthogonal_inf_positiveExtLeftOrthogonal_eq.{u}
    hT.exists_mono (additiveClosure_le_positiveExtLeftOrthogonal_iff.2 hT.selfExt)

/-- The cotilting perpendiculars give special approximations in both directions. -/
theorem isCompleteHereditaryCotorsionPair (hT : T.IsClassicalCotilting hf) :
    letI := IsArtinianRing.of_finite R A
    (additiveClosure T).positiveExtLeftOrthogonal.{u}.IsCompleteHereditaryCotorsionPair.{u}
      (additiveClosure T).positiveExtLeftOrthogonal.{u}.positiveExtRightOrthogonal.{u} := by
  have := IsArtinianRing.of_finite R A
  obtain ⟨n, hd⟩ := hT.exists_hasInjectiveDimensionLE
  exact (additiveClosure T).isCompleteHereditaryCotorsionPair_of_hasFiniteResolution.{u}
    hT.exists_mono fun M ↦
      hasFiniteResolutionOfLength.le_hasFiniteResolution _
        ((additiveClosure T)
          |>.hasFiniteResolutionOfLength_positiveExtLeftOrthogonal.{u}
            IsARResolving.exists_epi (hasInjectiveDimensionLE_of_additiveClosure hd) M)

/-- An injective dimension bound on the cotilting module bounds the length
of the resolution required for membership in the double perpendicular. -/
theorem hasFiniteResolutionOfLength_eq (hT : T.IsClassicalCotilting hf)
    {n : ℕ} (hd : letI := IsArtinianRing.of_finite R A; HasInjectiveDimensionLE T n) :
    letI := IsArtinianRing.of_finite R A
    (additiveClosure T).hasFiniteResolutionOfLength n =
      (additiveClosure T).positiveExtLeftOrthogonal.{u}.positiveExtRightOrthogonal.{u} := by
  have := IsArtinianRing.of_finite R A
  exact (additiveClosure T)
    |>.hasFiniteResolutionOfLength_eq_positiveExtRightOrthogonal_positiveExtLeftOrthogonal.{u}
    hT.exists_mono IsARResolving.exists_epi (hasInjectiveDimensionLE_of_additiveClosure hd)

/-- Finite resolutions by `add T` characterize the double perpendicular. -/
theorem hasFiniteResolution_eq (hT : T.IsClassicalCotilting hf) :
    letI := IsArtinianRing.of_finite R A
    (additiveClosure T).hasFiniteResolution =
      (additiveClosure T).positiveExtLeftOrthogonal.{u}.positiveExtRightOrthogonal.{u} := by
  have := IsArtinianRing.of_finite R A
  obtain ⟨n, hd⟩ := hT.exists_hasInjectiveDimensionLE
  refine le_antisymm
    ((additiveClosure T)
      |>.hasFiniteResolution_le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal.{u}) ?_
  exact fun M hM ↦ hasFiniteResolutionOfLength.le_hasFiniteResolution _
    ((hT.hasFiniteResolutionOfLength_eq hd).ge M hM)

end IsClassicalCotilting

end FGModuleCat
