/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.FiniteLevel
public import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts.Retract
import TauCeti.CategoryTheory.Triangulated.Biproduct

/-!
# Direct summands of m-pseudo-coherent objects

A retract of an `m`-pseudo-coherent object in the derived category of a scheme is again
`m`-pseudo-coherent (`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentGE_of_retract`).

The argument is local since an upper bound on cohomology can vary from one open to another.
Above such a bound every summand has vanishing cohomology. Descending one degree at a time,
the split triangle for the complementary summand gives the result at the next level without
having to lift an idempotent to a strictly perfect approximation.

## References

* [Stacks Project, Lemma 20.47.6](https://stacks.math.columbia.edu/tag/08CE),
  the finite-level assertion for direct summands.
-/

public section

open CategoryTheory Limits DerivedCategory Pretriangulated

namespace AlgebraicGeometry.Scheme.Modules

universe w u

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {m : ℤ}
  {E F : DerivedCategory X.Modules}

private theorem isPseudoCoherentGE_of_retract_of_isLE (hF : isPseudoCoherentGE X m F)
    (r : Retract E F) (b : ℤ) [F.IsLE b] : isPseudoCoherentGE X m E := by
  induction m using Int.inductionOn' (b := b + 1) generalizing E with
  | zero | succ _ _ _ =>
    exact isPseudoCoherentGE_of_isZero_homology fun i hi ↦
      (F.isZero_of_isLE b i (by omega)).of_mono (r.map (homologyFunctor _ i)).i
  | pred n _ ih =>
    obtain ⟨G, ⟨e⟩⟩ := r.exists_iso_biprod
    -- The triangle G ⟶ G ⊞ E ⟶ E needs the assertion for G only at level n.
    let e' := e ≪≫ biprod.braiding E G
    have hG : isPseudoCoherentGE X n G :=
      ih (isPseudoCoherentGE_mono (by omega) _ hF)
        ((BinaryBiproduct.bicone G E).retract_left.trans e'.symm.retract)
    exact isPseudoCoherentGE_obj₃ (binaryBiproductTriangle_distinguished G E)
      (by simpa using hG) ((isPseudoCoherentGE X _).prop_of_iso e' hF)

/-- A retract in `D(𝒪_X)` of an `m`-pseudo-coherent object is `m`-pseudo-coherent. -/
theorem isPseudoCoherentGE_of_retract (hF : isPseudoCoherentGE X m F) (r : Retract E F) :
    isPseudoCoherentGE X m E := by
  choose U hx hU using exists_isLE_derivedRestrict_of_isPseudoCoherentGE hF
  let (x : X) : HasDerivedCategory (U x).toScheme.Modules := HasDerivedCategory.standard _
  refine (isPseudoCoherentGE_iff_of_isOpenCover (U := U) (.mk (eq_top_iff.2 fun x _ ↦
    TopologicalSpace.Opens.mem_iSup.2 ⟨x, hx x⟩)) m E).2 fun x ↦ ?_
  obtain ⟨b, _⟩ := hU x
  exact isPseudoCoherentGE_of_retract_of_isLE (isPseudoCoherentGE_derivedRestrict _ hF)
    (r.map (U x).ι.derivedRestrict) b

/-- At each fixed level, pseudo-coherence is closed under retracts. -/
instance : (isPseudoCoherentGE X m).IsStableUnderRetracts where
  of_retract r hF := isPseudoCoherentGE_of_retract hF r

end AlgebraicGeometry.Scheme.Modules
