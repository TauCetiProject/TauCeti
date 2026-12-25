/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Cokernel
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Image

/-!
# Invariance of Fitting ideal sheaves under twisting by a line bundle

Tensoring a finite-type quasi-coherent `𝒪_X`-module `N` by an invertible sheaf `K` does not change
any of its Fitting ideal sheaves: on an open cover trivializing `K`, the pullback of `N ⊗ K` is
isomorphic to the pullback of `N`, and Fitting ideal sheaves commute with arbitrary pullback and
depend only on the isomorphism class of the module.

## Main results

* `AlgebraicGeometry.Scheme.Modules.fittingIdeal_tensor_of_isInvertible`:
  `Fitt_k(N ⊗ K) = Fitt_k(N)` for every `k : ℕ`, finite-type quasi-coherent `N`, and invertible
  sheaf `K`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.imageIdealSheaf_twistedToUnit`: the image ideal
  sheaf of a map of line bundles twisted into the structure sheaf is the zeroth Fitting ideal
  sheaf of its cokernel.

## References

* [The Stacks Project, Tag 0C3C](https://stacks.math.columbia.edu/tag/0C3C) (Fitting ideals of
  finite-type quasi-coherent modules).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

/-- Tensoring a finite-type quasi-coherent `𝒪_X`-module `N` by an invertible `𝒪_X`-module `K`
leaves all of its Fitting ideal sheaves unchanged. -/
theorem fittingIdeal_tensor_of_isInvertible {X : Scheme.{u}} (N : X.Modules) [N.IsQuasicoherent]
    [N.IsFiniteType] (K : X.Modules) [hK : SheafOfModules.isInvertible X K] (k : ℕ) :
    (N ⊗ K).fittingIdeal
        (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) k =
      N.fittingIdeal
        (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) k := by
  obtain ⟨ι, W, hW, htriv⟩ :=
    (SheafOfModules.isInvertible_iff_exists_isOpenCover (X := X) (M := K)).mp hK
  refine Scheme.IdealSheafData.ext_of_comap_openCover (X.openCoverOfIsOpenCover W hW) fun i ↦ ?_
  -- `(X.openCoverOfIsOpenCover W hW).f i` is `(W i).ι`, whereas `rw` fails implicit checking on
  -- `U.2 : U ∈ X.affineOpens` inside the finiteness witness of `fittingIdeal`.
  change ((N ⊗ K).fittingIdeal _ k).comap (W i).ι = (N.fittingIdeal _ k).comap (W i).ι
  rw [← Scheme.Modules.fittingIdeal_pullback (W i).ι (N ⊗ K) k,
    ← Scheme.Modules.fittingIdeal_pullback (W i).ι N k]
  let eK : (Scheme.Modules.pullback (W i).ι).obj K ≅ 𝟙_ (W i : Scheme).Modules :=
    ((Scheme.Modules.restrictFunctorIsoPullback (W i).ι).app K).symm ≪≫ (htriv i).some.symm
  let e : (Scheme.Modules.pullback (W i).ι).obj (N ⊗ K) ≅
      (Scheme.Modules.pullback (W i).ι).obj N :=
    asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (W i).ι) N K) ≪≫
      whiskerLeftIso ((Scheme.Modules.pullback (W i).ι).obj N) eK ≪≫
      ρ_ ((Scheme.Modules.pullback (W i).ι).obj N)
  exact Scheme.Modules.fittingIdeal_congr _ e k

end

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open Limits

/-- Twisting a map `φ : L₁ ⟶ L₂` of line bundles by the dual of `L₂` gives a map into the
structure sheaf whose image ideal sheaf is the zeroth Fitting ideal sheaf of `cokernel φ`. -/
theorem imageIdealSheaf_twistedToUnit {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X)
    (φ : L₁.obj ⟶ L₂.obj) :
    (twistedToUnit L₁ L₂ φ).imageIdealSheaf =
      (cokernel φ).fittingIdeal
        (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0 := by
  rw [Scheme.Modules.Hom.imageIdealSheaf_eq_fittingIdeal_cokernel]
  exact (Scheme.Modules.fittingIdeal_congr _ (cokernelTwistedToUnitIso L₁ L₂ φ) 0).trans
    (Scheme.Modules.fittingIdeal_tensor_of_isInvertible (cokernel φ) (dual L₂).obj 0)

/-- The zero ideal of a map of line bundles is invariant under isomorphisms of the map. -/
theorem imageIdealSheaf_twistedToUnit_congr {Y : Scheme.{u}}
    (A B A' B' : InvertibleSheaf Y) (a : A.obj ⟶ B.obj) (a' : A'.obj ⟶ B'.obj)
    (s : A.obj ≅ A'.obj) (t : B.obj ≅ B'.obj) (h : a ≫ t.hom = s.hom ≫ a') :
    (InvertibleSheaf.twistedToUnit A B a).imageIdealSheaf =
      (InvertibleSheaf.twistedToUnit A' B' a').imageIdealSheaf := by
  rw [InvertibleSheaf.imageIdealSheaf_twistedToUnit, InvertibleSheaf.imageIdealSheaf_twistedToUnit]
  exact Scheme.Modules.fittingIdeal_cokernel_congr s t h 0

end TauCeti.AlgebraicGeometry.InvertibleSheaf
