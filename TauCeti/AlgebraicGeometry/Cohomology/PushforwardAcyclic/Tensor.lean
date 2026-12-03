/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Cohomology of twists along an affine morphism

For an affine morphism `f : X ⟶ Y`, a quasi-coherent `𝒪_X`-module `F` and an invertible sheaf
`L` on `Y`, the projection formula `(f_* F) ⊗ L ≅ f_* (F ⊗ f^* L)` and the vanishing of the
higher direct images of quasi-coherent modules along `f` identify `H^q(X, F ⊗ f^* L)` with
`H^q(Y, f_* F ⊗ L)`. In particular one vanishes if and only if the other does. This is the
reduction used to transport Serre vanishing along a finite morphism to projective space.

The closed-immersion version, which needs no quasi-coherence hypothesis on `F`, is
`AlgebraicGeometry.Scheme.Hom.subsingleton_cohomology_tensor_pullback_iff_pushforward_tensor`.
The comparison for finite morphisms to projective space is adapted from the QPainleve project
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0), file
`QPainleve/AlgebraicGeometry/Cohomology/ProjectiveSpace/SerreVanishing.lean`.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.5.1(d) and Exercise III.4.1.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory BraidedCategory

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules Scheme.Modules

universe u

noncomputable section

/-- **Cohomology vanishing for twists along an affine morphism.** For an affine morphism
`f : X ⟶ Y`, a quasi-coherent sheaf `F` on `X`, an invertible sheaf `L` on `Y`, and an
identification `epb : f^* L ≅ K`, `H^q(X, F ⊗ K)` vanishes if and only if `H^q(Y, f_* F ⊗ L)`
vanishes. -/
theorem subsingleton_cohomology_tensor_pullback_iff_pushforward_tensor_of_isAffineHom
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] (F : X.Modules) [F.IsQuasicoherent]
    (L : Y.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y L] {K : X.Modules}
    (epb : (Scheme.Modules.pullback f).obj L ≅ K) (q : ℕ) :
    Subsingleton (Cohomology (F ⊗ K) q) ↔
      Subsingleton (Cohomology ((pushforward f).obj F ⊗ L) q) := by
  let L' := (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree Y).obj ⟨L, inferInstance⟩
  have : L.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isInvertible
  let e : (pushforward f).obj F ⊗ L ≅
      (pushforward f).obj (F ⊗ (Scheme.Modules.pullback f).obj L) :=
    β_ ((pushforward f).obj F) L ≪≫
      (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso f L').app F ≪≫
      (pushforward f).mapIso
        (whiskerRightIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f L')) F ≪≫ β_ _ F)
  have hpush : Subsingleton (Cohomology
        ((pushforward f).obj (F ⊗ (Scheme.Modules.pullback f).obj L)) q) ↔
      Subsingleton (Cohomology (F ⊗ (Scheme.Modules.pullback f).obj L) q) :=
    Equiv.subsingleton_congr
      (f.cohomologyPushforwardIsoOfIsAffineHom _ q).addCommGroupIsoToAddEquiv.toEquiv
  exact (Scheme.Modules.subsingleton_cohomology_congr (whiskerLeftIso F epb) q).symm.trans
    (hpush.symm.trans (Scheme.Modules.subsingleton_cohomology_congr e q).symm)

end

end AlgebraicGeometry.Scheme.Hom
