/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Functor
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Finite projective maps from ample line bundles

Let `X` be proper over a ring `R` and `L` an ample line bundle on `X`. Some positive power
`L^{⊗d}` has finitely many global sections whose nonvanishing loci are affine and cover `X`. The
resulting morphism to projective space is finite and pulls `𝒪(1)` back to `L^{⊗d}`.

Its properness holds for every family of sections of a line bundle on a proper scheme: a
morphism to projective space over `Spec R` from a scheme proper over `Spec R` is proper
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.isProper_projectiveMap_appTop`).

This construction is adapted from the QPainleve project
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0), files
`QPainleve/AlgebraicGeometry/LineBundle/Ample.lean` and
`QPainleve/AlgebraicGeometry/Cohomology/SerreVanishing.lean`.

## References

* [The Stacks Project, Tag 0B5U](https://stacks.math.columbia.edu/tag/0B5U).
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

/-- **Projective maps from proper schemes are proper.** If `X` is proper over `Spec R` via `f`,
the morphism to projective space defined by sections of `L`, with the coefficient map induced by
`f`, is proper. -/
theorem isProper_projectiveMap_appTop (L : InvertibleSheaf X) {I : Type u}
    (s : I → Γ(L.obj, ⊤)) (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)
    (f : X ⟶ Spec (.of R)) [IsProper f] :
    IsProper (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hcover) := by
  have : IsProper (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hcover ≫
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule I R)) := by
    rw [L.projectiveMap_appTop_toSpecCoeff]
    infer_instance
  exact IsProper.of_comp _ (Proj.toSpecCoeff _)

/-- **A power of an ample line bundle is pulled back from projective space along a finite
morphism.** If `L` is ample on a scheme `X` proper over `Spec R`, then for some `d > 0` there are
a finite type `ι` and a finite morphism `g : X ⟶ Proj (Sym_R (ι →₀ R))` over `Spec R`, to the
projective space over `R` with homogeneous coordinates indexed by `ι`, such that
`g^* 𝒪(1) ≅ L^{⊗d}`. -/
theorem exists_isFinite_pullback_twistingSheaf_of_isAmple (L : InvertibleSheaf X)
    (hL : (LineBundleClass.mk L).IsAmple) (f : X ⟶ Spec (.of R)) [IsProper f] :
    ∃ (d : ℕ) (_ : 0 < d) (ι : Type u) (_ : Finite ι)
      (g : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (ι →₀ R))),
      IsFinite g ∧ g ≫ TauCeti.SymmetricAlgebra.projToSpec R (ι →₀ R) = f ∧
      Nonempty ((Scheme.Modules.pullback g).obj
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (ι →₀ R)) 1) ≅
        TauCeti.tensorPow L.obj d) := by
  classical
  have : CompactSpace X := hL.compactSpace
  obtain ⟨d, hd, ht⟩ := L.exists_common_power_nonvanishing_cover hL
  choose t hxt hta using ht
  -- A finite subfamily of the sections `t x` still has nonvanishing loci covering `X`.
  obtain ⟨T, hcover⟩ := (L.objTensorPow d).obj.exists_finset_iSup_nonvanishingLocus_eq_top t hxt
  let s (x : T) : Γ((L.objTensorPow d).obj, ⊤) := t x
  -- The coefficient map `R → Γ(X, ⊤)` of the structure morphism `f`.
  let c : R →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  let p := (L.objTensorPow d).projectiveMap s c hcover
  have hp : p ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule T R) = f :=
    (L.objTensorPow d).projectiveMap_appTop_toSpecCoeff s hcover f
  -- The coordinate opens cover projective space and pull back to the affine loci `X_{s x}`.
  have : IsAffineHom p := by
    refine isAffineHom_of_forall_exists_isAffineOpen p fun y ↦ ?_
    obtain ⟨x, hx⟩ := Opens.mem_iSup.mp ((Proj.iSup_basicOpen_X_eq_top R T).ge (Opens.mem_top y))
    refine ⟨_, hx, Proj.isAffineOpen_basicOpen_X R x, ?_⟩
    rw [(L.objTensorPow d).projectiveMap_preimage_basicOpen s c hcover x]
    exact hta x
  have : IsProper p := (L.objTensorPow d).isProper_projectiveMap_appTop s hcover f
  have : IsFinite p := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  -- Compose with the closed embedding of polynomial projective space into `ℙ(R^{(T)})`.
  let j :=
    (Finsupp.basisSingleOne : Module.Basis T R (T →₀ R)).projSymmetricAlgebraIsoPolynomial.inv
  refine ⟨d, hd, T, inferInstance, p ≫ j, inferInstance,
    by rw [Category.assoc, Module.Basis.projSymmetricAlgebraIsoPolynomial_inv_projToSpec, hp],
    ⟨(Scheme.Modules.pullbackComp p j).symm.app _ ≪≫ (Scheme.Modules.pullback p).mapIso ?_ ≪≫
      (L.objTensorPow d).projectiveMapPullbackTwistingSheafIso s c hcover⟩⟩
  dsimp only [j]
  rw [Module.Basis.projSymmetricAlgebraIsoPolynomial_inv]
  exact asIso (Proj.pullbackTwistingSheafMap _ _ 1)

end TauCeti.AlgebraicGeometry.InvertibleSheaf

end
