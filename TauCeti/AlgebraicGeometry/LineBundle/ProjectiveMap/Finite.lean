/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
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
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ ((TauCeti.tensorPow L.obj d).nonvanishingLocus (t x) : Set X))
    (fun x : X ↦ ((TauCeti.tensorPow L.obj d).nonvanishingLocus (t x)).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxt x⟩)
  let s (x : T) : Γ((L.objTensorPow d).obj, ⊤) := t x
  have hcover : (⨆ x : T, (L.objTensorPow d).obj.nonvanishingLocus (s x)) = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxy⟩
  -- The coefficient map `R → Γ(X, ⊤)` of the structure morphism `f`.
  let c : R →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  have hc : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) = f := by
    simp [c, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
  let p := (L.objTensorPow d).projectiveMap s c hcover
  have hp : p ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule T R) = f :=
    ((L.objTensorPow d).projectiveMap_toSpecCoeff s c hcover).trans hc
  -- The coordinate opens cover projective space and pull back to the affine loci `X_{s x}`.
  have : IsAffineHom p := by
    refine isAffineHom_of_forall_exists_isAffineOpen p fun y ↦ ?_
    obtain ⟨x, hx⟩ := Opens.mem_iSup.mp ((Proj.iSup_basicOpen_X_eq_top R T).ge (Opens.mem_top y))
    refine ⟨_, hx, Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.X_mem_homogeneousSubmodule x)
      one_pos, ?_⟩
    rw [(L.objTensorPow d).projectiveMap_preimage_basicOpen s c hcover x]
    exact hta x
  have : IsProper (p ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule T R)) := hp ▸ ‹_›
  have : IsProper p := IsProper.of_comp p (Proj.toSpecCoeff _)
  have : IsFinite p := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  -- Compose with the closed embedding of polynomial projective space into `ℙ(R^{(T)})`.
  let j := Proj.polynomialProjectiveEmbedding R T
  refine ⟨d, hd, T, inferInstance, p ≫ j, inferInstance,
    by rw [Category.assoc, Proj.polynomialProjectiveEmbedding_projToSpec, hp],
    ⟨(Scheme.Modules.pullbackComp p j).symm.app _ ≪≫ (Scheme.Modules.pullback p).mapIso ?_ ≪≫
      (L.objTensorPow d).projectiveMapPullbackTwistingSheafIso s c hcover⟩⟩
  dsimp only [j]
  rw [Proj.polynomialProjectiveEmbedding_def]
  exact asIso (Proj.pullbackTwistingSheafMap _ _ 1)

end TauCeti.AlgebraicGeometry.InvertibleSheaf

end
