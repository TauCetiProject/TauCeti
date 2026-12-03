/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Serre
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Power
import Mathlib.Order.Filter.AtTopBot.Finite
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.FiniteType
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Serre vanishing for ample line bundles

Let `X` be proper over a ring `R` and `L` an ample line bundle on `X`. Some positive power
`L^{⊗d}` has finitely many global sections whose nonvanishing loci are affine and cover `X`. The
morphism to projective space defined by these sections is affine, hence finite because `X` is
proper, and it pulls `𝒪(1)` back to `L^{⊗d}`
(`InvertibleSheaf.exists_isFinite_pullback_twistingSheaf_of_isAmple`).

When `R` is Noetherian, Serre's vanishing theorem for schemes finite over projective space
(`AlgebraicGeometry.Scheme.Hom.exists_subsingleton_cohomology_tensor_pullback_twistingSheaf`),
applied to `F ⊗ L^{⊗r}` for each residue `r < d`, shows that every quasi-coherent `𝒪_X`-module
`F` of finite type has `H^q(X, F ⊗ L^{⊗n}) = 0` for all `q > 0` and all sufficiently large `n`
(`InvertibleSheaf.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple`).

This development is adapted from the QPainleve project
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0), files
`QPainleve/AlgebraicGeometry/LineBundle/Ample.lean`,
`QPainleve/AlgebraicGeometry/Cohomology/ProjectiveSpace/SerreVanishing.lean` and
`QPainleve/AlgebraicGeometry/Cohomology/SerreVanishing.lean`.

## References

* [The Stacks Project, Tag 0B5U](https://stacks.math.columbia.edu/tag/0B5U).
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.5.3.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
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
  let φ := MvPolynomial.symmetricPresentation R T
  have hφ := MvPolynomial.symmetricPresentation_surjective R T
  let hirr := HomogeneousIdeal.irrelevant_le_map_of_surjective _ hφ
  let j := Proj.map φ hirr
  have : IsClosedImmersion j := Proj.isClosedImmersion_map φ hirr hφ
  have hj : j ≫ TauCeti.SymmetricAlgebra.projToSpec R (T →₀ R) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule T R) := by
    rw [TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def]
    exact Proj.map_toSpecCoeff (f := φ) (hf := hirr) (hR := fun r ↦ Subtype.ext
      (MvPolynomial.symmetricPresentation_algebraMap R T r))
  refine ⟨d, hd, T, inferInstance, p ≫ j, inferInstance, by rw [Category.assoc, hj, hp],
    ⟨(Scheme.Modules.pullbackComp p j).symm.app _ ≪≫
      (Scheme.Modules.pullback p).mapIso (asIso (Proj.pullbackTwistingSheafMap φ hirr 1)) ≪≫
      (L.objTensorPow d).projectiveMapPullbackTwistingSheafIso s c hcover⟩⟩

/-- **Serre vanishing for ample line bundles.** Let `X` be proper over a Noetherian ring `R` and
`L` an ample line bundle on `X`. For every quasi-coherent `𝒪_X`-module `F` of finite type,
`H^q(X, F ⊗ L^{⊗n}) = 0` for all `q > 0` and all sufficiently large `n`. -/
theorem eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple [IsNoetherianRing R]
    (L : InvertibleSheaf X) (hL : (LineBundleClass.mk L).IsAmple) (f : X ⟶ Spec (.of R))
    [IsProper f] (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∀ᶠ n in Filter.atTop, ∀ q > 0, Subsingleton (Cohomology (F ⊗ TauCeti.tensorPow L.obj n) q) := by
  obtain ⟨d, hd, ι, _, g, _, -, ⟨e⟩⟩ := L.exists_isFinite_pullback_twistingSheaf_of_isAmple hL f
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (ι →₀ R)
  have : Module.Finite R (ι →₀ R) := Module.Finite.finsupp
  let T (m : ℤ) : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 m, inferInstance⟩
  -- The class of `g^* 𝒪(m)` is the class of `L^{⊗dm}`.
  have hT (m : ℕ) : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj (T m)) =
      LineBundleClass.mk L ^ (d * m) := by
    have h1 : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj (T 1)) =
        LineBundleClass.mk L ^ d := by
      rw [← LineBundleClass.mk_objTensorPow, LineBundleClass.mk_eq_mk_iff]
      exact ⟨e⟩
    rw [← LineBundleClass.pullback_mk, ← zpow_natCast,
      Proj.lineBundleClass_twistingSheaf_eq_zpow (_root_.SymmetricAlgebra.ι R (ι →₀ R))
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (ι →₀ R))
        (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (ι →₀ R) id (by simp)) (m : ℤ),
      zpow_natCast, LineBundleClass.pullback_pow, LineBundleClass.pullback_mk, h1, ← pow_mul,
      zpow_natCast]
  -- Treat the exponents `n = d * m + r` separately for each residue `r < d`.
  refine Filter.Eventually.atTop_of_arithmetic hd.ne' fun r _ ↦ ?_
  have : (TauCeti.tensorPow L.obj r).IsQuasicoherent := (L.objTensorPow r).isQuasicoherent_obj
  have : (TauCeti.tensorPow L.obj r).IsFiniteType := (L.objTensorPow r).isFiniteType_obj
  obtain ⟨m₀, hm₀⟩ :=
    g.exists_subsingleton_cohomology_tensor_pullback_twistingSheaf (F ⊗ TauCeti.tensorPow L.obj r)
  filter_upwards [Filter.eventually_ge_atTop m₀.toNat] with m hm q hq
  have hclass : LineBundleClass.mk
      ((L.objTensorPow r).tensorProduct ((InvertibleSheaf.pullback g).obj (T m))) =
        LineBundleClass.mk (L.objTensorPow (d * m + r)) := by
    rw [LineBundleClass.mk_tensorProduct, hT, LineBundleClass.mk_objTensorPow,
      LineBundleClass.mk_objTensorPow, pow_add, mul_comm]
  obtain ⟨e'⟩ := LineBundleClass.mk_eq_mk_iff.mp hclass
  exact (Scheme.Modules.subsingleton_cohomology_congr (α_ F _ _ ≪≫ whiskerLeftIso F
    (((L.objTensorPow r).tensorProductObjIso _).symm ≪≫ e')) q).mp (hm₀ m (by omega) q hq)

end TauCeti.AlgebraicGeometry.InvertibleSheaf

end
