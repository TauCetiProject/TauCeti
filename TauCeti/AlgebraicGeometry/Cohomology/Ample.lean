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
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import Mathlib.Order.Filter.AtTopBot.Finite
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Finite
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.FiniteType
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Serre vanishing for ample line bundles, and a cohomological criterion for ampleness

Let `X` be proper over a Noetherian ring `R` and `L` an ample line bundle on `X`. Some positive
power `L^{⊗d}` is pulled back from `𝒪(1)` along a finite morphism to projective space.
Serre's vanishing theorem for schemes finite over projective space
(`AlgebraicGeometry.Scheme.Hom.exists_subsingleton_cohomology_tensor_pullback_twistingSheaf`),
applied to `F ⊗ L^{⊗r}` for each residue `r < d`, shows that every quasi-coherent `𝒪_X`-module
`F` of finite type has `H^q(X, F ⊗ L^{⊗n}) = 0` for all `q > 0` and all sufficiently large `n`
(`InvertibleSheaf.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple`).

Conversely, on a scheme carrying some ample class, a line bundle `L` is ample once, for every
closed point `x` with ideal sheaf `𝔪ₓ` and every line bundle `P`, some positive power satisfies
`H¹(X, P ⊗ L^{⊗n} ⊗ 𝔪ₓ) = 0`
(`LineBundleClass.isAmple_mk_of_subsingleton_cohomology_one_closedPoint`). The vanishing lets a
section of `P ⊗ L^{⊗n}` not vanishing at `x` be lifted from the point
(`InvertibleSheaf.exists_mem_nonvanishingLocus_of_subsingleton_cohomology_one`); with `P` the
inverse of a power of the ample class, its product with a section cutting out an affine
neighbourhood of `x` cuts out an affine neighbourhood of `x` for a power of `L`.

This development is adapted from the QPainleve project
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0), files
`QPainleve/AlgebraicGeometry/LineBundle/Ample.lean`,
`QPainleve/AlgebraicGeometry/Cohomology/ProjectiveSpace/SerreVanishing.lean`,
`QPainleve/AlgebraicGeometry/Cohomology/SerreVanishing.lean` and
`QPainleve/AlgebraicGeometry/Cohomology/AmpleCriterion.lean`.

## References

* [The Stacks Project, Tag 0B5U](https://stacks.math.columbia.edu/tag/0B5U).
* [The Stacks Project, Lemma 30.3.3, Tag 0B5P](https://stacks.math.columbia.edu/tag/0B5P), for
  the closed-point argument of the converse.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.5.3.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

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
      exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj g (T 1)) ≪≫ e⟩
    have htwist : LineBundleClass.mk (T m) = LineBundleClass.mk (T 1) ^ m := by
      simpa only [zpow_natCast] using
        Proj.lineBundleClass_twistingSheaf_eq_zpow (_root_.SymmetricAlgebra.ι R (ι →₀ R))
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (ι →₀ R))
          (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (ι →₀ R) id (by simp)) (m : ℤ)
    rw [← LineBundleClass.pullback_mk]
    simp [htwist, h1, pow_mul]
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
    simp [LineBundleClass.mk_tensorProduct, hT, pow_add, mul_comm]
  obtain ⟨e'⟩ := LineBundleClass.mk_eq_mk_iff.mp hclass
  let eTensor := whiskerLeftIso (TauCeti.tensorPow L.obj r)
      (eqToIso (InvertibleSheaf.pullback_obj_obj g (T m)).symm) ≪≫
    ((L.objTensorPow r).tensorProductObjIso _).symm ≪≫ e'
  exact (Scheme.Modules.subsingleton_cohomology_congr (α_ F _ _ ≪≫ whiskerLeftIso F eTensor) q).mp
    (hm₀ m (by omega) q hq)

/-- **Sections nonvanishing along an affine closed subscheme.** Let `M` be a line bundle and `I` an
ideal sheaf cutting out an affine closed subscheme. If `H¹(X, M ⊗ I) = 0`, then every point of
`V(I)` lies in the nonvanishing locus of a global section of `M`: a section of the restriction
of `M` to the affine `V(I)` not vanishing there lifts to `X`. -/
theorem exists_mem_nonvanishingLocus_of_subsingleton_cohomology_one (M : InvertibleSheaf X)
    (I : X.IdealSheafData) [IsAffine I.subscheme]
    (hvan : Subsingleton (Cohomology (M.obj ⊗ I.sheaf) 1)) {x : X} (hx : x ∈ I.support) :
    ∃ z : Γ(M.obj, ⊤), x ∈ M.obj.nonvanishingLocus z := by
  obtain ⟨y, rfl⟩ : x ∈ Set.range I.subschemeι := by rwa [I.range_subschemeι]
  -- A section of the restriction of `M` to the affine `V(I)` not vanishing at `y` ...
  obtain ⟨t, ht⟩ := isGloballyGenerated_iff.mp
    ((pullback I.subschemeι).obj M).isGloballyGenerated_of_isAffine y
  rw [← nonvanishingLocus_hom_app (eqToIso (pullback_obj_obj I.subschemeι M))] at ht
  -- ... is the restriction of a global section `z` of `M`, as `H¹(X, M ⊗ I) = 0`.
  obtain ⟨z, hz⟩ := I.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one
    ((toFiniteLocallyFree X).obj M) hvan (eqToHom (pullback_obj_obj I.subschemeι M) |>.app ⊤ t)
  refine ⟨z, ?_⟩
  have hy : y ∈ ((Scheme.Modules.pullback I.subschemeι).obj M.obj).nonvanishingLocus
      (I.subschemeι.pullbackSectionsLE M.obj ⊤ ⊤ I.subschemeι.preimage_top.ge z) := by
    -- `(toFiniteLocallyFree X).obj M` has underlying sheaf `M.obj` by definition.
    exact hz ▸ ht
  rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE] at hy
  exact hy.2

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}}

/-- **A cohomological criterion for ampleness.** Let `X` carry an ample class `a`, and let `L` be a
line bundle. Suppose that for every closed point `x` of `X` and every line bundle `P` some positive
power of `L` satisfies `H¹(X, P ⊗ L^{⊗n} ⊗ 𝔪ₓ) = 0`, where `𝔪ₓ` is the ideal sheaf of `x`. Then
`L` is ample. -/
theorem isAmple_mk_of_subsingleton_cohomology_one_closedPoint (L : InvertibleSheaf X)
    {a : LineBundleClass X} (ha : a.IsAmple)
    (hvan : ∀ x : X, IsClosed ({x} : Set X) → ∀ P : InvertibleSheaf X, ∃ n : ℕ, 0 < n ∧
      Subsingleton (Cohomology ((P.obj ⊗ TauCeti.tensorPow L.obj n) ⊗
        (X.fromSpecResidueField x).ker.sheaf) 1)) :
    (mk L).IsAmple := by
  have := ha.compactSpace
  rw [isAmple_iff_forall_isClosed_singleton]
  intro x hx
  -- An affine neighbourhood `X_s` of `x`, for a section `s` of a line bundle `A` of class `aᵐ`.
  obtain ⟨m, -, A, -, s, hs, hU⟩ := ha.exists_isAffineOpen_nonvanishingLocus x
  -- A section `z` of `M = A⁻¹ ⊗ L^{⊗n}` not vanishing at `x`.
  obtain ⟨n, hn, hcoh⟩ := hvan x hx A.dual
  let M := A.dual ⊗ L.objTensorPow n
  let I := (X.fromSpecResidueField x).ker
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have : IsAffine I.subscheme := IsAffine.of_isIso (asIso (X.fromSpecResidueField x).toImage).inv
  obtain ⟨z, hz⟩ := M.exists_mem_nonvanishingLocus_of_subsingleton_cohomology_one I hcoh
    (x := x) (by
      rw [← SetLike.mem_coe, Scheme.support_ker_fromSpecResidueField_of_isClosed hx]
      exact Set.mem_singleton x)
  -- The section `s ⊗ z` of `A ⊗ M`, of class `(mk L)ⁿ`, has affine nonvanishing locus
  -- `X_s ∩ X_z` containing `x`.
  let u := Scheme.Modules.tmulRight A.obj z s
  have hu : (A ⊗ M).obj.nonvanishingLocus u =
      A.obj.nonvanishingLocus s ⊓ M.obj.nonvanishingLocus z :=
    Scheme.Modules.nonvanishingLocus_tmulRight s z
  refine ⟨n, hn, A ⊗ M, ?_, u, hu ▸ ⟨hs, hz⟩, hu ▸ hU.inf_nonvanishingLocus le_top z⟩
  rw [mk_tensorObj, mk_tensorObj, ← inv_mk, mk_objTensorPow, mul_inv_cancel_left]

end TauCeti.AlgebraicGeometry.LineBundleClass

end
