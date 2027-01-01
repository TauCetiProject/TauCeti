/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Copyright (c) 2026 The QPainleve contributors. All rights reserved. -/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Serre
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import Mathlib.Order.Filter.AtTopBot.Finite
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Cohomology
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Finite
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.FiniteType
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Cohomology

/-!
# Serre vanishing for ample line bundles, and cohomological criteria for ampleness

Let `X` be proper over a Noetherian ring `R` and `L` an ample line bundle on `X`. Some positive
power `L^{⊗d}` is pulled back from `𝒪(1)` along a finite morphism to projective space.
Serre's vanishing theorem for schemes finite over projective space
(`AlgebraicGeometry.Scheme.Hom.exists_subsingleton_cohomology_tensor_pullback_twistingSheaf`),
applied to `F ⊗ L^{⊗r}` for each residue `r < d`, shows that every quasi-coherent `𝒪_X`-module
`F` of finite type has `H^q(X, F ⊗ L^{⊗n}) = 0` for all `q > 0` and all sufficiently large `n`
(`InvertibleSheaf.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple`). If `D` is an
effective Cartier divisor on `X` and `b(-D)` is ample for a line-bundle class `b`, then this gives
`H^q(X, b ^ m (-m D)) = 0` for all `q > 0` and all sufficiently large `m`
(`LineBundleClass.IsAmple.eventually_subsingleton_cohomology_tensor_pow_sheaf`).

Applied to the ideal sheaf of a closed subscheme `Z`, the vanishing in degree one shows that
sections of `L^{⊗n}` over `Z` extend to `X` for all sufficiently large `n`
(`LineBundleClass.IsAmple.eventually_surjective_pullbackSections`).

Conversely, on a scheme carrying some ample class, a line bundle `L` is ample once, for every
closed point `x` with ideal sheaf `𝔪ₓ` and every line bundle `P`, some positive power satisfies
`H¹(X, P ⊗ L^{⊗n} ⊗ 𝔪ₓ) = 0`
(`LineBundleClass.isAmple_mk_of_subsingleton_cohomology_one_closedPoint`). The vanishing lets a
section of `P ⊗ L^{⊗n}` not vanishing at `x` be lifted from the point
(`InvertibleSheaf.exists_mem_nonvanishingLocus_of_subsingleton_cohomology_one_closedPoint`);
with `P` the inverse of a power of the ample class, its product with a section cutting out an
affine neighbourhood of `x` cuts out an affine neighbourhood of `x` for a power of `L`.

If instead `H¹(X, L^{⊗n} ⊗ I) = 0` for some positive `n` depending on the quasi-coherent ideal sheaf
`I`, for every `I`, then `L` is ample on any quasi-compact `X`, with no ample class given in advance
(`LineBundleClass.isAmple_mk_of_subsingleton_cohomology_one`). For a closed point `x` with an affine
open neighbourhood `U`, the closed subset `{x} ∪ (X \ U)` carries a section of the restriction of
`L^{⊗n}` which generates at `x` and vanishes on `X \ U`. The vanishing for the ideal sheaf of this
closed subset lifts it to a global section `z`, and `X_z` is an affine open neighbourhood of `x`
because it is contained in `U`
(`InvertibleSheaf.exists_isAffineOpen_nonvanishingLocus_of_subsingleton_cohomology_one`).

The first result and the first criterion are adapted from the QPainleve project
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

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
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

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}}

/-- **Sections of high powers of an ample class extend from a closed subscheme.** Let `X` be proper
over a Noetherian ring, `a` an ample class on `X` and `i : Z ⟶ X` a closed immersion. For all
sufficiently large `n` and every line bundle `L` of class `aⁿ`, every global section of `i^* L` is
the restriction of a global section of `L`. -/
theorem IsAmple.eventually_surjective_pullbackSections {R : Type u} [CommRing R]
    [IsNoetherianRing R] {a : LineBundleClass X} (ha : a.IsAmple) (f : X ⟶ Spec (.of R))
    [IsProper f] {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    ∀ᶠ n in Filter.atTop, ∀ L : InvertibleSheaf X, LineBundleClass.mk L = a ^ n →
      Function.Surjective (i.pullbackSections L.obj ⊤) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨A, rfl⟩ := mk_surjective a
  filter_upwards [A.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple ha f i.ker.sheaf]
    with n hn L hL
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (hL.trans (mk_objTensorPow A n).symm)
  have h := i.ker.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L) <|
      (subsingleton_cohomology_congr (whiskerRightIso e _ ≪≫ β_ _ i.ker.sheaf) 1).mpr (hn 1 one_pos)
  -- `Z` is the closed subscheme cut out by the ideal sheaf of `i`.
  exact i.ker.subschemeι.surjective_pullbackSections_of_comp_eq L.obj ⊤ i.toImage i.toImage_imageι
    (fun t ↦ (h t).imp fun s hs ↦ (i.ker.subschemeι.pullbackSectionsLE_top _ s).symm.trans hs)
    (i.toImage.bijective_pullbackSections_of_le_opensRange _ ⊤
      i.toImage.opensRange_of_isIso.ge).2

/-- **Serre vanishing for multiples of an effective Cartier divisor.** Let `X` be proper over a
Noetherian ring and `D` an effective Cartier divisor on `X`, with ideal sheaf `I`, such that `b(-D)`
is ample. For large `m`, the cohomology of `b ^ m (-m D)` vanishes in all positive degrees. In
degree one this implies that sections of `b ^ m` over `m D` extend to `X`. -/
theorem IsAmple.eventually_subsingleton_cohomology_tensor_pow_sheaf {R : Type u} [CommRing R]
    [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f] {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) {b : LineBundleClass X}
    (h : (b * LineBundleClass.mk hI.toInvertibleSheaf).IsAmple) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ M : InvertibleSheaf X, LineBundleClass.mk M = b ^ m →
      ∀ q > 0, Subsingleton (Cohomology (M.obj ⊗ (I ^ m).sheaf) q) := by
  obtain ⟨L, hL⟩ := mk_surjective (b * LineBundleClass.mk hI.toInvertibleSheaf)
  filter_upwards [L.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple (hL ▸ h) f
    (𝟙_ X.Modules)] with m hm M hM q hq
  have hJ := isEffectiveCartier_pow hI m
  rw [← hJ.subsingleton_cohomology_tensor_sheaf_iff]
  -- `M(-m D)` is the `m`-th power of `b(-D)`.
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show LineBundleClass.mk (M.tensorProduct hJ.toInvertibleSheaf) =
    LineBundleClass.mk (L.objTensorPow m) by
      rw [mk_tensorProduct, hM, mk_toInvertibleSheaf_pow, mk_objTensorPow, hL, mul_pow])
  refine (subsingleton_cohomology_congr ?_ q).mpr (hm q hq)
  exact e ≪≫ eqToIso (L.objTensorPow_obj _) ≪≫ (λ_ _).symm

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
  have hM : Subsingleton (Cohomology (M.obj ⊗ (X.fromSpecResidueField x).ker.sheaf) 1) := by
    simpa only [M, ObjectProperty.tensorObj_obj, InvertibleSheaf.objTensorPow_obj] using hcoh
  obtain ⟨z, hz⟩ := M.exists_mem_nonvanishingLocus_of_subsingleton_cohomology_one_closedPoint hx hM
  -- The section `s ⊗ z` of `A ⊗ M`, of class `(mk L)ⁿ`, has affine nonvanishing locus
  -- `X_s ∩ X_z` containing `x`.
  let e : A.obj ⊗ M.obj ≅ (A ⊗ M).obj :=
    eqToIso (ObjectProperty.tensorObj_obj (SheafOfModules.isInvertible X) A M).symm
  let u := e.hom.app ⊤ (Scheme.Modules.tmulRight A.obj z s)
  have hu : (A ⊗ M).obj.nonvanishingLocus u =
      A.obj.nonvanishingLocus s ⊓ M.obj.nonvanishingLocus z :=
    (Scheme.Modules.nonvanishingLocus_hom_app e _).trans
      (Scheme.Modules.nonvanishingLocus_tmulRight s z)
  refine ⟨n, hn, A ⊗ M, ?_, u, hu ▸ ⟨hs, hz⟩, hu ▸ hU.inf_nonvanishingLocus le_top z⟩
  rw [mk_tensorObj, mk_tensorObj, ← inv_mk, mk_objTensorPow, mul_inv_cancel_left]

/-- **A cohomological criterion for ampleness.** Let `L` be a line bundle on a quasi-compact scheme
`X`. If for every quasi-coherent ideal sheaf `I` some positive power of `L` satisfies
`H¹(X, L^{⊗n} ⊗ I) = 0`, then `L` is ample. -/
theorem isAmple_mk_of_subsingleton_cohomology_one [CompactSpace X] (L : InvertibleSheaf X)
    (hvan : ∀ I : X.IdealSheafData, ∃ n : ℕ, 0 < n ∧
      Subsingleton (Cohomology (TauCeti.tensorPow L.obj n ⊗ I.sheaf) 1)) :
    (mk L).IsAmple := by
  rw [isAmple_iff_forall_isClosed_singleton]
  intro x hx
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let Z : Closeds X := ⟨insert x (U : Set X)ᶜ, hx.union U.isOpen.isClosed_compl⟩
  obtain ⟨n, hn, h⟩ := hvan (Scheme.IdealSheafData.vanishingIdeal Z)
  rw [← InvertibleSheaf.objTensorPow_obj] at h
  obtain ⟨z, hxz, -, hz⟩ :=
    (L.objTensorPow n).exists_isAffineOpen_nonvanishingLocus_of_subsingleton_cohomology_one hx hU
      hxU _ (Scheme.IdealSheafData.coe_support_vanishingIdeal Z) h
  exact ⟨n, hn, L.objTensorPow n, mk_objTensorPow L n, z, hxz, hz⟩

end TauCeti.AlgebraicGeometry.LineBundleClass

end
