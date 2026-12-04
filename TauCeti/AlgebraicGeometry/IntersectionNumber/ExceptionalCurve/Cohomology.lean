/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Blowup.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.Ample
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Thickening
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-!
# Cohomology of powers of an ample exceptional ideal

Let `X` be proper over a Noetherian ring and let `E ⊆ X` be an exceptional curve of the first
kind whose ideal `I = 𝒪_X(-E)` is ample. Every nonnegative power of `I` has vanishing higher
cohomology. The successive quotients `I^n/I^{n+1}` are the sheaves `𝒪(n)` on the exceptional
projective line. Their vanishing allows Serre vanishing for large powers to descend to every
power. In particular every function on the closed subscheme cut out by `I^n` lifts to `X`.
This restriction is used to compare maximal-ideal quotients at the contraction point with
functions on the thickenings of `E`. When the proper morphism induces a surjection on
global functions, pullback from the corresponding thickenings of the centre is surjective. A
finite lift to the affine Rees blowup ensures ampleness of the exceptional ideal.

## References

* [The Stacks Project, Lemma 54.16.3](https://stacks.math.columbia.edu/tag/0C2K).
* Adapted from
  [QPainleve's exceptional contraction cohomology](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Cohomology.lean)
  (Apache-2.0).
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

universe u

variable {X : Scheme.{u}} {I : X.IdealSheafData} (hE : I.IsExceptionalCurveOfFirstKind)

/-- If the exceptional ideal is ample on a scheme proper over a Noetherian ring, all its
nonnegative powers have zero cohomology in every positive degree. -/
theorem subsingleton_cohomology_succ_ideal_pow_of_isAmple
    {R : Type u} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f]
    (hA : (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf).IsAmple) (n q : ℕ) :
    Subsingleton (Cohomology (I ^ n).sheaf (q + 1)) := by
  let L := hE.isEffectiveCartier.toInvertibleSheaf
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (L.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple hA f (𝟙_ X.Modules))
  have hlarge (m : ℕ) (hm : N ≤ m) : Subsingleton (Cohomology (I ^ m).sheaf (q + 1)) := by
    let hI := isEffectiveCartier_pow hE.isEffectiveCartier m
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp
      ((LineBundleClass.mk_toInvertibleSheaf_pow hE.isEffectiveCartier m).trans
        (LineBundleClass.mk_objTensorPow L m).symm)
    let e' := eqToIso hI.toInvertibleSheaf_obj.symm ≪≫ e ≪≫
      eqToIso (InvertibleSheaf.objTensorPow_obj L m) ≪≫ (λ_ (tensorPow L.obj m)).symm
    exact (subsingleton_cohomology_congr e' (q + 1)).mpr (hN m hm _ (Nat.succ_pos q))
  have hstep (m : ℕ) (hm : Subsingleton (Cohomology (I ^ (m + 1)).sheaf (q + 1))) :
      Subsingleton (Cohomology (I ^ m).sheaf (q + 1)) := by
    let hI := isEffectiveCartier_pow hE.isEffectiveCartier m
    let M := (I ^ m).sheaf
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := hI.isInvertible_sheaf
    -- Tensor the ideal sequence of `E` with `I^m`; its outer terms are `I^{m+1}`
    -- and the pushforward of `𝒪(m)` on `E`.
    have : IsIso (sheafMul (I ^ m) I) := isIso_sheafMul (I ^ m) hE.isEffectiveCartier
    have h₁ : Subsingleton (Cohomology (M ⊗ I.sheaf) (q + 1)) :=
      (subsingleton_cohomology_congr
        (asIso (sheafMul (I ^ m) I) ≪≫ eqToIso (congrArg sheaf (pow_succ I m).symm))
        (q + 1)).mpr hm
    have h₃ := hE.subsingleton_cohomology_succ_pullback_pow m q
    rw [← InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj,
      ← I.subsingleton_cohomology_tensor_pushforwardSubscheme_iff] at h₃
    have h₃' : Subsingleton (Cohomology (M ⊗ I.pushforwardSubscheme) (q + 1)) := by
      dsimp only [M]
      rw [← hI.toInvertibleSheaf_obj]
      exact h₃
    exact (subsingleton_cohomology_congr (ρ_ M) (q + 1)).mp
      (subsingleton_cohomology_X₂ (I.shortExact_tensor_toPushforwardSubscheme M) (q + 1) h₁ h₃')
  exact Nat.decreasingInduction' (motive := fun m ↦ Subsingleton (Cohomology (I ^ m).sheaf (q + 1)))
    (fun m _ _ ↦ hstep m) (le_max_left n N) (hlarge (max n N) (le_max_right n N))

/-- If the exceptional ideal is ample on a scheme proper over a Noetherian ring, every
regular function on any finite thickening of the exceptional curve extends to the scheme. -/
theorem surjective_appTop_subschemeι_pow_of_isAmple
    {R : Type u} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f]
    (hA : (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf).IsAmple) (n : ℕ) :
    Function.Surjective (I ^ n).subschemeι.appTop := by
  rw [Scheme.Hom.appTop]
  intro y
  obtain ⟨x, hx⟩ := sections_surjective (I ^ n).shortExact_toPushforwardSubscheme
    (hE.subsingleton_cohomology_succ_ideal_pow_of_isAmple f hA n 0) y
  exact ⟨x, ((I ^ n).toPushforwardSubscheme_app (U := ⊤) x).symm.trans hx⟩

/-- If the scheme-theoretic inverse image of a closed subscheme of an affine Noetherian base
is an exceptional curve with ample ideal, functions on the thickenings of the curve pull back
from the corresponding thickenings of the centre, provided global functions on the source
already pull back from the base. -/
theorem surjective_appTop_subschemeMap_pow_of_isAmple
    {Y : Scheme.{u}} [IsAffine Y] [IsLocallyNoetherian Y] {J : Y.IdealSheafData}
    (f : X ⟶ Y) [IsProper f] (hJ : J.comap f = I) (hf : Function.Surjective f.appTop)
    (hA : (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf).IsAmple) (n : ℕ) :
    Function.Surjective (subschemeMap (I ^ n) (J ^ n) f (pow_le_map_pow hJ.le n)).appTop := by
  have : IsNoetherianRing Γ(Y, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top Y⟩
  have h := (hE.surjective_appTop_subschemeι_pow_of_isAmple
    (f ≫ Y.isoSpec.hom) hA n).comp hf
  rw [← ConcreteCategory.coe_comp, ← Scheme.Hom.comp_appTop, ← subschemeMap_subschemeι _ _ _
    (pow_le_map_pow hJ.le n), Scheme.Hom.comp_appTop, ConcreteCategory.coe_comp] at h
  exact Function.Surjective.of_comp h

/-- If the centre pulls back to an exceptional curve of the first kind and the lift to the
blowup is finite, regular functions on each thickened exceptional fibre pull back from the
corresponding thickened centre, provided regular functions on the source pull back from the
base. -/
theorem surjective_appTop_subschemeMap_pow_of_isFinite_projReesAlgebraLift
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (J : Ideal R) (f : X ⟶ Spec (.of R))
    (hJ : (ofIdealTop (J.map (Scheme.ΓSpecIso (.of R)).inv.hom)).comap f = I)
    [IsFinite (projReesAlgebraLift J f (hJ.symm ▸ hE.isEffectiveCartier))]
    (hf : Function.Surjective f.appTop) (n : ℕ) :
    Function.Surjective (subschemeMap (I ^ n)
      (ofIdealTop (J.map (Scheme.ΓSpecIso (.of R)).inv.hom) ^ n) f
      (pow_le_map_pow hJ.le n)).appTop := by
  let g := projReesAlgebraLift J f (hJ.symm ▸ hE.isEffectiveCartier)
  let π := Proj.toSpecCoeff (reesAlgebra.grade J)
  have hg : g ≫ π = f := by
    dsimp only [π]
    rw [toSpecCoeff_reesAlgebra, projReesAlgebraLift_toSpecZero]
  have hCart := isEffectiveCartier_affineBlowupExceptionalIdeal J
  have hE' : (affineBlowupExceptionalIdeal J).comap g = I := by
    rw [affineBlowupExceptionalIdeal_def, ← comap_comp, hg, hJ]
  have hc : LineBundleClass.pullback g (LineBundleClass.mk hCart.toInvertibleSheaf) =
      LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf :=
    (hCart.pullback_mk_toInvertibleSheaf (hE'.symm ▸ hE.isEffectiveCartier)).trans
      (LineBundleClass.mk_toInvertibleSheaf_congr _ _ hE')
  have hfg := Ideal.fg_of_isNoetherianRing J
  have : IsProper π := by
    dsimp only [π]
    rw [toSpecCoeff_reesAlgebra]
    exact isProper_toSpecZero_reesAlgebra hfg
  have : IsProper f := hg ▸ inferInstanceAs (IsProper (g ≫ π))
  have hA := (isAmple_affineBlowupExceptionalIdeal hfg).pullback g
  exact hE.surjective_appTop_subschemeMap_pow_of_isAmple f hJ hf (hc ▸ hA) n

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
