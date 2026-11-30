/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Centralizer
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.CentralSupport
import TauCeti.LinearAlgebra.End.CyclicNorm

/-!
# Local scalar differences of ramified algebraic modular forms

For a scalar translation supported on a split conjugate pair, the cyclic norm condition on a
form is equivalent to writing the form as a translation difference in the same level. Either
member of the conjugate pair can serve as the local coordinate of the translation, as needed
when testing ramification in a separately chosen family of split places.

The ramification criterion follows `New.Data.mem_ramified_of_mem_ramifiedSourceForms` in
`New/UpperBound/Divisibility/SetupAtLevel.lean` of lsernau/grh-lean (revision `72fead1`).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField

namespace TauCeti.FramedHermitianSpace

open integralAdelicUnitaryGroup finiteAdelicUnitaryGroup

/-- A form has zero cyclic norm for a periodic integral scalar translation on a split pair
if and only if it is a difference of two translates of a form of the same level. The same
translation is an integral unit scalar in either local coordinate and is the identity away
from the pair. -/
theorem sum_translate_eq_zero_iff_exists_sub_translate_at_splitPlace
    {E ι A W : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
    {s : ι → ℤˣ} (V : FramedHermitianSpace E s) [CommRing A] [AddCommGroup W] [Module A W]
    (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (f : V.algebraicModularFormsOfLevel ρ K 1)
    {w v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v) (hpair : v = w ∨ v = w.conjPlace)
    {z : integralAdelicUnitaryGroup E ι}
    (hs : (z : finiteAdelicUnitaryGroup E ι) ∈ supportedOn E ι {w, w.conjPlace})
    (hz : integralProj E ι w z ∈ Subgroup.center (GL ι (w.adicCompletionIntegers E)))
    {n : ℕ} (hn : IsUnit (n : A)) (hperiod : (z : finiteAdelicUnitaryGroup E ι) ^ n ∈ K) :
    (∀ g : finiteAdelicUnitaryGroup E ι, ∑ j ∈ Finset.range n,
      f.val.val (g * (z : finiteAdelicUnitaryGroup E ι) ^ j) = 0) ↔
    ∃ (u : (v.adicCompletionIntegers E)ˣ) (ψ : V.algebraicModularFormsOfLevel ρ K 1),
      ofSplitPlace E ι v hv (GeneralLinearGroup.map (v.adicCompletionIntegers E).subtype
        (GeneralLinearGroup.scalar ι u)) = (z : finiteAdelicUnitaryGroup E ι) ∧
      ∀ g : finiteAdelicUnitaryGroup E ι, f.val.val g = ψ.val.val g -
        ψ.val.val (g * (z : finiteAdelicUnitaryGroup E ι)) := by
  obtain ⟨u, hlocal⟩ : ∃ u : (v.adicCompletionIntegers E)ˣ,
      ofSplitPlace E ι v hv (GeneralLinearGroup.map (v.adicCompletionIntegers E).subtype
        (GeneralLinearGroup.scalar ι u)) = (z : finiteAdelicUnitaryGroup E ι) := by
    rcases hpair with rfl | rfl
    · exact exists_ofSplitPlace_map_scalar_eq hv hs hz
    · exact exists_ofSplitPlace_map_scalar_eq hv
        (by simpa only [conjPlace_conjPlace, Set.pair_comm] using hs)
        (integralProj_conjPlace_mem_center hz)
  let zK : Subgroup.centralizer (K : Set (finiteAdelicUnitaryGroup E ι)) :=
    ⟨z, Subgroup.mem_centralizer_iff.mpr (fun k _ ↦
      Subgroup.mem_center_iff.mp (coe_mem_center_of_supportedOn_pair hs hz) k)⟩
  let T := V.algebraicModularFormsOfLevelCentralizerAction ρ (1 : K →* A)
  let t : Module.End A (V.algebraicModularFormsOfLevel ρ K 1) := T zK
  have hp : t ^ n = 1 := by
    simpa only [t, T, MonoidHom.one_apply, one_smul] using
      V.algebraicModularFormsOfLevelCentralizerAction_pow_eq_smul ρ (1 : K →* A) zK hperiod
  have hnrm : (∀ g : finiteAdelicUnitaryGroup E ι, ∑ j ∈ Finset.range n,
      f.val.val (g * (z : finiteAdelicUnitaryGroup E ι) ^ j) = 0) ↔
      f ∈ LinearMap.ker (∑ j ∈ Finset.range n, t ^ j) := by
    rw [LinearMap.mem_ker, LinearMap.sum_apply]
    simp only [t, ← map_pow, T, Subtype.ext_iff, funext_iff, Submodule.coe_sum, Finset.sum_apply,
      algebraicModularFormsOfLevelCentralizerAction_apply, Subgroup.coe_pow, zK,
      Submodule.coe_zero, Pi.zero_apply]
  let M := ↥(V.algebraicModularFormsOfLevel ρ K 1)
  have hr := Module.End.range_one_sub_eq_ker_geom_sum (R := A) (M := M) t (n := n) hn hp
  rw [hnrm, ← hr, LinearMap.mem_range]
  -- Fix the scalar hom before evaluating the difference of the two endomorphisms.
  have hsub (ψ : M) := @LinearMap.sub_apply A A M M _ _ _ _ _ _ (RingHom.id A) LinearMap.id t ψ
  have hval (ψ χ : M) (g : finiteAdelicUnitaryGroup E ι) :
      (ψ - χ).val.val g = ψ.val.val g - χ.val.val g := by
    rw [Submodule.coe_sub (V.algebraicModularFormsOfLevel ρ K 1)]
    exact congrFun (Submodule.coe_sub _ ψ.val χ.val) g
  have htranslate (ψ : M) (g : finiteAdelicUnitaryGroup E ι) :
      (t ψ).val.val g = ψ.val.val (g * (z : finiteAdelicUnitaryGroup E ι)) :=
    V.algebraicModularFormsOfLevelCentralizerAction_apply ρ (1 : K →* A) zK ψ g
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨u, ψ, hlocal, fun g ↦ ?_⟩
    simpa only [LinearMap.id_apply, hval, htranslate] using
      congrArg (fun F : M ↦ F.val.val g) (hψ.symm.trans (hsub ψ))
  · rintro ⟨_, ψ, _, hψ⟩
    refine ⟨ψ, (hsub ψ).trans (Subtype.ext (Subtype.ext (funext fun g ↦ ?_)))⟩
    simpa only [LinearMap.id_apply, hval, htranslate] using (hψ g).symm

end TauCeti.FramedHermitianSpace
