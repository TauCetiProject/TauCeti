/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FixedSubmodule.WeaklySemisimple
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.FixedSubmodule.BaseChange
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.Localization

/-!
# Integral lifting of weak semisimplicity

`Module.End.isWeaklySemisimple_and_finrank_eq_of_residueField` lifts the invariants–coinvariants
decomposition from the residue field of a discrete valuation ring when the fixed-space dimension
does not jump.
`Module.End.isWeaklySemisimple_of_residueField_injective` gives the integral splitting
from injectivity of the reduction of the restriction of `σ - 1` to its image.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), Lemma 2.1.5 (pp. 121–123).
-/

public section

open IsLocalRing Module

namespace Module.End

open LinearMap

/-- Over a local ring, an endomorphism `σ` of a finite free module is weakly
semisimple if `σ - 1` on its image is injective after reduction into the ambient module. -/
theorem isWeaklySemisimple_of_residueField_injective
    {R N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]
    (σ : Module.End R N)
    (h : Function.Injective
      (((σ - 1).domRestrict (range (σ - 1))).baseChange (ResidueField R))) :
    IsWeaklySemisimple σ := by
  let f := σ - 1
  let i := (range f).subtype
  obtain ⟨r, hr⟩ :=
    (IsLocalRing.split_injective_iff_lTensor_residueField_injective (f.comp i)).mpr h
  apply (Module.End.isWeaklySemisimple_iff_surjective σ).mpr
  rw [surjective_invariantCoinvariantMap_iff, fixedSubmodule_eq_ker,
    Submodule.codisjoint_iff_exists_add_eq]
  let g : Module.End R (range f) := f.rangeRestrict.comp i
  have hcoe (x : N) : i (f.rangeRestrict x) = f x :=
    LinearMap.congr_fun f.subtype_comp_rangeRestrict x
  have hleft : Function.LeftInverse (r.comp i) g := by
    intro x
    simpa only [g, comp_apply, hcoe, id_apply] using LinearMap.congr_fun hr x
  have hright := hleft.rightInverse_of_injective
    (OrzechProperty.injective_of_surjective_endomorphism (r.comp i) hleft.surjective)
  intro x
  let y := i (r (f x))
  have hy : f y = f x := by
    simpa only [g, comp_apply, hcoe, y] using congrArg i (hright (f.rangeRestrict x))
  have hxy : f (x - y) = 0 := by rw [map_sub, hy, sub_self]
  exact ⟨x - y, y, mem_ker.mpr hxy, (r (f x)).property,
    sub_add_cancel x y⟩

variable {O K M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] [AddCommGroup M] [Module O M]
  [Free O M] [Module.Finite O M]

/-- For an endomorphism `σ` of a finite free module over a DVR, residual weak
semisimplicity and the lower bound on the generic fixed-space dimension give weak
semisimplicity both integrally and generically, and equality of fixed-space dimensions. -/
theorem isWeaklySemisimple_and_finrank_eq_of_residueField (σ : Module.End O M)
    (hres : IsWeaklySemisimple (σ.baseChange (ResidueField O)))
    (hdim : finrank (ResidueField O) (σ.baseChange (ResidueField O)).fixedSubmodule ≤
      finrank K (σ.baseChange K).fixedSubmodule) :
    IsWeaklySemisimple σ ∧ IsWeaklySemisimple (σ.baseChange K) ∧
      finrank K (σ.baseChange K).fixedSubmodule =
        finrank (ResidueField O) (σ.baseChange (ResidueField O)).fixedSubmodule := by
  let f : Module.End O M := σ - .id
  let i := (range f).subtype
  have hrk : range (i.baseChange (ResidueField O)) = range (f.baseChange (ResidueField O)) := by
    rw [range_baseChange f, Submodule.baseChange_eq_range]
  have hfixed : (σ.baseChange (ResidueField O)).fixedSubmodule =
      ker (f.baseChange (ResidueField O)) ∧ (σ.baseChange K).fixedSubmodule =
      ker (f.baseChange K) := by
    constructor <;> simp only [fixedSubmodule_eq_ker, f, baseChange_sub, baseChange_id]
  rw [hfixed.1, hfixed.2] at hdim ⊢
  have : Module.Flat O K := IsLocalization.flat K (nonZeroDivisors O)
  have hiK : Function.Injective (i.baseChange K) :=
    Module.Flat.lTensor_preserves_injective_linearMap i Subtype.val_injective
  have hK : finrank K (range (f.baseChange K)) = finrank O (range f) := by
    rw [range_baseChange, Submodule.baseChange_eq_range, finrank_range_of_inj hiK,
      Module.finrank_baseChange]
  have hk := (f.baseChange (ResidueField O)).finrank_range_add_finrank_ker
  have hK' := (f.baseChange K).finrank_range_add_finrank_ker
  rw [Module.finrank_baseChange] at hk hK'
  have hik : Function.Injective (i.baseChange (ResidueField O)) := by
    have h := (i.baseChange (ResidueField O)).finrank_range_add_finrank_ker
    rw [Module.finrank_baseChange, hrk] at h
    exact ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have hd : Disjoint (ker (f.baseChange (ResidueField O)))
      (range (f.baseChange (ResidueField O))) := by
    rw [← hfixed.1]
    simpa only [f, baseChange_sub, baseChange_id, one_eq_id] using
      ((Module.End.isWeaklySemisimple_iff_isCompl _).mp hres).disjoint
  have hinj : Function.Injective ((f.comp i).baseChange (ResidueField O)) := by
    rw [baseChange_comp, ← ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    apply hik
    rw [map_zero]
    exact Submodule.disjoint_def.mp hd _ (mem_ker.mpr (mem_ker.mp hx))
      (hrk ▸ mem_range_self (i.baseChange (ResidueField O)) x)
  have hσ := Module.End.isWeaklySemisimple_of_residueField_injective σ hinj
  refine ⟨hσ, hσ.baseChange K, ?_⟩
  have h := finrank_range_of_inj hik
  rw [Module.finrank_baseChange, hrk] at h
  omega

end Module.End
