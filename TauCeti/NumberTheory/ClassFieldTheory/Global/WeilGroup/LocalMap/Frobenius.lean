/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Absolute
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Norm
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.TopologicalAbelianization
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Frobenius elements in the global Weil group

Let `K` be a number field and `v` a finite place of `K`. The Frobenius elements at `v` in the global
Weil group `W_K` are the conjugates of the images of the elements of degree `1`, that is, of the
arithmetic Frobenius lifts, under the local Weil maps `W_{K_v} → W_K`. This is the analogue for
`W_K` of the set `TauCeti.GaloisRep.frobeniusSet {v}` of arithmetic Frobenius elements of the
absolute Galois group. The place `v` may ramify in extensions of `K`, so the Frobenius elements at
`v` form many conjugacy classes, which differ by inertia.

The image in the idele class group `C_K` of a Frobenius element at `v` is the class of a uniformizer
of `K_v`. In particular its norm is the absolute norm `N(v)`.

## Main definitions

* `TauCeti.ClassFieldTheory.globalWeilFrobeniusSet v`: the Frobenius elements at `v` in `W_K`.

## Main results

* `AlgHom.globalWeilToIdeleClass_localWeilMap`: the local Weil maps are compatible with the
  reciprocity maps to the idele class group.
* `TauCeti.ClassFieldTheory.globalWeilFrobeniusSet_nonempty`,
  `TauCeti.ClassFieldTheory.conj_mem_globalWeilFrobeniusSet_iff`: there are Frobenius elements at
  every finite place, and they are stable under conjugation.
* `TauCeti.ClassFieldTheory.exists_globalWeilToIdeleClass_eq_of_mem_globalWeilFrobeniusSet`: the
  image of a Frobenius element in `C_K` is the class of a uniformizer.
* `TauCeti.ClassFieldTheory.coe_globalWeilAbsNorm_of_mem_globalWeilFrobeniusSet`: its norm is
  `N(v)`.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

/-- **The local Weil map is compatible with the reciprocity maps** `W_{K_v} → K_vˣ` and
`W_K → C_K`: if `g ∈ W_{K_v}` represents the Artin symbol of `x ∈ K_vˣ`, then the image of
`j.localWeilMap g` in `C_K` is the class of the idele with component `x` at `v` and `1`
elsewhere. -/
theorem _root_.AlgHom.globalWeilToIdeleClass_localWeilMap
    (j : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {g : WeilGroup (v.adicCompletion K)} {x : (v.adicCompletion K)ˣ}
    (hg : (g : TopologicalAbelianization (WeilGroup (v.adicCompletion K))) = weilArtinMap _ x) :
    globalWeilToIdeleClass K (j.localWeilMap g) = IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x := by
  rw [← (Algebra.ofId K (SeparableClosure K)).relativeGlobalWeilToIdeleClass_globalWeilToRelative]
  exact j.relativeGlobalWeilToIdeleClass_globalWeilToRelative_localWeilMap _ hg

variable (v) in
/-- **The Frobenius elements at a finite place `v` in the global Weil group**: the conjugates of the
images of the arithmetic Frobenius lifts in `W_{K_v}` under the local Weil maps `W_{K_v} → W_K`. -/
def globalWeilFrobeniusSet : Set (GlobalWeilGroup K) :=
  {w | ∃ (j : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (g : WeilGroup (v.adicCompletion K)), weilDegree _ g = .ofAdd 1 ∧ IsConj (j.localWeilMap g) w}

/-- Membership in the set of Frobenius elements at `v`. -/
theorem mem_globalWeilFrobeniusSet {w : GlobalWeilGroup K} :
    w ∈ globalWeilFrobeniusSet v ↔
      ∃ (j : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
        (g : WeilGroup (v.adicCompletion K)),
        weilDegree _ g = .ofAdd 1 ∧ IsConj (j.localWeilMap g) w :=
  .rfl

/-- The local Weil maps send arithmetic Frobenius lifts to Frobenius elements at `v`. -/
theorem _root_.AlgHom.localWeilMap_mem_globalWeilFrobeniusSet
    (j : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {g : WeilGroup (v.adicCompletion K)} (hg : weilDegree _ g = .ofAdd 1) :
    j.localWeilMap g ∈ globalWeilFrobeniusSet v :=
  ⟨j, g, hg, .refl _⟩

variable (v) in
/-- **There are Frobenius elements at every finite place.** -/
theorem globalWeilFrobeniusSet_nonempty : (globalWeilFrobeniusSet v).Nonempty := by
  obtain ⟨g, hg⟩ := surjective_weilDegree (v.adicCompletion K) (.ofAdd 1)
  exact ⟨_, (IsSepClosed.lift : SeparableClosure K →ₐ[K]
    SeparableClosure (v.adicCompletion K)).localWeilMap_mem_globalWeilFrobeniusSet hg⟩

/-- **The set of Frobenius elements at `v` is stable under conjugation.** -/
@[simp]
theorem conj_mem_globalWeilFrobeniusSet_iff {w : GlobalWeilGroup K} (z : GlobalWeilGroup K) :
    z * w * z⁻¹ ∈ globalWeilFrobeniusSet v ↔ w ∈ globalWeilFrobeniusSet v := by
  have h : IsConj w (z * w * z⁻¹) := isConj_iff.2 ⟨z, rfl⟩
  exact ⟨fun ⟨j, g, hg, hw⟩ ↦ ⟨j, g, hg, hw.trans h.symm⟩,
    fun ⟨j, g, hg, hw⟩ ↦ ⟨j, g, hg, hw.trans h⟩⟩

/-- **The image of a Frobenius element at `v` in the idele class group is the class of a
uniformizer** of `K_v`. The uniformizer depends on the Frobenius element. -/
theorem exists_globalWeilToIdeleClass_eq_of_mem_globalWeilFrobeniusSet {w : GlobalWeilGroup K}
    (hw : w ∈ globalWeilFrobeniusSet v) :
    ∃ ϖ : (v.adicCompletion K)ˣ, Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1) ∧
      globalWeilToIdeleClass K w = IdeleClassGroup.ofAdicCompletion (𝓞 K) K v ϖ := by
  obtain ⟨j, g, hg, hw⟩ := hw
  obtain ⟨ϖ, hϖ⟩ := surjective_weilArtinMap (v.adicCompletion K)
    (g : TopologicalAbelianization (WeilGroup (v.adicCompletion K)))
  refine ⟨ϖ, ?_, ?_⟩
  · rw [← v.isUniformizer_iff_valued_eq_exp_neg_one, isUniformizer_def,
      ← weilDegreeAbelianization_weilArtinMap, hϖ, weilDegreeAbelianization_mk, hg]
  · rw [← j.globalWeilToIdeleClass_localWeilMap hϖ.symm]
    -- `C_K` is commutative, so conjugate elements have the same image.
    exact (isConj_iff_eq.1 <|
      (globalWeilToIdeleClass K : GlobalWeilGroup K →* IdeleClassGroup (𝓞 K) K).map_isConj hw).symm

/-- **The norm of a Frobenius element at `v`** is the absolute norm of `v`. -/
theorem coe_globalWeilAbsNorm_of_mem_globalWeilFrobeniusSet {w : GlobalWeilGroup K}
    (hw : w ∈ globalWeilFrobeniusSet v) :
    ((globalWeilAbsNorm K w : ℝ≥0) : ℝ) = v.asIdeal.absNorm := by
  obtain ⟨ϖ, hϖ, h⟩ := exists_globalWeilToIdeleClass_eq_of_mem_globalWeilFrobeniusSet hw
  let ι := Algebra.ofId K (SeparableClosure K)
  rw [← ι.relativeGlobalWeilAbsNorm_globalWeilToRelative]
  refine coe_relativeGlobalWeilAbsNorm_of_transfer_eq_ofAdicCompletion v hϖ ?_
  rw [← h, ← ι.relativeGlobalWeilToIdeleClass_globalWeilToRelative,
    ideleClassExtension_relativeGlobalWeilToIdeleClass]

end TauCeti.ClassFieldTheory
