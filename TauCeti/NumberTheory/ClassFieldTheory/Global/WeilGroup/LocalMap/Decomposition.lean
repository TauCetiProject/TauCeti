/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Absolute
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Completion
import TauCeti.NumberTheory.GaloisRepresentation.Unramified.WeilCharacter
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Inertia

/-!
# Local Weil maps, inertia and Frobenius elements in the absolute Galois group

Let `K` be a number field with algebraic closure `Kᵃˡᵍ` and separable closure `Kˢ`, and let `v` be a
finite place of `K`. The global Weil group maps to the absolute Galois group `Gal(Kᵃˡᵍ/K)` by
`TauCeti.ClassFieldTheory.globalWeilToAbsoluteGaloisGroup`. This file describes the composite of
this map with the local Weil map `W_{K_v} → W_K` of an embedding `j : Kˢ → (K_v)ˢ`. It is the
decomposition map along `j`. So it maps elements of degree `1` to arithmetic Frobenius elements
above `v`, and all of these arise in this way for some `j`.

Let `L/K` be a finite normal extension in `Kᵃˡᵍ` that is unramified at `v`. Then the composite
`W_{K_v} → Gal(L/K)` is trivial on inertia, so it is `w ↦ Fr ^ deg w` for an arithmetic Frobenius
element `Fr` at a prime of `L` above `v`.

## Main results

* `AlgHom.globalWeilToAbsoluteGaloisGroup_localWeilMap`: the composite with a local Weil map is the
  decomposition map.
* `TauCeti.ClassFieldTheory.mem_frobeniusSet_singleton_iff_exists_localWeilMap`: the arithmetic
  Frobenius elements above `v` are the images of the elements of degree `1` under the local Weil
  maps.
* `AlgHom.globalWeilToAbsoluteGaloisGroup_localWeilMap_mem_fixingSubgroup`: the local Weil maps at a
  place that is unramified in `L` map inertia to `Gal(Kᵃˡᵍ/L)`.
* `AlgHom.exists_isArithFrobAt_restrictNormalHom_localWeilMap_eq_zpow`: at such a place the
  composite `W_{K_v} → Gal(L/K)` is `w ↦ Fr ^ deg w`.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GaloisRep

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
  (j : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

/-- **The local Weil map lies over the decomposition map** along the same embedding. -/
@[simp]
theorem _root_.AlgHom.globalWeilToAbsoluteGaloisGroup_localWeilMap
    (w : WeilGroup (v.adicCompletion K)) :
    globalWeilToAbsoluteGaloisGroup K (j.localWeilMap w) =
      v.decompositionMap j (absoluteGaloisGroupRestrictEquiv _ (weilToAbsolute _ w)) := by
  rw [globalWeilToAbsoluteGaloisGroup_apply, j.globalWeilToAbsolute_localWeilMap,
    v.decompositionMap_apply]

/-- **Frobenius elements.** An element `σ` of the absolute Galois group of `K` is an arithmetic
Frobenius element at a prime above `v` exactly when it is the image of an element of degree `1` of
the Weil group of `K_v` under the local Weil map of some embedding. -/
theorem mem_frobeniusSet_singleton_iff_exists_localWeilMap {σ : Field.absoluteGaloisGroup K} :
    σ ∈ frobeniusSet {v} ↔
      ∃ j : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        ∃ w : WeilGroup (v.adicCompletion K), weilDegree _ w = .ofAdd 1 ∧
          globalWeilToAbsoluteGaloisGroup K (j.localWeilMap w) = σ := by
  simp only [v.mem_frobeniusSet_singleton_iff_exists_decompositionMap,
    AlgHom.globalWeilToAbsoluteGaloisGroup_localWeilMap, weilDegree_eq_ofAdd_one_iff]
  refine exists_congr fun j ↦ ⟨fun ⟨τ, hτ, h⟩ ↦ ?_, fun ⟨w, hw, h⟩ ↦ ⟨_, hw, h⟩⟩
  obtain ⟨w, rfl⟩ := (range_weilToAbsolute _).ge hτ.mem_localWeilGroup
  exact ⟨w, hτ, h⟩

/-- **Inertia.** Let `L/K` be a finite extension in `Kᵃˡᵍ` that is unramified at `v`. Then the local
Weil maps at `v` map the elements of degree `0`, which are those of the inertia group, to
automorphisms that are trivial on `L`. -/
theorem _root_.AlgHom.globalWeilToAbsoluteGaloisGroup_localWeilMap_mem_fixingSubgroup
    {L : IntermediateField K (AlgebraicClosure K)} [NumberField L]
    (hv : v ∉ Chebotarev.ramifiedPrimes K L) {w : WeilGroup (v.adicCompletion K)}
    (hw : w ∈ (weilDegree (v.adicCompletion K)).ker) :
    globalWeilToAbsoluteGaloisGroup K (j.localWeilMap w) ∈ L.fixingSubgroup := by
  obtain ⟨Q, hQ, hQv, -, hI, -⟩ := v.exists_isMaximal_range_decompositionMap_eq j
  rw [ker_weilDegree, Subgroup.mem_comap] at hw
  rw [j.globalWeilToAbsoluteGaloisGroup_localWeilMap]
  exact RestrictedRamification.inertiaGroup_le_fixingSubgroup_of_notMem_ramifiedPrimes L hQv hv <|
    hI.le ⟨_, absoluteGaloisGroupRestrictEquiv_mem_separableClosureInertiaSubgroup_iff.2 hw, rfl⟩

/-- **The local Weil map at an unramified place.** Let `L/K` be a finite normal extension in `Kᵃˡᵍ`
that is unramified at `v`. Then there is a prime `P` of `L` above `v` with arithmetic Frobenius
element `Fr` such that the composite `W_{K_v} → W_K → Gal(L/K)` is `w ↦ Fr ^ deg w`. -/
theorem _root_.AlgHom.exists_isArithFrobAt_restrictNormalHom_localWeilMap_eq_zpow
    (L : IntermediateField K (AlgebraicClosure K)) [NumberField L] [Normal K L]
    (hv : v ∉ Chebotarev.ramifiedPrimes K L) :
    ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.under (𝓞 K) = v.asIdeal ∧ ∃ Fr : Gal(L/K),
      IsArithFrobAt (𝓞 K) Fr P ∧ ∀ w : WeilGroup (v.adicCompletion K),
        AlgEquiv.restrictNormalHom L (globalWeilToAbsoluteGaloisGroup K (j.localWeilMap w)) =
          Fr ^ (weilDegree _ w).toAdd := by
  obtain ⟨Q, hQ, hQv, -, -, hF⟩ := v.exists_isMaximal_range_decompositionMap_eq j
  obtain ⟨w₀, hw₀⟩ := surjective_weilDegree (v.adicCompletion K) (.ofAdd 1)
  have hFr : IsArithFrobAtIntegralPrime
      (globalWeilToAbsoluteGaloisGroup K (j.localWeilMap w₀)) Q := by
    rw [j.globalWeilToAbsoluteGaloisGroup_localWeilMap, hF, ← weilDegree_eq_ofAdd_one_iff, hw₀]
  refine ⟨_, inferInstance, ?_, _, hFr.restrictNormalHom L, fun w ↦ ?_⟩
  · have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
    exact (Ideal.over_def _ v.asIdeal).symm
  · -- `Field.absoluteGaloisGroup K` is `Gal(Kᵃˡᵍ/K)` by definition only, so name the restriction to
    -- `L` as a homomorphism on it.
    obtain ⟨r, hr, hrL⟩ : ∃ r : Field.absoluteGaloisGroup K →* Gal(L/K),
        (∀ g, r g = AlgEquiv.restrictNormalHom L g) ∧ r.ker = L.fixingSubgroup :=
      ⟨AlgEquiv.restrictNormalHom L, fun _ ↦ rfl, IntermediateField.restrictNormalHom_ker L⟩
    have h := DFunLike.congr_fun (eq_weilUnramifiedHom _
      ((r.comp (globalWeilToAbsoluteGaloisGroup K).toMonoidHom).comp j.localWeilMap.toMonoidHom)
      (fun u hu ↦ ?_) (weilDegree_eq_ofAdd_one_iff.1 hw₀) rfl) w
    · simpa [hr] using h
    · simpa using MonoidHom.mem_ker.1 <| hrL.ge <|
        j.globalWeilToAbsoluteGaloisGroup_localWeilMap_mem_fixingSubgroup hv
          ((ker_weilDegree _).ge (Subgroup.mem_comap.2 hu))

end TauCeti.ClassFieldTheory
