/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CuspidalType.AdicCompletion
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Levels of a type at a split place

Let `E` be a CM field, `v` a split place, `x` a finite place with `x ∉ {v, conj v}`, `H` an open
subgroup of `G_f` and `ϑ` a character of the principal congruence subgroup `1 + ϖ M_n(𝒪_v)` that is
trivial near the identity. Then there are an open subgroup `K ≤ K₀` of `G_f`, a character `χ` of `K`
and a finite set `U` of places such that `K` has the type `ϑ` at `v`, lies in `H` away from `v` and
`x`, and contains the elements of `K₀` trivial on `U`.

Such a level prescribes the behaviour at `v` and at `x` separately from `H`. Consider the vectors of
a representation of `G_f` on which `K` acts by `χ`.

* At `v` they transform by `ϑ` under the congruence subgroup. When `ϑ` is a cuspidal type
  (`TauCeti.IsCuspidalType`), it is nontrivial on the elements `1 + ε Y (1 - ε)` of that subgroup
  for every idempotent matrix `ε ≠ 0, 1`, so no nonzero vector of this kind is fixed by the
  unipotent radical of a proper parabolic subgroup of `GL_n(E_v)`.
* At `x` they are fixed by all elements of `K₀` supported on `{x, conj x}`, whatever `H` is there,
  since `x` and `conj x` are not in `U`. This is why `K` is compared with `H` only away from `x`.
* The elements of `K` with component `1` at `v` and `x` lie in `H` and are killed by `χ`. So vectors
  fixed by `H` satisfy the conditions of the level `(K, χ)` away from `v` and `x`.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.IsTypeLevel`: a level of type `ϑ` at `v` inside `H` away from
  `v` and `x`.
* `TauCeti.finiteAdelicUnitaryGroup.typeLevel`: the level built for this, with membership
  characterised by `TauCeti.finiteAdelicUnitaryGroup.mem_typeLevel_iff`.
* `TauCeti.finiteAdelicUnitaryGroup.typeLevelProj`: its component at `v`, in the congruence
  subgroup.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.exists_isTypeLevel`: levels of a given type exist.

## Provenance

Adapted from `New.GaloisRep.exists_isLevel_of_localCongruence_hom`,
`New.GaloisRep.exists_inf_trivialOn_le_offPartComap`, `New.GaloisRep.IsTypeLevel` and
`New.GaloisRep.exists_isTypeLevel` in `src/Lib/GaloisRep/Main/SplitCase.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Matrix NumberField IsDedekindDomain
open NumberField.IsCMField IsDedekindDomain.HeightOneSpectrum

namespace TauCeti

namespace finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

/-- The level `K` with the character `χ` has the **type `ϑ` at the split place `v`**, lies in `H`
away from `v` and `x`, and contains the elements of `K₀` trivial on the finite set `U`, which
contains `v` and avoids `x` and its conjugate. -/
structure IsTypeLevel (v : HeightOneSpectrum (𝓞 E)) (hv : v.conjPlace ≠ v)
    (ϑ : localCongruenceSubgroup v n →* ℂˣ) (x : HeightOneSpectrum (𝓞 E))
    (H K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (χ : K →* ℂˣ)
    (U : Finset (HeightOneSpectrum (𝓞 E))) : Prop where
  /-- The subgroup `K` is open. -/
  isOpen : IsOpen (K : Set (finiteAdelicUnitaryGroup E (Fin n)))
  /-- The subgroup `K` consists of integral elements. -/
  le : K ≤ integralAdelicUnitaryGroup E (Fin n)
  /-- The congruence subgroup at `v`, placed at `v`, lies in `K`, and `χ` is `ϑ` on it. -/
  exists_eq_ofSplitPlace (j : localCongruenceSubgroup v n) :
    ∃ k : K, k.val = ofSplitPlace E (Fin n) v hv
      (Matrix.GeneralLinearGroup.map (algebraMap _ (v.adicCompletion E)) j.val) ∧ χ k = ϑ j
  /-- An element of `K` with component `1` at `v` and at `x` lies in `H` and is killed by `χ`. -/
  mem_of_proj_eq_one (k : K) (hkv : proj E (Fin n) v k = 1) (hkx : proj E (Fin n) x k = 1) :
    k.val ∈ H ∧ χ k = 1
  /-- The elements of `K₀` trivial on `U` lie in `K` and are killed by `χ`. -/
  exists_mem_of_mem (k : finiteAdelicUnitaryGroup E (Fin n))
    (hk : k ∈ integralAdelicUnitaryGroup E (Fin n) ⊓ supportedOn E (Fin n) (↑U)ᶜ) :
    ∃ hk : k ∈ K, χ ⟨k, hk⟩ = 1
  /-- The character `χ` is trivial on an open subgroup contained in `K`. -/
  exists_openSubgroup : ∃ U' : OpenSubgroup (finiteAdelicUnitaryGroup E (Fin n)),
    (∀ u ∈ U', u ∈ K) ∧ ∀ u : K, (u : finiteAdelicUnitaryGroup E (Fin n)) ∈ U' → χ u = 1
  /-- The place `v` is in `U`. -/
  mem : v ∈ U
  /-- The place `x` is not in `U`. -/
  notMem : x ∉ U
  /-- The conjugate of `x` is not in `U`. -/
  conjPlace_notMem : x.conjPlace ∉ U
  /-- A place `w` apart from `v`, `x` and their conjugates, at which `H` contains the integral
  elements, is off `U` with its conjugate. -/
  notMem_of_le (w : HeightOneSpectrum (𝓞 E)) (hvw : v ≠ w) (hvw' : v.conjPlace ≠ w) (hxw : x ≠ w)
    (hxw' : x.conjPlace ≠ w)
    (hH : integralAdelicUnitaryGroup E (Fin n) ⊓
      supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) ≤ H) :
    w ∉ U ∧ w.conjPlace ∉ U

variable (E n) in
/-- The **level of type `ϑ` at `v`** inside `H` away from `v` and `x`: the integral elements whose
component at `v` is in the congruence subgroup and whose part off `v` and `x` lies in `H`. -/
def typeLevel (v x : HeightOneSpectrum (𝓞 E)) (H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) :
    Subgroup (finiteAdelicUnitaryGroup E (Fin n)) :=
  integralAdelicUnitaryGroup E (Fin n) ⊓ (localCongruenceSubgroupMap v n).comap (proj E (Fin n) v) ⊓
    (H.comap (cutComplPair E (Fin n) x)).comap (cutComplPair E (Fin n) v)

/-- An element is in the level exactly when it is integral, its component at `v` is in the
congruence subgroup and its part off `v` and `x` lies in `H`. -/
theorem mem_typeLevel_iff {v x : HeightOneSpectrum (𝓞 E)}
    {H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {k : finiteAdelicUnitaryGroup E (Fin n)} :
    k ∈ typeLevel E n v x H ↔ k ∈ integralAdelicUnitaryGroup E (Fin n) ∧
      proj E (Fin n) v k ∈ localCongruenceSubgroupMap v n ∧
        cutComplPair E (Fin n) x (cutComplPair E (Fin n) v k) ∈ H := by
  simp only [typeLevel, Subgroup.mem_inf, Subgroup.mem_comap, and_assoc]

/-- The component at `v` of an element of the level, in the congruence subgroup. -/
def typeLevelProj (v x : HeightOneSpectrum (𝓞 E))
    (H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) :
    typeLevel E n v x H →* localCongruenceSubgroup v n :=
  ((Subgroup.equivMapOfInjective _ _
      (Matrix.GeneralLinearGroup.map_injective (Subtype.val_injective))).symm.toMonoidHom).comp
    (((proj E (Fin n) v).comp (typeLevel E n v x H).subtype).codRestrict _ fun k ↦
      (mem_typeLevel_iff.1 k.property).2.1)

/-- The component at `v` of an element of the level, read in `GL n E_v`. -/
@[simp]
theorem map_typeLevelProj (v x : HeightOneSpectrum (𝓞 E))
    (H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (k : typeLevel E n v x H) :
    Matrix.GeneralLinearGroup.map (algebraMap _ (v.adicCompletion E))
      (typeLevelProj v x H k).val = proj E (Fin n) v k := by
  have := congrArg Subtype.val ((Subgroup.equivMapOfInjective (localCongruenceSubgroup v n) _
      (Matrix.GeneralLinearGroup.map_injective (Subtype.val_injective))).apply_symm_apply
    ⟨proj E (Fin n) v k, (mem_typeLevel_iff.1 k.property).2.1⟩)
  -- `typeLevelProj v x H k` is by definition the preimage of `⟨proj v k, _⟩` under
  -- `Subgroup.equivMapOfInjective`.
  exact this

/-- An element of the level with component `1` at `v` has component `1` in the congruence
subgroup. -/
theorem typeLevelProj_eq_one {v x : HeightOneSpectrum (𝓞 E)}
    {H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {k : typeLevel E n v x H}
    (hkv : proj E (Fin n) v k = 1) : typeLevelProj v x H k = 1 :=
  Subtype.ext <| Matrix.GeneralLinearGroup.map_injective Subtype.val_injective (by
    rw [map_typeLevelProj, hkv, OneMemClass.coe_one, map_one])

/-- The level is open when `H` is. -/
theorem isOpen_typeLevel {v x : HeightOneSpectrum (𝓞 E)}
    {H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hH : IsOpen (H : Set (finiteAdelicUnitaryGroup E (Fin n)))) :
    IsOpen (typeLevel E n v x H : Set (finiteAdelicUnitaryGroup E (Fin n))) :=
  ((isOpen_integralAdelicUnitaryGroup E (Fin n)).inter
    ((isOpen_localCongruenceSubgroupMap v n).preimage (continuous_proj v))).inter
    ((hH.preimage (continuous_cut _ _)).preimage (continuous_cut _ _))

/-- The congruence subgroup at the split place `v`, placed at `v`, lies in the level. -/
theorem ofSplitPlace_mem_typeLevel {v x : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    {H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} (j : localCongruenceSubgroup v n) :
    ofSplitPlace E (Fin n) v hv
      (Matrix.GeneralLinearGroup.map (algebraMap _ (v.adicCompletion E)) j.val) ∈
      typeLevel E n v x H := by
  refine mem_typeLevel_iff.2
    ⟨(ofSplitPlace_mem_integralAdelicUnitaryGroup_iff hv).2 ⟨j.val, rfl⟩, ?_, ?_⟩
  · rw [proj_ofSplitPlace_self]
    exact Subgroup.mem_map_of_mem _ j.property
  · rw [cutComplPair_eq_one_of_mem_supportedOn (ofSplitPlace_mem_supportedOn hv _), map_one]
    exact H.one_mem

/-- The component at `v` of an element of the congruence subgroup placed at `v` is itself. -/
@[simp]
theorem typeLevelProj_ofSplitPlace {v x : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    {H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} (j : localCongruenceSubgroup v n) :
    typeLevelProj v x H ⟨_, ofSplitPlace_mem_typeLevel hv j⟩ = j :=
  Subtype.ext <| Matrix.GeneralLinearGroup.map_injective Subtype.val_injective (by
    rw [map_typeLevelProj]
    exact proj_ofSplitPlace_self hv _)

/-- An integral point with component `1` at `v` whose part off `x` lies in `H` is in the level. -/
theorem mem_typeLevel_of_proj_eq_one {v x : HeightOneSpectrum (𝓞 E)}
    {H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {k : finiteAdelicUnitaryGroup E (Fin n)}
    (hk : k ∈ integralAdelicUnitaryGroup E (Fin n)) (hkv : proj E (Fin n) v k = 1)
    (hkH : cutComplPair E (Fin n) x k ∈ H) : k ∈ typeLevel E n v x H := by
  refine mem_typeLevel_iff.2 ⟨hk, ?_, ?_⟩
  · rw [hkv]
    exact one_mem _
  · rwa [cutComplPair_eq_self_iff.2 hkv]

/-- A point of the level with components `1` at `v` and at `x` lies in `H`. -/
theorem mem_of_mem_typeLevel_of_proj_eq_one {v x : HeightOneSpectrum (𝓞 E)}
    {H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {k : finiteAdelicUnitaryGroup E (Fin n)}
    (hk : k ∈ typeLevel E n v x H) (hkv : proj E (Fin n) v k = 1)
    (hkx : proj E (Fin n) x k = 1) : k ∈ H := by
  have hk' := (mem_typeLevel_iff.1 hk).2.2
  rwa [cutComplPair_eq_self_iff.2 hkv, cutComplPair_eq_self_iff.2 hkx] at hk'

/-- **Levels of a given type.** Let `v` be a split place, `x` a finite place with
`x ∉ {v, conj v}`, `H` an open subgroup of `G_f` and `ϑ` a character of the congruence subgroup at
`v` that is trivial on its elements in some open subgroup of `GL_n(E_v)`. There are a level `K`, a
character `χ` and a finite set `U` with `IsTypeLevel v hv ϑ x H K χ U`. -/
theorem exists_isTypeLevel {v x : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    (hxv : x ≠ v) (hxv' : x.conjPlace ≠ v) {H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hH : IsOpen (H : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (ϑ : localCongruenceSubgroup v n →* ℂˣ)
    (hϑ : ∃ V : Subgroup (GL (Fin n) (v.adicCompletion E)),
      IsOpen (V : Set (GL (Fin n) (v.adicCompletion E))) ∧ ∀ j : localCongruenceSubgroup v n,
        Matrix.GeneralLinearGroup.map (algebraMap _ (v.adicCompletion E)) j.val ∈ V → ϑ j = 1) :
    ∃ (K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (χ : K →* ℂˣ)
      (U : Finset (HeightOneSpectrum (𝓞 E))), IsTypeLevel v hv ϑ x H K χ U := by
  classical
  -- `S`: the places of the open subgroup `H'` of the elements whose part off `x` lies in `H`.
  have hH' : IsOpen
      (H.comap (cutComplPair E (Fin n) x) : Set (finiteAdelicUnitaryGroup E (Fin n))) :=
    hH.preimage (continuous_cut _ _)
  obtain ⟨S, hS, hS_iff⟩ := exists_finset_inf_supportedOn_compl_le_and_forall_iff hH'
  -- An element supported on `{w, conj w}`, with `w` apart from `x` and its conjugate, is its own
  -- part off `x`.
  have h_pair_le (w : HeightOneSpectrum (𝓞 E)) (hxw : x ≠ w) (hxw' : x.conjPlace ≠ w)
      (hw : integralAdelicUnitaryGroup E (Fin n) ⊓
        supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) ≤ H) :
      w ∉ S ∧ w.conjPlace ∉ S := by
    refine (hS_iff w).1 fun g hg ↦ Subgroup.mem_comap.2 ?_
    have hgx : proj E (Fin n) x g = 1 := (mem_supportedOn_iff.1 hg.2) x (by
      rintro (h | h)
      · exact hxw h
      · exact hxw' (by rw [h, conjPlace_conjPlace]))
    rw [cutComplPair_eq_self_iff.2 hgx]
    exact hw hg
  have hxS : x ∉ S ∧ x.conjPlace ∉ S := (hS_iff x).1 fun g hg ↦ Subgroup.mem_comap.2 (by
    rw [cutComplPair_eq_one_of_mem_supportedOn hg.2]
    exact H.one_mem)
  refine ⟨typeLevel E n v x H, ϑ.comp (typeLevelProj v x H), insert v S, ?_⟩
  obtain ⟨V, hVo, hV⟩ := hϑ
  refine
    { isOpen := isOpen_typeLevel hH
      le := fun k hk ↦ (mem_typeLevel_iff.1 hk).1
      exists_openSubgroup := ⟨⟨typeLevel E n v x H ⊓ V.comap (proj E (Fin n) v),
          (isOpen_typeLevel hH).inter (hVo.preimage (continuous_proj v))⟩, fun u hu ↦ hu.1,
          fun u hu ↦ hV _ (by rw [map_typeLevelProj]; exact hu.2)⟩
      exists_eq_ofSplitPlace := fun j ↦ ⟨⟨_, ofSplitPlace_mem_typeLevel hv j⟩, rfl, by
          rw [MonoidHom.comp_apply, typeLevelProj_ofSplitPlace]⟩
      mem_of_proj_eq_one := fun k hv hx ↦ ⟨mem_of_mem_typeLevel_of_proj_eq_one k.property hv hx, by
          rw [MonoidHom.comp_apply, typeLevelProj_eq_one hv, map_one]⟩
      exists_mem_of_mem := fun k hk ↦ ?_
      mem := Finset.mem_insert_self v S
      notMem := by simp [hxS.1, hxv]
      conjPlace_notMem := by simp [hxS.2, hxv']
      notMem_of_le := fun w hvw hvw' hxw hxw' hw ↦ ?_ }
  · -- `k` is trivial on `U ∋ v`, so its component at `v` is `1`, and it is trivial on `S`.
    have hkv : proj E (Fin n) v k = 1 := mem_supportedOn_iff.1 hk.2 v (by simp)
    have hkS : k ∈ supportedOn E (Fin n) (↑S)ᶜ := supportedOn_mono
      (Set.compl_subset_compl.2 (by simp [Set.subset_insert])) hk.2
    have hmem := mem_typeLevel_of_proj_eq_one hk.1 hkv (Subgroup.mem_comap.1 (hS ⟨hk.1, hkS⟩))
    exact ⟨hmem, by rw [MonoidHom.comp_apply, typeLevelProj_eq_one (k := ⟨k, hmem⟩) hkv, map_one]⟩
  · obtain ⟨hwS, hwS'⟩ := h_pair_le w hxw hxw' hw
    refine ⟨by simp [hwS, hvw.symm], ?_⟩
    have : w.conjPlace ≠ v := fun h ↦ hvw' (by rw [← h, conjPlace_conjPlace])
    simp [hwS', this]

end finiteAdelicUnitaryGroup

end TauCeti
