/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CuspidalType.Congruence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.NumberTheory.HeckeRing.GLn.AdicCompletion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Levels of a cuspidal type at a split place

Let `w` be a finite place of a number field `E`. The principal congruence subgroup
`1 + ϖ M_n(𝒪_w)` of `GL_n(𝒪_w)` has a cuspidal type that is trivial on `1 + ϖ ^ 2 M_n(𝒪_w)`,
an open subgroup of `GL_n(E_w)`.

Now let `E` be a CM field, `v` and `x` split places with `x ∉ {v, conj v}`, `H` an open subgroup
of `G_f` and `ϑ` a character of the principal congruence subgroup at `v` that is trivial near the
identity. Then there are an open subgroup `K ≤ K₀` of `G_f`, a character `χ` of `K` and a finite
set `U` of places such that `K` has the type `ϑ` at `v`, lies in `H` away from `v` and `x`, and
contains the elements of `K₀` trivial on `U`.

## Main definitions

* `TauCeti.congruenceSubgroup E w n`: the principal congruence subgroup of `GL_n(𝒪_w)`.
* `TauCeti.finiteAdelicUnitaryGroup.IsTypeLevel`: a level of type `ϑ` at `v` inside `H` away from
  `v` and `x`.
* `TauCeti.finiteAdelicUnitaryGroup.typeLevel`: the level built for this.

## Main results

* `TauCeti.exists_isCuspidalType_congruenceSubgroup`: a cuspidal type at `w` trivial near the
  identity.
* `TauCeti.finiteAdelicUnitaryGroup.exists_isTypeLevel`: levels of a given type exist.

## Provenance

Adapted from `New.GaloisRep.exists_isLevel_of_localCongruence_hom`,
`New.GaloisRep.exists_inf_trivialOn_le_offPartComap`, `New.GaloisRep.IsTypeLevel`,
`New.GaloisRep.exists_isTypeLevel` and the choice of `ϑ` in `New.GaloisRep.sphericalCompat_of_split`
in `src/Lib/GaloisRep/Main/SplitCase.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

@[expose] public section

noncomputable section

open Matrix NumberField IsDedekindDomain Topology Filter
open NumberField.IsCMField IsDedekindDomain.HeightOneSpectrum

namespace TauCeti

section Cuspidal

variable {E : Type} [Field E] [NumberField E]

variable (E) in
/-- The principal congruence subgroup `1 + ϖ M_n(𝒪_w)` of `GL n 𝒪_w` at a finite place `w`. -/
abbrev congruenceSubgroup (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) :
    Subgroup (GL (Fin n) (Valued.v (R := w.adicCompletion E)).valuationSubring) :=
  (Matrix.GeneralLinearGroup.map (n := Fin n)
    (IsLocalRing.residue (Valued.v (R := w.adicCompletion E)).valuationSubring)).ker

/-- **A cuspidal type trivial near the identity.** At a finite place `w`, the principal congruence
subgroup `1 + ϖ M_n(𝒪_w)` has a cuspidal type `ϑ` relative to `E_w` that is trivial on the
elements of an open subgroup of `GL_n(E_w)`, namely `1 + ϖ ^ 2 M_n(𝒪_w)`. -/
theorem exists_isCuspidalType_congruenceSubgroup (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) :
    ∃ ϑ : congruenceSubgroup E w n →* ℂˣ, IsCuspidalType (w.adicCompletion E) ϑ ∧
      ∃ V : Subgroup (GL (Fin n) (w.adicCompletion E)),
        IsOpen (V : Set (GL (Fin n) (w.adicCompletion E))) ∧ ∀ j : congruenceSubgroup E w n,
          Matrix.GeneralLinearGroup.map (algebraMap _ (w.adicCompletion E)) j.val ∈ V →
            ϑ j = 1 := by
  let O := (Valued.v (R := w.adicCompletion E)).valuationSubring
  have : IsDiscreteValuationRing O :=
    inferInstanceAs (IsDiscreteValuationRing (w.adicCompletionIntegers E))
  have : CompactSpace O := inferInstanceAs (CompactSpace (w.adicCompletionIntegers E))
  have : IsTopologicalRing O := Subring.instIsTopologicalRing O.toSubring
  let 𝔪 := IsLocalRing.maximalIdeal O
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hϖ𝔪 : ϖ ∈ 𝔪 := (IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit
  have hopen : IsOpen ((𝔪 ^ 2 : Ideal O) : Set O) :=
    ValuationSubring.isOpen_ideal_of_mem (by rw [sq, sq]; exact Ideal.mul_mem_mul hϖ𝔪 hϖ𝔪)
      (pow_ne_zero 2 hϖ.ne_zero)
  have : Finite (O ⧸ 𝔪 ^ 2) :=
    AddSubgroup.quotient_finite_of_isOpen (𝔪 ^ 2).toAddSubgroup hopen
  have hlt : 𝔪 ^ 2 < 𝔪 := Ideal.pow_lt_self 𝔪
    (IsDiscreteValuationRing.not_a_field O) (Ideal.IsMaximal.ne_top inferInstance) 2 le_rfl
  obtain ⟨ϑ, hϑ, hϑ₂⟩ := ValuationSubring.exists_isCuspidalType O hlt n
  refine ⟨ϑ, hϑ, _, isOpen_map_ker_quotient (m := Fin n) hopen, fun j hj ↦ ?_⟩
  obtain ⟨g, hg, hgj⟩ := Subgroup.mem_map.1 hj
  have hinj : Function.Injective
      (GeneralLinearGroup.map (n := Fin n) (algebraMap O (w.adicCompletion E))) := by
    intro x y hxy
    refine Units.ext (Matrix.ext fun i k ↦ Subtype.ext ?_)
    simpa using congrArg
      (fun g : GL (Fin n) (w.adicCompletion E) ↦ g.val i k) hxy
  rw [hinj hgj] at hg
  exact hϑ₂ j hg

end Cuspidal

namespace finiteAdelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

variable (E n) in
/-- The principal congruence subgroup at `w`, read in `GL n E_w`. -/
abbrev congruenceLevelAt (w : HeightOneSpectrum (𝓞 E)) :
    Subgroup (GL (Fin n) (w.adicCompletion E)) :=
  (congruenceSubgroup E w n).map (Matrix.GeneralLinearGroup.map (algebraMap _ (w.adicCompletion E)))

omit [IsCMField E] in
/-- The principal congruence subgroup at `w` is open in `GL n E_w`. -/
theorem isOpen_congruenceLevelAt (w : HeightOneSpectrum (𝓞 E)) :
    IsOpen (congruenceLevelAt E n w : Set (GL (Fin n) (w.adicCompletion E))) :=
  TauCeti.isOpen_map_ker_residue

/-- Conjugation keeps the complement of the pair `{w, conj w}`. -/
theorem preimage_conjPlace_compl_pair (w : HeightOneSpectrum (𝓞 E)) :
    conjPlace ⁻¹' ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ = {w, w.conjPlace}ᶜ := by
  rw [Set.preimage_compl, preimage_conjPlace_pair]

variable (E n) in
/-- The part of `g ∈ G_f` off the pair `{w, conj w}`: its cut along the complement. -/
abbrev offPairCut (w : HeightOneSpectrum (𝓞 E)) :
    finiteAdelicUnitaryGroup E (Fin n) →* finiteAdelicUnitaryGroup E (Fin n) :=
  cut E (Fin n) _ (preimage_conjPlace_compl_pair w)

/-- A point is its own part off `{w, conj w}` exactly when its component at `w` is `1`. -/
theorem offPairCut_eq_self_iff {w : HeightOneSpectrum (𝓞 E)}
    {g : finiteAdelicUnitaryGroup E (Fin n)} :
    offPairCut E n w g = g ↔ proj E (Fin n) w g = 1 := by
  rw [cut_eq_self_iff, ← ker_proj_eq_supportedOn_compl_pair, MonoidHom.mem_ker]

/-- The part off `{w, conj w}` of a point supported on `{w, conj w}` is `1`. -/
theorem offPairCut_eq_one_of_mem {w : HeightOneSpectrum (𝓞 E)}
    {g : finiteAdelicUnitaryGroup E (Fin n)}
    (hg : g ∈ supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))) :
    offPairCut E n w g = 1 := by
  rw [← MonoidHom.mem_ker, ker_cut, compl_compl]
  exact hg

/-- The level `K` with the character `χ` has the **type `ϑ` at the split place `v`**, lies in `H`
away from `v` and `x`, and contains the elements of `K₀` trivial on the finite set `U`, which
contains `v` and avoids `x` and its conjugate. -/
structure IsTypeLevel (v : HeightOneSpectrum (𝓞 E)) (hv : v.conjPlace ≠ v)
    (ϑ : congruenceSubgroup E v n →* ℂˣ) (x : HeightOneSpectrum (𝓞 E))
    (H K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (χ : K →* ℂˣ)
    (U : Finset (HeightOneSpectrum (𝓞 E))) : Prop where
  /-- The subgroup `K` is open. -/
  isOpen : IsOpen (K : Set (finiteAdelicUnitaryGroup E (Fin n)))
  /-- The subgroup `K` consists of integral elements. -/
  le : K ≤ integralAdelicUnitaryGroup E (Fin n)
  /-- The congruence subgroup at `v`, placed at `v`, lies in `K`, and `χ` is `ϑ` on it. -/
  exists_eq_ofSplitPlace (j : congruenceSubgroup E v n) :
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
  integralAdelicUnitaryGroup E (Fin n) ⊓ (congruenceLevelAt E n v).comap (proj E (Fin n) v) ⊓
    (H.comap (offPairCut E n x)).comap (offPairCut E n v)

/-- The component at `v` of an element of the level, in the congruence subgroup. -/
def typeLevelProj (v x : HeightOneSpectrum (𝓞 E))
    (H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) :
    typeLevel E n v x H →* congruenceSubgroup E v n :=
  ((Subgroup.equivMapOfInjective _ _
      (Matrix.GeneralLinearGroup.map_injective (Subtype.val_injective))).symm.toMonoidHom).comp
    (((proj E (Fin n) v).comp (typeLevel E n v x H).subtype).codRestrict _ fun k ↦ k.property.1.2)

/-- The component at `v` of an element of the level, read in `GL n E_v`. -/
theorem map_typeLevelProj (v x : HeightOneSpectrum (𝓞 E))
    (H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (k : typeLevel E n v x H) :
    Matrix.GeneralLinearGroup.map (algebraMap _ (v.adicCompletion E))
      (typeLevelProj v x H k).val = proj E (Fin n) v k := by
  have := congrArg Subtype.val ((Subgroup.equivMapOfInjective (congruenceSubgroup E v n) _
      (Matrix.GeneralLinearGroup.map_injective (Subtype.val_injective))).apply_symm_apply
    ⟨proj E (Fin n) v k, k.property.1.2⟩)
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
    ((isOpen_congruenceLevelAt v).preimage (continuous_proj v))).inter
    ((hH.preimage (continuous_cut _ _)).preimage (continuous_cut _ _))

/-- The congruence subgroup at the split place `v`, placed at `v`, lies in the level. -/
theorem ofSplitPlace_mem_typeLevel {v x : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    {H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} (j : congruenceSubgroup E v n) :
    ofSplitPlace E (Fin n) v hv
      (Matrix.GeneralLinearGroup.map (algebraMap _ (v.adicCompletion E)) j.val) ∈
      typeLevel E n v x H := by
  set g := ofSplitPlace E (Fin n) v hv
    (Matrix.GeneralLinearGroup.map (algebraMap _ (v.adicCompletion E)) j.val)
  refine ⟨⟨(ofSplitPlace_mem_integralAdelicUnitaryGroup_iff hv).2 ⟨j.val, rfl⟩, ?_⟩, ?_⟩
  · -- membership in the preimage of the congruence level under `proj v`
    change proj E (Fin n) v g ∈ congruenceLevelAt E n v
    rw [proj_ofSplitPlace_self]
    exact ⟨j.val, j.property, rfl⟩
  · -- membership in the preimage of `H` under the two cuts
    change offPairCut E n x (offPairCut E n v g) ∈ H
    rw [offPairCut_eq_one_of_mem (ofSplitPlace_mem_supportedOn hv _), map_one]
    exact H.one_mem

/-- The component at `v` of an element of the congruence subgroup placed at `v` is itself. -/
theorem typeLevelProj_ofSplitPlace {v x : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    {H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} (j : congruenceSubgroup E v n) :
    typeLevelProj v x H ⟨_, ofSplitPlace_mem_typeLevel hv j⟩ = j :=
  Subtype.ext <| Matrix.GeneralLinearGroup.map_injective Subtype.val_injective (by
    rw [map_typeLevelProj]
    exact proj_ofSplitPlace_self hv _)

/-- An integral point with component `1` at `v` whose part off `x` lies in `H` is in the level. -/
theorem mem_typeLevel_of_proj_eq_one {v x : HeightOneSpectrum (𝓞 E)}
    {H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {k : finiteAdelicUnitaryGroup E (Fin n)}
    (hk : k ∈ integralAdelicUnitaryGroup E (Fin n)) (hkv : proj E (Fin n) v k = 1)
    (hkH : offPairCut E n x k ∈ H) : k ∈ typeLevel E n v x H := by
  refine ⟨⟨hk, ?_⟩, ?_⟩
  · -- membership in the preimage of the congruence level under `proj v`
    change proj E (Fin n) v k ∈ congruenceLevelAt E n v
    rw [hkv]
    exact one_mem _
  · -- membership in the preimage of `H` under the two cuts
    change offPairCut E n x (offPairCut E n v k) ∈ H
    rwa [offPairCut_eq_self_iff.2 hkv]

/-- A point of the level with components `1` at `v` and at `x` lies in `H`. -/
theorem mem_of_mem_typeLevel {v x : HeightOneSpectrum (𝓞 E)}
    {H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {k : finiteAdelicUnitaryGroup E (Fin n)}
    (hk : k ∈ typeLevel E n v x H) (hkv : proj E (Fin n) v k = 1)
    (hkx : proj E (Fin n) x k = 1) : k ∈ H := by
  have hk' := hk.2
  -- membership in the preimage of `H` under the two cuts
  change offPairCut E n x (offPairCut E n v k) ∈ H at hk'
  rwa [offPairCut_eq_self_iff.2 hkv, offPairCut_eq_self_iff.2 hkx] at hk'

/-- **Levels of a given type.** Let `v` and `x` be split places with `x ∉ {v, conj v}`, `H` an
open subgroup of `G_f` and `ϑ` a character of the congruence subgroup at `v`. There are a level
`K`, a character `χ` and a finite set `U` with `IsTypeLevel v hv ϑ x H K χ U`. -/
theorem exists_isTypeLevel {v x : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    (hxv : x ≠ v) (hxv' : x.conjPlace ≠ v) {H : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hH : IsOpen (H : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (ϑ : congruenceSubgroup E v n →* ℂˣ)
    (hϑ : ∃ V : Subgroup (GL (Fin n) (v.adicCompletion E)),
      IsOpen (V : Set (GL (Fin n) (v.adicCompletion E))) ∧ ∀ j : congruenceSubgroup E v n,
        Matrix.GeneralLinearGroup.map (algebraMap _ (v.adicCompletion E)) j.val ∈ V → ϑ j = 1) :
    ∃ (K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (χ : K →* ℂˣ)
      (U : Finset (HeightOneSpectrum (𝓞 E))), IsTypeLevel v hv ϑ x H K χ U := by
  classical
  -- `S`: the places of the open subgroup `H'` of the elements whose part off `x` lies in `H`.
  have hH' : IsOpen (H.comap (offPairCut E n x) : Set (finiteAdelicUnitaryGroup E (Fin n))) :=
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
    rw [offPairCut_eq_self_iff.2 hgx]
    exact hw hg
  have hxS : x ∉ S ∧ x.conjPlace ∉ S := (hS_iff x).1 fun g hg ↦ Subgroup.mem_comap.2 (by
    rw [offPairCut_eq_one_of_mem hg.2]
    exact H.one_mem)
  refine ⟨typeLevel E n v x H, ϑ.comp (typeLevelProj v x H), insert v S, ?_⟩
  obtain ⟨V, hVo, hV⟩ := hϑ
  refine
    { isOpen := isOpen_typeLevel hH
      le := fun k hk ↦ hk.1.1
      exists_openSubgroup := ⟨⟨typeLevel E n v x H ⊓ V.comap (proj E (Fin n) v),
          (isOpen_typeLevel hH).inter (hVo.preimage (continuous_proj v))⟩, fun u hu ↦ hu.1,
          fun u hu ↦ hV _ (by rw [map_typeLevelProj]; exact hu.2)⟩
      exists_eq_ofSplitPlace := fun j ↦ ⟨⟨_, ofSplitPlace_mem_typeLevel hv j⟩, rfl, by
          rw [MonoidHom.comp_apply, typeLevelProj_ofSplitPlace]⟩
      mem_of_proj_eq_one := fun k hkv hkx ↦ ⟨mem_of_mem_typeLevel k.property hkv hkx, by
          rw [MonoidHom.comp_apply, typeLevelProj_eq_one hkv, map_one]⟩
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
