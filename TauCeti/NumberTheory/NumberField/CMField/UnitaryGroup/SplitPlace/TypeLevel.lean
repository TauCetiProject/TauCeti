/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.AdicCompletion
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support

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

* `IsDedekindDomain.HeightOneSpectrum.IsTypeLevel`: a level of type `ϑ` at `v` inside `H` away from
  `v` and `x`.
* `TauCeti.finiteAdelicUnitaryGroup.typeLevel`: the level built for this, with membership
  characterised by `TauCeti.finiteAdelicUnitaryGroup.mem_typeLevel_iff`.
* `IsDedekindDomain.HeightOneSpectrum.typeLevelProj`: its component at `v`, in the congruence
  subgroup.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.exists_isTypeLevel`: `typeLevel`, with the character `ϑ` of the
  component at `v`, is a level of type `ϑ` for some finite set of places.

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

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The level `K` with the character `χ` has the **type `ϑ` at the split place `v`**, lies in `H`
away from `v` and `x`, and contains the elements of `K₀` trivial on the finite set `U`, which
contains `v` and avoids `x` and its conjugate. -/
structure _root_.IsDedekindDomain.HeightOneSpectrum.IsTypeLevel {M : Type*} [MulOne M]
    (v : HeightOneSpectrum (𝓞 E)) (hv : v.conjPlace ≠ v)
    (ϑ : localCongruenceSubgroup E v ι →* M) (x : HeightOneSpectrum (𝓞 E))
    (H K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* M)
    (U : Finset (HeightOneSpectrum (𝓞 E))) : Prop extends IsUnitaryLevel K where
  /-- The congruence subgroup at `v`, placed at `v`, lies in `K`, and `χ` is `ϑ` on it. -/
  exists_eq_ofSplitPlace (j : localCongruenceSubgroup E v ι) :
    ∃ k : K, k.val = ofSplitPlace E ι v hv
      (GeneralLinearGroup.map (v.adicCompletionIntegers E).subtype j.val) ∧ χ k = ϑ j
  /-- An element of `K` with component `1` at `v` and at `x` lies in `H` and is killed by `χ`. -/
  mem_of_proj_eq_one (k : K) (hkv : proj E ι v k = 1) (hkx : proj E ι x k = 1) :
    k.val ∈ H ∧ χ k = 1
  /-- The elements of `K₀` trivial on `U` lie in `K` and are killed by `χ`. -/
  exists_mem_of_mem (k : finiteAdelicUnitaryGroup E ι)
    (hk : k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (↑U)ᶜ) :
    ∃ hk : k ∈ K, χ ⟨k, hk⟩ = 1
  /-- The character `χ` is trivial on an open subgroup contained in `K`. -/
  exists_openSubgroup : ∃ U' : OpenSubgroup (finiteAdelicUnitaryGroup E ι),
    (∀ u ∈ U', u ∈ K) ∧ ∀ u : K, (u : finiteAdelicUnitaryGroup E ι) ∈ U' → χ u = 1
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
    (hH : integralAdelicUnitaryGroup E ι ⊓
      supportedOn E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) ≤ H) :
    w ∉ U ∧ w.conjPlace ∉ U

variable (E ι) in
/-- The **level of type `ϑ` at `v`** inside `H` away from `v` and `x`: the integral elements whose
component at `v` reduces to `1`, that is lies in the congruence subgroup, and whose part off `v` and
`x` lies in `H`. -/
def typeLevel (v x : HeightOneSpectrum (𝓞 E)) (H : Subgroup (finiteAdelicUnitaryGroup E ι)) :
    Subgroup (finiteAdelicUnitaryGroup E ι) :=
  residueLevel E ι (fun _ : Unit ↦ v) ⊥ ⊓ (H.comap (cutComplPair E ι x)).comap (cutComplPair E ι v)

/-- The level is the residue level at `v` of the trivial subgroup, intersected with the inverse
image of `H` under the cuts off `v` and `x`. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.typeLevel_def
    (v x : HeightOneSpectrum (𝓞 E)) (H : Subgroup (finiteAdelicUnitaryGroup E ι)) :
    typeLevel E ι v x H = residueLevel E ι (fun _ : Unit ↦ v) ⊥ ⊓
      (H.comap (cutComplPair E ι x)).comap (cutComplPair E ι v) :=
  (rfl)

/-- An element is in the level exactly when it is integral, its component at `v` reduces to `1` and
its part off `v` and `x` lies in `H`. -/
theorem mem_typeLevel_iff {v x : HeightOneSpectrum (𝓞 E)}
    {H : Subgroup (finiteAdelicUnitaryGroup E ι)} {k : finiteAdelicUnitaryGroup E ι} :
    k ∈ typeLevel E ι v x H ↔
      (∃ hk : k ∈ integralAdelicUnitaryGroup E ι,
        integralAdelicUnitaryGroup.residueProj E ι v ⟨k, hk⟩ = 1) ∧
        cutComplPair E ι x (cutComplPair E ι v k) ∈ H := by
  simp only [typeLevel, Subgroup.mem_inf, Subgroup.mem_comap, mem_residueLevel_iff,
    Subgroup.mem_bot, funext_iff, integralAdelicUnitaryGroup.residuePi_apply, Pi.one_apply,
    forall_const]

/-- The level consists of integral elements. -/
theorem typeLevel_le_integralAdelicUnitaryGroup {v x : HeightOneSpectrum (𝓞 E)}
    {H : Subgroup (finiteAdelicUnitaryGroup E ι)} :
    typeLevel E ι v x H ≤ integralAdelicUnitaryGroup E ι :=
  inf_le_left.trans (residueLevel_le_integralAdelicUnitaryGroup E ι _ _)

/-- The component at `v` of an element of the level, in the congruence subgroup: the integral
component `TauCeti.integralAdelicUnitaryGroup.integralProj` restricted to the level. -/
def _root_.IsDedekindDomain.HeightOneSpectrum.typeLevelProj (v x : HeightOneSpectrum (𝓞 E))
    (H : Subgroup (finiteAdelicUnitaryGroup E ι)) :
    typeLevel E ι v x H →* localCongruenceSubgroup E v ι :=
  ((integralAdelicUnitaryGroup.integralProj E ι v).comp
    (Subgroup.inclusion typeLevel_le_integralAdelicUnitaryGroup)).codRestrict _ fun k ↦
      (integralAdelicUnitaryGroup.residueProj_apply v _).symm.trans
        (mem_typeLevel_iff.1 k.property).1.choose_spec

/-- The component at `v` of an element of the level is its integral component. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.coe_typeLevelProj
    (v x : HeightOneSpectrum (𝓞 E)) (H : Subgroup (finiteAdelicUnitaryGroup E ι))
    (k : typeLevel E ι v x H) :
    (v.typeLevelProj x H k).val = integralAdelicUnitaryGroup.integralProj E ι v
      (Subgroup.inclusion typeLevel_le_integralAdelicUnitaryGroup k) := (rfl)

/-- The component at `v` of an element of the level, read in `GL ι E_v`. -/
@[simp]
theorem _root_.IsDedekindDomain.HeightOneSpectrum.map_typeLevelProj
    (v x : HeightOneSpectrum (𝓞 E)) (H : Subgroup (finiteAdelicUnitaryGroup E ι))
    (k : typeLevel E ι v x H) :
    GeneralLinearGroup.map (v.adicCompletionIntegers E).subtype (v.typeLevelProj x H k).val =
      proj E ι v k := by
  rw [coe_typeLevelProj, integralAdelicUnitaryGroup.map_subtype_integralProj,
    Subgroup.coe_inclusion]

/-- An element of the level with component `1` at `v` has component `1` in the congruence
subgroup. -/
theorem typeLevelProj_eq_one {v x : HeightOneSpectrum (𝓞 E)}
    {H : Subgroup (finiteAdelicUnitaryGroup E ι)} {k : typeLevel E ι v x H}
    (hkv : proj E ι v k = 1) : v.typeLevelProj x H k = 1 :=
  Subtype.ext <| by
    rw [coe_typeLevelProj, integralAdelicUnitaryGroup.integralProj_eq_iff, Subgroup.coe_inclusion,
      hkv, OneMemClass.coe_one, map_one]

/-- The level is open when `H` is. -/
theorem _root_.IsOpen.typeLevel {v x : HeightOneSpectrum (𝓞 E)}
    {H : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hH : IsOpen (H : Set (finiteAdelicUnitaryGroup E ι))) :
    IsOpen (typeLevel E ι v x H : Set (finiteAdelicUnitaryGroup E ι)) :=
  (isUnitaryLevel_residueLevel (Set.finite_range _)).isOpen.inter
    ((hH.preimage (continuous_cut _ _)).preimage (continuous_cut _ _))

/-- The congruence subgroup at the split place `v`, placed at `v`, lies in the level. -/
theorem ofSplitPlace_mem_typeLevel {v x : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    {H : Subgroup (finiteAdelicUnitaryGroup E ι)} (j : localCongruenceSubgroup E v ι) :
    ofSplitPlace E ι v hv
      (GeneralLinearGroup.map (v.adicCompletionIntegers E).subtype j.val) ∈
      typeLevel E ι v x H := by
  rw [← integralAdelicUnitaryGroup.coe_ofSplitPlace]
  refine mem_typeLevel_iff.2
    ⟨⟨(integralAdelicUnitaryGroup.ofSplitPlace E ι v hv j.val).property, ?_⟩, ?_⟩
  · rw [Subtype.coe_eta, integralAdelicUnitaryGroup.residueProj_apply,
      integralAdelicUnitaryGroup.integralProj_ofSplitPlace_self]
    exact j.property
  · rw [integralAdelicUnitaryGroup.coe_ofSplitPlace,
      cutComplPair_eq_one_of_mem_supportedOn (ofSplitPlace_mem_supportedOn hv _), map_one]
    exact H.one_mem

/-- The component at `v` of an element of the congruence subgroup placed at `v` is itself. -/
@[simp]
theorem typeLevelProj_ofSplitPlace {v x : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    {H : Subgroup (finiteAdelicUnitaryGroup E ι)} (j : localCongruenceSubgroup E v ι) :
    v.typeLevelProj x H ⟨_, ofSplitPlace_mem_typeLevel hv j⟩ = j :=
  Subtype.ext <| by
    have h : Subgroup.inclusion typeLevel_le_integralAdelicUnitaryGroup
        ⟨_, ofSplitPlace_mem_typeLevel (x := x) (H := H) hv j⟩ =
          integralAdelicUnitaryGroup.ofSplitPlace E ι v hv j.val :=
      Subtype.ext (integralAdelicUnitaryGroup.coe_ofSplitPlace v hv j.val).symm
    rw [coe_typeLevelProj, h, integralAdelicUnitaryGroup.integralProj_ofSplitPlace_self]

/-- An integral point with component `1` at `v` whose part off `x` lies in `H` is in the level. -/
theorem mem_typeLevel_of_proj_eq_one {v x : HeightOneSpectrum (𝓞 E)}
    {H : Subgroup (finiteAdelicUnitaryGroup E ι)} {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ integralAdelicUnitaryGroup E ι) (hkv : proj E ι v k = 1)
    (hkH : cutComplPair E ι x k ∈ H) : k ∈ typeLevel E ι v x H := by
  refine mem_typeLevel_iff.2 ⟨⟨hk, ?_⟩, by rwa [cutComplPair_eq_self_iff.2 hkv]⟩
  exact integralAdelicUnitaryGroup.residueProj_eq_one_of_mem_supportedOn (g := ⟨k, hk⟩)
    (S := {v, v.conjPlace}ᶜ) (by rwa [← ker_proj_eq_supportedOn_compl_pair]) (by simp)

/-- A point of the level with components `1` at `v` and at `x` lies in `H`. -/
theorem mem_of_mem_typeLevel_of_proj_eq_one {v x : HeightOneSpectrum (𝓞 E)}
    {H : Subgroup (finiteAdelicUnitaryGroup E ι)} {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ typeLevel E ι v x H) (hkv : proj E ι v k = 1)
    (hkx : proj E ι x k = 1) : k ∈ H := by
  have hk' := (mem_typeLevel_iff.1 hk).2
  rwa [cutComplPair_eq_self_iff.2 hkv, cutComplPair_eq_self_iff.2 hkx] at hk'

/-- **Levels of a given type.** Let `v` be a split place, `x` a finite place with
`x ∉ {v, conj v}`, `H` an open subgroup of `G_f` and `ϑ` a character of the congruence subgroup at
`v` that is trivial on its elements in some open subgroup of `GL_n(E_v)`. Then
`typeLevel E ι v x H`, with the character `ϑ` of the component at `v`, is a level of type `ϑ` at `v`
inside `H` away from `v` and `x`, for some finite set `U` of places. -/
theorem exists_isTypeLevel {M : Type*} [MulOne M] {v x : HeightOneSpectrum (𝓞 E)}
    (hv : v.conjPlace ≠ v) (hxv : x ≠ v) (hxv' : x.conjPlace ≠ v)
    {H : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hH : IsOpen (H : Set (finiteAdelicUnitaryGroup E ι)))
    (ϑ : localCongruenceSubgroup E v ι →* M)
    (hϑ : ∃ V : Subgroup (GL ι (v.adicCompletion E)),
      IsOpen (V : Set (GL ι (v.adicCompletion E))) ∧ ∀ j : localCongruenceSubgroup E v ι,
        GeneralLinearGroup.map (v.adicCompletionIntegers E).subtype j.val ∈ V → ϑ j = 1) :
    ∃ U : Finset (HeightOneSpectrum (𝓞 E)), v.IsTypeLevel hv ϑ x H (typeLevel E ι v x H)
      (ϑ.comp (v.typeLevelProj x H)) U := by
  classical
  -- `S`: the places of the open subgroup `H'` of the elements whose part off `x` lies in `H`.
  have hH' : IsOpen
      (H.comap (cutComplPair E ι x) : Set (finiteAdelicUnitaryGroup E ι)) :=
    hH.preimage (continuous_cut _ _)
  obtain ⟨S, hS, hS_iff⟩ := exists_finset_inf_supportedOn_compl_le_and_forall_iff hH'
  -- An element supported on `{w, conj w}`, with `w` apart from `x` and its conjugate, is its own
  -- part off `x`.
  have h_pair_le (w : HeightOneSpectrum (𝓞 E)) (hxw : x ≠ w) (hxw' : x.conjPlace ≠ w)
      (hw : integralAdelicUnitaryGroup E ι ⊓
        supportedOn E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) ≤ H) :
      w ∉ S ∧ w.conjPlace ∉ S := by
    refine (hS_iff w).1 fun g hg ↦ Subgroup.mem_comap.2 ?_
    have hgx : proj E ι x g = 1 := (mem_supportedOn_iff.1 hg.2) x (by
      rintro (h | h)
      · exact hxw h
      · exact hxw' (by rw [h, conjPlace_conjPlace]))
    rw [cutComplPair_eq_self_iff.2 hgx]
    exact hw hg
  have hxS : x ∉ S ∧ x.conjPlace ∉ S := (hS_iff x).1 fun g hg ↦ Subgroup.mem_comap.2 (by
    rw [cutComplPair_eq_one_of_mem_supportedOn hg.2]
    exact H.one_mem)
  refine ⟨insert v S, ?_⟩
  obtain ⟨V, hVo, hV⟩ := hϑ
  refine
    { le_integralAdelicUnitaryGroup := typeLevel_le_integralAdelicUnitaryGroup
      isOpen := hH.typeLevel
      exists_openSubgroup := ⟨⟨typeLevel E ι v x H ⊓ V.comap (proj E ι v),
          hH.typeLevel.inter (hVo.preimage (continuous_proj v))⟩, fun u hu ↦ hu.1,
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
    have hkv : proj E ι v k = 1 := mem_supportedOn_iff.1 hk.2 v (by simp)
    have hkS : k ∈ supportedOn E ι (↑S)ᶜ := supportedOn_mono
      (Set.compl_subset_compl.2 (by simp [Set.subset_insert])) hk.2
    have hmem := mem_typeLevel_of_proj_eq_one hk.1 hkv (Subgroup.mem_comap.1 (hS ⟨hk.1, hkS⟩))
    exact ⟨hmem, by rw [MonoidHom.comp_apply, typeLevelProj_eq_one (k := ⟨k, hmem⟩) hkv, map_one]⟩
  · obtain ⟨hwS, hwS'⟩ := h_pair_le w hxw hxw' hw
    refine ⟨by simp [hwS, hvw.symm], ?_⟩
    have : w.conjPlace ≠ v := fun h ↦ hvw' (by rw [← h, conjPlace_conjPlace])
    simp [hwS', this]

end finiteAdelicUnitaryGroup

end TauCeti
