/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Surface.Puncture.Permutation

/-!
# Changes of model for mapping class groups of punctured surfaces

A homeomorphism of pairs `e : (X, P) → (X', P')` between the compact surfaces of two punctured
surfaces `S` and `S'`, preserving their orientations, restricts to a homeomorphism of the punctured
carriers and so induces an isomorphism of their orientation-preserving mapping class groups,
`[f] ↦ [e f e⁻¹]`. This isomorphism intertwines the permutations of the punctures through the
bijection `P ≃ P'` induced by `e`. Two such homeomorphisms induce isomorphisms differing by an inner
automorphism, conjugation by the class of `e₁⁻¹ e₂`; in particular, homeomorphisms whose
difference is ambient isotopic to the identity on the carrier induce the same isomorphism, and
a self-homeomorphism of pairs induces conjugation by its own class.

## Main declarations

* `TauCeti.PuncturedSurface.OrientedPairHomeomorph S S'`: homeomorphisms `X ≃ₜ X'` carrying the
  punctures of `S` onto those of `S'` and pulling the orientation of `S'` back to that of `S`, with
  `refl`, `symm` and `trans`.
* `TauCeti.PuncturedSurface.OrientedPairHomeomorph.carrierHomeomorph`: the restriction to the
  punctured carriers.
* `TauCeti.PuncturedSurface.OrientedPairHomeomorph.mappingClassCongr`: the induced isomorphism
  `Mod(S) ≃* Mod(S')` of orientation-preserving mapping class groups.
* `TauCeti.PuncturedSurface.OrientedPairHomeomorph.mappingClass`: the orientation-preserving
  mapping class of a self-homeomorphism of pairs.

## Main results

* `OrientedPairHomeomorph.orientationPreservingPuncturePerm_mappingClassCongr`: the induced
  isomorphism intertwines the puncture permutations.
* `TauCeti.PuncturedSurface.OrientedPairHomeomorph.mappingClassCongr_refl`,
  `TauCeti.PuncturedSurface.OrientedPairHomeomorph.mappingClassCongr_trans`,
  `TauCeti.PuncturedSurface.OrientedPairHomeomorph.mappingClassCongr_symm`: functoriality.
* `TauCeti.PuncturedSurface.OrientedPairHomeomorph.mappingClassCongr_self`: a self-homeomorphism
  of pairs induces conjugation by its class, an inner automorphism.
* `TauCeti.PuncturedSurface.OrientedPairHomeomorph.mappingClassCongr_eq_conj_trans`: two choices
  of `e` induce isomorphisms differing by an inner automorphism.
* `TauCeti.PuncturedSurface.OrientedPairHomeomorph.mappingClassCongr_eq_of_mappingClass_eq_one`:
  choices whose difference has trivial mapping class induce the same isomorphism.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press, 2012,
  Chapter 2, Section 2.1.
-/

public section

open Set Topology
open scoped Manifold

namespace TauCeti

namespace PuncturedSurface

variable {X X' X'' : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [TopologicalSpace X'] [T2Space X']
  [ChartedSpace (EuclideanHalfSpace 2) X'] [TopologicalSpace X''] [T2Space X'']
  [ChartedSpace (EuclideanHalfSpace 2) X'']
  (S : PuncturedSurface X) (S' : PuncturedSurface X') (S'' : PuncturedSurface X'')

/-- **An orientation-preserving homeomorphism of pairs** `(X, P) → (X', P')` between the compact
surfaces of two punctured surfaces: a homeomorphism carrying the punctures of `S` exactly onto
those of `S'` whose restriction to the interiors pulls the orientation of `S'` back to that of
`S`. -/
@[ext]
structure OrientedPairHomeomorph where
  /-- The underlying homeomorphism of the compact surfaces. -/
  toHomeomorph : X ≃ₜ X'
  /-- The homeomorphism carries the punctures exactly onto the punctures. -/
  apply_mem_punctures_iff (x : X) : toHomeomorph x ∈ S'.punctures ↔ x ∈ S.punctures
  /-- The homeomorphism preserves the orientations. -/
  orientation_comap :
    S'.orientation.comap (toHomeomorph.restrictInterior (𝓡∂ 2)).isOpenEmbedding = S.orientation

namespace OrientedPairHomeomorph

variable {S S' S''}

/-- The identity is an orientation-preserving homeomorphism of pairs. -/
@[expose, simps]
def refl (S : PuncturedSurface X) : OrientedPairHomeomorph S S where
  toHomeomorph := Homeomorph.refl X
  apply_mem_punctures_iff _ := Iff.rfl
  orientation_comap := by
    rw [Homeomorph.restrictInterior_refl,
      S.orientation.comap_congr _ IsOpenEmbedding.id (Homeomorph.refl_apply _),
      HomologicalOrientation.comap_id]

/-- The inverse of an orientation-preserving homeomorphism of pairs. -/
@[expose, simps]
def symm (e : OrientedPairHomeomorph S S') : OrientedPairHomeomorph S' S where
  toHomeomorph := e.toHomeomorph.symm
  apply_mem_punctures_iff x := by
    rw [← e.apply_mem_punctures_iff, Homeomorph.apply_symm_apply]
  orientation_comap := by
    rw [← e.orientation_comap, Homeomorph.restrictInterior_symm,
      HomologicalOrientation.comap_symm_comap]

/-- The composite of orientation-preserving homeomorphisms of pairs. -/
@[expose, simps]
def trans (e : OrientedPairHomeomorph S S') (e' : OrientedPairHomeomorph S' S'') :
    OrientedPairHomeomorph S S'' where
  toHomeomorph := e.toHomeomorph.trans e'.toHomeomorph
  apply_mem_punctures_iff x := by
    rw [Homeomorph.trans_apply, e'.apply_mem_punctures_iff, e.apply_mem_punctures_iff]
  orientation_comap := by
    rw [Homeomorph.restrictInterior_trans, ← e.orientation_comap, ← e'.orientation_comap,
      HomologicalOrientation.comap_comap]
    exact S''.orientation.comap_congr _ _ (funext (Homeomorph.trans_apply _ _))

/-- The restriction of an orientation-preserving homeomorphism of pairs to the punctured
carriers. -/
def carrierHomeomorph (e : OrientedPairHomeomorph S S') : S.carrier ≃ₜ S'.carrier :=
  e.toHomeomorph.subtype fun x ↦ by
    rw [mem_carrier, mem_carrier, e.apply_mem_punctures_iff]

@[simp]
theorem coe_carrierHomeomorph_apply (e : OrientedPairHomeomorph S S') (x : S.carrier) :
    (e.carrierHomeomorph x : X') = e.toHomeomorph x :=
  (rfl)

@[simp]
theorem coe_carrierHomeomorph_symm_apply (e : OrientedPairHomeomorph S S') (x : S'.carrier) :
    (e.carrierHomeomorph.symm x : X) = e.toHomeomorph.symm x :=
  (rfl)

/-- The restriction to the carriers of a composite is the composite of the restrictions. -/
@[simp]
theorem carrierHomeomorph_trans (e : OrientedPairHomeomorph S S')
    (e' : OrientedPairHomeomorph S' S'') :
    (e.trans e').carrierHomeomorph = e.carrierHomeomorph.trans e'.carrierHomeomorph :=
  (rfl)

/-- The restriction to the carriers of the inverse is the inverse of the restriction. -/
theorem carrierHomeomorph_symm (e : OrientedPairHomeomorph S S') :
    e.symm.carrierHomeomorph = e.carrierHomeomorph.symm :=
  (rfl)

/-- The restriction of the identity to the carrier is the identity. -/
@[simp]
theorem carrierHomeomorph_refl (S : PuncturedSurface X) :
    (refl S).carrierHomeomorph = Homeomorph.refl S.carrier :=
  (rfl)

/-- Composing with the identity on the right does nothing. -/
@[simp]
theorem trans_refl (e : OrientedPairHomeomorph S S') : e.trans (refl S') = e :=
  OrientedPairHomeomorph.ext (by ext; simp)

/-- Composing with the identity on the left does nothing. -/
@[simp]
theorem refl_trans (e : OrientedPairHomeomorph S S') : (refl S).trans e = e :=
  OrientedPairHomeomorph.ext (by ext; simp)

/-- Composition of homeomorphisms of pairs is associative. -/
theorem trans_assoc {X''' : Type} [TopologicalSpace X'''] [T2Space X''']
    [ChartedSpace (EuclideanHalfSpace 2) X'''] {S''' : PuncturedSurface X'''}
    (e : OrientedPairHomeomorph S S') (e' : OrientedPairHomeomorph S' S'')
    (e'' : OrientedPairHomeomorph S'' S''') : (e.trans e').trans e'' = e.trans (e'.trans e'') :=
  OrientedPairHomeomorph.ext (by ext; simp)

/-- The composite of the inverse with a homeomorphism of pairs is the identity. -/
@[simp]
theorem symm_trans_self (e : OrientedPairHomeomorph S S') : e.symm.trans e = refl S' :=
  OrientedPairHomeomorph.ext (by ext; simp)

/-- The composite of a homeomorphism of pairs with its inverse is the identity. -/
@[simp]
theorem self_trans_symm (e : OrientedPairHomeomorph S S') : e.trans e.symm = refl S :=
  OrientedPairHomeomorph.ext (by ext; simp)

/-- The restriction to the carriers preserves the orientations of the punctured surfaces. -/
theorem carrierOrientation_comap (e : OrientedPairHomeomorph S S') :
    S'.carrierOrientation.comap (e.carrierHomeomorph.restrictInterior (𝓡∂ 2)).isOpenEmbedding =
      S.carrierOrientation := by
  rw [carrierOrientation_def, carrierOrientation_def, HomologicalOrientation.restrictOpens_def,
    HomologicalOrientation.restrictOpens_def, HomologicalOrientation.comap_comap,
    ← e.orientation_comap, HomologicalOrientation.comap_comap]
  exact S'.orientation.comap_congr _ _ (funext fun _ ↦ Subtype.ext (by simp))

/-- The bijection of the punctures induced by a homeomorphism of pairs. -/
def punctureEquiv (e : OrientedPairHomeomorph S S') : S.punctures ≃ S'.punctures :=
  e.toHomeomorph.toEquiv.subtypeEquiv fun x ↦ (e.apply_mem_punctures_iff x).symm

@[simp]
theorem coe_punctureEquiv_apply (e : OrientedPairHomeomorph S S') (p : S.punctures) :
    (e.punctureEquiv p : X') = e.toHomeomorph p :=
  (rfl)

/-- The bijection of the punctures induced by the identity is the identity. -/
@[simp]
theorem punctureEquiv_refl (S : PuncturedSurface X) : (refl S).punctureEquiv = Equiv.refl _ := by
  ext p
  simp

/-- The bijection of the punctures induced by a composite is the composite of the bijections. -/
@[simp]
theorem punctureEquiv_trans (e : OrientedPairHomeomorph S S')
    (e' : OrientedPairHomeomorph S' S'') :
    (e.trans e').punctureEquiv = e.punctureEquiv.trans e'.punctureEquiv := by
  ext p
  simp

/-- The bijection of the punctures induced by the inverse is the inverse bijection. -/
@[simp]
theorem punctureEquiv_symm (e : OrientedPairHomeomorph S S') :
    e.punctureEquiv.symm = e.symm.punctureEquiv := by
  ext p : 1
  rw [Equiv.symm_apply_eq]
  ext
  simp

theorem coe_punctureEquiv_symm_apply (e : OrientedPairHomeomorph S S') (p : S'.punctures) :
    (e.punctureEquiv.symm p : X) = e.toHomeomorph.symm p := by
  rw [punctureEquiv_symm, coe_punctureEquiv_apply, symm_toHomeomorph]

/-- **Conjugation preserves orientation-preserving classes.** The class of `e f e⁻¹` preserves
the orientation of `S'` exactly when the class of `f` preserves that of `S`. -/
theorem congr_mem_orientationPreservingCarrierMappingClasses_iff
    (e : OrientedPairHomeomorph S S') (a : AmbientMappingClassGroup S.carrier) :
    AmbientMappingClassGroup.congr e.carrierHomeomorph a ∈
        S'.orientationPreservingCarrierMappingClasses ↔
      a ∈ S.orientationPreservingCarrierMappingClasses := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  rw [AmbientMappingClassGroup.congr_mk, mk_mem_orientationPreservingCarrierMappingClasses_iff,
    mk_mem_orientationPreservingCarrierMappingClasses_iff]
  set k := e.carrierHomeomorph.restrictInterior (𝓡∂ 2)
  have hk := e.carrierOrientation_comap
  have hS' : S'.carrierOrientation = S.carrierOrientation.comap k.symm.isOpenEmbedding := by
    rw [← hk, HomologicalOrientation.comap_symm_comap]
  have hconj : S'.carrierOrientation.comap
      ((Homeomorph.homeoCongr e.carrierHomeomorph f).restrictInterior (𝓡∂ 2)).isOpenEmbedding =
      (S.carrierOrientation.comap (f.restrictInterior (𝓡∂ 2)).isOpenEmbedding).comap
        k.symm.isOpenEmbedding := by
    rw [← hk, HomologicalOrientation.comap_comap, HomologicalOrientation.comap_comap]
    refine S'.carrierOrientation.comap_congr _ _ (funext fun x ↦ Subtype.ext ?_)
    simp [k, ← Homeomorph.restrictInterior_symm]
  rw [hconj, hS']
  exact (HomologicalOrientation.comap_injective_of_denseRange k.symm.isOpenEmbedding
    k.symm.surjective.denseRange).eq_iff

/-- Conjugation by the restriction of `e` carries the orientation-preserving classes of `S` onto
those of `S'`. -/
theorem map_congr_orientationPreservingCarrierMappingClasses (e : OrientedPairHomeomorph S S') :
    S.orientationPreservingCarrierMappingClasses.map
        (AmbientMappingClassGroup.congr e.carrierHomeomorph).toMonoidHom =
      S'.orientationPreservingCarrierMappingClasses := by
  ext b
  obtain ⟨a, rfl⟩ := (AmbientMappingClassGroup.congr e.carrierHomeomorph).surjective b
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply,
    e.congr_mem_orientationPreservingCarrierMappingClasses_iff]

/-- **Change of model.** An orientation-preserving homeomorphism of pairs `e` induces an
isomorphism `Mod(S) ≃* Mod(S')` of orientation-preserving mapping class groups,
`[f] ↦ [e f e⁻¹]`. -/
noncomputable def mappingClassCongr (e : OrientedPairHomeomorph S S') :
    S.orientationPreservingCarrierMappingClasses ≃*
      S'.orientationPreservingCarrierMappingClasses :=
  ((AmbientMappingClassGroup.congr e.carrierHomeomorph).subgroupMap
      S.orientationPreservingCarrierMappingClasses).trans
    (MulEquiv.subgroupCongr e.map_congr_orientationPreservingCarrierMappingClasses)

@[simp]
theorem coe_mappingClassCongr_apply (e : OrientedPairHomeomorph S S')
    (a : S.orientationPreservingCarrierMappingClasses) :
    (e.mappingClassCongr a : AmbientMappingClassGroup S'.carrier) =
      AmbientMappingClassGroup.congr e.carrierHomeomorph a :=
  (rfl)

/-- **The identity model change is the identity.** -/
@[simp]
theorem mappingClassCongr_refl (S : PuncturedSurface X) :
    (refl S).mappingClassCongr = MulEquiv.refl _ := by
  ext a : 2
  simp [AmbientMappingClassGroup.congr_refl]

/-- Model changes compose. -/
@[simp]
theorem mappingClassCongr_trans (e : OrientedPairHomeomorph S S')
    (e' : OrientedPairHomeomorph S' S'') :
    (e.trans e').mappingClassCongr = e.mappingClassCongr.trans e'.mappingClassCongr := by
  ext a : 2
  simp [AmbientMappingClassGroup.congr_trans]

/-- The inverse of a model change is the model change of the inverse. -/
@[simp]
theorem mappingClassCongr_symm (e : OrientedPairHomeomorph S S') :
    e.mappingClassCongr.symm = e.symm.mappingClassCongr := by
  ext a : 1
  rw [MulEquiv.symm_apply_eq, ← MulEquiv.trans_apply, ← mappingClassCongr_trans]
  simp

theorem coe_mappingClassCongr_symm_apply (e : OrientedPairHomeomorph S S')
    (a : S'.orientationPreservingCarrierMappingClasses) :
    (e.mappingClassCongr.symm a : AmbientMappingClassGroup S.carrier) =
      AmbientMappingClassGroup.congr e.carrierHomeomorph.symm a := by
  rw [mappingClassCongr_symm, coe_mappingClassCongr_apply, carrierHomeomorph_symm]

/-- The orientation-preserving mapping class of a self-homeomorphism of pairs. -/
noncomputable def mappingClass (k : OrientedPairHomeomorph S S) :
    S.orientationPreservingCarrierMappingClasses :=
  ⟨QuotientGroup.mk k.carrierHomeomorph,
    (mk_mem_orientationPreservingCarrierMappingClasses_iff S _).2 k.carrierOrientation_comap⟩

@[simp]
theorem coe_mappingClass (k : OrientedPairHomeomorph S S) :
    (k.mappingClass : AmbientMappingClassGroup S.carrier) = QuotientGroup.mk k.carrierHomeomorph :=
  (rfl)

/-- The identity has trivial mapping class. -/
@[simp]
theorem mappingClass_refl (S : PuncturedSurface X) : (refl S).mappingClass = 1 := by
  have h : (refl S).carrierHomeomorph = 1 := by
    ext x
    simp
  apply Subtype.ext
  simp [h]

/-- The mapping class of a composite is the product of the mapping classes. -/
theorem mappingClass_trans (k k' : OrientedPairHomeomorph S S) :
    (k.trans k').mappingClass = k'.mappingClass * k.mappingClass := by
  have h : (k.trans k').carrierHomeomorph = k'.carrierHomeomorph * k.carrierHomeomorph := by
    ext x
    simp
  apply Subtype.ext
  simp [h]

/-- The mapping class of the inverse is the inverse of the mapping class. -/
@[simp]
theorem mappingClass_symm (k : OrientedPairHomeomorph S S) :
    k.symm.mappingClass = k.mappingClass⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← mappingClass_trans, self_trans_symm, mappingClass_refl])

/-- **A self-homeomorphism of pairs induces an inner automorphism**: the model change along
`k : (X, P) → (X, P)` is conjugation by the mapping class of `k`. -/
theorem mappingClassCongr_self (k : OrientedPairHomeomorph S S) :
    k.mappingClassCongr = MulAut.conj k.mappingClass := by
  ext a : 2
  simp [AmbientMappingClassGroup.congr_self_apply, MulAut.conj_apply]

/-- **Two model changes differ by an inner automorphism**: the model change along `e₂` is the
model change along `e₁` precomposed with conjugation by the mapping class of `e₁⁻¹ e₂`. -/
theorem mappingClassCongr_eq_conj_trans (e₁ e₂ : OrientedPairHomeomorph S S') :
    e₂.mappingClassCongr =
      (MulAut.conj (e₂.trans e₁.symm).mappingClass).trans e₁.mappingClassCongr := by
  rw [← mappingClassCongr_self, ← mappingClassCongr_trans, trans_assoc, symm_trans_self,
    trans_refl]

/-- **Isotopic choices induce the same model change**: if `e₁⁻¹ e₂` has trivial mapping class,
then `e₁` and `e₂` induce the same isomorphism. -/
theorem mappingClassCongr_eq_of_mappingClass_eq_one {e₁ e₂ : OrientedPairHomeomorph S S'}
    (h : (e₂.trans e₁.symm).mappingClass = 1) :
    e₂.mappingClassCongr = e₁.mappingClassCongr := by
  rw [mappingClassCongr_eq_conj_trans e₁ e₂, h, map_one, MulAut.one_def]
  ext a : 1
  rw [MulEquiv.trans_apply, MulEquiv.refl_apply]

/-- **Model changes intertwine the puncture permutations** through the bijection of the
punctures induced by `e`. -/
theorem orientationPreservingPuncturePerm_mappingClassCongr (e : OrientedPairHomeomorph S S')
    (a : S.orientationPreservingCarrierMappingClasses) :
    S'.orientationPreservingPuncturePerm (e.mappingClassCongr a) =
      e.punctureEquiv.permCongr (S.orientationPreservingPuncturePerm a) := by
  have := S.compactSpace
  have := S'.compactSpace
  obtain ⟨b, hb⟩ := a
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective b
  -- By definition `S.carrier` is the complement `(S.punctures : Set X)ᶜ` (`coe_carrier`), the
  -- type on which `orientationPreservingPuncturePerm_apply` reads mapping classes. There
  -- `e.carrierHomeomorph` and `e.punctureEquiv` unfold to the restrictions `e.toHomeomorph.subtype`
  -- and `e.toEquiv.subtypeEquiv` of `puncturePerm_homeoCongr`, so `h` is that lemma.
  have h : puncturePerm S'.punctures.finite_toSet S'.hasConnectedPunctureBasis
        (Homeomorph.homeoCongr e.carrierHomeomorph f) =
      e.punctureEquiv.permCongr
        (puncturePerm S.punctures.finite_toSet S.hasConnectedPunctureBasis f) :=
    puncturePerm_homeoCongr S.punctures.finite_toSet S.hasConnectedPunctureBasis
      S'.punctures.finite_toSet S'.hasConnectedPunctureBasis e.toHomeomorph
      (fun x ↦ by simpa using e.apply_mem_punctures_iff x) f
  simp only [orientationPreservingPuncturePerm_apply, coe_mappingClassCongr_apply,
    AmbientMappingClassGroup.congr_mk]
  -- Evaluate both puncture permutations on representatives, via the same identification.
  exact (punctureMappingClassPerm_mk _ _ _).trans
    (h.trans (congrArg _ (punctureMappingClassPerm_mk _ _ _).symm))

end OrientedPairHomeomorph

end PuncturedSurface

end TauCeti
