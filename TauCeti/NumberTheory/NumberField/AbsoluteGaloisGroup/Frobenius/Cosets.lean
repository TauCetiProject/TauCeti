/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Cosets

/-!
# Finitely many places meeting a family of cosets

For any finite family of open subgroups, arithmetic Frobenius lifts at finitely
many places meet all their right cosets. The places can be taken from any set
of Dirichlet density one, by `TauCeti.GaloisRep.dense_frobeniusSet`.
-/

public section

open NumberField IsDedekindDomain

namespace TauCeti.GaloisRep

variable {K : Type*} [Field K] [NumberField K]
  {P : Set (HeightOneSpectrum (𝓞 K))} {S : Set (Subgroup (Field.absoluteGaloisGroup K))}

/-- From places of density one, a common finite subset suffices for Frobenius lifts
to meet every right coset of every member of a finite family of open subgroups. -/
theorem exists_finset_frobenius_mul_inv_mem (hP : NumberField.Set.HasDirichletDensity P 1)
    (hs : S.Finite) (ho : ∀ H ∈ S, IsOpen (H : Set (Field.absoluteGaloisGroup K))) :
    ∃ s : Finset (HeightOneSpectrum (𝓞 K)), ↑s ⊆ P ∧ ∀ H ∈ S, ∀ g : Field.absoluteGaloisGroup K,
      ∃ v ∈ s, ∃ f ∈ frobeniusSet {v}, f * g⁻¹ ∈ H := by
  classical
  obtain ⟨t, ht, h⟩ :=
    (dense_frobeniusSet hP).exists_finset_forall_mul_inv_mem hs ho
  have hplace (x : t) : ∃ v ∈ P, x.val ∈ frobeniusSet {v} := by
    obtain ⟨v, hv, hq⟩ := mem_frobeniusSet.mp (ht x.property)
    exact ⟨v, hv, mem_frobeniusSet.mpr ⟨v, rfl, hq⟩⟩
  choose v hv hf using hplace
  refine ⟨Finset.univ.image v, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
    exact hv x
  intro H hH g
  obtain ⟨x, hx, hmem⟩ := h H hH g
  let a : t := ⟨x, hx⟩
  exact ⟨v a, Finset.mem_image_of_mem v (Finset.mem_univ _), x, hf a, hmem⟩

end TauCeti.GaloisRep
