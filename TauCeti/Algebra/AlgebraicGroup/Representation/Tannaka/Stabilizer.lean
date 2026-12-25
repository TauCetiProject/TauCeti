/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Evaluation
public import TauCeti.LinearAlgebra.End.Preserving

/-!
# Stabilizers in the tensor automorphism group

Let `F` be a family of `A`-submodules `F M i` of `A ⊗[R] M` for each finite comodule `M`, with any
index type.

* `TauCeti.Tannaka.tensorAutStabilizer` is the group of tensor automorphisms of scalar extension
  that preserve every `F M i`.
* `TauCeti.Tannaka.tensorAutTrivialOnSubquotient` is the group of those that act as the identity
  on every `F M i / G M i`, for a second family `G` contained in `F`.

If the members of `F` are sums of members of another family, then the stabilizer of that family is
contained in the stabilizer of `F` (`TauCeti.Tannaka.tensorAutStabilizer_le_of_exists_eq_biSup`).

The second group is contained in the stabilizer of `F`
(`TauCeti.Tannaka.tensorAutTrivialOnSubquotient_le_tensorAutStabilizer`). Its intersection with any
group of automorphisms preserving both families is normal in that group
(`TauCeti.Tannaka.normal_tensorAutTrivialOnSubquotient_subgroupOf`). For a filtration one takes
`G` to be `F` with its index shifted.

If the families are scalar extensions of families of `R`-submodules, both groups are stable under
change of the value algebra `A` (`TauCeti.Tannaka.tensorAutStabilizer_baseChange_le_comap`,
`TauCeti.Tannaka.tensorAutTrivialOnSubquotient_baseChange_le_comap`).
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.Tannaka

universe u v

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H] {ι : Type*}

section Stabilizer

variable {A : Type u} [CommSemiring A] [Algebra R A]

/-- The tensor automorphisms that, together with their inverses, preserve every member of a family
of submodules of the scalar extensions of finite comodules. -/
noncomputable def tensorAutStabilizer
    (F : ∀ M : FGComoduleCat.{u, v, u} R H, ι → Submodule A (A ⊗[R] M)) :
    Subgroup (Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)) :=
  tensorAutSubgroup R H A fun M ↦ (⨅ i, (F M i).endPreserving A).toSubmonoid

/-- An automorphism is in the stabilizer exactly when its components and those of its inverse
preserve every submodule of the family. -/
@[simp]
theorem mem_tensorAutStabilizer
    {F : ∀ M : FGComoduleCat.{u, v, u} R H, ι → Submodule A (A ⊗[R] M)}
    {η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)} :
    η ∈ tensorAutStabilizer F ↔ ∀ M i,
      Set.MapsTo (scalarExtensionComponent R H A η M) (F M i) (F M i) ∧
        Set.MapsTo (scalarExtensionComponent R H A η⁻¹ M) (F M i) (F M i) := by
  simp only [tensorAutStabilizer, mem_tensorAutSubgroup, Subsemiring.mem_toSubmonoid,
    Subalgebra.mem_toSubsemiring, Algebra.mem_iInf, Submodule.mem_endPreserving, forall_and,
    Set.MapsTo, SetLike.mem_coe]

/-- If every member of `F` is a sum of members of `G`, then the automorphisms preserving `G`
preserve `F`. -/
theorem tensorAutStabilizer_le_of_exists_eq_biSup {κ : Type*}
    {F : ∀ M : FGComoduleCat.{u, v, u} R H, ι → Submodule A (A ⊗[R] M)}
    {G : ∀ M : FGComoduleCat.{u, v, u} R H, κ → Submodule A (A ⊗[R] M)}
    (h : ∀ M i, ∃ s : Set κ, F M i = ⨆ j ∈ s, G M j) :
    tensorAutStabilizer G ≤ tensorAutStabilizer F := by
  refine tensorAutSubgroup_mono R H A fun M f hf ↦ ?_
  rw [Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring, Algebra.mem_iInf] at hf ⊢
  intro i
  obtain ⟨s, hs⟩ := h M i
  rw [hs, iSup_subtype']
  exact Submodule.iInf_endPreserving_le_endPreserving_iSup A _
    (Algebra.mem_iInf.mpr fun j : s ↦ hf j)

/-- Change of value algebra preserves the stabilizer of a family of submodules of finite
comodules. -/
theorem tensorAutStabilizer_baseChange_le_comap {B : Type u} [CommSemiring B] [Algebra R B]
    (P : ∀ M : FGComoduleCat.{u, v, u} R H, ι → Submodule R M) (f : A →ₐ[R] B) :
    tensorAutStabilizer (fun M i ↦ (P M i).baseChange A) ≤
      (tensorAutStabilizer fun M i ↦ (P M i).baseChange B).comap
        (tensorAutMapValueHom R H A B f) := by
  intro η hη
  simp only [Subgroup.mem_comap, mem_tensorAutStabilizer, ← map_inv,
    scalarExtensionComponent_tensorAutMapValueHom]
  exact fun M i ↦ (mem_tensorAutStabilizer.mp hη M i).imp
    (Module.End.mapsTo_mapValue_baseChange f) (Module.End.mapsTo_mapValue_baseChange f)

end Stabilizer

section TrivialOnSubquotient

variable {A : Type u} [CommRing A] [Algebra R A]
  {F G : ∀ M : FGComoduleCat.{u, v, u} R H, ι → Submodule A (A ⊗[R] M)}

/-- For families `G ≤ F` of submodules, the tensor automorphisms that, together with their
inverses, act as the identity on every subquotient `F M i / G M i`. -/
noncomputable def tensorAutTrivialOnSubquotient (h : ∀ M i, G M i ≤ F M i) :
    Subgroup (Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)) :=
  tensorAutSubgroup R H A fun M ↦ ⨅ i, Submodule.endTrivialOnSubquotient A (h M i)

/-- An automorphism is trivial on the subquotients exactly when its components and those of its
inverse move each vector of `F M i` by a vector of `G M i`. -/
@[simp]
theorem mem_tensorAutTrivialOnSubquotient {h : ∀ M i, G M i ≤ F M i}
    {η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)} :
    η ∈ tensorAutTrivialOnSubquotient h ↔ ∀ M i,
      (∀ x ∈ F M i, scalarExtensionComponent R H A η M x - x ∈ G M i) ∧
        (∀ x ∈ F M i, scalarExtensionComponent R H A η⁻¹ M x - x ∈ G M i) := by
  simp only [tensorAutTrivialOnSubquotient, mem_tensorAutSubgroup, Submonoid.mem_iInf,
    Submodule.mem_endTrivialOnSubquotient, forall_and]

/-- An automorphism acting as the identity on every `F M i / G M i` preserves every `F M i`. -/
theorem tensorAutTrivialOnSubquotient_le_tensorAutStabilizer (h : ∀ M i, G M i ≤ F M i) :
    tensorAutTrivialOnSubquotient h ≤ tensorAutStabilizer F := by
  refine tensorAutSubgroup_mono R H A fun M f hf ↦ ?_
  rw [Submonoid.mem_iInf] at hf
  rw [Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring, Algebra.mem_iInf]
  exact fun i ↦ Submodule.endTrivialOnSubquotient_le_endPreserving A _ (hf i)

/-- For families `Q ≤ P` of submodules of finite comodules, change of value algebra preserves the
automorphisms acting as the identity on the scalar extension of `P M i` modulo that of `Q M i`. -/
theorem tensorAutTrivialOnSubquotient_baseChange_le_comap {B : Type u} [CommRing B] [Algebra R B]
    {P Q : ∀ M : FGComoduleCat.{u, v, u} R H, ι → Submodule R M} (h : ∀ M i, Q M i ≤ P M i)
    (f : A →ₐ[R] B) :
    tensorAutTrivialOnSubquotient (fun M i ↦ Submodule.baseChange_mono A (h M i)) ≤
      (tensorAutTrivialOnSubquotient fun M i ↦ Submodule.baseChange_mono B (h M i)).comap
        (tensorAutMapValueHom R H A B f) := by
  intro η hη
  simp only [Subgroup.mem_comap, mem_tensorAutTrivialOnSubquotient, ← map_inv,
    scalarExtensionComponent_tensorAutMapValueHom]
  exact fun M i ↦ (mem_tensorAutTrivialOnSubquotient.mp hη M i).imp
    (Module.End.mapValue_apply_sub_mem_baseChange f)
    (Module.End.mapValue_apply_sub_mem_baseChange f)

/-- Let `K` be a group of automorphisms preserving both families. The automorphisms in `K` that act
as the identity on every `F M i / G M i` form a normal subgroup of `K`. -/
theorem normal_tensorAutTrivialOnSubquotient_subgroupOf (h : ∀ M i, G M i ≤ F M i)
    {K : Subgroup (Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A))}
    (hF : K ≤ tensorAutStabilizer F) (hG : K ≤ tensorAutStabilizer G) :
    ((tensorAutTrivialOnSubquotient h).subgroupOf K).Normal := by
  have key {η θ : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)} (hθ : θ ∈ K)
      {M : FGComoduleCat.{u, v, u} R H} {i : ι}
      (hη : scalarExtensionComponent R H A η M ∈ Submodule.endTrivialOnSubquotient A (h M i)) :
      scalarExtensionComponent R H A (θ * η * θ⁻¹) M ∈
        Submodule.endTrivialOnSubquotient A (h M i) := by
    simp only [scalarExtensionComponent_mul, ← Module.End.mul_eq_comp]
    refine Submodule.mul_mul_mem_endTrivialOnSubquotient A hη
      (mem_tensorAutStabilizer.mp (hG hθ) M i).1 (mem_tensorAutStabilizer.mp (hF hθ) M i).2 ?_
    simpa only [scalarExtensionComponentGL_inv, scalarExtensionComponentGL_coe] using
      (scalarExtensionComponentGL R H A θ M).mul_inv
  refine ⟨fun η hη θ ↦ ?_⟩
  rw [Subgroup.mem_subgroupOf, tensorAutTrivialOnSubquotient, mem_tensorAutSubgroup] at hη ⊢
  simp only [Submonoid.mem_iInf] at hη ⊢
  refine fun M ↦ ⟨fun i ↦ key θ.property ((hη M).1 i), fun i ↦ ?_⟩
  simpa only [Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv, conj_inv] using
    key θ.property ((hη M).2 i)

end TrivialOnSubquotient

end TauCeti.Tannaka
