/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.RelativelyHyperbolic.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Geometry.Group.RelativelyHyperbolic.GTree
import TauCeti.GroupTheory.Coprod.Basic
import TauCeti.GroupTheory.Coprod.Factors
import TauCeti.GroupTheory.GraphOfGroups.BassSerre.FreeProduct
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Free products of finitely many groups are hyperbolic relative to their infinite factors

A free product `(∗ᵢ Mᵢ) ∗ F(X)` of finitely many groups `Mᵢ` and a free group of finite rank acts on
its Bass–Serre tree with finitely many orbits of edges and trivial edge stabilizers. So it is
hyperbolic relative to the family of the infinite groups among the `Mᵢ`. The free group `F(X)`
is not a member of this family. A free product `M ∗ N` of two infinite groups is hyperbolic relative
to `(M, N)`; for example, `ℤ² ∗ ℤ` is hyperbolic relative to `(ℤ², ℤ)`.

## Main results

* `Group.isHyperbolicRelativeToFamily_coprod_coprodI_freeGroup`: the free product
  `(∗ᵢ Mᵢ) ∗ F(X)`, for finite index types, is hyperbolic relative to the infinite groups among the
  `Mᵢ`.
* `Group.isHyperbolicRelativeToFamily_coprodI`: the same for `∗ᵢ Mᵢ`.
* `Group.isHyperbolicRelativeToFamily_coprod`: a free product `M ∗ N` of two infinite groups is
  hyperbolic relative to `(M, N)`.

## References

* B. H. Bowditch, *Relatively hyperbolic groups*, Internat. J. Algebra Comput. 22 (2012), 1250016,
  §2.
* J.-P. Serre, *Trees*, Chapter I, §5.
-/

public section

open Function Monoid MulAction Set TauCeti

universe u v w

namespace Group

/-- **Free products of finitely many groups are hyperbolic relative to their infinite factors.**
Let `Mᵢ` be a finite family of groups and `X` a finite type. The free product `(∗ᵢ Mᵢ) ∗ F(X)` is
hyperbolic relative to the family of those factors `Mᵢ` that are infinite. -/
theorem isHyperbolicRelativeToFamily_coprod_coprodI_freeGroup {ι : Type u} [Finite ι]
    (M : ι → Type w) [∀ i, Group (M i)] (X : Type v) [Finite X] :
    IsHyperbolicRelativeToFamily fun i : {i // Infinite (M i)} ↦
      ((Coprod.inl.comp (CoprodI.of (i := i.val)) :
        M i →* Coprod (CoprodI M) (FreeGroup X))).range := by
  have hinf (i : ι) : Infinite (stabilizer (Coprod (CoprodI M) (FreeGroup X))
      (GraphOfGroups.freeProductTree.vertex M X i)) ↔ Infinite (M i) := by
    rw [GraphOfGroups.stabilizer_freeProductTree_vertex]
    exact (MonoidHom.ofInjective (Coprod.inl_injective.comp
      (CoprodI.of_injective i))).toEquiv.infinite_iff.symm
  simp only [← GraphOfGroups.stabilizer_freeProductTree_vertex]
  refine ⟨pairwiseNotConj_iff.2 fun i j g hg ↦ Subtype.ext ?_, ?_⟩
  · -- If distinct vertices have the same stabilizer, it fixes a dart, so it is trivial.
    refine GraphOfGroups.freeProductTree.eq_of_smul_vertex_eq (g := g) (by_contra fun hne ↦ ?_)
    obtain ⟨e, -, he⟩ := GTree.exists_src_eq_and_stabilizer_inf_le hne
    rw [← conj_smul_stabilizer, hg, inf_idem,
      GraphOfGroups.stabilizer_freeProductTree_dart_eq_bot, le_bot_iff] at he
    have := (hinf j).2 j.property
    rw [he] at this
    exact not_finite (⊥ : Subgroup (Coprod (CoprodI M) (FreeGroup X)))
  · have := Finite.of_equiv _ (GraphOfGroups.freeProductTree.quotientIso M X).equivE.symm
    have h := (GraphOfGroups.freeProductTree M X).isRelativelyHyperbolicGraphAction fun e ↦ by
      rw [GraphOfGroups.stabilizer_freeProductTree_dart_eq_bot]
      infer_instance
    convert h.isHyperbolicRelativeTo using 1
    ext P
    constructor
    · intro hP
      obtain ⟨i, g, rfl⟩ := mem_familyConjugates_iff.1 hP
      exact (conj_smul_mem_infiniteStabilizers_iff g).2
        (stabilizer_mem_infiniteStabilizers_iff.2 ((hinf i).2 i.property))
    · intro hP
      obtain ⟨hv, v, rfl⟩ := mem_infiniteStabilizers_iff.1 hP
      obtain hbot | ⟨g, i, rfl⟩ :=
        GraphOfGroups.stabilizer_freeProductTree_eq_bot_or_exists_smul_vertex_eq v
      · rw [hbot] at hv
        exact (not_finite (⊥ : Subgroup (Coprod (CoprodI M) (FreeGroup X)))).elim
      · rw [← conj_smul_stabilizer] at hP ⊢
        rw [conj_smul_mem_infiniteStabilizers_iff, stabilizer_mem_infiniteStabilizers_iff] at hP
        exact mem_familyConjugates_iff.2 ⟨⟨i, (hinf i).1 hP⟩, g, rfl⟩

/-- The free product `∗ᵢ Mᵢ` of a finite family of groups is hyperbolic relative to the family of
those factors `Mᵢ` that are infinite. -/
theorem isHyperbolicRelativeToFamily_coprodI {ι : Type u} [Finite ι] (M : ι → Type w)
    [∀ i, Group (M i)] : IsHyperbolicRelativeToFamily fun i : {i // Infinite (M i)} ↦
      (CoprodI.of (M := M) (i := i.val)).range := by
  have hinl : Bijective (Coprod.inl : CoprodI M →* Coprod (CoprodI M) (FreeGroup PEmpty.{1})) :=
    Coprod.inl_bijective
  convert (isHyperbolicRelativeToFamily_coprod_coprodI_freeGroup M PEmpty.{1}).map
    (MulEquiv.ofBijective _ hinl).symm using 2 with i
  rw [MonoidHom.map_range]
  congr 1
  ext m : 1
  simp [MulEquiv.eq_symm_apply]

/-- The free product `M ∗ N` of two infinite groups is hyperbolic relative to the family
`(M, N)`. -/
theorem isHyperbolicRelativeToFamily_coprod (M : Type u) (N : Type v) [Group M] [Group N]
    [Infinite M] [Infinite N] : IsHyperbolicRelativeToFamily
      ![(Coprod.inl : M →* Coprod M N).range, (Coprod.inr : N →* Coprod M N).range] := by
  have hinf (b : Bool) : Infinite (Coprod.Factors M N b) :=
    match b with
    | false => inferInstanceAs (Infinite (ULift M))
    | true => inferInstanceAs (Infinite (ULift N))
  have h := (isHyperbolicRelativeToFamily_coprodI (Coprod.Factors M N)).map
    Coprod.equivCoprodI.symm
  let e : Fin 2 ≃ {b // Infinite (Coprod.Factors M N b)} :=
    finTwoEquiv.trans (Equiv.subtypeUnivEquiv hinf).symm
  have he₀ : e 0 = ⟨false, hinf false⟩ := by simp [e, finTwoEquiv]
  have he₁ : e 1 = ⟨true, hinf true⟩ := by simp [e, finTwoEquiv]
  rw [← e.isHyperbolicRelativeToFamily_comp_iff] at h
  -- The isomorphism with the free product of the family matches the factors.
  have hfalse : (CoprodI.of (M := Coprod.Factors M N) (i := false)).range.map
      ((Coprod.equivCoprodI : Coprod M N ≃* _).symm : _ →* Coprod M N) =
        (Coprod.inl : M →* Coprod M N).range := by
    rw [MonoidHom.map_range, Coprod.equivCoprodI_symm_comp_of_false]
    exact MonoidHom.range_comp_of_surjective _ _ MulEquiv.ulift.surjective
  have htrue : (CoprodI.of (M := Coprod.Factors M N) (i := true)).range.map
      ((Coprod.equivCoprodI : Coprod M N ≃* _).symm : _ →* Coprod M N) =
        (Coprod.inr : N →* Coprod M N).range := by
    rw [MonoidHom.map_range, Coprod.equivCoprodI_symm_comp_of_true]
    exact MonoidHom.range_comp_of_surjective _ _ MulEquiv.ulift.surjective
  convert h using 1
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [comp_apply, he₀, hfalse, Matrix.cons_val_zero]
  · rw [comp_apply, he₁, htrue, Matrix.cons_val_one, Matrix.cons_val_fin_one]

end Group
