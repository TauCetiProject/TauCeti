/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Map
public import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Directed unions of invariant group algebras

An invariant belongs to the image of the invariant algebra of a subrepresentation
precisely when its exponents belong to the subrepresentation. Hence a cover of the
character module by finitely generated stable submodules gives a directed cover
of the invariant algebra. Finite orbits suffice for the module cover by
`Representation.fg_cyclicSubrepresentation`.
-/

public section

namespace TauCeti.GaloisDescent

open Representation.IntertwiningMap

variable {k L M : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
  {ρ : Representation ℤ (L ≃ₐ[k] L) M}

/-- The invariant algebra of a stable submodule maps onto the invariants supported there. -/
theorem mem_range_groupAlgebraInvariantsAlgHom_subtype_iff (U : Subrepresentation ρ)
    (x : groupAlgebraInvariants ρ) :
    x ∈ U.subtype.groupAlgebraInvariantsAlgHom.range ↔
      ∀ m ∈ x.val.coeff.support, m.toAdd ∈ U := by
  let f := U.toSubmodule.subtype.toAddMonoidHom.toMultiplicative
  have hf : Function.Injective f := fun _ _ h ↦
    Multiplicative.toAdd.injective (Subtype.ext (congrArg Multiplicative.toAdd h))
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩ m hm
    rw [coe_groupAlgebraInvariantsAlgHom, Subrepresentation.toLinearMap_subtype] at hm
    have hn : Finsupp.mapDomain f y.val.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
    obtain ⟨n, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero hn
    exact n.toAdd.property
  · intro hx
    have hs : ↑x.val.coeff.support ⊆ Set.range f := fun m hm ↦
      ⟨Multiplicative.ofAdd ⟨m.toAdd, hx m hm⟩, rfl⟩
    refine ⟨⟨MonoidAlgebra.comapDomain f hf x.val, ?_⟩, ?_⟩
    · refine (mem_groupAlgebraInvariants_iff_coeff _ _).mpr fun σ m ↦ ?_
      change σ (x.val.coeff (.ofAdd ↑(U.toRepresentation σ⁻¹ m.toAdd))) = x.val.coeff (f m)
      rw [Subrepresentation.coe_toRepresentation_apply]
      exact (mem_groupAlgebraInvariants_iff_coeff ρ _).mp x.property σ (f m)
    · apply Subtype.ext
      rw [coe_groupAlgebraInvariantsAlgHom, Subrepresentation.toLinearMap_subtype]
      exact MonoidAlgebra.mapDomain_comapDomain hs hf

/-- Enlarging the stable submodule enlarges its image in the invariant algebra. -/
theorem monotone_range_groupAlgebraInvariantsAlgHom_subtype (ρ : Representation ℤ (L ≃ₐ[k] L) M) :
    Monotone fun U : Subrepresentation ρ ↦ U.subtype.groupAlgebraInvariantsAlgHom.range := by
  intro U V h x hx
  rw [mem_range_groupAlgebraInvariantsAlgHom_subtype_iff] at hx ⊢
  exact fun m hm ↦ h (hx m hm)

/-- If finitely generated stable submodules cover the character module, their invariant
group algebras have directed union equal to the full invariant algebra. -/
theorem iSup_range_groupAlgebraInvariantsAlgHom
    (hρ : ∀ v, ∃ U : Subrepresentation ρ, U.toSubmodule.FG ∧ v ∈ U) :
    (⨆ U : {U : Subrepresentation ρ // U.toSubmodule.FG},
      U.val.subtype.groupAlgebraInvariantsAlgHom.range) = ⊤ := by
  classical
  refine Algebra.eq_top_iff.mpr fun x ↦ ?_
  choose U hU hmem using hρ
  let stage : Multiplicative M → {U : Subrepresentation ρ // U.toSubmodule.FG} :=
    fun m ↦ ⟨U m.toAdd, hU m.toAdd⟩
  obtain ⟨V, hV⟩ := (x.val.coeff.support.image stage).exists_le
  refine Algebra.mem_iSup_of_mem V ?_
  rw [mem_range_groupAlgebraInvariantsAlgHom_subtype_iff]
  intro m hm
  have h : U m.toAdd ≤ V.val := hV _ (Finset.mem_image_of_mem stage hm)
  exact h (hmem m.toAdd)

end TauCeti.GaloisDescent
