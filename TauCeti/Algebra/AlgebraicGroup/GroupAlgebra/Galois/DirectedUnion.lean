/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Map
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Data.Set.Finite

/-!
# Directed unions of invariant group algebras

An invariant belongs to the image of the invariant algebra of a subrepresentation
precisely when its exponents belong to the subrepresentation. Each exponent in
the support of an invariant has finite orbit because the action preserves the
finite support. Thus finitely generated stable submodules suffice even if some
other exponents have infinite orbits.
-/

public section

open TauCeti.GaloisDescent Representation.IntertwiningMap

variable {k L M : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
  {ρ : Representation ℤ (L ≃ₐ[k] L) M}

/-- The invariant algebra of a stable submodule maps onto the invariants supported there. -/
theorem Subrepresentation.mem_range_groupAlgebraInvariantsAlgHom_subtype_iff
    (U : Subrepresentation ρ)
    (x : groupAlgebraInvariants ρ) :
    x ∈ U.subtype.groupAlgebraInvariantsAlgHom.range ↔
      ∀ m ∈ x.val.coeff.support, m.toAdd ∈ U := by
  let f := U.toSubmodule.subtype.toAddMonoidHom.toMultiplicative
  have hf : Function.Injective f := U.toSubmodule.subtype_injective
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩ m hm
    rw [coe_groupAlgebraInvariantsAlgHom, Subrepresentation.toLinearMap_subtype,
      MonoidAlgebra.coeff_mapDomainBialgHom_apply] at hm
    have hn : Finsupp.mapDomain f y.val.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
    obtain ⟨n, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero hn
    exact n.toAdd.property
  · intro hx
    have hs : ↑x.val.coeff.support ⊆ Set.range f := fun m hm ↦
      ⟨Multiplicative.ofAdd ⟨m.toAdd, hx m hm⟩, rfl⟩
    refine ⟨⟨MonoidAlgebra.comapDomain f hf x.val, ?_⟩, ?_⟩
    · refine (mem_groupAlgebraInvariants_iff_coeff _ _).mpr fun σ m ↦ ?_
      simp only [MonoidAlgebra.coeff_comapDomain, Finsupp.comapDomain_apply]
      simpa only [f, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
        LinearMap.toAddMonoidHom_coe, Submodule.subtype_apply, toAdd_ofAdd,
        Subrepresentation.coe_toRepresentation_apply] using
        (mem_groupAlgebraInvariants_iff_coeff ρ _).mp x.property σ (f m)
    · apply Subtype.ext
      rw [coe_groupAlgebraInvariantsAlgHom, Subrepresentation.toLinearMap_subtype,
        TauCeti.MonoidAlgebra.coe_mapDomainBialgHom]
      exact MonoidAlgebra.mapDomain_comapDomain hs hf

/-- Enlarging the stable submodule enlarges its image in the invariant algebra. -/
theorem Representation.monotone_range_groupAlgebraInvariantsAlgHom_subtype
    (ρ : Representation ℤ (L ≃ₐ[k] L) M) :
    Monotone fun U : Subrepresentation ρ ↦ U.subtype.groupAlgebraInvariantsAlgHom.range := by
  intro U V h x hx
  rw [Subrepresentation.mem_range_groupAlgebraInvariantsAlgHom_subtype_iff] at hx ⊢
  exact fun m hm ↦ h (hx m hm)

/-- For any action, the invariant group algebras of finitely generated stable submodules
have directed union equal to the full invariant algebra. -/
theorem TauCeti.GaloisDescent.iSup_range_groupAlgebraInvariantsAlgHom :
    (⨆ U : {U : Subrepresentation ρ // U.toSubmodule.FG},
      U.val.subtype.groupAlgebraInvariantsAlgHom.range) = ⊤ := by
  refine Algebra.eq_top_iff.mpr fun x ↦ ?_
  have horbit (m : Multiplicative M) (hm : m ∈ x.val.coeff.support) :
      (Set.range fun σ ↦ ρ σ m.toAdd).Finite := by
    refine (x.val.coeff.support.finite_toSet.image Multiplicative.toAdd).subset ?_
    rintro _ ⟨σ, rfl⟩
    refine ⟨.ofAdd (ρ σ m.toAdd), Finsupp.mem_support_iff.mpr ?_, rfl⟩
    intro hz
    have h := (mem_groupAlgebraInvariants_iff_coeff ρ _).mp x.property σ⁻¹ m
    rw [inv_inv, hz, map_zero] at h
    exact Finsupp.mem_support_iff.mp hm h.symm
  obtain ⟨V, hV⟩ := x.val.coeff.support.finite_toSet.exists_forall_of_forall_exists
    (p := fun m (U : {U : Subrepresentation ρ // U.toSubmodule.FG}) ↦ m.toAdd ∈ U.val)
    (fun _ _ U V h hv ↦
      have hUV : U.val ≤ V.val := h
      hUV hv)
    (fun m hm ↦ ⟨⟨ρ.cyclicSubrepresentation m.toAdd, ρ.fg_cyclicSubrepresentation (horbit m hm)⟩,
      ρ.mem_cyclicSubrepresentation_self m.toAdd⟩)
  exact Algebra.mem_iSup_of_mem V
    ((V.val.mem_range_groupAlgebraInvariantsAlgHom_subtype_iff x).mpr hV)
