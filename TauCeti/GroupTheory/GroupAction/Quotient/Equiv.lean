/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Quotient.Hom
public import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.Algebra.Group.Subgroup.Prod
import TauCeti.Algebra.GroupAction.CosetRepresentation
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Equivalences for coset actions

Two coset actions are equivariantly isomorphic exactly when their subgroups are conjugate.
For a subgroup of a product, taking orbits under the second factor leaves the coset
space of the first projection. This computes the base of a transitive biset.
-/

public section

open MulAction
open scoped Pointwise

namespace Subgroup

variable {G H : Type*} [Group G] [Group H]

/-- Classification of coset spaces as left `G`-sets, without a chosen common carrier. -/
theorem exists_equiv_quotient_iff_mem_orbit (K L : Subgroup G) :
    (∃ e : G ⧸ K ≃ G ⧸ L, ∀ (g : G) x, e (g • x) = g • e x) ↔
      K ∈ orbit (ConjAct G) L := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective (e (QuotientGroup.mk 1))
    have h := TauCeti.MulAction.stabilizer_eq_of_injective e e.injective
      (fun g : G ↦ he g (QuotientGroup.mk 1))
    rw [← hs, TauCeti.stabilizer_quotientGroup_mk, stabilizer_quotient] at h
    exact ⟨ConjAct.toConjAct s, (toConjAct_smul_eq_mulAut_conj_smul s L).trans h⟩
  · rintro ⟨g, hg⟩
    obtain ⟨s, rfl⟩ := ConjAct.toConjAct.surjective g
    have hs : ConjAct.toConjAct s⁻¹ • K = L := by
      rw [← hg, ConjAct.toConjAct_inv, inv_smul_smul]
    exact ⟨quotientEquivOfConjAct hs, quotientEquivOfConjAct_smul hs⟩

variable (S : Subgroup (G × H))

/-- The second factor acts on cosets by left translation through the right inclusion. -/
local instance quotientInrMulAction : MulAction H ((G × H) ⧸ S) :=
  MulAction.compHom _ (MonoidHom.inr G H)

/-- Two cosets lie in the same second-factor orbit precisely when their first
coordinates represent the same coset of the projected subgroup. -/
theorem orbitRel_inr_quotient_mk_iff (a b : G × H) :
    orbitRel H ((G × H) ⧸ S) a b ↔
      (a.1 : G ⧸ S.map (MonoidHom.fst G H)) = b.1 := by
  have hact (h : H) (g : G × H) :
      h • (g : (G × H) ⧸ S) = ((MonoidHom.inr G H h * g : G × H) : (G × H) ⧸ S) := by
    rw [compHom_smul_def (MonoidHom.inr G H), MulAction.Quotient.smul_mk, smul_eq_mul]
  rw [orbitRel_apply, ← TauCeti.mem_doubleCoset_range_iff_mk_mem_orbit _ hact,
    MonoidHom.range_inr, ← MonoidHom.ker_fst,
    ← DoubleCoset.map_mem_doubleCoset_map_iff (φ := MonoidHom.fst G H) le_rfl,
    map_ker_self, DoubleCoset.mem_doubleCoset]
  simp only [SetLike.mem_coe, ← DoubleCoset.rel_iff, DoubleCoset.bot_rel_eq_leftRel,
    QuotientGroup.leftRel_apply, MonoidHom.fst_apply, ← QuotientGroup.eq]
  exact eq_comm

/-- Forgetting the second coordinate identifies second-factor orbits with the cosets
of the projected subgroup. -/
noncomputable def orbitRelQuotientInrEquiv :
    orbitRel.Quotient H ((G × H) ⧸ S) ≃ G ⧸ S.map (MonoidHom.fst G H) :=
  Setoid.surjectiveKerEqEquiv _
    ⟨(S.map (MonoidHom.fst G H)).quotientMapₑ _ (le_comap_map _ _),
      quotientMapₑ_surjective _ (QuotientGroup.mk_surjective.comp Prod.fst_surjective),
      Setoid.ext fun x y ↦ by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
        rw [Setoid.ker_def, quotientMapₑ_mk, quotientMapₑ_mk, orbitRel_inr_quotient_mk_iff]
        rfl⟩

@[simp]
theorem orbitRelQuotientInrEquiv_mk (a : G × H) :
    S.orbitRelQuotientInrEquiv (Quotient.mk'' (a : (G × H) ⧸ S)) = a.1 := by
  rw [orbitRelQuotientInrEquiv, Setoid.surjectiveKerEqEquiv_apply_mk]
  exact quotientMapₑ_mk _ _ _

@[simp]
theorem orbitRelQuotientInrEquiv_symm_mk (g : G) :
    S.orbitRelQuotientInrEquiv.symm (QuotientGroup.mk g) =
      Quotient.mk'' ((g, (1 : H)) : (G × H) ⧸ S) := by
  rw [Equiv.symm_apply_eq, orbitRelQuotientInrEquiv_mk]

end Subgroup
