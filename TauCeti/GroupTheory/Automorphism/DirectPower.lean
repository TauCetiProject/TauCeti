/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import TauCeti.GroupTheory.NormalSubgroup.DirectFactor

/-!
# Automorphisms of direct powers of a nonabelian simple group

The product action of the wreath product of the automorphism group by the symmetric group
accounts for every automorphism of the direct power, even for an infinite index set. Thus
the only ambiguity in identifying such a product with a family of simple factors is a
permutation and a choice of automorphism in each coordinate.
-/

public section

namespace TauCeti.WreathProduct

variable {ι S : Type*} [Group S]

private theorem exists_coordinate (e : MulAut (ι → S)) [IsSimpleGroup S]
    (hS : ¬ IsMulCommutative S) (i : ι) :
    ∃ j : ι, ∃ a : MulAut S, ∀ x, e x i = a (x j) := by
  classical
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  have hne : e.symm (Pi.mulSingle i s) ≠ 1 := by
    intro h
    have he := congrFun (e.symm.map_eq_one_iff.mp h) i
    exact hs (by simpa using he)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  let f := (Pi.evalMonoidHom (fun _ : ι ↦ S) j).comp e.symm.toMonoidHom
  have hf : Function.Surjective f := (Function.surjective_eval j).comp e.symm.surjective
  obtain ⟨a, ha⟩ := f.exists_mulEquiv_apply_eq_of_mulSingle_ne_one hf (i := i) hS (x := s) hj
  refine ⟨j, a.symm, fun x ↦ (a.eq_symm_apply).mpr ?_⟩
  simpa [f] using ha (e x)

/-- Every automorphism of a direct power of a nonabelian simple group is induced by the
product action of its automorphism wreath product. -/
theorem surjective_toMulAut [IsSimpleGroup S] (hS : ¬ IsMulCommutative S) :
    Function.Surjective (MulDistribMulAction.toMulAut (WreathProduct (MulAut S) ι) (ι → S)) := by
  intro e
  -- Removing the output automorphisms leaves a bijective precomposition map.
  choose σ a ha using exists_coordinate e hS
  have hb : Function.Bijective (fun x : ι → S ↦ x ∘ σ) := by
    have he : (fun x : ι → S ↦ x ∘ σ) = (MulEquiv.piCongrRight a).symm ∘ e := by
      funext x
      apply (MulEquiv.piCongrRight a).injective
      rw [Function.comp_apply, MulEquiv.apply_symm_apply]
      exact funext fun i ↦ (ha i x).symm
    rw [he]
    exact (MulEquiv.piCongrRight a).symm.bijective.comp e.bijective
  have hσ : Function.Bijective σ :=
    ⟨Function.surjective_comp_right_iff_injective.mp hb.2,
      Function.injective_comp_right_iff_surjective.mp hb.1⟩
  exact ⟨⟨a, (Equiv.ofBijective σ hσ).symm⟩, MulEquiv.ext fun x ↦ funext fun i ↦ (ha i x).symm⟩

variable (ι) in
/-- The automorphism group of a direct power of a nonabelian simple group is the semidirect
product of the coordinate automorphisms by the permutations of the index set. -/
noncomputable def mulEquivMulAut [IsSimpleGroup S] (hS : ¬ IsMulCommutative S) :
    WreathProduct (MulAut S) ι ≃* MulAut (ι → S) :=
  MulEquiv.ofBijective (MulDistribMulAction.toMulAut _ _)
    ⟨fun _ _ h ↦ eq_of_smul_eq_smul fun x ↦ DFunLike.congr_fun h x, surjective_toMulAut hS⟩

/-- The base automorphism at the output coordinate acts after reindexing. -/
@[simp]
theorem mulEquivMulAut_apply [IsSimpleGroup S] (hS : ¬ IsMulCommutative S)
    (w : WreathProduct (MulAut S) ι) (x : ι → S) (i : ι) :
    mulEquivMulAut ι hS w x i = w.left i (x (w.right⁻¹ i)) :=
  (rfl)

/-- The inverse equivalence recovers the unique wreath product element with the given
coordinate action. -/
theorem mulEquivMulAut_symm_apply_eq_iff [IsSimpleGroup S] (hS : ¬ IsMulCommutative S)
    (e : MulAut (ι → S)) (w : WreathProduct (MulAut S) ι) :
    (mulEquivMulAut ι hS).symm e = w ↔ ∀ x i, e x i = w.left i (x (w.right⁻¹ i)) := by
  rw [MulEquiv.symm_apply_eq]
  simp only [← mulEquivMulAut_apply hS, ← funext_iff, DFunLike.ext_iff]

end TauCeti.WreathProduct
