/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import TauCeti.Algebra.Lie.Symplectic.IsSimple
public import TauCeti.Algebra.Lie.Symplectic.Automorphism.Unipotent
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.Algebra.Lie.Subalgebra.Goursat
import TauCeti.Algebra.Lie.Symplectic.Automorphism.Realization

/-!
# Unipotent pairs with unequal fixed-space dimensions

For unipotent automorphisms, intertwining their conjugation actions on the skew-adjoint
endomorphisms of an alternating form already intertwines their actions on the underlying
vectors. Indeed the two composites differ by a scalar. A nonzero fixed vector for one
automorphism shows that this scalar is an eigenvalue of the other, hence equals one.

For a nondegenerate alternating form in characteristic different from two, an automorphism
of its Lie algebra is induced by a linear equivalence. If the two fixed spaces have unequal
dimensions this excludes the graph case of Goursat's lemma for a subdirect Lie subalgebra
stable under conjugation by the pair.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  §2.7, Lemma 2.12 (the two-factor argument).
-/

public section

open Module

namespace LinearMap.BilinForm

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V}

/-- **The unbalanced unipotent pair criterion.** Over a field of characteristic different from
two, a Lie subalgebra of the square of a symplectic Lie algebra surjecting onto both factors
is the full product if it is stable
under conjugation by a pair of unipotent isometries with fixed spaces of different
finranks. This inequality already forces the underlying space to be finite-dimensional. -/
theorem IsAlt.eq_top_of_unbalanced_unipotent_pair [NeZero (2 : K)]
    (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (S : LieSubalgebra K (skewAdjointLieSubalgebra B × skewAdjointLieSubalgebra B))
    (p₁ : Function.Surjective fun p : S ↦ p.val.1)
    (p₂ : Function.Surjective fun p : S ↦ p.val.2)
    {a b : B.IsometryEquiv B}
    (ha : (GeneralLinearGroup.ofLinearEquiv a.toLinearEquiv).IsUnipotent)
    (hb : (GeneralLinearGroup.ofLinearEquiv b.toLinearEquiv).IsUnipotent)
    (hne : finrank K a.toLinearEquiv.toLinearMap.fixedSubmodule ≠
      finrank K b.toLinearEquiv.toLinearMap.fixedSubmodule)
    (hstable : ∀ p : S, ∃ q : S,
      q.val.1.val = a.toLinearEquiv.lieConj p.val.1.val ∧
      q.val.2.val = b.toLinearEquiv.lieConj p.val.2.val) :
    S = ⊤ := by
  rcases subsingleton_or_nontrivial V with h | h
  · exact (hne (by simp [finrank_zero_of_subsingleton])).elim
  have : Module.Finite K V := by
    by_cases hz : finrank K a.toLinearEquiv.toLinearMap.fixedSubmodule = 0
    · exact hb.finite_of_finite_fixedSubmodule
        (Module.finite_of_finrank_pos (Nat.pos_of_ne_zero (fun h₀ ↦ hne (hz.trans h₀.symm))))
    · exact ha.finite_of_finite_fixedSubmodule
        (Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hz))
  have hs := hB.isSimple_skewAdjointLieSubalgebra hnd
  obtain htop | ⟨f, hf⟩ := S.eq_top_or_exists_lieEquiv_graph
    hs.eq_bot_or_eq_top hs.eq_bot_or_eq_top p₁ p₂
  · exact htop
  obtain ⟨_, A, _, hA⟩ :=
    hB.exists_linearEquiv_lieConj_of_skewAdjoint hB (Or.inl hnd) f
  exfalso
  apply hne
  refine (A.fixedSubmoduleCongr
    (IsAlt.comp_eq_comp_of_lieConj_comp_eq_on_skewAdjoint_of_isUnipotent hB A ha hb ?_)).finrank_eq
  intro X
  have hp : (X, f X) ∈ S := by
    rw [hf]
    exact (LieHom.mem_graph_iff f.toLieHom _).mpr rfl
  obtain ⟨q, hq₁, hq₂⟩ := hstable ⟨(X, f X), hp⟩
  have hq : q.val.2 = f q.val.1 := (LieHom.mem_graph_iff f.toLieHom _).mp (hf ▸ q.property)
  -- The projections of the subalgebra point (X, f X) are X and f X.
  change q.val.1.val = a.toLinearEquiv.lieConj X.val at hq₁
  change q.val.2.val = b.toLinearEquiv.lieConj (f X).val at hq₂
  rw [← hq₁, ← hA, ← hq, hq₂, hA]

/-- Over a field of characteristic different from two, two surjective Lie maps into the same
Lie algebra are jointly surjective if a symplectic realization of their image is stable
under an unbalanced unipotent pair.
The source need not be finite-dimensional. -/
theorem IsAlt.prod_surjective_of_unbalanced_unipotent_pair [NeZero (2 : K)]
    {T U : Type*} [LieRing T] [LieAlgebra K T] [LieRing U] [LieAlgebra K U]
    (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (e : U ≃ₗ⁅K⁆ skewAdjointLieSubalgebra B) (f g : T →ₗ⁅K⁆ U)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    {a b : B.IsometryEquiv B}
    (ha : (GeneralLinearGroup.ofLinearEquiv a.toLinearEquiv).IsUnipotent)
    (hb : (GeneralLinearGroup.ofLinearEquiv b.toLinearEquiv).IsUnipotent)
    (hne : finrank K a.toLinearEquiv.toLinearMap.fixedSubmodule ≠
      finrank K b.toLinearEquiv.toLinearMap.fixedSubmodule)
    (hstable : ∀ t : T, ∃ s : T,
      (e (f s)).val = a.toLinearEquiv.lieConj (e (f t)).val ∧
      (e (g s)).val = b.toLinearEquiv.lieConj (e (g t)).val) :
    Function.Surjective (f.prod g) := by
  let F := (e.toLieHom.comp f).prod (e.toLieHom.comp g)
  have hp₁ : Function.Surjective fun p : F.range ↦ p.val.1 := by
    apply Function.Surjective.of_comp (g := F.rangeRestrict)
    convert e.surjective.comp hf using 1
    funext t
    simp only [Function.comp_apply, LieHom.rangeRestrict_apply, F, LieHom.prod_apply,
      LieHom.comp_apply, LieEquiv.coe_toLieHom]
  have hp₂ : Function.Surjective fun p : F.range ↦ p.val.2 := by
    apply Function.Surjective.of_comp (g := F.rangeRestrict)
    convert e.surjective.comp hg using 1
    funext t
    simp only [Function.comp_apply, LieHom.rangeRestrict_apply, F, LieHom.prod_apply,
      LieHom.comp_apply, LieEquiv.coe_toLieHom]
  have hF : Function.Surjective F := by
    refine F.range_eq_top.mp (hB.eq_top_of_unbalanced_unipotent_pair hnd F.range hp₁ hp₂
      ha hb hne ?_)
    rintro ⟨p, hp⟩
    obtain ⟨t, rfl⟩ := (F.mem_range p).mp hp
    obtain ⟨s, hs⟩ := hstable t
    refine ⟨F.rangeRestrict s, ?_⟩
    simpa only [LieHom.rangeRestrict_apply, F, LieHom.prod_apply, LieHom.comp_apply,
      LieEquiv.coe_toLieHom] using hs
  have hComp : ⇑F = Prod.map e e ∘ ⇑(f.prod g) := by
    funext t
    simp only [F, Function.comp_apply, LieHom.prod_apply, LieHom.comp_apply,
      LieEquiv.coe_toLieHom, Prod.map_apply]
  rw [hComp] at hF
  exact hF.of_comp_left (e.injective.prodMap e.injective)

end LinearMap.BilinForm
