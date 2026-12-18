/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import TauCeti.Algebra.Lie.Symplectic.IsSimple
public import TauCeti.LinearAlgebra.Eigenspace.Unipotent
public import Mathlib.LinearAlgebra.FixedSubmodule
import Mathlib.LinearAlgebra.FreeModule.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.Algebra.Lie.Symplectic.Transvection
import TauCeti.Algebra.Lie.Subalgebra.Goursat
import TauCeti.Algebra.Lie.Symplectic.Automorphism.Realization
import TauCeti.LinearAlgebra.End.Nilpotent.Centralizer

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

private theorem exists_eq_smul_one_of_commute_skewAdjoint (hB : B.IsAlt) (F : End K V)
    (hc : ∀ X : skewAdjointLieSubalgebra B, Commute F X.val) :
    ∃ c : K, F = c • 1 := by
  by_cases h : B = 0
  · subst B
    have hm : F ∈ Set.center (End K V) := by
      rw [Semigroup.mem_center_iff]
      intro X
      have hx : X ∈ skewAdjointLieSubalgebra (0 : LinearMap.BilinForm K V) := by
        -- The Lie subalgebra and the skew-adjoint submodule have the same carrier.
        change X ∈ (0 : LinearMap.BilinForm K V).skewAdjointSubmodule
        rw [mem_skewAdjointSubmodule]
        intro _ _
        simp
      exact (hc ⟨X, hx⟩).eq.symm
    obtain ⟨c, _, hc⟩ := Module.End.mem_center_iff.mp hm
    exact ⟨c, hc⟩
  · refine LinearMap.BilinForm.exists_eq_smul_one_of_commute_smulRight_flip h F (fun v ↦ ?_)
    rw [← hB.coe_transvectionGenerator v]
    exact hc _

variable {W : Type*} [AddCommGroup W] [Module K W]

private theorem exists_eq_smul_of_lieConj_eq (hB : B.IsAlt) (f g : V ≃ₗ[K] W)
    (hc : ∀ X : skewAdjointLieSubalgebra B, f.lieConj X.val = g.lieConj X.val) :
    ∃ c : K, ∀ x, f x = c • g x := by
  let F := g.symm.toLinearMap.comp f.toLinearMap
  obtain ⟨c, h⟩ :=
    exists_eq_smul_one_of_commute_skewAdjoint hB F fun X ↦ by
      ext z
      apply g.injective
      have he := LinearMap.congr_fun (hc X) (f z)
      simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
        LinearEquiv.symm_apply_apply] at he
      simpa only [F, mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply] using he
  refine ⟨c, fun x ↦ ?_⟩
  have hx : F x = c • x := LinearMap.congr_fun h x
  calc f x = g (F x) := (g.apply_symm_apply _).symm
       _ = c • g x := by rw [hx, map_smul]

/-- Let `a` and `b` be unipotent linear automorphisms. If a linear equivalence `A` intertwines
their conjugation actions on all skew-adjoint endomorphisms of an alternating form on the
source, then `A` intertwines the automorphisms themselves. The form may be degenerate. -/
theorem IsAlt.comp_eq_of_lieConj_of_isUnipotent (hB : B.IsAlt)
    (A : V ≃ₗ[K] W) {a : V ≃ₗ[K] V} {b : W ≃ₗ[K] W}
    (ha : (GeneralLinearGroup.ofLinearEquiv a).IsUnipotent)
    (hb : (GeneralLinearGroup.ofLinearEquiv b).IsUnipotent)
    (hc : ∀ X : skewAdjointLieSubalgebra B,
      A.lieConj (a.lieConj X.val) = b.lieConj (A.lieConj X.val)) :
    A.toLinearMap.comp a.toLinearMap = b.toLinearMap.comp A.toLinearMap := by
  obtain ⟨c, h⟩ :=
    exists_eq_smul_of_lieConj_eq hB (a.trans A) (A.trans b) hc
  by_cases! hn : Nontrivial W
  · have hh : Module.End.HasUnifEigenvalue b.toLinearMap 1 ⊤ := by
      -- The top-index generalized eigenspace is the maximal generalized eigenspace.
      -- The general linear group element acts by the underlying linear equivalence.
      change Module.End.maxGenEigenspace (GeneralLinearGroup.ofLinearEquiv b : End K W) 1 ≠ ⊥
      rw [hb.maxGenEigenspace_one_eq_top]
      exact top_ne_bot
    have he : Module.End.HasEigenvalue b.toLinearMap 1 := hh.lt zero_lt_one
    obtain ⟨y, hy, hy0⟩ := he.exists_hasEigenvector
    have hby : b y = y := by simpa using Module.End.mem_eigenspace_iff.mp hy
    have hv : A.symm y ≠ 0 := (map_ne_zero_iff A.symm A.symm.injective).mpr hy0
    have hx : a (A.symm y) = c • A.symm y := by
      apply A.injective
      have hr : A (a (A.symm y)) = c • b (A (A.symm y)) := h _
      rw [hr, map_smul, A.apply_symm_apply, hby]
    have hc1 := ha.eigenvalue_eq_one hv hx
    ext x
    simpa [hc1] using h x
  · exact Subsingleton.elim _ _

private theorem finite_of_unipotent_of_finrank_fixedSubmodule_ne_zero (g : V ≃ₗ[K] V)
    (hg : (GeneralLinearGroup.ofLinearEquiv g).IsUnipotent)
    (h : finrank K g.toLinearMap.fixedSubmodule ≠ 0) : Module.Finite K V := by
  rw [GeneralLinearGroup.isUnipotent_ofLinearEquiv_iff] at hg
  obtain ⟨n, hn⟩ := hg
  rw [LinearMap.fixedSubmodule_eq_ker] at h
  exact Module.End.finite_of_pow_eq_zero_of_finite_ker hn
    (Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h))

/-- **The unbalanced unipotent pair criterion.** A Lie subalgebra of the square of a
symplectic Lie algebra surjecting onto both factors is the full product if it is stable
under conjugation by a pair of unipotent isometries with fixed spaces of different
finranks. This inequality already forces the underlying space to be finite-dimensional. -/
theorem IsAlt.eq_top_of_unipotent_pair [NeZero (2 : K)]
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
    · exact finite_of_unipotent_of_finrank_fixedSubmodule_ne_zero b.toLinearEquiv hb
        (fun h₀ ↦ hne (hz.trans h₀.symm))
    · exact finite_of_unipotent_of_finrank_fixedSubmodule_ne_zero a.toLinearEquiv ha hz
  have hs := hB.isSimple_skewAdjointLieSubalgebra hnd
  obtain htop | ⟨f, hf⟩ := S.eq_top_or_exists_lieEquiv_graph
    hs.eq_bot_or_eq_top hs.eq_bot_or_eq_top p₁ p₂
  · exact htop
  obtain ⟨_, A, _, hA⟩ :=
    hB.exists_linearEquiv_lieConj_of_skewAdjoint hB (Or.inl hnd) f
  exfalso
  apply hne
  refine (A.fixedSubmoduleCongr (hB.comp_eq_of_lieConj_of_isUnipotent A ha hb ?_)).finrank_eq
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

/-- Two surjective Lie maps into the same Lie algebra are jointly surjective if a
symplectic realization of their image is stable under an unbalanced unipotent pair.
The source need not be finite-dimensional. -/
theorem IsAlt.surjective_prod_of_unipotent_pair [NeZero (2 : K)]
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
    intro y
    obtain ⟨x, hx⟩ := (e.surjective.comp hf) y
    exact ⟨⟨F x, x, rfl⟩, hx⟩
  have hp₂ : Function.Surjective fun p : F.range ↦ p.val.2 := by
    intro y
    obtain ⟨x, hx⟩ := (e.surjective.comp hg) y
    exact ⟨⟨F x, x, rfl⟩, hx⟩
  have hF : Function.Surjective F := by
    refine F.range_eq_top.mp (hB.eq_top_of_unipotent_pair hnd F.range hp₁ hp₂
      ha hb hne ?_)
    rintro ⟨_, t, rfl⟩
    obtain ⟨s, hs⟩ := hstable t
    exact ⟨⟨F s, s, rfl⟩, hs⟩
  rintro ⟨x, y⟩
  obtain ⟨t, ht⟩ := hF (e x, e y)
  exact ⟨t, Prod.ext (e.injective (congrArg Prod.fst ht)) (e.injective (congrArg Prod.snd ht))⟩

end LinearMap.BilinForm
