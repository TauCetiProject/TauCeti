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
import TauCeti.Algebra.Lie.Subalgebra.Goursat

/-!
# Unipotent pairs with unequal fixed-space dimensions

An isometry acts on the rank-one operator `N x : y ↦ B y x • x` by moving its direction
`x`. For a right-separating form, a unipotent isometry fixes this operator exactly when
it fixes `x`. Thus the fixed space on the original representation can be recovered
from the conjugation action on these operators.

For a nondegenerate alternating form, this rules out the graph case of Goursat's lemma
for a subdirect Lie subalgebra stable under conjugation by an unbalanced unipotent pair,
provided every automorphism of the symplectic Lie algebra is induced by an isometry.
-/

public section

open Module

namespace LinearMap.BilinForm

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V}

private theorem lieConj_smulRight_flip (g : B.IsometryEquiv B) (x : V) :
    g.toLinearEquiv.lieConj ((B.flip x).smulRight x) = (B.flip (g x)).smulRight (g x) := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨y, rfl⟩ := g.surjective z
  change g.toLinearEquiv.conj _ (g.toLinearEquiv y) = _
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  change g (B y x • x) = B (g y) (g x) • g x
  rw [map_smul, g.map_app]

/-- A unipotent isometry fixes the operator `y ↦ B y x • x` under conjugation exactly
when it fixes `x`. For nonzero `x`, invariance forces its line to be stable, and the only
possible eigenvalue is one. -/
theorem IsometryEquiv.lieConj_smulRight_flip_eq_self_iff (g : B.IsometryEquiv B)
    (hB : B.SeparatingRight) (hg : (GeneralLinearGroup.ofLinearEquiv g.toLinearEquiv).IsUnipotent)
    (x : V) :
    g.toLinearEquiv.lieConj ((B.flip x).smulRight x) = (B.flip x).smulRight x ↔ g x = x := by
  constructor
  · intro h
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨y, hy⟩ : ∃ y, B y x ≠ 0 := by
      by_contra! hzero
      exact hx (hB x hzero)
    have he := LinearMap.congr_fun h (g.toLinearEquiv y)
    rw [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply] at he
    change g (B y x • x) = B (g y) x • x at he
    rw [map_smul] at he
    have heig : g x = ((B y x)⁻¹ * B (g y) x) • x := by
      rw [mul_smul, ← he, inv_smul_smul₀ hy]
    exact heig.trans (by rw [hg.eigenvalue_eq_one hx heig, one_smul])
  · intro hx
    rw [lieConj_smulRight_flip, hx]

/-- An isometry intertwining the two conjugation actions on the symplectic Lie algebra
takes the fixed space of the first unipotent isometry onto that of the second. -/
theorem IsometryEquiv.map_fixedSubmodule_of_lieConj (h : B.IsometryEquiv B)
    (hB : B.IsAlt) (hsep : B.SeparatingRight) {a b : B.IsometryEquiv B}
    (ha : (GeneralLinearGroup.ofLinearEquiv a.toLinearEquiv).IsUnipotent)
    (hb : (GeneralLinearGroup.ofLinearEquiv b.toLinearEquiv).IsUnipotent)
    (hc : ∀ X : skewAdjointLieSubalgebra B,
      h.toLinearEquiv.lieConj (a.toLinearEquiv.lieConj X.val) =
        b.toLinearEquiv.lieConj (h.toLinearEquiv.lieConj X.val)) :
    a.toLinearEquiv.toLinearMap.fixedSubmodule.map h.toLinearEquiv.toLinearMap =
      b.toLinearEquiv.toLinearMap.fixedSubmodule := by
  have key (x : V) : a x = x ↔ b (h x) = h x := by
    let X : skewAdjointLieSubalgebra B :=
      ⟨(B.flip x).smulRight x, smulRight_flip_mem_skewAdjointSubmodule hB x⟩
    rw [← a.lieConj_smulRight_flip_eq_self_iff hsep ha,
      ← b.lieConj_smulRight_flip_eq_self_iff hsep hb]
    change a.toLinearEquiv.lieConj X.val = X.val ↔ _
    refine (h.toLinearEquiv.lieConj.injective.eq_iff).symm.trans ?_
    change h.toLinearEquiv.lieConj (a.toLinearEquiv.lieConj X.val) =
      h.toLinearEquiv.lieConj X.val ↔ _
    rw [hc X]
    have hX : h.toLinearEquiv.lieConj X.val = (B.flip (h x)).smulRight (h x) :=
      lieConj_smulRight_flip h x
    rw [hX]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key x).mp hx
  · obtain ⟨x, rfl⟩ := h.surjective y
    exact fun hx ↦ ⟨x, (key x).mpr hx, rfl⟩

/-- **The unbalanced unipotent pair criterion.** Suppose every Lie automorphism of the
symplectic Lie algebra is realized by an isometry. A Lie subalgebra of its square
surjecting onto both factors is the full product if it is stable under conjugation by
a pair of unipotent isometries with fixed spaces of different dimensions. -/
theorem IsAlt.eq_top_of_unipotent_pair [FiniteDimensional K V] [NeZero (2 : K)]
    (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hinner : ∀ f : skewAdjointLieSubalgebra B ≃ₗ⁅K⁆ skewAdjointLieSubalgebra B,
      ∃ h : B.IsometryEquiv B, ∀ X, (f X).val = h.toLinearEquiv.lieConj X.val)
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
  have hs := hB.isSimple_skewAdjointLieSubalgebra hnd
  obtain htop | ⟨f, hf⟩ := S.eq_top_or_exists_lieEquiv_graph
    hs.eq_bot_or_eq_top hs.eq_bot_or_eq_top p₁ p₂
  · exact htop
  obtain ⟨h, hh⟩ := hinner f
  exfalso
  apply hne
  refine (h.toLinearEquiv.ofSubmodules _ _
    (h.map_fixedSubmodule_of_lieConj hB hnd.2 ha hb ?_)).finrank_eq
  intro X
  have hp : (X, f X) ∈ S := by
    rw [hf]
    exact (LieHom.mem_graph_iff f.toLieHom _).mpr rfl
  obtain ⟨q, hq₁, hq₂⟩ := hstable ⟨(X, f X), hp⟩
  have hq : q.val.2 = f q.val.1 := (LieHom.mem_graph_iff f.toLieHom _).mp (hf ▸ q.property)
  change q.val.1.val = a.toLinearEquiv.lieConj X.val at hq₁
  change q.val.2.val = b.toLinearEquiv.lieConj (f X).val at hq₂
  rw [← hq₁, ← hh, ← hq, hq₂, hh]

/-- Two surjective Lie maps into the same Lie algebra are jointly surjective if a
symplectic realization of their image is stable under an unbalanced unipotent pair.
The source need not be finite-dimensional. -/
theorem IsAlt.surjective_prod_of_unipotent_pair [FiniteDimensional K V] [NeZero (2 : K)]
    {T U : Type*} [LieRing T] [LieAlgebra K T] [LieRing U] [LieAlgebra K U]
    (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hinner : ∀ f : skewAdjointLieSubalgebra B ≃ₗ⁅K⁆ skewAdjointLieSubalgebra B,
      ∃ h : B.IsometryEquiv B, ∀ X, (f X).val = h.toLinearEquiv.lieConj X.val)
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
    refine F.range_eq_top.mp (hB.eq_top_of_unipotent_pair hnd hinner F.range hp₁ hp₂
      ha hb hne ?_)
    rintro ⟨_, t, rfl⟩
    obtain ⟨s, hs⟩ := hstable t
    exact ⟨⟨F s, s, rfl⟩, hs⟩
  rintro ⟨x, y⟩
  obtain ⟨t, ht⟩ := hF (e x, e y)
  exact ⟨t, Prod.ext (e.injective (congrArg Prod.fst ht)) (e.injective (congrArg Prod.snd ht))⟩

end LinearMap.BilinForm
