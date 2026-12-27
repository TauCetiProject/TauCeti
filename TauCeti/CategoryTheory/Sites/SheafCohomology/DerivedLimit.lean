/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import TauCeti.CategoryTheory.Preadditive.Tower.Lim

/-!
# Local injectivity for derived limits

We prove the local step of Stacks Project, Lemma 21.23.6 (Tag 0D6L). The presheaves of
degree `m` cohomology on objects map to the corresponding cohomology sheaves. We take
the exact part of the Milnor sequence on each object as input. On a cofinal system of
covers, vanishing of the first derived limit in degree `m - 1` and injectivity of the
transitions to level `N` in degree `m` suffice for injectivity on sections over `V`.
-/

public section

namespace TauCeti.CategoryTheory

open _root_.CategoryTheory Limits Opposite Presheaf

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Type w} [Ring R]

/-- The local representatives of a class in the kernel can be chosen to have zero image
in the level `N` presheaf. The first refinement supplies representatives and the second
kills their images. -/
private lemma representatives (V : C) {A B H G : Cᵒᵖ ⥤ ModuleCat.{w} R}
    (a : A ⟶ H) (b : B ⟶ G) (p : A ⟶ B) (q : H ⟶ G)
    [IsLocallySurjective J a] [IsLocallyInjective J b] (hsq : a ≫ q = p ≫ b)
    (x : H.obj (op V)) (hx : q.app _ x = 0) :
    ∃ S : Sieve V, S ∈ J V ∧ ∀ ⦃Y : C⦄ (f : Y ⟶ V), S f →
      ∃ y : A.obj (op Y), a.app _ y = H.map f.op x ∧ p.app _ y = 0 := by
  let S : Sieve V := {
    arrows := fun Y f ↦ ∃ y : A.obj (op Y), a.app _ y = H.map f.op x ∧ p.app _ y = 0
    downward_closed := by
      rintro Y Z f ⟨y, hy, hp⟩ g
      refine ⟨A.map g.op y, ?_, ?_⟩
      · rw [NatTrans.naturality_apply, hy, op_comp, H.map_comp, ConcreteCategory.comp_apply]
      · rw [NatTrans.naturality_apply, hp, map_zero] }
  refine ⟨S, J.transitive (imageSieve_mem J a x) S ?_, fun _ _ hf ↦ hf⟩
  rintro Y f ⟨y, hy⟩
  have hb : b.app _ (p.app _ y) = b.app _ 0 := by
    rw [map_zero, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← hsq]
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hy, NatTrans.naturality_apply, hx, map_zero]
  apply J.superset_covering _ (equalizerSieve_mem J b _ _ hb)
  intro Z g hg
  refine ⟨A.map g.op y, ?_, ?_⟩
  · rw [NatTrans.naturality_apply, hy, op_comp, H.map_comp, ConcreteCategory.comp_apply]
  · rw [NatTrans.naturality_apply]
    exact hg.trans (map_zero _)

/-- Local injectivity for a derived limit, given its cohomology presheaves and the exact
Milnor sequence. Here `P Y` and `F Y` are the towers of cohomology on `Y` in degrees
`m - 1` and `m`. The middle term of `s Y` is the cohomology of the derived limit on
`Y`. Its map to the limit of `F Y` induces `p` at index `N`. The maps `a` and `b`
send cohomology classes to sections of the cohomology sheaves. -/
theorem rlimCohomologyInjective (V : C) (N : ℕ) {A B H G : Cᵒᵖ ⥤ ModuleCat.{w} R}
    (a : A ⟶ H) (b : B ⟶ G) (p : A ⟶ B) (q : H ⟶ G)
    [IsLocallySurjective J a] [IsLocallyInjective J b] (hsq : a ≫ q = p ≫ b)
    (hsep : IsSeparated J H)
    (P F : C → ℕᵒᵖ ⥤ ModuleCat.{w} R)
    (s : ∀ Y, (P Y).towerLimOne ⟶ A.obj (op Y))
    (t : ∀ Y, A.obj (op Y) ⟶ (F Y).towerLim)
    (hz : ∀ Y, s Y ≫ t Y = 0)
    (hex : ∀ Y, (ShortComplex.mk (s Y) (t Y) (hz Y)).Exact)
    (e : ∀ Y, B.obj (op Y) ⟶ (F Y).obj (op N))
    (hp : ∀ Y, p.app (op Y) ≫ e Y = t Y ≫ (F Y).towerLimCone.π.app (op N))
    (hcov : ∀ S : Sieve V, S ∈ J V → ∃ T : Sieve V, T ∈ J V ∧ T ≤ S ∧
      ∀ ⦃Y : C⦄ (f : Y ⟶ V), T f → IsZero (P Y).towerLimOne ∧
        ∀ (n : ℕ) (hn : N ≤ n), Mono ((F Y).map (homOfLE hn).op)) :
    Function.Injective (q.app (op V)) := by
  intro x₁ x₂ heq
  let x := x₁ - x₂
  have hx : q.app (op V) x = 0 := by rw [map_sub, heq, sub_self]
  apply sub_eq_zero.mp
  obtain ⟨S, hS, hrep⟩ := representatives (J := J) V a b p q hsq x hx
  obtain ⟨T, hT, hle, hgood⟩ := hcov S hS
  refine hsep V T hT x 0 ?_
  intro Y f hf
  obtain ⟨y, hy, hpy⟩ := hrep f (hle _ hf)
  obtain ⟨hlim, hinj⟩ := hgood f hf
  have hm : Mono (t Y) := (hex Y).mono_g (hlim.eq_of_src _ _)
  have he : (F Y).towerLimCone.π.app (op N) (t Y y) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← hp, ConcreteCategory.comp_apply, hpy, map_zero]
  have hπ : Mono ((F Y).towerLimCone.π.app (op N)) := by
    constructor
    intro X g k hg
    apply (F Y).isLimitTowerLimCone.hom_ext
    intro i
    obtain ⟨n, rfl⟩ := Opposite.op_surjective i
    rcases le_total N n with h | h
    · have := hinj n h
      apply (cancel_mono ((F Y).map (homOfLE h).op)).mp
      simpa only [Category.assoc, (F Y).towerLimCone.w] using hg
    · rw [← (F Y).towerLimCone.w (homOfLE h).op, ← Category.assoc, ← Category.assoc, hg]
  have hzero : t Y y = 0 :=
    (ModuleCat.mono_iff_injective _).1 hπ (he.trans (map_zero _).symm)
  rw [← hy, (ModuleCat.mono_iff_injective _).1 hm (hzero.trans (map_zero _).symm),
    map_zero, map_zero]

end TauCeti.CategoryTheory

