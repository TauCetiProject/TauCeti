/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.InductiveLimit.Basic
public import TauCeti.Algebra.Algebra.Unitization
public import Mathlib.Analysis.CStarAlgebra.Unitization

/-!
# The unitization of a C⋆-inductive limit

Let `f i j : A i → A j` be a directed system of C⋆-algebras, not assumed unital, with connecting
maps that need not be injective. The unitizations `(A i)⁺` form a directed system
(`Unitization.directedSystem_starMap`), and its C⋆-inductive limit is the unitization of the
limit of the `A i`.

The statement is for a C⋆-algebra `B` with compatible star homomorphisms `g i : A i → B` whose
ranges have dense union and which kill only elements that die in the limit, that is, for `B`
isomorphic to the limit: the unitized maps `(g i)⁺` induce a bijection from the limit of the
`(A i)⁺` onto `B⁺` (`TauCeti.CStarInductiveLimit.lift_starMap_bijective`), that is, a star
isomorphism `TauCeti.CStarInductiveLimit.unitizationEquiv`.
-/

public section

noncomputable section

namespace TauCeti

namespace CStarInductiveLimit

open NonUnitalStarAlgHom (ofClass)

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {A : ι → Type*}
  [∀ i, NonUnitalCStarAlgebra (A i)] {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {f : ∀ _ _ h, T h}
  [∀ i j (h : i ≤ j), FunLike (T h) (A i) (A j)]
  [∀ i j (h : i ≤ j), NonUnitalAlgHomClass (T h) ℂ (A i) (A j)]
  [∀ i j (h : i ≤ j), StarHomClass (T h) (A i) (A j)] [DirectedSystem A (f · · ·)] {B : Type*}
  [NonUnitalCStarAlgebra B] {g : ∀ i, A i →⋆ₙₐ[ℂ] B}

variable (hg : ∀ i j h a, g j (f i j h a) = g i a) (hg₀ : ∀ i a, g i a = 0 → of A f i a = 0)
  (hd : Dense (⋃ i, Set.range (g i)))

include hg hg₀ hd in
/-- The unitized maps `(g i)⁺ : (A i)⁺ → B⁺` induce a bijection from the limit of the unitizations
of the stages onto the unitization of `B`. -/
theorem lift_starMap_bijective :
    Function.Bijective (lift (A := fun i ↦ Unitization ℂ (A i))
      (f := fun i j h ↦ (Unitization.starMap (ofClass (f i j h))).toNonUnitalStarAlgHom)
      (fun i ↦ (Unitization.starMap (g i)).toNonUnitalStarAlgHom)
      fun i j h a ↦ by ext <;> simp [hg]) := by
  refine ⟨(lift_injective_iff _ _).2 fun i a ha ↦ ?_, Set.range_eq_univ.1 ?_⟩
  · -- an element of the kernel has scalar part zero and dies in the limit
    obtain ⟨hr, hx⟩ : a.fst = 0 ∧ g i a.snd = 0 :=
      ⟨by simpa using congrArg (fun u : Unitization ℂ B ↦ u.fst) ha,
        by simpa using congrArg (fun u : Unitization ℂ B ↦ u.snd) ha⟩
    refine of_eq_zero_iff.2 fun ε hε ↦ ?_
    obtain ⟨j, h, hj⟩ := of_eq_zero_iff.1 (hg₀ i _ hx) ε hε
    refine ⟨j, h, ?_⟩
    have : Unitization.starMap (ofClass (f i j h)) a = (f i j h a.snd : A j) := by ext <;> simp [hr]
    exact (congrArg norm this).trans_lt (by rwa [Unitization.norm_inr])
  · -- the unitized maps have dense union of ranges, since the `g i` do
    rw [range_lift]
    refine dense_iff_closure_eq.1 fun x ↦ ?_
    have hc : Continuous fun b : B ↦ (algebraMap ℂ (Unitization ℂ B) x.fst + b) :=
      continuous_const.add Unitization.continuous_inr
    have hx : algebraMap ℂ (Unitization ℂ B) x.fst + x.snd = x := by ext <;> simp
    rw [← hx]
    refine map_mem_closure
      (f := fun b : B ↦ (algebraMap ℂ (Unitization ℂ B) x.fst + b)) hc (hd x.snd) fun b hb ↦ ?_
    obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.1 hb
    refine Set.mem_iUnion.2 ⟨i, algebraMap ℂ _ x.fst + a, ?_⟩
    ext <;> simp

/-- The unitization of `B` is the limit of the unitizations of the stages: the star isomorphism
induced by the unitized maps `(g i)⁺ : (A i)⁺ → B⁺`. -/
def unitizationEquiv :
    CStarInductiveLimit (fun i ↦ Unitization ℂ (A i))
        (fun i j h ↦ (Unitization.starMap (ofClass (f i j h))).toNonUnitalStarAlgHom) ≃⋆ₐ[ℂ]
      Unitization ℂ B :=
  .ofBijective _ (lift_starMap_bijective hg hg₀ hd)

/-- The isomorphism `lim (A i)⁺ ≃ B⁺` restricts to `(g i)⁺` on each stage. -/
@[simp]
theorem unitizationEquiv_of (i : ι) (a : Unitization ℂ (A i)) :
    unitizationEquiv hg hg₀ hd (of _ _ i a) = Unitization.starMap (g i) a := by
  rw [unitizationEquiv]
  exact (StarAlgEquiv.ofBijective_apply _ _).trans
    (lift_of (fun i ↦ (Unitization.starMap (g i)).toNonUnitalStarAlgHom) _ i a)

end CStarInductiveLimit

end TauCeti
