/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.ChevalleySystem.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Product

/-!
# Chevalley systems of a product

Let `G k`, for `k` in a finite type, be affine groups over a ring `R`, each with a split maximal
torus and a system of root groups. The root groups of the product `∏ k, G k` are a Chevalley system
if and only if the root groups of every factor are one
(`TauCeti.SplitMaximalTorus.RootGroups.isChevalleySystem_pi_iff`). Indeed the Weyl element of a root
of the factor `k` lies in this factor, so it commutes with the root groups of the other factors,
whose roots are fixed by the reflection.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.isChevalleySystem_pi_iff`: the root groups of the product
  are a Chevalley system if and only if those of the factors are.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, §6 (Chevalley systems).
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2 (orthogonal sums).
-/

public section

open CategoryTheory WithConv

universe u

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {H : κ → CommHopfAlgCat.{u} R} [∀ k, Algebra.FiniteType R (H k)] {r : κ → ℕ} {n : ℕ}
  {T : ∀ k, SplitMaximalTorus R (H k) (r k)} {ι Y : κ → Type*} [∀ k, AddCommGroup (Y k)]
  {P : ∀ k, RootDatum (ι k) (ULift.{u} (Fin (r k)) →₀ ℤ) (Y k)}
  {ι' Y' : Type*} [AddCommGroup Y'] {Q : RootDatum ι' (ULift.{u} (Fin n) →₀ ℤ) Y'}
  (D : ∀ k, (T k).RootGroups (P k)) (e : (RootPairing.pi P).Equiv Q)

/-- **Chevalley systems of a product.** The root groups of `∏ k, G k` are a Chevalley system if and
only if the root groups of each factor `G k` are one. -/
@[simp]
theorem isChevalleySystem_pi_iff :
    (pi D e).IsChevalleySystem ↔ ∀ k, (D k).IsChevalleySystem := by
  -- The condition in terms of the components of its two sides.
  have hcomp {k l : κ} (i : ι k) (j j' : ι l) (A : Type u) [CommRing A] [Algebra R A] (a b : A) :
      (pi D e).weylElement (e.indexEquiv ⟨k, i⟩) (1 : Aˣ) *
            (pi D e).rootPoints (e.indexEquiv ⟨l, j⟩) (.ofAdd a) =
          (pi D e).rootPoints (e.indexEquiv ⟨l, j'⟩) (.ofAdd b) *
            (pi D e).weylElement (e.indexEquiv ⟨k, i⟩) 1 ↔
        (Pi.mulSingle k ((D k).weylElement i (1 : Aˣ)) : ∀ k, WithConv (H k →ₐ[R] A)) *
            Pi.mulSingle l ((D l).rootPoints j (.ofAdd a)) =
          Pi.mulSingle l ((D l).rootPoints j' (.ofAdd b)) *
            Pi.mulSingle k ((D k).weylElement i 1) := by
    rw [← (CommHopfAlgCat.iteratedTensorProductPointsMulEquiv.{u, u, u} R
      (CommAlgCat.of R A) H).injective.eq_iff, map_mul, map_mul]
    rw [iteratedTensorProductPointsMulEquiv_pi_weylElement,
      iteratedTensorProductPointsMulEquiv_pi_rootPoints,
      iteratedTensorProductPointsMulEquiv_pi_rootPoints]
  -- The condition for two roots of the same factor is the condition in that factor.
  have hmk (k : κ) (i j : ι k) (ε : ℤˣ) (A : Type u) [CommRing A] [Algebra R A] (a : A) :
      (pi D e).weylElement (e.indexEquiv ⟨k, i⟩) (1 : Aˣ) *
            (pi D e).rootPoints (e.indexEquiv ⟨k, j⟩) (.ofAdd a) =
          (pi D e).rootPoints (Q.reflectionPerm (e.indexEquiv ⟨k, i⟩) (e.indexEquiv ⟨k, j⟩))
            (.ofAdd (((ε : ℤ) : A) * a)) * (pi D e).weylElement (e.indexEquiv ⟨k, i⟩) 1 ↔
        (D k).weylElement i (1 : Aˣ) * (D k).rootPoints j (.ofAdd a) =
          (D k).rootPoints ((P k).reflectionPerm i j) (.ofAdd (((ε : ℤ) : A) * a)) *
            (D k).weylElement i 1 := by
    rw [← RootPairing.Hom.indexEquiv_reflectionPerm, RootPairing.reflectionPerm_pi_mk_mk,
      hcomp]
    simp only [← Pi.mulSingle_mul, (Pi.mulSingle_injective k).eq_iff]
  simp only [isChevalleySystem_iff]
  refine ⟨fun h k i j ↦ ?_, fun h ↦ e.indexEquiv.surjective.forall.mpr fun ⟨k, i⟩ ↦
    e.indexEquiv.surjective.forall.mpr fun ⟨l, j⟩ ↦ ?_⟩
  · obtain ⟨ε, hε⟩ := h (e.indexEquiv ⟨k, i⟩) (e.indexEquiv ⟨k, j⟩)
    exact ⟨ε, fun A _ _ a ↦ (hmk k i j ε A a).mp (hε A a)⟩
  obtain rfl | hkl := eq_or_ne k l
  · obtain ⟨ε, hε⟩ := h k i j
    exact ⟨ε, fun A _ _ a ↦ (hmk k i j ε A a).mpr (hε A a)⟩
  · -- Points of different factors commute.
    refine ⟨1, fun A _ _ a ↦ ?_⟩
    rw [← RootPairing.Hom.indexEquiv_reflectionPerm, RootPairing.reflectionPerm_pi_of_ne _ hkl.symm,
      hcomp]
    simpa only [Units.val_one, Int.cast_one, one_mul] using
      (Pi.mulSingle_commute hkl _ _).eq

end TauCeti.SplitMaximalTorus.RootGroups
