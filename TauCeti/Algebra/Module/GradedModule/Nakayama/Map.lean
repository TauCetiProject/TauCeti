/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.Algebra.Module.GradedModule.Nakayama.Basic
public import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.Algebra.Module.Submodule.Map

/-!
# Graded Nakayama for linear maps

A homogeneous map onto a bounded-below graded module is surjective if its image generates
modulo the positive-degree action. If its target is projective, and its kernel is contained
in the positive-degree action on a bounded-below source, it is also injective.

The bijectivity criterion applies to comparisons from scalar extensions of a homogeneous
fibre to a graded deformation: bijectivity on the fibre gives the image and kernel conditions,
and projectivity of the deformation allows the kernel to be detected by graded Nakayama.
No finite-generation or Noetherian hypothesis is needed when lower bounds are supplied.
The final criterion supplies these lower bounds for finite modules over a nonnegatively
graded ring.

Surjectivity uses only that the image generates; no splitting is needed. Injectivity uses a
retraction onto the kernel built from a section of the map, which need not be homogeneous.
These are the generation and kernel-retraction arguments of the graded-category criteria
`TauCeti.GradedModuleCat.surjective_positiveReduction_iff` (generation),
`TauCeti.GradedModuleCat.isIso_of_injective_positiveReduction` and
`TauCeti.GradedModuleCat.isIso_of_bijective_positiveReduction` (kernel retraction), stated here
for linear maps between internally graded modules; those criteria are now derived from the
present ones.

## References

* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Section 20
  (Theorem 20.2 and Lemma 20.3), for the projective Nakayama argument.
* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3.
-/

public section

namespace LinearMap.IsHomogeneous

open TauCeti DirectSum

section Monoid

variable {k A M N : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [AddCommMonoid M] [Module k M] [Module A M]
  [AddCommMonoid N] [Module k N] [Module A N] [IsScalarTower k A N]
  {𝒜 : ℤ → Submodule k A} {G : InternalGrading k M ℤ} {H : InternalGrading k N ℤ}
  [SetLike.GradedSMul 𝒜 H.piece] {f : M →ₗ[A] N} {r : ℤ}

/-- **Graded Nakayama for surjectivity.** A homogeneous map whose image generates modulo the
positive-degree action on a bounded-below target is surjective. -/
theorem surjective_of_range_sup_positive_smul_top_eq_top
    (hf : IsHomogeneous f G.piece H.piece r) (b : ℤ)
    (hbelow : ∀ p < b, H.piece p = ⊥)
    (hrange : (range f).restrictScalars k ⊔
      (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N) = ⊤) :
    Function.Surjective f := by
  apply range_eq_top.1
  exact InternalGrading.eq_top_of_piece_le_sup_positive_smul_top 𝒜 (range f)
    hf.isHomogeneous_range b hbelow (by simp [hrange])

end Monoid

variable {k A M N : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  {𝒜 : ℤ → Submodule k A} {G : InternalGrading k M ℤ} {H : InternalGrading k N ℤ}
  [SetLike.GradedSMul 𝒜 G.piece] [SetLike.GradedSMul 𝒜 H.piece]
  {f : M →ₗ[A] N} {r : ℤ}

omit [IsScalarTower k A N] [SetLike.GradedSMul 𝒜 H.piece] in
/-- **Graded Nakayama for a split surjection.** If a homogeneous split surjection has kernel
contained in the positive-degree action on its bounded-below source, it is injective.
The section need not be homogeneous. -/
theorem injective_of_rightInverse_of_ker_le_positive_smul_top
    (hf : IsHomogeneous f G.piece H.piece r) (b : ℤ)
    (hbelow : ∀ p < b, G.piece p = ⊥) (s : N →ₗ[A] M) (hs : f.comp s = .id)
    (hker : (ker f).restrictScalars k ≤
      (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M)) :
    Function.Injective f := by
  -- The section gives an A-linear retraction onto the kernel, even without a graded section.
  let e : M →ₗ[A] ker f := (LinearMap.id - s.comp f).codRestrict (ker f) fun x =>
    (ker_eq_range_of_comp_eq_id hs).ge (mem_range_self _ x)
  have he (x : ker f) : e x = x := by
    apply Subtype.ext
    simp [e, mem_ker.mp x.property]
  have hpositive :
      (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k (ker f)) = ⊤ := by
    refine top_unique fun x _ => ?_
    rw [← he x]
    exact Submodule.map_mem_smul_top _ e (hker x.property)
  let K := G.ker hf
  let : SetLike.GradedSMul 𝒜 K.piece :=
    ⟨fun {i j a x} ha hx => (G.mem_ker_piece hf).2
      (SetLike.GradedSMul.smul_mem ha ((G.mem_ker_piece hf).1 hx))⟩
  have hK : ∀ p < b, K.piece p = ⊥ := fun p hp => G.ker_piece_eq_bot hf (hbelow p hp)
  have : Subsingleton (ker f) :=
    InternalGrading.subsingleton_of_positive_smul_top_eq_top 𝒜 b hK hpositive
  exact (injective_iff_map_eq_zero f).2 fun x hx =>
    congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ker f) 0)

/-- **Graded Nakayama for bijectivity onto a projective module.** A homogeneous map between
bounded-below modules with projective target is bijective if its image generates modulo the
positive-degree action and its kernel lies in that action. These conditions hold in particular
when the induced map modulo the positive-degree action is bijective. -/
theorem bijective_of_range_sup_eq_top_of_ker_le_positive_smul_top [Module.Projective A N]
    (hf : IsHomogeneous f G.piece H.piece r) (bM bN : ℤ)
    (hM : ∀ p < bM, G.piece p = ⊥) (hN : ∀ p < bN, H.piece p = ⊥)
    (hrange : (range f).restrictScalars k ⊔
      (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N) = ⊤)
    (hker : (ker f).restrictScalars k ≤
      (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M)) :
    Function.Bijective f := by
  have hsurj := hf.surjective_of_range_sup_positive_smul_top_eq_top bN hN hrange
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hsurj
  exact ⟨hf.injective_of_rightInverse_of_ker_le_positive_smul_top bM hM s hs hker, hsurj⟩

variable [DirectSum.Decomposition 𝒜]

/-- The graded Nakayama bijectivity criterion for finite modules over a nonnegatively graded
ring. Finite generation over that ring supplies both lower bounds; the coefficient semiring may
be any commutative semiring. -/
theorem bijective_of_range_sup_eq_top_of_ker_le_positive_smul_top_of_moduleFinite
    [Module.Finite A M] [Module.Finite A N] [Module.Projective A N]
    (hf : IsHomogeneous f G.piece H.piece r) (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (hrange : (range f).restrictScalars k ⊔
      (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N) = ⊤)
    (hker : (ker f).restrictScalars k ≤
      (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M)) :
    Function.Bijective f := by
  obtain ⟨bM, hM⟩ := InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 h𝒜 (G := G)
  obtain ⟨bN, hN⟩ := InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 h𝒜 (G := H)
  exact hf.bijective_of_range_sup_eq_top_of_ker_le_positive_smul_top bM bN hM hN hrange hker

end LinearMap.IsHomogeneous
