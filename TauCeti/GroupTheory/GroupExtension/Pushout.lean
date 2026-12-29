/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
import TauCeti.GroupTheory.GroupExtension.Lift

/-!
# Pushing an extension with nonabelian kernel out to an abelian group

Let `1 → N → E → Q → 1` be a group extension, where `N` need not be abelian, and let `f : N →* A` be
a homomorphism to a `Q`-module `A` that is equivariant for the conjugation action of `E` on `N`. The
factor set of a normalized section, which takes values in `N`, becomes after composition with `f` a
factor set of `Q` with values in `A`. The extension of `Q` by `A` that it defines receives a
homomorphism from `E` that is `f` on `N` and the identity on `Q`. It is the pushout of the extension
along `f`.

An example is the kernel `N` of `E → Q` for an extension `E` of a finite group `G` by an abelian
group and a quotient `Q` of `G`, with the transfer as `f`.

## Main definitions

* `GroupExtension.Section.mapFactorSet`: the factor set of `Q` with values in `A`.

## Main results

* `GroupExtension.Section.exists_hom_mapFactorSet`: the homomorphism from `E` to the extension
  defined by this factor set.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter IV, Section 3.
-/

public section

open TauCeti TauCeti.GroupExtension

namespace GroupExtension

variable {N E Q A : Type*} [Group N] [Group E] [Group Q] [CommGroup A] [MulDistribMulAction Q A]
  {S : GroupExtension N E Q}

/-- The factor set of `Q` with values in `A` obtained from the noncommutative factor set of a
normalized section by an equivariant homomorphism `f : N →* A`. -/
noncomputable def Section.mapFactorSet (s : S.Section) (hs : s 1 = 1) (f : N →* A)
    (hf : ∀ e n, f (S.conjAct e n) = S.rightHom e • f n) : FactorSet Q A where
  toFun p := f (factorSetFun s p)
  isMulCocycle₂' g h j := by
    rw [mul_comm, ← map_mul, s.factorSetFun_mul, map_mul, hf, s.rightHom_section]
  map_one_one' := by rw [s.factorSetFun_one_left hs, map_one]

@[simp]
theorem Section.mapFactorSet_apply (s : S.Section) (hs : s 1 = 1) (f : N →* A)
    (hf : ∀ e n, f (S.conjAct e n) = S.rightHom e • f n) (p : Q × Q) :
    s.mapFactorSet hs f hf p = f (factorSetFun s p) := (rfl)

/-- **The pushout of an extension along an equivariant homomorphism `f : N →* A`**: there is a
homomorphism from `E` to the extension of `Q` by `A` with factor set `s.mapFactorSet hs f hf` that
is `f` on the kernels and the identity on `Q`. -/
theorem Section.exists_hom_mapFactorSet (s : S.Section) (hs : s 1 = 1) (f : N →* A)
    (hf : ∀ e n, f (S.conjAct e n) = S.rightHom e • f n) :
    ∃ φ : E →* (s.mapFactorSet hs f hf).Extension,
      φ.comp S.inl = (FactorSet.inl _).comp f ∧ (FactorSet.rightHom _).comp φ = S.rightHom := by
  set α := s.mapFactorSet hs f hf
  refine ⟨s.lift hs ((FactorSet.inl α).comp f) α.canonicalSection α.canonicalSection_one ?_ ?_,
    ?_, ?_⟩
  · intro q d
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, α.mul_inl, hf, s.rightHom_section,
      α.canonicalSection_apply]
  · intro q r
    rw [α.canonicalSection_mul, MonoidHom.comp_apply, s.mapFactorSet_apply]
  · ext d
    · simp
    · simp
  · refine s.hom_ext (fun d ↦ ?_) fun q ↦ ?_
    · simp
    · simp

end GroupExtension
