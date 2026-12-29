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
homomorphism from `E` that is `f` on `N` and the identity on `Q`.

An example is the kernel `N` of `E → Q` for an extension `E` of a finite group `G` by an abelian
group and a quotient `Q` of `G`, with the transfer as `f`.

## Main definitions

* `GroupExtension.Section.mapFactorSet`: the factor set of `Q` with values in `A`.
* `GroupExtension.Section.toMapFactorSetHom`: the homomorphism from `E` to the extension defined by
  this factor set.

## Main results

* `GroupExtension.Section.toMapFactorSetHom_inl`,
  `GroupExtension.Section.right_toMapFactorSetHom`: it is `f` on `N` and the identity on `Q`.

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

/-- **An extension maps to its push-out along an equivariant homomorphism `f : N →* A`**: the
homomorphism from `E` to the extension of `Q` by `A` with factor set `s.mapFactorSet hs f hf` that
is `f` on the kernels and takes the section `s` to the canonical section. -/
noncomputable def Section.toMapFactorSetHom (s : S.Section) (hs : s 1 = 1) (f : N →* A)
    (hf : ∀ e n, f (S.conjAct e n) = S.rightHom e • f n) :
    E →* (s.mapFactorSet hs f hf).Extension :=
  s.lift hs ((FactorSet.inl _).comp f) (s.mapFactorSet hs f hf).canonicalSection
    (s.mapFactorSet hs f hf).canonicalSection_one
    (fun q d ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FactorSet.mul_inl, hf, s.rightHom_section,
        FactorSet.canonicalSection_apply])
    fun q r ↦ by
      rw [FactorSet.canonicalSection_mul, MonoidHom.comp_apply, s.mapFactorSet_apply]

section toMapFactorSetHom

variable (s : S.Section) (hs : s 1 = 1) (f : N →* A)
  (hf : ∀ e n, f (S.conjAct e n) = S.rightHom e • f n)

/-- On the kernels, `s.toMapFactorSetHom hs f hf` is `f`. -/
@[simp]
theorem Section.toMapFactorSetHom_inl (n : N) :
    s.toMapFactorSetHom hs f hf (S.inl n) = FactorSet.inl _ (f n) :=
  s.lift_inl hs _ _ _ _ _ n

/-- The homomorphism `s.toMapFactorSetHom hs f hf` takes `s` to the canonical section. -/
@[simp]
theorem Section.toMapFactorSetHom_section (q : Q) :
    s.toMapFactorSetHom hs f hf (s q) = (s.mapFactorSet hs f hf).canonicalSection q :=
  s.lift_section hs _ _ _ _ _ q

/-- The homomorphism `s.toMapFactorSetHom hs f hf` is the identity on `Q`. -/
@[simp]
theorem Section.right_toMapFactorSetHom (e : E) :
    (s.toMapFactorSetHom hs f hf e).right = S.rightHom e :=
  (FactorSet.rightHom_apply _ _).symm.trans <| DFunLike.congr_fun
    (f := (FactorSet.rightHom _).comp (s.toMapFactorSetHom hs f hf))
    (s.hom_ext (fun d ↦ by simp) fun q ↦ by simp) e

end toMapFactorSetHom

end GroupExtension
