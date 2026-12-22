/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.Data.Set.Prod

/-!
# Fibre products of modules

The fibre product of linear maps `f : M₁ →ₗ[R] N` and `g : M₂ →ₗ[R] N` is the submodule
of `M₁ × M₂` consisting of pairs with equal images. We describe its projections, universal
property and annihilator. For modules whose additive structures are groups, a pair of surjective
maps from a common source into the two factors with equal composites lifts surjectively to the
fibre product exactly when the kernel of the common composite is the sum of the kernels of the
two maps.

The projections follow the ring pullback API in Mathlib.RingTheory.LocalRing.Pullback,
and the universal property follows TauCeti.RingTheory.Pullback.
-/

public section

namespace LinearMap

variable {R : Type*} [Semiring R] {M₁ M₂ N P : Type*}
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M₁] [Module R M₂] [Module R N] [Module R P]
  (f : M₁ →ₗ[R] N) (g : M₂ →ₗ[R] N)

/-- The submodule of pairs having equal images under `f` and `g`. -/
def pullback : Submodule R (M₁ × M₂) :=
  (f.comp (fst R M₁ M₂)).eqLocus (g.comp (snd R M₁ M₂))

/-- The fibre product is the equal locus of the two composites with the projections. -/
theorem pullback_def :
    f.pullback g = (f.comp (fst R M₁ M₂)).eqLocus (g.comp (snd R M₁ M₂)) := (rfl)

@[simp]
theorem mem_pullback {x : M₁ × M₂} : x ∈ f.pullback g ↔ f x.1 = g x.2 :=
  (Iff.rfl)

/-- First projection from the fibre product. -/
def pullbackFst : f.pullback g →ₗ[R] M₁ := (fst R M₁ M₂).comp (f.pullback g).subtype

/-- Second projection from the fibre product. -/
def pullbackSnd : f.pullback g →ₗ[R] M₂ := (snd R M₁ M₂).comp (f.pullback g).subtype

@[simp]
theorem pullbackFst_apply (x : f.pullback g) : f.pullbackFst g x = x.val.1 := (rfl)

@[simp]
theorem pullbackSnd_apply (x : f.pullback g) : f.pullbackSnd g x = x.val.2 := (rfl)

/-- The fibre product square commutes. -/
theorem pullback_comm_sq : f.comp (f.pullbackFst g) = g.comp (f.pullbackSnd g) :=
  ext fun x ↦ (mem_pullback f g).mp x.property

/-- The map to a fibre product induced by two maps with equal composites. -/
def pullbackLift (a : P →ₗ[R] M₁) (b : P →ₗ[R] M₂) (h : f.comp a = g.comp b) :
    P →ₗ[R] f.pullback g :=
  (a.prod b).codRestrict _ fun x ↦ (mem_pullback f g).mpr (DFunLike.congr_fun h x)

@[simp]
theorem coe_pullbackLift_apply (a : P →ₗ[R] M₁) (b : P →ₗ[R] M₂) (h : f.comp a = g.comp b)
    (x : P) : (f.pullbackLift g a b h x).val = (a x, b x) := (rfl)

@[simp]
theorem pullbackFst_comp_pullbackLift (a : P →ₗ[R] M₁) (b : P →ₗ[R] M₂)
    (h : f.comp a = g.comp b) : (f.pullbackFst g).comp (f.pullbackLift g a b h) = a :=
  ext fun _ ↦ rfl

@[simp]
theorem pullbackSnd_comp_pullbackLift (a : P →ₗ[R] M₁) (b : P →ₗ[R] M₂)
    (h : f.comp a = g.comp b) : (f.pullbackSnd g).comp (f.pullbackLift g a b h) = b :=
  ext fun _ ↦ rfl

/-- A map into the fibre product is determined by its two projections. -/
theorem pullback_hom_ext {u v : P →ₗ[R] f.pullback g}
    (h₁ : (f.pullbackFst g).comp u = (f.pullbackFst g).comp v)
    (h₂ : (f.pullbackSnd g).comp u = (f.pullbackSnd g).comp v) : u = v :=
  ext fun x ↦ Subtype.ext (Prod.ext (DFunLike.congr_fun h₁ x) (DFunLike.congr_fun h₂ x))

/-- The first projection is surjective if the second leg of the cospan is. -/
theorem surjective_pullbackFst (hg : Function.Surjective g) :
    Function.Surjective (f.pullbackFst g) :=
  (Function.Pullback.fst_surjective_iff (f := ⇑f) (g := ⇑g)).mpr
    (Set.subset_range_of_surjective hg _)

/-- The second projection is surjective if the first leg of the cospan is. -/
theorem surjective_pullbackSnd (hf : Function.Surjective f) :
    Function.Surjective (f.pullbackSnd g) := by
  intro y
  obtain ⟨x, hx⟩ := hf (g y)
  exact ⟨⟨(x, y), (mem_pullback f g).mpr hx⟩, rfl⟩

@[simp]
theorem ker_pullbackLift (a : P →ₗ[R] M₁) (b : P →ₗ[R] M₂) (h : f.comp a = g.comp b) :
    (f.pullbackLift g a b h).ker = a.ker ⊓ b.ker := by
  rw [pullbackLift, ker_codRestrict, ker_prod]

/-- For surjective legs, the annihilator of the fibre product is the intersection of the
annihilators of its factors. -/
theorem annihilator_pullback (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Module.annihilator R (f.pullback g) = Module.annihilator R M₁ ⊓ Module.annihilator R M₂ := by
  refine le_antisymm (le_inf ((f.pullbackFst g).annihilator_le_of_surjective
    (f.surjective_pullbackFst g hg)) ((f.pullbackSnd g).annihilator_le_of_surjective
    (f.surjective_pullbackSnd g hf))) ?_
  rw [← Module.annihilator_prod]
  exact (f.pullback g).subtype.annihilator_le_of_injective Subtype.val_injective

end LinearMap

namespace LinearMap

section

variable {R : Type*} [Semiring R] {M₁ M₂ N : Type*}
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommGroup N]
  [Module R M₁] [Module R M₂] [Module R N]
  {f : M₁ →ₗ[R] N} {g : M₂ →ₗ[R] N}

/-- The fibre product is the kernel of the difference of the two composites. -/
theorem pullback_eq_ker_sub : f.pullback g = (f.comp (fst R M₁ M₂) - g.comp (snd R M₁ M₂)).ker := by
  ext x
  simp [mem_pullback, sub_eq_zero]

end

variable {R : Type*} [Semiring R] {M₁ M₂ N P : Type*}
  [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N] [AddCommGroup P]
  [Module R M₁] [Module R M₂] [Module R N] [Module R P]
  {f : M₁ →ₗ[R] N} {g : M₂ →ₗ[R] N}

/-- Surjective maps `a` and `b` with equal composites induce a surjection to the fibre product
if and only if every element in the kernel of the common composite lies in `ker a + ker b`. -/
theorem surjective_pullbackLift_iff {a : P →ₗ[R] M₁} {b : P →ₗ[R] M₂}
    (h : f.comp a = g.comp b) (ha : Function.Surjective a) (hb : Function.Surjective b) :
    Function.Surjective (f.pullbackLift g a b h) ↔ (f.comp a).ker ≤ a.ker ⊔ b.ker := by
  constructor
  · intro hs x hx
    have hx' : f (a x) = g 0 := by simpa [mem_ker] using hx
    obtain ⟨y, hy⟩ := hs ⟨(a x, 0), (mem_pullback f g).mpr hx'⟩
    have he := congrArg Subtype.val hy
    simp only [coe_pullbackLift_apply, Prod.mk.injEq] at he
    exact Submodule.mem_sup.mpr ⟨x - y, by simp [mem_ker, he.1], y, mem_ker.mpr he.2,
      sub_add_cancel x y⟩
  · intro hker x
    obtain ⟨u, hu⟩ := ha x.val.1
    obtain ⟨v, hv⟩ := hb x.val.2
    have hp : u - v ∈ (f.comp a).ker := by
      rw [mem_ker, map_sub, sub_eq_zero, comp_apply, hu]
      rw [DFunLike.congr_fun h v, comp_apply, hv]
      exact (mem_pullback f g).mp x.property
    obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp (hker hp)
    refine ⟨u - s, Subtype.ext (Prod.ext ?_ ?_)⟩
    · simp [coe_pullbackLift_apply, map_sub, mem_ker.mp hs, hu]
    · have hvt : u - s = v + t := by
        calc
          u - s = (u - v) - s + v := by abel
          _ = v + t := by rw [← hst]; abel
      simp [coe_pullbackLift_apply, hvt, mem_ker.mp ht, hv]

end LinearMap
