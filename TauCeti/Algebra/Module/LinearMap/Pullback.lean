/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# Fibre products of modules

For linear maps `f : M₁ →ₗ[R] M` and `g : M₂ →ₗ[R] M`, `LinearMap.pullback f g` is the fibre
product `M₁ ×_M M₂`: the submodule of pairs `(x, y)` of `M₁ × M₂` with `f x = g y`, that is, the
equal locus of the composites of `f` and `g` with the two coordinate projections. The definitions
parallel Mathlib's `RingHom.pullback` and `AlgHom.pullback`.

Fibre products of modules along surjections arise when patched modules are glued; for these the
annihilator of the fibre product is the intersection of the annihilators of the two factors.

## Main definitions

* `LinearMap.pullback f g`: the fibre product `M₁ ×_M M₂` as a submodule of `M₁ × M₂`.
* `LinearMap.pullbackFst f g`, `LinearMap.pullbackSnd f g`: its two projections.
* `LinearMap.pullbackLift f g a b h`: the linear map into the fibre product induced by linear maps
  `a : N →ₗ[R] M₁` and `b : N →ₗ[R] M₂` with `f ∘ₗ a = g ∘ₗ b`.

## Main results

* `LinearMap.pullback_eq_ker_sub`: the fibre product is the kernel of the difference map
  `M₁ × M₂ → M`.
* `LinearMap.pullback_comm_sq`: the two projections have equal composites to `M`.
* `LinearMap.pullback_hom_ext`, `LinearMap.eq_pullbackLift`: a linear map into the fibre product is
  determined by its two projections.
* `LinearMap.surjective_pullbackFst_of_surjective`,
  `LinearMap.surjective_pullbackSnd_of_surjective`: the projections are surjective along surjective
  maps.
* `LinearMap.surjective_pullbackLift_iff`: compatible surjections `a` and `b` induce a surjection
  to the fibre product exactly when the kernel of their common composite lies in `ker a + ker b`.
* `LinearMap.annihilator_pullback`: when `f` and `g` are surjective, the annihilator of `M₁ ×_M M₂`
  is the intersection of the annihilators of `M₁` and `M₂`.
-/

public section

namespace LinearMap

section Semiring

variable {R : Type*} [Semiring R] {M₁ M₂ M N : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
  [AddCommMonoid M] [AddCommMonoid N] [Module R M₁] [Module R M₂] [Module R M] [Module R N]
  (f : M₁ →ₗ[R] M) (g : M₂ →ₗ[R] M)

/-- The fibre product `M₁ ×_M M₂` of linear maps `f : M₁ →ₗ[R] M` and `g : M₂ →ₗ[R] M`: the
submodule of pairs `(x, y)` of `M₁ × M₂` with `f x = g y`. -/
abbrev pullback : Submodule R (M₁ × M₂) :=
  eqLocus (f ∘ₗ fst R M₁ M₂) (g ∘ₗ snd R M₁ M₂)

/-- The first projection from the fibre product `M₁ ×_M M₂` to `M₁`. -/
abbrev pullbackFst : f.pullback g →ₗ[R] M₁ :=
  fst R M₁ M₂ ∘ₗ (f.pullback g).subtype

/-- The second projection from the fibre product `M₁ ×_M M₂` to `M₂`. -/
abbrev pullbackSnd : f.pullback g →ₗ[R] M₂ :=
  snd R M₁ M₂ ∘ₗ (f.pullback g).subtype

variable {f g} in
/-- Membership in the fibre product `M₁ ×_M M₂` is equality of images in `M`. -/
theorem mem_pullback_iff {x : M₁ × M₂} : x ∈ f.pullback g ↔ f x.1 = g x.2 :=
  Iff.rfl

@[simp]
theorem pullbackFst_apply (x : f.pullback g) : f.pullbackFst g x = (x : M₁ × M₂).1 :=
  (rfl)

@[simp]
theorem pullbackSnd_apply (x : f.pullback g) : f.pullbackSnd g x = (x : M₁ × M₂).2 :=
  (rfl)

/-- The two components of an element of the fibre product agree in `M`. -/
theorem pullback_comm_sq_apply (x : f.pullback g) : f (x : M₁ × M₂).1 = g (x : M₁ × M₂).2 :=
  x.property

/-- The two projections from the fibre product have equal composites to `M`. -/
theorem pullback_comm_sq : f ∘ₗ f.pullbackFst g = g ∘ₗ f.pullbackSnd g :=
  ext (pullback_comm_sq_apply f g)

variable {f g} in
/-- Two elements of the fibre product `M₁ ×_M M₂` are equal when their projections agree. -/
@[ext]
theorem pullback_ext {x y : f.pullback g} (h₁ : f.pullbackFst g x = f.pullbackFst g y)
    (h₂ : f.pullbackSnd g x = f.pullbackSnd g y) : x = y :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The linear map into the fibre product `M₁ ×_M M₂` induced by linear maps `a : N →ₗ[R] M₁` and
`b : N →ₗ[R] M₂` that agree after composing with `f` and `g`. -/
def pullbackLift (a : N →ₗ[R] M₁) (b : N →ₗ[R] M₂) (h : f ∘ₗ a = g ∘ₗ b) :
    N →ₗ[R] f.pullback g :=
  codRestrict _ (a.prod b) fun x ↦ congr($h x)

variable {f g}

@[simp]
theorem coe_pullbackLift_apply (a : N →ₗ[R] M₁) (b : N →ₗ[R] M₂) (h : f ∘ₗ a = g ∘ₗ b) (x : N) :
    (f.pullbackLift g a b h x : M₁ × M₂) = (a x, b x) :=
  (rfl)

@[simp]
theorem pullbackFst_comp_pullbackLift (a : N →ₗ[R] M₁) (b : N →ₗ[R] M₂) (h : f ∘ₗ a = g ∘ₗ b) :
    f.pullbackFst g ∘ₗ f.pullbackLift g a b h = a :=
  (rfl)

@[simp]
theorem pullbackSnd_comp_pullbackLift (a : N →ₗ[R] M₁) (b : N →ₗ[R] M₂) (h : f ∘ₗ a = g ∘ₗ b) :
    f.pullbackSnd g ∘ₗ f.pullbackLift g a b h = b :=
  (rfl)

/-- Two linear maps into the fibre product `M₁ ×_M M₂` are equal when their composites with both
projections are equal. -/
theorem pullback_hom_ext {φ ψ : N →ₗ[R] f.pullback g}
    (h₁ : f.pullbackFst g ∘ₗ φ = f.pullbackFst g ∘ₗ ψ)
    (h₂ : f.pullbackSnd g ∘ₗ φ = f.pullbackSnd g ∘ₗ ψ) : φ = ψ :=
  ext fun x ↦ pullback_ext congr($h₁ x) congr($h₂ x)

/-- `LinearMap.pullbackLift` is the only linear map with the prescribed projections. -/
theorem eq_pullbackLift {a : N →ₗ[R] M₁} {b : N →ₗ[R] M₂} (h : f ∘ₗ a = g ∘ₗ b)
    {φ : N →ₗ[R] f.pullback g} (h₁ : f.pullbackFst g ∘ₗ φ = a)
    (h₂ : f.pullbackSnd g ∘ₗ φ = b) : φ = f.pullbackLift g a b h :=
  pullback_hom_ext (by rw [h₁, pullbackFst_comp_pullbackLift])
    (by rw [h₂, pullbackSnd_comp_pullbackLift])

/-- An element of `N` lies in the kernel of `LinearMap.pullbackLift` exactly when it lies in the
kernels of both maps. -/
@[simp]
theorem ker_pullbackLift (a : N →ₗ[R] M₁) (b : N →ₗ[R] M₂) (h : f ∘ₗ a = g ∘ₗ b) :
    ker (f.pullbackLift g a b h) = ker a ⊓ ker b := by
  rw [pullbackLift, ker_codRestrict, ker_prod]

/-- If `g` is surjective, then the first projection from the fibre product is surjective. -/
theorem surjective_pullbackFst_of_surjective (hg : Function.Surjective g) :
    Function.Surjective (f.pullbackFst g) := fun x ↦ by
  obtain ⟨y, hy⟩ := hg (f x)
  exact ⟨⟨(x, y), hy.symm⟩, rfl⟩

/-- If `f` is surjective, then the second projection from the fibre product is surjective. -/
theorem surjective_pullbackSnd_of_surjective (hf : Function.Surjective f) :
    Function.Surjective (f.pullbackSnd g) := fun y ↦ by
  obtain ⟨x, hx⟩ := hf (g y)
  exact ⟨⟨(x, y), hx⟩, rfl⟩

/-- The annihilator of a fibre product `M₁ ×_M M₂` of surjections is the intersection of the
annihilators of `M₁` and `M₂`. -/
theorem annihilator_pullback (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Module.annihilator R (f.pullback g) = Module.annihilator R M₁ ⊓ Module.annihilator R M₂ := by
  refine le_antisymm (le_inf ((f.pullbackFst g).annihilator_le_of_surjective
    (surjective_pullbackFst_of_surjective hg)) ((f.pullbackSnd g).annihilator_le_of_surjective
    (surjective_pullbackSnd_of_surjective hf))) ?_
  rw [← Module.annihilator_prod]
  exact (f.pullback g).subtype.annihilator_le_of_injective Subtype.val_injective

end Semiring

section AddCommGroup

variable {R : Type*} [Semiring R] {M₁ M₂ M : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
  [AddCommGroup M] [Module R M₁] [Module R M₂] [Module R M] (f : M₁ →ₗ[R] M) (g : M₂ →ₗ[R] M)

/-- The fibre product `M₁ ×_M M₂` is the kernel of the difference map `M₁ × M₂ → M`,
`(x, y) ↦ f x - g y`. -/
theorem pullback_eq_ker_sub : f.pullback g = ker (f ∘ₗ fst R M₁ M₂ - g ∘ₗ snd R M₁ M₂) :=
  SetLike.ext fun _ ↦ sub_eq_zero.symm

end AddCommGroup

section

variable {R : Type*} [Semiring R] {M₁ M₂ N P : Type*}
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid N] [AddCommGroup P]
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
    obtain ⟨y, hy⟩ := hs ⟨(a x, 0), (mem_pullback_iff).mpr hx'⟩
    have he := congrArg Subtype.val hy
    simp only [coe_pullbackLift_apply, Prod.mk.injEq] at he
    exact Submodule.mem_sup.mpr
      ⟨x - y, a.sub_mem_ker_iff_eq.mpr he.1.symm, y, mem_ker.mpr he.2, sub_add_cancel x y⟩
  · intro hker x
    obtain ⟨u, hu⟩ := ha x.val.1
    obtain ⟨v, hv⟩ := hb x.val.2
    have huv : (f.comp a) u = (f.comp a) v := by
      calc
        (f.comp a) u = f x.val.1 := congrArg f hu
        _ = g x.val.2 := pullback_comm_sq_apply f g x
        _ = (g.comp b) v := (congrArg g hv).symm
        _ = (f.comp a) v := (DFunLike.congr_fun h v).symm
    have hp : u - v ∈ (f.comp a).ker := (f.comp a).sub_mem_ker_iff_eq.mpr huv
    obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp (hker hp)
    have hst' : u = v + t + s := by
      calc
        u = u - v + v := (sub_add_cancel u v).symm
        _ = v + t + s := by rw [← hst]; abel
    refine ⟨v + t, pullback_ext ?_ ?_⟩
    · simp only [pullbackFst_apply, coe_pullbackLift_apply]
      simp only [← hu, hst', map_add, mem_ker.mp hs, add_zero]
    · simp [coe_pullbackLift_apply, mem_ker.mp ht, hv]

end

end LinearMap
