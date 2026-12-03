/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Ranges of linear maps

In a commuting square `g ∘ e₁ = e₂ ∘ f` with linear horizontal sides and semilinear vertical sides,
if `e₁` is surjective then `e₂` carries the range of `f` onto the range of `g`
(`LinearMap.map_range_eq_range_of_comp_eq`). For a square of linear maps in which `e₁` is
surjective and `e₂` is an isomorphism, the ranges have the same dimension
(`LinearMap.finrank_range_eq_of_comp_eq`); in particular an endomorphism conjugate to `f ∘ g ∘ h`,
with `f` injective and `h` surjective, has image of the dimension of that of `g`
(`LinearMap.finrank_range_eq_of_conj`). Without surjectivity, the right side still sends the
range of the upper side into the range of the lower side
(`LinearMap.range_le_comap_range_of_comp_eq`), so it induces a map of cokernels.
A semilinear map whose range contains a spanning family of the target is surjective
(`LinearMap.surjective_of_span_range_eq_top`). The equivalence
`Submodule.rangeEqEquivSurjective` uses `LinearMap.codRestrict` to identify maps with a
prescribed range with surjections onto that submodule.

A linear map is bijective exactly when its kernel and its cokernel are trivial
(`LinearMap.bijective_iff_subsingleton_ker_and_subsingleton_quotient_range`), so bijectivity is
invariant under isomorphisms of kernels and cokernels (`LinearMap.bijective_iff_of_kerCokerEquiv`).
-/

public section

namespace LinearMap

/-- If `ker f` and `range f` are complementary, then `f` restricts to a bijection on its range. -/
theorem rangeRestrict_comp_subtype_bijective_of_isCompl {R M : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] (f : M →ₗ[R] M) (hf : IsCompl (ker f) (range f)) :
    Function.Bijective (f.rangeRestrict.comp (range f).subtype) := by
  have hval (x : M) : (f.rangeRestrict x : M) = f x :=
    LinearMap.congr_fun f.subtype_comp_rangeRestrict x
  constructor
  · intro x y hxy
    have he : f (x : M) = f (y : M) := by
      simpa only [comp_apply, Submodule.coe_subtype, hval] using congrArg Subtype.val hxy
    have hk : (x : M) - y ∈ ker f := mem_ker.mpr (by rw [map_sub, he, sub_self])
    have hr : (x : M) - y ∈ range f := by
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro (mem_range.mp x.property) (mem_range.mp y.property)
      exact mem_range.mpr ⟨a - b, by rw [map_sub, ha, hb]⟩
    exact Subtype.val_injective (sub_eq_zero.mp (hf.disjoint.le_bot ⟨hk, hr⟩))
  · intro y
    obtain ⟨x, rfl⟩ := f.surjective_rangeRestrict y
    obtain ⟨u, v, hu, hv, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hf.codisjoint x
    have he : f (u + v) = f v := by rw [map_add, mem_ker.mp hu, zero_add]
    refine ⟨⟨v, hv⟩, Subtype.val_injective ?_⟩
    simpa only [comp_apply, Submodule.coe_subtype, hval] using he.symm

/-- Surjectivity of `q.comp i` makes the kernel and range of `i.comp q` codisjoint. -/
theorem codisjoint_ker_range_comp_of_surjective {R M N : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]
    (i : N →ₗ[R] M) (q : M →ₗ[R] N) (h : Function.Surjective (q.comp i)) :
    Codisjoint (ker (i.comp q)) (range (i.comp q)) := by
  rw [Submodule.codisjoint_iff_exists_add_eq]
  intro x
  obtain ⟨y, hy⟩ := h (q x)
  obtain ⟨z, hz⟩ := h y
  refine ⟨x - i y, i y, mem_ker.mpr ?_, ⟨i z, ?_⟩, sub_add_cancel _ _⟩
  · have hxy : (i.comp q) (i y) = (i.comp q) x := congrArg i hy
    rw [map_sub, hxy, sub_self]
  · rw [comp_apply, ← comp_apply q, hz]

/-- Bijectivity of `q.comp i` makes the kernel and range of `i.comp q` complementary. -/
theorem isCompl_ker_range_comp_of_bijective {R M N : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]
    (i : N →ₗ[R] M) (q : M →ₗ[R] N) (h : Function.Bijective (q.comp i)) :
    IsCompl (ker (i.comp q)) (range (i.comp q)) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, i.codisjoint_ker_range_comp_of_surjective q h.surjective⟩
  rintro x hx ⟨y, rfl⟩
  have hinj : Function.Injective (q ∘ i) := by simpa only [coe_comp] using h.injective
  have hz : (q.comp i) (q y) = (q.comp i) 0 :=
    hinj.of_comp (by simpa only [comp_apply, map_zero] using mem_ker.mp hx)
  rw [comp_apply, h.injective hz, map_zero]

/-- In a commuting square `g ∘ e₁ = e₂ ∘ f` with semilinear horizontal sides and linear vertical
sides, if `e₁` is surjective then `e₂` carries the range of `f` onto that of `g`. -/
theorem map_range_eq_range_of_comp_eq
    {R S M N M' N' : Type*} [Semiring R] [Semiring S] {σ : R →+* S} [RingHomSurjective σ]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid M'] [Module S M'] [AddCommMonoid N'] [Module S N']
    (f : M →ₗ[R] N) {g : M' →ₗ[S] N'} {e₁ : M →ₛₗ[σ] M'} {e₂ : N →ₛₗ[σ] N'}
    (he₁ : Function.Surjective e₁) (h : g ∘ₛₗ e₁ = e₂ ∘ₛₗ f) :
    (range f).map e₂ = range g := by
  rw [← range_comp, ← h, range_comp_of_range_eq_top _ (range_eq_top.2 he₁)]

/-- In a commuting square `g ∘ e₁ = e₂ ∘ f` of linear maps with `e₁` surjective and `e₂` an
isomorphism, the ranges of `f` and `g` have the same dimension. -/
theorem finrank_range_eq_of_comp_eq
    {R M N M' N' : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (f : M →ₗ[R] N) {g : M' →ₗ[R] N'} {e₁ : M →ₗ[R] M'} (e₂ : N ≃ₗ[R] N')
    (he₁ : Function.Surjective e₁) (h : g ∘ₗ e₁ = e₂.toLinearMap ∘ₗ f) :
    Module.finrank R (range g) = Module.finrank R (range f) := by
  rw [← map_range_eq_range_of_comp_eq f he₁ h, LinearEquiv.finrank_map_eq]

/-- The image of an endomorphism `d` has the dimension of the image of `g` when `d` is conjugate,
by a linear equivalence `e`, to `f ∘ g ∘ h` with `f` injective and `h` surjective. -/
theorem finrank_range_eq_of_conj
    {R M N P Q : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (e : M ≃ₗ[R] N) (d : M →ₗ[R] M) {f : Q →ₗ[R] N} (g : P →ₗ[R] Q) {h : N →ₗ[R] P}
    (hf : Function.Injective f) (hh : Function.Surjective h)
    (hconj : (e : M →ₗ[R] N) ∘ₗ d ∘ₗ (e.symm : N →ₗ[R] M) = f ∘ₗ g ∘ₗ h) :
    Module.finrank R (range d) = Module.finrank R (range g) := by
  rw [← finrank_range_eq_of_comp_eq (g := f ∘ₗ g ∘ₗ h) (e₁ := e) d e e.surjective
    (by rw [← hconj]; ext; simp), range_comp, range_comp_of_range_eq_top _ (range_eq_top.2 hh),
    ← (Submodule.equivMapOfInjective _ hf _).finrank_eq]

/-- A family `v` mapped into `range f` by `f.rangeRestrict` and included back by the subtype of
`range f` is its image `f ∘ v`. -/
theorem subtype_comp_rangeRestrict_comp
    {R R₂ M M₂ ι : Type*} [Semiring R] [Semiring R₂] {τ₁₂ : R →+* R₂} [RingHomSurjective τ₁₂]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R₂ M₂]
    (f : M →ₛₗ[τ₁₂] M₂) (v : ι → M) :
    (range f).subtype ∘ (f.rangeRestrict ∘ v) = f ∘ v := by
  rw [← Function.comp_assoc, ← coe_comp, subtype_comp_rangeRestrict]

/-- In a commuting square `g ∘ i = i' ∘ f` with semilinear horizontal sides and linear vertical
sides, `g` sends the range of `i` into the range of `i'`. -/
theorem range_le_comap_range_of_comp_eq
    {R S M N M' N' : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid M'] [Module S M'] [AddCommMonoid N'] [Module S N']
    {f : M →ₛₗ[σ] M'} {g : N →ₛₗ[σ] N'} {i : M →ₗ[R] N} {i' : M' →ₗ[S] N'}
    (h : g ∘ₛₗ i = i' ∘ₛₗ f) :
    range i ≤ (range i').comap g := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, (LinearMap.congr_fun h x).symm⟩

/-- A semilinear map is surjective once every member of a spanning family of the target lies in
its range. -/
theorem surjective_of_span_range_eq_top
    {R R₂ M M₂ ι : Type*} [Semiring R] [Semiring R₂] {τ₁₂ : R →+* R₂} [RingHomSurjective τ₁₂]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R₂ M₂]
    (f : M →ₛₗ[τ₁₂] M₂) {s : ι → M₂} (hs : Submodule.span R₂ (Set.range s) = ⊤)
    (h : ∀ j, s j ∈ range f) : Function.Surjective f := by
  rw [← range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact h j

section Bijective

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **A linear map is bijective exactly when its kernel and its cokernel are trivial.** -/
theorem bijective_iff_subsingleton_ker_and_subsingleton_quotient_range {f : M →ₗ[R] N} :
    Function.Bijective f ↔ Subsingleton (ker f) ∧ Subsingleton (N ⧸ range f) :=
  (Submodule.subsingleton_iff_eq_bot.trans ker_eq_bot).symm.and
    (Submodule.Quotient.subsingleton_iff.trans range_eq_top).symm

/-- **Bijectivity is read off the kernel and the cokernel.** Given isomorphisms of the kernels and
of the cokernels of `f` and `g`, the map `f` is bijective exactly when `g` is. -/
theorem bijective_iff_of_kerCokerEquiv {M' N' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] {f : M →ₗ[R] N} {g : M' →ₗ[R] N'} (eK : ker f ≃ₗ[R] ker g)
    (eC : (N ⧸ range f) ≃ₗ[R] N' ⧸ range g) :
    Function.Bijective f ↔ Function.Bijective g := by
  rw [bijective_iff_subsingleton_ker_and_subsingleton_quotient_range,
    bijective_iff_subsingleton_ker_and_subsingleton_quotient_range,
    eK.toEquiv.subsingleton_congr, eC.toEquiv.subsingleton_congr]

end Bijective

end LinearMap

namespace Submodule

variable {R S M N : Type*} [Semiring R] [Semiring S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
  {σ : R →+* S} [RingHomSurjective σ] (W : Submodule S N)

/-- Semilinear maps with range `W` are equivalent to surjective semilinear maps into `W`.
The equivalence restricts the codomain and its inverse composes with `W.subtype`. -/
def rangeEqEquivSurjective :
    {f : M →ₛₗ[σ] N // f.range = W} ≃ {g : M →ₛₗ[σ] W // Function.Surjective g} where
  toFun f := ⟨f.val.codRestrict W (fun x ↦ f.property.le (LinearMap.mem_range_self f.val x)), by
    rw [← LinearMap.range_eq_top, LinearMap.range_codRestrict, f.property, comap_subtype_self]⟩
  invFun g := ⟨W.subtype.comp g.val, by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr g.property),
      range_subtype]⟩
  left_inv f := Subtype.ext (LinearMap.subtype_comp_codRestrict ..)
  right_inv g := by
    apply Subtype.ext
    exact (LinearMap.cancel_left W.subtype_injective).mp (LinearMap.subtype_comp_codRestrict ..)

/-- The forward equivalence is the bundled codomain restriction to `W`. -/
@[simp]
theorem rangeEqEquivSurjective_apply_val
    (f : {f : M →ₛₗ[σ] N // f.range = W}) :
    (W.rangeEqEquivSurjective f).val =
      f.val.codRestrict W (fun x ↦ f.property.le (LinearMap.mem_range_self f.val x)) :=
  (rfl)

/-- The inverse equivalence composes with the submodule inclusion. -/
@[simp]
theorem rangeEqEquivSurjective_symm_apply_coe
    (g : {g : M →ₛₗ[σ] W // Function.Surjective g}) :
    (W.rangeEqEquivSurjective.symm g).val = W.subtype.comp g.val :=
  (rfl)

end Submodule
