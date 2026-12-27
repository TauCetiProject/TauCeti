/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Ranges of linear maps

In a commuting square `g ∘ e₁ = e₂ ∘ f` with linear horizontal sides and semilinear vertical sides,
if `e₁` is surjective then `e₂` carries the range of `f` onto the range of `g`
(`LinearMap.map_range_eq_range_of_comp_eq`). So a surjection `g : M → P` intertwining
endomorphisms `e` of `M` and `e''` of `P` identifies `range e ⧸ (ker g ∩ range e)` with `range e''`
(`LinearMap.quotEquivOfComp`). For a square of linear maps in which `e₁` is
surjective and `e₂` is an isomorphism, the ranges have the same dimension
(`LinearMap.finrank_range_eq_of_comp_eq`, and `LinearMap.rank_range_eq_of_comp_eq` for the
cardinal rank); in particular an endomorphism conjugate to `f ∘ g ∘ h`,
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

An invertible change of coordinates does not change a sum of ranges: if `a * d - b * c` is a unit,
then the ranges of `a • f + b • g` and `c • f + d • g` together span the same submodule as the
ranges of `f` and `g` (`LinearMap.range_smul_add_smul_sup_range_smul_add_smul`).

If `b` kills every value of `φ : M → N` killed by `a`, then `a • x ↦ b • φ x` is a well-defined
linear map `aM → N` (`LinearMap.exists_range_lsmul_apply_eq_smul`).
-/

public section

universe v

namespace LinearMap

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

section QuotEquivOfComp

variable {R M P : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
  {e : Module.End R M} {e'' : Module.End R P} {g : M →ₗ[R] P}

/-- A surjection `g : M → P` intertwining an endomorphism `e` of `M` with an endomorphism `e''`
of `P` identifies the quotient of the range of `e` by its intersection with the kernel of `g`
with the range of `e''`: the cokernel of `ker g ∩ range e → range e` is `range e''`. -/
noncomputable def quotEquivOfComp (hg : Function.Surjective g) (h : e'' ∘ₗ g = g ∘ₗ e) :
    (range e ⧸ (ker g).comap (range e).subtype) ≃ₗ[R] range e'' :=
  (Submodule.quotEquivOfEq _ _ (ker_restrict _).symm).trans
    ((g.restrict (p := range e) (q := range e'') fun x hx ↦
      map_range_eq_range_of_comp_eq e hg h ▸ Submodule.mem_map_of_mem hx).quotKerEquivOfSurjective
      -- `show` keeps `Function.Surjective` folded in the type of the abstracted proof, so that
      -- unfolding `quotEquivOfComp` in `coe_quotEquivOfComp_mk` stays type-correct.
      (show Function.Surjective _ by
        rintro ⟨y, hy⟩
        rw [← map_range_eq_range_of_comp_eq e hg h] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨⟨x, hx⟩, rfl⟩))

/-- The equivalence `LinearMap.quotEquivOfComp` sends the class of `x` in the range of `e` to
`g x`. -/
@[simp]
theorem coe_quotEquivOfComp_mk (hg : Function.Surjective g) (h : e'' ∘ₗ g = g ∘ₗ e)
    (x : range e) : (quotEquivOfComp hg h (Submodule.Quotient.mk x) : P) = g x := by
  simp [quotEquivOfComp]

end QuotEquivOfComp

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

/-- In a commuting square `g ∘ e₁ = e₂ ∘ f` of linear maps with `e₁` surjective and `e₂` an
isomorphism, the ranges of `f` and `g` have the same rank, as a cardinal. -/
theorem rank_range_eq_of_comp_eq
    {R M M' : Type*} {N N' : Type v} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (f : M →ₗ[R] N) {g : M' →ₗ[R] N'} {e₁ : M →ₗ[R] M'} (e₂ : N ≃ₗ[R] N')
    (he₁ : Function.Surjective e₁) (h : g ∘ₗ e₁ = e₂.toLinearMap ∘ₗ f) :
    Module.rank R (range g) = Module.rank R (range f) := by
  rw [← map_range_eq_range_of_comp_eq f he₁ h, LinearEquiv.rank_map_eq]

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

/-- **Sums of ranges are invariant under an invertible change of coordinates**: if
`a * d - b * c` is a unit, then the ranges of `a • f + b • g` and `c • f + d • g` span the same
submodule as the ranges of `f` and `g`. -/
theorem range_smul_add_smul_sup_range_smul_add_smul {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f g : M →ₗ[R] N) {a b c d : R}
    (h : IsUnit (a * d - b * c)) :
    range (a • f + b • g) ⊔ range (c • f + d • g) = range f ⊔ range g := by
  -- The range of a combination `x • f' + y • g'` lies in `range f' ⊔ range g'`.
  have hle (f' g' : M →ₗ[R] N) (x y : R) : range (x • f' + y • g') ≤ range f' ⊔ range g' :=
    (range_add_le _ _).trans (sup_le_sup (range_smul_le_range _ _) (range_smul_le_range _ _))
  refine le_antisymm (sup_le (hle f g a b) (hle f g c d)) (sup_le ?_ ?_)
  -- With `u = (a * d - b * c)⁻¹`, the inverse change of coordinates expresses `f` and `g` through
  -- the two new maps.
  · have hf : f = (↑h.unit⁻¹ * d) • (a • f + b • g) + (-(↑h.unit⁻¹ * b)) • (c • f + d • g) := by
      linear_combination (norm := module) -(h.val_inv_mul • f)
    exact (congrArg range hf).trans_le (hle _ _ _ _)
  · have hg : g = (-(↑h.unit⁻¹ * c)) • (a • f + b • g) + (↑h.unit⁻¹ * a) • (c • f + d • g) := by
      linear_combination (norm := module) -(h.val_inv_mul • g)
    exact (congrArg range hg).trans_le (hle _ _ _ _)

/-- If `b` kills every value of `φ : M → N` killed by `a`, then there is a linear map `aM → N`
sending `a • x` to `b • φ x`. -/
theorem exists_range_lsmul_apply_eq_smul {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) {a b : R}
    (h : ∀ x, a • φ x = 0 → b • φ x = 0) :
    ∃ ψ : range (lsmul R M a) →ₗ[R] N, ∀ x, ψ ⟨a • x, x, rfl⟩ = b • φ x := by
  let g := lsmul R M a
  have hker : ker g.rangeRestrict ≤ ker (b • φ) := fun x hx ↦ by
    rw [ker_rangeRestrict, mem_ker, lsmul_apply] at hx
    exact h x (by rw [← map_smul, hx, map_zero])
  exact ⟨g.rangeRestrict.liftOfSurjective g.surjective_rangeRestrict ⟨b • φ, hker⟩,
    fun x ↦ equivOfSurjective_apply g.surjective_rangeRestrict hker⟩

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
