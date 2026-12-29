/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Restrictions of bilinear forms

Restricting an alternating form to any submodule preserves alternation.

For a reflexive bilinear form `B` (one with `B x y = 0 → B y x = 0`, for instance a symmetric one)
and a family `v` of vectors, the restriction of `B` to the span `W` of `v` is nondegenerate
exactly when no nonzero `x ∈ W` pairs to zero with every `v i`. Linearity reduces pairing with
all of `W` to pairing with the spanning family, and reflexivity makes the left-separating
condition enough.

For submodules `M ≤ S`, `dualMap_inclusion_restrict` computes the restriction to `M` of the
character of a vector in `M`. If restriction of duals is injective,
`comap_range_restrict_dualMap_inclusion` identifies the preimage of the restricted pairing
image with the image of `M` under the pairing on `S`.

Over a field, a form `B` that separates a finite-dimensional subspace `W` on the left identifies
`W` with its dual, so the variational problem `B u v = ℓ v` for all `v ∈ W` has exactly one
solution `u ∈ W`.

## Main results

* `LinearMap.BilinForm.IsRefl.restrict_span_range_nondegenerate_iff`: for a reflexive `B`, the
  restriction of `B` to `span R (range v)` is nondegenerate iff the only `x` in that span with
  `B x (v i) = 0` for every `i` is `0`.
* `LinearMap.BilinForm.existsUnique_mem_forall_apply_eq`: unique solvability of `B u v = ℓ v` on a
  finite-dimensional subspace that `B` separates on the left.
-/

public section

namespace LinearMap.BilinForm

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Transposing a bilinear form commutes with restriction to a submodule. -/
theorem flip_restrict (B : LinearMap.BilinForm R M) (W : Submodule R M) :
    (B.restrict W).flip = B.flip.restrict W := by
  ext x y
  simp [restrict_apply]

/-- The restriction of an alternating bilinear form to a submodule is alternating. -/
theorem IsAlt.restrict {B : LinearMap.BilinForm R M} (hB : B.IsAlt) (p : Submodule R M) :
    (B.restrict p).IsAlt :=
  fun x ↦ by
    rw [BilinForm.restrict_apply, domRestrict_apply]
    exact hB x

/-- **A reflexive form on the span of a family**: the restriction of a reflexive bilinear form
`B` to the `R`-span of `v` is nondegenerate exactly when no nonzero `x` in that span has
`B x (v i) = 0` for every `i`. -/
theorem IsRefl.restrict_span_range_nondegenerate_iff {B : LinearMap.BilinForm R M} (hB : B.IsRefl)
    (v : ι → M) :
    (B.restrict (Submodule.span R (Set.range v))).Nondegenerate ↔
      ∀ x ∈ Submodule.span R (Set.range v), (∀ i, B x (v i) = 0) → x = 0 := by
  set W := Submodule.span R (Set.range v)
  refine ⟨fun h x hx hxv ↦ ?_, fun h ↦ ?_⟩
  · -- `B x` is linear and vanishes on `v`, hence on its span
    have hW : ∀ y ∈ W, B x y = 0 := by
      refine fun y hy ↦ LinearMap.eqOn_span (f := B x) (g := 0) ?_ hy
      rintro _ ⟨i, rfl⟩
      rw [LinearMap.zero_apply]
      exact hxv i
    refine congrArg Subtype.val (h.1 ⟨x, hx⟩ fun y ↦ ?_)
    rw [restrict_apply, LinearMap.domRestrict_apply]
    exact hW y y.property
  · have hleft : (B.restrict W).SeparatingLeft := fun x hx ↦ Subtype.ext <|
      h x x.property fun i ↦ by
        simpa only [restrict_apply, LinearMap.domRestrict_apply] using
          hx ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
    refine ⟨hleft, fun y hy ↦ hleft y fun x ↦ ?_⟩
    simp only [restrict_apply, LinearMap.domRestrict_apply] at hy ⊢
    exact hB.eq_zero (hy x)

open Module

section Restriction

/-- Restriction of the character of a vector agrees with the smaller pairing. -/
@[simp↓] theorem dualMap_inclusion_restrict {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] (B : LinearMap.BilinForm R A) {M S : Submodule R A} (hMS : M ≤ S) (u : M) :
    (Submodule.inclusion hMS).dualMap (B.restrict S (Submodule.inclusion hMS u)) =
      B.restrict M u := by
  ext v
  simp only [LinearMap.dualMap_apply, LinearMap.BilinForm.restrict_apply,
    LinearMap.domRestrict_apply, Submodule.coe_inclusion]

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  (B : LinearMap.BilinForm R A) {M S : Submodule R A}

/-- If restriction of duals from `S` to `M` is injective, the preimage of the pairing image
of `M` is the image of `M` under the pairing on `S`. -/
theorem comap_range_restrict_dualMap_inclusion
    (hMS : M ≤ S) (hinj : Function.Injective (Submodule.inclusion hMS).dualMap) :
    (B.restrict M).range.comap (Submodule.inclusion hMS).dualMap =
      (M.submoduleOf S).map (B.restrict S) := by
  have hcomp : (Submodule.inclusion hMS).dualMap.comp
      (LinearMap.comp (B.restrict S) (Submodule.inclusion hMS)) = B.restrict M :=
    LinearMap.ext fun u ↦ by
      simpa only [LinearMap.comp_apply] using B.dualMap_inclusion_restrict hMS u
  rw [← hcomp, LinearMap.range_comp, LinearMap.range_comp, Submodule.range_inclusion,
    Submodule.comap_map_eq_of_injective hinj, Submodule.submoduleOf]

end Restriction

/-- **Unique solvability of a finite-dimensional variational problem.** If `W` is a
finite-dimensional subspace and `B w v = 0` for all `v ∈ W` forces `w = 0` for `w ∈ W`, then for
every linear functional `ℓ` there is exactly one `u ∈ W` with `B u v = ℓ v` for all `v ∈ W`. The
ambient space may be infinite-dimensional. -/
theorem existsUnique_mem_forall_apply_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (W : Submodule K V) [FiniteDimensional K W]
    (hB : ∀ w ∈ W, (∀ v ∈ W, B w v = 0) → w = 0) (ℓ : V →ₗ[K] K) :
    ∃! u, u ∈ W ∧ ∀ v ∈ W, B u v = ℓ v := by
  -- The restricted form is an injective map `W → Dual W`; by dimension count it is onto.
  have hinj : Function.Injective (B.restrict W) := (injective_iff_map_eq_zero _).2 fun w hw ↦
    Subtype.ext (hB w w.property fun v hv ↦ by
      simpa only [restrict_apply, LinearMap.domRestrict_apply, LinearMap.zero_apply] using
        LinearMap.congr_fun hw ⟨v, hv⟩)
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj (ℓ.domRestrict W)
  have hw' : ∀ v ∈ W, B w v = ℓ v := fun v hv ↦ by
    simpa only [restrict_apply, LinearMap.domRestrict_apply] using LinearMap.congr_fun hw ⟨v, hv⟩
  refine ⟨w, ⟨w.property, hw'⟩, fun u hu ↦ sub_eq_zero.1 ?_⟩
  exact hB _ (W.sub_mem hu.1 w.property) fun v hv ↦ by
    rw [LinearMap.map_sub₂, hu.2 v hv, hw' v hv, sub_self]

end LinearMap.BilinForm
