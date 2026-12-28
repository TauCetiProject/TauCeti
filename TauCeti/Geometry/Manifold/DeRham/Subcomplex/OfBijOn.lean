/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Subcomplex

/-!
# Subcomplexes identified with the de Rham complex of another manifold

Let `f : M → B` be a smooth map whose pullback is a bijection from all the real forms on `B` onto
the forms of a subcomplex `S` of the de Rham complex of `M`, in every degree. Then pullback along
`f` is an isomorphism from the de Rham cohomology of `B` to the cohomology of `S`
(`TauCeti.DeRhamSubcomplex.deRhamEquivOfBijOn`), the isomorphism
`TauCeti.DeRhamSubcomplex.equivOfBijOn` from the cohomology of the full subcomplex of `B`, read
through `TauCeti.DeRhamSubcomplex.topCohomologyEquiv`. This is how the forms on a quotient of `M`
are read on `M`: the invariant forms of a free, properly discontinuous action of a discrete group,
or the basic forms of a free proper action of a Lie group, are the pullbacks of the forms on the
orbit space.

## Main definitions

* `TauCeti.DeRhamSubcomplex.deRhamEquivOfBijOn`: the isomorphism `H^k(B) ≃ H^k(S)` given by
  pullback along `f`.

## Main results

* `TauCeti.DeRhamSubcomplex.exists_closedForms_mpullback_eq`: every closed form of `S` is the
  pullback of a closed form on `B`.
* `TauCeti.DeRhamSubcomplex.deRhamEquivOfBijOn_mk` and
  `TauCeti.DeRhamSubcomplex.deRhamEquivOfBijOn_symm_mk_eq`: the isomorphism and its inverse on
  classes.
-/

public section

noncomputable section

open Set Function
open scoped ContDiff Manifold

namespace TauCeti

namespace DeRhamSubcomplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] {S : DeRhamSubcomplex I M}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {B : Type*} [TopologicalSpace B] [ChartedSpace K B]
  [IsManifold J 2 B]

/-- **Closed forms descend to a manifold whose forms are those of a subcomplex.** If pullback along
`f` maps the forms on `B` of degree `k` onto the forms of `S` and is injective in degree `k + 1`,
every closed form of `S` of degree `k` is the pullback of a closed form on `B`. -/
theorem exists_closedForms_mpullback_eq {f : M → B} {hf : ContMDiff I J ∞ f} {k : ℕ}
    (hsurj : SurjOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf) univ (S.forms k))
    (hinj : Injective (SmoothForm.mpullback (F := ℝ) (k := k + 1) f hf))
    {ψ : SmoothForm I M ℝ k} (hψ : ψ ∈ S.closedForms k) :
    ∃ φ : TauCeti.closedForms J B k, SmoothForm.mpullback f hf φ.val = ψ := by
  obtain ⟨φ, hφ, hφψ⟩ := exists_mem_closedForms_mpullback_eq (T := ⊤) f hf
    (by simpa only [top_forms, Submodule.top_coe] using hsurj) hinj.injOn hψ
  exact ⟨⟨φ, (closedForms_top k).le hφ⟩, hφψ⟩

/-- **A manifold whose forms are the forms of a subcomplex.** If pullback along a smooth map
`f : M → B` is a bijection from the forms on `B` onto the forms of a subcomplex `S` of the de Rham
complex of `M` in every degree, it induces an isomorphism `H^k(B) ≃ H^k(S)`. -/
def deRhamEquivOfBijOn (f : M → B) (hf : ContMDiff I J ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf) univ (S.forms k)) (k : ℕ) :
    deRhamCohomology J B k ≃ₗ[ℝ] S.cohomology k :=
  (topCohomologyEquiv J B k).symm ≪≫ₗ
    equivOfBijOn (T := ⊤) f hf (fun k ↦ by simpa only [top_forms, Submodule.top_coe] using h k) k

/-- The isomorphism `H^k(B) ≃ H^k(S)` sends the class of a closed form to the class of its
pullback. -/
@[simp]
theorem deRhamEquivOfBijOn_mk (f : M → B) (hf : ContMDiff I J ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf) univ (S.forms k)) (k : ℕ)
    (φ : TauCeti.closedForms J B k) :
    deRhamEquivOfBijOn f hf h k (deRhamCohomology.mk J k φ) =
      cohomology.mk S k ⟨SmoothForm.mpullback f hf φ.val,
        mpullback_mem_closedForms (fun β ↦ (h k).mapsTo (mem_univ β)) φ⟩ := by
  rw [deRhamEquivOfBijOn, LinearEquiv.trans_apply, topCohomologyEquiv_symm_mk, equivOfBijOn_apply,
    map_mk]
  exact congrArg _ (Subtype.ext (coe_closedFormsPullback _ _ _ _ _))

/-- The inverse of the isomorphism `H^k(B) ≃ H^k(S)` sends the class of a closed form `ψ` of `S` to
the class of any closed form on `B` whose pullback is `ψ`. -/
theorem deRhamEquivOfBijOn_symm_mk_eq (f : M → B) (hf : ContMDiff I J ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf) univ (S.forms k)) {k : ℕ}
    (ψ : S.closedForms k) (φ : TauCeti.closedForms J B k)
    (hφ : SmoothForm.mpullback f hf φ.val = ψ) :
    (deRhamEquivOfBijOn f hf h k).symm (cohomology.mk S k ψ) = deRhamCohomology.mk J k φ := by
  rw [LinearEquiv.symm_apply_eq, deRhamEquivOfBijOn_mk]
  exact congrArg _ (Subtype.ext hφ.symm)

end DeRhamSubcomplex

end TauCeti
