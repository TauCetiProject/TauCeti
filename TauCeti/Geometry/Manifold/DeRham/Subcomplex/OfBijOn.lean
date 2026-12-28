/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Subcomplex

/-!
# Subcomplexes identified with the de Rham complex of another manifold

The full de Rham complex of `M` is a subcomplex of itself, `⊤`, whose cohomology is the de Rham
cohomology of `M` (`TauCeti.DeRhamSubcomplex.topCohomologyEquiv`).

Let `f : M → B` be a smooth map whose pullback is a bijection from all the real forms on `B` onto
the forms of a subcomplex `S` of the de Rham complex of `M`, in every degree. Then pullback along
`f` is an isomorphism from the de Rham cohomology of `B` to the cohomology of `S`
(`TauCeti.DeRhamSubcomplex.deRhamEquivOfBijOn`), the isomorphism
`TauCeti.DeRhamSubcomplex.equivOfBijOn` from the cohomology of the full subcomplex of `B`. This is
how the forms on a quotient of `M` are read on `M`: the invariant forms of a free, properly
discontinuous action of a discrete group, or the basic forms of a free proper action of a Lie group,
are the pullbacks of the forms on the orbit space.

## Main definitions

* `TauCeti.DeRhamSubcomplex.topCohomologyEquiv`: the cohomology of the full subcomplex is de Rham
  cohomology.
* `TauCeti.DeRhamSubcomplex.deRhamEquivOfBijOn`: the isomorphism `H^k(B) ≃ H^k(S)` given by
  pullback along `f`.

## Main results

* `TauCeti.DeRhamSubcomplex.exists_closedForms_mpullback_eq`: every closed form of `S` is the
  pullback of a closed form on `B`.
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

/-! ### The full subcomplex -/

/-- The full de Rham complex of `M`, as a subcomplex of itself. -/
instance : Top (DeRhamSubcomplex I M) :=
  ⟨⟨fun _ ↦ ⊤, fun _ ↦ Submodule.mem_top⟩⟩

/-- Every form belongs to the full subcomplex. -/
@[simp]
theorem top_forms (k : ℕ) : (⊤ : DeRhamSubcomplex I M).forms k = ⊤ :=
  (rfl)

/-- The closed forms of the full subcomplex are the closed forms. -/
@[simp]
theorem closedForms_top (k : ℕ) :
    (⊤ : DeRhamSubcomplex I M).closedForms k = TauCeti.closedForms I M k :=
  Submodule.ext fun φ ↦ by
    rw [mem_closedForms, mem_closedForms_iff_mextDerivₗ_eq_zero, top_forms]
    exact and_iff_right Submodule.mem_top

/-- The exact forms of the full subcomplex are the exact forms. -/
@[simp]
theorem exactForms_top (k : ℕ) :
    (⊤ : DeRhamSubcomplex I M).exactForms k = TauCeti.exactForms I M k := by
  cases k with
  | zero => rw [exactForms_zero, TauCeti.exactForms_zero]
  | succ k => rw [exactForms_succ, TauCeti.exactForms_succ, top_forms, Submodule.map_top]

variable (I M) in
/-- **The cohomology of the full subcomplex is de Rham cohomology.** Both are the closed forms
modulo the exact forms. -/
def topCohomologyEquiv (k : ℕ) :
    (⊤ : DeRhamSubcomplex I M).cohomology k ≃ₗ[ℝ] deRhamCohomology I M k :=
  (LinearMap.quotKerEquivOfSurjective (R := ℝ) (M := (⊤ : DeRhamSubcomplex I M).closedForms k)
      (M₂ := (⊤ : DeRhamSubcomplex I M).cohomology k) (cohomology.mk (⊤ : DeRhamSubcomplex I M) k)
      (cohomology.mk_surjective (⊤ : DeRhamSubcomplex I M) k)).symm ≪≫ₗ
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (closedForms_top k)) (by
      refine (Submodule.map_equiv_eq_comap_symm _ _).trans (Submodule.ext fun φ ↦ ?_)
      rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker, cohomology.mk_eq_zero_iff,
        deRhamCohomology.mk_eq_zero_iff, exactForms_top, LinearEquiv.coe_toLinearMap,
        LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]) ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective (R := ℝ) (M := TauCeti.closedForms I M k)
      (M₂ := deRhamCohomology I M k) (deRhamCohomology.mk I k) (deRhamCohomology.mk_surjective I k)

/-- The isomorphism of `TauCeti.DeRhamSubcomplex.topCohomologyEquiv` sends the class of a closed
form to its de Rham class. -/
@[simp]
theorem topCohomologyEquiv_mk (k : ℕ) (φ : (⊤ : DeRhamSubcomplex I M).closedForms k) :
    topCohomologyEquiv I M k (cohomology.mk (⊤ : DeRhamSubcomplex I M) k φ) =
      deRhamCohomology.mk I k ⟨φ, (closedForms_top (I := I) (M := M) k).le φ.property⟩ := by
  rw [topCohomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-! ### Subcomplexes whose forms are the forms of a manifold -/

/-- The pullback along `f` of a closed form on `B` is a closed form of `S`, if `f` pulls every form
back to a form of `S`. -/
theorem mpullback_mem_closedForms {f : M → B} {hf : ContMDiff I J ∞ f} {k : ℕ}
    (h : ∀ β : SmoothForm J B ℝ k, SmoothForm.mpullback f hf β ∈ S.forms k)
    (φ : TauCeti.closedForms J B k) : SmoothForm.mpullback f hf φ.val ∈ S.closedForms k :=
  mem_closedForms.2 ⟨h φ.val, by rw [SmoothForm.mextDerivₗ_mpullback,
    (mem_closedForms_iff_mextDerivₗ_eq_zero J φ.val).1 φ.property, map_zero]⟩

/-- **Closed forms descend along a pullback bijection.** If pullback along `f` is a bijection from
the forms on `B` onto the forms of `S` in every degree, every closed form of `S` is the pullback of
a closed form on `B`. -/
theorem exists_closedForms_mpullback_eq {f : M → B} {hf : ContMDiff I J ∞ f}
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf) univ (S.forms k)) {k : ℕ}
    {ψ : SmoothForm I M ℝ k} (hψ : ψ ∈ S.closedForms k) :
    ∃ φ : TauCeti.closedForms J B k, SmoothForm.mpullback f hf φ.val = ψ := by
  obtain ⟨φ, hφ, hφψ⟩ := exists_mem_closedForms_mpullback_eq (T := ⊤) f hf h hψ
  exact ⟨⟨φ, (closedForms_top k).le hφ⟩, hφψ⟩

/-- **A manifold whose forms are the forms of a subcomplex.** If pullback along a smooth map
`f : M → B` is a bijection from the forms on `B` onto the forms of a subcomplex `S` of the de Rham
complex of `M` in every degree, it induces an isomorphism `H^k(B) ≃ H^k(S)`. -/
def deRhamEquivOfBijOn (f : M → B) (hf : ContMDiff I J ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf) univ (S.forms k)) (k : ℕ) :
    deRhamCohomology J B k ≃ₗ[ℝ] S.cohomology k :=
  (topCohomologyEquiv J B k).symm ≪≫ₗ equivOfBijOn (T := ⊤) f hf h k

/-- The isomorphism `H^k(B) ≃ H^k(S)` sends the class of a closed form to the class of its
pullback. -/
@[simp]
theorem deRhamEquivOfBijOn_mk (f : M → B) (hf : ContMDiff I J ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf) univ (S.forms k)) (k : ℕ)
    (φ : TauCeti.closedForms J B k) :
    deRhamEquivOfBijOn f hf h k (deRhamCohomology.mk J k φ) =
      cohomology.mk S k ⟨SmoothForm.mpullback f hf φ.val,
        mpullback_mem_closedForms (fun β ↦ (h k).mapsTo (mem_univ β)) φ⟩ := by
  have hφ : (topCohomologyEquiv J B k).symm (deRhamCohomology.mk J k φ) =
      cohomology.mk ⊤ k ⟨φ.val, (closedForms_top k).ge φ.property⟩ :=
    (LinearEquiv.symm_apply_eq _).2
      (topCohomologyEquiv_mk (I := J) (M := B) k ⟨φ.val, (closedForms_top k).ge φ.property⟩).symm
  rw [deRhamEquivOfBijOn, LinearEquiv.trans_apply, hφ, equivOfBijOn_apply, map_mk]
  exact congrArg _ (Subtype.ext (coe_closedFormsPullback _ _ _ _ _))

end DeRhamSubcomplex

end TauCeti
