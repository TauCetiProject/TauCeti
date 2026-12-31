/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Restricting an orthogonal map to an invariant submodule

An orthogonal automorphism `g` of a quadratic module that maps a submodule `W` onto itself
restricts to an orthogonal automorphism of `W` for the restricted form. Over a commutative ring in
which `2` is invertible, the orthogonal complement of an invariant submodule is again invariant, so
`g` also restricts to `W^⊥`; the case `W = K ∙ a` with `g a = a` is the restriction step of the
dimension induction in the Cartan--Dieudonné theorem.

## Main definitions

* `TauCeti.QuadraticMap.orthogonalGroup.restrict`: the restriction of an orthogonal map to a
  submodule it maps onto itself, as an element of the orthogonal group of the restricted form.

## Main results

* `TauCeti.QuadraticMap.orthogonalGroup.coe_restrict_apply`: the restriction acts as the original
  map.
* `TauCeti.QuadraticMap.orthogonalGroup.restrict_one`, `restrict_mul`, `restrict_inv`: the
  restriction respects the group operations.
* `TauCeti.QuadraticMap.isIsometry_associated_of_mem_orthogonalGroup`: an orthogonal map is an
  isometry of the associated bilinear form.
* `TauCeti.QuadraticMap.associated_apply_of_mem_orthogonalGroup`: an orthogonal map preserves the
  associated bilinear form.
* `TauCeti.QuadraticMap.map_orthogonal_of_mem_orthogonalGroup`: an orthogonal map mapping `W` onto
  itself maps the orthogonal complement of `W` onto itself.
* `TauCeti.QuadraticMap.map_orthogonal_polarBilin_of_mem_orthogonalGroup`: the same for the polar
  orthogonal complement, over any commutative ring.
* `TauCeti.QuadraticMap.polar_apply_of_apply_mem_span_singleton`: an orthogonal map preserving the
  line of a vector `u` with `polar Q u u' = 1` scales the pairing with `u`.
* `TauCeti.QuadraticMap.symm_apply_mem_span_singleton`,
  `TauCeti.QuadraticMap.polar_apply_mul_polar_apply_eq_one`: the inverse of such a map preserves the
  line too, and the scalars by which the map acts on `u` and on the pairing are inverse.
-/

public section

open QuadraticMap

namespace TauCeti.QuadraticMap

universe u v w

section Restrict

variable {R : Type u} {M : Type v} {N : Type w} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] {Q : QuadraticMap R M N} {W : Submodule R M}

/-- The restriction of an orthogonal map `g` to a submodule `W` with `W.map g = W`, as an
orthogonal map of the restricted form. -/
def orthogonalGroup.restrict (g : orthogonalGroup Q) (hW : W.map (g : M ≃ₗ[R] M).toLinearMap = W) :
    orthogonalGroup (Q.restrict W) :=
  ⟨(g : M ≃ₗ[R] M).ofSubmodules W W hW,
    mem_orthogonalGroup_iff.mpr fun u ↦ by
      simp only [QuadraticMap.restrict_apply, LinearEquiv.ofSubmodules_apply]
      exact map_app_of_mem_orthogonalGroup g.property u⟩

@[simp]
theorem orthogonalGroup.coe_restrict_apply (g : orthogonalGroup Q)
    (hW : W.map (g : M ≃ₗ[R] M).toLinearMap = W) (u : W) :
    ((orthogonalGroup.restrict g hW : W ≃ₗ[R] W) u : M) = (g : M ≃ₗ[R] M) u :=
  LinearEquiv.ofSubmodules_apply _ _ _

@[simp]
theorem orthogonalGroup.restrict_one
    (hW : W.map ((1 : orthogonalGroup Q) : M ≃ₗ[R] M).toLinearMap = W) :
    orthogonalGroup.restrict (1 : orthogonalGroup Q) hW = 1 :=
  Subtype.ext (LinearEquiv.ext fun _ ↦ rfl)

theorem orthogonalGroup.restrict_mul (g h : orthogonalGroup Q)
    (hg : W.map (g : M ≃ₗ[R] M).toLinearMap = W) (hh : W.map (h : M ≃ₗ[R] M).toLinearMap = W)
    (hgh : W.map ((g * h : orthogonalGroup Q) : M ≃ₗ[R] M).toLinearMap = W) :
    orthogonalGroup.restrict (g * h) hgh =
      orthogonalGroup.restrict g hg * orthogonalGroup.restrict h hh :=
  Subtype.ext (LinearEquiv.ext fun _ ↦ rfl)

theorem orthogonalGroup.restrict_inv (g : orthogonalGroup Q)
    (hg : W.map (g : M ≃ₗ[R] M).toLinearMap = W)
    (hg' : W.map ((g⁻¹ : orthogonalGroup Q) : M ≃ₗ[R] M).toLinearMap = W) :
    orthogonalGroup.restrict g⁻¹ hg' = (orthogonalGroup.restrict g hg)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Subtype.ext (LinearEquiv.ext fun u ↦ Subtype.ext ?_))
  simp

end Restrict

section PolarOrthogonal

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M} {g : M ≃ₗ[R] M}

/-- An orthogonal map mapping `W` onto itself maps the polar orthogonal complement of `W` onto
itself. Unlike `map_orthogonal_of_mem_orthogonalGroup`, this needs no inverse of `2`. -/
theorem map_orthogonal_polarBilin_of_mem_orthogonalGroup (hg : g ∈ orthogonalGroup Q)
    {W : Submodule R M} (hW : W.map g.toLinearMap = W) :
    (LinearMap.BilinForm.orthogonal Q.polarBilin W).map g.toLinearMap =
      LinearMap.BilinForm.orthogonal Q.polarBilin W :=
  ((QuadraticForm.isIsometry_polarBilin_of_forall_map_app
    (map_app_of_mem_orthogonalGroup hg)).map_orthogonal g.surjective W).trans (by rw [hW])

/-- Let `B = polar Q` and `B u u' = 1`. An orthogonal map `g` preserving the line `⟨u⟩` multiplies
the pairing with `u` by `B u (g u')`; in particular it preserves orthogonality to `u`. -/
theorem polar_apply_of_apply_mem_span_singleton (hg : g ∈ orthogonalGroup Q) {u u' : M}
    (hu : g u ∈ Submodule.span R {u}) (huu' : QuadraticMap.polar Q u u' = 1) (v : M) :
    QuadraticMap.polar Q u (g v) = QuadraticMap.polar Q u (g u') * QuadraticMap.polar Q u v := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu
  have h (x : M) : a * QuadraticMap.polar Q u (g x) = QuadraticMap.polar Q u x := by
    rw [← polar_apply_of_mem_orthogonalGroup hg u x, ← ha, QuadraticMap.polar_smul_left,
      smul_eq_mul]
  calc QuadraticMap.polar Q u (g v)
      = a * QuadraticMap.polar Q u (g u') * QuadraticMap.polar Q u (g v) := by
        rw [h u', huu', one_mul]
    _ = QuadraticMap.polar Q u (g u') * (a * QuadraticMap.polar Q u (g v)) := by
        rw [mul_comm a, mul_assoc]
    _ = QuadraticMap.polar Q u (g u') * QuadraticMap.polar Q u v := by rw [h v]

/-- Let `B = polar Q` and `B u u' = 1`. An orthogonal map `g` preserving the line `⟨u⟩` scales `u`
by `B u' (g u)`, and this scalar is inverse to `B u (g u')`. -/
theorem polar_apply_mul_polar_apply_eq_one (hg : g ∈ orthogonalGroup Q) {u u' : M}
    (hu : g u ∈ Submodule.span R {u}) (huu' : QuadraticMap.polar Q u u' = 1) :
    QuadraticMap.polar Q u' (g u) * QuadraticMap.polar Q u (g u') = 1 := by
  calc QuadraticMap.polar Q u' (g u) * QuadraticMap.polar Q u (g u')
      = QuadraticMap.polar Q (QuadraticMap.polar Q u' (g u) • u) (g u') := by
        rw [QuadraticMap.polar_smul_left, smul_eq_mul]
    _ = QuadraticMap.polar Q (g u) (g u') := by
        rw [QuadraticMap.polar_smul_eq_self_of_mem_span_singleton huu' hu]
    _ = 1 := by rw [polar_apply_of_mem_orthogonalGroup hg, huu']

/-- If a linear automorphism `g` maps `u` into the line `⟨u⟩` and `polar Q u u' = 1`, then `g⁻¹`
maps `u` into `⟨u⟩` as well: with `g u = a • u`, the scalar `a` is inverse to
`polar Q (g⁻¹ u) u'`. -/
theorem symm_apply_mem_span_singleton {u u' : M} (hu : g u ∈ Submodule.span R {u})
    (huu' : QuadraticMap.polar Q u u' = 1) : g.symm u ∈ Submodule.span R {u} := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu
  have hz : a • g.symm u = u := by rw [← map_smul, ha, g.symm_apply_apply]
  have ha1 : QuadraticMap.polar Q (g.symm u) u' * a = 1 := by
    simpa [QuadraticMap.polar_smul_left, huu', mul_comm] using
      congrArg (QuadraticMap.polar Q · u') hz
  refine Submodule.mem_span_singleton.mpr ⟨QuadraticMap.polar Q (g.symm u) u', ?_⟩
  calc QuadraticMap.polar Q (g.symm u) u' • u
      = QuadraticMap.polar Q (g.symm u) u' • a • g.symm u := congrArg _ hz.symm
    _ = g.symm u := by rw [smul_smul, ha1, one_smul]

end PolarOrthogonal

section Orthogonal

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M] [Invertible (2 : R)]
  {Q : QuadraticForm R M} {g : M ≃ₗ[R] M}

/-- An orthogonal map is an isometry of the associated bilinear form. -/
theorem isIsometry_associated_of_mem_orthogonalGroup (hg : g ∈ orthogonalGroup Q) :
    BilinForm.IsIsometry (QuadraticMap.associated Q) g.toLinearMap :=
  BilinForm.isIsometry_iff.mpr fun x y ↦ by
    simp only [QuadraticMap.associated_apply, ← map_add, LinearEquiv.coe_toLinearMap,
      map_app_of_mem_orthogonalGroup hg]

/-- An orthogonal map preserves the associated bilinear form. -/
theorem associated_apply_of_mem_orthogonalGroup (hg : g ∈ orthogonalGroup Q) (x y : M) :
    QuadraticMap.associated Q (g x) (g y) = QuadraticMap.associated Q x y :=
  BilinForm.isIsometry_iff.mp (isIsometry_associated_of_mem_orthogonalGroup hg) x y

/-- An orthogonal map mapping `W` onto itself maps the orthogonal complement of `W` onto itself. -/
theorem map_orthogonal_of_mem_orthogonalGroup (hg : g ∈ orthogonalGroup Q) {W : Submodule R M}
    (hW : W.map g.toLinearMap = W) :
    (LinearMap.BilinForm.orthogonal (QuadraticMap.associated Q) W).map g.toLinearMap =
      LinearMap.BilinForm.orthogonal (QuadraticMap.associated Q) W :=
  ((isIsometry_associated_of_mem_orthogonalGroup hg).map_orthogonal g.surjective W).trans
    (by rw [hW])

end Orthogonal

end TauCeti.QuadraticMap
