/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart

/-!
# The standard atlas of projective space

Projective `d`-space over a commutative ring `k` (`TauCeti.CommAlgCat.projSpace k (Fin (d + 1))`)
sends a `k`-algebra `A` to the unimodular vectors in `A^{d+1}` modulo `Aˣ`. Its `i`-th standard
chart is the polynomial ring `k[X₁, …, X_d]` with the point `[X₁ : … : 1 : … : X_d]`, the `1` in
place `i`: the map it gives from `h_{k[X]}` sends `a ∈ A^d` to the point with coordinate `1` in
place `i` and `a` elsewhere. This map is injective, and its image is the open locus where the
`i`-th coordinate is a unit. Over a field some coordinate of a point is a unit, and two points
`[v]`, `[w]` agree exactly where the minors `vₐ w_b - wₐ v_b` vanish, so the `d + 1` standard
charts form an atlas of dimension `d` (`TauCeti.FunctorOfPoints.HasAtlas`).

## Main definitions and results

* `TauCeti.CommAlgCat.projSpace.presheaf k d`: projective `d`-space as a presheaf on the affine
  site of `k`.
* `TauCeti.CommAlgCat.projSpace.stdChart k i`: the `i`-th standard chart, an étale chart of
  dimension `d`; its locus is the locus where the `i`-th coordinate is a unit
  (`TauCeti.CommAlgCat.projSpace.mem_locus_stdChart_obj_iff`).
* `TauCeti.CommAlgCat.projSpace.isSeparated`: projective space is separated.
* `TauCeti.CommAlgCat.projSpace.hasAtlas`: the standard charts form an atlas of dimension `d`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), file
  `src/Lib/Cohomology/PointClass/ProjectiveSpace.lean` (declarations
  `New.Variety.projSpace.stdChart`, `New.Variety.projSpace.hasAtlas`); Apache 2.0, Copyright 2026
  Anthropic, PBC.
-/

public section

open CategoryTheory Opposite TauCeti.FunctorOfPoints

universe u

namespace TauCeti.CommAlgCat.projSpace

variable (k : Type u) [CommRing k] (d : ℕ)

/-- Projective `d`-space over `k` as a presheaf on the affine site `(CommAlgCat k)ᵒᵖ`. -/
abbrev presheaf : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u :=
  unopUnop _ ⋙ projSpace.{u} k (Fin (d + 1))

/-- **Projective space is separated.** Two points `[v]` and `[w]` agree after `φ` exactly when `φ`
kills the minors `vₐ w_b - wₐ v_b`. -/
theorem isSeparated :
    (opOp (_root_.CommAlgCat.{u} k) ⋙ presheaf k d).IsSeparated
      (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat) := by
  refine (Functor.isSeparated_iff).2 fun A x y ↦ ?_
  induction x using projSpace.inductionOn with | h v hv =>
  induction y using projSpace.inductionOn with | h w hw =>
  refine ⟨⨆ (a) (b), Ideal.span {v a * w b - w a * v b}, fun B φ ↦ ?_⟩
  change (projSpace k _).map φ (mk v hv) = (projSpace k _).map φ (mk w hw) ↔ _
  rw [map_mk, map_mk, mk_eq_mk_iff_forall_mul_eq_mul]
  simp [iSup_le_iff, Ideal.span_le, RingHom.mem_ker, sub_eq_zero]

variable {k d}

/-- The `i`-th standard chart of projective `d`-space: the polynomial ring `k[X₁, …, X_d]` with
the point that has coordinate `1` in place `i` and the variables elsewhere. -/
@[expose] noncomputable def stdChart (i : Fin (d + 1)) : EtaleChart (presheaf k d) d where
  R := _root_.CommAlgCat.of k (MvPolynomial (Fin d) k)
  coord := MvPolynomial.X
  etale_aeval := by
    rw [MvPolynomial.aeval_X_left]
    exact RingHom.Etale.of_bijective Function.bijective_id
  pt := affinePoint i MvPolynomial.X
  isOpenImmersion := by
    have hmap : ∀ (A : _root_.CommAlgCat.{u} k)
        (φ : _root_.CommAlgCat.of k (MvPolynomial (Fin d) k) ⟶ A),
        (presheaf k d).map φ.op.op (affinePoint i MvPolynomial.X) =
          affinePoint i (fun j ↦ φ.hom (MvPolynomial.X j)) :=
      fun A φ ↦ map_affinePoint φ i _
    refine ⟨fun X φ ψ h ↦ ?_, (isOpenSubfunctor_iff _).2 fun A x ↦ ?_⟩
    · have h' := affinePoint_injective i ((hmap _ φ.unop).symm.trans (h.trans (hmap _ ψ.unop)))
      exact Quiver.Hom.unop_inj (_root_.CommAlgCat.hom_ext
        (MvPolynomial.algHom_ext fun j ↦ congrFun h' j))
    · change (projSpace k (Fin (d + 1))).obj A at x
      induction x using projSpace.inductionOn with | h v hv =>
      refine ⟨Ideal.span {v i}, fun B φ ↦ ?_⟩
      change (projSpace k _).map φ (mk v hv) ∈ _ ↔ _
      rw [map_mk, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
      change _ ↔ IsUnit ((φ.hom ∘ v) i)
      rw [← exists_affinePoint_eq_mk_iff i (v := φ.hom ∘ v) (by
        rw [Set.range_comp, ← RingHom.coe_coe φ.hom, ← Ideal.map_span, hv, Ideal.map_top])]
      simp only [Subfunctor.range_obj, Set.mem_range]
      refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨_, (hmap _ ψ.unop).symm.trans hψ⟩, fun ⟨a, ha⟩ ↦
        ⟨(_root_.CommAlgCat.ofHom (MvPolynomial.aeval a)).op, (hmap _ _).trans
          (Eq.trans (congrArg _ (funext fun j ↦ by
            change MvPolynomial.aeval a (MvPolynomial.X j) = a j
            exact MvPolynomial.aeval_X a j)) ha)⟩⟩

/-- A point `[v]` lies in the locus of the `i`-th standard chart exactly when its `i`-th
coordinate is a unit. -/
theorem mem_locus_stdChart_obj_iff (i : Fin (d + 1)) {A : _root_.CommAlgCat.{u} k}
    {v : Fin (d + 1) → A} (hv : Ideal.span (Set.range v) = ⊤) :
    mk v hv ∈ (stdChart i).locus.obj (op (op A)) ↔ IsUnit (v i) := by
  rw [EtaleChart.mem_locus_obj_iff, ← exists_affinePoint_eq_mk_iff i hv]
  refine ⟨fun ⟨φ, hφ⟩ ↦
      ⟨fun j ↦ φ.hom ((stdChart i).coord j), (map_affinePoint φ i _).symm.trans hφ⟩,
    fun ⟨a, ha⟩ ↦ ⟨_root_.CommAlgCat.ofHom (MvPolynomial.aeval a), (map_affinePoint _ i _).trans
      (Eq.trans (congrArg _ (funext fun j ↦ by
            change MvPolynomial.aeval a (MvPolynomial.X j) = a j
            exact MvPolynomial.aeval_X a j)) ha)⟩⟩

variable (k d)

/-- **Projective space has an atlas.** The `d + 1` standard charts form an atlas of dimension `d`
of projective `d`-space: over a field some coordinate of a point is a unit. -/
theorem hasAtlas : HasAtlas (presheaf k d) d where
  isSeparated := isSeparated k d
  exists_finite_charts := by
    refine ⟨Set.range stdChart, Set.finite_range _, fun K hK x ↦ ?_⟩
    let := hK.toField
    change (projSpace k (Fin (d + 1))).obj K at x
    induction x using projSpace.inductionOn with | h v hv =>
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      have h0 : Ideal.span (Set.range v) = ⊥ := by
        rw [Ideal.span_eq_bot]
        rintro _ ⟨j, rfl⟩
        exact h j
      exact top_ne_bot (hv.symm.trans h0)
    exact ⟨stdChart i, ⟨i, rfl⟩, (mem_locus_stdChart_obj_iff i hv).2 hi.isUnit⟩

end TauCeti.CommAlgCat.projSpace
