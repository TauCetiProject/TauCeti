/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart.Basic

import TauCeti.LinearAlgebra.Unimodular
import TauCeti.RingTheory.Ideal.Maps

/-!
# The standard atlas of projective space

Projective `d`-space over a commutative ring `k` (`TauCeti.CommAlgCat.projSpace k (Fin (d + 1))`)
sends a `k`-algebra `A` to the unimodular vectors in `A^{d+1}` modulo `Aˣ`. Its `i`-th standard
chart is the polynomial ring `k[X₁, …, X_d]` with the point `[X₁ : … : 1 : … : X_d]`, the `1` in
place `i`: the map it gives from `h_{k[X]}` sends `a ∈ A^d` to the point with coordinate `1` in
place `i` and `a` elsewhere. This map is injective, and its image is the open locus where the
`i`-th coordinate is a unit. Every point with values in a field has a unit coordinate, and two
points `[v]`, `[w]` agree exactly where the minors `vₐ w_b - wₐ v_b` vanish, so the `d + 1`
standard charts form an atlas of dimension `d` (`TauCeti.FunctorOfPoints.HasAtlas`).

## Main definitions and results

* `TauCeti.CommAlgCat.projSpace.presheaf k ι`: projective space indexed by `ι` as a presheaf on
  the affine site of `k`, with `presheaf_map_op` and `inductionOn_presheaf`.
* `TauCeti.CommAlgCat.projSpace.app_map_eq_mk`: homogeneous coordinates of the points of a presheaf
  mapping to projective space are natural in the `k`-algebra.
* `TauCeti.CommAlgCat.projSpace.isSeparated`: projective space indexed by any `ι` is separated;
  the parallel for the functor on rings is `TauCeti.projSpace.exists_ideal_map_eq_map_iff_le_ker`.
* `TauCeti.CommAlgCat.projSpace.affineChart k i`: the `i`-th standard chart, an étale chart of
  dimension `d`, with `affineChart_R`, `affineChart_coord` and `affineChart_pt`; its locus is
  the locus where the `i`-th coordinate is a unit
  (`TauCeti.CommAlgCat.projSpace.mem_locus_affineChart_obj_iff`).
* `TauCeti.CommAlgCat.projSpace.hasAtlas`: the standard charts form an atlas of dimension `d`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), file
  `src/Lib/Cohomology/PointClass/ProjectiveSpace.lean` (declarations
  `New.Variety.projSpace.affineChart`, `New.Variety.projSpace.hasAtlas`); Apache 2.0, Copyright 2026
  Anthropic, PBC.
-/

public section

open CategoryTheory Opposite TauCeti.FunctorOfPoints

universe u v

namespace TauCeti.CommAlgCat.projSpace

variable (k : Type u) [CommRing k]

/-- Projective space indexed by `ι` over `k` as a presheaf on the affine site `(CommAlgCat k)ᵒᵖ`. -/
abbrev presheaf (ι : Type v) : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (max v u) :=
  unopUnop _ ⋙ projSpace.{u} k ι

/-- The presheaf of projective space acts on morphisms as projective space does. -/
@[simp]
lemma presheaf_map_op {ι : Type v} {A : _root_.CommAlgCat.{u} k}
    {Y : (_root_.CommAlgCat.{u} k)ᵒᵖ} (φ : Y ⟶ op A) (x : (projSpace.{u} k ι).obj A) :
    (presheaf k ι).map φ.op x = (projSpace.{u} k ι).map φ.unop x :=
  rfl

/-- Induction principle for points of the presheaf of projective space, whose values are those of
projective space. -/
@[elab_as_elim]
theorem inductionOn_presheaf {ι : Type v} {A : _root_.CommAlgCat.{u} k}
    {motive : (presheaf k ι).obj (op (op A)) → Prop} (x : (presheaf k ι).obj (op (op A)))
    (h : ∀ (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤), motive (mk v hv)) : motive x :=
  inductionOn x h

variable {k} in
/-- For a map `i : X ⟶ ℙ^ι`, the point `X(κ)(y)` of a point `y` with coordinates `w` has coordinates
`κ ∘ w`. -/
theorem app_map_eq_mk {ι : Type v} {X : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (max v u)}
    (i : X ⟶ presheaf k ι) {A B : _root_.CommAlgCat.{u} k} (κ : A ⟶ B) {y : X.obj (op (op A))}
    {w : ι → A} (hw : Ideal.span (Set.range w) = ⊤) (hy : i.app _ y = mk w hw)
    (hκw : Ideal.span (Set.range (κ.hom ∘ w)) = ⊤) :
    i.app _ (X.map κ.op.op y) = mk (κ.hom ∘ w) hκw :=
  (NatTrans.naturality_apply i _ y).trans ((congrArg _ hy).trans (map_mk κ w hw))

/-- **Projective space is separated.** Two points `[v]` and `[w]` agree after `φ` exactly when `φ`
kills the minors `vₐ w_b - wₐ v_b`. -/
theorem isSeparated (ι : Type v) :
    (projSpace.{u} k ι).IsSeparated (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat) := by
  refine Functor.isSeparated_iff.2 fun A x y ↦ ?_
  induction x using inductionOn with | h v hv =>
  induction y using inductionOn with | h w hw =>
  refine ⟨⨆ (a) (b), Ideal.span {v a * w b - w a * v b}, fun B φ ↦ ?_⟩
  rw [map_mk, map_mk, mk_eq_mk_iff_forall_mul_eq_mul]
  simp [iSup_le_iff, Ideal.span_le, RingHom.mem_ker, sub_eq_zero]

variable {k} {d : ℕ}

/-- The points that come from the point `[X₁ : … : 1 : … : X_d]` over the polynomial ring are the
affine points at `i`. -/
private lemma exists_map_affinePoint_X_eq_iff (i : Fin (d + 1)) {A : _root_.CommAlgCat.{u} k}
    (x : (projSpace.{u} k (Fin (d + 1))).obj A) :
    (∃ φ : _root_.CommAlgCat.of k (MvPolynomial (Fin d) k) ⟶ A,
      (projSpace.{u} k (Fin (d + 1))).map φ (affinePoint i MvPolynomial.X) = x) ↔
      ∃ a, affinePoint i a = x := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨_, (map_affinePoint φ i _).symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨_root_.CommAlgCat.ofHom (MvPolynomial.aeval a), ?_⟩
    rw [map_affinePoint, affinePoint_inj]
    ext j
    simp

/-- The `i`-th standard chart of projective `d`-space: the polynomial ring `k[X₁, …, X_d]` with
the point that has coordinate `1` in place `i` and the variables elsewhere. -/
@[expose] noncomputable def affineChart (i : Fin (d + 1)) :
    EtaleChart (presheaf k (Fin (d + 1))) d where
  R := _root_.CommAlgCat.of k (MvPolynomial (Fin d) k)
  coord := MvPolynomial.X
  etale_aeval := by
    rw [MvPolynomial.aeval_X_left]
    exact RingHom.Etale.of_bijective Function.bijective_id
  pt := affinePoint i MvPolynomial.X
  isOpenImmersion := by
    refine ⟨fun X φ ψ h ↦ ?_, (isOpenSubfunctor_iff _).2 fun A x ↦ ?_⟩
    · -- `h` compares `(presheaf k _).map φ.op` and `(presheaf k _).map ψ.op` at the chart point,
      -- which are `(projSpace k _).map φ.unop` and `(projSpace k _).map ψ.unop` by definition.
      have h' : affinePoint i _ = affinePoint i _ :=
        (map_affinePoint φ.unop i _).symm.trans (h.trans (map_affinePoint ψ.unop i _))
      rw [affinePoint_inj] at h'
      exact Quiver.Hom.unop_inj (_root_.CommAlgCat.hom_ext
        (MvPolynomial.algHom_ext fun j ↦ congrFun h' j))
    · induction x using inductionOn_presheaf with | h v hv =>
      refine ⟨Ideal.span {v i}, fun B φ ↦ ?_⟩
      rw [presheaf_map_op, map_mk, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_eq_top]
      refine Iff.trans ?_ (exists_affinePoint_eq_mk_iff i (v := φ.hom ∘ v)
        (Ideal.span_range_comp_eq_top φ.hom.toRingHom hv))
      rw [← exists_map_affinePoint_X_eq_iff]
      -- Membership in the range of the chart's Yoneda map is, by definition, the existence of a
      -- `ψ` sending the chart point to the given point.
      exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ.unop, hψ⟩, fun ⟨ψ, hψ⟩ ↦ ⟨ψ.op, hψ⟩⟩

/-- The algebra of the `i`-th standard chart is the polynomial ring in `d` variables. -/
@[simp]
lemma affineChart_R (i : Fin (d + 1)) :
    (affineChart (k := k) i).R = _root_.CommAlgCat.of k (MvPolynomial (Fin d) k) :=
  rfl

/-- The coordinates of the `i`-th standard chart are the variables. -/
@[simp]
lemma affineChart_coord (i : Fin (d + 1)) : (affineChart (k := k) i).coord = MvPolynomial.X :=
  rfl

/-- The point of the `i`-th standard chart has coordinate `1` in place `i` and the variables
elsewhere. -/
@[simp]
lemma affineChart_pt (i : Fin (d + 1)) :
    (affineChart (k := k) i).pt = affinePoint i MvPolynomial.X :=
  rfl

/-- A point `[v]` lies in the locus of the `i`-th standard chart exactly when its `i`-th
coordinate is a unit. -/
theorem mem_locus_affineChart_obj_iff (i : Fin (d + 1)) {A : _root_.CommAlgCat.{u} k}
    {v : Fin (d + 1) → A} (hv : Ideal.span (Set.range v) = ⊤) :
    mk v hv ∈ (affineChart i).locus.obj (op (op A)) ↔ IsUnit (v i) := by
  rw [EtaleChart.mem_locus_obj_iff, ← exists_affinePoint_eq_mk_iff i hv]
  simp only [presheaf_map_op, Quiver.Hom.unop_op, affineChart_pt]
  exact exists_map_affinePoint_X_eq_iff i _

variable (k d)

/-- **Projective space has an atlas.** The `d + 1` standard charts form an atlas of dimension `d`
of projective `d`-space: every point with values in a field has a unit coordinate. -/
theorem hasAtlas : HasAtlas (presheaf k (Fin (d + 1))) d where
  isSeparated := isSeparated k _
  exists_finite_charts := by
    refine ⟨Set.range affineChart, Set.finite_range _, fun K hK x ↦ ?_⟩
    let := hK.toField
    induction x using inductionOn_presheaf with | h v hv =>
    obtain ⟨i, hi⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.mp
      (TauCeti.Module.isUnimodular_pi_iff_span_range_eq_top.mpr hv)
    exact ⟨affineChart i, ⟨i, rfl⟩, (mem_locus_affineChart_obj_iff i hv).2 hi⟩

end TauCeti.CommAlgCat.projSpace
