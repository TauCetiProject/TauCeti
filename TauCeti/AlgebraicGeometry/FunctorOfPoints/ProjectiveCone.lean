/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
public import TauCeti.Algebra.Category.CommAlgCat.ProjectiveSpace
public import TauCeti.RingTheory.NoetherNormalization.AffineChart
public import TauCeti.RingTheory.NoetherNormalization.Constant

/-!
# Points on the cone of a point of a projectively embedded functor

Let `i : X ⟶ ℙ^N` be a map from a presheaf `X` on the affine site of a field `k` to projective
space, injective on points and with closed image, and let `η` be a point of `X` over a field `K`
with homogeneous coordinates `g` (`i η = [g]`).

## Main statements

* `exists_app_eq_mk_coneAffineChart`: the universal point of the affine chart `X j = 1` of the
  cone of `g` (`TauCeti.ConeAffineChart`) comes from a point of `X`, by closedness, as its
  specialization to `g` is injective and lands in the image of `i`.
* `exists_app_eq_mk_of_liesOnCone`: hence every unimodular tuple `w` over a nontrivial `C` on the
  cone of `g` (`TauCeti.LiesOnCone`) with a unit entry is `i x` for a point `x` of `X`.
* `exists_isHomogeneous_mem_of_isOpenSubfunctor`: if `η` lies in an open subfunctor `V`, some
  homogeneous polynomial `P` with `P(g) ≠ 0` has the property that every unimodular `w` on the
  cone of `g` at which `P` is a unit is `i x` for a point `x` of `V`.
* `exists_app_eq_algebraMap_of_liesOnCone`: over an algebraically closed `k`, a map `X ⟶ 𝔸¹`
  takes one value `c ∈ k` at every point whose coordinates lie on the cone of `g` and have a unit
  entry (from `TauCeti.exists_eq_algebraMap_of_liesOnCone`).

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/Cohomology/PointClass/NoetherNormalization.lean`: declarations
  `New.Variety.IsCoordsWithUnit.exists_universal_chart`,
  `New.Variety.IsCoordsWithUnit.exists_mem_open_of_isUnit` and
  `New.Variety.IsCoordsWithUnit.exists_app_eq_algebraMap_of_isHomogeneousSolution`, restated for a
  map to projective space with closed image in place of a line bundle.
-/

public section

open CategoryTheory Opposite TauCeti.CommAlgCat

universe u

namespace TauCeti.FunctorOfPoints

variable {k : Type u} [Field k] {X : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {N : ℕ}

section Coordinates

variable (i : X ⟶ unopUnop _ ⋙ projSpace.{u} k (Fin (N + 1)))

/-- The point `X(κ)(y)` of a point `y` with coordinates `w` has coordinates `κ ∘ w`. -/
theorem app_map_eq_mk {A B : _root_.CommAlgCat.{u} k} (κ : A ⟶ B) {y : X.obj (op (op A))}
    {w : Fin (N + 1) → A} (hw : Ideal.span (Set.range w) = ⊤)
    (hy : i.app _ y = projSpace.mk w hw) (hκw : Ideal.span (Set.range (κ.hom ∘ w)) = ⊤) :
    i.app _ (X.map κ.op.op y) = projSpace.mk (κ.hom ∘ w) hκw :=
  (NatTrans.naturality_apply i _ y).trans ((congrArg _ hy).trans (projSpace.map_mk κ w hw))

end Coordinates

/-- The image of a unimodular tuple under a map of algebras is unimodular. -/
theorem span_range_comp_eq_top {A B : _root_.CommAlgCat.{u} k} (f : A ⟶ B) {w : Fin (N + 1) → A}
    (hw : Ideal.span (Set.range w) = ⊤) : Ideal.span (Set.range (f.hom ∘ w)) = ⊤ := by
  rw [Set.range_comp, ← RingHom.coe_coe f.hom, ← Ideal.map_span]
  exact (congrArg (Ideal.map (f.hom : A →+* B)) hw).trans (Ideal.map_top _)

omit [Field k] in
/-- A unimodular tuple over a field has a unit entry. -/
theorem exists_isUnit_of_span_eq_top {K : Type*} [Field K] {g : Fin (N + 1) → K}
    (hg : Ideal.span (Set.range g) = ⊤) : ∃ j, IsUnit (g j) := by
  by_contra! h
  refine bot_ne_top ((Ideal.span_eq_bot.2 ?_).symm.trans hg)
  rintro _ ⟨j, rfl⟩
  exact not_not.1 fun hj ↦ h j (Ne.isUnit hj)

/-- The universal coordinates of the affine chart `X j = 1` of the cone of `g` are unimodular. -/
theorem span_range_coneAffineChart_coord {K : Type u} [Field K] [Algebra k K]
    {g : Fin (N + 1) → K} {j : Fin (N + 1)} (hj : IsUnit (g j)) :
    Ideal.span (Set.range (ConeAffineChart.coord (k := k) g hj)) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j, rfl⟩)
    (by rw [ConeAffineChart.coord_self]; exact isUnit_one)

/-- The specialization of the universal point of the affine chart `X j = 1` of the cone of `g`
to a tuple `w` on the cone with `w j` a unit is `[w]`. -/
theorem projSpace_map_specialize_mk {K : Type u} [Field K] [Algebra k K]
    {g : Fin (N + 1) → K} {j : Fin (N + 1)} (hj : IsUnit (g j)) {C : _root_.CommAlgCat.{u} k}
    {w : Fin (N + 1) → C} (hw : Ideal.span (Set.range w) = ⊤) (hcone : LiesOnCone k g w)
    (hwj : IsUnit (w j)) :
    (projSpace.{u} k (Fin (N + 1))).map
      (_root_.CommAlgCat.ofHom (ConeAffineChart.specialize hj hcone hwj))
      (projSpace.mk (A := _root_.CommAlgCat.of k (ConeAffineChart k g hj)) _
        (span_range_coneAffineChart_coord hj)) = projSpace.mk w hw :=
  (projSpace.map_mk _ _ _).trans (projSpace.mk_eq_mk_iff_exists_units.2
    ⟨hwj.unit, ConeAffineChart.smul_specialize_coord hj hcone hwj⟩)

variable {i : X ⟶ unopUnop _ ⋙ projSpace.{u} k (Fin (N + 1))}

/-- **The universal point of a cone chart lies on `X`.** Let `i : X ⟶ ℙ^N` have closed image and
let `η` be a point over a field with `i η = [g]`. For `g j ≠ 0`, the universal point of the affine
chart `X j = 1` of the cone of `g` is `i y` for a point `y` of `X`: its specialization to `g` is
injective and lands in the image of `i`. -/
theorem exists_app_eq_mk_coneAffineChart (hcl : IsClosedSubfunctor (Subfunctor.range i))
    {K : Type u} [Field K] [Algebra k K] {g : Fin (N + 1) → K} {hg : Ideal.span (Set.range g) = ⊤}
    {η : X.obj (op (op (_root_.CommAlgCat.of k K)))}
    (hη : i.app _ η = projSpace.mk (A := _root_.CommAlgCat.of k K) g hg) {j : Fin (N + 1)}
    (hj : IsUnit (g j)) :
    ∃ y : X.obj (op (op (_root_.CommAlgCat.of k (ConeAffineChart k g hj)))),
      i.app _ y = projSpace.mk (A := _root_.CommAlgCat.of k (ConeAffineChart k g hj)) _
        (span_range_coneAffineChart_coord hj) := by
  let D := _root_.CommAlgCat.of k (ConeAffineChart k g hj)
  let pD : (projSpace.{u} k (Fin (N + 1))).obj D :=
    projSpace.mk (A := D) _ (span_range_coneAffineChart_coord hj)
  let ψ : D ⟶ _root_.CommAlgCat.of k K :=
    _root_.CommAlgCat.ofHom (ConeAffineChart.specialize hj (liesOnCone_refl g) hj)
  have hψ : (projSpace.{u} k (Fin (N + 1))).map ψ pD = i.app _ η :=
    (projSpace_map_specialize_mk (k := k) (C := _root_.CommAlgCat.of k K) (w := g) hj hg
      (liesOnCone_refl g) hj).trans hη.symm
  obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff _).1 hcl D pD
  have hI0 : ∀ a ∈ I, a = 0 := fun a ha ↦ ConeAffineChart.specialize_self_injective hj
    (((hI _ ψ).1 ⟨η, hψ.symm⟩ a ha).trans (map_zero _).symm)
  have h := (hI D (𝟙 D)).2 fun a ha ↦ by rw [hI0 a ha, map_zero]
  simpa using h

/-- **Cone points lie on `X`.** Let `i : X ⟶ ℙ^N` have closed image and let `η` be a point over a
field with `i η = [g]`. A unimodular tuple `w` over a nontrivial `C` on the cone of `g` with a unit
entry is `i x` for a point `x` of `X`. -/
theorem exists_app_eq_mk_of_liesOnCone (hcl : IsClosedSubfunctor (Subfunctor.range i))
    {K : Type u} [Field K] [Algebra k K] {g : Fin (N + 1) → K} {hg : Ideal.span (Set.range g) = ⊤}
    {η : X.obj (op (op (_root_.CommAlgCat.of k K)))}
    (hη : i.app _ η = projSpace.mk (A := _root_.CommAlgCat.of k K) g hg)
    {C : _root_.CommAlgCat.{u} k} [Nontrivial C] {w : Fin (N + 1) → C}
    (hw : Ideal.span (Set.range w) = ⊤) (hcone : LiesOnCone k g w) {j : Fin (N + 1)}
    (hwj : IsUnit (w j)) : ∃ x : X.obj (op (op C)), i.app _ x = projSpace.mk w hw := by
  have hj : IsUnit (g j) := (hcone.ne_zero_of_isUnit hwj).isUnit
  obtain ⟨y, hy⟩ := exists_app_eq_mk_coneAffineChart hcl hη hj
  refine ⟨X.map (_root_.CommAlgCat.ofHom (ConeAffineChart.specialize hj hcone hwj)).op.op y, ?_⟩
  rw [NatTrans.naturality_apply, hy]
  exact projSpace_map_specialize_mk hj hw hcone hwj

/-- **Open subfunctors near a point on a cone.** Let `i : X ⟶ ℙ^N` be injective on points with
closed image, and let `x ∈ V(K)` for an open subfunctor `V` of `X` and a field `K`, with
`i x = [g]`. Then there is a homogeneous polynomial `P` with `P(g) ≠ 0` such that every unimodular
`w` on the cone of `g` at which `P` is a unit is `i z` for some point `z` of `V`. -/
theorem exists_isHomogeneous_mem_of_isOpenSubfunctor
    (hi : ∀ A, Function.Injective (i.app A)) (hcl : IsClosedSubfunctor (Subfunctor.range i))
    {V : Subfunctor X} (hV : IsOpenSubfunctor V) {K : Type u} [Field K] [Algebra k K]
    {g : Fin (N + 1) → K} (hg : Ideal.span (Set.range g) = ⊤)
    {x : X.obj (op (op (_root_.CommAlgCat.of k K)))}
    (hx : i.app _ x = projSpace.mk (A := _root_.CommAlgCat.of k K) g hg)
    (hxV : x ∈ V.obj (op (op (_root_.CommAlgCat.of k K)))) :
    ∃ (P : MvPolynomial (Fin (N + 1)) k) (n : ℕ),
      P.IsHomogeneous n ∧ MvPolynomial.aeval g P ≠ 0 ∧
      ∀ (C : _root_.CommAlgCat.{u} k) (w : Fin (N + 1) → C) (hw : Ideal.span (Set.range w) = ⊤),
        LiesOnCone k g w → IsUnit (MvPolynomial.aeval w P) →
          ∃ z ∈ V.obj (op (op C)), i.app _ z = projSpace.mk w hw := by
  obtain ⟨j, hj⟩ := exists_isUnit_of_span_eq_top hg
  obtain ⟨y, hy⟩ := exists_app_eq_mk_coneAffineChart hcl hx hj
  let D := _root_.CommAlgCat.of k (ConeAffineChart k g hj)
  let ψ : D ⟶ _root_.CommAlgCat.of k K :=
    _root_.CommAlgCat.ofHom (ConeAffineChart.specialize hj (liesOnCone_refl g) hj)
  -- The specialization of `y` along `ψ` is `x`, so it lies in `V`: some `b` in the ideal of `V`
  -- at `y` does not vanish at `g`.
  have hyx : X.map ψ.op.op y = x := hi _ <| by
    rw [NatTrans.naturality_apply, hy, hx]
    exact projSpace_map_specialize_mk (k := k) (C := _root_.CommAlgCat.of k K) (w := g) hj hg
      (liesOnCone_refl g) hj
  obtain ⟨J, hJ⟩ := (isOpenSubfunctor_iff _).1 hV D y
  obtain ⟨b, hbJ, hb⟩ : ∃ b ∈ J, ψ.hom b ≠ 0 := by
    by_contra! h
    have hJψ := (hJ _ ψ).1 (hyx ▸ hxV)
    refine top_ne_bot (hJψ.symm.trans (le_bot_iff.1 (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_)))
    exact h a ha
  obtain ⟨P, n, hP, hPg, hspread⟩ := ConeAffineChart.exists_homogeneous_isUnit_specialize hj
    (b := b) fun h0 ↦ hb (by rw [h0, map_zero])
  refine ⟨P, n, hP, hPg, fun C w hw hcone hPw ↦ ?_⟩
  obtain ⟨hwj, hbw⟩ := hspread hcone hPw
  let φ : D ⟶ C := _root_.CommAlgCat.ofHom (ConeAffineChart.specialize hj hcone hwj)
  refine ⟨X.map φ.op.op y, (hJ C φ).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hbJ)
    hbw), ?_⟩
  rw [NatTrans.naturality_apply, hy]
  exact projSpace_map_specialize_mk hj hw hcone hwj

/-- Reindexing a tuple on the cone of `g` along `e` gives a tuple on the cone of `g ∘ e`. -/
theorem _root_.TauCeti.LiesOnCone.comp {ι ι' A B : Type*} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] {g : ι → A} {w : ι → B} (h : LiesOnCone k g w) (e : ι' → ι) :
    LiesOnCone k (g ∘ e) (w ∘ e) := by
  refine liesOnCone_iff.2 fun P n hP hg ↦ ?_
  rw [← MvPolynomial.aeval_rename] at hg ⊢
  exact liesOnCone_iff.1 h _ n hP.rename_isHomogeneous hg

variable (i) in
/-- The value of `f : X ⟶ 𝔸¹` at the point of `X` with coordinates `w`, if there is one, and `0`
otherwise. -/
noncomputable def coneValue (f : X ⟶ affineLine k) (C : Type u) [CommRing C] [Algebra k C]
    (w : Fin (N + 1) → C) : C := by
  classical
  exact if h : ∃ (hw : Ideal.span (Set.range w) = ⊤)
      (x : X.obj (op (op (_root_.CommAlgCat.of k C)))),
      i.app _ x = projSpace.mk (A := _root_.CommAlgCat.of k C) w hw
    then f.app _ h.choose_spec.choose else 0

/-- For `i` injective on points, `coneValue i f C w` is the value of `f` at the point with
coordinates `w`. -/
theorem coneValue_eq (hi : ∀ A, Function.Injective (i.app A)) (f : X ⟶ affineLine k)
    {C : _root_.CommAlgCat.{u} k} (x : X.obj (op (op C))) (w : Fin (N + 1) → C)
    (hw : Ideal.span (Set.range w) = ⊤) (hx : i.app _ x = projSpace.mk w hw) :
    coneValue i f C w = f.app _ x := by
  have h : ∃ (hw : Ideal.span (Set.range w) = ⊤)
      (x : X.obj (op (op (_root_.CommAlgCat.of k C)))),
      i.app _ x = projSpace.mk (A := _root_.CommAlgCat.of k C) w hw := ⟨hw, x, hx⟩
  rw [coneValue, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg (f.app _) (hi _ (h.choose_spec.choose_spec.trans hx.symm))

variable [IsAlgClosed k] in
/-- **Maps to the affine line are constant on a cone.** With `i` and `η` as in
`exists_app_eq_mk_of_liesOnCone` and `k` algebraically closed, a map `f : X ⟶ 𝔸¹` takes one value
`c ∈ k` at every point over a nontrivial `C` whose coordinates lie on the cone of `g` and have a
unit entry. -/
theorem exists_app_eq_algebraMap_of_liesOnCone (hi : ∀ A, Function.Injective (i.app A))
    (hcl : IsClosedSubfunctor (Subfunctor.range i)) {K : Type u} [Field K] [Algebra k K]
    {g : Fin (N + 1) → K} {hg : Ideal.span (Set.range g) = ⊤}
    {η : X.obj (op (op (_root_.CommAlgCat.of k K)))}
    (hη : i.app _ η = projSpace.mk (A := _root_.CommAlgCat.of k K) g hg)
    (f : X ⟶ affineLine k) :
    ∃ c : k, ∀ (C : _root_.CommAlgCat.{u} k) (x : X.obj (op (op C))) (w : Fin (N + 1) → C)
      (hw : Ideal.span (Set.range w) = ⊤), i.app _ x = projSpace.mk w hw → LiesOnCone k g w →
      (∃ j, IsUnit (w j)) → f.app _ x = algebraMap k C c := by
  -- On a nontrivial `C`, a tuple on the cone with a unit entry comes from a point of `X`.
  have hex (C : _root_.CommAlgCat.{u} k) [Nontrivial C] (w : Fin (N + 1) → C)
      (hcone : LiesOnCone k g w) (hwu : ∃ j, IsUnit (w j)) :
      ∃ (hw : Ideal.span (Set.range w) = ⊤) (x : X.obj (op (op C))),
        i.app _ x = projSpace.mk w hw := by
    obtain ⟨j, hj⟩ := hwu
    have hw : Ideal.span (Set.range w) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j, rfl⟩) hj
    exact ⟨hw, exists_app_eq_mk_of_liesOnCone hcl hη hw hcone hj⟩
  -- `exists_eq_algebraMap_of_liesOnCone` wants an index type in `Type u`.
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_liesOnCone (k := k) (g := g ∘ ULift.down.{u})
    (fun C _ _ w ↦ coneValue i f C (w ∘ ULift.up))
    (fun {C D} _ _ _ _ φ w hcone hwu ↦ by
      rcases subsingleton_or_nontrivial D with hD | hD
      · exact Subsingleton.elim _ _
      have : Nontrivial C := φ.toRingHom.domain_nontrivial
      obtain ⟨j, hj⟩ := hwu
      obtain ⟨hw, x, hx⟩ := hex (.of k C) (w ∘ ULift.up) (hcone.comp ULift.up) ⟨j.down, hj⟩
      let φ' : _root_.CommAlgCat.of k C ⟶ _root_.CommAlgCat.of k D := _root_.CommAlgCat.ofHom φ
      -- unfold the reindexing through `ULift` and the coercion of `φ'` to `φ`
      change coneValue i f D (φ' ∘ (w ∘ ULift.up)) = φ (coneValue i f C (w ∘ ULift.up))
      rw [coneValue_eq hi f (C := .of k C) x _ hw hx, coneValue_eq hi f (C := .of k D) _ _ _
        (app_map_eq_mk i φ' hw hx (span_range_comp_eq_top φ' hw))]
      exact NatTrans.naturality_apply f φ'.op.op x)
    (fun {C} _ _ a w ha hcone hwu ↦ by
      rcases subsingleton_or_nontrivial C with hC | hC
      · exact Subsingleton.elim _ _
      obtain ⟨j, hj⟩ := hwu
      obtain ⟨hw, x, hx⟩ := hex (.of k C) (w ∘ ULift.up) (hcone.comp ULift.up) ⟨j.down, hj⟩
      have haw : Ideal.span (Set.range (a • (w ∘ ULift.up))) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j.down, rfl⟩) (ha.mul hj)
      have hax : i.app _ x = projSpace.mk (A := _root_.CommAlgCat.of k C) (a • (w ∘ ULift.up))
          haw :=
        hx.trans (projSpace.mk_eq_mk_iff_exists_units.2 ⟨ha.unit, by
          rw [Units.smul_def, IsUnit.unit_spec]⟩)
      -- unfold the reindexing through `ULift`
      change coneValue i f C (a • (w ∘ ULift.up)) = coneValue i f C (w ∘ ULift.up)
      rw [coneValue_eq hi f (C := .of k C) x _ hw hx, coneValue_eq hi f (C := .of k C) x _ _ hax])
  refine ⟨c, fun C x w hw hx hcone hwu ↦ ?_⟩
  rw [← coneValue_eq hi f x w hw hx]
  obtain ⟨j, hj⟩ := hwu
  exact hc (w ∘ ULift.down) (hcone.comp ULift.down) ⟨ULift.up j, hj⟩

end TauCeti.FunctorOfPoints
