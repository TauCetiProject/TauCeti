/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses.RestrictsTo
public import TauCeti.NumberTheory.NumberField.Global.Places.Under
import TauCeti.AlgebraicGeometry.Scheme.OverPoints.BaseChange
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic

/-!
# Selmer sections and their localisation maps

Let `X` be a geometrically connected, quasi-compact and quasi-separated scheme over a number field
`k`. A class `c ∈ Sect(X/k)` of Galois sections is *Selmer* if at every place `v` of `k`, finite or
infinite, its restriction to `Sect(X_{k_v}/k_v)` is the class of a point of `X(k_v)`. The Selmer
classes form the set

`TauCeti.FiniteEtaleScheme.SectionClasses.selmerSections : Set (Sect(X/k))`,

often written `Sec^Sel(X/k)`. It contains the classes of the rational points of `X`.

The local condition is `∃ a ∈ X(k_v), c.RestrictsTo a`, for the predicate
`TauCeti.FiniteEtaleScheme.SectionClasses.RestrictsTo`, which involves no embedding of algebraic
closures and no geometric point of `X_{k_v}`. For every choice of these data for which the
restriction map `res_v : Sect(X/k) → Sect(X_{k_v}/k_v)` is defined, it says that `res_v c` lies in
the image of the section map of `X_{k_v}`
(`TauCeti.FiniteEtaleScheme.SectionClasses.mem_selmerSections_iff_restrict_mem_range`). In
particular the Selmer sections, and the localisation maps below, do not depend on these choices.

The localisation of a Selmer section `c` at `v` is a point `loc c v ∈ X(k_v)` to which `c`
restricts. If the map of geometric fundamental groups from `X_{k_v}` to `X` is bijective and the
section map of `X_{k_v}` is injective, for instance for a smooth projective curve of genus at least
one and a finite place `v`, there is only one such point
(`TauCeti.FiniteEtaleScheme.SectionClasses.subsingleton_setOf_restrictsTo`), and `loc` is the
localisation map `loc_v : Sec^Sel(X/k) → X(k_v)`. Injectivity fails in general at real places. The
results that identify the value of `loc` for a rational point, under a morphism `f` or under an
extension `l/k` assume only that the class being localised, that is `c`, `f_* c` or the restriction
of `c` to `l`, restricts to at most one point over the completion in question. Independence of the
base point holds without such an assumption.

## Main definitions

* `TauCeti.FiniteEtaleScheme.SectionClasses.selmerSections`: the set `Sec^Sel(X/k)`.
* `TauCeti.FiniteEtaleScheme.SectionClasses.loc`: the localisation of a Selmer section at a place.

## Main results

* `TauCeti.FiniteEtaleScheme.SectionClasses.sectionClass_mem_selmerSections`,
  `TauCeti.FiniteEtaleScheme.SectionClasses.loc_sectionClass`: rational points are Selmer, and
  localise to themselves.
* `TauCeti.FiniteEtaleScheme.SectionClasses.map_mem_selmerSections`,
  `TauCeti.FiniteEtaleScheme.SectionClasses.loc_map`: functoriality in `X`.
* `TauCeti.FiniteEtaleScheme.SectionClasses.restrict_eq_sectionClass_loc`,
  `TauCeti.FiniteEtaleScheme.SectionClasses.eq_loc`: `res_v c = κ(loc c v)`, and `loc c v` is the
  only point to which `c` restricts, if there is at most one.
* `TauCeti.FiniteEtaleScheme.SectionClasses.baseChange_mem_selmerSections`,
  `TauCeti.FiniteEtaleScheme.SectionClasses.loc_baseChange`: restriction to a number field that is
  an extension of `k`.
* `TauCeti.FiniteEtaleScheme.SectionClasses.selmerSections_eq_empty`: if `X(k_v)` is empty for some
  place `v`, also a real one, there are no Selmer sections.
* `TauCeti.FiniteEtaleScheme.SectionClasses.selmerSections_eq_range_of_surjective`: if every class
  of Galois sections comes from a rational point, the Selmer sections are the classes of rational
  points.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Definition 1.1 and §1.
-/

public section

open CategoryTheory AlgebraicGeometry GroupExtension NumberField
open TauCeti.GlobalNumberFields (Place)
open TauCeti.GlobalNumberFields.Place (completionMap)
open TauCeti.SchemePointTopology (Points mapAlgHom mapAlgHom_val pointsBaseChangeEquiv
  pointsBaseChangeEquiv_symm_apply_val_comp)

universe u

namespace TauCeti.FiniteEtaleScheme.SectionClasses

variable {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {k K : Type u} [Field k] [NumberField k] [Field K] [IsSepClosed K] [Algebra k K]
  [Algebra.IsAlgebraic k K] {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  {p : X ⟶ Spec (.of k)} [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K))]
  {x : Spec (.of Ω) ⟶ Limits.pullback p (Spec.algebraMap k K)} {x' : Spec (.of Ω) ⟶ X}
  {y : Spec (.of Ω) ⟶ Spec (.of k)}
  {hx : x ≫ Limits.pullback.fst p (Spec.algebraMap k K) = x'} {hy : x' ≫ p = y}

variable (p hx hy) in
/-- **The Selmer sections** `Sec^Sel(X/k)`: the classes of Galois sections of `X` over a number
field `k` that restrict to a point of `X(k_v)` at every place `v` of `k`, the infinite places
included. -/
def selmerSections : Set (SectionClasses p hx hy) :=
  {c | ∀ v : Place k, ∃ a : Points (R := v.Completion) p, RestrictsTo c a}

/-- A class is Selmer if and only if it restricts to a point of `X(k_v)` at every place `v`. -/
theorem mem_selmerSections_iff {c : SectionClasses p hx hy} :
    c ∈ selmerSections p hx hy ↔
      ∀ v : Place k, ∃ a : Points (R := v.Completion) p, RestrictsTo c a :=
  Iff.rfl

/-- **Selmer sections and the restriction maps.** For each place `v` let `X_v` be the base change of
`X` to `k_v`, and choose a separably closed algebraic extension `K_v` of `k_v`, a geometric point of
`(X_v)_{K_v}` and an embedding `K → K_v` over `k`, such that the map of geometric fundamental groups
`π₁((X_v)_{K_v}) → π₁(X_K)` is bijective. Then `c` is Selmer if and only if for every `v` its
restriction to `k_v` lies in the image of the section map of `X_v`. As the left side does not
involve the choices, the right side does not depend on them. -/
theorem mem_selmerSections_iff_restrict_mem_range {Ω' K' : Place k → Type u} [∀ v, Field (Ω' v)]
    [∀ v, IsSepClosed (Ω' v)] [∀ v, Field (K' v)] [∀ v, IsSepClosed (K' v)]
    [∀ v : Place k, Algebra v.Completion (K' v)]
    [∀ v : Place k, Algebra.IsAlgebraic v.Completion (K' v)]
    {X' : Place k → Scheme.{u}} [∀ v, CompactSpace (X' v)] [∀ v, QuasiSeparatedSpace (X' v)]
    {p' : ∀ v : Place k, X' v ⟶ Spec (.of v.Completion)}
    [∀ v : Place k,
      ConnectedSpace ↥(Limits.pullback (p' v) (Spec.algebraMap v.Completion (K' v)))]
    {g : ∀ v, X' v ⟶ X} (sq : ∀ v, IsPullback (g v) (p' v) p (Spec.algebraMap k v.Completion))
    (w : ∀ v : Place k,
      Spec (.of (Ω' v)) ⟶ Limits.pullback (p' v) (Spec.algebraMap v.Completion (K' v)))
    (ι : ∀ v, K →+* K' v)
    (hι : ∀ v : Place k, (ι v).comp (algebraMap k K) =
      (algebraMap v.Completion (K' v)).comp (algebraMap k v.Completion))
    (H : ∀ v, Function.Bijective
      (mapAutFiber (geometricMap (sq v).w (ι v) (hι v)) (x := w v) rfl))
    (c : SectionClasses p hx hy) :
    c ∈ selmerSections p hx hy ↔ ∀ v : Place k,
      restrict (w := w v) rfl rfl (sq v).w (ι v) (hι v) rfl (H v) c ∈
        Set.range fun a : {a : Spec (.of v.Completion) ⟶ X' v // a ≫ p' v = 𝟙 _} ↦
          sectionClass (p' v) (x := w v) rfl rfl a.val a.property :=
  forall_congr' fun v ↦
    exists_restrictsTo_iff_restrict_mem_range rfl rfl (sq v) (ι v) (hι v) rfl (H v) c

/-- **The class of a rational point is Selmer.** -/
@[simp]
theorem sectionClass_mem_selmerSections (a : Spec (.of k) ⟶ X) (ha : a ≫ p = 𝟙 _) :
    sectionClass p hx hy a ha ∈ selmerSections p hx hy := fun v ↦
  have hb := mapAlgHom_val (Algebra.ofId k v.Completion)
    (⟨a, by rw [ha, Spec.algebraMap_self]⟩ : Points (R := k) p)
  ⟨_, sectionClass_restrictsTo a ha hb.symm⟩

/-- **A local obstruction**: if `X` has no point over the completion of `k` at some place, which may
be a real place, then `X` has no Selmer sections. -/
theorem selmerSections_eq_empty (v : Place k) [IsEmpty (Points (R := v.Completion) p)] :
    selmerSections p hx hy = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hc ↦ isEmptyElim (hc v).choose

/-- If every class of Galois sections of `X` is the class of a rational point, as the section
conjecture predicts for smooth projective curves of genus at least two, then the Selmer sections
are the classes of the rational points. -/
theorem selmerSections_eq_range_of_surjective
    (h : Function.Surjective fun a : {a : Spec (.of k) ⟶ X // a ≫ p = 𝟙 _} ↦
      sectionClass p hx hy a.val a.property) :
    selmerSections p hx hy = Set.range fun a : {a : Spec (.of k) ⟶ X // a ≫ p = 𝟙 _} ↦
      sectionClass p hx hy a.val a.property := by
  refine (Set.eq_univ_of_forall fun c ↦ ?_).trans h.range_eq.symm
  obtain ⟨a, rfl⟩ := h c
  exact sectionClass_mem_selmerSections a.val a.property

/-- Every class of Galois sections of `Spec k` is Selmer. -/
@[simp]
theorem selmerSections_eq_univ_of_isIso [IsIso p] : selmerSections p hx hy = Set.univ :=
  Set.eq_univ_of_forall fun c ↦ c.eq_sectionClass_of_isIso ▸ sectionClass_mem_selmerSections _ _

/-- At a complex place `v`, every class of Galois sections restricts to every point of `X(k_v)`: the
Selmer condition at `v` only asks that `X(k_v)` be nonempty. -/
theorem restrictsTo_of_isComplex {v : InfinitePlace k} (hv : v.IsComplex)
    (c : SectionClasses p hx hy) (a : Points (R := Place.Completion (.inr v)) p) :
    RestrictsTo c a :=
  have : IsSepClosed (Place.Completion (.inr v)) :=
    .of_ringEquiv (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
  restrictsTo_of_isSepClosed c a

/-! ### Localisation -/

/-- **The localisation of a Selmer section** `c` at a place `v`: a point of `X(k_v)` to which `c`
restricts. If there is only one such point (`TauCeti.FiniteEtaleScheme.SectionClasses.eq_loc`), this
is the localisation map `loc_v`; otherwise it is one of the points with the property. There is only
one if the map of geometric fundamental groups from `X_{k_v}` to `X` is bijective and the section
map of `X_{k_v}` is injective
(`TauCeti.FiniteEtaleScheme.SectionClasses.subsingleton_setOf_restrictsTo`). -/
noncomputable def loc (c : selmerSections p hx hy) (v : Place k) : Points (R := v.Completion) p :=
  (c.property v).choose

/-- A Selmer section restricts to its localisation. -/
@[simp]
theorem restrictsTo_loc (c : selmerSections p hx hy) (v : Place k) : RestrictsTo c.val (loc c v) :=
  (c.property v).choose_spec

/-- **Uniqueness of the localisation**: if a Selmer section `c` restricts to at most one point of
`X(k_v)`, a point to which it restricts is its localisation. -/
theorem eq_loc {c : selmerSections p hx hy} {v : Place k}
    (h : {a : Points (R := v.Completion) p | RestrictsTo c.val a}.Subsingleton)
    {a : Points (R := v.Completion) p} (ha : RestrictsTo c.val a) : a = loc c v :=
  h ha (restrictsTo_loc c v)

/-- **The localisation of the class of a rational point `a` is `a`**, as a point of `X(k_v)`. -/
theorem loc_sectionClass (a : Spec (.of k) ⟶ X) (ha : a ≫ p = 𝟙 _) (v : Place k)
    (h : {b : Points (R := v.Completion) p |
      RestrictsTo (sectionClass p hx hy a ha) b}.Subsingleton) :
    (loc ⟨_, sectionClass_mem_selmerSections (hx := hx) (hy := hy) a ha⟩ v).val =
      Spec.algebraMap k v.Completion ≫ a :=
  have hb := mapAlgHom_val (Algebra.ofId k v.Completion)
    (⟨a, by rw [ha, Spec.algebraMap_self]⟩ : Points (R := k) p)
  (congrArg Subtype.val (eq_loc h (sectionClass_restrictsTo a ha hb.symm))).symm.trans hb

section Restrict

variable (v : Place k) {K' : Type u} [Field K'] [Algebra v.Completion K'] [IsSepClosed K']
  [Algebra.IsAlgebraic v.Completion K'] {X' : Scheme.{u}} [CompactSpace X'] [QuasiSeparatedSpace X']
  {p' : X' ⟶ Spec (.of v.Completion)}
  [ConnectedSpace ↥(Limits.pullback p' (Spec.algebraMap v.Completion K'))]
  {w : Spec (.of Ω') ⟶ Limits.pullback p' (Spec.algebraMap v.Completion K')}
  {w' : Spec (.of Ω') ⟶ X'} {z : Spec (.of Ω') ⟶ Spec (.of v.Completion)}

/-- **The localisation computes the restriction**: `res_v c = κ(loc c v)`, for the rational point
`a` of the base change `X'` of `X` to `k_v` that is given by `loc c v`. -/
theorem restrict_eq_sectionClass_loc
    (hw : w ≫ Limits.pullback.fst p' (Spec.algebraMap v.Completion K') = w') (hz : w' ≫ p' = z)
    {g : X' ⟶ X} (hg : g ≫ p = p' ≫ Spec.algebraMap k v.Completion) (ι : K →+* K')
    (hι : ι.comp (algebraMap k K) =
      (algebraMap v.Completion K').comp (algebraMap k v.Completion))
    {v₀ : Spec (.of Ω') ⟶ Limits.pullback p (Spec.algebraMap k K)}
    (hv₀ : w ≫ geometricMap hg ι hι = v₀)
    (H : Function.Bijective (mapAutFiber (geometricMap hg ι hι) hv₀))
    (c : selmerSections p hx hy) (a : Spec (.of v.Completion) ⟶ X') (ha : a ≫ p' = 𝟙 _)
    (hac : a ≫ g = (loc c v).val) :
    restrict hw hz hg ι hι hv₀ H c.val = sectionClass p' hw hz a ha :=
  (restrict_eq_sectionClass_iff hw hz hg ι hι hv₀ H c.val a ha hac).2 (restrictsTo_loc c v)

end Restrict

section Map

variable {K₁ : Type u} [Field K₁] [IsSepClosed K₁] [Algebra k K₁] [Algebra.IsAlgebraic k K₁]
  {Y : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y] {q : Y ⟶ Spec (.of k)}
  [ConnectedSpace ↥(Limits.pullback q (Spec.algebraMap k K₁))]
  {w : Spec (.of Ω') ⟶ Limits.pullback q (Spec.algebraMap k K₁)} {w' : Spec (.of Ω') ⟶ Y}
  {z : Spec (.of Ω') ⟶ Spec (.of k)}
  (hw : w ≫ Limits.pullback.fst q (Spec.algebraMap k K₁) = w') (hz : w' ≫ q = z)

/-- **Functoriality**: a morphism over `k` maps Selmer sections to Selmer sections. -/
theorem map_mem_selmerSections {c : SectionClasses p hx hy} (hc : c ∈ selmerSections p hx hy)
    (f : X ⟶ Y) (hf : f ≫ q = p) : map hw hz f hf c ∈ selmerSections q hw hz := fun v ↦
  let ⟨a, ha⟩ := hc v
  ⟨SchemePointTopology.map f hf a, ha.map hw hz f hf⟩

/-- **Functoriality of the localisation**: `loc (f_* c) v = f (loc c v)`, if `f_* c` restricts to at
most one point of `Y(k_v)`. -/
theorem loc_map (c : selmerSections p hx hy) (f : X ⟶ Y) (hf : f ≫ q = p) (v : Place k)
    (h : {b : Points (R := v.Completion) q | RestrictsTo (map hw hz f hf c.val) b}.Subsingleton) :
    loc ⟨_, map_mem_selmerSections hw hz c.property f hf⟩ v =
      SchemePointTopology.map f hf (loc c v) :=
  (eq_loc h ((restrictsTo_loc c v).map hw hz f hf)).symm

section BasePoint

variable [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K₁))]
  {x₂ : Spec (.of Ω') ⟶ Limits.pullback p (Spec.algebraMap k K₁)} {x₂' : Spec (.of Ω') ⟶ X}
  {y₂ : Spec (.of Ω') ⟶ Spec (.of k)}
  (hx₂ : x₂ ≫ Limits.pullback.fst p (Spec.algebraMap k K₁) = x₂') (hy₂ : x₂' ≫ p = y₂)

/-- **Independence of the base point**: the canonical bijection between the classes of Galois
sections for two geometric base points preserves Selmer sections. -/
@[simp]
theorem basePointEquiv_mem_selmerSections_iff {c : SectionClasses p hx hy} :
    basePointEquiv hx hy hx₂ hy₂ c ∈ selmerSections p hx₂ hy₂ ↔ c ∈ selmerSections p hx hy := by
  simp [mem_selmerSections_iff]

/-- The localisation at `v` does not depend on the base point. -/
@[simp]
theorem loc_basePointEquiv (c : selmerSections p hx hy) (v : Place k) :
    loc ⟨_, (basePointEquiv_mem_selmerSections_iff hx₂ hy₂).2 c.property⟩ v = loc c v := by
  -- Both sides are chosen from the same set of points.
  unfold loc
  congr 1
  exact funext fun a ↦ propext (basePointEquiv_restrictsTo_iff hx₂ hy₂ c.val a)

end BasePoint

end Map

section BaseChange

variable {l : Type u} [Field l] [NumberField l] [Algebra k l] [Algebra l K] [IsScalarTower k l K]
  [Algebra.IsAlgebraic l K] {X₁ : Scheme.{u}} [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  {p₁ : X₁ ⟶ Spec (.of l)} [ConnectedSpace ↥(Limits.pullback p₁ (Spec.algebraMap l K))]
  {w₁ : Spec (.of Ω') ⟶ Limits.pullback p₁ (Spec.algebraMap l K)} {w₁' : Spec (.of Ω') ⟶ X₁}
  {z₁ : Spec (.of Ω') ⟶ Spec (.of l)}
  (hw₁ : w₁ ≫ Limits.pullback.fst p₁ (Spec.algebraMap l K) = w₁') (hz₁ : w₁' ≫ p₁ = z₁)
  {g₁ : X₁ ⟶ X} (sq : IsPullback g₁ p₁ p (Spec.algebraMap k l))

/-- If `c` restricts to `a ∈ X(k_v)` and the place `w` of `l` lies over `v`, the restriction of `c`
to `l` restricts to a point of `X_l(l_w)` that lies over the image of `a` in `X(l_w)`. -/
private theorem exists_baseChange_restrictsTo {c : SectionClasses p hx hy} (w : Place l)
    {a : Points (R := (w.under k).Completion) p} (h : RestrictsTo c a) :
    ∃ b : Points (R := w.Completion) p₁, RestrictsTo (baseChange hw₁ hz₁ sq c) b ∧
      b.val ≫ g₁ = Spec.map (CommRingCat.ofHom (completionMap k w)) ≫ a.val := by
  let : Algebra k w.Completion := ((algebraMap l w.Completion).comp (algebraMap k l)).toAlgebra
  have : IsScalarTower k l w.Completion := .of_algebraMap_eq fun _ ↦ rfl
  let ψ : (w.under k).Completion →ₐ[k] w.Completion :=
    { completionMap k w with
      commutes' := GlobalNumberFields.Place.completionMap_algebraMap k w }
  have hψ := mapAlgHom_val ψ a
  have hb := pointsBaseChangeEquiv_symm_apply_val_comp sq (mapAlgHom ψ a)
  exact ⟨(pointsBaseChangeEquiv sq).symm (mapAlgHom ψ a),
    (baseChange_restrictsTo_iff hw₁ hz₁ sq c _ hb).2 (h.comp _ hψ.symm), hb.trans hψ⟩

/-- **Restriction to a finite extension**: for number fields `k ⊆ l`, the restriction
`Sect(X/k) → Sect(X_l/l)` maps Selmer sections to Selmer sections. -/
theorem baseChange_mem_selmerSections {c : SectionClasses p hx hy}
    (hc : c ∈ selmerSections p hx hy) :
    baseChange hw₁ hz₁ sq c ∈ selmerSections p₁ hw₁ hz₁ := fun w ↦
  let ⟨_, ha⟩ := hc (w.under k)
  let ⟨b, hb, _⟩ := exists_baseChange_restrictsTo hw₁ hz₁ sq w ha
  ⟨b, hb⟩

/-- **The localisation and finite extensions**: let `w` be a place of the number field `l` over the
place `v` of `k`. If the restriction of `c` to `l` restricts to at most one point of `X_l(l_w)`, its
localisation at `w` is the image of `loc c v` in `X(l_w)`. -/
theorem loc_baseChange (c : selmerSections p hx hy) (w : Place l)
    (h : {b : Points (R := w.Completion) p₁ |
      RestrictsTo (baseChange hw₁ hz₁ sq c.val) b}.Subsingleton) :
    (loc ⟨_, baseChange_mem_selmerSections hw₁ hz₁ sq c.property⟩ w).val ≫ g₁ =
      Spec.map (CommRingCat.ofHom (completionMap k w)) ≫ (loc c (w.under k)).val := by
  obtain ⟨b, hb, hba⟩ :=
    exists_baseChange_restrictsTo hw₁ hz₁ sq w (restrictsTo_loc c (w.under k))
  have hloc := eq_loc (c := ⟨_, baseChange_mem_selmerSections hw₁ hz₁ sq c.property⟩) h hb
  rw [← hloc, hba]

end BaseChange

end TauCeti.FiniteEtaleScheme.SectionClasses
