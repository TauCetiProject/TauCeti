/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses.Restrict
public import TauCeti.AlgebraicGeometry.Scheme.OverPoints
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FundamentalGroup
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Scheme.OverPoints.BaseChange
import TauCeti.CategoryTheory.Aut.Basic

/-!
# Classes of Galois sections that restrict to a point over an extension field

Let `X` be a geometrically connected scheme over a field `k`, `k'` an extension of `k`, for instance
the completion of a number field at a place, and `a ∈ X(k')`. A class `c ∈ Sect(X/k)` *restricts to
`a`* if its restriction to `Sect(X_{k'}/k')` is the class `κ(a)` of the rational point of `X_{k'}`
given by `a`.

The predicate `TauCeti.FiniteEtaleScheme.SectionClasses.RestrictsTo` expresses this in the
fundamental group of `X` alone. The point `a : Spec k' ⟶ X` and an étale path give a homomorphism
`a_* : π₁(Spec k') → π₁(X)`, and the class of a Galois section `s` restricts to `a` if, for some
path, `a_*` is the composite of `π₁(Spec k') → π₁(Spec k)` with `s`. The definition uses the
geometric point of `Spec k'` given by `AlgebraicClosure k'`, but any other gives the same condition
(`TauCeti.FiniteEtaleScheme.SectionClasses.mk_restrictsTo_iff`). No embedding of separable closures
and no geometric point of `X_{k'}` enters. When the restriction map
`TauCeti.FiniteEtaleScheme.SectionClasses.restrict : Sect(X/k) → Sect(X_{k'}/k')` is available, that
is, when the geometric fundamental group of `X` does not change under the extension of separably
closed fields, `c` restricts to `a` if and only if `restrict c = κ(a)`, for every choice of these
data (`TauCeti.FiniteEtaleScheme.SectionClasses.restrict_eq_sectionClass_iff`).

## Main definitions

* `TauCeti.FiniteEtaleScheme.SectionClasses.RestrictsTo`: the class `c` restricts to the point `a`.

## Main results

* `TauCeti.FiniteEtaleScheme.SectionClasses.mk_restrictsTo_iff`: the condition can be tested at any
  geometric point of `Spec k'`, and with a fixed étale path by
  `TauCeti.FiniteEtaleScheme.SectionClasses.mk_restrictsTo_iff_exists_conj`.
* `TauCeti.FiniteEtaleScheme.SectionClasses.restrictsTo_iff_eq_sectionClass`: for `k' = k`, the
  class `c` restricts to `a` if and only if `c = κ(a)`.
* `TauCeti.FiniteEtaleScheme.SectionClasses.restrict_restrictsTo_iff` and
  `TauCeti.FiniteEtaleScheme.SectionClasses.restrict_eq_sectionClass_iff`: comparison with the
  restriction map.
* `TauCeti.FiniteEtaleScheme.SectionClasses.exists_restrictsTo_iff_restrict_mem_range`: `c`
  restricts to some point of `X(k')` if and only if `restrict c` is in the image of the section map
  of `X_{k'}`.
* `TauCeti.FiniteEtaleScheme.SectionClasses.subsingleton_setOf_restrictsTo`: if the map of geometric
  fundamental groups from `X_{k'}` to `X` is bijective and the section map of `X_{k'}` is injective,
  `c` restricts to at most one point.
* `TauCeti.FiniteEtaleScheme.SectionClasses.RestrictsTo.map`,
  `TauCeti.FiniteEtaleScheme.SectionClasses.RestrictsTo.comp`: compatibility with morphisms and
  with further extension of the field.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Definition 1.1.
-/

public section

open CategoryTheory AlgebraicGeometry GroupExtension
open TauCeti.SchemePointTopology (Points pointsBaseChangeEquiv pointsBaseChangeEquiv_apply_val
  pointsBaseChangeEquiv_symm_apply_val_comp)

universe u

namespace TauCeti.FiniteEtaleScheme.SectionClasses

variable {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {k k' K : Type u} [Field k] [Field k'] [Algebra k k'] [Field K] [IsSepClosed K] [Algebra k K]
  [Algebra.IsAlgebraic k K] {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  {p : X ⟶ Spec (.of k)} [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K))]
  {x : Spec (.of Ω) ⟶ Limits.pullback p (Spec.algebraMap k K)} {x' : Spec (.of Ω) ⟶ X}
  {y : Spec (.of Ω) ⟶ Spec (.of k)}
  {hx : x ≫ Limits.pullback.fst p (Spec.algebraMap k K) = x'} {hy : x' ≫ p = y}

/-- **A class of Galois sections restricts to a point `a ∈ X(k')`** over an extension `k'` of `k`
if it contains a Galois section `s` such that, for some étale path `γ` in `X`, the homomorphism
`a_* : π₁(Spec k') → π₁(X)` given by `a` and `γ` satisfies `s (pr (a_* σ)) = a_* σ` for all `σ`,
where `pr : π₁(X) → π₁(Spec k)` is the projection.

The definition uses the geometric point of `Spec k'` given by the algebraic closure; by
`TauCeti.FiniteEtaleScheme.SectionClasses.mk_restrictsTo_iff` any geometric point can be used. By
`TauCeti.FiniteEtaleScheme.SectionClasses.restrict_eq_sectionClass_iff` it means, when the
restriction map to `k'` is defined, that the restriction of `c` to `k'` is the class of the rational
point `a`. -/
def RestrictsTo (c : SectionClasses p hx hy) (a : Points (R := k') p) : Prop :=
  ∃ (s : (arithmeticExtension p hx hy).Splitting) (hs : Continuous s),
    ContinuousConjClasses.mk s hs = c ∧
      ∃ γ : fiber (Spec.algebraMap k' (AlgebraicClosure k') ≫ a.val) ≅ fiber x', ∀ σ,
        s ((arithmeticExtension p hx hy).rightHom (mapAutFiberPath a.val rfl γ σ)) =
          mapAutFiberPath a.val rfl γ σ

/-- **Independence of the representative and of the geometric point of `Spec k'`.** The class of `s`
restricts to `a` if and only if `s (pr (a_* σ)) = a_* σ` for the homomorphism `a_*` given by some
étale path, starting from the image of any given geometric point `z` of `Spec k'`. -/
theorem mk_restrictsTo_iff (s : (arithmeticExtension p hx hy).Splitting) (hs : Continuous s)
    (a : Points (R := k') p) {z : Spec (.of Ω') ⟶ Spec (.of k')} {v : Spec (.of Ω') ⟶ X}
    (hv : z ≫ a.val = v) :
    RestrictsTo (ContinuousConjClasses.mk s hs) a ↔ ∃ γ : fiber v ≅ fiber x', ∀ σ,
      s ((arithmeticExtension p hx hy).rightHom (mapAutFiberPath a.val hv γ σ)) =
        mapAutFiberPath a.val hv γ σ := by
  obtain ⟨β⟩ := nonempty_fiber_iso z (Spec.algebraMap k' (AlgebraicClosure k'))
  constructor
  · rintro ⟨t, ht, hts, γ, hγ⟩
    -- A loop in `X_K` conjugates `t` to `s`; move `γ` along it.
    obtain ⟨n, hn⟩ := ContinuousConjClasses.mk_eq_mk_iff.1 hts.symm
    refine ⟨mapFiberIso a.val hv rfl β ≪≫ γ ≪≫ ((arithmeticExtension p hx hy).inl n).asIso,
      fun σ ↦ ?_⟩
    rw [← mapAutFiberPath_conjAut a.val hv rfl β, mapAutFiberPath_trans_asIso]
    simp only [map_mul, map_inv, rightHom_inl, one_mul, inv_one, mul_one]
    rw [congrFun hn, hγ]
  · rintro ⟨γ, hγ⟩
    refine ⟨s, hs, rfl, mapFiberIso a.val rfl hv β.symm ≪≫ γ, fun σ ↦ ?_⟩
    rw [← mapAutFiberPath_conjAut a.val rfl hv β.symm]
    exact hγ _

/-- **Testing on one path.** Fix an étale path `γ` from the image of a geometric point of `Spec k'`
to the base point, and let `a_*` be the corresponding homomorphism. The class of `s` restricts to
`a` if and only if a single element `n` of `π₁(X_K)` conjugates `a_*` to `s ∘ pr ∘ a_*`. -/
theorem mk_restrictsTo_iff_exists_conj (s : (arithmeticExtension p hx hy).Splitting)
    (hs : Continuous s) (a : Points (R := k') p) {z : Spec (.of Ω') ⟶ Spec (.of k')}
    {v : Spec (.of Ω') ⟶ X} (hv : z ≫ a.val = v) (γ : fiber v ≅ fiber x') :
    RestrictsTo (ContinuousConjClasses.mk s hs) a ↔ ∃ n : Aut (fiber x), ∀ σ,
      s ((arithmeticExtension p hx hy).rightHom (mapAutFiberPath a.val hv γ σ)) =
        (arithmeticExtension p hx hy).inl n * mapAutFiberPath a.val hv γ σ *
          ((arithmeticExtension p hx hy).inl n)⁻¹ := by
  let S := arithmeticExtension p hx hy
  rw [mk_restrictsTo_iff s hs a hv]
  constructor
  · rintro ⟨ε, hε⟩
    -- The loop `m` compares `ε` with `γ`. It is geometric up to the image of `s`.
    let m : Aut (fiber x') := .of (γ.symm ≪≫ ε)
    obtain ⟨n, hn⟩ : (s (S.rightHom m))⁻¹ * m ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        Splitting.rightHom_splitting, inv_mul_cancel]
    refine ⟨n, fun σ ↦ ?_⟩
    have h := hε σ
    rw [mapAutFiberPath_eq_conj a.val hv γ ε] at h
    simp only [map_mul, map_inv] at h
    rw [hn, mul_inv_rev, inv_inv]
    -- Solve `h` for `s (pr (a_* σ))`.
    have h' := congrArg (fun τ ↦ (s (S.rightHom m))⁻¹ * τ * s (S.rightHom m)) h
    simpa [m, S, mul_assoc] using h'
  · rintro ⟨n, hn⟩
    refine ⟨γ ≪≫ ((arithmeticExtension p hx hy).inl n).asIso, fun σ ↦ ?_⟩
    rw [mapAutFiberPath_trans_asIso, ← hn, Splitting.rightHom_splitting]

/-- **Compatibility with further extension of the field**: if `c` restricts to `a ∈ X(k')`, it
restricts to the image of `a` in `X(k'')` under any morphism `r : Spec k'' ⟶ Spec k'` over `k`. -/
theorem RestrictsTo.comp {k'' : Type u} [Field k''] [Algebra k k''] {c : SectionClasses p hx hy}
    {a : Points (R := k') p} (h : RestrictsTo c a) (r : Spec (.of k'') ⟶ Spec (.of k'))
    {b : Points (R := k'') p} (hb : r ≫ a.val = b.val) : RestrictsTo c b := by
  induction c using ContinuousConjClasses.induction_on with
  | mk s hs =>
    let z := Spec.algebraMap k'' (AlgebraicClosure k'')
    have hz : (z ≫ r) ≫ a.val = z ≫ b.val := by rw [Category.assoc, hb]
    obtain ⟨γ, hγ⟩ := (mk_restrictsTo_iff s hs a hz).1 h
    refine (mk_restrictsTo_iff s hs b rfl).2 ⟨γ, fun σ ↦ ?_⟩
    have := hγ (mapAutFiber r rfl σ)
    rwa [mapAutFiberPath_apply, mapAutFiber_mapAutFiber hb rfl hz rfl,
      ← mapAutFiberPath_apply] at this

/-- Over a separably closed extension `k'` of `k`, every class restricts to every point of `X(k')`,
as `π₁(Spec k')` is trivial. In particular this holds at the complex places of a number field. -/
theorem restrictsTo_of_isSepClosed [IsSepClosed k'] (c : SectionClasses p hx hy)
    (a : Points (R := k') p) : RestrictsTo c a := by
  have := connectedSpace_of_connectedSpace_pullback p (Spec.algebraMap k K)
  induction c using ContinuousConjClasses.induction_on with
  | mk s hs =>
    obtain ⟨γ⟩ := nonempty_fiber_iso (Spec.algebraMap k' (AlgebraicClosure k') ≫ a.val) x'
    refine (mk_restrictsTo_iff s hs a rfl).2 ⟨γ, fun σ ↦ ?_⟩
    rw [Subsingleton.elim σ 1]
    simp only [map_one]

/-- **Points over `k` itself**: a class restricts to a rational point `a ∈ X(k)` if and only if it
is the class `κ(a)` of `a`. -/
theorem restrictsTo_iff_eq_sectionClass (c : SectionClasses p hx hy) (a : Points (R := k) p)
    (ha : a.val ≫ p = 𝟙 _) : RestrictsTo c a ↔ c = sectionClass p hx hy a.val ha := by
  have := connectedSpace_of_connectedSpace_pullback p (Spec.algebraMap k K)
  let z := Spec.algebraMap k (AlgebraicClosure k)
  have hf : (z ≫ a.val) ≫ p = z := by rw [Category.assoc, ha, Category.comp_id]
  -- For any path, `a_*` is the Galois section of `a` after the projection, and this is onto.
  have key (γ : fiber (z ≫ a.val) ≅ fiber x') (σ : Aut (fiber z)) :
      (arithmeticExtension p hx hy).rightHom (mapAutFiberPath a.val rfl γ σ) =
        (mapFiberIso p hf hy γ).conjAut σ := by
    rw [arithmeticExtension_rightHom_apply,
      mapAutFiber_mapAutFiberPath a.val rfl rfl hf hy (by rw [← Category.assoc, hf])]
    congr 1
    ext1
    rw [mapAutFiber_apply_asIso, mapFiberIso_of_eq_id ha]
  have key' (γ : fiber (z ≫ a.val) ≅ fiber x') (σ : Aut (fiber z)) :
      rationalPointPathSplitting p hx hy a.val ha rfl hf γ ((mapFiberIso p hf hy γ).conjAut σ) =
        mapAutFiberPath a.val rfl γ σ := by
    rw [coe_rationalPointPathSplitting, mapAutFiberSection_apply, mapAutFiberPath_apply,
      ← Iso.conjAut_symm_apply, MulEquiv.symm_apply_apply]
  induction c using ContinuousConjClasses.induction_on with
  | mk s hs =>
    constructor
    · intro h
      obtain ⟨γ, hγ⟩ := (mk_restrictsTo_iff s hs a (z := z) rfl).1 h
      rw [sectionClass_eq_mk_rationalPointPathSplitting p hx hy a.val ha rfl hf γ]
      congr 1
      refine DFunLike.ext _ _ fun τ ↦ ?_
      obtain ⟨σ, rfl⟩ := (mapFiberIso p hf hy γ).conjAut.surjective τ
      rw [key', ← key, hγ]
    · intro h
      obtain ⟨γ⟩ := nonempty_fiber_iso (z ≫ a.val) x'
      rw [h, sectionClass_eq_mk_rationalPointPathSplitting p hx hy a.val ha rfl hf γ]
      exact (mk_restrictsTo_iff _ _ a rfl).2 ⟨γ, fun σ ↦ by rw [key, key']⟩

/-- **The class of a rational point `a ∈ X(k)` restricts to the image of `a` in `X(k')`.** -/
theorem sectionClass_restrictsTo (a : Spec (.of k) ⟶ X) (ha : a ≫ p = 𝟙 _)
    {b : Points (R := k') p} (hb : Spec.algebraMap k k' ≫ a = b.val) :
    RestrictsTo (sectionClass p hx hy a ha) b :=
  ((restrictsTo_iff_eq_sectionClass _ ⟨a, by rw [ha, Spec.algebraMap_self]⟩ ha).2 rfl).comp _ hb

section Map

variable {K₁ : Type u} [Field K₁] [IsSepClosed K₁] [Algebra k K₁] [Algebra.IsAlgebraic k K₁]
  {Y : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y] {q : Y ⟶ Spec (.of k)}
  [ConnectedSpace ↥(Limits.pullback q (Spec.algebraMap k K₁))]
  {w : Spec (.of Ω') ⟶ Limits.pullback q (Spec.algebraMap k K₁)} {w' : Spec (.of Ω') ⟶ Y}
  {z : Spec (.of Ω') ⟶ Spec (.of k)}
  (hw : w ≫ Limits.pullback.fst q (Spec.algebraMap k K₁) = w') (hz : w' ≫ q = z)

/-- **Compatibility with morphisms**: if `c` restricts to `a ∈ X(k')`, its image under a morphism
`f : X ⟶ Y` over `k` restricts to `f(a) ∈ Y(k')`. -/
theorem RestrictsTo.map {c : SectionClasses p hx hy} {a : Points (R := k') p}
    (h : RestrictsTo c a) (f : X ⟶ Y) (hf : f ≫ q = p) :
    RestrictsTo (SectionClasses.map hw hz f hf c) (SchemePointTopology.map f hf a) := by
  have := connectedSpace_of_connectedSpace_pullback q (Spec.algebraMap k K₁)
  induction c using ContinuousConjClasses.induction_on with
  | mk s hs =>
    obtain ⟨γ, hγ⟩ := (mk_restrictsTo_iff s hs a
      (z := Spec.algebraMap k' (AlgebraicClosure k')) rfl).1 h
    obtain ⟨δ⟩ := nonempty_fiber_iso (x' ≫ f) w'
    have hvq : (x' ≫ f) ≫ q = y := by rw [Category.assoc, hf, hy]
    rw [map_eq_mapOfMulEquiv hw hz f hf rfl hvq δ, ContinuousConjClasses.mapOfMulEquiv_mk]
    have hv : Spec.algebraMap k' (AlgebraicClosure k') ≫ (SchemePointTopology.map f hf a).val =
        (Spec.algebraMap k' (AlgebraicClosure k') ≫ a.val) ≫ f := by
      rw [SchemePointTopology.map_val, Category.assoc]
    refine (mk_restrictsTo_iff _ _ _ hv).2 ⟨mapFiberIso f rfl rfl γ ≪≫ δ, fun σ ↦ ?_⟩
    rw [← mapAutFiberPath_mapAutFiberPath a.val rfl (SchemePointTopology.map_val f hf a).symm rfl
      rfl hv γ δ,
      arithmeticExtension_rightHom_mapAutFiberPath (hx := hx) (hy := hy) hw hz f hf rfl hvq,
      Splitting.mapOfMulEquiv_apply]
    refine Eq.trans ?_ (congrArg (mapAutFiberPath f rfl δ) (hγ σ))
    -- Keep `Iso.continuousConjAut` folded, so that it cancels with its inverse.
    simp [-Iso.continuousConjAut_apply]

/-- **Independence of the base point**: a class restricts to `a` if and only if the corresponding
class for another geometric base point does. -/
@[simp]
theorem basePointEquiv_restrictsTo_iff
    [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K₁))]
    {x₂ : Spec (.of Ω') ⟶ Limits.pullback p (Spec.algebraMap k K₁)} {x₂' : Spec (.of Ω') ⟶ X}
    {y₂ : Spec (.of Ω') ⟶ Spec (.of k)}
    (hx₂ : x₂ ≫ Limits.pullback.fst p (Spec.algebraMap k K₁) = x₂') (hy₂ : x₂' ≫ p = y₂)
    (c : SectionClasses p hx hy) (a : Points (R := k') p) :
    RestrictsTo (basePointEquiv hx hy hx₂ hy₂ c) a ↔ RestrictsTo c a := by
  constructor
  · intro h
    simpa [← basePointEquiv_apply] using h.map hx hy (𝟙 X) (Category.id_comp p)
  · intro h
    simpa [basePointEquiv_apply] using h.map hx₂ hy₂ (𝟙 X) (Category.id_comp p)

end Map

section Restrict

variable {K' : Type u} [Field K'] [Algebra k' K'] [IsSepClosed K'] [Algebra.IsAlgebraic k' K']
  {X' : Scheme.{u}} [CompactSpace X'] [QuasiSeparatedSpace X'] {p' : X' ⟶ Spec (.of k')}
  [ConnectedSpace ↥(Limits.pullback p' (Spec.algebraMap k' K'))]
  {w : Spec (.of Ω') ⟶ Limits.pullback p' (Spec.algebraMap k' K')} {w' : Spec (.of Ω') ⟶ X'}
  {z : Spec (.of Ω') ⟶ Spec (.of k')}
  (hw : w ≫ Limits.pullback.fst p' (Spec.algebraMap k' K') = w') (hz : w' ≫ p' = z)
  {g : X' ⟶ X} (hg : g ≫ p = p' ≫ Spec.algebraMap k k')
  (ι : K →+* K') (hι : ι.comp (algebraMap k K) = (algebraMap k' K').comp (algebraMap k k'))
  {v₀ : Spec (.of Ω') ⟶ Limits.pullback p (Spec.algebraMap k K)}
  (hv₀ : w ≫ geometricMap hg ι hι = v₀)
  (H : Function.Bijective (mapAutFiber (geometricMap hg ι hι) hv₀))

/-- **Restriction in stages.** Let `k''/k'/k` be extensions. The restriction of `c` to `k'`
restricts to a point `a ∈ X'(k'')` if and only if `c` restricts to the image of `a` in `X(k'')`. -/
theorem restrict_restrictsTo_iff {k'' : Type u} [Field k''] [Algebra k' k''] [Algebra k k'']
    (c : SectionClasses p hx hy) (a : Points (R := k'') p') {b : Points (R := k'') p}
    (hb : a.val ≫ g = b.val) :
    RestrictsTo (restrict hw hz hg ι hι hv₀ H c) a ↔ RestrictsTo c b := by
  have := connectedSpace_of_connectedSpace_pullback p (Spec.algebraMap k K)
  have := connectedSpace_of_connectedSpace_pullback p' (Spec.algebraMap k' K')
  let z₂ := Spec.algebraMap k'' (AlgebraicClosure k'')
  obtain ⟨γ⟩ := nonempty_fiber_iso (w' ≫ g) x'
  obtain ⟨δ⟩ := nonempty_fiber_iso (z₂ ≫ a.val) w'
  have hzv : z ≫ Spec.algebraMap k k' = (w' ≫ g) ≫ p := by rw [Category.assoc, hg, reassoc_of% hz]
  have hv : z₂ ≫ b.val = (z₂ ≫ a.val) ≫ g := by rw [Category.assoc, hb]
  obtain ⟨e, he⟩ := exists_mulEquiv_mapAutFiberPath_comp_arithmeticExtension_inl
    (hx := hx) (hy := hy) hw hz hg rfl γ H
  have hpr := arithmeticExtension_rightHom_comp_mapAutFiberPath (hx := hx) (hy := hy)
    hw hz hg rfl rfl hzv γ
  induction c using ContinuousConjClasses.induction_on with
  | mk s hs =>
    -- Compute with the path `δ` in `X'`, and with its image followed by `γ` in `X`.
    rw [restrict_eq_restrictOfPullback hw hz hg ι hι hv₀ H rfl rfl hzv γ e he,
      ContinuousConjClasses.restrictOfPullback_mk, mk_restrictsTo_iff_exists_conj _ _ a rfl δ,
      mk_restrictsTo_iff_exists_conj s hs b hv (mapFiberIso g rfl rfl δ ≪≫ γ),
      e.surjective.exists]
    refine exists_congr fun l ↦ forall_congr' fun σ ↦ ?_
    have hel := DFunLike.congr_fun he l
    have hprσ := DFunLike.congr_fun hpr (mapAutFiberPath a.val rfl δ σ)
    simp only [MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
      MulEquiv.coe_toMonoidHom] at hel hprσ
    rw [Splitting.restrictOfPullback_apply_eq_iff,
      ← mapAutFiberPath_mapAutFiberPath a.val rfl hb rfl rfl hv δ γ σ, hprσ]
    have h₁ : (arithmeticExtension p' hw hz).rightHom
        ((arithmeticExtension p' hw hz).inl l * mapAutFiberPath a.val rfl δ σ *
          ((arithmeticExtension p' hw hz).inl l)⁻¹) =
            (arithmeticExtension p' hw hz).rightHom (mapAutFiberPath a.val rfl δ σ) := by
      simp only [map_mul, map_inv, rightHom_inl, one_mul, inv_one, mul_one]
    rw [and_iff_right h₁, eq_comm, map_mul, map_mul, map_inv]
    simp only [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass, hel]

/-- **Comparison with the restriction map.** The restriction of `c` to `k'` is the class `κ(a)` of a
rational point `a` of `X'` if and only if `c` restricts to the image of `a` in `X(k')`. This holds
for every choice of base points and of the embedding `ι` of separable closures. -/
theorem restrict_eq_sectionClass_iff (c : SectionClasses p hx hy) (a : Spec (.of k') ⟶ X')
    (ha : a ≫ p' = 𝟙 _) {b : Points (R := k') p} (hb : a ≫ g = b.val) :
    restrict hw hz hg ι hι hv₀ H c = sectionClass p' hw hz a ha ↔ RestrictsTo c b := by
  rw [← restrict_restrictsTo_iff hw hz hg ι hι hv₀ H c ⟨a, by rw [ha, Spec.algebraMap_self]⟩ hb,
    restrictsTo_iff_eq_sectionClass _ _ ha]

end Restrict

section BaseChange

variable {K' : Type u} [Field K'] [Algebra k' K'] [IsSepClosed K'] [Algebra.IsAlgebraic k' K']
  {X' : Scheme.{u}} [CompactSpace X'] [QuasiSeparatedSpace X'] {p' : X' ⟶ Spec (.of k')}
  [ConnectedSpace ↥(Limits.pullback p' (Spec.algebraMap k' K'))]
  {w : Spec (.of Ω') ⟶ Limits.pullback p' (Spec.algebraMap k' K')} {w' : Spec (.of Ω') ⟶ X'}
  {z : Spec (.of Ω') ⟶ Spec (.of k')}
  (hw : w ≫ Limits.pullback.fst p' (Spec.algebraMap k' K') = w') (hz : w' ≫ p' = z)
  {g : X' ⟶ X} (sq : IsPullback g p' p (Spec.algebraMap k k'))
  (ι : K →+* K') (hι : ι.comp (algebraMap k K) = (algebraMap k' K').comp (algebraMap k k'))
  {v₀ : Spec (.of Ω') ⟶ Limits.pullback p (Spec.algebraMap k K)}
  (hv₀ : w ≫ geometricMap sq.w ι hι = v₀)
  (H : Function.Bijective (mapAutFiber (geometricMap sq.w ι hι) hv₀))

/-- **The local condition on Galois sections.** Let `X'` be the base change of `X` to `k'`. The
class `c` restricts to some point of `X(k')` if and only if its restriction to `k'` lies in the
image of the section map of `X'`. -/
theorem exists_restrictsTo_iff_restrict_mem_range (c : SectionClasses p hx hy) :
    (∃ a : Points (R := k') p, RestrictsTo c a) ↔
      restrict hw hz sq.w ι hι hv₀ H c ∈
        Set.range fun a : {a : Spec (.of k') ⟶ X' // a ≫ p' = 𝟙 _} ↦
          sectionClass p' hw hz a.val a.property := by
  constructor
  · rintro ⟨b, h⟩
    let a := (pointsBaseChangeEquiv sq).symm b
    have ha : a.val ≫ p' = 𝟙 _ := by rw [a.property, Spec.algebraMap_self]
    exact ⟨⟨a.val, ha⟩, ((restrict_eq_sectionClass_iff hw hz sq.w ι hι hv₀ H c a.val ha
      (pointsBaseChangeEquiv_symm_apply_val_comp sq b)).2 h).symm⟩
  · rintro ⟨⟨a, ha⟩, h⟩
    let a' : Points (R := k') p' := ⟨a, by rw [ha, Spec.algebraMap_self]⟩
    exact ⟨pointsBaseChangeEquiv sq a', (restrict_eq_sectionClass_iff hw hz sq.w ι hι hv₀ H c a ha
      (pointsBaseChangeEquiv_apply_val sq a').symm).1 h.symm⟩

include H in
/-- **Uniqueness.** Let `X'` be the base change of `X` to `k'`. If the map of geometric fundamental
groups `π₁(X'_{K'}) → π₁(X_K)` is bijective and the section map of `X'` is injective, a class
restricts to at most one point of `X(k')`. -/
theorem subsingleton_setOf_restrictsTo
    (hinj : Function.Injective fun a : {a : Spec (.of k') ⟶ X' // a ≫ p' = 𝟙 _} ↦
      sectionClass p' hw hz a.val a.property) (c : SectionClasses p hx hy) :
    {a : Points (R := k') p | RestrictsTo c a}.Subsingleton := by
  intro b hb b₂ hb₂
  let e := pointsBaseChangeEquiv (R := k') sq
  have he (b : Points (R := k') p) : (e.symm b).val ≫ p' = 𝟙 _ := by
    rw [(e.symm b).property, Spec.algebraMap_self]
  have key {b : Points (R := k') p} (hb : RestrictsTo c b) :
      restrict hw hz sq.w ι hι hv₀ H c = sectionClass p' hw hz (e.symm b).val (he b) :=
    (restrict_eq_sectionClass_iff hw hz sq.w ι hι hv₀ H c _ (he b)
      (pointsBaseChangeEquiv_symm_apply_val_comp sq b)).2 hb
  have h := @hinj ⟨_, he b⟩ ⟨_, he b₂⟩ ((key hb).symm.trans (key hb₂))
  exact e.symm.injective (Subtype.ext (Subtype.mk.inj h))

/-- **Restriction to an extension of the base field in `K`.** For extensions `k''/k'/k` with `k'`
in `K`, the restriction of `c` to `k'` restricts to a point `a ∈ X₁(k'')` of the base change `X₁` of
`X` to `k'` if and only if `c` restricts to the image of `a` in `X(k'')`. No condition on
fundamental groups is needed. -/
theorem baseChange_restrictsTo_iff [Algebra k' K] [IsScalarTower k k' K] [Algebra.IsAlgebraic k' K]
    {X₁ : Scheme.{u}} [CompactSpace X₁] [QuasiSeparatedSpace X₁] {p₁ : X₁ ⟶ Spec (.of k')}
    [ConnectedSpace ↥(Limits.pullback p₁ (Spec.algebraMap k' K))]
    {w₁ : Spec (.of Ω') ⟶ Limits.pullback p₁ (Spec.algebraMap k' K)} {w₁' : Spec (.of Ω') ⟶ X₁}
    {z₁ : Spec (.of Ω') ⟶ Spec (.of k')}
    (hw₁ : w₁ ≫ Limits.pullback.fst p₁ (Spec.algebraMap k' K) = w₁') (hz₁ : w₁' ≫ p₁ = z₁)
    {g₁ : X₁ ⟶ X} (sq : IsPullback g₁ p₁ p (Spec.algebraMap k k'))
    {k'' : Type u} [Field k''] [Algebra k' k''] [Algebra k k''] (c : SectionClasses p hx hy)
    (a : Points (R := k'') p₁) {b : Points (R := k'') p} (hb : a.val ≫ g₁ = b.val) :
    RestrictsTo (baseChange hw₁ hz₁ sq c) a ↔ RestrictsTo c b := by
  rw [baseChange_def]
  exact restrict_restrictsTo_iff hw₁ hz₁ sq.w _ _ rfl _ c a hb

end BaseChange

end TauCeti.FiniteEtaleScheme.SectionClasses
