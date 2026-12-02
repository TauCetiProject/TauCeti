/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable
public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Smooth
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Prestable

/-!
# Stable maps from smooth irreducible curves and from the projective line

Let `F : C ⟶ V` be a prestable map over a separably closed field `K` whose source `C` is smooth
and irreducible. The blowup of `C` along its singular subscheme is then an isomorphism, so the
dual graph of `C` has a single vertex, whose component is all of `C`. That vertex is contracted
exactly when `F` is constant, and its log-canonical degree is `2g(C) - 2 + n` for `n` markings.
So `F` is a stable fibre exactly when, if `F` is constant, `2 < 2g(C) + n`
(`TauCeti.AlgebraicGeometry.PrestableMap.isStableFiber_iff_of_smoothLocus_eq_top`).

The projective line is the basic case. Formation of `ℙ¹` commutes with base change
(`TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection`), so a pointed
prestable family over `Spec R` whose total space is `ℙ¹_R` has base change to `Spec S` with total
space `ℙ¹_S`
(`TauCeti.AlgebraicGeometry.PointedPrestableFamily.pullbackIsoProjectiveLine`). Since `ℙ¹` has
genus zero, a prestable map over a commutative ring `k` whose source is `ℙ¹_k` is stable exactly
when, on every geometric fibre on which it is constant, it carries at least three markings
(`TauCeti.AlgebraicGeometry.PrestableMap.isStableMap_iff_of_iso_projectiveLine`). In particular,
over a field, a nonconstant map from `ℙ¹_k` is stable whatever its markings, although its pointed
source is not stable with fewer than three markings, and over a nontrivial ring a constant map
from `ℙ¹_k` is stable exactly when it carries at least three markings. These are the checks of
the stability condition on maps from the projective line.

## Main definitions

* `TauCeti.AlgebraicGeometry.PointedPrestableFamily.pullbackIsoProjectiveLine`: the total space of
  the base change along `Spec S ⟶ Spec R` of a pointed prestable family with total space `ℙ¹_R`
  is `ℙ¹_S`.

## Main results

In the namespace `TauCeti.AlgebraicGeometry`:

* `PrestableMap.isContractedVertex_iff_of_smoothLocus_eq_top`: with a smooth irreducible source
  over a separably closed field, a vertex is contracted exactly when the map is constant.
* `PrestableMap.isStableFiber_iff_of_smoothLocus_eq_top`: such a map is a stable fibre exactly
  when, if it is constant, `2 < 2g + n`.
* `PointedPrestableFamily.isStable_dualGraph_iff_of_iso_projectiveLine`: over a separably closed
  field, the dual graph of `ℙ¹` with `n` markings is stable exactly when `3 ≤ n`.
* `PrestableMap.isStableMap_iff_of_iso_projectiveLine`: a prestable map with source `ℙ¹` is
  stable exactly when each geometric fibre on which it is constant has `3 ≤ n`.
* `PrestableMap.isStableMap_of_iso_projectiveLine`: over a field, a nonconstant map from `ℙ¹` is
  stable.
* `PrestableMap.isStableMap_of_iso_projectiveLine_of_three_le`: a map from `ℙ¹` with at least
  three markings is stable.
* `PrestableMap.isStableMap_const_iff_of_iso_projectiveLine`: a constant map from `ℙ¹` is stable
  exactly when it has at least three markings.

## References

* K. Behrend and Yu. Manin, *Stacks of stable maps and Gromov–Witten invariants*,
  Duke Math. J. 85 (1996), 1–60, Definition 3.2.
* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*,
  Proc. Sympos. Pure Math. 62 (1997), Part 2, 45–96, Section 1.1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {n : ℕ}

namespace PrestableMap

section SmoothSource

variable {V : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K] {q : V ⟶ Spec (.of K)}
  (F : PrestableMap q n)

/-- **With a smooth irreducible source, a vertex is contracted exactly when the map is
constant.** The blowup of a smooth curve along its singular subscheme is an isomorphism, and it
is irreducible, so the component of the only vertex is the whole blowup, mapping onto the
curve. -/
theorem isContractedVertex_iff_of_smoothLocus_eq_top [IrreducibleSpace F.curve.total]
    (hs : F.curve.toBase.smoothLocus = ⊤) (v : F.curve.dualGraph.Vertex) :
    F.IsContractedVertex v ↔ (Set.range F.map).Subsingleton := by
  have := F.curve.total.isIso_blowupToBase_singularLocus_of_smoothLocus_eq_top (R := K) hs
  have := F.curve.total.irreducibleSpace_blowup_singularLocus_of_smoothLocus_eq_top (R := K) hs
  have hv : ∀ E ∈ irreducibleComponents (F.curve.total.singularLocus K).blowup,
      E = Set.univ := by
    simp [irreducibleComponents_eq_singleton]
  rw [isContractedVertex_iff, hv _ (F.curve.total.dualGraphVertexEquiv F.curve.markingPoint v).prop,
    Set.image_univ]
  have hν := ((F.curve.total.singularLocus K).blowupToBase).surjective
  constructor
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hν x
    obtain ⟨y, rfl⟩ := hν y
    exact h ⟨x, by simp⟩ ⟨y, by simp⟩
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact h ⟨_, (Scheme.Hom.comp_apply _ _ x).symm⟩ ⟨_, (Scheme.Hom.comp_apply _ _ y).symm⟩

/-- **A prestable map with a smooth irreducible source is a stable fibre exactly when, if it is
constant, the dual graph of its source is stable.** The only vertex is contracted exactly when the
map is constant. -/
theorem isStableFiber_iff_isStable_of_smoothLocus_eq_top [IrreducibleSpace F.curve.total]
    (hs : F.curve.toBase.smoothLocus = ⊤) :
    F.IsStableFiber ↔ ((Set.range F.map).Subsingleton → F.curve.dualGraph.IsStable) := by
  simp only [isStableFiber_iff, F.isContractedVertex_iff_of_smoothLocus_eq_top hs,
    DualGraph.isStable_iff]
  exact ⟨fun h hF v ↦ h v hF, fun h v hF ↦ h hF v⟩

/-- **A prestable map with a smooth irreducible source of genus `g` and `n` markings is a stable
fibre exactly when, if it is constant, `2 < 2g + n`.** Its dual graph has a single vertex, of
log-canonical degree `2g - 2 + n`. -/
theorem isStableFiber_iff_of_smoothLocus_eq_top [IrreducibleSpace F.curve.total]
    [FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial F.curve.total).obj 1)]
    (hs : F.curve.toBase.smoothLocus = ⊤) :
    F.IsStableFiber ↔ ((Set.range F.map).Subsingleton → 2 < 2 * F.curve.total.genus K + n) := by
  rw [F.isStableFiber_iff_isStable_of_smoothLocus_eq_top hs, PointedPrestableFamily.dualGraph,
    Scheme.isStable_dualGraph_iff_of_smoothLocus_eq_top _ _ hs, Fintype.card_fin]

end SmoothSource

end PrestableMap

namespace PointedPrestableFamily

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  (P : PointedPrestableFamily (Spec (.of R)) n)

omit [Algebra R S] in
/-- The total space of a pointed prestable family over `Spec R`, identified with `ℙ¹_R` over
`Spec R`, is a base change of `ℙ¹_R` along its structure morphism. -/
theorem isPullback_pullback_fst_comp_iso (e : P.total ≅ projectiveLine R)
    (he : e.hom ≫ (projectiveLine R ↘ Spec (.of R)) = P.toBase) (g : Spec (.of S) ⟶ Spec (.of R)) :
    IsPullback (Limits.pullback.fst P.toBase g ≫ e.hom) (Limits.pullback.snd P.toBase g)
      (projectiveLine R ↘ Spec (.of R)) g := by
  have := (IsPullback.of_hasPullback P.toBase g).paste_horiz
    (IsPullback.of_horiz_isIso (fst := e.hom) (snd := P.toBase)
      (f := projectiveLine R ↘ Spec (.of R)) (g := 𝟙 _) ⟨by rw [he, Category.comp_id]⟩)
  rwa [Category.comp_id] at this

/-- **The base change of a pointed prestable family with total space `ℙ¹_R` along
`Spec S ⟶ Spec R` has total space `ℙ¹_S`**, since formation of `ℙ¹` commutes with base change. -/
def pullbackIsoProjectiveLine (e : P.total ≅ projectiveLine R)
    (he : e.hom ≫ (projectiveLine R ↘ Spec (.of R)) = P.toBase) :
    (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).total ≅ projectiveLine S :=
  (P.isPullback_pullback_fst_comp_iso e he _).isoIsPullback _ _
    (projectiveLine.isPullback_baseChangeProjection R S)

/-- The identification of the base change with `ℙ¹_S` lies over `Spec S`. -/
@[reassoc (attr := simp)]
theorem pullbackIsoProjectiveLine_hom_comp (e : P.total ≅ projectiveLine R)
    (he : e.hom ≫ (projectiveLine R ↘ Spec (.of R)) = P.toBase) :
    (P.pullbackIsoProjectiveLine e he).hom ≫ (projectiveLine S ↘ Spec (.of S)) =
      (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).toBase :=
  IsPullback.isoIsPullback_hom_snd ..

end BaseChange

/-- **Over a separably closed field, the dual graph of the projective line with `n` markings is
stable exactly when `3 ≤ n`.** The projective line is smooth and irreducible of genus zero, so
its dual graph has a single vertex of log-canonical degree `n - 2`. -/
theorem isStable_dualGraph_iff_of_iso_projectiveLine {K : Type u} [Field K] [IsSepClosed K]
    (P : PointedPrestableFamily (Spec (.of K)) n) (e : P.total ≅ projectiveLine K)
    (he : e.hom ≫ (projectiveLine K ↘ Spec (.of K)) = P.toBase) :
    P.dualGraph.IsStable ↔ 3 ≤ n := by
  have hs := Scheme.Hom.smoothLocus_eq_top (projectiveLine K ↘ Spec (.of K))
  rw [(Scheme.dualGraphIsoOfIso e he P.markingPoint
      (fun i ↦ ⟨e.hom (P.markingPoint i), by simp [hs]⟩) fun _ ↦ rfl).isStable_iff,
    Scheme.isStable_dualGraph_iff_of_smoothLocus_eq_top _ _ hs, projectiveLine.genus_eq_zero,
    Fintype.card_fin]
  omega

end PointedPrestableFamily

namespace PrestableMap

section CommRing

variable {k : Type u} [CommRing k] {V : Scheme.{u}} {q : V ⟶ Spec (.of k)} (F : PrestableMap q n)

/-- The base change of a prestable map with source `ℙ¹_k` to a separably closed field `Ω` over
`k` is a stable fibre exactly when, if it is constant, it has at least three markings: its source
is `ℙ¹_Ω`, smooth and irreducible of genus zero. -/
theorem isStableFiber_pullback_iff_of_iso_projectiveLine (e : F.curve.total ≅ projectiveLine k)
    (he : e.hom ≫ (projectiveLine k ↘ Spec (.of k)) = F.curve.toBase) (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] [Algebra k Ω] :
    (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))).IsStableFiber ↔
      ((Set.range (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))).map).Subsingleton →
        3 ≤ n) := by
  let e' := F.curve.pullbackIsoProjectiveLine (S := Ω) e he
  have he' : e'.hom ≫ _ = _ := F.curve.pullbackIsoProjectiveLine_hom_comp (S := Ω) e he
  have : IrreducibleSpace
      (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))).curve.total :=
    e'.inv.surjective.irreducibleSpace e'.inv.continuous
  have : Smooth (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))).curve.toBase := by
    change Smooth (F.curve.pullback _).toBase
    rw [← he']
    infer_instance
  refine (isStableFiber_iff_isStable_of_smoothLocus_eq_top _
    (Scheme.Hom.smoothLocus_eq_top _)).trans (imp_congr_right fun _ ↦ ?_)
  exact PointedPrestableFamily.isStable_dualGraph_iff_of_iso_projectiveLine _ e' he'

/-- **A prestable map over a commutative ring `k` with source `ℙ¹_k` is stable exactly when each
geometric fibre on which it is constant carries at least three markings.** -/
theorem isStableMap_iff_of_iso_projectiveLine (e : F.curve.total ≅ projectiveLine k)
    (he : e.hom ≫ (projectiveLine k ↘ Spec (.of k)) = F.curve.toBase) :
    F.IsStableMap ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of k)),
      (Set.range (F.pullback x).map).Subsingleton → 3 ≤ n := by
  rw [isStableMap_iff]
  refine forall₄_congr fun Ω _ _ x ↦ ?_
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = x := ⟨Spec.preimage x, Spec.map_preimage x⟩
  let : Algebra k Ω := φ.hom.toAlgebra
  exact F.isStableFiber_pullback_iff_of_iso_projectiveLine e he Ω

/-- **A map from `ℙ¹_k` with at least three markings is stable.** -/
theorem isStableMap_of_iso_projectiveLine_of_three_le (e : F.curve.total ≅ projectiveLine k)
    (he : e.hom ≫ (projectiveLine k ↘ Spec (.of k)) = F.curve.toBase) (hn : 3 ≤ n) :
    F.IsStableMap :=
  (F.isStableMap_iff_of_iso_projectiveLine e he).2 fun _ _ _ _ _ ↦ hn

/-- **Over a nontrivial ring, a constant map from `ℙ¹_k` is stable exactly when it carries at
least three markings.** With fewer, its only component has log-canonical degree `n - 2 ≤ 0`. -/
theorem isStableMap_const_iff_of_iso_projectiveLine (P : PointedPrestableFamily (Spec (.of k)) n)
    (e : P.total ≅ projectiveLine k) (he : e.hom ≫ (projectiveLine k ↘ Spec (.of k)) = P.toBase)
    (σ : Spec (.of k) ⟶ V) (hσ : σ ≫ q = 𝟙 _) [Nontrivial k] :
    (const P σ hσ).IsStableMap ↔ 3 ≤ n := by
  rw [isStableMap_const_iff]
  refine ⟨fun h ↦ ?_, fun h Ω _ _ x ↦ ?_⟩
  · obtain ⟨m, hm⟩ := Ideal.exists_maximal k
    let : Field (k ⧸ m) := Ideal.Quotient.field m
    let Ω := AlgebraicClosure (k ⧸ m)
    let : Algebra k Ω := ((algebraMap (k ⧸ m) Ω).comp (Ideal.Quotient.mk m)).toAlgebra
    have := h Ω (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
    rwa [PointedPrestableFamily.isStable_dualGraph_iff_of_iso_projectiveLine _
      (P.pullbackIsoProjectiveLine e he) (P.pullbackIsoProjectiveLine_hom_comp e he)] at this
  · obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = x := ⟨Spec.preimage x, Spec.map_preimage x⟩
    let : Algebra k Ω := φ.hom.toAlgebra
    exact (PointedPrestableFamily.isStable_dualGraph_iff_of_iso_projectiveLine _
      (P.pullbackIsoProjectiveLine (S := Ω) e he)
      (P.pullbackIsoProjectiveLine_hom_comp (S := Ω) e he)).2 h

end CommRing

section Field

variable {k : Type u} [Field k] {V : Scheme.{u}} {q : V ⟶ Spec (.of k)} (F : PrestableMap q n)

/-- **A nonconstant map from `ℙ¹_k` is stable**, whatever its markings, although with fewer than
three markings its pointed source is not stable: a geometric fibre of a nonconstant map over a
field is nonconstant. -/
theorem isStableMap_of_iso_projectiveLine (e : F.curve.total ≅ projectiveLine k)
    (he : e.hom ≫ (projectiveLine k ↘ Spec (.of k)) = F.curve.toBase)
    (hF : ¬ (Set.range F.map).Subsingleton) : F.IsStableMap := by
  refine (F.isStableMap_iff_of_iso_projectiveLine e he).2 fun Ω _ _ x hx ↦ (hF ?_).elim
  have : Surjective x := ⟨fun y ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have key (c : (F.pullback x).curve.total) :
      F.map (Limits.pullback.fst F.curve.toBase x c) =
        Limits.pullback.fst q x ((F.pullback x).map c) := by
    have := congr($(F.pullback_map_fst x) c)
    simp only [Scheme.Hom.comp_apply] at this
    exact this.symm
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  obtain ⟨a, rfl⟩ := (Limits.pullback.fst F.curve.toBase x).surjective a
  obtain ⟨b, rfl⟩ := (Limits.pullback.fst F.curve.toBase x).surjective b
  exact (key a).trans ((congrArg _ (hx ⟨a, rfl⟩ ⟨b, rfl⟩)).trans (key b).symm)

end Field

end PrestableMap

end TauCeti.AlgebraicGeometry
