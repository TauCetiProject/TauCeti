/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Smooth
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Prestable

/-!
# Stable maps from the projective line

A prestable map over a separably closed field with smooth irreducible source of genus `g` and
`n` markings is a stable fibre exactly when, if it is constant, `2 < 2g + n`
(`TauCeti.AlgebraicGeometry.PrestableMap.isStableFiber_iff_of_smoothLocus_eq_top`). The
projective line is the basic case. Formation of `ℙ¹` commutes with base change
(`TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection`), so a pointed
prestable family over `Spec R` whose total space is `ℙ¹_R` has base change to `Spec S` with total
space `ℙ¹_S`
(`TauCeti.AlgebraicGeometry.PointedPrestableFamily.pullbackIsoProjectiveLine`). Since `ℙ¹` has
genus zero, a prestable map over a commutative ring `k` whose source is `ℙ¹_k` is stable exactly
when, on every geometric fibre on which it is constant, it carries at least three markings
(`TauCeti.AlgebraicGeometry.PrestableMap.isStableMap_iff_of_iso_projectiveLine`). In particular,
over a field, a nonconstant map from `ℙ¹_k` is stable whatever its markings, since its geometric
fibres are nonconstant, although its pointed source is not stable with fewer than three markings,
and over a nontrivial ring a constant map from `ℙ¹_k` is stable exactly when it carries at least
three markings. These are the checks of the stability condition on maps from the projective line.

## Main definitions

* `TauCeti.AlgebraicGeometry.PointedPrestableFamily.pullbackIsoProjectiveLine`: the total space of
  the base change along `Spec S ⟶ Spec R` of a pointed prestable family with total space `ℙ¹_R`
  is `ℙ¹_S`.

## Main results

In the namespace `TauCeti.AlgebraicGeometry`:

* `PointedPrestableFamily.isStable_dualGraph_iff_of_iso_projectiveLine`: over a separably closed
  field, the dual graph of `ℙ¹` with `n` markings is stable exactly when `3 ≤ n`.
* `PrestableMap.isStableMap_iff_of_iso_projectiveLine`: a prestable map with source `ℙ¹` is
  stable exactly when each geometric fibre on which it is constant has `3 ≤ n`.
* `PrestableMap.isStableMap_of_iso_projectiveLine_of_not_subsingleton`: over a field, a
  nonconstant map from `ℙ¹` is stable.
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

namespace PointedPrestableFamily

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  (P : PointedPrestableFamily (Spec (.of R)) n)

/-- **The base change of a pointed prestable family with total space `ℙ¹_R` along
`Spec S ⟶ Spec R` has total space `ℙ¹_S`.** -/
def pullbackIsoProjectiveLine (e : P.total ≅ projectiveLine R)
    (he : e.hom ≫ (projectiveLine R ↘ Spec (.of R)) = P.toBase) :
    (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).total ≅ projectiveLine S :=
  -- Transport the pullback square of the family along `e`, then compare it with the base-change
  -- square of `ℙ¹`.
  ((IsPullback.of_hasPullback P.toBase _).of_iso (fst' := Limits.pullback.fst _ _ ≫ e.hom)
    (snd' := Limits.pullback.snd _ _) (Iso.refl _) e (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp [he]) (by simp)).isoIsPullback _ _
    (projectiveLine.isPullback_baseChangeProjection R S)

/-- The identification of the base change with `ℙ¹_S` lies over `ℙ¹_R`. -/
@[reassoc (attr := simp)]
theorem pullbackIsoProjectiveLine_hom_baseChangeProjection (e : P.total ≅ projectiveLine R)
    (he : e.hom ≫ (projectiveLine R ↘ Spec (.of R)) = P.toBase) :
    (P.pullbackIsoProjectiveLine (S := S) e he).hom ≫ projectiveLine.baseChangeProjection R S =
      Limits.pullback.fst P.toBase (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≫ e.hom :=
  IsPullback.isoIsPullback_hom_fst ..

/-- The identification of the base change with `ℙ¹_S` lies over `Spec S`. -/
@[reassoc (attr := simp)]
theorem pullbackIsoProjectiveLine_hom_comp (e : P.total ≅ projectiveLine R)
    (he : e.hom ≫ (projectiveLine R ↘ Spec (.of R)) = P.toBase) :
    (P.pullbackIsoProjectiveLine e he).hom ≫ (projectiveLine S ↘ Spec (.of S)) =
      (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).toBase :=
  IsPullback.isoIsPullback_hom_snd ..

end BaseChange

/-- **Over a separably closed field, the dual graph of the projective line with `n` markings is
stable exactly when `3 ≤ n`.** -/
theorem isStable_dualGraph_iff_of_iso_projectiveLine {K : Type u} [Field K] [IsSepClosed K]
    (P : PointedPrestableFamily (Spec (.of K)) n) (e : P.total ≅ projectiveLine K)
    (he : e.hom ≫ (projectiveLine K ↘ Spec (.of K)) = P.toBase) :
    P.dualGraph.IsStable ↔ 3 ≤ n := by
  -- The projective line is smooth and irreducible of genus zero, so its dual graph has a single
  -- vertex of log-canonical degree `n - 2`.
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
`k` is a stable fibre exactly when, if it is constant, it has at least three markings. -/
theorem isStableFiber_pullback_iff_of_iso_projectiveLine (e : F.curve.total ≅ projectiveLine k)
    (he : e.hom ≫ (projectiveLine k ↘ Spec (.of k)) = F.curve.toBase) (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] [Algebra k Ω] :
    (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))).IsStableFiber ↔
      ((Set.range (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))).map).Subsingleton →
        3 ≤ n) := by
  -- The source of the base change is `ℙ¹_Ω`, smooth and irreducible of genus zero.
  let e' := F.curve.pullbackIsoProjectiveLine (S := Ω) e he
  have he' : e'.hom ≫ _ = _ := F.curve.pullbackIsoProjectiveLine_hom_comp (S := Ω) e he
  have : IrreducibleSpace
      (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))).curve.total :=
    e'.inv.surjective.irreducibleSpace e'.inv.continuous
  have : Smooth (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))).curve.toBase := by
    rw [PrestableMap.pullback_curve, ← he']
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
least three markings.** -/
theorem isStableMap_const_iff_of_iso_projectiveLine (P : PointedPrestableFamily (Spec (.of k)) n)
    (e : P.total ≅ projectiveLine k) (he : e.hom ≫ (projectiveLine k ↘ Spec (.of k)) = P.toBase)
    (σ : Spec (.of k) ⟶ V) (hσ : σ ≫ q = 𝟙 _) [Nontrivial k] :
    (const P σ hσ).IsStableMap ↔ 3 ≤ n := by
  refine ⟨fun h ↦ ?_, (const P σ hσ).isStableMap_of_iso_projectiveLine_of_three_le e he⟩
  -- The base change to an algebraic closure of a residue field has a contracted component of
  -- log-canonical degree `n - 2`.
  rw [isStableMap_const_iff] at h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal k
  let : Field (k ⧸ m) := Ideal.Quotient.field m
  let Ω := AlgebraicClosure (k ⧸ m)
  let : Algebra k Ω := ((algebraMap (k ⧸ m) Ω).comp (Ideal.Quotient.mk m)).toAlgebra
  have := h Ω (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
  rwa [PointedPrestableFamily.isStable_dualGraph_iff_of_iso_projectiveLine _
    (P.pullbackIsoProjectiveLine e he) (P.pullbackIsoProjectiveLine_hom_comp e he)] at this

end CommRing

section Field

variable {k : Type u} [Field k] {V : Scheme.{u}} {q : V ⟶ Spec (.of k)} (F : PrestableMap q n)

/-- **A nonconstant map from `ℙ¹_k` is stable**, whatever its markings, although with fewer than
three markings its pointed source is not stable. -/
theorem isStableMap_of_iso_projectiveLine_of_not_subsingleton (e : F.curve.total ≅ projectiveLine k)
    (he : e.hom ≫ (projectiveLine k ↘ Spec (.of k)) = F.curve.toBase)
    (hF : ¬ (Set.range F.map).Subsingleton) : F.IsStableMap := by
  refine (F.isStableMap_iff_of_iso_projectiveLine e he).2 fun Ω _ _ x hx ↦ (hF ?_).elim
  -- Over a field, every morphism from a nonempty scheme to `Spec k` is surjective.
  have : Surjective x := ⟨fun y ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  exact F.subsingleton_range_map_of_pullback x hx

end Field

end PrestableMap

end TauCeti.AlgebraicGeometry
