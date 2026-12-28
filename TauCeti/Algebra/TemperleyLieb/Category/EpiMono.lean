/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category
public import TauCeti.Combinatorics.PlanarMatching.Through
import TauCeti.Algebra.TemperleyLieb.Category.Dagger
import TauCeti.Algebra.TemperleyLieb.Category.Factorization
import TauCeti.Combinatorics.PlanarMatching.Strand

/-!
# Monomorphisms and epimorphisms among Temperley–Lieb diagrams

Over a nontrivial commutative ring `R`, the basis morphism of a planar matching `x` in the linear
Temperley–Lieb category `TauCeti.TLCat R δ` is a monomorphism exactly when every bottom point of
`x` lies on a through strand (`TauCeti.TLCat.mono_diagBasis_iff`), and an epimorphism exactly when
every top point does (`TauCeti.TLCat.epi_diagBasis_iff`). This holds for every loop value `δ`,
including `δ = 0`: stacking a diagram without circles under a diagram whose bottom points all lie on
through strands closes no circle.

The image of a diagram `D` with `c` circles is `δ ^ c` times the basis morphism of its matching. So
it is a monomorphism exactly when, in addition, `δ ^ c` is a non-zero-divisor
(`TauCeti.TLCat.mono_linearize_map_iff`). For instance, the empty diagram with one circle has all of
its (zero) bottom points on through strands, and its image `δ • 𝟙` is a monomorphism only if `δ` is
a non-zero-divisor (`TauCeti.TLCat.mono_linearize_map_circle_iff`).

In particular the cup `of 0 ⟶ of 2` is a monomorphism and the cap `of 2 ⟶ of 0` is an epimorphism
for every `R` and `δ`, whereas over a nontrivial ring the cap is not a monomorphism and the cup is
not an epimorphism.

## Main results

* `TauCeti.TLCat.coeff_comp_diagBasis_of_through_eq`,
  `TauCeti.TLCat.coeff_diagBasis_comp_of_through_eq`: the coefficients of a composite with a
  basis morphism whose points at the glued boundary all lie on through strands.
* `TauCeti.TLCat.mono_diagBasis_iff`, `TauCeti.TLCat.epi_diagBasis_iff`: basis morphisms.
* `TauCeti.TLCat.mono_linearize_map_iff`, `TauCeti.TLCat.epi_linearize_map_iff`: images of
  diagrams.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §2.
-/

public section

open CategoryTheory

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R} {X Y Z : TLCat R δ}

/-! ### Basis morphisms -/

/-- Following a morphism `f` by the basis morphism of a matching `y` whose bottom points all lie on
through strands closes no circle: it pushes the coefficients of `f` forward along gluing with
`y`. -/
theorem coeff_comp_diagBasis_of_through_eq (f : X ⟶ Y) {y : PlanarMatching (Y.as + Z.as)}
    (hy : (⟨y, 0⟩ : TLDiagram Y.as Z.as).through = Y.as) :
    (f ≫ diagBasis Y Z y).coeff =
      f.coeff.mapDomain fun x => PlanarMatching.glueMiddle Y.as (x.append y) := by
  have hc (x : PlanarMatching (X.as + Y.as)) :
      PlanarMatching.glueMiddleCircles Y.as (x.append y) = 0 := by
    simpa using TLDiagram.circles_comp_of_through_eq_right (⟨x, 0⟩ : TLDiagram X.as Y.as) hy
  rw [coeff_comp, coeff_diagBasis]
  induction f.coeff using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp [Finsupp.mapDomain_add, ih₁, ih₂]
  | single x a =>
    rw [compCoeff_single_single]
    simp [hc]

/-- Preceding a morphism `g` by the basis morphism of a matching `x` whose top points all lie on
through strands closes no circle: it pushes the coefficients of `g` forward along gluing with
`x`. -/
theorem coeff_diagBasis_comp_of_through_eq {x : PlanarMatching (X.as + Y.as)}
    (hx : (⟨x, 0⟩ : TLDiagram X.as Y.as).through = Y.as) (g : Y ⟶ Z) :
    (diagBasis X Y x ≫ g).coeff =
      g.coeff.mapDomain fun z => PlanarMatching.glueMiddle Y.as (x.append z) := by
  have hc (z : PlanarMatching (Y.as + Z.as)) :
      PlanarMatching.glueMiddleCircles Y.as (x.append z) = 0 := by
    simpa using TLDiagram.circles_comp_of_through_eq_left hx (⟨z, 0⟩ : TLDiagram Y.as Z.as)
  rw [coeff_comp, coeff_diagBasis]
  induction g.coeff using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ ih₁ ih₂ => simp [Finsupp.mapDomain_add, ih₁, ih₂]
  | single z b =>
    rw [compCoeff_single_single]
    simp [hc]

/-- If every bottom point of the matching `x` lies on a through strand, the basis morphism of `x` is
a monomorphism, for every loop value. -/
theorem mono_diagBasis_of_through_eq {x : PlanarMatching (X.as + Y.as)}
    (hx : (⟨x, 0⟩ : TLDiagram X.as Y.as).through = X.as) : Mono (diagBasis X Y x) := by
  refine ⟨fun {W} f f' h => hom_ext ?_⟩
  have hinj : Function.Injective fun w : PlanarMatching (W.as + X.as) =>
      PlanarMatching.glueMiddle X.as (w.append x) := fun a b hab =>
    (TLDiagram.matching_comp_eq_matching_comp_iff_of_through_eq
      (f := (⟨a, 0⟩ : TLDiagram W.as X.as)) (f' := ⟨b, 0⟩) hx).mp <| by
        simpa only [TLDiagram.matching_comp] using hab
  refine Finsupp.mapDomain_injective hinj ?_
  rw [← coeff_comp_diagBasis_of_through_eq f hx, h, coeff_comp_diagBasis_of_through_eq f' hx]

/-- If every top point of the matching `x` lies on a through strand, the basis morphism of `x` is an
epimorphism, for every loop value. -/
theorem epi_diagBasis_of_through_eq {x : PlanarMatching (X.as + Y.as)}
    (hx : (⟨x, 0⟩ : TLDiagram X.as Y.as).through = Y.as) : Epi (diagBasis X Y x) := by
  obtain ⟨n⟩ := X
  obtain ⟨m⟩ := Y
  have h : Epi (diagBasis (of n : TLCat R δ) (of m)
      ((⟨x, 0⟩ : TLDiagram n m).bottomHalf.glue (⟨x, 0⟩ : TLDiagram n m).topHalf)) := by
    rw [← mono_dagger_iff, dagger_diagBasis_glue]
    exact mono_diagBasis_of_through_eq ((HalfDiagram.through_glue _ _).trans hx)
  rwa [TLDiagram.glue_bottomHalf_topHalf] at h

/-- Over a nontrivial ring, if the string-surjective basis morphism `of n ⟶ of k` with bottom half
`B` is a monomorphism, then `k = n`: `B` has no arc. -/
private theorem eq_of_mono_diagBasis_glue_id [Nontrivial R] {n k : ℕ} (B : HalfDiagram n k)
    (h : Mono (diagBasis (of n : TLCat R δ) (of k) (B.glue (HalfDiagram.id k)))) : k = n := by
  -- With `S'` the reflection of the basis morphism `S`, the composite `S' ≫ S` is a scalar `r`.
  -- Cancelling `S` shows that `S ≫ S'` is the scalar `r` too; but it is the basis morphism of
  -- `B.glue B`, which is therefore the identity diagram.
  set S := diagBasis (of n : TLCat R δ) (of k) (B.glue (HalfDiagram.id k))
  set S' := diagBasis (of k : TLCat R δ) (of n) ((HalfDiagram.id k).glue B)
  obtain ⟨r, hr⟩ : ∃ r : R, S' ≫ S = r • 𝟙 (of k) := by
    have hm := TLDiagram.matching_comp_verticalReflect_of_through_eq
      (D := ⟨(HalfDiagram.id k).glue B, 0⟩) (HalfDiagram.through_glue _ _)
    rw [TLDiagram.verticalReflect_mk_glue, TLDiagram.matching_comp] at hm
    refine ⟨δ ^ PlanarMatching.glueMiddleCircles n
      (((HalfDiagram.id k).glue B).append (B.glue (HalfDiagram.id k))),
      (diagBasis_comp_diagBasis _ _).trans ?_⟩
    rw [id_eq_diagBasis]
    exact congrArg (_ • ·) (congrArg _ hm)
  have hS : S ≫ S' = r • 𝟙 (of n) := by
    rw [← cancel_mono S, Category.assoc, hr, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
      Category.id_comp]
  rw [diagBasis_glue_id_comp_diagBasis_id_glue, id_eq_diagBasis] at hS
  have hB : B.glue B = PlanarMatching.nested n := by
    by_contra hne
    have := DFunLike.congr_fun (congrArg Hom.coeff hS) (B.glue B)
    simp [coeff_diagBasis (X := of n) (Y := of n), Ne.symm hne] at this
  rw [← HalfDiagram.through_glue B B (c := 0)]
  exact TLDiagram.matching_eq_nested_iff_through_eq.mp hB

/-- **Monomorphisms among basis morphisms**: over a nontrivial ring, the basis morphism of a planar
matching is a monomorphism if and only if every bottom point lies on a through strand. -/
theorem mono_diagBasis_iff [Nontrivial R] {x : PlanarMatching (X.as + Y.as)} :
    Mono (diagBasis X Y x) ↔ (⟨x, 0⟩ : TLDiagram X.as Y.as).through = X.as := by
  refine ⟨fun h => ?_, mono_diagBasis_of_through_eq⟩
  obtain ⟨n⟩ := X
  obtain ⟨m⟩ := Y
  have hx := (⟨x, 0⟩ : TLDiagram n m).glue_bottomHalf_topHalf
  refine eq_of_mono_diagBasis_glue_id (R := R) (δ := δ) (⟨x, 0⟩ : TLDiagram n m).bottomHalf ?_
  have h' : Mono (diagBasis (of n : TLCat R δ) (of m)
      ((⟨x, 0⟩ : TLDiagram n m).bottomHalf.glue (⟨x, 0⟩ : TLDiagram n m).topHalf)) := by
    rw [hx]
    exact h
  rw [← diagBasis_glue_id_comp_diagBasis_id_glue] at h'
  exact mono_of_mono _ (diagBasis _ _ ((HalfDiagram.id _).glue (⟨x, 0⟩ : TLDiagram n m).topHalf))

/-- The cup is a monomorphism, for every `R` and `δ`. -/
instance : Mono (cup : (of 0 : TLCat R δ) ⟶ of 2) := by
  rw [cup_eq_diagBasis]
  exact mono_diagBasis_of_through_eq (TLDiagram.through_zero_left _)

/-- The cap is an epimorphism, for every `R` and `δ`. -/
instance : Epi (cap : (of 2 : TLCat R δ) ⟶ of 0) := by
  rw [cap_eq_diagBasis]
  exact epi_diagBasis_of_through_eq (TLDiagram.through_zero_right _)

/-! ### Images of diagrams -/

/-- **Monomorphisms among diagrams**: over a nontrivial ring, the image of a diagram `f` in the
Temperley–Lieb category is a monomorphism if and only if every bottom point of `f` lies on a through
strand and `δ ^ c` is a non-zero-divisor, where `c` is the number of circles of `f`. -/
theorem mono_linearize_map_iff [Nontrivial R] {X Y : TLDiagCat} {f : X ⟶ Y} :
    Mono ((linearize R δ).map f) ↔
      f.diagram.through = X.as ∧ δ ^ f.diagram.circles ∈ nonZeroDivisors R := by
  rw [linearize_map, mono_smul_iff, mono_diagBasis_iff (X := of X.as) (Y := of Y.as), and_comm]
  -- Stored circles do not affect the through strands.
  exact and_congr_left' (Eq.congr_left (TLDiagram.through_eq_of_matching_eq rfl))

/-- **Epimorphisms among diagrams**: over a nontrivial ring, the image of a diagram `f` in the
Temperley–Lieb category is an epimorphism if and only if every top point of `f` lies on a through
strand and `δ ^ c` is a non-zero-divisor, where `c` is the number of circles of `f`. -/
theorem epi_linearize_map_iff [Nontrivial R] {X Y : TLDiagCat} {f : X ⟶ Y} :
    Epi ((linearize R δ).map f) ↔
      f.diagram.through = Y.as ∧ δ ^ f.diagram.circles ∈ nonZeroDivisors R := by
  obtain ⟨n⟩ := X
  obtain ⟨m⟩ := Y
  rw [← mono_dagger_iff, dagger_eq_verticalReflectHom, verticalReflectHom_linearize_map,
    mono_linearize_map_iff]
  simp

/-- **Epimorphisms among basis morphisms**: over a nontrivial ring, the basis morphism of a planar
matching is an epimorphism if and only if every top point lies on a through strand. -/
theorem epi_diagBasis_iff [Nontrivial R] {x : PlanarMatching (X.as + Y.as)} :
    Epi (diagBasis X Y x) ↔ (⟨x, 0⟩ : TLDiagram X.as Y.as).through = Y.as := by
  rw [diagBasis_eq_linearize_map, epi_linearize_map_iff]
  simp

/-- If `δ` is a non-zero-divisor and every bottom point of the diagram `f` lies on a through strand,
the image of `f` is a monomorphism, whatever its number of circles. -/
theorem mono_linearize_map_of_through_eq {X Y : TLDiagCat} {f : X ⟶ Y}
    (hf : f.diagram.through = X.as) (hδ : δ ∈ nonZeroDivisors R) :
    Mono ((linearize R δ).map f) := by
  rw [linearize_map, mono_smul_iff]
  -- Stored circles do not affect the through strands.
  have h : (⟨f.diagram.matching, 0⟩ : TLDiagram X.as Y.as).through = f.diagram.through :=
    TLDiagram.through_eq_of_matching_eq rfl
  exact ⟨pow_mem hδ _, mono_diagBasis_of_through_eq (X := of X.as) (Y := of Y.as) (h.trans hf)⟩

/-- If `δ` is a non-zero-divisor and every top point of the diagram `f` lies on a through strand,
the image of `f` is an epimorphism, whatever its number of circles. -/
theorem epi_linearize_map_of_through_eq {X Y : TLDiagCat} {f : X ⟶ Y}
    (hf : f.diagram.through = Y.as) (hδ : δ ∈ nonZeroDivisors R) :
    Epi ((linearize R δ).map f) := by
  obtain ⟨n⟩ := X
  obtain ⟨m⟩ := Y
  rw [← mono_dagger_iff, dagger_eq_verticalReflectHom, verticalReflectHom_linearize_map]
  exact mono_linearize_map_of_through_eq (by simpa using hf) hδ

/-! ### The cup and the cap -/

/-- Over a nontrivial ring the cap is not a monomorphism, for any `δ`: its two bottom points are
joined to each other. -/
theorem not_mono_cap [Nontrivial R] : ¬ Mono (cap : (of 2 : TLCat R δ) ⟶ of 0) := by
  rw [cap_eq_diagBasis, mono_diagBasis_iff, TLDiagram.through_zero_right]
  exact (Nat.succ_ne_zero 1).symm

/-- Over a nontrivial ring the cup is not an epimorphism, for any `δ`: its two top points are
joined to each other. -/
theorem not_epi_cup [Nontrivial R] : ¬ Epi (cup : (of 0 : TLCat R δ) ⟶ of 2) := by
  rw [cup_eq_diagBasis, epi_diagBasis_iff, TLDiagram.through_zero_left]
  exact (Nat.succ_ne_zero 1).symm

-- At `δ = 0` over any nontrivial commutative ring, the closed circle vanishes while `cup` remains
-- a monomorphism and `cap` is not a monomorphism.
example {R : Type*} [CommRing R] [Nontrivial R] :
    (linearize R (0 : R)).map TLDiagCat.circle = 0 ∧
      Mono (cup : (of 0 : TLCat R (0 : R)) ⟶ of 2) ∧
      ¬ Mono (cap : (of 2 : TLCat R (0 : R)) ⟶ of 0) :=
  ⟨by simp, inferInstance, not_mono_cap⟩

end TauCeti.TLCat
