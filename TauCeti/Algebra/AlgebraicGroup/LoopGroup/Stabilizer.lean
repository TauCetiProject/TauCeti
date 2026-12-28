/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Jet
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Representability

/-!
# The stabilizer of a loop in the positive loop group

Let `G = Spec H` be an affine group over a commutative ring `k`, with loop group
`LG(R) = G(R⸨t⸩)` and positive loop group `L⁺G(R) = G(R⟦t⟧)`. For a loop `x ∈ LG(k)` this file
studies the subgroup `L⁺G ∩ x L⁺G x⁻¹` of `L⁺G`, whose points are the positive loops `g` such that
`x⁻¹ g x` is again a positive loop. It is the stabilizer of the coset `x L⁺G` under left
translation, and so the stabilizer of the point `x` of the affine Grassmannian.

The condition on `g` is that the polar coefficients of the values of `x⁻¹ g x` vanish. These
coefficients are functions on `L⁺G`, so the stabilizer is a closed subgroup of `L⁺G`, cut out by a
Hopf ideal of the coordinate ring of `L⁺G`.

## Main definitions

* `TauCeti.HopfAlgebra.positiveLoopConjInv x R`: the homomorphism `g ↦ x⁻¹ g x` from `L⁺G(R)` to
  `LG(R)`.
* `TauCeti.HopfAlgebra.positiveLoopStabilizer x R`: the subgroup `L⁺G(R) ∩ x L⁺G(R) x⁻¹` of
  `L⁺G(R)`.
* `TauCeti.HopfAlgebra.positiveLoopStabilizerHopfIdeal x`: the Hopf ideal of the stabilizer in the
  coordinate ring of `L⁺G`.

## Main results

* `TauCeti.HopfAlgebra.mem_positiveLoopStabilizer_iff`: membership in terms of polar coefficients.
* `TauCeti.HopfAlgebra.mem_quotientPointsSubgroup_positiveLoopStabilizerHopfIdeal_iff`: the points
  of the closed subgroup cut out by the Hopf ideal are the positive loops in the stabilizer.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  IAS/Park City Math. Ser. 24 (2017), Section 2.1.
-/

public section

open CategoryTheory WithConv PowerSeries
open scoped LaurentSeries

universe u v w w'

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]

section Subgroup

/-- **Conjugation of positive loops by the inverse of a loop.** For `x ∈ LG(k)`, the homomorphism
`L⁺G(R) → LG(R)` taking `g` to `x⁻¹ g x`. -/
noncomputable def positiveLoopConjInv (x : WithConv (H →ₐ[k] k⸨X⸩)) (R : Type w) [CommRing R]
    [Algebra k R] : WithConv (H →ₐ[k] R⟦X⟧) →* WithConv (H →ₐ[k] R⸨X⸩) :=
  (MulAut.conj (AlgHom.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k R)) x)⁻¹).toMonoidHom.comp
    (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k))

variable {x : WithConv (H →ₐ[k] k⸨X⸩)} {R : Type w} [CommRing R] [Algebra k R]

/-- The homomorphism `positiveLoopConjInv x R` is `g ↦ x⁻¹ g x`. -/
theorem positiveLoopConjInv_apply (g : WithConv (H →ₐ[k] R⟦X⟧)) :
    positiveLoopConjInv x R g =
      (AlgHom.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k R)) x)⁻¹ *
        AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g *
          AlgHom.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k R)) x := by
  simp [positiveLoopConjInv]

/-- **Naturality of `positiveLoopConjInv`.** The coefficientwise image of `x⁻¹ g x` under
`φ : R →ₐ[k] S` is the conjugate of the image of `g`. -/
theorem positiveLoopConjInv_naturality {S : Type w'} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (g : WithConv (H →ₐ[k] R⟦X⟧)) :
    positiveLoopConjInv x S (AlgHom.mapValue (PowerSeries.mapAlgHom φ) g) =
      AlgHom.mapValue (HahnSeries.mapAlgHom φ) (positiveLoopConjInv x R g) := by
  have hx : AlgHom.mapValue (HahnSeries.mapAlgHom φ)
      (AlgHom.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k R)) x) =
        AlgHom.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k S)) x := by
    rw [AlgHom.mapValue_mapValue, ← HahnSeries.mapAlgHom_comp, Algebra.comp_ofId]
  have hg : AlgHom.mapValue (HahnSeries.mapAlgHom φ)
      (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g) =
        AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)
          (AlgHom.mapValue (PowerSeries.mapAlgHom φ) g) := by
    rw [AlgHom.mapValue_mapValue, HahnSeries.mapAlgHom_comp_ofPowerSeriesAlg,
      ← AlgHom.mapValue_mapValue]
  rw [positiveLoopConjInv_apply, positiveLoopConjInv_apply, map_mul, map_mul, map_inv, hx, hg]

variable (x R) in
/-- **The stabilizer of a loop in `L⁺G`.** For `x ∈ LG(k)`, the subgroup `L⁺G(R) ∩ x L⁺G(R) x⁻¹` of
the positive loops `g` over `R` such that `x⁻¹ g x` is a positive loop. It is the stabilizer of the
coset of `x` for the action of `L⁺G(R)` on `LG(R) / L⁺G(R)` by left translation. -/
noncomputable def positiveLoopStabilizer : Subgroup (WithConv (H →ₐ[k] R⟦X⟧)) :=
  (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) :
    WithConv (H →ₐ[k] R⟦X⟧) →* WithConv (H →ₐ[k] R⸨X⸩)).range.comap (positiveLoopConjInv x R)

/-- A positive loop `g` lies in the stabilizer of `x` exactly when `x⁻¹ g x` is a positive
loop. -/
theorem mem_positiveLoopStabilizer {g : WithConv (H →ₐ[k] R⟦X⟧)} :
    g ∈ positiveLoopStabilizer x R ↔ positiveLoopConjInv x R g ∈
      (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) :
        WithConv (H →ₐ[k] R⟦X⟧) →* WithConv (H →ₐ[k] R⸨X⸩)).range :=
  Iff.rfl

/-- A positive loop `g` lies in the stabilizer of `x` exactly when the values of `x⁻¹ g x` have no
polar part. -/
theorem mem_positiveLoopStabilizer_iff {g : WithConv (H →ₐ[k] R⟦X⟧)} :
    g ∈ positiveLoopStabilizer x R ↔
      ∀ h, ∀ n < 0, ((positiveLoopConjInv x R g).ofConv h).coeff n = 0 :=
  mem_positiveLoopStabilizer.trans <|
    (iff_of_eq (congrArg (positiveLoopConjInv x R g ∈ MonoidHom.range ·)
      (positiveLoopToLoop_app_hom k H (.of k R)))).symm.trans mem_range_positiveLoopToLoop_app_iff

/-- The stabilizer of `x` is a subfunctor of `L⁺G`: the image of a positive loop in the stabilizer
under a map of coefficient algebras is in the stabilizer. -/
theorem mapValue_mem_positiveLoopStabilizer {S : Type w'} [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) {g : WithConv (H →ₐ[k] R⟦X⟧)} (hg : g ∈ positiveLoopStabilizer x R) :
    AlgHom.mapValue (PowerSeries.mapAlgHom φ) g ∈ positiveLoopStabilizer x S := by
  rw [mem_positiveLoopStabilizer_iff] at hg ⊢
  intro h n hn
  rw [positiveLoopConjInv_naturality]
  simp [AlgHom.mapValue_apply, hg h n hn]

/-- The stabilizer of the trivial loop is all of `L⁺G`. -/
@[simp]
theorem positiveLoopStabilizer_one :
    positiveLoopStabilizer (1 : WithConv (H →ₐ[k] k⸨X⸩)) R = ⊤ :=
  eq_top_iff.2 fun g _ ↦ mem_positiveLoopStabilizer.2 ⟨g, by
    rw [positiveLoopConjInv_apply, map_one, inv_one, one_mul, mul_one]⟩

end Subgroup

section Representability

variable (x : WithConv (H →ₐ[k] k⸨X⸩))

/-- The polar coefficients of `x⁻¹ u x`, for the universal positive loop `u`, generate the ideal of
the stabilizer of `x`. -/
private noncomputable def polarCoefficientIdeal : Ideal (positiveLoopHopfAlgebra k H) :=
  Ideal.span {a | ∃ h : H, ∃ n < 0,
    ((positiveLoopConjInv x _ (universalPositiveLoop k H)).ofConv h).coeff n = a}

private theorem mem_positiveLoopStabilizer_iff_polarCoefficientIdeal_le {R : Type w} [CommRing R]
    [Algebra k R] (g : WithConv (positiveLoopHopfAlgebra k H →ₐ[k] R)) :
    positiveLoopPointsMulEquiv k H R g ∈ positiveLoopStabilizer x R ↔
      polarCoefficientIdeal x ≤ RingHom.ker (g.ofConv : positiveLoopHopfAlgebra k H →+* R) := by
  have key (h : H) (n : ℤ) :
      ((positiveLoopConjInv x R (positiveLoopPointsMulEquiv k H R g)).ofConv h).coeff n =
        g.ofConv (((positiveLoopConjInv x _ (universalPositiveLoop k H)).ofConv h).coeff n) := by
    rw [← mapValue_universalPositiveLoop, positiveLoopConjInv_naturality]
    simp [AlgHom.mapValue_apply]
  rw [mem_positiveLoopStabilizer_iff, polarCoefficientIdeal, Ideal.span_le]
  simp only [key, Set.subset_def, Set.mem_ofPred_eq, SetLike.mem_coe, RingHom.mem_ker,
    RingHom.coe_coe]
  grind

/-- **The stabilizer of a loop is a closed subgroup of `L⁺G`.** The Hopf ideal of the coordinate
ring of `L⁺G` whose points are the stabilizers `L⁺G(R) ∩ x L⁺G(R) x⁻¹`
(`mem_quotientPointsSubgroup_positiveLoopStabilizerHopfIdeal_iff`). -/
noncomputable def positiveLoopStabilizerHopfIdeal :
    HopfIdeal k (CommHopfAlgCat.of k (positiveLoopHopfAlgebra k H)) :=
  HopfIdeal.ofIdealOfPointsSubgroup (H := CommHopfAlgCat.of k (positiveLoopHopfAlgebra k H))
    (polarCoefficientIdeal x)
    (fun A ↦ (positiveLoopStabilizer x A).comap (positiveLoopPointsMulEquiv k H A).toMonoidHom)
    (fun _ g ↦ Subgroup.mem_comap.trans
      (mem_positiveLoopStabilizer_iff_polarCoefficientIdeal_le x g))

private theorem positiveLoopStabilizerHopfIdeal_toIdeal :
    (positiveLoopStabilizerHopfIdeal x).toIdeal = polarCoefficientIdeal x :=
  HopfIdeal.ofIdealOfPointsSubgroup_toIdeal _ _ _

/-- The points of the closed subgroup of `L⁺G` cut out by `positiveLoopStabilizerHopfIdeal x` are
the positive loops in the stabilizer of `x`. -/
theorem mem_quotientPointsSubgroup_positiveLoopStabilizerHopfIdeal_iff {R : Type w} [CommRing R]
    [Algebra k R]
    (g : points (H := CommHopfAlgCat.of k (positiveLoopHopfAlgebra k H)) (CommAlgCat.of k R)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k (positiveLoopHopfAlgebra k H))
        (positiveLoopStabilizerHopfIdeal x) (.of k R) ↔
      positiveLoopPointsMulEquiv k H R g ∈ positiveLoopStabilizer x R := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker,
    positiveLoopStabilizerHopfIdeal_toIdeal]
  exact (mem_positiveLoopStabilizer_iff_polarCoefficientIdeal_le x g).symm

end Representability

end TauCeti.HopfAlgebra
