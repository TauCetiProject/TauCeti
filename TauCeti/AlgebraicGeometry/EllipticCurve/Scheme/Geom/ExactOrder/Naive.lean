/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Subgroup
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveLevel
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.GeometricFiber
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Equalizer
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Locus
import TauCeti.AlgebraicGeometry.EqualizerCarrier
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Points of exact order `N` where `N` is invertible

Let `E` be an elliptic curve over a scheme `S` and `P` an `S`-point of `E` of exact order `N` in
the sense of Drinfeld (`EllipticCurveGeom.IsOfExactOrder`): the divisor
`D = [P] + [2P] + ⋯ + [NP]` is a subgroup scheme of `E`. This file shows that if `N` is invertible
in every residue field of `S`, then `P` also has exact order `N` in the naive sense: none of
`P, 2P, …, (N - 1)P` meets the zero section, so `P` has order exactly `N` in every geometric
fibre. This is one half of the comparison between Drinfeld and naive `[Γ₁(N)]`-structures where
`N` is invertible. It fails in characteristic `p` dividing `N`, where the zero section can have
exact order `p` in the sense of Drinfeld.

The subgroup scheme `D` lies in `E[N]` (`EllipticCurveGeom.IsOfExactOrder.ker_torsionι_le`), which
is étale over `S` where `N` is invertible. Being flat and finitely presented, the closed subscheme
`D` is then itself étale over `S` (`EllipticCurveGeom.IsOfExactOrder.etale_multiplesDivisor`).
Over a separably closed field, `D` therefore has exactly `N` points, its rank. But every point of
`D` is one of `P, 2P, …, NP`, since the support of `D` is the union of their images; so these `N`
points are pairwise distinct, and `P` has order `N`. The general case reduces to this one by base
change to the algebraic closures of the residue fields of `S`.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.etale_multiplesDivisor`: where `N`
  is invertible, the divisor of a point of exact order `N` is finite étale over the base.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.pow_left_apply_ne_zero`: on a fibre
  where `N` is invertible, none of `P, 2P, …, (N - 1)P` meets the zero section.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.orderOf_eq`: over a field in which
  `N` is invertible, a point of exact order `N` has order `N`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.isFiberwiseInjective`: where `N` is
  invertible, the homomorphism `ℤ/Nℤ →* E(S)` of a point of exact order `N` is injective on every
  fibre, that is, a naive `[Γ₁(N)]`-structure.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.exists_opens_ι_comp_eq_zpow`: where
  `N` is invertible, two points of exact order `N` which generate the same subgroup are, locally on
  the base, multiples of each other by a unit of `ℤ/Nℤ`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.4 (points of exact order
  `N`) and §3.7 (comparison with naive level structures where `N` is invertible).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

section Base

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
  {N : ℕ}

/-- **The subgroup divisor of a point of exact order `N` is étale where `N` is invertible.** If `P`
has exact order `N` and `N` is invertible in every residue field of `S`, then the divisor
`[P] + ⋯ + [NP]` is étale over `S`. It is also finite over `S`, so it is finite étale. -/
theorem IsOfExactOrder.etale_multiplesDivisor (h : E.IsOfExactOrder P N)
    (hN : ∀ s : S, (N : S.residueField s) ≠ 0) :
    Etale ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap) := by
  exact E.etale_subscheme_of_ker_torsionι_le (E.multiplesDivisor P N)
    (fun s ↦ by exact_mod_cast hN s) h.ker_torsionι_le

end Base

section Field

variable {K : Type u} [Field K] {E : EllipticCurveGeom (Spec (.of K))}
  {P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap} {N : ℕ}

/-- Over a separably closed field in which `N` is invertible, a point of exact order `N` has order
`N`: its divisor `[P] + ⋯ + [NP]` is étale of rank `N`, so it has `N` points, all among
`P, …, NP`. -/
private theorem IsOfExactOrder.pow_ne_one_of_isSepClosed [IsSepClosed K] (h : E.IsOfExactOrder P N)
    (hN : ∀ s : Spec (.of K), (N : (Spec (.of K)).residueField s) ≠ 0) {k : ℕ} (hk : 0 < k)
    (hkN : k < N) : P ^ k ≠ 1 := by
  intro hPk
  classical
  let I := E.multiplesDivisor P N
  let f := I.subschemeι ≫ E.structureMap
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  have : Etale f := h.etale_multiplesDivisor hN
  have hcard := f.natCard_eq_finrank_of_etale p
  simp only [f, I, finrank_multiplesDivisor] at hcard
  -- the points of `V(I)` with values in `K` inject into the set of the points `P, …, NP`
  let g (y : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk f) :
      𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap :=
    y ≫ Over.homMk I.subschemeι
  have hmem (y) : g y ∈ (Finset.range N).image (fun a ↦ P ^ (a + 1)) := by
    obtain ⟨a, ha, hy⟩ := exists_eq_pow_of_mem_support_multiplesDivisor (g y) p (by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨y.left p, by simp [g, I]⟩)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, hy.symm⟩
  have : Mono (Over.homMk I.subschemeι : Over.mk f ⟶ Over.mk E.structureMap) :=
    Over.mono_of_mono_left _
  have hle : N ≤ ((Finset.range N).image (fun a ↦ P ^ (a + 1))).card := by
    rw [← Nat.card_eq_finsetCard]
    exact hcard.symm.le.trans <| Nat.card_le_card_of_injective (fun y ↦ ⟨g y, hmem y⟩)
      fun y y' hyy' ↦ (cancel_mono _).mp (congrArg Subtype.val hyy')
  -- but `kP = 0 = NP` with `k ≠ N`, so that set has fewer than `N` elements
  have hne : ((Finset.range N).image (fun a ↦ P ^ (a + 1))).card ≠ (Finset.range N).card := by
    rw [Ne, Finset.card_image_iff]
    intro hinj
    have := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : k - 1 < N)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : N - 1 < N)))
      (by simp only [Nat.sub_add_cancel hk, Nat.sub_add_cancel (hk.trans hkN), hPk,
        h.pow_eq_one])
    omega
  have := Finset.card_image_le (s := Finset.range N) (f := fun a ↦ P ^ (a + 1))
  rw [Finset.card_range] at this hne
  omega

end Field

section Base

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
  {N : ℕ}

/-- **A point of exact order `N` has exact order `N` on every fibre where `N` is invertible.** If
`P` has exact order `N` in the sense of Drinfeld and `N` is invertible in the residue field at
`s`, then none of `P, 2P, …, (N - 1)P` meets the zero section at `s`. -/
theorem IsOfExactOrder.pow_left_apply_ne_zero (h : E.IsOfExactOrder P N) {s : S}
    (hN : (N : S.residueField s) ≠ 0) {k : ℕ} (hk : 0 < k) (hkN : k < N) :
    (P ^ k).left s ≠ E.zero s := by
  refine left_apply_ne_zero_of_forall_isAlgClosed (P ^ k) hN fun K _ _ t hNK ↦ ?_
  simpa only [map_pow] using
    (h.pointsPullback (E.isPullback_baseChange t) (by simp)).pow_ne_one_of_isSepClosed
      (fun p ↦ (Spec.natCast_residueField_ne_zero_iff p).mpr hNK) hk hkN

/-- **A point of exact order `N` gives a naive `[Γ₁(N)]`-structure where `N` is invertible.** If
`N` is invertible in every residue field of `S` and `φ : ℤ/Nℤ →* E(S)` sends `1` to a point of
exact order `N`, then `φ` is injective on every fibre of `E` over `S`. -/
theorem IsOfExactOrder.isFiberwiseInjective [NeZero N]
    {φ : Multiplicative (ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}
    (h : E.IsOfExactOrder (φ (.ofAdd 1)) N) (hN : ∀ s : S, (N : S.residueField s) ≠ 0) :
    E.IsFiberwiseInjective φ :=
  isFiberwiseInjective_zmod_iff.mpr fun _ hk hkN s ↦ h.pow_left_apply_ne_zero (hN s) hk hkN

/-- **Generators of the same subgroup are locally unit multiples of each other.** Let `N` be
invertible in every residue field of `S`, let `P` have exact order `N`, and let `Q` generate the
same subgroup, `[Q] + ⋯ + [NQ] = [P] + ⋯ + [NP]`. Then every point of `S` has an open neighbourhood
on which `Q = aP` for a unit `a` of `ℤ/Nℤ`. The unit depends on the neighbourhood if `S` is
disconnected. Where `N` is not invertible this can fail over a nonreduced base, although it holds
over every field (`IsOfExactOrder.multiplesDivisor_eq_iff`). -/
theorem IsOfExactOrder.exists_opens_ι_comp_eq_zpow
    {Q : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} (hP : E.IsOfExactOrder P N)
    (hN : ∀ s : S, (N : S.residueField s) ≠ 0)
    (h : E.multiplesDivisor Q N = E.multiplesDivisor P N) (s : S) :
    ∃ (U : S.Opens) (a : (ZMod N)ˣ), s ∈ U ∧
      U.ι ≫ Q.left = U.ι ≫ (P ^ (a.val.cast : ℤ)).left := by
  -- on the fibre over `s` the two points are unit multiples of each other
  obtain ⟨a, ha⟩ : ∃ a : (ZMod N)ˣ, Q.left s = (P ^ (a.val.cast : ℤ)).left s := by
    obtain ⟨K, _, t, p, rfl⟩ : ∃ (K : Type u) (_ : Field K) (t : Spec (.of K) ⟶ S)
        (p : Spec (.of K)), t p = s :=
      ⟨S.residueField s, inferInstance, S.fromSpecResidueField s, default,
        Scheme.fromSpecResidueField_apply _ _⟩
    have hg := E.isPullback_baseChange t
    have h0 : (E.baseChange t).zero ≫ (E.baseChangeIso t).hom ≫ pullback.fst _ _ =
        t ≫ E.zero := by simp
    obtain ⟨a, ha⟩ := ((hP.pointsPullback hg h0).multiplesDivisor_eq_iff
      (Q := EllipticCurveGeom.pointsPullback hg h0 Q)).1
      (by simp only [multiplesDivisor_pointsPullback, h])
    refine ⟨a, ?_⟩
    rw [← map_zpow] at ha
    have hp := congrArg (fun R ↦ (R.left ≫ (E.baseChangeIso t).hom ≫ pullback.fst _ _) p) ha
    simpa only [pointsPullback_left_comp, Scheme.Hom.comp_apply] using hp
  -- `Q` and `aP` are killed by `N`, so they agree on an open subscheme
  have hQN := (hP.of_multiplesDivisor_eq h).comp_mulBy_eq_one
  have hPN := (hP.zpow (m := a.val.cast) (by simp)).comp_mulBy_eq_one
  have := E.isOpenImmersion_equalizer_ι_left_of_mulBy_eq_one (by exact_mod_cast hN) hQN hPN
  refine ⟨(equalizer.ι Q (P ^ (a.val.cast : ℤ))).left.opensRange, a,
    (range_equalizer_ι_left_of_section Q _).ge ha, ?_⟩
  rw [← cancel_epi (equalizer.ι Q (P ^ (a.val.cast : ℤ))).left.isoOpensRange.hom]
  simpa using congrArg (·.left) (equalizer.condition Q (P ^ (a.val.cast : ℤ)))

end Base

section Field

variable {K : Type u} [Field K] {E : EllipticCurveGeom (Spec (.of K))}
  {P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap} {N : ℕ}

/-- **Over a field in which `N` is invertible, a point of exact order `N` has order `N`.** -/
theorem IsOfExactOrder.orderOf_eq (h : E.IsOfExactOrder P N) (hN : (N : K) ≠ 0) :
    orderOf P = N := by
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  refine (orderOf_eq_iff (Nat.pos_of_ne_zero fun h0 ↦ hN (by simp [h0]))).mpr
    ⟨h.pow_eq_one, fun k hkN hk hPk ↦
      h.pow_left_apply_ne_zero ((Spec.natCast_residueField_ne_zero_iff p).mpr hN) hk hkN ?_⟩
  rw [← E.eq_one_iff_left_apply_eq_zero _ p]
  exact hPk

end Field

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
