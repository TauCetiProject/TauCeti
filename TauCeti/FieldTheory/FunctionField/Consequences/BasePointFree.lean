/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.FixedPart
public import TauCeti.FieldTheory.FunctionField.Consequences.Clifford
public import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Automorphism

/-!
# Base-point-free divisors

A divisor `D` of a function field `F / k` is *base-point-free* when no place is a base point of
its complete linear system: removing any place `P` lowers the dimension, `ℓ(D - P) < ℓ(D)`.
Equivalently, at every place `P` some function `f ∈ L(D)` has the exact pole order `D(P)`, that
is `ord_P f = -D(P)`. The places of every degree are tested, not only the rational ones.
Geometrically, these are the complete linear systems that define a morphism from the curve of `F`
to projective space; base-point-freeness is the condition preceding very ampleness, and the input
needed for the canonical map.

This file proves the two standard sufficient conditions:

* a divisor of degree at least `2g` is base-point-free (Hartshorne, Corollary IV.3.2(a));
* in genus `g ≥ 1` a canonical divisor is base-point-free (Hartshorne, Lemma IV.5.1, states it
  for `g ≥ 2` over an algebraically closed field; in genus one the canonical class is `0`).

The second rests on the bound `ℓ(A) ≤ deg A` for a divisor of positive degree on a function field
of positive genus, which follows from Clifford's theorem below degree `2g - 1` and from
Riemann–Roch in high degree above it.

## Main definitions

* `TauCeti.Divisor.IsBasePointFree`: removing any place lowers `ℓ`.

## Main results

* `TauCeti.Divisor.isBasePointFree_iff_forall_exists_ord_eq`: base-point-freeness means that at
  every place some section has the exact pole order prescribed by `D`.
* `TauCeti.Divisor.IsBasePointFree.le_of_riemannRochSpace_le`: a base-point-free divisor is the
  least divisor whose Riemann–Roch space contains its sections.
* `TauCeti.Divisor.IsBasePointFree.sub_eq_fixedPart`: subtracting a base-point-free divisor
  with the same sections gives the fixed part of the complete linear system.
* `TauCeti.Divisor.IsBasePointFree.exists_eq_riemannRochSpaceTwistEquiv`: a map `f ↦ c σ(f)` of
  a base-point-free linear system onto itself is a twist.
* `TauCeti.Divisor.riemannRochSpace_sub_ofPoint_eq_of_forall_mem_fieldRange`: if the sections of
  `D` come from a subfield `K` and `P` is not a base point, then a section vanishing at `P`
  vanishes on the whole fibre over `P ∩ K`.
* `TauCeti.Divisor.isBasePointFree_iff_of_linearlyEquivalent`: base-point-freeness depends only
  on the divisor class.
* `TauCeti.Divisor.isBasePointFree_of_two_mul_genus_le`: a divisor of degree at least `2g` is
  base-point-free.
* `TauCeti.Divisor.dim_le_degree_of_genus_pos`: in positive genus, `ℓ(A) ≤ deg A` for every
  divisor of positive degree.
* `TauCeti.Divisor.isBasePointFree_of_isRiemannRochDivisor`: in positive genus, a canonical
  divisor is base-point-free.
* `TauCeti.Divisor.IsBasePointFree.exists_forall_ord_eq`: over a sufficiently large field, a
  base-point-free linear system has a section attaining its pole order at finitely many given
  places.
* `TauCeti.Divisor.IsBasePointFree.exists_principal_inf_principal_eq_neg`: a base-point-free
  divisor has two sections with no common zero over an infinite field, and
  `TauCeti.Divisor.IsBasePointFree.exists_poles_eq_add_principal`: it is linearly equivalent to a
  pole divisor.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Corollary IV.3.2 and
  Lemma IV.5.1.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 1.5.17 and Theorem 1.6.13.
-/

public section

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Divisor

/-- A divisor `D` is **base-point-free** when its complete linear system has no base point:
removing any place `P`, of any degree, strictly lowers the dimension of the Riemann–Roch space,
`ℓ(D - P) < ℓ(D)`. On a function field, a divisor with `L(D) = 0` is not base-point-free
(`IsBasePointFree.dim_pos`). -/
def IsBasePointFree (D : Divisor k F) : Prop :=
  ∀ P : Place k F, dim (D - WeilDivisor.ofPoint P) < dim D

variable {D E : Divisor k F}

/-- The defining property of a base-point-free divisor, as an `Iff` for rewriting. -/
theorem isBasePointFree_iff :
    IsBasePointFree D ↔ ∀ P : Place k F, dim (D - WeilDivisor.ofPoint P) < dim D :=
  Iff.rfl

/-- Removing a place `P` lowers `ℓ(D)` exactly when some function of `L(D)` has the exact pole
order `D(P)` at `P`, that is, when `P` is not a base point of `|D|`. -/
theorem dim_sub_ofPoint_lt_iff (hF : IsFunctionField k F) (P : Place k F) :
    dim (D - WeilDivisor.ofPoint P) < dim D ↔
      ∃ f ∈ riemannRochSpace D, f ≠ 0 ∧ P.ord f = -D.coeff P := by
  have hle : riemannRochSpace (D - WeilDivisor.ofPoint P) ≤ riemannRochSpace D :=
    riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg P))
  rw [dim_lt_dim_iff_riemannRochSpace_lt hF hle, lt_iff_le_and_exists_mem_notMem,
    and_iff_right hle]
  refine exists_congr fun f ↦ ⟨fun ⟨hfD, hfP⟩ ↦ ?_, fun ⟨hfD, hf, hord⟩ ↦ ⟨hfD, ?_⟩⟩
  · exact ⟨hfD, fun h ↦ hfP (h ▸ Submodule.zero_mem _),
      ord_eq_neg_coeff_of_not_mem_sub_ofPoint hfD hfP⟩
  · rw [mem_riemannRochSpace_iff_neg_le_ord hf, not_forall]
    exact ⟨P, by simp [hord]⟩

/-- **A linear system coming from a subfield vanishes on whole fibres.** Let `F / K` be finite, and
suppose that every function in `L(D)` comes from `K`. If a place `P` of `F` is not a base point of
`|D|`, then a section of `D` that vanishes at `P`, relative to `D`, vanishes on the whole fibre
`Con(P ∩ K)` through `P`: `L(D - P) = L(D - Con(P ∩ K))`. -/
theorem riemannRochSpace_sub_ofPoint_eq_of_forall_mem_fieldRange {K : Type*} [Field K] [Algebra k K]
    [Algebra K F] [IsScalarTower k K F] [FiniteDimensional K F] (hF : IsFunctionField k F)
    (hK : ∀ f ∈ riemannRochSpace D, f ∈ (algebraMap K F).fieldRange) {P : Place k F}
    (hP : dim (D - WeilDivisor.ofPoint P) < dim D) :
    riemannRochSpace (D - WeilDivisor.ofPoint P) =
      riemannRochSpace (D - conorm k F (WeilDivisor.ofPoint (P.restrict k K))) := by
  refine le_antisymm (fun f hf ↦ ?_)
    (riemannRochSpace_mono (sub_le_sub_left (ofPoint_le_conorm_ofPoint_restrict k F P) D))
  rcases eq_or_ne f 0 with rfl | hf0
  · exact zero_mem _
  obtain ⟨s, hs, hs0, hsP⟩ := (dim_sub_ofPoint_lt_iff hF P).mp hP
  have hfD := riemannRochSpace_mono (sub_le_self D (WeilDivisor.ofPoint_nonneg P)) hf
  -- The ratio `f / s` comes from a function `c` of `K`, which vanishes at `P ∩ K`.
  obtain ⟨c, hc⟩ := div_mem (hK f hfD) (hK s hs)
  have hord (Q : Place k F) : Q.ord f = Place.ramificationIdx K Q * (Q.restrict k K).ord c +
      Q.ord s := by
    rw [← Place.ord_algebraMap_restrict k K Q, hc, Q.ord_div hf0 hs0, sub_add_cancel]
  rw [mem_riemannRochSpace_iff_neg_le_ord hf0] at hf hfD ⊢
  have hcP : 0 < (P.restrict k K).ord c := by
    have h := hf P
    rw [hord P, hsP, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at h
    exact pos_of_mul_pos_right (by omega) (Int.natCast_nonneg (Place.ramificationIdx K P))
  intro Q
  rw [WeilDivisor.coeff_sub, coeff_conorm]
  rcases eq_or_ne (Q.restrict k K) (P.restrict k K) with hQ | hQ
  · -- At a place `Q` over `P ∩ K` the ratio `f / s` has order at least `e(Q)`.
    rw [hord Q, hQ, WeilDivisor.coeff_ofPoint_self, mul_one]
    have hsQ := (mem_riemannRochSpace_iff_neg_le_ord hs0).mp hs Q
    nlinarith [Int.natCast_nonneg (Place.ramificationIdx K Q)]
  · rw [WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, sub_zero]
    exact hfD Q

/-- **Base-point-freeness through sections**: `D` is base-point-free exactly when at every place
`P` some function of `L(D)` has the exact pole order `D(P)`, so that `P` is not a common zero of
the sections of `|D|`. -/
theorem isBasePointFree_iff_forall_exists_ord_eq (hF : IsFunctionField k F) :
    IsBasePointFree D ↔
      ∀ P : Place k F, ∃ f ∈ riemannRochSpace D, f ≠ 0 ∧ P.ord f = -D.coeff P :=
  forall_congr' fun P ↦ dim_sub_ofPoint_lt_iff hF P

/-- **A base-point-free divisor is the least divisor containing its sections**: if every section
of a base-point-free divisor `D` lies in `L(E)`, then `D ≤ E`. -/
theorem IsBasePointFree.le_of_riemannRochSpace_le (hD : IsBasePointFree D)
    (h : riemannRochSpace D ≤ riemannRochSpace E) : D ≤ E :=
  WeilDivisor.le_iff.mpr fun P ↦ by
    -- a section outside `L(D - P)` has the exact pole order `D(P)` at `P`
    obtain ⟨f, hf, hfP⟩ := exists_mem_notMem_of_lt (riemannRochSpace_lt_of_dim_lt
      (riemannRochSpace_mono (sub_le_self D (WeilDivisor.ofPoint_nonneg P))) (hD P))
    have hf0 : f ≠ 0 := fun h0 ↦ hfP (h0 ▸ zero_mem _)
    have := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp (h hf) P
    have := ord_eq_neg_coeff_of_not_mem_sub_ofPoint hf hfP
    omega

/-- A base-point-free divisor has a nonzero Riemann–Roch space. -/
theorem IsBasePointFree.dim_pos (hF : IsFunctionField k F) (hD : IsBasePointFree D) :
    0 < dim D := by
  obtain ⟨P⟩ := Place.nonempty hF
  exact (Nat.zero_le _).trans_lt (hD P)

/-- Among divisors with the same sections as a base-point-free divisor, precisely that
divisor is base-point-free. -/
theorem IsBasePointFree.eq_iff_isBasePointFree (hE : E.IsBasePointFree)
    (h : riemannRochSpace E = riemannRochSpace D) : E = D ↔ D.IsBasePointFree :=
  ⟨fun he ↦ he ▸ hE, fun hD ↦ le_antisymm (hE.le_of_riemannRochSpace_le h.le)
    (hD.le_of_riemannRochSpace_le h.ge)⟩

/-- If a base-point-free divisor `E` has the same sections as `D`, the difference `D - E`
is the fixed part of the complete linear system of `D`. -/
theorem IsBasePointFree.sub_eq_fixedPart (hF : IsFunctionField k F) (hE : E.IsBasePointFree)
    (h : riemannRochSpace E = riemannRochSpace D) :
    D - E = WeilDivisor.fixedPart ((Place.orderSystem hF).completeLinearSystem D)
      (fun _ => (Place.orderSystem hF).nonneg_of_mem_completeLinearSystem) := by
  let S := Place.orderSystem hF
  have hne : (S.completeLinearSystem D).Nonempty := by
    obtain ⟨A, hA⟩ := (riemannRochSpace_ne_bot_iff hF).mp
      (h ▸ (one_le_dim_iff_riemannRochSpace_ne_bot hF E).mp (hE.dim_pos hF) :
        riemannRochSpace D ≠ ⊥)
    exact ⟨A, S.mem_completeLinearSystem.mpr hA⟩
  apply le_antisymm
  · rw [WeilDivisor.le_fixedPart_iff hne]
    intro A hA
    obtain ⟨ha, z, hz⟩ := S.mem_completeLinearSystem_iff_exists_principalDivisor.mp hA
    rw [principalDivisor_eq, add_comm] at hz
    rw [hz] at ha ⊢
    have hzD := (mem_riemannRochSpace_units_iff hF (z := z.toMul) (D := D)).mpr ha
    have hzE := h.ge hzD
    rw [mem_riemannRochSpace_units_iff hF] at hzE
    exact sub_le_iff_le_add.mpr (by rw [add_right_comm]; exact le_add_of_nonneg_left hzE)
  · rw [le_sub_comm]
    apply hE.le_of_riemannRochSpace_le
    intro f hf
    rcases eq_or_ne f 0 with rfl | hf0
    · exact zero_mem _
    let z := Units.mk0 f hf0
    have hmem : principal hF z + D ∈ S.completeLinearSystem D := by
      refine S.mem_completeLinearSystem_iff_exists_principalDivisor.mpr
        ⟨(mem_riemannRochSpace_units_iff hF (z := z)).mp (h.le hf), Additive.ofMul z, ?_⟩
      rw [principalDivisor_eq, toMul_ofMul, add_comm]
    apply (mem_riemannRochSpace_units_iff hF (z := z)).mpr
    rw [← add_sub_assoc, sub_nonneg]
    exact WeilDivisor.fixedPart_le _ hmem

/-- **A map `f ↦ c σ(f)` of a base-point-free linear system onto itself is a twist.** Let `D` be
base-point-free and let `g` be a surjective linear endomorphism of `L(D)` with `g f = c σ(f)` for
an automorphism `σ` of `F` and some `c ∈ F`. Then `c` is a unit `u` with `D = σ • D - div u`, and
`g` is the twist `f ↦ u σ(f)` of `L(D)`. -/
theorem IsBasePointFree.exists_eq_riemannRochSpaceTwistEquiv (hF : IsFunctionField k F)
    (hD : D.IsBasePointFree) {σ : F ≃ₐ[k] F} {c : F}
    {g : riemannRochSpace D →ₗ[k] riemannRochSpace D} (hg : Function.Surjective g)
    (h : ∀ f, (g f : F) = c * σ f) :
    ∃ (u : Fˣ) (hu : D = σ • D - Divisor.principal hF u),
      g = (Divisor.riemannRochSpaceTwistEquiv σ hF u hu).toLinearMap := by
  have hc : c ≠ 0 := by
    rintro rfl
    have : Nontrivial (riemannRochSpace D) :=
      Module.nontrivial_of_finrank_pos (R := k) ((Divisor.dim_def D).symm ▸ hD.dim_pos hF)
    exact LinearMap.ne_zero_of_surjective hg (LinearMap.ext fun f ↦ Subtype.ext (by simp [h]))
  have hu : D = σ • D - Divisor.principal hF (Units.mk0 c hc) := by
    refine Divisor.eq_of_le_of_degree_eq hF (hD.le_of_riemannRochSpace_le fun f hf ↦ ?_) ?_
    · obtain ⟨f', hf'⟩ := hg ⟨f, hf⟩
      have hf'' : f = c * σ f' := by rw [← h, hf']
      rw [hf'']
      exact mul_mem_riemannRochSpace_sub_principal hF (Units.mk0 c hc)
        ((mem_riemannRochSpace_smul_iff σ D).mpr f'.property)
    · rw [map_sub, Divisor.degree_principal, sub_zero, Divisor.degree_smul]
  exact ⟨Units.mk0 c hc, hu, LinearMap.ext fun f ↦ Subtype.ext (by simp [h])⟩

/-- **The zero divisor is base-point-free**, over any constant field: its complete linear system
is the single divisor `0`. -/
theorem isBasePointFree_zero (hF : IsFunctionField k F) : IsBasePointFree (0 : Divisor k F) := by
  -- The constants lie in `L(0)`, while `L(-P) = 0` since `-P` has negative degree.
  intro P
  have hP := P.one_le_degree_of_isFunctionField hF
  rw [dim_eq_zero_of_degree_neg hF (by simp only [zero_sub, degree_neg, degree_ofPoint]; omega)]
  exact (one_le_dim_iff_riemannRochSpace_ne_bot hF 0).mpr <|
    (Submodule.ne_bot_iff _).mpr ⟨1, one_mem_riemannRochSpace_iff.mpr le_rfl, one_ne_zero⟩

/-- **Base-point-freeness is a property of the divisor class**: it passes to linearly equivalent
divisors. -/
theorem IsBasePointFree.of_linearlyEquivalent (hF : IsFunctionField k F)
    (h : (Place.orderSystem hF).LinearlyEquivalent D E) (hD : IsBasePointFree D) :
    IsBasePointFree E := by
  intro P
  -- `D - P` and `E - P` are linearly equivalent too.
  have hP : (Place.orderSystem hF).LinearlyEquivalent (D - WeilDivisor.ofPoint P)
      (E - WeilDivisor.ofPoint P) := by
    simpa only [sub_eq_add_neg] using h.add (.refl _ (-WeilDivisor.ofPoint P))
  rw [← dim_eq_of_linearlyEquivalent hF h, ← dim_eq_of_linearlyEquivalent hF hP]
  exact hD P

/-- Linearly equivalent divisors are base-point-free together. -/
theorem isBasePointFree_iff_of_linearlyEquivalent (hF : IsFunctionField k F)
    (h : (Place.orderSystem hF).LinearlyEquivalent D E) :
    IsBasePointFree D ↔ IsBasePointFree E :=
  ⟨IsBasePointFree.of_linearlyEquivalent hF h, IsBasePointFree.of_linearlyEquivalent hF h.symm⟩

/-- **A divisor of degree at least `2g` is base-point-free** (Hartshorne, Corollary IV.3.2(a)),
over an exact constant field. The bound is sharp: in genus one a rational place `P` has degree
`1 < 2g` and `ℓ(P) = ℓ(0) = 1`. -/
theorem isBasePointFree_of_two_mul_genus_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hD : 2 * (genus k F : ℤ) ≤ degree D) :
    IsBasePointFree D := by
  -- `ℓ(D) = deg D + 1 - g`, while for a place `P` the divisor `W - D + P` has degree at most
  -- `deg P - 2`, so Riemann–Roch gives `ℓ(D - P) ≤ deg D - g`.
  intro P
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
  have hdegW := hW.degree_eq hF hex
  have hdimD := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := D) (by omega)
  have hRR := isRiemannRochDivisor_iff.mp hW (D - WeilDivisor.ofPoint P)
  have hP := P.one_le_degree_of_isFunctionField hF
  -- `ℓ(W - (D - P)) < deg P`: it vanishes, or it is at most `deg (W - D + P) + 1 ≤ deg P - 1`.
  have hspec : (dim (W - (D - WeilDivisor.ofPoint P)) : ℤ) < P.degree := by
    by_cases hbot : riemannRochSpace (W - (D - WeilDivisor.ofPoint P)) = ⊥
    · rw [(dim_eq_zero_iff_riemannRochSpace_eq_bot hF _).mpr hbot]
      exact_mod_cast hP
    · have h := dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot hF hbot
      rw [isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex] at h
      simp only [degree_sub, degree_ofPoint, hdegW] at h
      omega
  simp only [degree_sub, degree_ofPoint] at hRR
  omega

/-- **In positive genus, `ℓ(A) ≤ deg A` for every divisor of positive degree**, over an exact
constant field. In genus zero the bound fails: there `ℓ(A) = deg A + 1`. -/
theorem dim_le_degree_of_genus_pos (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 0 < genus k F) {A : Divisor k F} (hA : 0 < degree A) : (dim A : ℤ) ≤ degree A := by
  -- From degree `2g - 1` on, Riemann–Roch gives `ℓ(A) = deg A + 1 - g`; below it, Clifford's
  -- bound `2 ℓ(A) ≤ deg A + 2` applies.
  rcases le_or_gt (2 * (genus k F : ℤ) - 1) (degree A) with hhigh | hlow
  · have h := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex hhigh
    omega
  · have h := two_mul_dim_le_degree_add_two hF hex hA.le (by omega)
    omega

/-- **The canonical linear system has no base points in positive genus** (Hartshorne,
Lemma IV.5.1, for `g ≥ 2`), at places of every degree, over an exact constant field. In genus
zero no canonical divisor is base-point-free, since a canonical divisor has degree `-2`. -/
theorem isBasePointFree_of_isRiemannRochDivisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 0 < genus k F) {W : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) : IsBasePointFree W := by
  -- Riemann–Roch gives `ℓ(W - P) = g - 1 - deg P + ℓ(P)`, and `ℓ(P) ≤ deg P` in positive genus.
  intro P
  have hRR := isRiemannRochDivisor_iff.mp hW (WeilDivisor.ofPoint P)
  have hP := P.one_le_degree_of_isFunctionField hF
  have hle := dim_le_degree_of_genus_pos hF hex hg (A := WeilDivisor.ofPoint P)
    (by rw [degree_ofPoint]; exact_mod_cast hP)
  rw [degree_ofPoint] at hRR hle
  rw [← Nat.cast_lt (α := ℤ), hW.dim_eq hF hex]
  omega

/-- **A base-point-free linear system has a section nonvanishing at finitely many given places**:
for a finite set `S` of places, if `#S + 1 < #k`, there is a nonzero `f ∈ L(D)` with the exact
pole order `D(P)` at every `P ∈ S`. The cardinality bound holds over every infinite field. -/
theorem IsBasePointFree.exists_forall_ord_eq (hF : IsFunctionField k F)
    (hD : IsBasePointFree D) (S : Finset (Place k F))
    (hcard : (S.card + 1 : ℕ∞) < ENat.card k) :
    ∃ f ∈ riemannRochSpace D, f ≠ 0 ∧ ∀ P ∈ S, P.ord f = -D.coeff P := by
  refine exists_mem_riemannRochSpace_forall_ord_eq S
    ((one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp (hD.dim_pos hF)) (fun P _ ↦ ?_) hcard
  exact (dim_lt_dim_iff_riemannRochSpace_lt hF
    (riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg _)))).mp (hD P)

/-- **A base-point-free divisor has two sections with no common zero** over an infinite field:
there are `s₀, s₁` in `L(D)` with `div s₀ ⊓ div s₁ = -D`. They need not be linearly independent:
for `D = 0` they are constants. When `D` has positive degree they are independent, since
proportional sections would have `div s₀ = div s₁ = -D` of degree zero, so they span a
base-point-free pencil. -/
theorem IsBasePointFree.exists_principal_inf_principal_eq_neg [Infinite k]
    (hF : IsFunctionField k F) (hD : IsBasePointFree D) :
    ∃ s₀ s₁ : Fˣ, principal hF s₀ ⊓ principal hF s₁ = -D := by
  obtain ⟨f, hfD, hf0, -⟩ := hD.exists_forall_ord_eq hF ∅ (by
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.natCast_lt_top _)
  -- `g` attains its pole order at every zero of `f`, relative to `D`.
  obtain ⟨g, hgD, hg0, hg⟩ :=
    hD.exists_forall_ord_eq hF (principal hF (Units.mk0 f hf0) + D).support (by
      rw [ENat.card_eq_top_of_infinite]
      exact ENat.natCast_lt_top _)
  refine ⟨Units.mk0 f hf0, Units.mk0 g hg0, ?_⟩
  ext P
  have hfP := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hfD P
  have hgP := (mem_riemannRochSpace_iff_neg_le_ord hg0).mp hgD P
  have hZ : P ∈ (principal hF (Units.mk0 f hf0) + D).support ∨
      (principal hF (Units.mk0 f hf0) + D).coeff P = 0 := by
    by_cases h : (principal hF (Units.mk0 f hf0) + D).coeff P = 0
    · exact .inr h
    · exact .inl (WeilDivisor.mem_support_iff.mpr h)
  simp only [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0] at hZ
  simp only [WeilDivisor.coeff_inf, WeilDivisor.coeff_neg, coeff_principal, Units.val_mk0]
  rcases hZ with hZ | hZ
  · rw [hg P hZ]
    omega
  · omega

/-- **A base-point-free divisor is linearly equivalent to a pole divisor** over an infinite field:
for sections `s₀, s₁` of `D` with no common zero, the function `z = s₁ / s₀` has pole divisor
`D + div s₀`. -/
theorem IsBasePointFree.exists_poles_eq_add_principal [Infinite k] (hF : IsFunctionField k F)
    (hD : IsBasePointFree D) :
    ∃ z s : Fˣ, poles hF z = D + principal hF s := by
  obtain ⟨s₀, s₁, hs⟩ := hD.exists_principal_inf_principal_eq_neg hF
  refine ⟨s₁ / s₀, s₀, ?_⟩
  ext P
  have := congrArg (WeilDivisor.coeff · P) hs
  simp only [WeilDivisor.coeff_inf, WeilDivisor.coeff_neg, coeff_principal] at this
  simp only [coeff_poles, Units.val_div_eq_div_val, WeilDivisor.coeff_add, coeff_principal,
    P.ord_div s₁.ne_zero s₀.ne_zero]
  omega

end Divisor

end TauCeti
