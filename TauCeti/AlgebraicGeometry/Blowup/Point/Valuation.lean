/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic
import TauCeti.RingTheory.LocalRing.ResidueField.Map

/-!
# Valuations centred on a point blowup

Let `V` be a discrete valuation ring, `π` the blowup of a scheme `X` in a point `x`, with its
reduced structure, and `s' : Spec V ⟶ X'` a morphism to the blowup whose centre `z`, the image of
the closed point, lies over `x`. Write `φ : 𝒪_{X,x} → V` and `ψ : 𝒪_{X',z} → V` for the local
homomorphisms defined by `s' ≫ π` and by `s'`
(`AlgebraicGeometry.Scheme.stalkClosedPointTo`). Suppose that `φ a = u * φ b` with `φ b ≠ 0`,
where the residue of `u` is transcendental over `κ(x)`. Then `a` and `b` lie in the maximal ideal
of `x`, which generates at `z` the principal ideal `(d)` of a local equation of the exceptional
divisor, so `a = a' d` and `b = b' d` at `z`. The elements `a'` and `b'` have the same ratio `u`,
while the valuation of `ψ a'` is smaller than that of `φ a` by the positive valuation of `ψ d`
(`AlgebraicGeometry.Scheme.IdealSheafData.exists_addVal_lt_of_comp_blowupToBase`).

This is one step of Zariski's descent: blowing up the successive centres of a divisorial
valuation strictly lowers the valuation of the numerator `a`, so the centre eventually stops being
a closed point. The descent is carried out along towers of point blowups at regular surface points
in `TauCeti.AlgebraicGeometry.Blowup.Tower.Valuation`, and along normalized blowups of models of
curves in `TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Domination`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.exists_addVal_lt_of_comp_blowupToBase`: dividing by a
  local equation of the exceptional divisor keeps the ratio `u` and lowers the valuation of the
  numerator.

## References

* O. Zariski, *The reduction of the singularities of an algebraic surface*, Ann. of Math. (2) 40
  (1939), 639–689.
* [The Stacks Project, Lemma 54.5.3](https://stacks.math.columbia.edu/tag/0BBT), whose proof
  contains this argument for normalized blowups.
-/

public section

noncomputable section

open CategoryTheory IsLocalRing Polynomial TauCeti.AlgebraicGeometry
open IsDiscreteValuationRing (addVal addVal_mul addVal_eq_top_iff addVal_eq_zero_iff)

universe u

namespace AlgebraicGeometry

variable {V : CommRingCat.{u}} [IsDomain V] [IsDiscreteValuationRing V] {X : Scheme.{u}}

open Scheme.IdealSheafData

/-- At a point `z` over `x` of the blowup `π` of `X` at `x`, the maximal ideal of `𝒪_{X,x}`
generates a principal ideal `(d)` of `𝒪_z` with `d` in the maximal ideal: the image of every
non-unit of `𝒪_{X,x}` is a multiple of `d`. -/
private lemma exists_mul_eq_stalkMap {x : X} (P : X.IdealSheafData)
    (hP : P = vanishingIdeal ⟨closure {x}, isClosed_closure⟩) {z : P.blowup}
    (hz : P.blowupToBase z = x) :
    ∃ d ∈ maximalIdeal (P.blowup.presheaf.stalk z),
      ∀ w, ¬ IsUnit w → ∃ w', w' * d = (P.blowupToBase.stalkMap z).hom w := by
  -- The exceptional divisor is cut out at `z` by a single equation `d`.
  obtain ⟨d, -, hd⟩ := P.isEffectiveCartier_comap_blowupToBase.exists_stalkIdeal_eq_span_singleton z
  have hPz : P.stalkIdeal (P.blowupToBase z) = maximalIdeal _ := by
    rw [hz, hP]
    exact stalkIdeal_vanishingIdeal_closure_singleton_self _
  rw [stalkIdeal_comap, hPz] at hd
  refine ⟨d, ?_, fun w hw ↦ Ideal.mem_span_singleton'.mp ?_⟩
  · have : Ideal.span {d} ≤ maximalIdeal _ := by
      rw [← hd]
      exact Ideal.map_le_iff_le_comap.mpr fun w hw ↦ map_nonunit _ w hw
    exact this (Ideal.mem_span_singleton_self d)
  · rw [← hd]
    exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal w).mpr hw)

/-- **One step of Zariski's descent.** Let `π` be the blowup of `X` at a point `x`, with its
reduced structure, and `s'` a morphism from `Spec V` to the blowup whose centre `z` lies over `x`.
Let `a, b` in `𝒪_{X,x}` satisfy `φ a = u * φ b` for the local homomorphism `φ` defined by
`s' ≫ π`, with `φ b ≠ 0` and the residue of `u` transcendental over `κ(x)`. Then there are
`a', b'` in `𝒪_z` with the same ratio `u` and with `ψ a'` of strictly smaller valuation than
`φ a`, for the local homomorphism `ψ` defined by `s'`: dividing `a` and `b` by a local equation of
the exceptional divisor lowers the valuation by its positive valuation. -/
theorem Scheme.IdealSheafData.exists_addVal_lt_of_comp_blowupToBase {x : X}
    (P : X.IdealSheafData) (hP : P = vanishingIdeal ⟨closure {x}, isClosed_closure⟩)
    (s' : Spec V ⟶ P.blowup) (hx : P.blowupToBase (s' (closedPoint V)) = x)
    {a b : X.presheaf.stalk (P.blowupToBase (s' (closedPoint V)))} {u : V}
    (hab : (Scheme.stalkClosedPointTo (s' ≫ P.blowupToBase)).hom a =
      u * (Scheme.stalkClosedPointTo (s' ≫ P.blowupToBase)).hom b)
    (hb : (Scheme.stalkClosedPointTo (s' ≫ P.blowupToBase)).hom b ≠ 0)
    (hu : ∀ p : (ResidueField (X.presheaf.stalk (P.blowupToBase (s' (closedPoint V)))))[X],
      p.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo (s' ≫ P.blowupToBase)).hom)
        (IsLocalRing.residue V u) = 0 → p = 0) :
    ∃ a' b' : P.blowup.presheaf.stalk (s' (closedPoint V)),
      (Scheme.stalkClosedPointTo s').hom a' = u * (Scheme.stalkClosedPointTo s').hom b' ∧
      (Scheme.stalkClosedPointTo s').hom b' ≠ 0 ∧
      addVal V ((Scheme.stalkClosedPointTo s').hom a') <
        addVal V ((Scheme.stalkClosedPointTo (s' ≫ P.blowupToBase)).hom a) := by
  set φ := (Scheme.stalkClosedPointTo (s' ≫ P.blowupToBase)).hom
  set ψ := (Scheme.stalkClosedPointTo s').hom
  have hφ (w) : φ w = ψ ((P.blowupToBase.stalkMap (s' (closedPoint V))).hom w) :=
    Scheme.stalkClosedPointTo_comp_apply s' P.blowupToBase w
  obtain ⟨hu', ha, hb'⟩ := isUnit_and_not_isUnit_of_transcendental φ hab hu
  -- Divide `a` and `b` by the local equation `d` of the exceptional divisor.
  obtain ⟨d, hdm, hfac⟩ := exists_mul_eq_stalkMap P hP hx
  obtain ⟨a', ha'⟩ := hfac a ha
  obtain ⟨b', hb''⟩ := hfac b hb'
  have hφa : φ a = ψ a' * ψ d := (hφ a).trans (by rw [← ha', map_mul])
  have hφb : φ b = ψ b' * ψ d := (hφ b).trans (by rw [← hb'', map_mul])
  have hψd : ¬ IsUnit (ψ d) := (mem_maximalIdeal _).mp (map_nonunit ψ d hdm)
  have hψd0 : ψ d ≠ 0 := fun h ↦ hb (by rw [hφb, h, mul_zero])
  have hab' : ψ a' = u * ψ b' := mul_right_cancel₀ hψd0 (by rw [← hφa, mul_assoc, ← hφb, hab])
  have hb'0 : ψ b' ≠ 0 := fun h ↦ hb (by rw [hφb, h, zero_mul])
  refine ⟨a', b', hab', hb'0, ?_⟩
  -- The valuation drops by the positive valuation of `ψ d`.
  have h1 : addVal V (ψ a') ≠ ⊤ :=
    addVal_eq_top_iff.not.mpr (by rw [hab']; exact mul_ne_zero hu'.ne_zero hb'0)
  have h2 : addVal V (ψ d) ≠ 0 := addVal_eq_zero_iff.not.mpr hψd
  rw [hφa, addVal_mul]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h1
  rw [← hn]
  simpa using (ENat.add_lt_add_iff_left (ENat.natCast_ne_top n)).mpr (pos_iff_ne_zero.mpr h2)

end AlgebraicGeometry
