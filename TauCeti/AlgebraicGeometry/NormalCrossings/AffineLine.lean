/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.NormalCrossings.Strict
public import TauCeti.AlgebraicGeometry.NormalCrossings.Relative
import Mathlib.Algebra.MvPolynomial.Equiv
import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.RelativeTransversality
import TauCeti.AlgebraicGeometry.AffineSpace.Line
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Strict normal crossings on the affine line

Over an arbitrary field `k`, the reduced closed subscheme supported at a closed point of the
affine line is an absolute strict normal crossings divisor. The origin `V(X) ⊂ 𝔸¹_k` is a
relative strict normal crossings divisor over `Spec k` (`isRelativeStrictNormalCrossings_origin`).
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

open scoped Polynomial in
/-- Each closed point of the affine line over a field is an absolute strict normal crossings
divisor. -/
theorem _root_.Ideal.isStrictNormalCrossings_ofIdealSpec_polynomial {k : Type u} [Field k]
    (I : Ideal (Polynomial k)) [I.IsMaximal] :
    (ofIdealSpec (R := .of (Polynomial k)) I).IsStrictNormalCrossings := by
  let D := ofIdealSpec (R := .of (Polynomial k)) I
  let pt : Spec (.of (Polynomial k)) :=
    (⟨I, (‹I.IsMaximal›).isPrime⟩ : PrimeSpectrum (Polynomial k))
  have hD : D =
      vanishingIdeal (X := Spec (.of (Polynomial k))) ⟨closure {pt}, isClosed_closure⟩ :=
    (vanishingIdeal_closure_singleton_eq_ofIdealTop (R := .of (Polynomial k)) pt).symm
  have hclosed : IsClosed ({pt} : Set (Spec (.of (Polynomial k)))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal pt).mpr inferInstance
  have hpt : ∀ x ∈ D.support, x = pt := fun x hx ↦ by
    rw [← SetLike.mem_coe, hD, coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk,
      hclosed.closure_eq] at hx
    exact Set.mem_singleton_iff.mp hx
  have hstalk : D.stalkIdeal pt =
      IsLocalRing.maximalIdeal ((Spec (.of (Polynomial k))).presheaf.stalk pt) := by
    rw [hD, stalkIdeal_vanishingIdeal_closure_singleton_self]
  have hsub_pt (y : D.subscheme) : D.subschemeι y = pt :=
    hpt _ (by rw [← SetLike.mem_coe, ← D.range_subschemeι]; exact ⟨y, rfl⟩)
  have hsub_field (y : D.subscheme) :
      IsField (D.subscheme.presheaf.stalk y) := by
    have hst := D.stalkQuotientStalkIdealEquiv y
    rw [hsub_pt y, hstalk] at hst
    exact MulEquiv.isField (Ideal.Quotient.field _).toIsField hst.symm.toMulEquiv
  have := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  have : TauCeti.AlgebraicGeometry.IsRegular D.subscheme :=
    ⟨fun y ↦ by let := (hsub_field y).toField; infer_instance⟩
  have hdim := ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
    (Spec.algebraMap k k[X]) 1).mp inferInstance).2 pt hclosed
  exact isStrictNormalCrossings_of_isRegular (fun _ _ ↦ inferInstance) fun y ↦ by
    rw [hsub_pt y, hdim, Nat.cast_one, ringKrullDim_eq_zero_of_isField (hsub_field y), zero_add]

open scoped Polynomial in
/-- `V(X)` is a relative strict normal crossings divisor on `𝔸¹_k` over `Spec k`. -/
theorem isRelativeStrictNormalCrossings_origin {k : Type u} [Field k] :
    (ofIdealSpec (R := .of (Polynomial k))
      (Ideal.span {Polynomial.X})).IsRelativeStrictNormalCrossings (Spec.algebraMap k k[X]) :=
  let e := MvPolynomial.uniqueAlgEquiv k (Fin 1)
  TauCeti.SmoothPair.AlgebraicChart.isRelativeStrictNormalCrossings
    (K := k) (R := .of (Polynomial k)) (σ := Polynomial.C) (I := Ideal.span {Polynomial.X})
    { n := 1, r := 1, le := le_rfl, coord := e.toRingHom
      coord_comp_C := RingHom.ext fun a ↦ e.commutes a
      etale := RingHom.Etale.of_bijective e.bijective
      ideal_eq := by simp only [Fin.prod_univ_one]; congr 2; simp [e] }

end AlgebraicGeometry.Scheme.IdealSheafData
