/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Unramified.Restriction
public import TauCeti.NumberTheory.WeilNumber.Power
public import TauCeti.NumberTheory.WeilPolynomial.Power

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Charpoly.Aeval.Resultant

/-!
# Geometric Frobenius weights under restriction

Let `L/K` be a finite separable extension of nonarchimedean local fields of residue degree `f`,
with a chosen `K`-embedding of `L` into the separable closure of `K`. Geometric Frobenius acts
on the restricted unramified representation as the `f`-th power of the original action.
Its characteristic polynomial is the Weil power of the original polynomial, with all root
multiplicities.
This preserves descent of the polynomial to a coefficient ring, in particular to the integers.
Purity keeps the same weight because the residue cardinality is also raised to the `f`-th power.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), (1.2.5)(i).
-/

public section

open IsLocalRing Polynomial ValuativeRel

namespace TauCeti.ContinuousRep

variable {K L : Type*}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

variable (i : L →ₐ[K] SeparableClosure K)

section Coefficients

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] [TopologicalSpace M]
  [Module.Free A M] [Module.Finite A M] {ρ : ContinuousRep (Field.absoluteGaloisGroup K) A M}

/-- The geometric Frobenius polynomial of the restriction of an unramified representation is
the Weil power of the original polynomial at the residue degree of the extension. -/
theorem IsUnramified.frobCharpolyGeom_res_eq_weilPower (h : ρ.IsUnramified) :
    (ρ.res (continuousAbsoluteGaloisGroupExtend K L i)).frobCharpolyGeom =
      weilPower ρ.frobCharpolyGeom_monic (inertiaDegree K L) := by
  rw [h.frobCharpolyGeom_res_continuousAbsoluteGaloisGroupExtend i, weilPower_eq_resultant,
    frobCharpolyGeom_def, ← aeval_X_pow (R := A),
    LinearMap.charpoly_aeval_eq_resultant _ _ (natDegree_X_pow_le _)]

/-- A monic polynomial over a coefficient ring realizing the geometric Frobenius polynomial
of an unramified representation gives an explicit realization after restriction, by taking its
Weil power. -/
theorem IsUnramified.map_weilPower_eq_frobCharpolyGeom_res {S : Type*} [CommRing S]
    (h : ρ.IsUnramified) (φ : S →+* A) {P : S[X]} (hP : P.Monic)
    (hmap : P.map φ = ρ.frobCharpolyGeom) :
    (weilPower hP (inertiaDegree K L)).map φ =
      (ρ.res (continuousAbsoluteGaloisGroupExtend K L i)).frobCharpolyGeom := by
  rw [h.frobCharpolyGeom_res_eq_weilPower i, map_weilPower]
  congr 1

/-- If the geometric Frobenius polynomial of an unramified representation has a lift to a
coefficient ring, then so does the geometric Frobenius polynomial after restriction. Taking
the coefficient ring to be `ℤ` gives preservation of integer Frobenius polynomials. -/
theorem IsUnramified.frobCharpolyGeom_res_mem_lifts {S : Type*} [CommRing S]
    (h : ρ.IsUnramified) {φ : S →+* A} (hP : ρ.frobCharpolyGeom ∈ lifts φ) :
    (ρ.res (continuousAbsoluteGaloisGroupExtend K L i)).frobCharpolyGeom ∈ lifts φ := by
  obtain ⟨P, hmap, -, hmonic⟩ := lifts_and_natDegree_eq_and_monic hP ρ.frobCharpolyGeom_monic
  exact (mem_lifts _).mpr
    ⟨weilPower hmonic _, h.map_weilPower_eq_frobCharpolyGeom_res i φ hmonic hmap⟩

end Coefficients

section Purity

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V] [TopologicalSpace V]
  [FiniteDimensional E V] {ρ : ContinuousRep (Field.absoluteGaloisGroup K) E V}

/-- Geometric Frobenius of an unramified representation has weight `w` over the base field
if and only if it has weight `w` after restriction. Each side uses its own residue cardinality
and tests the roots in an algebraic closure of the coefficient field. -/
theorem IsUnramified.isWeilNumber_frobCharpolyGeom_res_iff [Algebra ℚ E]
    (h : ρ.IsUnramified) {w : ℤ} :
    (∀ α ∈ (ρ.res (continuousAbsoluteGaloisGroupExtend K L i)).frobCharpolyGeom.aroots
        (AlgebraicClosure E), IsWeilNumber (Nat.card 𝓀[L] : ℝ) w α) ↔
      ∀ α ∈ ρ.frobCharpolyGeom.aroots (AlgebraicClosure E),
        IsWeilNumber (Nat.card 𝓀[K] : ℝ) w α := by
  rw [h.frobCharpolyGeom_res_continuousAbsoluteGaloisGroupExtend i, frobCharpolyGeom_def,
    natCard_residueField K L, Nat.cast_pow, ← isPure_iff_forall_mem_aroots,
    ← isPure_iff_forall_mem_aroots]
  exact isPure_pow_iff (inertiaDegree_pos (K := K) (L := L)).ne' (Nat.cast_nonneg _)

/-- Chosen-embedding purity of geometric Frobenius is preserved and detected by restriction of
an unramified representation. Both weights are computed using the corresponding residue
cardinality and the same complex embedding. -/
theorem IsUnramified.isIotaPure_frobCharpolyGeom_res_iff (h : ρ.IsUnramified) (ι : E →+* ℂ)
    {w : ℝ} :
    (∀ α ∈
        ((ρ.res (continuousAbsoluteGaloisGroupExtend K L i)).frobCharpolyGeom.map ι).roots,
        ‖α‖ = (Nat.card 𝓀[L] : ℝ) ^ (w / 2)) ↔
      ∀ α ∈ (ρ.frobCharpolyGeom.map ι).roots,
        ‖α‖ = (Nat.card 𝓀[K] : ℝ) ^ (w / 2) := by
  let _ := ι.toAlgebra
  have hK : 1 < (Nat.card 𝓀[K] : ℝ) := by exact_mod_cast Finite.one_lt_card (α := 𝓀[K])
  have hf := (inertiaDegree_pos (K := K) (L := L)).ne'
  have hL : 1 < (Nat.card 𝓀[K] : ℝ) ^ inertiaDegree K L := one_lt_pow₀ hK hf
  rw [h.frobCharpolyGeom_res_continuousAbsoluteGaloisGroupExtend i, frobCharpolyGeom_def,
    natCard_residueField K L, Nat.cast_pow, ← RingHom.algebraMap_toAlgebra ι, ← aroots_def,
    ← aroots_def]
  simpa only [isIotaPure_iff_norm_apply_eq (zero_lt_one.trans hK) hK.ne',
    isIotaPure_iff_norm_apply_eq (zero_lt_one.trans hL) hL.ne', RingHom.id_apply] using
    (forall_isIotaPure_aroots_charpoly_pow_iff (ι := RingHom.id ℂ)
      (IsAlgClosed.splits _) hf (F := ρ (arithFrobLift K)⁻¹) (β := w) (q := Nat.card 𝓀[K]))

end Purity

end TauCeti.ContinuousRep
