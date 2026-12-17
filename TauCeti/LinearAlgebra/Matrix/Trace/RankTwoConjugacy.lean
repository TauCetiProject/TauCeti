/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.Idempotent.Conjugacy
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.RingTheory.LocalRing.Quotient

/-!
# Conjugacy of rank-two matrix realizations with the same trace

Let `S` be a ring with an idempotent `e`, and let `ρ, ρ' : S → M₂(B)` be ring maps to `2 × 2`
matrices over a commutative ring `B` with the same trace, `tr ρ(u) = tr ρ'(u)`. Suppose
`tr ρ(e) = 1` and that the *off-diagonal pairing* `tr ρ(e y₀ (1 - e) z₀)` is a unit for some
`y₀, z₀`. When `ρ(e) = diag(1, 0)`, the pairing values are the products `b(y) c(z)` of the upper
right entry of `ρ(y)` and the lower left entry of `ρ(z)`. Over a local ring `B` some pairing
value is a unit exactly when some such product is nonzero in the residue field, that is, when the
reduction of `ρ` is not triangular in this basis; this is the residual absolute irreducibility
hypothesis of Carayol's theorem in the presence of an idempotent of trace one. This file proves,
over a local ring `B`:

* `ρ'` is conjugate to `ρ` by an invertible matrix
  (`Matrix.exists_innerAut_eq_of_trace_eq`);
* every matrix commuting with the image of `ρ` is scalar
  (`Matrix.mem_range_scalar_of_forall_commute`);
* if `ρ` and `ρ'` moreover agree modulo an ideal `I`, the conjugating matrix can be taken to be
  congruent to `1` modulo `I` (`Matrix.exists_innerAut_eq_of_trace_eq_of_map_eq`): `ρ` and `ρ'`
  are *strictly equivalent*;
* every ring map `S → M₂(B ⧸ I)` with the trace of `ρ` modulo `I` is the reduction of a conjugate
  of `ρ` (`Matrix.exists_map_innerAut_eq_of_trace_eq`).

The last two statements say that, at such a point, deformations of a residual realization and
deformations of its trace agree: a lift of the trace determines a lift of the realization, unique
up to strict equivalence. This is the matrix side of the comparison between pseudodeformation and
deformation rings at an absolutely irreducible point; with `2` invertible, the idempotent
`e = (1 + c) / 2` of an odd involution `c` supplies the hypothesis on `e`.

The proof normalizes: over a local ring an idempotent of trace one is conjugate to `diag(1, 0)`
(`Matrix.exists_semiconjBy_of_isIdempotentElem_of_trace_eq_one`), and a diagonal conjugation then
makes the upper right entry of `ρ(y₀)` equal to `1`. A ring map so normalized is determined by its
trace (`Matrix.apply_eq_of_trace_eq_of_apply_eq`), because its entries are the trace coordinates
`tr ρ(e u)`, `tr ρ((1 - e) u)`, `tr ρ(e u (1 - e) z₀) / tr ρ(e y₀ (1 - e) z₀)` and
`tr ρ(e y₀ (1 - e) u)`.

## Main results

* `Matrix.apply_eq_of_trace_eq_of_apply_eq`: normalized ring maps with the same trace are equal.
* `Matrix.exists_innerAut_apply_eq`: over a local ring, the normalization exists.
* `Matrix.exists_innerAut_eq_of_trace_eq`: ring maps with the same trace are conjugate.
* `Matrix.mem_range_scalar_of_forall_commute`: their commutant consists of scalars.
* `Matrix.exists_innerAut_eq_of_trace_eq_of_map_eq`: congruent ring maps with the same trace are
  conjugate by a matrix congruent to `1`.
* `Matrix.exists_map_innerAut_eq_of_trace_eq`: realizations of the reduced trace lift.

## References

* H. Carayol, *Formes modulaires et représentations galoisiennes à valeurs dans un anneau local
  complet*, in *p-adic monodromy and the Birch and Swinnerton-Dyer conjecture*, Contemp. Math.
  165 (1994), 213–237, Théorème 1 (representations over a local ring with the same trace and
  absolutely irreducible reduction are conjugate).
* J. Bellaïche, G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324 (2009), §1.3.
* L. Pan, *The Fontaine–Mazur conjecture in the residually reducible case*, J. Amer. Math. Soc. 35
  (2022), §§2.1.3–2.1.6.
-/

public section

open Matrix.GeneralLinearGroup

namespace Matrix

variable {B S F : Type*} [CommRing B] [Ring S] [FunLike F S (Matrix (Fin 2) (Fin 2) B)]
  [RingHomClass F S (Matrix (Fin 2) (Fin 2) B)] {e y₀ z₀ : S}

/-- **Normalized realizations are determined by their trace.** Two ring maps `ρ, ρ' : S → M₂(B)`
with the same trace, both sending `e` to `diag(1, 0)` and both with upper right entry `1` at `y₀`,
are equal, provided the pairing value `tr ρ(e y₀ (1 - e) z₀)` is a unit. -/
theorem apply_eq_of_trace_eq_of_apply_eq (ρ ρ' : F) (htr : ∀ u, (ρ' u).trace = (ρ u).trace)
    (hρe : ρ e = !![1, 0; 0, 0]) (hρ'e : ρ' e = !![1, 0; 0, 0]) (hρ₀ : ρ y₀ 0 1 = 1)
    (hρ'₀ : ρ' y₀ 0 1 = 1) (hu : IsUnit (ρ (e * y₀ * (1 - e) * z₀)).trace) (u : S) :
    ρ' u = ρ u := by
  have h₀₀ : ρ' u 0 0 = ρ u 0 0 := by
    rw [← trace_apply_mul_of_apply_eq ρ hρe, ← trace_apply_mul_of_apply_eq ρ' hρ'e, htr]
  have h₁₁ : ρ' u 1 1 = ρ u 1 1 := by
    rw [← trace_apply_one_sub_mul_of_apply_eq ρ hρe,
      ← trace_apply_one_sub_mul_of_apply_eq ρ' hρ'e, htr]
  have hx (y z : S) : ρ' y 0 1 * ρ' z 1 0 = ρ y 0 1 * ρ z 1 0 := by
    rw [← trace_apply_mul_mul_one_sub_mul_of_apply_eq ρ hρe,
      ← trace_apply_mul_mul_one_sub_mul_of_apply_eq ρ' hρ'e, htr]
  have h₁₀ (z : S) : ρ' z 1 0 = ρ z 1 0 := by
    simpa [hρ₀, hρ'₀] using hx y₀ z
  rw [trace_apply_mul_mul_one_sub_mul_of_apply_eq ρ hρe, hρ₀, one_mul] at hu
  have h₀₁ : ρ' u 0 1 = ρ u 0 1 := hu.mul_left_injective (by simpa [h₁₀] using hx u z₀)
  rw [eta_fin_two (ρ' u), eta_fin_two (ρ u), h₀₀, h₀₁, h₁₀, h₁₁]

/-- The conjugate `u ↦ g ρ(u) g⁻¹` of a ring map, as a ring map. -/
private noncomputable def conj (g : GL (Fin 2) B) (ρ : F) : S →+* Matrix (Fin 2) (Fin 2) B :=
  (innerAut g).toRingHom.comp (ρ : S →+* _)

private lemma conj_apply (g : GL (Fin 2) B) (ρ : F) (u : S) : conj g ρ u = innerAut g (ρ u) :=
  (rfl)

variable [IsLocalRing B]

/-- **Normalizing a realization.** Over a local ring `B`, if `e` is an idempotent with
`tr ρ(e) = 1` and the pairing value `tr ρ(e y₀ (1 - e) z₀)` is a unit, then some conjugate of
`ρ : S → M₂(B)` sends `e` to `diag(1, 0)` and has upper right entry `1` at `y₀`. -/
theorem exists_innerAut_apply_eq (ρ : F) (he : IsIdempotentElem e) (he1 : (ρ e).trace = 1)
    (hu : IsUnit (ρ (e * y₀ * (1 - e) * z₀)).trace) :
    ∃ g : GL (Fin 2) B, innerAut g (ρ e) = !![1, 0; 0, 0] ∧ innerAut g (ρ y₀) 0 1 = 1 := by
  obtain ⟨g₁, hg₁⟩ := exists_semiconjBy_of_isIdempotentElem_of_trace_eq_one (he.map ρ) he1
  have hσe : conj g₁ ρ e = !![1, 0; 0, 0] := by
    rw [conj_apply, innerAut_apply, hg₁.eq, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.mul_one]
  -- The conjugate `σ = g₁ ρ g₁⁻¹` sends `e` to `diag(1, 0)`, so its pairing value is
  -- `σ(y₀)₀₁ σ(z₀)₁₀`, and the upper right entry `σ(y₀)₀₁` is a unit.
  obtain ⟨s, hs⟩ : IsUnit (conj g₁ ρ y₀ 0 1) := by
    refine isUnit_of_mul_isUnit_left (y := conj g₁ ρ z₀ 1 0) ?_
    rwa [← trace_apply_mul_mul_one_sub_mul_of_apply_eq _ hσe, conj_apply, trace_innerAut]
  rw [conj_apply] at hσe hs
  -- Conjugating by `diag(1, s)` scales the upper right entry by `s⁻¹`.
  refine ⟨GeneralLinearGroup.diagonal ![1, s] * g₁, ?_, ?_⟩
  · rw [map_mul, AlgEquiv.mul_apply, hσe, innerAut_apply]
    ext i j
    rw [TauCeti.coe_diagGL_mul_mul_inv_apply]
    fin_cases i <;> fin_cases j <;> simp
  · rw [map_mul, AlgEquiv.mul_apply, innerAut_apply, TauCeti.coe_diagGL_mul_mul_inv_apply, ← hs]
    simp

/-- **Conjugacy of realizations with the same trace.** Over a local ring `B`, let
`ρ, ρ' : S → M₂(B)` be ring maps with the same trace, `e` an idempotent with `tr ρ(e) = 1`, and
suppose the pairing value `tr ρ(e y₀ (1 - e) z₀)` is a unit. Then `ρ'` is conjugate to `ρ` by an
invertible matrix. -/
theorem exists_innerAut_eq_of_trace_eq (ρ ρ' : F) (htr : ∀ u, (ρ' u).trace = (ρ u).trace)
    (he : IsIdempotentElem e) (he1 : (ρ e).trace = 1)
    (hu : IsUnit (ρ (e * y₀ * (1 - e) * z₀)).trace) :
    ∃ g : GL (Fin 2) B, ∀ u, ρ' u = innerAut g (ρ u) := by
  obtain ⟨g, hge, hg₀⟩ := exists_innerAut_apply_eq ρ he he1 hu
  obtain ⟨g', hg'e, hg'₀⟩ :=
    exists_innerAut_apply_eq ρ' he (by rw [htr, he1]) (by rw [htr]; exact hu)
  -- The two normalized conjugates have the same trace, hence are equal.
  have h := apply_eq_of_trace_eq_of_apply_eq (conj g ρ) (conj g' ρ')
    (fun u => by rw [conj_apply, conj_apply, trace_innerAut, trace_innerAut, htr]) hge hg'e hg₀
    hg'₀ (z₀ := z₀) (by rwa [conj_apply, trace_innerAut])
  refine ⟨g'⁻¹ * g, fun u => ?_⟩
  have hu' : innerAut g' (ρ' u) = innerAut g (ρ u) := by simpa only [conj_apply] using h u
  rw [map_mul, AlgEquiv.mul_apply, ← hu', ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel,
    map_one, AlgEquiv.one_apply]

/-- **The commutant of a realization is scalar.** Over a local ring `B`, if `e` is an idempotent
with `tr ρ(e) = 1` and the pairing value `tr ρ(e y₀ (1 - e) z₀)` is a unit, then every matrix
commuting with the image of `ρ : S → M₂(B)` is scalar. -/
theorem mem_range_scalar_of_forall_commute (ρ : F) (he : IsIdempotentElem e)
    (he1 : (ρ e).trace = 1) (hu : IsUnit (ρ (e * y₀ * (1 - e) * z₀)).trace)
    {M : Matrix (Fin 2) (Fin 2) B} (hM : ∀ u, Commute M (ρ u)) :
    M ∈ Set.range (scalar (Fin 2)) := by
  obtain ⟨g, hge, hg₀⟩ := exists_innerAut_apply_eq ρ he he1 hu
  -- After normalization `M` commutes with `diag(1, 0)` and with the matrix unit `E₀₁`.
  have hE : innerAut g (ρ (e * y₀ * (1 - e))) = !![0, 1; 0, 0] := by
    rw [map_mul, map_mul, map_sub, map_one, map_mul, map_mul, map_sub, map_one, hge,
      eta_fin_two (innerAut g (ρ y₀)), hg₀]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [one_fin_two]
  have h₁ := ((hM e).map (innerAut g)).eq
  have h₂ := ((hM (e * y₀ * (1 - e))).map (innerAut g)).eq
  rw [hge, eta_fin_two (innerAut g M)] at h₁
  rw [hE, eta_fin_two (innerAut g M)] at h₂
  simp only [mul_fin_two, mul_one, mul_zero, zero_mul, one_mul, add_zero, zero_add] at h₁ h₂
  have h₀₁ : innerAut g M 0 1 = 0 := by simpa using (congrFun (congrFun h₁ 0) 1).symm
  have h₁₀ : innerAut g M 1 0 = 0 := by simpa using congrFun (congrFun h₁ 1) 0
  have h₁₁ : innerAut g M 1 1 = innerAut g M 0 0 := by
    simpa using (congrFun (congrFun h₂ 0) 1).symm
  -- So the normalized `M` is the scalar matrix of its upper left entry, and so is `M`.
  set c := innerAut g M 0 0
  have hs : innerAut g M = scalar (Fin 2) c := by
    rw [eta_fin_two (innerAut g M)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [c, h₀₁, h₁₀, h₁₁]
  refine ⟨c, ?_⟩
  calc scalar (Fin 2) c = innerAut g⁻¹ (innerAut g M) := by
        rw [hs, innerAut_apply, ← (scalar_commute _ (fun _ => Commute.all _ _) _).eq,
          Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    _ = M := by rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]

/-- **Strict equivalence of congruent realizations.** Over a local ring `B`, let
`ρ, ρ' : S → M₂(B)` be ring maps with the same trace that agree modulo an ideal `I`, let `e` be an
idempotent with `tr ρ(e) = 1`, and suppose the pairing value `tr ρ(e y₀ (1 - e) z₀)` is a unit.
Then `ρ'` is conjugate to `ρ` by an invertible matrix congruent to `1` modulo `I`. -/
theorem exists_innerAut_eq_of_trace_eq_of_map_eq (I : Ideal B) (ρ ρ' : F)
    (htr : ∀ u, (ρ' u).trace = (ρ u).trace)
    (hI : ∀ u, (ρ' u).map (Ideal.Quotient.mk I) = (ρ u).map (Ideal.Quotient.mk I))
    (he : IsIdempotentElem e) (he1 : (ρ e).trace = 1)
    (hu : IsUnit (ρ (e * y₀ * (1 - e) * z₀)).trace) :
    ∃ g : GL (Fin 2) B, GeneralLinearGroup.map (Ideal.Quotient.mk I) g = 1 ∧
      ∀ u, ρ' u = innerAut g (ρ u) := by
  obtain ⟨g, hg⟩ := exists_innerAut_eq_of_trace_eq ρ ρ' htr he he1 hu
  rcases eq_or_ne I ⊤ with rfl | hItop
  · exact ⟨g, Subsingleton.elim _ _, hg⟩
  have := TauCeti.isLocalRing_quotient hItop
  have : IsLocalHom (Ideal.Quotient.mk I) := isLocalHom_of_le_jacobson
    (IsLocalRing.ringJacobson_eq_maximalIdeal B ▸ IsLocalRing.le_maximalIdeal hItop)
  set π := Ideal.Quotient.mk I
  -- The reduction `gbar` of `g` commutes with the reduction `ρbar` of `ρ`, hence is a scalar `c`.
  let ρbar : S →+* Matrix (Fin 2) (Fin 2) (B ⧸ I) := π.mapMatrix.comp (ρ : S →+* _)
  have htrbar (u : S) : (ρbar u).trace = π (ρ u).trace :=
    (AddMonoidHom.map_trace π (ρ u)).symm
  have hcomm (u : S) :
      Commute (GeneralLinearGroup.map π g : Matrix (Fin 2) (Fin 2) (B ⧸ I)) (ρbar u) := by
    have h : (ρ' u).map π = (innerAut g (ρ u)).map π := by rw [hg u]
    rw [hI u, map_innerAut_apply, innerAut_apply, Units.eq_mul_inv_iff_mul_eq] at h
    exact h.symm
  obtain ⟨c, hc⟩ := mem_range_scalar_of_forall_commute ρbar he
    (by rw [htrbar, he1, map_one]) (by rw [htrbar]; exact hu.map π) hcomm
  have hc0 : π (g 0 0) = c := by simpa using (congrFun (congrFun hc 0) 0).symm
  have hunit : IsUnit (g 0 0) := by
    refine (isUnit_map_iff π _).mp ?_
    have h := (Matrix.isUnit_iff_isUnit_det _).mp (GeneralLinearGroup.map π g).isUnit
    rw [← hc, det_fin_two] at h
    simpa [hc0] using h
  -- Dividing `g` by the unit `g₀₀` lifting `c` makes it congruent to `1` modulo `I`.
  refine ⟨g * (GeneralLinearGroup.scalar (Fin 2) hunit.unit)⁻¹, ?_, fun u => ?_⟩
  · rw [map_mul, map_inv, mul_inv_eq_one]
    refine Units.ext ?_
    rw [← hc, val_map_apply, coe_scalar]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc0]
  · rw [map_mul, map_inv, innerAut_scalar, inv_one, mul_one]
    exact hg u

/-- **Realizations of a reduced trace lift.** Over a local ring `B`, let `ρ : S → M₂(B)` be a ring
map, `e` an idempotent with `tr ρ(e) = 1`, and suppose the pairing value `tr ρ(e y₀ (1 - e) z₀)`
is a unit. Then every ring map `ρbar : S → M₂(B ⧸ I)` whose trace is the reduction of the trace of
`ρ` is the reduction of a conjugate of `ρ`. -/
theorem exists_map_innerAut_eq_of_trace_eq (I : Ideal B) (ρ : F) {F' : Type*}
    [FunLike F' S (Matrix (Fin 2) (Fin 2) (B ⧸ I))]
    [RingHomClass F' S (Matrix (Fin 2) (Fin 2) (B ⧸ I))] (ρbar : F')
    (htr : ∀ u, (ρbar u).trace = Ideal.Quotient.mk I (ρ u).trace) (he : IsIdempotentElem e)
    (he1 : (ρ e).trace = 1) (hu : IsUnit (ρ (e * y₀ * (1 - e) * z₀)).trace) :
    ∃ g : GL (Fin 2) B, ∀ u, (innerAut g (ρ u)).map (Ideal.Quotient.mk I) = ρbar u := by
  rcases eq_or_ne I ⊤ with rfl | hItop
  · exact ⟨1, fun u => Matrix.ext fun i j => Subsingleton.elim _ _⟩
  have := TauCeti.isLocalRing_quotient hItop
  have : IsLocalHom (Ideal.Quotient.mk I) := isLocalHom_of_le_jacobson
    (IsLocalRing.ringJacobson_eq_maximalIdeal B ▸ IsLocalRing.le_maximalIdeal hItop)
  set π := Ideal.Quotient.mk I
  -- The reduction of `ρ` and `ρbar` are conjugate over `B ⧸ I`, and `GL₂` lifts along `π`.
  let ρI : S →+* Matrix (Fin 2) (Fin 2) (B ⧸ I) := π.mapMatrix.comp (ρ : S →+* _)
  have htrI (u : S) : (ρI u).trace = π (ρ u).trace := (AddMonoidHom.map_trace π (ρ u)).symm
  obtain ⟨gbar, hgbar⟩ := exists_innerAut_eq_of_trace_eq ρI (ρbar : S →+* _)
    (fun u => by rw [RingHom.coe_coe, htr, htrI]) he (by rw [htrI, he1, map_one])
    (by rw [htrI]; exact hu.map π)
  obtain ⟨g, rfl⟩ := GeneralLinearGroup.map_surjective π Ideal.Quotient.mk_surjective gbar
  refine ⟨g, fun u => ?_⟩
  rw [map_innerAut_apply, ← RingHom.coe_coe ρbar, hgbar u]
  rfl

end Matrix
