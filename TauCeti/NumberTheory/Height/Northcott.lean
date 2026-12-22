/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.Order.Northcott
public import TauCeti.LinearAlgebra.Projectivization.Basic
public import TauCeti.NumberTheory.Height.Basic
public import TauCeti.NumberTheory.Height.ProjectiveTuple
import TauCeti.NumberTheory.Height.Absolute

/-!
# The Northcott property on projective space

If a field has finitely many elements of bounded scalar height, its finite-dimensional
projective spaces have finitely many points of bounded multiplicative or logarithmic height.
The instances allow callers to use `Northcott.finite_le` and `Northcott.exists_min_image`.
Over a number field the scalar hypothesis follows from Mathlib's number-field instance.

As a consequence, the nonzero tuples of bounded height lie on finitely many lines
(`Real.exists_finset_finrank_eq_one_forall_exists_mem_of_mulHeight_le`). This is how points of
small height are disposed of in finiteness statements about subspaces, such as the Subspace
Theorem.

Normalizing a nonzero coordinate to `1` bounds the scalar height of every coordinate of the
representative by the projective height. Such representatives form a finite product of finite
scalar sublevel sets. The statement concerns projective points: tuple heights are invariant
under nonzero scaling, so bounded-height tuples need not form a finite set.

The same normalization proves Northcott's theorem over an algebraic closure of `ℚ`, for the
absolute height `TauCeti.absoluteProjectiveTupleHeight`: in a field of characteristic zero,
projective space has only finitely many points of bounded degree and bounded absolute height
(`TauCeti.finite_setOf_absoluteProjectiveTupleHeight_le`). Here a point has degree at most `D`
when some representative has algebraic coordinates generating a field of degree at most `D`
over `ℚ`. Normalizing a nonzero coordinate to `1` keeps the coordinates in that field, so each
coordinate has degree at most `D`, and bounds its absolute height by that of the point. The
bounded-degree Northcott theorem for algebraic numbers, `TauCeti.finite_setOf_absMulHeight₁_le`,
then leaves finitely many choices for each coordinate. Both bounds are needed: there are
infinitely many roots of unity, all of absolute height one, and infinitely many rationals.

## References

The proof is adapted from Ralf Stephan's `ArithmeticHeights/Northcott.lean` in
[`rwst/Subspace-Theorems`](https://github.com/rwst/Subspace-Theorems/blob/e443c2479e19f7665b31d8e94e2317c8ced1ca06/ArithmeticHeights/Northcott.lean),
commit `e443c2479e19f7665b31d8e94e2317c8ced1ca06` (Apache 2.0).
The mathematical argument is Hindry–Silverman, *Diophantine Geometry: An Introduction*,
Theorem B.2.3, for points over a fixed number field; see also Bombieri–Gubler,
*Heights in Diophantine Geometry*, Theorem 2.4.9, specialized to projective space and degree `1`.
For points of bounded degree over an algebraic closure of `ℚ`, see Bombieri–Gubler,
Theorem 1.6.8.
-/

public section

namespace Projectivization

open Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]

/-- Projective multiplicative height has the Northcott property whenever scalar multiplicative
height does. In particular, this applies to every number field. -/
instance instNorthcottMulHeight [Northcott (mulHeight₁ (K := K))] :
    Northcott (mulHeight (K := K) (ι := ι)) where
  finite_le B := by
    have hpi : {v : ι → K | ∀ i, mulHeight₁ (v i) ≤ B}.Finite :=
      Set.Finite.pi' fun _ : ι ↦ Northcott.finite_le (h := mulHeight₁ (K := K)) B
    have hsub : (Subtype.val ⁻¹' {v : ι → K | ∀ i, mulHeight₁ (v i) ≤ B} :
        Set {w : ι → K // w ≠ 0}).Finite :=
      hpi.preimage Subtype.val_injective.injOn
    refine (hsub.image (mk' K)).subset ?_
    rintro x hx
    obtain ⟨v, hv, i₀, hi₀, -, rfl⟩ := exists_rep_apply_eq_one x
    refine ⟨⟨v, hv⟩, fun i ↦ ?_, rfl⟩
    have h := mulHeight₁_div_le_mulHeight v i i₀
    rw [hi₀, div_one] at h
    exact h.trans (by rwa [← mulHeight_mk hv])

/-- Projective logarithmic height has the Northcott property whenever projective multiplicative
height does, and hence whenever scalar multiplicative height does. -/
instance instNorthcottLogHeight [Northcott (mulHeight (K := K) (ι := ι))] :
    Northcott (logHeight (K := K) (ι := ι)) := by
  have heq : logHeight (K := K) (ι := ι) = Real.log ∘ mulHeight :=
    funext logHeight_eq_log_mulHeight
  rw [heq]
  exact Northcott.comp_of_bddAbove _ _ fun B ↦
    bddAbove_def.mpr ⟨Real.exp B, fun _ ↦ Real.le_exp_of_log_le⟩

end Projectivization

namespace Real

open Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]

/-- The nonzero tuples of bounded height lie on finitely many lines: if the projective height has
the Northcott property, then for every `B` there are finitely many one-dimensional subspaces of
`ι → K` such that every nonzero `x` with `mulHeight x ≤ B` lies in one of them. The instance
`Projectivization.instNorthcottMulHeight` supplies the Northcott property from that of the scalar
height, for instance over a number field. -/
theorem exists_finset_finrank_eq_one_forall_exists_mem_of_mulHeight_le
    [Northcott (Projectivization.mulHeight (K := K) (ι := ι))] (B : ℝ) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, Module.finrank K W = 1) ∧
      ∀ x : ι → K, x ≠ 0 → mulHeight x ≤ B → ∃ W ∈ T, x ∈ W := by
  classical
  have h := (Northcott.finite_le (h := Projectivization.mulHeight (K := K) (ι := ι)) B).image
    Projectivization.submodule
  refine ⟨h.toFinset, fun W hW ↦ ?_, fun x hx hB ↦
    ⟨K ∙ x, h.mem_toFinset.mpr ?_, Submodule.mem_span_singleton_self x⟩⟩
  · obtain ⟨p, -, rfl⟩ := h.mem_toFinset.mp hW
    exact p.finrank_submodule
  · exact ⟨Projectivization.mk K x hx, by rwa [Set.mem_ofPred_eq, Projectivization.mulHeight_mk],
      Projectivization.submodule_mk x hx⟩

end Real

namespace TauCeti

open IntermediateField Module NumberField

variable {F : Type*} [Field F] [CharZero F] {ι : Type*} [Finite ι]

/-- **Northcott's theorem for projective space over an algebraic closure of `ℚ`.** In a field `F`
of characteristic zero there are only finitely many points of the projective space of `ι → F`
that have degree at most `D` and absolute height at most `B`. A point has degree at most `D` and
height at most `B` when it has a representative `x` with algebraic coordinates, generating a field
`ℚ(x)` of degree at most `D` over `ℚ`, and with `TauCeti.absoluteProjectiveTupleHeight x ≤ B`. -/
theorem finite_setOf_absoluteProjectiveTupleHeight_le (D : ℕ) (B : ℝ) :
    {p : Projectivization F (ι → F) | ∃ (x : ι → F) (hx : x ≠ 0),
      Projectivization.mk F x hx = p ∧ (∀ i, IsAlgebraic ℚ (x i)) ∧
      finrank ℚ (adjoin ℚ (Set.range x)) ≤ D ∧ absoluteProjectiveTupleHeight x ≤ B}.Finite := by
  have hpi : {v : ι → F | ∀ i, IsAlgebraic ℚ (v i) ∧ (minpoly ℚ (v i)).natDegree ≤ D ∧
      absMulHeight₁ (v i) ≤ B}.Finite :=
    Set.Finite.pi' fun _ ↦ finite_setOf_absMulHeight₁_le D B
  refine ((hpi.preimage Subtype.val_injective.injOn).image (Projectivization.mk' F)).subset ?_
  rintro _ ⟨x, hx, rfl, halg, hD, hB⟩
  -- Normalize the coordinate `i₀` to `1`: the representative `v = (x i₀)⁻¹ • x`.
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hc : (x i₀)⁻¹ ≠ 0 := inv_ne_zero hi₀
  have hcalg : IsAlgebraic ℚ (x i₀)⁻¹ := (halg i₀).inv
  have : FiniteDimensional ℚ (adjoin ℚ (Set.range x)) :=
    finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (halg i).isIntegral)
  have hvalg (i : ι) : IsAlgebraic ℚ (((x i₀)⁻¹ • x) i) := hcalg.mul (halg i)
  refine ⟨⟨(x i₀)⁻¹ • x, smul_ne_zero hc hx⟩, fun i ↦ ⟨hvalg i, ?_, ?_⟩,
    (Projectivization.mk_eq_mk_iff' F _ _ _ hx).mpr ⟨_, rfl⟩⟩
  · -- The coordinate `v i` lies in `ℚ(x)`, so its degree is at most `[ℚ(x) : ℚ] ≤ D`.
    have hmem : ((x i₀)⁻¹ • x) i ∈ adjoin ℚ (Set.range x) :=
      mul_mem (inv_mem (subset_adjoin ℚ _ ⟨i₀, rfl⟩)) (subset_adjoin ℚ _ ⟨i, rfl⟩)
    rw [← adjoin.finrank (hvalg i).isIntegral]
    exact (finrank_le_of_le_right (adjoin_simple_le_iff.mpr hmem)).trans hD
  · -- `H(v i) = H(v i, v i₀) ≤ H(v) = H(x) ≤ B`.
    have hpair : ![((x i₀)⁻¹ • x) i, 1] = ((x i₀)⁻¹ • x) ∘ ![i, i₀] := by
      ext j
      fin_cases j <;> simp [hi₀]
    rw [absMulHeight₁_eq_absoluteProjectiveTupleHeight, hpair]
    exact (absoluteProjectiveTupleHeight_comp_le hvalg _).trans
      ((absoluteProjectiveTupleHeight_smul x hc hcalg).trans_le hB)

end TauCeti
