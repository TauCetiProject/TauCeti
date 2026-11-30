/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Length
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Norm
import Mathlib.Algebra.Module.Projective
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.NumberTheory.Padics.Exp.Disc
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Length.Determinant

/-!
# Centres for the cokernel lengths of cyclotomic twists

For a `p`-adic integral endomorphism, the length of a twisted cokernel can be large only
when the twist exponent approaches one of finitely many `p`-adic centres. A presentation
by a finite free module bounds the cokernel length by the valuation of a determinant.
Each characteristic root of the lifted matrix contributes one centre, obtained by minimizing
its distance to the compact image of a `p`-adic power character.

This is the bound of Levent Alpöge's [`UpperTheory.V.PropA.exists_centres_level`][centres].
Here the scalar estimate uses the binomial character and compact minimization.

[centres]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/ExistsCentresLevel.lean
-/

public section

open scoped BigOperators

namespace TauCeti

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- For a scalar `z`, the norm of `u^(e * p^j) * z - 1` bounds the distance of `e` from
one `p`-adic centre, scaled by the distance of `u` from `1` and by `p⁻ʲ`. -/
private theorem exists_scalar_twist_centre {u : ℚ_[p]} (hu : ‖u - 1‖ < amiceRadius p 0)
    (j : ℕ) (z : ℂ_[p]) : ∃ s : ℤ_[p], ∀ e : ℕ,
      ‖(p : ℤ_[p]) ^ j‖ * ‖(e : ℤ_[p]) - s‖ * ‖u - 1‖ ≤
        ‖(algebraMap ℚ_[p] ℂ_[p] u) ^ (e * p ^ j) * z - 1‖ := by
  let hnil := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hu.trans (amiceRadius_lt_one 0))
  let ψ := PadicInt.addChar_of_value_at_one (p := p) (u - 1) hnil
  let ι := algebraMap ℚ_[p] ℂ_[p]
  let f : ℤ_[p] → ℂ_[p] := fun a ↦ ι (ψ ((p : ℤ_[p]) ^ j * a))
  have hnorm (a : ℤ_[p]) : ‖ψ a - 1‖ = ‖a‖ * ‖u - 1‖ :=
    norm_addChar_of_value_at_one_sub_one hu a
  have hunit (a : ℤ_[p]) : ‖ψ a‖ = 1 := by
    have ha : ‖ψ a - 1‖ < ‖(1 : ℚ_[p])‖ := by
      rw [hnorm, norm_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) a.norm_le_one).trans_lt
        (hu.trans (amiceRadius_lt_one 0))
    simpa only [norm_one] using Padic.norm_eq_of_norm_sub_lt_right ha
  have hdist (a b : ℤ_[p]) : ‖f a - f b‖ =
      ‖(p : ℤ_[p]) ^ j‖ * ‖a - b‖ * ‖u - 1‖ := by
    have heq : ψ ((p : ℤ_[p]) ^ j * a) - ψ ((p : ℤ_[p]) ^ j * b) =
        (ψ ((p : ℤ_[p]) ^ j * (a - b)) - 1) * ψ ((p : ℤ_[p]) ^ j * b) := by
      rw [sub_mul, one_mul, ← ψ.map_add_eq_mul, ← mul_add, sub_add_cancel]
    simp only [f, ι, ← map_sub, norm_algebraMap']
    rw [heq, norm_mul, hnorm, norm_mul, hunit, mul_one]
  have hnat (e : ℕ) : f e = ι u ^ (e * p ^ j) := by
    have he : (p : ℤ_[p]) ^ j * (e : ℤ_[p]) = (e * p ^ j) • (1 : ℤ_[p]) := by
      simp [mul_comm, nsmul_eq_mul]
    simp only [f, he, ψ.map_nsmul_eq_pow, ψ, PadicInt.addChar_of_value_at_one_def,
      add_sub_cancel, map_pow]
  have hf : Continuous f := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp <|
    (PadicInt.continuous_addChar_of_value_at_one hnil).comp (continuous_const.mul continuous_id)
  -- Minimize the error over all p-adic exponents, not just over the natural numbers.
  obtain ⟨s, _, hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (f := fun a ↦ ‖f a * z - 1‖) ((hf.mul continuous_const).sub continuous_const).norm.continuousOn
  refine ⟨s, fun e ↦ ?_⟩
  have hs' : ‖f s * z - 1‖ ≤ ‖f e * z - 1‖ := hs (Set.mem_univ _)
  rw [← hdist, ← hnat]
  by_cases hz : ‖z‖ = 1
  · have hd : ‖(f e * z - 1) - (f s * z - 1)‖ ≤ max ‖f e * z - 1‖ ‖f s * z - 1‖ := by
      simpa only [← sub_eq_add_neg, norm_neg] using
        IsUltrametricDist.norm_add_le_max (f e * z - 1) (-(f s * z - 1))
    rwa [sub_sub_sub_cancel_right, ← sub_mul, norm_mul, hz, mul_one, max_eq_left hs'] at hd
  · have hzne : ‖f e * z‖ ≠ ‖(1 : ℂ_[p])‖ := by
      simpa [f, ι, norm_mul, hunit] using hz
    rw [sub_eq_add_neg (f e * z), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by simpa only [norm_neg] using hzne), norm_neg, norm_one]
    calc
      ‖f e - f s‖ ≤ 1 := by
        simpa [← sub_eq_add_neg, f, ι, hunit] using
          IsUltrametricDist.norm_add_le_max (f e) (-(f s))
      _ ≤ _ := le_max_right _ _

/-- One centre per row of a `p`-adic integral matrix bounds the determinant of every cyclotomic
twist at level `j`, in divisibility form. The same centres work for all natural exponents. -/
theorem _root_.Matrix.exists_twist_centres_det_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ_[p]) {u : ℤ_[p]} (hu : ‖u - 1‖ < amiceRadius p 0) (j : ℕ) :
    ∃ s : ι → ℤ_[p], ∀ e : ℕ, ((u ^ (e * p ^ j)) • A ^ (p ^ j) - 1).det ∣
      ∏ i, ((p : ℤ_[p]) ^ j * ((e : ℤ_[p]) - s i) * (u - 1)) := by
  let φ : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have hφ (x : ℤ_[p]) : ‖φ x‖ = ‖x‖ := by
    simp [φ, norm_algebraMap', PadicInt.norm_coe]
  let B := φ.mapMatrix A
  let l := B.charpoly.roots.toList
  have hcard : Fintype.card ι = l.length := by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim]
  let ix := Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin _).symm)
  let z : ι → ℂ_[p] := fun i ↦ l[ix i]
  have hnorm : ‖(u : ℚ_[p]) - 1‖ = ‖u - 1‖ := by
    rw [← PadicInt.norm_coe (u - 1), PadicInt.coe_sub, PadicInt.coe_one]
  choose s hs using fun i ↦ exists_scalar_twist_centre (hnorm.trans_lt hu) j (z i ^ (p ^ j))
  refine ⟨s, fun e ↦ PadicInt.dvd_of_norm_le ?_⟩
  let w := φ u ^ (e * p ^ j)
  let q : (ℂ_[p])[X] := C w * X ^ (p ^ j) - 1
  have hdet : φ (((u ^ (e * p ^ j)) • A ^ (p ^ j) - 1).det) = (aeval B q).det := by
    rw [φ.map_det]
    congr 1
    simp only [q, map_sub, map_mul, map_pow, map_one, aeval_C, aeval_X,
      RingHom.mapMatrix_apply, Matrix.map_pow, Matrix.map_smul' _ _ _ (map_mul φ), B, w]
    rw [← map_pow (algebraMap ℂ_[p] (Matrix ι ι ℂ_[p])), ← Algebra.smul_def]
  have hprod : (aeval B q).det = ∏ i, q.eval (z i) := by
    rw [Matrix.det_aeval_eq_prod_roots_charpoly, ← Multiset.coe_toList B.charpoly.roots,
      Multiset.map_coe, Multiset.prod_coe, ← List.ofFn_getElem_eq_map, List.prod_ofFn]
    exact (Equiv.prod_comp ix fun i ↦ q.eval l[i]).symm
  rw [← hφ (((u ^ (e * p ^ j)) • A ^ (p ^ j) - 1).det), hdet, hprod, norm_prod, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro i _
  simpa only [norm_mul, q, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, w, φ,
    RingHom.comp_apply, PadicInt.Coe.ringHom_apply, hnorm] using hs i e

/-- Given a surjection from `ℤ_p^ι` onto `M`, there are `#ι` centres that bound the length of
the cokernel of `u^(e * p^j) • g^(p^j) - 1` simultaneously for all natural exponents `e`.
The valuations are extended natural numbers, so a centre equal to `e` gives an infinite bound.
The disc condition holds if `vₚ(u - 1) ≥ 1` at an odd prime or `v₂(u - 1) ≥ 2` at `p = 2`. -/
theorem _root_.LinearMap.exists_twist_centres_length_quotient_range_le {ι M : Type*} [Fintype ι]
    [AddCommGroup M] [Module ℤ_[p] M] (g : Module.End ℤ_[p] M)
    (π : (ι → ℤ_[p]) →ₗ[ℤ_[p]] M) (hπ : Function.Surjective π)
    {u : ℤ_[p]} (hu : ‖u - 1‖ < amiceRadius p 0) (j : ℕ) :
    ∃ s : ι → ℤ_[p], ∀ e : ℕ,
      Module.length ℤ_[p] (M ⧸ LinearMap.range (u ^ (e * p ^ j) • g ^ (p ^ j) - 1)) ≤
        ∑ i, ((j : ℕ∞) + IsDiscreteValuationRing.addVal ℤ_[p] (u - 1) +
          IsDiscreteValuationRing.addVal ℤ_[p] ((e : ℤ_[p]) - s i)) := by
  classical
  obtain ⟨G, hG⟩ := Module.projective_lifting_property π (g.comp π) hπ
  let A := Matrix.toLinAlgEquiv'.symm G
  obtain ⟨s, hs⟩ := A.exists_twist_centres_det_dvd hu j
  refine ⟨s, fun e ↦ ?_⟩
  let B := (u ^ (e * p ^ j)) • A ^ (p ^ j) - 1
  let f := (u ^ (e * p ^ j)) • g ^ (p ^ j) - 1
  have hpow : Function.Semiconj π (⇑(G ^ (p ^ j))) (⇑(g ^ (p ^ j))) := by
    have hbase : Function.Semiconj π G g := fun x ↦ LinearMap.congr_fun hG x
    simpa only [Function.Semiconj, pow_apply_eq_iterate] using hbase.iterate_right (p ^ j)
  have hlin : Matrix.toLinAlgEquiv' B = u ^ (e * p ^ j) • G ^ (p ^ j) - 1 := by
    simp [B, A]
  have hsub : B.mulVecLin.range ≤ f.range.comap π := by
    rintro _ ⟨x, rfl⟩
    refine ⟨π x, ?_⟩
    have hx : π ((Matrix.toLinAlgEquiv' B) x) = f (π x) := by
      simp only [hlin, f, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        map_sub, map_smul, hpow x]
    simpa only [Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply] using hx.symm
  have hlen : Module.length ℤ_[p] (M ⧸ f.range) ≤ Ring.ord ℤ_[p] B.det := by
    by_cases hdet : B.det = 0
    · rw [hdet, Ring.ord_eq_addVal, IsDiscreteValuationRing.addVal_zero]
      exact le_top
    rw [← Matrix.length_quotient_range_mulVecLin_eq_ord_det B hdet]
    exact Module.length_le_of_surjective _ (Submodule.mapQ_surjective _ _ π hsub hπ)
  refine hlen.trans ((Ring.ord_le_ord_of_dvd (hs e)).trans_eq ?_)
  let v := IsDiscreteValuationRing.addVal ℤ_[p]
  let ψ : ℤ_[p] →* Multiplicative ℕ∞ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (v x)
      map_one' := congrArg Multiplicative.ofAdd v.map_one
      map_mul' := fun x y ↦ congrArg Multiplicative.ofAdd (v.map_mul x y) }
  have hsum (a : ι → ℤ_[p]) : v (∏ i, a i) = ∑ i, v (a i) := by
    simpa only [toAdd_prod, ψ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      using congrArg Multiplicative.toAdd (map_prod ψ a Finset.univ)
  rw [Ring.ord_eq_addVal, hsum]
  simp only [v, AddValuation.map_mul, AddValuation.map_pow,
    IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p, nsmul_one, add_right_comm]

end TauCeti
