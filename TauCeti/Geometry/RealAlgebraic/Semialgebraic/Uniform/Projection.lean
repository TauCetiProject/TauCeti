/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Uniform.TarskiQuery
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Geometry.RealAlgebraic.SignDetermination.WholeLine

/-!
# Uniform projection over real closed fields

`isUniformlySemialgebraic_exists_sign_eval_map_eq` tests whether a sign condition on a
parametric family is realizable on the line. First fix which polynomials specialize to
zero. The product of the others then specializes to the sampling polynomial. The test
`SignDetermination.exists_sign_eval_eq_iff_tarskiQuery` uses Tarski queries at roots of
the sampling polynomial times its derivative, together with signs at both ends of the line.

`IsUniformlySemialgebraic.exists_optionElim` and `IsUniformlySemialgebraic.exists_sumElim`
eliminate one variable and an arbitrary block of variables, respectively. The resulting
integer polynomials and the condition on their signs are independent of the field.

## References

* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Theorem 1.4.2.
* S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second
  edition, Theorem 2.76. Here signed subresultant coefficients compute the Tarski queries.
* B. Braams, `lean-POLY` (ee86ee8), `POLY/Semialgebraic/Projection.lean`, for a prior
  formalization of uniform realizability and one-coordinate projection.
-/

public section

namespace TauCeti

open Polynomial hiding aeval
open MvPolynomial (aeval)
open SignType SignDetermination
open scoped Matrix

universe u

variable {σ ι : Type*}

/-- A fixed sign vector is realizable on a finite family of specialized univariate
polynomials precisely on a uniformly semialgebraic family of parameter values. -/
theorem isUniformlySemialgebraic_exists_sign_eval_map_eq [Finite ι]
    (Q : ι → (MvPolynomial σ ℤ)[X]) (τ : ι → SignType) :
    IsUniformlySemialgebraic.{u} fun R _ _ _ _ x =>
      ∃ t : R, ∀ i, sign (((Q i).map (aeval x).toRingHom).eval t) = τ i := by
  classical
  let := Fintype.ofFinite ι
  have hzero (i : ι) : IsUniformlySemialgebraic.{u} (σ := σ) fun _ _ _ _ _ x =>
      (Q i).map (aeval x).toRingHom = 0 :=
    ((Q i).isUniformlySemialgebraic_forall_coeff_eq_zero Set.univ).congr fun R _ _ _ _ x => by
      simp [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
  -- On this cover the product can be taken before specialization.
  refine .of_finite_cover (fun s : Finset ι =>
    IsUniformlySemialgebraic.combine hzero fun z => ∀ i, i ∈ s ↔ ¬ z i) ?_ ?_
  · intro R _ _ _ _ x
    exact ⟨Finset.univ.filter (fun i => (Q i).map (aeval x).toRingHom ≠ 0),
      fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]⟩
  intro s
  let P := ∏ i ∈ s, Q i
  let M := fun e : ι → Fin 3 => ∏ i, Q i ^ (e i).val
  have hr := (P * derivative P).isUniformlySemialgebraic_tarskiQuery_map.{u} M
    fun v => 0 < (fullInverse ι *ᵥ fun e => (v e : ℚ)) τ
  have hp := IsUniformlySemialgebraic.combine
    (fun i => (Q i).isUniformlySemialgebraic_sign_leadingCoeff_map.{u} (τ i)) (fun t => ∀ i, t i)
  have hn := IsUniformlySemialgebraic.combine
    (fun i => (Q i).isUniformlySemialgebraic_sign_leadingCoeff_mul_neg_one_pow_map.{u} (τ i))
    (fun t => ∀ i, t i)
  refine ⟨_, hr.or (hp.or hn), fun R _ _ _ _ x hs => ?_⟩
  have hP : sampleProduct (fun i => (Q i).map (aeval x).toRingHom) =
      P.map (aeval x).toRingHom := by
    rw [sampleProduct_def, Polynomial.map_prod]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, ne_eq]
  rw [exists_sign_eval_eq_iff_tarskiQuery, hP]
  simp only [M, Polynomial.map_mul, ← derivative_map, Polynomial.map_prod, Polynomial.map_pow]

namespace IsUniformlySemialgebraic

/-- Existential quantification over the coordinate `none` preserves uniform
semialgebraicity. The other coordinates are arbitrary parameters. -/
theorem exists_optionElim {S : RealClosedPred.{u} (Option σ)} (hS : IsUniformlySemialgebraic S) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => ∃ t : R, S R fun o => o.elim t x := by
  obtain ⟨m, p, Φ, h⟩ := isUniformlySemialgebraic_def.mp hS
  let Q := fun i => MvPolynomial.optionEquivLeft ℤ σ (p i)
  refine (combine (fun τ => isUniformlySemialgebraic_exists_sign_eval_map_eq Q τ)
    fun b => ∃ τ, Φ τ ∧ b τ).congr fun R _ _ _ _ x => ?_
  simp only [h, MvPolynomial.optionEquivLeft_elim_aeval, Q]
  constructor
  · rintro ⟨τ, hτ, t, ht⟩
    exact ⟨t, (congrArg Φ (funext ht)).mpr hτ⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, ht, t, fun _ => rfl⟩

/-- The case of `exists_sumElim` of a finite block of coordinates. -/
private theorem exists_sumElim_of_finite {κ : Type*} [Finite κ] {S : RealClosedPred.{u} (σ ⊕ κ)}
    (hS : IsUniformlySemialgebraic S) :
    IsUniformlySemialgebraic fun R _ _ _ _ (x : σ → R) => ∃ y : κ → R, S R (Sum.elim x y) := by
  -- As in the fixed-field projection theorem for images under composition with Sum.inr,
  -- induct on the type of the coordinates being eliminated.
  induction κ using Finite.induction_empty_option with
  | of_equiv e ih =>
    refine (ih (hS.comp (Sum.map id e.symm))).congr fun R _ _ _ _ x => ?_
    refine (e.arrowCongr (Equiv.refl R)).exists_congr fun y => ?_
    exact iff_of_eq (congrArg (S R) (by funext i; cases i <;> rfl))
  | h_empty =>
    refine (hS.comp (Equiv.sumEmpty σ PEmpty)).congr fun R _ _ _ _ x => ?_
    rw [Unique.exists_iff]
    refine iff_of_eq (congrArg (S R) ?_)
    funext i
    rcases i with i | i
    · rfl
    · exact i.elim
  | @h_option α _ ih =>
    -- Single out the new coordinate, eliminate it, then eliminate the remaining block.
    let g : σ ⊕ Option α → Option (σ ⊕ α) := Sum.elim (some ∘ Sum.inl) (Option.map Sum.inr)
    refine (ih (hS.comp g).exists_optionElim).congr fun R _ _ _ _ x => ?_
    rw [(Equiv.piOptionEquivProd (α := α) (β := fun _ => R)).exists_congr_left,
      Prod.exists, exists_comm]
    refine exists_congr fun y => exists_congr fun t => ?_
    exact iff_of_eq (congrArg (S R) (by funext i; rcases i with i | (_ | i) <;> rfl))

/-- Uniform semialgebraicity is preserved by existential quantification over any block of
coordinates. Neither the block nor the type of the remaining coordinates need be finite. -/
theorem exists_sumElim {κ : Type*} {S : RealClosedPred.{u} (σ ⊕ κ)}
    (hS : IsUniformlySemialgebraic S) :
    IsUniformlySemialgebraic fun R _ _ _ _ (x : σ → R) => ∃ y : κ → R, S R (Sum.elim x y) := by
  classical
  -- Only the coordinates in a finite set `s` matter; put the others equal to zero.
  obtain ⟨t, ht⟩ := hS.exists_finset_congr
  let s : Set κ := Sum.inr ⁻¹' (t : Set (σ ⊕ κ))
  have : Finite s := (t.finite_toSet.preimage Sum.inr_injective.injOn).to_subtype
  let q : σ ⊕ κ → MvPolynomial (σ ⊕ s) ℤ := Sum.elim (fun i => .X (.inl i))
    fun k => if hk : k ∈ s then .X (.inr ⟨k, hk⟩) else 0
  have hq {R : Type u} [Field R] (x : σ → R) (z : s → R) : (fun i => aeval (Sum.elim x z) (q i)) =
      Sum.elim x fun k => if hk : k ∈ s then z ⟨k, hk⟩ else 0 := by
    funext i
    rcases i with i | k
    · simp [q]
    · by_cases hk : k ∈ s <;> simp [q, hk]
  refine (hS.comp_aeval q).exists_sumElim_of_finite.congr fun R _ _ _ _ x => ?_
  simp only [hq]
  refine ⟨fun ⟨z, hz⟩ => ⟨_, hz⟩, fun ⟨y, hy⟩ => ⟨fun k => y k, (ht R fun i hi => ?_).mp hy⟩⟩
  rcases i with i | k
  · rfl
  · have hk : k ∈ s := hi
    simp [hk]

end IsUniformlySemialgebraic

end TauCeti
