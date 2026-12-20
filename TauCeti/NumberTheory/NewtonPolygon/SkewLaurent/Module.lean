/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PrincipalIdealDomain.Cyclic
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Adjoint
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.PrincipalIdeal
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Quotient.SpanSingleton
import TauCeti.RingTheory.Ideal.Quotient.Defs

/-!
# Newton polygon invariants for cyclic skew Laurent presentations

This file develops the operator-level properties needed to attach Newton polygons and degrees
to finite-dimensional difference modules via cyclic presentations `D ⧸ Ideal.span {P}`, where
`D = SkewMonoidAlgebra K (Multiplicative ℤ)`:

* The formal adjoint negates geometric slopes and preserves multiplicities
  (`SkewMonoidAlgebra.newtonSlopeMultiplicity_unop_adjoint`), while an equivariant coefficient
  map that scales valuations by a positive constant `r` scales geometric slopes by `r`
  (`SkewMonoidAlgebra.newtonSlopeMultiplicity_mapRingHom`).
* Assuming the coefficient action preserves the valuation, two nonzero operators
  presenting isomorphic left `D`-modules have the same Newton slope
  multiplicities at every slope
  (`SkewMonoidAlgebra.newtonSlopeMultiplicity_eq_of_quotientEquiv`), proved by strong induction
  on the support width using the formal adjoint.
* Under the same assumption, a short exact sequence of cyclic left `D`-modules induces a
  factorization `P = R * Q` of the
  middle generator and hence additivity of slope multiplicities
  (`SkewMonoidAlgebra.newtonSlopeMultiplicity_eq_add_of_exact`).

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §2.2.1 and Theorem 2.2.1.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), §1.3.
-/

public noncomputable section

open Multiplicative TauCeti

namespace SkewMonoidAlgebra

/-! ### Presentation independence and short exact additivity -/

section PresentationIndependence

variable {K : Type*} [Field K] [MulSemiringAction (Multiplicative ℤ) K]

local notation "D" => SkewMonoidAlgebra K (Multiplicative ℤ)

private theorem mk_one_ne_zero_of_not_isUnit {Q : D} (hQ : Q ≠ 0) (hnu : ¬ IsUnit Q) :
    (Submodule.Quotient.mk 1 : D ⧸ Ideal.span {Q}) ≠ 0 := by
  intro h1
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero _).mp h1)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hd := degWidth_mul hu0 hQ; rw [hu, degWidth_one] at hd
  exact hnu (isUnit_iff_ne_zero_and_degWidth_eq_zero.mpr ⟨hQ, by omega⟩)

private theorem mul_right_liftQ_comp_eq_id {A X Y Z : D} (h : X * Y - 1 = -(Z * A)) :
    ∀ x : D, (Submodule.Quotient.mk (x * X * Y) : D ⧸ Ideal.span {A}) =
      Submodule.Quotient.mk x := fun x ↦ by
  rw [Submodule.Quotient.eq]
  have heq : x * X * Y - x = (-(x * Z)) * A := by
    calc x * X * Y - x = x * (X * Y - 1) := by rw [mul_assoc, mul_sub, mul_one]
      _ = x * -(Z * A) := by rw [h]
      _ = (-(x * Z)) * A := by rw [mul_neg, neg_mul, mul_assoc]
  exact heq ▸ Ideal.mem_span_singleton'.mpr ⟨-(x * Z), rfl⟩

private theorem adjoint_quotient_equiv_of_identities
    {P Q A B C U V E : D}
    (hPA : P * A = B * Q) (hAV : A * V = U * B)
    (hBE : B * E - P * U = 1) (hAC : A * C - U * P = 1) :
    Nonempty ((D ⧸ Ideal.span {(adjoint K B).unop}) ≃ₗ[D]
      (D ⧸ Ideal.span {(adjoint K A).unop})) := by
  let adj : D → D := fun x ↦ (adjoint K x).unop
  have h1 : adj A * adj P = adj Q * adj B := by
    simpa only [adj, map_mul, MulOpposite.unop_mul] using congrArg adj hPA
  have h2 : adj V * adj A = adj B * adj U := by
    simpa only [adj, map_mul, MulOpposite.unop_mul] using congrArg adj hAV
  have h3 : adj E * adj B - adj U * adj P = 1 := by
    simpa only [adj, map_sub, MulOpposite.unop_sub, map_mul, MulOpposite.unop_mul,
      map_one, MulOpposite.unop_one] using congrArg adj hBE
  have h4 : adj C * adj A - adj P * adj U = 1 := by
    simpa only [adj, map_sub, MulOpposite.unop_sub, map_mul, MulOpposite.unop_mul,
      map_one, MulOpposite.unop_one] using congrArg adj hAC
  let f₀ : D →ₗ[D] (D ⧸ Ideal.span {adj A}) :=
    (Submodule.mkQ (Ideal.span {adj A})).comp (LinearMap.mulRight D (-adj U))
  let g₀ : D →ₗ[D] (D ⧸ Ideal.span {adj B}) :=
    (Submodule.mkQ (Ideal.span {adj B})).comp (LinearMap.mulRight D (adj P))
  have hf_ker : Ideal.span {adj B} ≤ LinearMap.ker f₀ := by
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
    simp only [f₀, LinearMap.comp_apply, LinearMap.mulRight_apply, Submodule.mkQ_apply,
      mul_neg, ← h2, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton'.mpr ⟨-adj V, by rw [neg_mul]⟩
  have hg_ker : Ideal.span {adj A} ≤ LinearMap.ker g₀ := by
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
    simp only [g₀, LinearMap.comp_apply, LinearMap.mulRight_apply, Submodule.mkQ_apply,
      h1, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton'.mpr ⟨adj Q, rfl⟩
  refine ⟨LinearEquiv.ofLinearMap (Submodule.liftQ _ f₀ hf_ker) (Submodule.liftQ _ g₀ hg_ker) ?_ ?_⟩
  · refine LinearMap.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact mul_right_liftQ_comp_eq_id (by rw [mul_neg, ← h4]; abel) x
  · refine LinearMap.ext fun y ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact mul_right_liftQ_comp_eq_id (by rw [neg_mul, ← h3]; abel) y

private theorem exists_reduced_image_of_quotientEquiv
    {P Q : D} (hP : P ≠ 0) (hQ : Q ≠ 0) (hnu : ¬ IsUnit Q)
    (φ : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) :
    ∃ A B : D, A ≠ 0 ∧ B ≠ 0 ∧ A.degWidth < Q.degWidth ∧ P * A = B * Q ∧
      φ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk A := by
  obtain ⟨A₀, hA₀⟩ := Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk 1))
  obtain ⟨u, hmonic, hwin, h₀⟩ := exists_unit_mul_monic hQ
  obtain ⟨q, A, hqA, hAwin⟩ :=
    exists_eq_mul_add_of_monic_of_isUnit_coeff_zero hmonic hwin h₀.isUnit A₀
  have hφ1 : φ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk A := by
    rw [← hA₀, Submodule.Quotient.eq, hqA, add_sub_cancel_right]
    exact Ideal.mem_span_singleton'.mpr ⟨q * (u : D), mul_assoc _ _ _⟩
  have hA0 : A ≠ 0 := by
    intro hz; rw [hz, Submodule.Quotient.mk_zero] at hφ1
    have h1P : (Submodule.Quotient.mk 1 : D ⧸ Ideal.span {P}) = 0 :=
      φ.injective (by simpa using hφ1)
    have h0 : φ.symm (Submodule.Quotient.mk 1) = 0 := by
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (φ.symm (Submodule.Quotient.mk 1))
      rw [← hx, Submodule.Quotient.mk_eq_smul_mk_one _ x, h1P, smul_zero]
    exact mk_one_ne_zero_of_not_isUnit hQ hnu (φ.symm.injective (by simpa using h0))
  have hQpos : 0 < Q.degWidth :=
    Nat.pos_of_ne_zero fun hz ↦ hnu (isUnit_iff_ne_zero_and_degWidth_eq_zero.mpr ⟨hQ, hz⟩)
  have hPAmem : P * A ∈ Ideal.span {Q} := by
    rw [← Submodule.Quotient.mk_eq_zero]
    calc (Submodule.Quotient.mk (P * A) : D ⧸ Ideal.span {Q})
        = P • φ (Submodule.Quotient.mk 1) := by rw [hφ1, ← Submodule.Quotient.mk_smul, smul_eq_mul]
      _ = φ (Submodule.Quotient.mk P) := by rw [← map_smul, ← Submodule.Quotient.mk_eq_smul_mk_one]
      _ = 0 := by
        rw [(Submodule.Quotient.mk_eq_zero _).mpr (Ideal.subset_span (Set.mem_singleton P)),
          map_zero]
  obtain ⟨B, hBQ⟩ := Ideal.mem_span_singleton'.mp hPAmem
  have hB0 : B ≠ 0 := by intro hz; rw [hz, zero_mul] at hBQ; exact mul_ne_zero hP hA0 hBQ.symm
  exact ⟨A, B, hA0, hB0, degWidth_lt_of_window_zero hQpos hAwin, hBQ.symm, hφ1⟩

private theorem exists_adjoint_quotientEquiv_of_quotientEquiv
    {P Q : D} (hP : P ≠ 0) (hQ : Q ≠ 0) (hnu : ¬ IsUnit Q)
    (φ : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) :
    ∃ A B : D, A ≠ 0 ∧ B ≠ 0 ∧ A.degWidth < Q.degWidth ∧ P * A = B * Q ∧
      Nonempty ((D ⧸ Ideal.span {(adjoint K B).unop}) ≃ₗ[D]
        (D ⧸ Ideal.span {(adjoint K A).unop})) := by
  obtain ⟨A, B, hA0, hB0, hAdeg, hPA, hφ1⟩ := exists_reduced_image_of_quotientEquiv hP hQ hnu φ
  obtain ⟨C, hC⟩ := Submodule.Quotient.mk_surjective _ (φ.symm (Submodule.Quotient.mk 1))
  have hAC_mem : A * C - 1 ∈ Ideal.span {P} := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    calc (Submodule.Quotient.mk (A * C) : D ⧸ Ideal.span {P})
        = A • φ.symm (Submodule.Quotient.mk 1) := by
          rw [← hC, ← Submodule.Quotient.mk_smul, smul_eq_mul]
      _ = φ.symm (Submodule.Quotient.mk A) := by
        rw [← map_smul, ← Submodule.Quotient.mk_eq_smul_mk_one]
      _ = Submodule.Quotient.mk 1 := by rw [← hφ1, LinearEquiv.symm_apply_apply]
  have hCA_mem : C * A - 1 ∈ Ideal.span {Q} := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    calc (Submodule.Quotient.mk (C * A) : D ⧸ Ideal.span {Q})
        = C • φ (Submodule.Quotient.mk 1) := by rw [hφ1, ← Submodule.Quotient.mk_smul, smul_eq_mul]
      _ = φ (Submodule.Quotient.mk C) := by rw [← map_smul, ← Submodule.Quotient.mk_eq_smul_mk_one]
      _ = Submodule.Quotient.mk 1 := by rw [hC, LinearEquiv.apply_symm_apply]
  have hQC_mem : Q * C ∈ Ideal.span {P} := by
    rw [← Submodule.Quotient.mk_eq_zero]
    calc (Submodule.Quotient.mk (Q * C) : D ⧸ Ideal.span {P})
        = Q • φ.symm (Submodule.Quotient.mk 1) := by
          rw [← hC, ← Submodule.Quotient.mk_smul, smul_eq_mul]
      _ = φ.symm (Submodule.Quotient.mk Q) := by
        rw [← map_smul, ← Submodule.Quotient.mk_eq_smul_mk_one]
      _ = 0 := by
        rw [(Submodule.Quotient.mk_eq_zero _).mpr (Ideal.subset_span (Set.mem_singleton Q)),
          map_zero]
  obtain ⟨U, hU⟩ := Ideal.mem_span_singleton'.mp hAC_mem
  obtain ⟨V, hV⟩ := Ideal.mem_span_singleton'.mp hCA_mem
  obtain ⟨E, hE⟩ := Ideal.mem_span_singleton'.mp hQC_mem
  have hAV : A * V = U * B := mul_right_cancel₀ hQ <| by
    calc A * V * Q = A * (C * A - 1) := by rw [mul_assoc, hV]
      _ = (A * C - 1) * A := by rw [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
      _ = U * B * Q := by rw [← hU, mul_assoc, hPA, ← mul_assoc]
  have hBE : B * E - P * U = 1 := mul_right_cancel₀ hP <| by
    calc (B * E - P * U) * P = B * (Q * C) - P * (A * C - 1) := by
          rw [sub_mul, mul_assoc, mul_assoc, hE, hU]
      _ = (B * Q) * C - (P * A) * C + P := by
          rw [← mul_assoc B Q C, mul_sub, mul_one, ← mul_assoc P A C]; abel
      _ = 1 * P := by rw [← hPA, sub_self, zero_add, one_mul]
  exact ⟨A, B, hA0, hB0, hAdeg, hPA,
    adjoint_quotient_equiv_of_identities hPA hAV hBE (by rw [hU]; abel)⟩

/-- Presentation independence: isomorphic cyclic quotients by nonzero skew Laurent operators
have identical Newton slope multiplicities at every geometric slope
when the action preserves the valuation. -/
theorem newtonSlopeMultiplicity_eq_of_quotientEquiv
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P Q : D} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ = Q.newtonSlopeMultiplicity v σ := by
  suffices h : ∀ (n : ℕ) {P Q : D}, Q.degWidth = n → P ≠ 0 → Q ≠ 0 →
      Nonempty ((D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) →
      ∀ σ : ℝ, P.newtonSlopeMultiplicity v σ = Q.newtonSlopeMultiplicity v σ from
    h Q.degWidth rfl hP hQ ⟨e⟩ σ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro P Q hn hP hQ ⟨e⟩ σ
    by_cases hQu : IsUnit Q
    · have hsubQ : Subsingleton (D ⧸ Ideal.span {Q}) :=
        Submodule.subsingleton_quotient_span_singleton_of_isUnit hQu
      have hPu : IsUnit P := by
        by_contra hu
        exact mk_one_ne_zero_of_not_isUnit hP hu (e.injective (hsubQ.elim _ _))
      rw [newtonSlopeMultiplicity_eq_zero_of_isUnit hv hPu,
        newtonSlopeMultiplicity_eq_zero_of_isUnit hv hQu]
    · obtain ⟨A, B, hA, hB, hdeg, hPA, ⟨ψ⟩⟩ :=
        exists_adjoint_quotientEquiv_of_quotientEquiv hP hQ hQu e
      have hBA : B.newtonSlopeMultiplicity v σ = A.newtonSlopeMultiplicity v σ := by
        simpa [newtonSlopeMultiplicity_unop_adjoint hv] using
          ih (adjoint K A).unop.degWidth (by rwa [degWidth_unop_adjoint, ← hn])
            rfl (by simpa using hB) (by simpa using hA) ⟨ψ⟩ (-σ)
      have hmul := congrArg (fun X : D ↦ X.newtonSlopeMultiplicity v σ) hPA
      rw [newtonSlopeMultiplicity_mul hv hP hA, newtonSlopeMultiplicity_mul hv hB hQ, hBA] at hmul
      omega

/-- Newton slope multiplicities of cyclic skew Laurent presentations are additive in short
exact sequences when the action preserves the valuation. -/
theorem newtonSlopeMultiplicity_eq_add_of_exact
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M' M M'' : Type*} [AddCommGroup M'] [Module D M']
    [AddCommGroup M] [Module D M] [AddCommGroup M''] [Module D M'']
    {i : M' →ₗ[D] M} {p : M →ₗ[D] M''}
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    {P' P P'' : D} (hP' : P' ≠ 0) (hP : P ≠ 0) (hP'' : P'' ≠ 0)
    (e' : (D ⧸ Ideal.span {P'}) ≃ₗ[D] M')
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] M)
    (e'' : (D ⧸ Ideal.span {P''}) ≃ₗ[D] M'') (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ =
      P'.newtonSlopeMultiplicity v σ + P''.newtonSlopeMultiplicity v σ := by
  obtain ⟨R, Q, hR, hQ, hPRQ, ⟨ψ'⟩, ⟨ψ''⟩⟩ :=
    IsPrincipalIdealRing.exists_factor_presentations_of_exact hi hp hex hP e
  rw [hPRQ, newtonSlopeMultiplicity_mul hv hR hQ,
    newtonSlopeMultiplicity_eq_of_quotientEquiv hv hR hP' (ψ'.trans e'.symm) σ,
    newtonSlopeMultiplicity_eq_of_quotientEquiv hv hQ hP'' (ψ''.trans e''.symm) σ]

end PresentationIndependence

end SkewMonoidAlgebra
