/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Induction
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
import TauCeti.RingTheory.LaurentSeries.PolynomialPart

/-!
# Concrete scalar inputs for the chosen-exponent construction

For the trivial one-dimensional representation in weight zero, polynomials in the native `j`
realize every inclusive principal part at exponent zero. Holomorphic invariant functions with
zero constant coefficient vanish. These facts supply analytic inputs on the actual carrier.
-/

noncomputable section
public section

open Function Matrix UpperHalfPlane Polynomial
open TauCeti.PrincipalPartsOfVectorValuedModularForms
open scoped BigOperators Manifold MatrixGroups Topology

namespace TauCeti.ModularForm.VectorValued

/-- An integral exponent for the trivial scalar representation. -/
@[expose] def scalarExponent (m : ℤ) : Exponent (1 : Representation 1) where
  value := fun _ ↦ (m : ℂ)
  translation_eq := by
    simpa using (isExponent_one_zero (ι := Fin 1)).add_intCast (fun _ ↦ m)

private theorem scalar_polynomial_weak (P : ℂ[X]) :
    IsVectorWeakForm 0 (1 : Representation 1) (fun τ _ ↦ aeval (TauCeti.ModularForm.j τ) P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      have hfun : (fun (τ : ℍ) (_ : Fin 1) ↦ aeval (TauCeti.ModularForm.j τ) (P + Q)) =
          (fun τ _ ↦ aeval (TauCeti.ModularForm.j τ) P) +
            (fun τ _ ↦ aeval (TauCeti.ModularForm.j τ) Q) := by
        funext τ _j
        simp only [map_add, Pi.add_apply]
      rw [hfun]
      exact hP.add hQ
  | monomial n c =>
      have hconst : IsVectorWeakForm 0 (1 : Representation 1) (fun _ _ ↦ (1 : ℂ)) :=
        isVectorWeakForm_const (fun _ ↦ by simp)
      have hfun : (fun (τ : ℍ) (_ : Fin 1) ↦ aeval (TauCeti.ModularForm.j τ) (monomial n c)) =
          c • jPowMulValues n (fun _ _ ↦ (1 : ℂ)) := by
        funext τ _j
        simp [aeval_monomial, jPowMulValues_apply]
      rw [hfun]
      exact (isVectorWeakForm_jPowMulValues hconst n).smul c

/-- A polynomial in `j`, as an element of the native scalar weak-form space. -/
def scalarPolynomial (P : ℂ[X]) : (actualPrincipalFamily 0 (1 : Representation 1)).weakSpace :=
  ⟨fun τ _ ↦ aeval (TauCeti.ModularForm.j τ) P,
    ((actualPrincipalFamily 0 (1 : Representation 1)).exact_weakSpace _).mpr
      (scalar_polynomial_weak P)⟩

/-- The finite Laurent series of an inclusive scalar principal part. -/
def scalarPrincipalSeries (p : ℕ →₀ ℂ) : LaurentSeries ℂ :=
  p.sum fun m c ↦ HahnSeries.single (-(m : ℤ)) c

/-- The nonpositive coefficients of the finite principal series recover the prescribed part. -/
theorem scalarPrincipalSeries_coeff (p : ℕ →₀ ℂ) (m : ℕ) :
    (scalarPrincipalSeries p).coeff (-(m : ℤ)) = p m := by
  classical
  suffices p m = 0 → 0 = p m by
    simpa [scalarPrincipalSeries, Finsupp.sum, HahnSeries.coeff_sum,
      HahnSeries.coeff_single, neg_inj] using this
  exact fun h ↦ h.symm

private theorem scalarPrincipalSeries_coeff_lt (p : ℕ →₀ ℂ) (n : ℤ)
    (hn : n < -(p.support.sup id : ℕ)) : (scalarPrincipalSeries p).coeff n = 0 := by
  classical
  simp only [scalarPrincipalSeries, Finsupp.sum, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hmN : m ≤ p.support.sup id := Finset.le_sup (f := id) hm
  have hne : -(m : ℤ) ≠ n := by omega
  exact HahnSeries.coeff_single_of_ne hne.symm

/-- The weight-zero scalar principal map at exponent zero is surjective on the actual carrier. -/
theorem scalar_principalMap_zero_surjective :
    Surjective ((actualPrincipalFamily 0 (1 : Representation 1)).principalMap (scalarExponent 0)) := by
  classical
  intro p
  let F := scalarPrincipalSeries (p 0)
  have hy : UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ∈
      TauCeti.LaurentSeries.coeffSubring (algebraMap ℂ ℂ).range := by
    apply TauCeti.LaurentSeries.mem_coeffSubring.mpr
    intro n
    exact ⟨(UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j).coeff n, by simp⟩
  have hy0 : ∀ n < (-1 : ℤ),
      (UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j).coeff n = 0 := by
    intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [TauCeti.ModularForm.order_laurentQExpansion_j]
    exact hn
  have hy1 : (UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j).coeff (-1) = 1 :=
    TauCeti.ModularForm.laurentQExpansion_j_coeff_neg_one
  obtain ⟨P, _, hP⟩ := TauCeti.LaurentSeries.exists_natDegree_le_and_coeff_aeval_eq hy hy0 hy1
    (F := F) (scalarPrincipalSeries_coeff_lt (p 0)) (fun n _ ↦ ⟨F.coeff n, by simp⟩)
  refine ⟨scalarPolynomial P, ?_⟩
  funext j
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  apply Finsupp.ext
  intro m
  rw [ActualPrincipalFamily.principalMap_apply, ActualPrincipalFamily.coeff_eq_native]
  rw [gaugeCoeff_def]
  have hgauge : gaugeComponent (scalarExponent 0).value (scalarPolynomial P).val 0 =
      fun τ ↦ aeval (TauCeti.ModularForm.j τ) P := by
    funext τ
    simp [scalarExponent, scalarPolynomial]
  rw [hgauge, Polynomial.laurentQExpansion_aeval_j]
  rw [← TauCeti.LaurentSeries.algebraMap_eq_C_comp, ← Polynomial.aeval_def]
  exact (hP (-(m : ℤ)) (by omega)).trans (scalarPrincipalSeries_coeff (p 0) m)

/-- Nonpositive coefficients vanishing imply decay of a native scalar weak form at the cusp. -/
theorem scalar_tendsto_zero_of_nonpositive_coeff {k : ℤ} (F : Values 1)
    (hweak : IsVectorWeakForm k (1 : Representation 1) F)
    (hcoeff : ∀ n ≤ (0 : ℤ), gaugeCoeff (scalarExponent 0).value F 0 n = 0) :
    Filter.Tendsto (fun τ ↦ F τ 0) atImInfty (𝓝 0) := by
  have hgauge : gaugeComponent (scalarExponent 0).value F 0 = fun τ ↦ F τ 0 := by
    funext τ
    simp [scalarExponent]
  have hmer := hweak.meromorphicAt_cuspFunction_gaugeComponent (scalarExponent 0).translation_eq 0
  have hper := hweak.periodic_gaugeComponent (scalarExponent 0).translation_eq 0
  rw [hgauge] at hmer hper
  have horder : 0 ≤ (UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ F τ 0)).orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro n hn
    simpa only [gaugeCoeff_def, hgauge] using hcoeff n (WithTop.coe_lt_coe.mp hn).le
  have hlimit := TauCeti.UpperHalfPlane.tendsto_laurentQExpansion_coeff_zero
    Real.zero_lt_one hper hmer horder
  have hzero : (UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ F τ 0)).coeff 0 = 0 := by
    simpa only [gaugeCoeff_def, hgauge] using hcoeff 0 le_rfl
  simpa only [hzero] using hlimit

private theorem scalar_eq_zero_of_nonpositive_coeff
    (F : (actualPrincipalFamily 0 (1 : Representation 1)).weakSpace)
    (hcoeff : ∀ n ≤ (0 : ℤ), gaugeCoeff (scalarExponent 0).value F.val 0 n = 0) : F = 0 := by
  have hweak : IsVectorWeakForm 0 (1 : Representation 1) F.val :=
    ((actualPrincipalFamily 0 (1 : Representation 1)).exact_weakSpace _).mp F.property
  have hlimit := scalar_tendsto_zero_of_nonpositive_coeff F.val hweak hcoeff
  have hinv (γ : SL(2, ℤ)) (τ : ℍ) : F.val (γ • τ) 0 = F.val τ 0 := by
    have h := congrFun (hweak.slash_eq γ 0) τ
    simpa [_root_.ModularForm.SL_slash_apply] using h
  apply Subtype.ext
  funext τ j
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  exact TauCeti.ModularForm.levelOne_eq_of_tendsto_atImInfty
    (hweak.mdifferentiable 0) hinv hlimit τ

/-- At nonnegative compatible scalar exponents, the actual principal map is injective. -/
theorem scalar_principalMap_high_decay_injective (μ : Exponent (1 : Representation 1))
    (hμ : ∀ j, 0 ≤ (μ.value j).re) :
    Injective ((actualPrincipalFamily 0 (1 : Representation 1)).principalMap μ) := by
  let S := actualPrincipalFamily 0 (1 : Representation 1)
  let g := ActualPrincipalFamily.integerGauge (scalarExponent 0) μ
  have hvalues : μ.value = (scalarExponent 0).value + fun j ↦ (g.shift j : ℂ) :=
    funext g.value_eq
  have hshift : 0 ≤ g.shift 0 := by
    have h := hμ 0
    rw [g.value_eq 0] at h
    simpa [scalarExponent] using h
  intro F G hFG
  change S.principalMap μ F = S.principalMap μ G at hFG
  apply sub_eq_zero.mp
  apply scalar_eq_zero_of_nonpositive_coeff
  intro n hn
  let m := (g.shift 0 - n).toNat
  have hm : -(m : ℤ) + g.shift 0 = n := by dsimp [m]; omega
  have hker : S.principalMap μ (F - G) = 0 := by rw [map_sub, hFG, sub_self]
  have h := DFunLike.congr_fun (congrFun hker 0) m
  rw [S.principalMap_apply, S.coeff_eq_native, hvalues] at h
  rw [gaugeCoeff_add_intCast
    (((S.exact_weakSpace _).mp (F - G).property).meromorphicAt_cuspFunction_gaugeComponent
      (scalarExponent 0).translation_eq 0) g.shift, hm] at h
  exact h

/-- Concrete analytic inputs for the native weight-zero scalar family. -/
def scalarConditionalInputs :
    (actualPrincipalFamily 0 (1 : Representation 1)).ConditionalInputs (scalarExponent 0) where
  initial_surjective := scalar_principalMap_zero_surjective
  highDecayBound := 0
  high_decay_injective := scalar_principalMap_high_decay_injective

/-- The actual scalar map at exponent zero is bijective. -/
theorem scalar_principalMap_zero_bijective :
    Bijective ((actualPrincipalFamily 0 (1 : Representation 1)).principalMap (scalarExponent 0)) :=
  ⟨scalar_principalMap_high_decay_injective _ (by simp [scalarExponent]),
    scalar_principalMap_zero_surjective⟩

/-- The constant polynomial gives a nonzero member of the actual scalar carrier. -/
theorem scalarPolynomial_one_ne_zero : scalarPolynomial (1 : ℂ[X]) ≠ 0 := by
  intro h
  have hpoint := congrArg (fun F ↦ F.val UpperHalfPlane.I 0) h
  simp [scalarPolynomial] at hpoint

private theorem scalarExponent_neg_one_addRow :
    (scalarExponent (-1)).addRow 0 = scalarExponent 0 := by
  have hvalues : ((scalarExponent (-1)).addRow 0).value = (scalarExponent 0).value := by
    funext j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    norm_num [Exponent.addRow, Exponent.addInt, rowUnitInt, scalarExponent]
  cases hleft : (scalarExponent (-1)).addRow 0 with
  | mk v hv =>
      cases hright : scalarExponent 0 with
      | mk w hw =>
          have hvw : v = w := by simpa only [hleft, hright] using hvalues
          cases hvw
          rfl

/-- At exponent `-1`, the scalar map is surjective and can have a nontrivial kernel. -/
theorem scalar_principalMap_neg_one_surjective :
    Surjective ((actualPrincipalFamily 0 (1 : Representation 1)).principalMap
      (scalarExponent (-1))) := by
  let S := actualPrincipalFamily 0 (1 : Representation 1)
  intro p
  obtain ⟨F, hF⟩ := scalar_principalMap_zero_surjective (ActualPrincipalFamily.raiseRow 0 p)
  refine ⟨F, ?_⟩
  have hlower := S.lowerRow_principalMap_addRow (scalarExponent (-1)) 0 F
  rw [scalarExponent_neg_one_addRow, hF] at hlower
  have hsplit := congrArg (fun f : PrincipalParts 1 →ₗ[ℂ] PrincipalParts 1 ↦ f p)
    (ActualPrincipalFamily.lowerRow_comp_raiseRow (d := 1) 0)
  exact hlower.symm.trans hsplit

/-- A second concrete input, at exponent `-1`, for a scalar termination with a kernel. -/
def scalarNegOneConditionalInputs :
    (actualPrincipalFamily 0 (1 : Representation 1)).ConditionalInputs (scalarExponent (-1)) where
  initial_surjective := scalar_principalMap_neg_one_surjective
  highDecayBound := 0
  high_decay_injective := scalar_principalMap_high_decay_injective

/-- The nonzero constant polynomial lies in the actual kernel at exponent `-1`. -/
theorem scalarPolynomial_one_mem_kernel_neg_one :
    scalarPolynomial (1 : ℂ[X]) ∈
      (actualPrincipalFamily 0 (1 : Representation 1)).Kernel (scalarExponent (-1)) := by
  change (actualPrincipalFamily 0 (1 : Representation 1)).principalMap
    (scalarExponent (-1)) (scalarPolynomial 1) = 0
  rw [ActualPrincipalFamily.principalMap_eq_gaugePrincipalPart]
  have he : (scalarExponent (-1)).value = (-1 : Fin 1 → ℂ) := by
    funext j
    simp [scalarExponent]
  have hF : (scalarPolynomial 1).val = fun _ _ ↦ (1 : ℂ) := by
    funext τ j
    simp [scalarPolynomial]
  rw [he, hF]
  exact gaugePrincipalPart_neg_one_const (fun _ ↦ (1 : ℂ))

/-- The initial exponent `-1` has a positive-dimensional kernel on the actual scalar carrier. -/
theorem scalar_kernel_neg_one_finrank_pos :
    0 < Module.finrank ℂ
      ((actualPrincipalFamily 0 (1 : Representation 1)).Kernel (scalarExponent (-1))) := by
  let S := actualPrincipalFamily 0 (1 : Representation 1)
  let : FiniteDimensional ℂ (S.Kernel (scalarExponent (-1))) :=
    S.kernel_finiteDimensional scalarNegOneConditionalInputs (scalarExponent (-1))
  change 0 < Module.finrank ℂ (S.Kernel (scalarExponent (-1)))
  apply (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)
    (M := S.Kernel (scalarExponent (-1)))).mpr
  refine ⟨⟨scalarPolynomial 1, scalarPolynomial_one_mem_kernel_neg_one⟩, ?_⟩
  intro h
  exact scalarPolynomial_one_ne_zero (congrArg Subtype.val h)

end TauCeti.ModularForm.VectorValued
