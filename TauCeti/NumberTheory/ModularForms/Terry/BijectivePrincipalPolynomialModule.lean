/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.LinearAlgebra.Finsupp.Bounded
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.RepresentationTheory.Basic

/-!
# Coordinates for a chosen bijective principal map

The principal map is a strong, explicit input on the actual function space. Its
coefficients are those of the meromorphic periodic gauges in the chosen cusp
basis; no assertion of its existence for an arbitrary representation is made.
Natural index `n` here denotes the nonpositive Laurent exponent `-n`, including
the constant term. The cusp exponents may be nonreal.

The coefficient-zero preimages give the normalized sections used in the
polynomial reconstruction. Equality obtained through the chosen map is equality
in the original function subspace, not just equality of a finite prefix.

## References

* Terry Gannon, The theory of vector-valued modular forms for the modular group,
  §3.2, equation (23) and Theorem 3.2.
-/

public noncomputable section

open scoped UpperHalfPlane MatrixGroups Manifold
open ModularForm

namespace TauCeti.VectorValuedModularForm

variable {d : ℕ}

/-- The periodic component in a fixed invertible cusp basis and exponent gauge. -/
@[expose]
def gaugedComponent (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (F : ℍ → Fin d → ℂ) (i : Fin d) : ℍ → ℂ :=
  fun τ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * exponents i * (τ : ℂ)) * B (F τ) i

/-- Evaluation of a gauged component unfolds to its defining exponential factor. -/
@[simp]
theorem gaugedComponent_apply (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (exponents : Fin d → ℂ) (F : ℍ → Fin d → ℂ) (i : Fin d) (τ : ℍ) :
    gaugedComponent B exponents F i τ =
      Complex.exp (-(2 * Real.pi * Complex.I) * exponents i * (τ : ℂ)) * B (F τ) i := rfl

/-- With zero cusp exponents, the gauge of the constant function with value
`B⁻¹v` is the constant function with value `v`. -/
@[simp]
theorem gaugedComponent_zero_exponents_const
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (v : Fin d → ℂ) (i : Fin d) :
    gaugedComponent B (fun _ ↦ 0) (fun _ ↦ B.symm v) i = fun _ ↦ v i := by
  ext τ
  simp [gaugedComponent]

/-- The zero actual function has zero gauged components. -/
@[simp]
theorem gaugedComponent_zero (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    (exponents : Fin d → ℂ) (i : Fin d) :
    gaugedComponent B exponents (0 : ℍ → Fin d → ℂ) i = 0 := by
  ext τ
  simp [gaugedComponent]

/-- Addition of actual functions commutes with the fixed gauge. -/
@[simp]
theorem gaugedComponent_add (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (F G : ℍ → Fin d → ℂ) (i : Fin d) :
    gaugedComponent B exponents (F + G) i =
      gaugedComponent B exponents F i + gaugedComponent B exponents G i := by
  ext τ
  simp [gaugedComponent, mul_add]

/-- Complex scalar multiplication of actual functions commutes with the gauge. -/
@[simp]
theorem gaugedComponent_smul (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (a : ℂ) (F : ℍ → Fin d → ℂ) (i : Fin d) :
    gaugedComponent B exponents (a • F) i = a • gaugedComponent B exponents F i := by
  ext τ
  simp [gaugedComponent, mul_left_comm]

/-- Multiplication by a scalar function commutes with the cusp basis and gauge. -/
theorem gaugedComponent_mul (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (f : ℍ → ℂ) (F : ℍ → Fin d → ℂ) (i : Fin d) :
    gaugedComponent B exponents (fun τ ↦ f τ • F τ) i = f * gaugedComponent B exponents F i := by
  ext τ
  simp [gaugedComponent, mul_left_comm]

/-- Holomorphy, full modular covariance and the actual meromorphic cusp gauge. -/
def WeakFunctionProperties
    (ρ : Representation ℂ SL(2, ℤ) (Fin d → ℂ)) (k : ℤ)
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (F : ℍ → Fin d → ℂ) : Prop :=
    (∀ i, MDiff (fun τ ↦ F τ i)) ∧
    (∀ γ i, (fun τ ↦ F τ i) ∣[k] γ = fun τ ↦ ρ γ (F τ) i) ∧
    (∀ i, Function.Periodic
      (gaugedComponent B exponents F i ∘ _root_.UpperHalfPlane.ofComplex) 1) ∧
    ∀ i, MeromorphicAt (_root_.UpperHalfPlane.cuspFunction 1
      (gaugedComponent B exponents F i)) 0

private theorem weakFunctionProperties_zero
    (ρ : Representation ℂ SL(2, ℤ) (Fin d → ℂ)) (k : ℤ)
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ) :
    WeakFunctionProperties ρ k B exponents 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _
      exact mdifferentiable_const
    · intro γ i
      ext τ
      simp only [SL_slash_apply, Pi.zero_apply, map_zero, zero_mul]
    · intro i
      rw [gaugedComponent_zero]
      intro z
      rfl
    · intro i
      rw [gaugedComponent_zero]
      exact UpperHalfPlane.meromorphicAt_cuspFunction_const (0 : ℂ)
private theorem weakFunctionProperties_add
    (ρ : Representation ℂ SL(2, ℤ) (Fin d → ℂ)) (k : ℤ)
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (F G : ℍ → Fin d → ℂ) (hF : WeakFunctionProperties ρ k B exponents F)
    (hG : WeakFunctionProperties ρ k B exponents G) :
    WeakFunctionProperties ρ k B exponents (F + G) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      exact (hF.1 i).add (hG.1 i)
    · intro γ i
      -- Expose pointwise addition before using the slash-addition lemma.
      change ((fun τ ↦ F τ i) + fun τ ↦ G τ i) ∣[k] γ = _
      rw [SlashAction.add_slash, hF.2.1 γ i, hG.2.1 γ i]
      ext τ
      simp
    · intro i
      rw [gaugedComponent_add]
      exact (hF.2.2.1 i).add (hG.2.2.1 i)
    · intro i
      rw [gaugedComponent_add]
      exact UpperHalfPlane.meromorphicAt_cuspFunction_add (hF.2.2.2 i) (hG.2.2.2 i)
private theorem weakFunctionProperties_smul
    (ρ : Representation ℂ SL(2, ℤ) (Fin d → ℂ)) (k : ℤ)
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (c : ℂ) (F : ℍ → Fin d → ℂ) (hF : WeakFunctionProperties ρ k B exponents F) :
    WeakFunctionProperties ρ k B exponents (c • F) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      exact (hF.1 i).const_smul c
    · intro γ i
      -- Expose the pointwise scalar action before using the slash-smul lemma.
      change (c • fun τ ↦ F τ i) ∣[k] γ = _
      rw [SL_smul_slash, hF.2.1 γ i]
      ext τ
      simp
    · intro i
      rw [gaugedComponent_smul]
      intro z
      exact congrArg (fun a : ℂ ↦ c • a) (hF.2.2.1 i z)
    · intro i
      rw [gaugedComponent_smul]
      have heq : c • gaugedComponent B exponents F i =
          (fun _ : ℍ ↦ c) * gaugedComponent B exponents F i := by
        ext τ
        rfl
      rw [heq]
      exact UpperHalfPlane.meromorphicAt_cuspFunction_mul
        (UpperHalfPlane.meromorphicAt_cuspFunction_const c) (hF.2.2.2 i)

/-- The full actual weak vector-valued function space in a chosen cusp gauge.
No finite family is substituted for the holomorphic, covariant function space. -/
def weakFunctionSpace
    (ρ : Representation ℂ SL(2, ℤ) (Fin d → ℂ)) (k : ℤ)
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ) :
    Submodule ℂ (ℍ → Fin d → ℂ) where
  carrier := {F | WeakFunctionProperties ρ k B exponents F}
  zero_mem' := weakFunctionProperties_zero ρ k B exponents
  add_mem' hF hG := weakFunctionProperties_add ρ k B exponents _ _ hF hG
  smul_mem' c F hF := weakFunctionProperties_smul ρ k B exponents c F hF

/-- Membership in the actual weak-function space is exactly the bundled
holomorphy, covariance, periodic-gauge and meromorphic-cusp predicate. -/
theorem mem_weakFunctionSpace_iff
    (ρ : Representation ℂ SL(2, ℤ) (Fin d → ℂ)) (k : ℤ)
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (F : ℍ → Fin d → ℂ) :
    F ∈ weakFunctionSpace ρ k B exponents ↔
      (∀ i, MDiff (fun τ ↦ F τ i)) ∧
      (∀ γ i, (fun τ ↦ F τ i) ∣[k] γ = fun τ ↦ ρ γ (F τ) i) ∧
      (∀ i, Function.Periodic
        (gaugedComponent B exponents F i ∘ _root_.UpperHalfPlane.ofComplex) 1) ∧
      ∀ i, MeromorphicAt (_root_.UpperHalfPlane.cuspFunction 1
        (gaugedComponent B exponents F i)) 0 :=
  Iff.rfl

/-- The actual modular invariant preserves the full weak vector-valued space.
Both the group covariance and the meromorphic cusp condition are preserved. -/
theorem weakFunctionSpace_j_mul
    (ρ : Representation ℂ SL(2, ℤ) (Fin d → ℂ)) (k : ℤ)
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ)
    (F : ℍ → Fin d → ℂ) (hF : F ∈ weakFunctionSpace ρ k B exponents) :
    (fun τ ↦ TauCeti.ModularForm.j τ • F τ) ∈ weakFunctionSpace ρ k B exponents := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact TauCeti.ModularForm.j_mdifferentiable.mul (hF.1 i)
  · intro γ i
    have hj : TauCeti.ModularForm.j ∣[(0 : ℤ)] γ = TauCeti.ModularForm.j := by
      ext τ
      simp [SL_slash_apply]
    -- Expose pointwise multiplication so the public slash-product API applies.
    change (TauCeti.ModularForm.j * fun τ ↦ F τ i) ∣[k] γ = _
    rw [← zero_add k, mul_slash_SL2, hj, hF.2.1 γ i]
    ext τ
    simp
  · intro i
    rw [gaugedComponent_mul]
    exact TauCeti.ModularForm.periodic_j_comp_ofComplex.mul (hF.2.2.1 i)
  · intro i
    rw [gaugedComponent_mul]
    exact UpperHalfPlane.meromorphicAt_cuspFunction_mul
      TauCeti.ModularForm.meromorphicAt_cuspFunction_j (hF.2.2.2 i)

/-- Multiplication by the actual modular invariant as a complex-linear map.
The preservation input is proved above for the full actual weak function space. -/
@[expose]
def jLinearMap (W : Submodule ℂ (ℍ → Fin d → ℂ))
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    W →ₗ[ℂ] W where
  toFun F := ⟨fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ, hJ F⟩
  map_add' F G := by
    apply Subtype.ext
    ext τ i
    simp [mul_add]
  map_smul' c F := by
    apply Subtype.ext
    ext τ i
    simp [mul_left_comm]

/-- Multiplication by `j` evaluated as an actual vector-valued function. -/
@[simp]
theorem jLinearMap_apply (W : Submodule ℂ (ℍ → Fin d → ℂ))
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (F : W) (τ : ℍ) :
    (jLinearMap W hJ F : ℍ → Fin d → ℂ) τ =
      TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ := rfl

/-- A chosen bijective principal map, bound to native Laurent coefficients of
the actual meromorphic gauged functions. The subspace and its cusp data are
supplied; bijectivity is not inferred from a finite family's coefficient matrix. -/
structure PrincipalCoordinates (W : Submodule ℂ (ℍ → Fin d → ℂ))
    (B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (exponents : Fin d → ℂ) where
  /-- The chosen complex-linear equivalence to finitely supported principal data. -/
  equiv : W ≃ₗ[ℂ] (ℕ →₀ (Fin d → ℂ))
  meromorphic : ∀ (F : W) (i : Fin d),
    MeromorphicAt (UpperHalfPlane.cuspFunction 1 (gaugedComponent B exponents F i)) 0
  coeff_eq : ∀ (F : W) (n : ℕ) (i : Fin d),
    equiv F n i =
      (UpperHalfPlane.laurentQExpansion 1 (gaugedComponent B exponents F i)).coeff (-(n : ℤ))

namespace PrincipalCoordinates

variable {W : Submodule ℂ (ℍ → Fin d → ℂ)}
    {B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)} {exponents : Fin d → ℂ}

/-- The unique actual section with the specified coefficient at zero and no
negative Laurent coefficients. -/
@[expose]
def constantSection (P : PrincipalCoordinates W B exponents) (v : Fin d → ℂ) : W :=
  P.equiv.symm (Finsupp.single 0 v)

/-- The coefficient-zero preimage construction is complex linear. -/
@[expose]
def constantSectionLinearMap (P : PrincipalCoordinates W B exponents) : (Fin d → ℂ) →ₗ[ℂ] W :=
  P.equiv.symm.toLinearMap.comp (Finsupp.lsingle 0)

/-- The linear normalized-section construction agrees with `constantSection`. -/
@[simp]
theorem constantSectionLinearMap_apply (P : PrincipalCoordinates W B exponents)
    (v : Fin d → ℂ) : P.constantSectionLinearMap v = P.constantSection v := rfl

/-- The chosen principal map reads back the complete principal datum. -/
@[simp]
theorem equiv_constantSection (P : PrincipalCoordinates W B exponents) (v : Fin d → ℂ) :
    P.equiv (P.constantSection v) = Finsupp.single 0 v :=
  P.equiv.apply_symm_apply _

/-- Native Laurent coefficients of a normalized section at all nonpositive indices. -/
theorem constantSection_coeff (P : PrincipalCoordinates W B exponents) (v : Fin d → ℂ)
    (n : ℕ) (i : Fin d) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents (P.constantSection v) i)).coeff (-(n : ℤ)) =
        if n = 0 then v i else 0 := by
  rw [← P.coeff_eq, P.equiv_constantSection]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

/-- The normalized sections, one for each coordinate of the original value space. -/
def basisSection (P : PrincipalCoordinates W B exponents) (i : Fin d) : W :=
  P.constantSection (Pi.single i 1)

/-- The complete nonpositive principal coefficients of a normalized basis section. -/
theorem basisSection_coeff (P : PrincipalCoordinates W B exponents) (i j : Fin d) (n : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents (P.basisSection i) j)).coeff (-(n : ℤ)) =
        if n = 0 then if j = i then 1 else 0 else 0 := by
  rw [basisSection, P.constantSection_coeff]
  by_cases hn : n = 0
  · simp [hn, Pi.single_apply]
  · simp [hn]

/-- The normalized gauge matrix has identity coefficient at exponent zero. -/
theorem basisSection_coeff_zero (P : PrincipalCoordinates W B exponents) :
    (fun i j : Fin d ↦ (UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents (P.basisSection j) i)).coeff 0) =
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  simpa [Matrix.one_apply] using P.basisSection_coeff j i 0

/-- The normalized sections have actual analytic gauged cusp germs: all of their
negative native Laurent coefficients vanish, not just a finite prefix. -/
theorem constantSection_analyticAt (P : PrincipalCoordinates W B exponents)
    (v : Fin d → ℂ) (i : Fin d) :
    AnalyticAt ℂ (_root_.UpperHalfPlane.cuspFunction 1
      (gaugedComponent B exponents (P.constantSection v) i)) 0 := by
  apply (UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
    (P.meromorphic (P.constantSection v) i)).2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro n hn
  have hn' : n < (0 : ℤ) := WithTop.coe_lt_coe.mp hn
  have heq : -(Int.toNat (-n) : ℤ) = n := by omega
  have hne : Int.toNat (-n) ≠ 0 := by omega
  rw [← heq, P.constantSection_coeff]
  simp [hne]

/-- For a periodic actual gauge, the normalized section tends to the prescribed
value at the cusp. This is a limit of the function, not just a coefficient identity. -/
theorem constantSection_tendsto (P : PrincipalCoordinates W B exponents)
    (v : Fin d → ℂ) (i : Fin d)
    (hper : Function.Periodic
      (gaugedComponent B exponents (P.constantSection v) i ∘ _root_.UpperHalfPlane.ofComplex) 1) :
    Filter.Tendsto (gaugedComponent B exponents (P.constantSection v) i)
      _root_.UpperHalfPlane.atImInfty (nhds (v i)) := by
  have hm := P.meromorphic (P.constantSection v) i
  have h0 := (UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
    hm).1 (P.constantSection_analyticAt v i)
  have hc := P.constantSection_coeff v 0 i
  simp only [Nat.cast_zero, neg_zero, ↓reduceIte] at hc
  have ht := UpperHalfPlane.tendsto_laurentQExpansion_coeff_zero (by norm_num) hper hm h0
  rw [hc] at ht
  exact ht

/-- Native Laurent expansion commutes with multiplication by the actual modular
invariant, after applying the fixed cusp basis and exponent gauge. -/
theorem laurentQExpansion_j_mul (F : ℍ → Fin d → ℂ) (i : Fin d)
    (hf : MeromorphicAt (_root_.UpperHalfPlane.cuspFunction 1
      (gaugedComponent B exponents F i)) 0) :
    UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents (fun τ ↦ TauCeti.ModularForm.j τ • F τ) i) =
        UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j *
          UpperHalfPlane.laurentQExpansion 1 (gaugedComponent B exponents F i) := by
  rw [gaugedComponent_mul, UpperHalfPlane.laurentQExpansion_mul
    TauCeti.ModularForm.meromorphicAt_cuspFunction_j hf]

/-- Multiplication by the actual `jᴺ` shifts a normalized analytic gauge by `-N`.
The remaining factor is a convergent power series, including zero components. -/
theorem constantSection_j_pow_laurent (P : PrincipalCoordinates W B exponents)
    (v : Fin d → ℂ) (i : Fin d) (N : ℕ) :
    UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents
        (fun τ ↦ TauCeti.ModularForm.j τ ^ N • (P.constantSection v : ℍ → Fin d → ℂ) τ) i) =
      HahnSeries.single (-(N : ℤ)) 1 *
        (((_root_.UpperHalfPlane.qExpansion 1
          (fun τ ↦ Function.Periodic.qParam 1 τ * TauCeti.ModularForm.j τ) :
            LaurentSeries ℂ) ^ N) *
          (_root_.UpperHalfPlane.qExpansion 1
            (gaugedComponent B exponents (P.constantSection v) i) : LaurentSeries ℂ)) := by
  rw [gaugedComponent_mul]
  -- Display the product Laurent expansion before using its coefficient formula.
  change UpperHalfPlane.laurentQExpansion 1
      (TauCeti.ModularForm.j ^ N *
        gaugedComponent B exponents (P.constantSection v) i) = _
  rw [UpperHalfPlane.laurentQExpansion_mul
    (UpperHalfPlane.meromorphicAt_cuspFunction_pow
      TauCeti.ModularForm.meromorphicAt_cuspFunction_j N)
      (P.meromorphic (P.constantSection v) i),
    UpperHalfPlane.laurentQExpansion_pow
      TauCeti.ModularForm.meromorphicAt_cuspFunction_j,
    UpperHalfPlane.laurentQExpansion_of_analyticAt (P.constantSection_analyticAt v i),
    TauCeti.ModularForm.laurentQExpansion_j]
  simp [mul_pow, HahnSeries.single_pow, mul_assoc]

/-- Every coefficient of the actual gauged `jᴺ` section is a finite power-series
convolution after the explicit pole shift. -/
theorem constantSection_j_pow_coeff (P : PrincipalCoordinates W B exponents)
    (v : Fin d → ℂ) (i : Fin d) (N : ℕ) (m : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents
        (fun τ ↦ TauCeti.ModularForm.j τ ^ N •
          (P.constantSection v : ℍ → Fin d → ℂ) τ) i)).coeff m =
      if m + N < 0 then 0 else
        ((_root_.UpperHalfPlane.qExpansion 1
          (fun τ ↦ Function.Periodic.qParam 1 τ * TauCeti.ModularForm.j τ) ^ N) *
            _root_.UpperHalfPlane.qExpansion 1
              (gaugedComponent B exponents (P.constantSection v) i)).coeff (m + N).natAbs := by
  rw [P.constantSection_j_pow_laurent v i N]
  simp [HahnSeries.coeff_single_mul, ← map_pow, ← map_mul,
    PowerSeries.coeff_coe, sub_eq_add_neg]

/-- The shifted section has no coefficient below its explicit pole bound. -/
theorem constantSection_j_pow_coeff_of_lt (P : PrincipalCoordinates W B exponents)
    (v : Fin d → ℂ) (i : Fin d) (N : ℕ) (m : ℤ) (hm : m < -(N : ℤ)) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents
        (fun τ ↦ TauCeti.ModularForm.j τ ^ N •
          (P.constantSection v : ℍ → Fin d → ℂ) τ) i)).coeff m = 0 := by
  rw [P.constantSection_j_pow_coeff v i N m]
  simp [show m + N < 0 by omega]

/-- The leading Laurent coefficient of `jᴺ` times a normalized section is the
original coordinate vector, because `qj` has constant coefficient one. -/
theorem constantSection_j_pow_leading (P : PrincipalCoordinates W B exponents)
    (v : Fin d → ℂ) (i : Fin d) (N : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugedComponent B exponents
        (fun τ ↦ TauCeti.ModularForm.j τ ^ N • (P.constantSection v : ℍ → Fin d → ℂ) τ) i)).coeff
        (-(N : ℤ)) = v i := by
  rw [P.constantSection_j_pow_coeff]
  have h0 : (_root_.UpperHalfPlane.qExpansion 1
      (gaugedComponent B exponents (P.constantSection v) i)).coeff 0 = v i := by
    have hc := P.constantSection_coeff v 0 i
    rw [UpperHalfPlane.laurentQExpansion_of_analyticAt (P.constantSection_analyticAt v i)] at hc
    simpa only [PowerSeries.coeff_coe, Nat.cast_zero, neg_zero, Int.natAbs_zero,
      lt_self_iff_false, ↓reduceIte] using hc
  simp only [neg_add_cancel, lt_self_iff_false, ↓reduceIte, Int.natAbs_zero]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow]
  have hj : PowerSeries.constantCoeff (_root_.UpperHalfPlane.qExpansion 1
      (fun τ ↦ Function.Periodic.qParam 1 τ * TauCeti.ModularForm.j τ)) = 1 :=
    by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero
  rw [hj, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  simp

/-- The actual `jᴺ` section as a linear construction inside the original space. -/
def jPowSection (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    ℕ → (Fin d → ℂ) →ₗ[ℂ] W
  | 0 => P.constantSectionLinearMap
  | N + 1 => (jLinearMap W hJ).comp (P.jPowSection hJ N)

/-- The recursive construction is pointwise the actual power of `j`. -/
theorem jPowSection_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (v : Fin d → ℂ) :
    (P.jPowSection hJ N v : ℍ → Fin d → ℂ) =
      fun τ ↦ TauCeti.ModularForm.j τ ^ N • (P.constantSection v : ℍ → Fin d → ℂ) τ := by
  induction N with
  | zero =>
    ext τ i
    simp [jPowSection, constantSectionLinearMap, constantSection]
  | succ N ih =>
    -- Remove the submodule coercion before applying the pointwise induction hypothesis.
    change (fun τ ↦ TauCeti.ModularForm.j τ •
      (P.jPowSection hJ N v : ℍ → Fin d → ℂ) τ) = _
    rw [ih]
    ext τ i
    simp only [pow_succ, Pi.smul_apply, smul_eq_mul]
    ring

/-- A successor power section is multiplication by the actual modular invariant. -/
theorem jPowSection_succ (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (v : Fin d → ℂ) :
    P.jPowSection hJ (N + 1) v = (jLinearMap W hJ) (P.jPowSection hJ N v) := by
  rfl

/-- Every power section has exactly its chosen leading principal vector. -/
theorem equiv_jPowSection_self (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (v : Fin d → ℂ) : P.equiv (P.jPowSection hJ N v) N = v := by
  ext i
  rw [P.coeff_eq, P.jPowSection_apply]
  exact P.constantSection_j_pow_leading v i N

/-- No coefficient above the pole bound appears in a power section. -/
theorem equiv_jPowSection_of_lt (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N n : ℕ) (hn : N < n) (v : Fin d → ℂ) :
    P.equiv (P.jPowSection hJ N v) n = 0 := by
  ext i
  rw [P.coeff_eq, P.jPowSection_apply]
  exact P.constantSection_j_pow_coeff_of_lt v i N (-(n : ℤ)) (by omega)

/-- Evaluation of finitely supported vector polynomial coefficients in the
normalized actual sections. No bound on the polynomial is assumed here. -/
def polynomialReconstruction (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    (ℕ →₀ (Fin d → ℂ)) →ₗ[ℂ] W := Finsupp.lsum ℂ (P.jPowSection hJ)

/-- A single polynomial coefficient is the corresponding actual power section. -/
@[simp]
theorem polynomialReconstruction_single (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (v : Fin d → ℂ) :
    P.polynomialReconstruction hJ (Finsupp.single N v) = P.jPowSection hJ N v :=
  Finsupp.lsum_single ℂ (P.jPowSection hJ) N v

/-- The leading principal vector of a bounded polynomial is its top coefficient.
All lower power sections vanish at that principal index. -/
theorem equiv_polynomialReconstruction_top (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (p : ℕ →₀ (Fin d → ℂ)) (N : ℕ) (hp : ∀ n, N < n → p n = 0) :
    P.equiv (P.polynomialReconstruction hJ p) N = p N := by
  classical
  let L : W →ₗ[ℂ] (Fin d → ℂ) := (Finsupp.lapply N).comp P.equiv.toLinearMap
  -- Project the reconstruction Finsupp sum to its coefficient at `N`.
  change L (p.sum fun n v ↦ P.jPowSection hJ n v) = p N
  rw [map_finsuppSum]
  -- Expand the finite sum so the triangular coefficient lemmas apply termwise.
  change (∑ n ∈ p.support, L (P.jPowSection hJ n (p n))) = p N
  rw [Finset.sum_eq_single N]
  · exact P.equiv_jPowSection_self hJ N (p N)
  · intro n _ hne
    by_cases hlt : n < N
    · exact P.equiv_jPowSection_of_lt hJ n N hlt (p n)
    · rw [hp n (by omega), map_zero, map_zero]
  · intro hn
    have hpN : p N = 0 := by simpa only [Finsupp.mem_support_iff, not_not] using hn
    rw [hpN, map_zero, map_zero]

/-- A bounded vector polynomial evaluates to a function with the same pole bound. -/
theorem polynomialReconstruction_bounded (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (p : ℕ →₀ (Fin d → ℂ)) (N : ℕ) (hp : ∀ n, N < n → p n = 0)
    (n : ℕ) (hn : N < n) : P.equiv (P.polynomialReconstruction hJ p) n = 0 := by
  classical
  let L : W →ₗ[ℂ] (Fin d → ℂ) := (Finsupp.lapply n).comp P.equiv.toLinearMap
  -- Project the reconstruction Finsupp sum to the coefficient above the cutoff.
  change L (p.sum fun m v ↦ P.jPowSection hJ m v) = 0
  rw [map_finsuppSum]
  -- Expand the finite sum to apply the cutoff to each supported index.
  change (∑ m ∈ p.support, L (P.jPowSection hJ m (p m))) = 0
  apply Finset.sum_eq_zero
  intro m _
  by_cases hle : m ≤ N
  · exact P.equiv_jPowSection_of_lt hJ m n (by omega) (p m)
  · rw [hp m (by omega), map_zero, map_zero]

/-- The explicit leading-cancellation algorithm has `N + 1` stages. At every
stage it subtracts the actual `jᴺ` section carrying the highest principal vector. -/
def reconstructionData (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    ℕ → W → ℕ →₀ (Fin d → ℂ)
  | 0, F => Finsupp.single 0 (P.equiv F 0)
  | N + 1, F =>
      P.reconstructionData hJ N (F - P.jPowSection hJ (N + 1) (P.equiv F (N + 1))) +
        Finsupp.single (N + 1) (P.equiv F (N + 1))

/-- A cancellation step decreases the actual native principal bound by one. -/
theorem cancellation_bounded (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) (hF : ∀ n, N + 1 < n → P.equiv F n = 0)
    (n : ℕ) (hn : N < n) :
    P.equiv (F - P.jPowSection hJ (N + 1) (P.equiv F (N + 1))) n = 0 := by
  rw [map_sub, Finsupp.sub_apply]
  by_cases heq : n = N + 1
  · subst n
    rw [P.equiv_jPowSection_self, sub_self]
  · rw [hF n (by omega), P.equiv_jPowSection_of_lt hJ (N + 1) n (by omega), sub_self]

/-- The algorithm returns a vector polynomial with the claimed degree bound. -/
theorem reconstructionData_bounded (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) (n : ℕ) (hn : N < n) : P.reconstructionData hJ N F n = 0 := by
  induction N generalizing F with
  | zero => simp [reconstructionData, show n ≠ 0 by omega]
  | succ N ih =>
    simp [reconstructionData, ih _ (by omega), show N + 1 ≠ n by omega]

/-- Leading cancellation reconstructs the actual global function, using only
its native pole bound and the chosen bijective principal map. -/
theorem polynomialReconstruction_reconstructionData (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) (hF : ∀ n, N < n → P.equiv F n = 0) :
    P.polynomialReconstruction hJ (P.reconstructionData hJ N F) = F := by
  induction N generalizing F with
  | zero =>
    rw [reconstructionData, P.polynomialReconstruction_single]
    apply P.equiv.injective
    ext n i
    by_cases hn : n = 0
    · subst n
      exact congrFun (P.equiv_jPowSection_self hJ 0 (P.equiv F 0)) i
    · rw [P.equiv_jPowSection_of_lt hJ 0 n (by omega), hF n (by omega)]
  | succ N ih =>
    rw [reconstructionData, map_add, P.polynomialReconstruction_single,
      ih _ (P.cancellation_bounded hJ N F hF), sub_add_cancel]

/-- The highest nonzero vector coefficient cannot vanish under reconstruction. -/
theorem polynomialReconstruction_injective (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    Function.Injective (P.polynomialReconstruction hJ) := by
  classical
  intro p q hpq
  suffices hzero : p - q = 0 by exact sub_eq_zero.mp hzero
  by_contra hne
  have hsupport : (p - q).support.Nonempty := by
    by_contra hempty
    apply hne
    ext n i
    have hnot : n ∉ (p - q).support := by
      intro hn
      exact hempty ⟨n, hn⟩
    have hz : (p - q) n = 0 := by
      simpa only [Finsupp.mem_support_iff, not_not] using hnot
    exact congrFun hz i
  let N := (p - q).support.max' hsupport
  have hbound : ∀ n, N < n → (p - q) n = 0 := by
    intro n hn
    have hnot : n ∉ (p - q).support := by
      intro hmem
      have hle : n ≤ N := Finset.le_max' _ n hmem
      omega
    simpa only [Finsupp.mem_support_iff, not_not] using hnot
  have htop := P.equiv_polynomialReconstruction_top hJ (p - q) N hbound
  have hvalue : P.polynomialReconstruction hJ (p - q) = 0 := by
    rw [map_sub, hpq, sub_self]
  have hz : (p - q) N = 0 := by simpa [hvalue] using htop.symm
  exact (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupport)) hz

/-- Every actual weak form is reconstructed by the finite cancellation algorithm. -/
theorem polynomialReconstruction_surjective (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    Function.Surjective (P.polynomialReconstruction hJ) := by
  intro F
  obtain ⟨N, hN⟩ := Finsupp.exists_bound (P.equiv F)
  exact ⟨P.reconstructionData hJ N F, P.polynomialReconstruction_reconstructionData hJ N F hN⟩

/-- The finite vector-polynomial reconstruction is a full complex-linear
equivalence with the original actual weak-function space. -/
@[expose]
def polynomialReconstructionEquiv (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    (ℕ →₀ (Fin d → ℂ)) ≃ₗ[ℂ] W := LinearEquiv.ofBijective
      (P.polynomialReconstruction hJ)
      ⟨P.polynomialReconstruction_injective hJ, P.polynomialReconstruction_surjective hJ⟩

/-- The reconstruction equivalence applies the reconstruction linear map. -/
@[simp]
theorem polynomialReconstructionEquiv_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (p : ℕ →₀ (Fin d → ℂ)) :
    P.polynomialReconstructionEquiv hJ p = P.polynomialReconstruction hJ p := rfl

/-- A finite degree cutoff is equivalent to the actual native principal cutoff.
This is an equivalence for the reconstructed global function, not a test on a
selected finite family. -/
theorem polynomialReconstruction_bounded_iff (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (p : ℕ →₀ (Fin d → ℂ)) (N : ℕ) :
    (∀ n, N < n → P.equiv (P.polynomialReconstruction hJ p) n = 0) ↔
      ∀ n, N < n → p n = 0 := by
  constructor
  · intro hp n hn
    have heq : P.reconstructionData hJ N (P.polynomialReconstruction hJ p) = p :=
      P.polynomialReconstruction_injective hJ
        (P.polynomialReconstruction_reconstructionData hJ N _ hp)
    rw [← heq]
    exact P.reconstructionData_bounded hJ N _ n hn
  · intro hp n hn
    exact P.polynomialReconstruction_bounded hJ p N hp n hn

/-- Each actual weak form has one and only one vector polynomial reconstruction. -/
theorem existsUnique_polynomialReconstruction (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (F : W) : ∃! p : ℕ →₀ (Fin d → ℂ), P.polynomialReconstruction hJ p = F := by
  obtain ⟨p, hp⟩ := P.polynomialReconstruction_surjective hJ F
  exact ⟨p, hp, fun q hq ↦ P.polynomialReconstruction_injective hJ (hq.trans hp.symm)⟩

/-- A native pole bound produces a unique polynomial with exactly that cutoff. -/
theorem existsUnique_boundedPolynomialReconstruction (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) (hF : ∀ n, N < n → P.equiv F n = 0) :
    ∃! p : ℕ →₀ (Fin d → ℂ),
      (∀ n, N < n → p n = 0) ∧ P.polynomialReconstruction hJ p = F := by
  refine ⟨P.reconstructionData hJ N F,
    ⟨fun n hn ↦ P.reconstructionData_bounded hJ N F n hn,
      P.polynomialReconstruction_reconstructionData hJ N F hF⟩, ?_⟩
  intro q hq
  exact P.polynomialReconstruction_injective hJ
    (hq.2.trans (P.polynomialReconstruction_reconstructionData hJ N F hF).symm)

/-- The zero polynomial reconstructs zero, and no other polynomial does. -/
@[simp]
theorem polynomialReconstruction_eq_zero_iff (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (p : ℕ →₀ (Fin d → ℂ)) : P.polynomialReconstruction hJ p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    exact P.polynomialReconstruction_injective hJ (hp.trans (map_zero _).symm)
  · rintro rfl
    exact map_zero _

/-- Reconstruction evaluates to the actual finite polynomial combination of
normalized weak sections at every point of the upper half-plane. -/
theorem polynomialReconstruction_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (p : ℕ →₀ (Fin d → ℂ)) (τ : ℍ) :
    (P.polynomialReconstruction hJ p : ℍ → Fin d → ℂ) τ =
      p.sum fun n v ↦ TauCeti.ModularForm.j τ ^ n • (P.constantSection v : ℍ → Fin d → ℂ) τ := by
  classical
  let L : W →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun F ↦ (F : ℍ → Fin d → ℂ) τ
      map_add' := by intro F G; rfl
      map_smul' := by intro c F; rfl }
  -- Evaluation is linear, so expose reconstruction as its finite Finsupp sum.
  change L (p.sum fun n v ↦ P.jPowSection hJ n v) = _
  rw [map_finsuppSum]
  apply Finset.sum_congr rfl
  intro n _
  -- Remove the submodule coercion before using the public pointwise power-section lemma.
  change (P.jPowSection hJ n (p n) : ℍ → Fin d → ℂ) τ = _
  rw [P.jPowSection_apply]

/-- With native pole cutoff zero, the global function is its normalized constant section. -/
theorem eq_constantSection_of_principal_bound_zero (P : PrincipalCoordinates W B exponents)
    (F : W) (hF : ∀ n, 0 < n → P.equiv F n = 0) :
    F = P.constantSection (P.equiv F 0) := by
  apply P.equiv.injective
  rw [P.equiv_constantSection]
  ext n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [hF n (Nat.pos_of_ne_zero hn)]
    simp [hn]

/-- The one-pole algorithm explicitly subtracts the constant principal vector
of the actual `j` section; its correction is computed, not assumed to be zero. -/
theorem reconstructionData_one (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (F : W) :
    P.reconstructionData hJ 1 F =
      Finsupp.single 0 (P.equiv F 0 - P.equiv (P.jPowSection hJ 1 (P.equiv F 1)) 0) +
        Finsupp.single 1 (P.equiv F 1) := by
  simp only [reconstructionData, map_sub, Finsupp.sub_apply]

/-- Equality of every nonpositive native Laurent coefficient gives actual global
equality in the original function subspace, by the explicitly chosen bijection. -/
theorem eq_of_principal_coeff_eq (P : PrincipalCoordinates W B exponents) (F G : W)
    (h : ∀ (n : ℕ) (i : Fin d),
      (UpperHalfPlane.laurentQExpansion 1 (gaugedComponent B exponents F i)).coeff (-(n : ℤ)) =
        (UpperHalfPlane.laurentQExpansion 1 (gaugedComponent B exponents G i)).coeff (-(n : ℤ))) :
    F = G := by
  apply P.equiv.injective
  ext n i
  exact (P.coeff_eq F n i).trans ((h n i).trans (P.coeff_eq G n i).symm)

end PrincipalCoordinates
end TauCeti.VectorValuedModularForm
