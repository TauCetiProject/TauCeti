/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.BoundedPoleFiniteDimensional.CuspClearing
public import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Scalar and Sturm embeddings for uniformly bounded-pole vector-valued forms

Uniform discriminant clearing embeds the vector-valued carrier into a tuple of scalar modular
forms on the representation kernel.  Using the canonical finite basis and the scalar Sturm map
then gives a finite tuple of Fourier coefficients which still detects the original form.
-/

public noncomputable section

open UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm

namespace TauCeti.BoundedPoleFiniteDimensional

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [Finite ι]

/-- The scalar modular form obtained by clearing a coordinate with any fixed `m ≥ P`. -/
def clearedCoordinateAt (b : Module.Basis ι ℂ V) (ρ : Representation V) [Finite ρ.range]
    (k : ℤ) (P m : ℕ) (hm : P ≤ m) (F : boundedPoleSubmodule b ρ k P) (i : ι) :
    ModularForm (kernel ρ) (k + 12 * (m : ℤ)) :=
  Classical.choose <| by
    have hF := mem_boundedPoleSubmodule.mp F.property
    exact exists_modularForm_coordinate_mul_discriminant_pow b i hF.1.1 hF.1.2 hF.2 hm

omit [Finite ι] in
@[simp]
theorem clearedCoordinateAt_coe (b : Module.Basis ι ℂ V) (ρ : Representation V)
    [Finite ρ.range] (k : ℤ) (P m : ℕ) (hm : P ≤ m)
    (F : boundedPoleSubmodule b ρ k P) (i : ι) :
    ⇑(clearedCoordinateAt b ρ k P m hm F i) =
      coordinate b i F.val * ModularForm.discriminant ^ m :=
  Classical.choose_spec <| by
    have hF := mem_boundedPoleSubmodule.mp F.property
    exact exists_modularForm_coordinate_mul_discriminant_pow b i hF.1.1 hF.1.2 hF.2 hm

/-- Uniform discriminant clearing by an arbitrary common exponent `m ≥ P`. -/
def clearingMapAt (b : Module.Basis ι ℂ V) (ρ : Representation V) [Finite ρ.range]
    (k : ℤ) (P m : ℕ) (hm : P ≤ m) :
    boundedPoleSubmodule b ρ k P →ₗ[ℂ]
      ι → ModularForm (kernel ρ) (k + 12 * (m : ℤ)) where
  toFun F i := clearedCoordinateAt b ρ k P m hm F i
  map_add' F G := by
    ext i τ
    change clearedCoordinateAt b ρ k P m hm (F + G) i τ =
      clearedCoordinateAt b ρ k P m hm F i τ +
        clearedCoordinateAt b ρ k P m hm G i τ
    rw [congrFun (clearedCoordinateAt_coe b ρ k P m hm (F + G) i) τ,
      congrFun (clearedCoordinateAt_coe b ρ k P m hm F i) τ,
      congrFun (clearedCoordinateAt_coe b ρ k P m hm G i) τ]
    simp [coordinate, add_mul]
  map_smul' c F := by
    ext i τ
    change clearedCoordinateAt b ρ k P m hm (c • F) i τ =
      c * clearedCoordinateAt b ρ k P m hm F i τ
    rw [congrFun (clearedCoordinateAt_coe b ρ k P m hm (c • F) i) τ,
      congrFun (clearedCoordinateAt_coe b ρ k P m hm F i) τ]
    simp [coordinate, mul_assoc]

omit [Finite ι] in
/-- Clearing by any common exponent is injective because `Δ` has no zeros on `ℍ`. -/
theorem clearingMapAt_injective (b : Module.Basis ι ℂ V) (ρ : Representation V)
    [Finite ρ.range] (k : ℤ) (P m : ℕ) (hm : P ≤ m) :
    Function.Injective (clearingMapAt b ρ k P m hm) := by
  intro F G hFG
  apply Subtype.ext
  funext τ
  apply b.repr.injective
  ext i
  have hi := congrFun hFG i
  have hiτ := congrArg
    (fun f : ModularForm (kernel ρ) (k + 12 * (m : ℤ)) => f τ) hi
  change clearedCoordinateAt b ρ k P m hm F i τ =
    clearedCoordinateAt b ρ k P m hm G i τ at hiτ
  rw [clearedCoordinateAt_coe, clearedCoordinateAt_coe] at hiτ
  change b.repr (F.val τ) i * ModularForm.discriminant τ ^ m =
    b.repr (G.val τ) i * ModularForm.discriminant τ ^ m at hiτ
  exact mul_right_cancel₀ (pow_ne_zero m (ModularForm.discriminant_ne_zero τ)) hiτ

omit [Finite ι] in
/-- Increasing the common clearing exponent only multiplies every cleared coordinate by the
corresponding additional power of `Δ`. -/
theorem clearedCoordinateAt_compatibility (b : Module.Basis ι ℂ V)
    (ρ : Representation V) [Finite ρ.range] (k : ℤ) (P m n : ℕ)
    (hm : P ≤ m) (hn : P ≤ n) (hmn : m ≤ n)
    (F : boundedPoleSubmodule b ρ k P) (i : ι) :
    ⇑(clearedCoordinateAt b ρ k P n hn F i) =
      ⇑(clearedCoordinateAt b ρ k P m hm F i) *
        ModularForm.discriminant ^ (n - m) := by
  rw [clearedCoordinateAt_coe, clearedCoordinateAt_coe]
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmn]

omit [Finite ι] in
/-- The tuple obtained by uniform clearing retains the full representation-valued covariance,
not just the scalar modularity visible on `kernel ρ`. -/
theorem clearedCoordinateAt_slash_eq_sum [Fintype ι] (b : Module.Basis ι ℂ V)
    (ρ : Representation V) [Finite ρ.range] (k : ℤ) (P m : ℕ) (hm : P ≤ m)
    (F : boundedPoleSubmodule b ρ k P) (i : ι) (γ : SL(2, ℤ)) :
    ⇑(clearedCoordinateAt b ρ k P m hm F i) ∣[k + 12 * (m : ℤ)] γ =
      ∑ j, (b.repr ((ρ γ : V →ₗ[ℂ] V) (b j)) i) •
        ⇑(clearedCoordinateAt b ρ k P m hm F j) := by
  rw [clearedCoordinateAt_coe, coordinate_mul_discriminant_pow_slash]
  have hcov := (mem_boundedPoleSubmodule.mp F.property).1.2
  rw [scalarAtCusp, hcov.coordinate_slash_eq_sum b i γ]
  ext τ
  simp only [Pi.mul_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    clearedCoordinateAt_coe]
  rw [Finset.sum_mul]
  simp only [mul_assoc]

/-- Reconstruct a vector-valued function from a tuple of cleared scalar modular forms by dividing
each coordinate by the common nonvanishing power of `Δ`. -/
def unclearedTupleFunction (b : Module.Basis ι ℂ V)
    (ρ : Representation V) (k : ℤ) (m : ℕ)
    (f : ι → ModularForm (kernel ρ) (k + 12 * (m : ℤ))) : ℍ → V :=
  fun τ ↦ b.equivFun.symm fun i ↦ f i τ / ModularForm.discriminant τ ^ m

omit [FiniteDimensional ℂ V] in
@[simp]
theorem coordinate_unclearedTupleFunction (b : Module.Basis ι ℂ V)
    (ρ : Representation V) (k : ℤ) (m : ℕ)
    (f : ι → ModularForm (kernel ρ) (k + 12 * (m : ℤ))) (i : ι) :
    coordinate b i (unclearedTupleFunction b ρ k m f) =
      fun τ ↦ f i τ / ModularForm.discriminant τ ^ m := by
  funext τ
  change b.equivFun (b.equivFun.symm
    (fun j ↦ f j τ / ModularForm.discriminant τ ^ m)) i = _
  rw [LinearEquiv.apply_symm_apply]

/-- Dividing a genuinely cleared tuple by `Δ^m` recovers the original vector-valued function. -/
theorem unclearedTupleFunction_clearingMapAt (b : Module.Basis ι ℂ V)
    (ρ : Representation V) [Finite ρ.range] (k : ℤ) (P m : ℕ) (hm : P ≤ m)
    (F : boundedPoleSubmodule b ρ k P) :
    unclearedTupleFunction b ρ k m (clearingMapAt b ρ k P m hm F) = F.val := by
  funext τ
  apply b.equivFun.injective
  funext i
  change coordinate b i (unclearedTupleFunction b ρ k m
    (clearingMapAt b ρ k P m hm F)) τ = coordinate b i F.val τ
  rw [congrFun (coordinate_unclearedTupleFunction b ρ k m
    (clearingMapAt b ρ k P m hm F) i) τ]
  change clearedCoordinateAt b ρ k P m hm F i τ /
      ModularForm.discriminant τ ^ m = b.repr (F.val τ) i
  rw [congrFun (clearedCoordinateAt_coe b ρ k P m hm F i) τ]
  exact mul_div_cancel_right₀ _ (pow_ne_zero m (ModularForm.discriminant_ne_zero τ))

/-- Clearing the reconstructed function returns the tuple, provided the reconstruction satisfies
the bounded-pole carrier conditions. -/
theorem clearingMapAt_unclearedTupleFunction (b : Module.Basis ι ℂ V)
    (ρ : Representation V) [Finite ρ.range] (k : ℤ) (P m : ℕ) (hm : P ≤ m)
    (f : ι → ModularForm (kernel ρ) (k + 12 * (m : ℤ)))
    (hf : unclearedTupleFunction b ρ k m f ∈ boundedPoleSubmodule b ρ k P) :
    clearingMapAt b ρ k P m hm ⟨unclearedTupleFunction b ρ k m f, hf⟩ = f := by
  funext i
  ext τ
  change clearedCoordinateAt b ρ k P m hm
    ⟨unclearedTupleFunction b ρ k m f, hf⟩ i τ = f i τ
  rw [congrFun (clearedCoordinateAt_coe b ρ k P m hm
    ⟨unclearedTupleFunction b ρ k m f, hf⟩ i) τ]
  change coordinate b i (unclearedTupleFunction b ρ k m f) τ *
    ModularForm.discriminant τ ^ m = f i τ
  rw [congrFun (coordinate_unclearedTupleFunction b ρ k m f i) τ]
  exact div_mul_cancel₀ _ (pow_ne_zero m (ModularForm.discriminant_ne_zero τ))

/-- Exact image characterization of the uniform clearing map.  The middle clause is the full
`ρ`-covariance of the reconstructed vector-valued function; scalar kernel modularity alone is not
used as a substitute. -/
theorem mem_range_clearingMapAt_iff (b : Module.Basis ι ℂ V)
    (ρ : Representation V) [Finite ρ.range] (k : ℤ) (P m : ℕ) (hm : P ≤ m)
    (f : ι → ModularForm (kernel ρ) (k + 12 * (m : ℤ))) :
    f ∈ LinearMap.range (clearingMapAt b ρ k P m hm) ↔
      (MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) (unclearedTupleFunction b ρ k m f) ∧
        IsCovariant ρ k (unclearedTupleFunction b ρ k m f)) ∧
        IsUniformlyPoleBounded b ρ k P (unclearedTupleFunction b ρ k m f) := by
  rw [← mem_boundedPoleSubmodule]
  constructor
  · rintro ⟨F, rfl⟩
    simp [unclearedTupleFunction_clearingMapAt b ρ k P m hm F, F.property]
  · intro hf
    exact ⟨⟨unclearedTupleFunction b ρ k m f, hf⟩,
      clearingMapAt_unclearedTupleFunction b ρ k P m hm f hf⟩

/-- The canonical-basis clearing map for any fixed exponent `m ≥ P`. -/
def canonicalClearingMapAt (ρ : Representation V) [Finite ρ.range]
    (k : ℤ) (P m : ℕ) (hm : P ≤ m) :
    boundedPoleSubmodule (Module.finBasis ℂ V) ρ k P →ₗ[ℂ]
      Fin (Module.finrank ℂ V) → ModularForm (kernel ρ) (k + 12 * (m : ℤ)) :=
  clearingMapAt (Module.finBasis ℂ V) ρ k P m hm

/-- Apply the scalar Sturm map after clearing by an arbitrary common exponent. -/
def sturmTupleMapAt (ρ : Representation V) [Finite ρ.range]
    (k : ℤ) (m : ℕ) :
    (Fin (Module.finrank ℂ V) → ModularForm (kernel ρ) (k + 12 * (m : ℤ))) →ₗ[ℂ]
      Fin (Module.finrank ℂ V) →
        Fin (ModularForm.sturmLength (kernel ρ) (k + 12 * (m : ℤ))) → ℂ :=
  LinearMap.pi fun i ↦ (ModularForm.sturmCoeffsₗ (k + 12 * (m : ℤ))).comp
    (LinearMap.proj i)

omit [FiniteDimensional ℂ V] in
theorem sturmTupleMapAt_injective (ρ : Representation V) [Finite ρ.range]
    (k : ℤ) (m : ℕ) : Function.Injective (sturmTupleMapAt (V := V) ρ k m) := by
  intro f g hfg
  funext i
  apply ModularForm.sturmCoeffsₗ_injective
  simpa [sturmTupleMapAt] using congrFun hfg i

/-- The finite coefficient embedding after clearing by any fixed `m ≥ P`. -/
def sturmEmbeddingAt (ρ : Representation V) [Finite ρ.range]
    (k : ℤ) (P m : ℕ) (hm : P ≤ m) :
    boundedPoleSubmodule (Module.finBasis ℂ V) ρ k P →ₗ[ℂ]
      Fin (Module.finrank ℂ V) →
        Fin (ModularForm.sturmLength (kernel ρ) (k + 12 * (m : ℤ))) → ℂ :=
  (sturmTupleMapAt ρ k m).comp (canonicalClearingMapAt ρ k P m hm)

theorem sturmEmbeddingAt_injective (ρ : Representation V) [Finite ρ.range]
    (k : ℤ) (P m : ℕ) (hm : P ≤ m) :
    Function.Injective (sturmEmbeddingAt (V := V) ρ k P m hm) :=
  (sturmTupleMapAt_injective ρ k m).comp
    (clearingMapAt_injective (Module.finBasis ℂ V) ρ k P m hm)

end TauCeti.BoundedPoleFiniteDimensional
