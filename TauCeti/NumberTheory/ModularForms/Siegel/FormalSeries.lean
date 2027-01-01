/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Siegel.FourierIndex
public import TauCeti.RepresentationTheory.SymmetricPower

/-!
# Covariant formal Siegel series

Fix a commutative ring `R`, an `R`-module `M`, a symmetric degree `d`, a denominator bound `D`
and a subgroup `Γ ≤ SL(2, ℤ)`. Genus-two vector-valued forms of weight `(k + d, k)` have Fourier
coefficients in `C_d = Sym^d(R²) ⊗ M`. Their Fourier expansion at a split cusp is a function
`Q ↦ a(Q)` on rational binary quadratic forms that vanishes outside the Fourier indices of
denominator bound `D`, and that is covariant under the Levi subgroup:
`a(γ · Q) = ρ_d(γ) a(Q)` for `γ ∈ Γ`, where `γ · Q = γ Q γᵀ` is the normalized change of
variables and `ρ_d` is the `d`-th symmetric power of the standard action of `2 × 2` matrices on
`R²`, acting trivially on `M`.

A **formal Siegel series** is any such coefficient function; it need not be the expansion of a
form. They form a submodule of all coefficient functions. This submodule is meant as the domain of
formal Hecke operators at `p`, which reindex and transport coefficients; those operators are not
defined here. The coefficient action is defined for all integral `2 × 2` matrices, not only
invertible ones, because those operators transport coefficients by matrices of determinant `p`.
No hypothesis on `M` is made: torsion coefficient modules such as `R/ϖᵐ` and `K/R` are allowed.

## Main definitions

* `TauCeti.SiegelModularForm.coefficientRep R M d`: the action `ρ_d ⊗ 1` of the monoid of
  integral `2 × 2` matrices on `Sym^d(R²) ⊗ M`.
* `TauCeti.SiegelModularForm.formalSeries R M d D Γ`: the submodule of coefficient functions
  supported on the Fourier indices of bound `D` and covariant under `Γ`.
* `TauCeti.SiegelModularForm.formalSeriesCoeff Q`: the coefficient at `Q`, as a linear map.
* `TauCeti.SiegelModularForm.formalSeriesMap g`: the map of formal series induced by a linear
  map `g` of coefficient modules.

## Main results

* `TauCeti.SiegelModularForm.formalSeriesCoeff_normalizedAction`: covariance
  `a(γ · Q) = ρ_d(γ) a(Q)`.
* `TauCeti.SiegelModularForm.formalSeries_ext`: formal series agreeing at every Fourier index
  are equal.
* `TauCeti.SiegelModularForm.extendFourierCoefficients_mem_formalSeries_iff`: the zero extension
  of a function on the Fourier indices is a formal series exactly when it is covariant on them.
* `TauCeti.SiegelModularForm.coefficientRep_formalSeriesCoeff_of_normalizedAction_eq`: the
  coefficient at `Q` is fixed by the stabilizer of `Q` in `Γ`.
* `TauCeti.SiegelModularForm.indicator_const_mem_formalSeries_zero`: in symmetric degree `0`, a
  constant function on the Fourier indices is a formal series, for any coefficient module.
* `TauCeti.SiegelModularForm.two_smul_formalSeriesCoeff_eq_zero`: if `-1 ∈ Γ` and `d` is odd,
  every coefficient is killed by `2`.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), §8.2, internal pp. 56–57, where formal Siegel
  series with coefficients in `Sym^d ⊗ M` are introduced.
-/

public section

open Matrix
open scoped MatrixGroups TensorProduct

namespace TauCeti.SiegelModularForm

section CoefficientRep

variable (R : Type*) [CommRing R] (M : Type*) [AddCommMonoid M] [Module R M] (d : ℕ)

/-- The **coefficient action** `ρ_d ⊗ 1` of the monoid of integral `2 × 2` matrices on
`Sym^d(R²) ⊗ M`: a matrix `A` acts on `R²` by `v ↦ A v`, on the `d`-th symmetric power by
the induced map, and trivially on `M`. It is defined for all integral matrices, invertible or
not. -/
noncomputable def coefficientRep :
    Representation R (Matrix (Fin 2) (Fin 2) ℤ) (Sym[R]^d(Fin 2 → R) ⊗[R] M) :=
  (Representation.symmetricPower
    (mulVecModuleEnd.comp (Int.castRingHom R).mapMatrix.toMonoidHom :
      Representation R (Matrix (Fin 2) (Fin 2) ℤ) (Fin 2 → R)) d).tprod
    (Representation.trivial R _ M)

variable {R M d}

/-- The coefficient action is the symmetric power of multiplication by the matrix, tensored with
the identity of `M`. -/
theorem coefficientRep_apply (A : Matrix (Fin 2) (Fin 2) ℤ) :
    coefficientRep R M d A =
      LinearMap.rTensor M (SymmetricPower.map (ι := Fin d) (A.map (Int.cast : ℤ → R)).mulVecLin) :=
  TensorProduct.ext' fun _ _ ↦ by simp [coefficientRep, Representation.trivial_apply]

/-- On a pure tensor, the coefficient action multiplies every factor by the matrix. -/
@[simp]
theorem coefficientRep_tprod_tmul (A : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin d → Fin 2 → R)
    (m : M) :
    coefficientRep R M d A ((⨂ₛ[R] i, v i) ⊗ₜ m) =
      (⨂ₛ[R] i, A.map (Int.cast : ℤ → R) *ᵥ v i) ⊗ₜ m := by
  rw [coefficientRep_apply, LinearMap.rTensor_tmul, SymmetricPower.map_tprod]
  simp only [mulVecLin_apply]

/-- A scalar matrix `c I₂` acts on `Sym^d(R²) ⊗ M` as multiplication by `c ^ d`. -/
theorem coefficientRep_scalar (c : ℤ) (x : Sym[R]^d(Fin 2 → R) ⊗[R] M) :
    coefficientRep R M d (scalar (Fin 2) c) x = ((c : R) ^ d) • x := by
  have h : ((scalar (Fin 2) c).map (Int.cast : ℤ → R)).mulVecLin = (c : R) • LinearMap.id := by
    rw [scalar_apply, diagonal_map Int.cast_zero]
    ext v i
    simp [mulVec_diagonal]
  rw [coefficientRep_apply, h, SymmetricPower.map_smul_eq_pow_smul, SymmetricPower.map_id,
    LinearMap.rTensor_smul, Fintype.card_fin, LinearMap.rTensor_id, LinearMap.smul_apply,
    LinearMap.id_apply]

/-- In symmetric degree `0` the coefficient action is trivial. -/
@[simp]
theorem coefficientRep_zero_apply (A : Matrix (Fin 2) (Fin 2) ℤ)
    (x : Sym[R]^0(Fin 2 → R) ⊗[R] M) : coefficientRep R M 0 A x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul x m => simp [coefficientRep, Representation.trivial_apply]
  | add x y hx hy => rw [map_add, hx, hy]

/-- **Naturality in the coefficient module.** A linear map `g : M → N` intertwines the coefficient
actions on `Sym^d(R²) ⊗ M` and `Sym^d(R²) ⊗ N`. -/
theorem coefficientRep_lTensor {N : Type*} [AddCommMonoid N] [Module R N] (g : M →ₗ[R] N)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (x : Sym[R]^d(Fin 2 → R) ⊗[R] M) :
    coefficientRep R N d A (g.lTensor _ x) = g.lTensor _ (coefficientRep R M d A x) := by
  simp only [coefficientRep_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    LinearMap.lTensor_comp_rTensor]

end CoefficientRep

section FormalSeries

variable (R : Type*) [CommRing R] (M : Type*) [AddCommMonoid M] [Module R M] (d : ℕ) (D : ℕ+)
  (Γ : Subgroup SL(2, ℤ))

/-- **Formal Siegel series** of symmetric degree `d`, denominator bound `D` and level `Γ`, with
coefficients in `Sym^d(R²) ⊗ M`: the coefficient functions `a` on rational binary quadratic forms
that vanish outside the Fourier indices of bound `D` and satisfy `a(γ · Q) = ρ_d(γ) a(Q)` for
every `γ ∈ Γ`, where `γ · Q` is the normalized change of variables. -/
noncomputable def formalSeries :
    Submodule R (BinaryQuadraticForm ℚ → Sym[R]^d(Fin 2 → R) ⊗[R] M) where
  carrier := {f | (∀ Q ∉ fourierIndices D, f Q = 0) ∧
    ∀ γ ∈ Γ, ∀ Q : BinaryQuadraticForm ℚ,
      f (Q.normalizedAction (SpecialLinearGroup.mapGL ℚ γ)) =
        coefficientRep R M d (γ : Matrix (Fin 2) (Fin 2) ℤ) (f Q)}
  add_mem' {f g} hf hg :=
    ⟨fun Q hQ ↦ by simp [hf.1 Q hQ, hg.1 Q hQ],
      fun γ hγ Q ↦ by simp [hf.2 γ hγ Q, hg.2 γ hγ Q]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩
  smul_mem' c f hf :=
    ⟨fun Q hQ ↦ by simp [hf.1 Q hQ], fun γ hγ Q ↦ by simp [hf.2 γ hγ Q]⟩

variable {R M d D Γ}

/-- A coefficient function is a formal series when it vanishes at every inadmissible index and is
covariant under `Γ`. -/
theorem mem_formalSeries_iff {f : BinaryQuadraticForm ℚ → Sym[R]^d(Fin 2 → R) ⊗[R] M} :
    f ∈ formalSeries R M d D Γ ↔
      (∀ Q ∉ fourierIndices D, f Q = 0) ∧
        ∀ γ ∈ Γ, ∀ Q : BinaryQuadraticForm ℚ,
          f (Q.normalizedAction (SpecialLinearGroup.mapGL ℚ γ)) =
            coefficientRep R M d (γ : Matrix (Fin 2) (Fin 2) ℤ) (f Q) :=
  Iff.rfl

/-- In symmetric degree `0` a formal series is a `Γ`-invariant function supported on the Fourier
indices. -/
theorem mem_formalSeries_zero_iff {f : BinaryQuadraticForm ℚ → Sym[R]^0(Fin 2 → R) ⊗[R] M} :
    f ∈ formalSeries R M 0 D Γ ↔
      (∀ Q ∉ fourierIndices D, f Q = 0) ∧
        ∀ γ ∈ Γ, ∀ Q : BinaryQuadraticForm ℚ,
          f (Q.normalizedAction (SpecialLinearGroup.mapGL ℚ γ)) = f Q := by
  simp only [mem_formalSeries_iff, coefficientRep_zero_apply]

/-- In symmetric degree `0`, the function with constant value `c` on the Fourier indices and zero
elsewhere is a formal series of every level. Its coefficients can be torsion: no hypothesis is
made on `M`. -/
theorem indicator_const_mem_formalSeries_zero (c : Sym[R]^0(Fin 2 → R) ⊗[R] M) :
    (fourierIndices D : Set (BinaryQuadraticForm ℚ)).indicator (fun _ ↦ c) ∈
      formalSeries R M 0 D Γ := by
  refine mem_formalSeries_zero_iff.mpr ⟨fun Q hQ ↦ Set.indicator_of_notMem hQ _, fun γ _ Q ↦ ?_⟩
  by_cases hQ : Q ∈ fourierIndices D
  · rw [Set.indicator_of_mem hQ, Set.indicator_of_mem
      ((mem_fourierIndices_normalizedAction_mapGL_iff γ).mpr hQ)]
  · rw [Set.indicator_of_notMem hQ, Set.indicator_of_notMem
      ((mem_fourierIndices_normalizedAction_mapGL_iff γ).not.mpr hQ)]

/-- Every formal series is supported on the Fourier indices. -/
theorem formalSeries_le_fourierCoefficientSubmodule :
    formalSeries R M d D Γ ≤ fourierCoefficientSubmodule R (Sym[R]^d(Fin 2 → R) ⊗[R] M) D :=
  fun _ hf ↦ (mem_fourierCoefficientSubmodule _ _ _).mpr hf.1

/-- A formal series of level `Γ` is a formal series of every smaller level. -/
theorem formalSeries_anti {Γ' : Subgroup SL(2, ℤ)} (h : Γ' ≤ Γ) :
    formalSeries R M d D Γ ≤ formalSeries R M d D Γ' :=
  fun _ hf ↦ ⟨hf.1, fun γ hγ ↦ hf.2 γ (h hγ)⟩

/-- Enlarging the denominator bound by divisibility enlarges the module of formal series. -/
theorem formalSeries_le {E : ℕ+} (h : (D : ℕ) ∣ (E : ℕ)) :
    formalSeries R M d D Γ ≤ formalSeries R M d E Γ :=
  fun _ hf ↦ ⟨fun Q hQ ↦ hf.1 Q fun hDQ ↦ hQ (fourierIndices_le h hDQ), hf.2⟩

/-- The **coefficient** of a formal series at a rational binary quadratic form `Q`, as a linear
map to `Sym^d(R²) ⊗ M`. -/
noncomputable def formalSeriesCoeff (Q : BinaryQuadraticForm ℚ) :
    formalSeries R M d D Γ →ₗ[R] Sym[R]^d(Fin 2 → R) ⊗[R] M :=
  (LinearMap.proj Q).comp (formalSeries R M d D Γ).subtype

/-- The coefficient of a formal series is the value of its coefficient function. -/
theorem formalSeriesCoeff_apply (Q : BinaryQuadraticForm ℚ) (F : formalSeries R M d D Γ) :
    formalSeriesCoeff Q F = (F : BinaryQuadraticForm ℚ → Sym[R]^d(Fin 2 → R) ⊗[R] M) Q :=
  (rfl)

/-- The coefficients of the formal series built from a covariant coefficient function are its
values. -/
@[simp]
theorem formalSeriesCoeff_mk (Q : BinaryQuadraticForm ℚ)
    (f : BinaryQuadraticForm ℚ → Sym[R]^d(Fin 2 → R) ⊗[R] M) (hf : f ∈ formalSeries R M d D Γ) :
    formalSeriesCoeff Q ⟨f, hf⟩ = f Q :=
  (rfl)

/-- A formal series has coefficient zero at every index outside the Fourier indices. -/
@[simp]
theorem formalSeriesCoeff_eq_zero_of_notMem {Q : BinaryQuadraticForm ℚ} (hQ : Q ∉ fourierIndices D)
    (F : formalSeries R M d D Γ) : formalSeriesCoeff Q F = 0 :=
  F.property.1 Q hQ

/-- **Covariance.** For `γ ∈ Γ`, the coefficient at `γ · Q` is `ρ_d(γ)` applied to the coefficient
at `Q`. -/
theorem formalSeriesCoeff_normalizedAction {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (Q : BinaryQuadraticForm ℚ)
    (F : formalSeries R M d D Γ) :
    formalSeriesCoeff (Q.normalizedAction (SpecialLinearGroup.mapGL ℚ γ)) F =
      coefficientRep R M d (γ : Matrix (Fin 2) (Fin 2) ℤ) (formalSeriesCoeff Q F) :=
  F.property.2 γ hγ Q

/-- **Formal series are determined by their coefficients at the Fourier indices.** -/
@[ext]
theorem formalSeries_ext {F G : formalSeries R M d D Γ}
    (h : ∀ Q ∈ fourierIndices D, formalSeriesCoeff Q F = formalSeriesCoeff Q G) : F = G := by
  refine Subtype.ext (funext fun Q ↦ ?_)
  by_cases hQ : Q ∈ fourierIndices D
  · exact h Q hQ
  · rw [← formalSeriesCoeff_apply, ← formalSeriesCoeff_apply,
      formalSeriesCoeff_eq_zero_of_notMem hQ, formalSeriesCoeff_eq_zero_of_notMem hQ]

/-- **Zero extension of covariant coefficients.** The zero extension of a function on the Fourier
indices is a formal series exactly when the function is covariant under `Γ` on the indices, which
`Γ` permutes. -/
theorem extendFourierCoefficients_mem_formalSeries_iff
    (f : fourierIndices D → Sym[R]^d(Fin 2 → R) ⊗[R] M) :
    ((extendFourierCoefficients R _ D f : fourierCoefficientSubmodule R _ D) :
        BinaryQuadraticForm ℚ → Sym[R]^d(Fin 2 → R) ⊗[R] M) ∈ formalSeries R M d D Γ ↔
      ∀ γ ∈ Γ, ∀ Q : fourierIndices D,
        f ⟨(Q : BinaryQuadraticForm ℚ).normalizedAction (SpecialLinearGroup.mapGL ℚ γ),
            (mem_fourierIndices_normalizedAction_mapGL_iff γ).mpr Q.property⟩ =
          coefficientRep R M d (γ : Matrix (Fin 2) (Fin 2) ℤ) (f Q) := by
  refine ⟨fun hf γ hγ Q ↦ ?_, fun hf ↦ ⟨fun Q hQ ↦ ?_, fun γ hγ Q ↦ ?_⟩⟩
  · have h := hf.2 γ hγ Q
    rwa [extendFourierCoefficients_apply_coe R _ D f Q,
      extendFourierCoefficients_apply_coe R _ D f
        ⟨_, (mem_fourierIndices_normalizedAction_mapGL_iff γ).mpr Q.property⟩] at h
  · exact extendFourierCoefficients_apply_of_notMem R _ D f hQ
  · by_cases hQ : Q ∈ fourierIndices D
    · rw [extendFourierCoefficients_apply_coe R _ D f
        ⟨_, (mem_fourierIndices_normalizedAction_mapGL_iff γ).mpr hQ⟩, hf γ hγ ⟨Q, hQ⟩,
        extendFourierCoefficients_apply_coe R _ D f ⟨Q, hQ⟩]
    · rw [extendFourierCoefficients_apply_of_notMem R _ D f hQ,
        extendFourierCoefficients_apply_of_notMem R _ D f
          ((mem_fourierIndices_normalizedAction_mapGL_iff γ).not.mpr hQ), map_zero]

/-- **Invariance under the stabilizer.** If `γ ∈ Γ` fixes `Q`, then the coefficient at `Q` is
fixed by `ρ_d(γ)`. -/
theorem coefficientRep_formalSeriesCoeff_of_normalizedAction_eq {γ : SL(2, ℤ)} (hγ : γ ∈ Γ)
    {Q : BinaryQuadraticForm ℚ} (hQ : Q.normalizedAction (SpecialLinearGroup.mapGL ℚ γ) = Q)
    (F : formalSeries R M d D Γ) :
    coefficientRep R M d (γ : Matrix (Fin 2) (Fin 2) ℤ) (formalSeriesCoeff Q F) =
      formalSeriesCoeff Q F := by
  rw [← formalSeriesCoeff_normalizedAction hγ, hQ]

/-- If `-1 ∈ Γ`, every coefficient of a formal series is fixed by `(-1) ^ d`. -/
theorem neg_one_pow_smul_formalSeriesCoeff (h : (-1 : SL(2, ℤ)) ∈ Γ) (Q : BinaryQuadraticForm ℚ)
    (F : formalSeries R M d D Γ) :
    ((-1 : R) ^ d) • formalSeriesCoeff Q F = formalSeriesCoeff Q F := by
  -- `-1` is the scalar matrix `-I₂`: it fixes every form and acts on coefficients by `(-1) ^ d`
  have hs : ((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = scalar (Fin 2) (-1 : ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hGL : SpecialLinearGroup.mapGL ℚ (-1 : SL(2, ℤ)) =
      GeneralLinearGroup.scalar (Fin 2) (-1 : ℚˣ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.coe_scalar]
  have := coefficientRep_formalSeriesCoeff_of_normalizedAction_eq h (Q := Q)
    (by rw [hGL, BinaryQuadraticForm.normalizedAction_scalar]) F
  rwa [hs, coefficientRep_scalar, Int.cast_neg, Int.cast_one] at this

/-- **Odd symmetric degree at a level containing `-1`.** If `-1 ∈ Γ` and `d` is odd, every
coefficient of a formal series is killed by `2`. -/
theorem two_smul_formalSeriesCoeff_eq_zero (h : (-1 : SL(2, ℤ)) ∈ Γ) (hd : Odd d)
    (Q : BinaryQuadraticForm ℚ) (F : formalSeries R M d D Γ) :
    (2 : R) • formalSeriesCoeff Q F = 0 := by
  have hneg := neg_one_pow_smul_formalSeriesCoeff h Q F
  rw [hd.neg_one_pow] at hneg
  have h0 : ((1 : R) + -1) • formalSeriesCoeff Q F = 0 := by rw [add_neg_cancel, zero_smul]
  rwa [add_smul, one_smul, hneg, ← two_smul R] at h0

end FormalSeries

section Map

variable {R : Type*} [CommRing R] {M N P : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P] {d : ℕ} {D : ℕ+}
  {Γ : Subgroup SL(2, ℤ)}

/-- **Change of coefficient module.** A linear map `g : M → N` sends formal series with
coefficients in `Sym^d(R²) ⊗ M` to formal series with coefficients in `Sym^d(R²) ⊗ N`, by applying
`1 ⊗ g` to every coefficient. -/
noncomputable def formalSeriesMap (g : M →ₗ[R] N) :
    formalSeries R M d D Γ →ₗ[R] formalSeries R N d D Γ :=
  (LinearMap.compLeft (g.lTensor (Sym[R]^d(Fin 2 → R))) (BinaryQuadraticForm ℚ)).restrict
    fun f hf ↦ ⟨fun Q hQ ↦ by simp [hf.1 Q hQ],
      fun γ hγ Q ↦ by simp [hf.2 γ hγ Q, coefficientRep_lTensor]⟩

/-- The coefficients of the image of a formal series under a change of coefficient module are
the images of its coefficients. -/
@[simp]
theorem formalSeriesCoeff_formalSeriesMap (g : M →ₗ[R] N) (Q : BinaryQuadraticForm ℚ)
    (F : formalSeries R M d D Γ) :
    formalSeriesCoeff Q (formalSeriesMap g F) = g.lTensor _ (formalSeriesCoeff Q F) :=
  (rfl)

/-- The identity of the coefficient module induces the identity on formal series. -/
@[simp]
theorem formalSeriesMap_id :
    formalSeriesMap (d := d) (D := D) (Γ := Γ) (LinearMap.id : M →ₗ[R] M) = LinearMap.id :=
  LinearMap.ext fun F ↦ formalSeries_ext fun Q _ ↦ by simp

/-- Changes of coefficient module compose. -/
theorem formalSeriesMap_comp (g : M →ₗ[R] N) (h : N →ₗ[R] P) :
    formalSeriesMap (d := d) (D := D) (Γ := Γ) (h ∘ₗ g) =
      formalSeriesMap h ∘ₗ formalSeriesMap g :=
  LinearMap.ext fun F ↦ formalSeries_ext fun Q _ ↦ by
    simp [LinearMap.lTensor_comp]

end Map

end TauCeti.SiegelModularForm
