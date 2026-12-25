/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Commute
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Lift

/-!
# Split Hecke operators on the algebraic modular forms of a level with a character

Let `V` be a hermitian space with an adelic frame, `K` a subgroup of `G_f`, `χ` a character of
`K` and `w` a split place. If `K` contains `K_w = ι_w(GL_n(𝒪_w))`, `χ` is trivial on `K_w` and
`K` is integral at `w` and `conj w`, then the forms of level `(K, χ)` are spherical at `w`, and the
Hecke operators `T_{w,j}` (`Representation.splitHeckeOperator`) preserve them: they preserve the
`χ`-vectors of `K` (`Representation.splitHeckeOperator_apply_mem_weightSpace`) and the smooth
vectors (`Representation.splitHeckeOperator_apply_mem`). The operators at two such
places commute, and so do their Hecke polynomials
`H_w(X) = ∑_{0 ≤ i ≤ n} (-X)^i q^{i(i-1)/2} T_{w,i}` (`TauCeti.glnHeckePolynomialOperator`).

## Main definitions

* `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevelSplitHeckeOperator`: `T_{w,j}` on
  the forms of level `(K, χ)`.
* `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevelHeckePolynomialOperator`: `H_w(X)`
  on them.

## Main results

* `TauCeti.FramedHermitianSpace.splitHeckeOperator_apply_mem_algebraicModularFormsOfLevel`:
  `T_{w,j}` preserves the forms of level `(K, χ)`.
* `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevelHeckePolynomialOperator_def`: `H_w(X)`
  is the Hecke polynomial of the restricted operators `T_{w,i}`.
* `TauCeti.FramedHermitianSpace.commute_algebraicModularFormsOfLevelSplitHeckeOperator`,
  `TauCeti.FramedHermitianSpace.commute_algebraicModularFormsOfLevelHeckePolynomialOperator`: the
  operators, and the Hecke polynomials, at two split places commute.

## Attribution

Adapted from `New.DescentPair.heckePolyOnForms` in `src/New/UpperBound/Objects/AuxiliaryPair.lean`
and `New.DescentPair.heckePolyOnForms_comm` in `src/New/OneLift/TestedForms.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain NumberField Representation
open TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.FramedHermitianSpace

section Semiring

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {A W : Type*} [CommSemiring A]
  [AddCommMonoid W] [Module A W] {n : ℕ} {s : Fin n → ℤˣ} (V : FramedHermitianSpace E s)
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)
  {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {χ : K →* A}
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

variable {V ρ} in
/-- `T_{w,j}` preserves the forms of level `(K, χ)` when `K` contains `K_w`, `χ` is trivial on
`K_w` and `K` is integral at `w` and `conj w`. -/
theorem splitHeckeOperator_apply_mem_algebraicModularFormsOfLevel
    (hKw : sphericalSubgroup E (Fin n) w hw ≤ K)
    (hχw : ∀ k : K, (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ sphericalSubgroup E (Fin n) w hw →
      χ k = 1)
    (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace})
    {φ : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)}
    (hφ : φ ∈ V.algebraicModularFormsOfLevel ρ K χ) (j : ℕ) :
    (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).splitHeckeOperator w hw j φ ∈
      V.algebraicModularFormsOfLevel ρ K χ := by
  rw [algebraicModularFormsOfLevel_def, Submodule.mem_inf] at hφ ⊢
  have hsph :=
    weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le_of_apply_eq_one hw hKw hχw hφ.2
  exact ⟨splitHeckeOperator_apply_mem hw
      (fun _ _ hv ↦ (V.algebraicModularForms ρ).apply_mem_toSubmodule _ hv) j hφ.1,
    splitHeckeOperator_apply_mem_weightSpace hw hsph hK hφ.2 j⟩

/-- `T_{w,j}` on the forms of level `(K, χ)`, for `K` containing `K_w` and integral at `w` and
`conj w`, and `χ` trivial on `K_w`. -/
noncomputable def algebraicModularFormsOfLevelSplitHeckeOperator
    (hKw : sphericalSubgroup E (Fin n) w hw ≤ K)
    (hχw : ∀ k : K, (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ sphericalSubgroup E (Fin n) w hw →
      χ k = 1)
    (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace}) (j : ℕ) :
    Module.End A (V.algebraicModularFormsOfLevel ρ K χ) :=
  ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).splitHeckeOperator w hw j).restrict
    fun _ hφ ↦ splitHeckeOperator_apply_mem_algebraicModularFormsOfLevel hw hKw hχw hK hφ j

/-- The restricted operator acts as `T_{w,j}`. -/
@[simp]
theorem coe_algebraicModularFormsOfLevelSplitHeckeOperator_apply
    (hKw : sphericalSubgroup E (Fin n) w hw ≤ K)
    (hχw : ∀ k : K, (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ sphericalSubgroup E (Fin n) w hw →
      χ k = 1)
    (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace}) (j : ℕ)
    (φ : V.algebraicModularFormsOfLevel ρ K χ) :
    (V.algebraicModularFormsOfLevelSplitHeckeOperator ρ hw hKw hχw hK j φ :
        coindV V.finiteRationalEmbedding (V.coefficientRep ρ)) =
      (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).splitHeckeOperator w hw j φ :=
  LinearMap.coe_restrict_apply _ _

/-- The operators `T_{w,i}` and `T_{u,j}` on the forms of a level commute, for any two split
places `w`, `u` (equal, conjugate or neither) satisfying the hypotheses of
`algebraicModularFormsOfLevelSplitHeckeOperator`. -/
theorem commute_algebraicModularFormsOfLevelSplitHeckeOperator
    (hKw : sphericalSubgroup E (Fin n) w hw ≤ K)
    (hχw : ∀ k : K, (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ sphericalSubgroup E (Fin n) w hw →
      χ k = 1)
    (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace})
    {u : HeightOneSpectrum (𝓞 E)} (hu : u.conjPlace ≠ u)
    (hKu : sphericalSubgroup E (Fin n) u hu ≤ K)
    (hχu : ∀ k : K, (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ sphericalSubgroup E (Fin n) u hu →
      χ k = 1)
    (hK' : K ≤ integralOn E (Fin n) {u, u.conjPlace}) (i j : ℕ) :
    Commute (V.algebraicModularFormsOfLevelSplitHeckeOperator ρ hw hKw hχw hK i)
      (V.algebraicModularFormsOfLevelSplitHeckeOperator ρ hu hKu hχu hK' j) := by
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  simp only [mul_apply_eq_comp, coe_algebraicModularFormsOfLevelSplitHeckeOperator_apply]
  have hφ :=
    Submodule.mem_inf.1 ((algebraicModularFormsOfLevel_def (V := V) (ρ := ρ)).le φ.property)
  exact splitHeckeOperator_apply_splitHeckeOperator_apply_comm hw hu
    (weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le_of_apply_eq_one hw hKw hχw hφ.2)
    i j

end Semiring

section Ring

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {A W : Type*} [CommRing A]
  [AddCommGroup W] [Module A W] {n : ℕ} {s : Fin n → ℤˣ} (V : FramedHermitianSpace E s)
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)
  {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {χ : K →* A}
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

/-- The Hecke polynomial `H_w(X) = ∑_{0 ≤ i ≤ n} (-X)^i q^{i(i-1)/2} T_{w,i}` on the forms of a
level `(K, χ)`, for `K` containing `K_w` and integral at `w` and `conj w`, and `χ` trivial on
`K_w`. -/
noncomputable def algebraicModularFormsOfLevelHeckePolynomialOperator
    (hKw : sphericalSubgroup E (Fin n) w hw ≤ K)
    (hχw : ∀ k : K, (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ sphericalSubgroup E (Fin n) w hw →
      χ k = 1)
    (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace}) (q X : A) :
    Module.End A (V.algebraicModularFormsOfLevel ρ K χ) :=
  glnHeckePolynomialOperator (V := V.algebraicModularFormsOfLevel ρ K χ) q
    (fun i : Fin (n + 1) ↦ V.algebraicModularFormsOfLevelSplitHeckeOperator ρ hw hKw hχw hK i) X

/-- `H_w(X)` on the forms of a level is the Hecke polynomial of the operators `T_{w,i}` on
them. -/
theorem algebraicModularFormsOfLevelHeckePolynomialOperator_def
    (hKw : sphericalSubgroup E (Fin n) w hw ≤ K)
    (hχw : ∀ k : K, (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ sphericalSubgroup E (Fin n) w hw →
      χ k = 1)
    (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace}) (q X : A) :
    V.algebraicModularFormsOfLevelHeckePolynomialOperator ρ hw hKw hχw hK q X =
      glnHeckePolynomialOperator (V := V.algebraicModularFormsOfLevel ρ K χ) q
        (fun i : Fin (n + 1) ↦
          V.algebraicModularFormsOfLevelSplitHeckeOperator ρ hw hKw hχw hK i) X :=
  (rfl)

/-- The Hecke polynomial on forms acts as the Hecke polynomial of the operators `T_{w,i}`. -/
@[simp]
theorem coe_algebraicModularFormsOfLevelHeckePolynomialOperator_apply
    (hKw : sphericalSubgroup E (Fin n) w hw ≤ K)
    (hχw : ∀ k : K, (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ sphericalSubgroup E (Fin n) w hw →
      χ k = 1)
    (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace}) (q X : A)
    (φ : V.algebraicModularFormsOfLevel ρ K χ) :
    (V.algebraicModularFormsOfLevelHeckePolynomialOperator ρ hw hKw hχw hK q X φ :
        coindV V.finiteRationalEmbedding (V.coefficientRep ρ)) =
      glnHeckePolynomialOperator q (fun i : Fin (n + 1) ↦
        (coind V.finiteRationalEmbedding (V.coefficientRep ρ)).splitHeckeOperator w hw i) X φ := by
  simp only [algebraicModularFormsOfLevelHeckePolynomialOperator_def,
    glnHeckePolynomialOperator_apply,
    Submodule.coe_sum, Submodule.coe_smul, coe_algebraicModularFormsOfLevelSplitHeckeOperator_apply]

/-- **The Hecke polynomials at two split places commute** on the forms of a level: for split
places `w`, `u` (equal, conjugate or neither) satisfying the hypotheses of
`algebraicModularFormsOfLevelHeckePolynomialOperator`, `H_w(X) H_u(Y) = H_u(Y) H_w(X)`. -/
theorem commute_algebraicModularFormsOfLevelHeckePolynomialOperator
    (hKw : sphericalSubgroup E (Fin n) w hw ≤ K)
    (hχw : ∀ k : K, (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ sphericalSubgroup E (Fin n) w hw →
      χ k = 1)
    (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace})
    {u : HeightOneSpectrum (𝓞 E)} (hu : u.conjPlace ≠ u)
    (hKu : sphericalSubgroup E (Fin n) u hu ≤ K)
    (hχu : ∀ k : K, (k : finiteAdelicUnitaryGroup E (Fin n)) ∈ sphericalSubgroup E (Fin n) u hu →
      χ k = 1)
    (hK' : K ≤ integralOn E (Fin n) {u, u.conjPlace}) (q q' X Y : A) :
    Commute (V.algebraicModularFormsOfLevelHeckePolynomialOperator ρ hw hKw hχw hK q X)
      (V.algebraicModularFormsOfLevelHeckePolynomialOperator ρ hu hKu hχu hK' q' Y) :=
  commute_glnHeckePolynomialOperator q q' (fun i j ↦
    V.commute_algebraicModularFormsOfLevelSplitHeckeOperator ρ hw hKw hχw hK hu hKu hχu hK' i j) X Y

end Ring

end TauCeti.FramedHermitianSpace
