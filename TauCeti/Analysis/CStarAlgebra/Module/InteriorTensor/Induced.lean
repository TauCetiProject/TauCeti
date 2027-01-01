/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.Normed.Operator.Dense.Basic

/-!
# Maps induced on interior tensor products by adjointable maps of either factor

Let `E` and `E'` be right Hilbert `B`-modules and `(F, φ)` a Hilbert `A`-module with a left action
`φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F`. An adjointable map `T : E → E'` induces an adjointable map
`T ⊗ 1 : E ⊗_B F → E' ⊗_B F`, `x ⊗ y ↦ T x ⊗ y`, with adjoint `T* ⊗ 1` and `‖T ⊗ 1‖ ≤ ‖T‖`
(Raeburn–Williams, Chapter 2). The bound comes from the inequality
`⟨(T ⊗ 1) t, (T ⊗ 1) t⟩ ≤ ‖T‖² ⟨t, t⟩` on the algebraic tensor product, proved by writing
`‖T‖² - T* T = R* R` in the C⋆-algebra of adjointable maps of `E`. For `E = E'` this gives a
unital `⋆`-homomorphism `L_B(E) → L_A(E ⊗_B F)`, which makes `E ⊗_B F` an `A'`–`A`
correspondence whenever `E` is an `A'`–`B` correspondence.

In the second factor, an adjointable map `S : F → F'` of Hilbert `A`-modules that intertwines the
left actions, `S φ(b) = φ'(b) S`, induces `1 ⊗ S : E ⊗_B F → E ⊗_B F'` with adjoint `1 ⊗ S*` and
`‖1 ⊗ S‖ ≤ ‖S‖`. Here `‖S‖² - S* S` commutes with `φ(B)`, and so does its square root `R`, which
makes `⟨t, (1 ⊗ R²) t⟩ = ⟨(1 ⊗ R) t, (1 ⊗ R) t⟩` positive.

## Main declarations

* `TauCeti.InteriorTensor.rTensor`, `innerForm_rTensor_left`, `innerForm_rTensor_rTensor_le`:
  `T ⊗ 1` on the algebraic tensor product, its adjoint identity and the `‖T‖²` bound.
* `TauCeti.InteriorTensorProduct.mapOfAdjointPair`, `adjoint_mapOfAdjointPair`,
  `norm_mapOfAdjointPair_le`: a bounded adjoint pair of linear maps of algebraic tensor products
  extended to an adjointable map of interior tensor products.
* `TauCeti.InteriorTensorProduct.unitaryOfAdjointPair`: the induced unitary when the two algebraic
  maps are inverse. The factors need not be complete.
* `TauCeti.InteriorTensorProduct.rTensor φ T : AdjointableMap A (E ⊗_B F) (E' ⊗_B F)`, with
  `rTensor_ofTensor`, `rTensor_tmul`, `adjoint_rTensor`, `norm_rTensor_le`, `rTensor_comp`,
  `rTensor_one`, `rTensor_id`, `rTensor_zero`, `rTensor_add`, `rTensor_neg`, `rTensor_sub`,
  `rTensor_smul`, and `tendsto_rTensor_apply_of_eventually_norm_le` (`T ↦ T ⊗ 1` is strongly
  continuous on norm-bounded sets).
* `TauCeti.InteriorTensorProduct.rTensorUnitary`: the unitary `U ⊗ 1 : E ⊗_B F ≅ E' ⊗_B F` induced
  by a module unitary `U : E ≅ E'`, with `toAdjointableMap_rTensorUnitary`,
  `rTensorUnitary_ofTensor`, `rTensorUnitary_symm`, `rTensorUnitary_refl`, `rTensorUnitary_trans`.
* `TauCeti.InteriorTensor.lTensor`, `innerForm_lTensor_left`, `innerForm_lTensor_lTensor_le`:
  `1 ⊗ S` on the algebraic tensor product for an intertwiner `S`, its adjoint identity and the
  `‖S‖²` bound.
* `TauCeti.InteriorTensorProduct.lTensor E hS : AdjointableMap A (E ⊗_B F) (E ⊗_B F')`, with
  `lTensor_ofTensor`, `lTensor_tmul`, `adjoint_lTensor`, `norm_lTensor_le`, `lTensor_comp`,
  `lTensor_one`, `lTensor_zero`, `lTensor_add`, `lTensor_neg`, `lTensor_sub`, `lTensor_smul`.
* `TauCeti.InteriorTensorProduct.lTensorUnitary`: the unitary `1 ⊗ U : E ⊗_B F ≅ E ⊗_B F'` induced
  by a module unitary `U : F ≅ F'` intertwining the left actions, with
  `toAdjointableMap_lTensorUnitary`, `lTensorUnitary_ofTensor`,
  `lTensorUnitary_symm`, `lTensorUnitary_refl`, `lTensorUnitary_trans`.
* `TauCeti.InteriorTensorProduct.rTensorStarAlgHom`: the unital `⋆`-homomorphism
  `L_B(E) →⋆ₐ[ℂ] L_A(E ⊗_B F)`, `T ↦ T ⊗ 1`.
* `NonUnitalStarAlgHom.rTensorAction φ ψ`: the left action `b ↦ φ b ⊗ 1` of `B` on
  `F ⊗_C G`, with the intertwining relations `rTensor_comp_rTensorAction` and
  `lTensor_comp_rTensorAction`.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct UniformSpace

namespace TauCeti

namespace InteriorTensor

variable {A B E E' E'' F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NonUnitalCStarAlgebra B] [PartialOrder B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E''] [SMul Bᵐᵒᵖ E''] [CStarModule Bᵐᵒᵖ E'']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

variable (F) in
/-- The map `T ⊗ 1 : E ⊗[ℂ] F → E' ⊗[ℂ] F` induced by an adjointable map `T : E → E'`. -/
noncomputable def rTensor (T : AdjointableMap Bᵐᵒᵖ E E') : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F :=
  T.toContinuousLinearMap.toLinearMap.rTensor F

@[simp] theorem rTensor_tmul (T : AdjointableMap Bᵐᵒᵖ E E') (x : E) (y : F) :
    rTensor F T (x ⊗ₜ y) = T x ⊗ₜ y := by
  simp [rTensor]

theorem rTensor_comp (S : AdjointableMap Bᵐᵒᵖ E' E'') (T : AdjointableMap Bᵐᵒᵖ E E') :
    rTensor F (S.comp T) = rTensor F S ∘ₗ rTensor F T :=
  TensorProduct.ext' fun _ _ => by simp

@[simp] theorem rTensor_one :
    rTensor F (1 : AdjointableMap Bᵐᵒᵖ E E) = LinearMap.id :=
  TensorProduct.ext' fun _ _ => by simp

theorem rTensor_sub (S T : AdjointableMap Bᵐᵒᵖ E E') :
    rTensor F (S - T) = rTensor F S - rTensor F T :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.sub_tmul]

theorem rTensor_smul (c : ℂ) (T : AdjointableMap Bᵐᵒᵖ E E') :
    rTensor F (c • T) = c • rTensor F T :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.smul_tmul']

variable (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

/-- The adjoint identity `⟨(T ⊗ 1) t, t'⟩ = ⟨t, (T* ⊗ 1) t'⟩` on the algebraic tensor product. -/
theorem innerForm_rTensor_left (T : AdjointableMap Bᵐᵒᵖ E E') (t : E ⊗[ℂ] F)
    (t' : E' ⊗[ℂ] F) :
    innerForm φ (rTensor F T t) t' = innerForm φ t (rTensor F T.adjoint t') := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul x y =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul x' y' => simp [AdjointableMap.unop_adjoint_inner_right]

variable [StarOrderedRing A] [StarOrderedRing B] [CompleteSpace E]

/-- **The `‖T‖²` bound.** For an adjointable `T : E → E'`,
`⟨(T ⊗ 1) t, (T ⊗ 1) t⟩ ≤ ‖T‖² ⟨t, t⟩` on the algebraic tensor product. -/
theorem innerForm_rTensor_rTensor_le (T : AdjointableMap Bᵐᵒᵖ E E') (t : E ⊗[ℂ] F) :
    innerForm φ (rTensor F T t) (rTensor F T t) ≤ (‖T‖ ^ 2 : ℝ) • innerForm φ t t := by
  set Q : AdjointableMap Bᵐᵒᵖ E E := ((‖T‖ ^ 2 : ℝ) : ℂ) • 1 - T.adjoint.comp T with hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQ, sub_nonneg, Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]
    exact T.adjoint_comp_self_le_algebraMap_norm_sq
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ0
  have hRR : 0 ≤ innerForm φ t (rTensor F Q t) := by
    rw [hR, AdjointableMap.star_eq_adjoint, AdjointableMap.mul_def, rTensor_comp,
      LinearMap.comp_apply, ← innerForm_rTensor_left]
    exact innerForm_self_nonneg φ _
  rw [hQ, rTensor_sub, rTensor_smul, rTensor_one, rTensor_comp] at hRR
  rw [← Complex.coe_smul]
  simpa [map_sub, innerForm_rTensor_left, sub_nonneg] using hRR

end InteriorTensor

namespace InteriorTensor

section LTensor

variable {A B E F F' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NonUnitalCStarAlgebra B] [PartialOrder B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul A F'] [CStarModule A F']

variable (E) in
/-- The map `1 ⊗ S : E ⊗[ℂ] F → E ⊗[ℂ] F'` induced by an adjointable map `S : F → F'`. -/
noncomputable def lTensor (S : AdjointableMap A F F') : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F' :=
  S.toContinuousLinearMap.toLinearMap.lTensor E

@[simp] theorem lTensor_tmul (S : AdjointableMap A F F') (x : E) (y : F) :
    lTensor E S (x ⊗ₜ y) = x ⊗ₜ S y := by
  simp [lTensor]

theorem lTensor_comp {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℂ F''] [SMul A F'']
    [CStarModule A F''] (S : AdjointableMap A F' F'') (T : AdjointableMap A F F') :
    lTensor E (S.comp T) = lTensor E S ∘ₗ lTensor E T :=
  TensorProduct.ext' fun _ _ => by simp

@[simp] theorem lTensor_one : lTensor E (1 : AdjointableMap A F F) = LinearMap.id :=
  TensorProduct.ext' fun _ _ => by simp

theorem lTensor_sub (S T : AdjointableMap A F F') :
    lTensor E (S - T) = lTensor E S - lTensor E T :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.tmul_sub]

theorem lTensor_smul (c : ℂ) (S : AdjointableMap A F F') :
    lTensor E (c • S) = c • lTensor E S :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.tmul_smul]

variable {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F} {φ' : B →⋆ₙₐ[ℂ] AdjointableMap A F' F'}

/-- The adjoint identity `⟨(1 ⊗ S) t, t'⟩ = ⟨t, (1 ⊗ S*) t'⟩` for an intertwiner `S`. -/
theorem innerForm_lTensor_left {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (t : E ⊗[ℂ] F) (t' : E ⊗[ℂ] F') :
    innerForm φ' (lTensor E S t) t' = innerForm φ t (lTensor E S.adjoint t') := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul x y =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul x' y' =>
      simp [← AdjointableMap.adjoint_inner_right, ← AdjointableMap.comp_apply,
        AdjointableMap.adjoint_comp_eq_comp_adjoint hS]

variable [StarOrderedRing A] [StarOrderedRing B] [CompleteSpace F]

/-- **The `‖S‖²` bound.** For an adjointable `S : F → F'` intertwining the left actions,
`⟨(1 ⊗ S) t, (1 ⊗ S) t⟩ ≤ ‖S‖² ⟨t, t⟩` on the algebraic tensor product. -/
theorem innerForm_lTensor_lTensor_le {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (t : E ⊗[ℂ] F) :
    innerForm φ' (lTensor E S t) (lTensor E S t) ≤ (‖S‖ ^ 2 : ℝ) • innerForm φ t t := by
  set Q : AdjointableMap A F F := ((‖S‖ ^ 2 : ℝ) : ℂ) • 1 - S.adjoint.comp S with hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQ, sub_nonneg, Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]
    exact S.adjoint_comp_self_le_algebraMap_norm_sq
  have hQc : ∀ b, Commute Q (φ b) := fun b => by
    refine ((Commute.one_left _).smul_left _).sub_left ?_
    rw [commute_iff_eq, AdjointableMap.mul_def, AdjointableMap.mul_def]
    calc (S.adjoint.comp S).comp (φ b) = S.adjoint.comp ((φ' b).comp S) := by
          rw [AdjointableMap.comp_assoc, hS]
      _ = (φ b).comp (S.adjoint.comp S) := by
          rw [← AdjointableMap.comp_assoc, AdjointableMap.adjoint_comp_eq_comp_adjoint hS,
            AdjointableMap.comp_assoc]
  set R := CFC.sqrt Q with hR
  have hRc : ∀ b, R.comp (φ b) = (φ b).comp R := fun b => by
    -- `CFC.sqrt` is `cfcₙ NNReal.sqrt` by definition (unfolded by its equation lemma).
    rw [← AdjointableMap.mul_def, ← AdjointableMap.mul_def, hR, CFC.sqrt]
    exact ((hQc b).cfcₙ_nnreal NNReal.sqrt).eq
  have hRR : R.adjoint.comp R = Q := by
    rw [← AdjointableMap.star_eq_adjoint, (CFC.sqrt_nonneg Q).isSelfAdjoint.star_eq,
      ← AdjointableMap.mul_def, hR, CFC.sqrt_mul_sqrt_self Q hQ0]
  have h0 : 0 ≤ innerForm φ t (lTensor E Q t) := by
    rw [← hRR, lTensor_comp, LinearMap.comp_apply, ← innerForm_lTensor_left hRc]
    exact innerForm_self_nonneg φ _
  rw [hQ, lTensor_sub, lTensor_smul, lTensor_one, lTensor_comp] at h0
  rw [← Complex.coe_smul]
  simpa [map_sub, innerForm_lTensor_left hS, sub_nonneg] using h0

end LTensor

end InteriorTensor

open InteriorTensor

namespace InteriorTensorProduct

section AdjointPair

variable {A B B' E E' F F' : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B'ᵐᵒᵖ E'] [CStarModule B'ᵐᵒᵖ E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul A F'] [CStarModule A F']
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F} {ψ : B' →⋆ₙₐ[ℂ] AdjointableMap A F' F'}

/-- The bound `‖f t‖ ≤ |c| ‖t‖` on the algebraic interior tensor product, for a linear map `f`
with `⟨f t, f t⟩ ≤ c² ⟨t, t⟩`. -/
private theorem norm_pre_le {f : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F'} {c : ℝ}
    (hf : ∀ t, innerForm ψ (f t) (f t) ≤ c ^ 2 • innerForm φ t t) (t : Pre E φ) :
    ‖(Pre.ofTensor (f t.toTensor) : Pre E' ψ)‖ ≤ |c| * ‖t‖ := by
  rw [PosSemidefCStarModule.norm_eq_sqrt_norm_inner_self (A := A),
    PosSemidefCStarModule.norm_eq_sqrt_norm_inner_self (A := A) t, Pre.inner_def, Pre.inner_def,
    ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ‖innerForm ψ (f t.toTensor) (f t.toTensor)‖
      ≤ ‖c ^ 2 • innerForm φ t.toTensor t.toTensor‖ :=
        CStarAlgebra.norm_le_norm_of_le_of_nonneg (hf _) (innerForm_self_nonneg ψ _)
    _ = c ^ 2 * ‖innerForm φ t.toTensor t.toTensor‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]

/-- A linear map `f` with `⟨f t, f t⟩ ≤ c² ⟨t, t⟩` as a continuous linear map of algebraic
interior tensor products. -/
private noncomputable def preMap (f : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F')
    (hf : ∃ c : ℝ, ∀ t, innerForm ψ (f t) (f t) ≤ c ^ 2 • innerForm φ t t) :
    Pre E φ →L[ℂ] Pre E' ψ :=
  LinearMap.mkContinuousOfExistsBound
    ((Pre.linearEquivTensor E' ψ).symm.toLinearMap ∘ₗ f ∘ₗ
      (Pre.linearEquivTensor E φ).toLinearMap)
    (hf.elim fun c hc => ⟨|c|, fun t => by simpa using norm_pre_le hc t⟩)

@[simp] private theorem preMap_ofTensor (f : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F')
    (hf : ∃ c : ℝ, ∀ t, innerForm ψ (f t) (f t) ≤ c ^ 2 • innerForm φ t t) (t : E ⊗[ℂ] F) :
    preMap f hf (Pre.ofTensor t) = Pre.ofTensor (f t) := by
  simp [preMap]

private theorem inner_mapCLM_preMap_left (f : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F')
    (g : E' ⊗[ℂ] F' →ₗ[ℂ] E ⊗[ℂ] F) (hfg : ∀ t t', innerForm ψ (f t) t' = innerForm φ t (g t'))
    (hf : ∃ c : ℝ, ∀ t, innerForm ψ (f t) (f t) ≤ c ^ 2 • innerForm φ t t)
    (hg : ∃ c : ℝ, ∀ t', innerForm φ (g t') (g t') ≤ c ^ 2 • innerForm ψ t' t')
    (z : InteriorTensorProduct E φ) (w : InteriorTensorProduct E' ψ) :
    inner A (mapCLM (preMap f hf) z) w = inner A z (mapCLM (preMap g hg) w) := by
  have hc₁ := CStarModule.continuous_inner (A := A) (E := InteriorTensorProduct E' ψ)
  have hc₂ := CStarModule.continuous_inner (A := A) (E := InteriorTensorProduct E φ)
  refine induction_on z (isClosed_eq (hc₁.comp ((mapCLM _).continuous.prodMk
    continuous_const)) (hc₂.comp (continuous_id.prodMk continuous_const))) fun t => ?_
  refine induction_on w (isClosed_eq (hc₁.comp (continuous_const.prodMk continuous_id))
    (hc₂.comp (continuous_const.prodMk (mapCLM _).continuous))) fun t' => ?_
  simp [hfg]

/-- **A bounded adjoint pair on the algebraic tensor products extends.** A linear map
`f : E ⊗[ℂ] F → E' ⊗[ℂ] F'` with an adjoint `g` for `TauCeti.InteriorTensor.innerForm`, where
both are bounded in the sense `⟨f t, f t⟩ ≤ c² ⟨t, t⟩`, induces an adjointable map
`E ⊗_B F → E' ⊗_B' F'`, `ofTensor t ↦ ofTensor (f t)`, with adjoint induced by `g`
(`adjoint_mapOfAdjointPair`). -/
noncomputable def mapOfAdjointPair (f : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F')
    (g : E' ⊗[ℂ] F' →ₗ[ℂ] E ⊗[ℂ] F) (hfg : ∀ t t', innerForm ψ (f t) t' = innerForm φ t (g t'))
    (hf : ∃ c : ℝ, ∀ t, innerForm ψ (f t) (f t) ≤ c ^ 2 • innerForm φ t t)
    (hg : ∃ c : ℝ, ∀ t', innerForm φ (g t') (g t') ≤ c ^ 2 • innerForm ψ t' t') :
    AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E' ψ) where
  toContinuousLinearMap := mapCLM (preMap f hf)
  adjoint' := mapCLM (preMap g hg)
  inner_map_eq' := inner_mapCLM_preMap_left f g hfg hf hg

variable {f : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F'} {g : E' ⊗[ℂ] F' →ₗ[ℂ] E ⊗[ℂ] F}
  {hfg : ∀ t t', innerForm ψ (f t) t' = innerForm φ t (g t')}
  {hf : ∃ c : ℝ, ∀ t, innerForm ψ (f t) (f t) ≤ c ^ 2 • innerForm φ t t}
  {hg : ∃ c : ℝ, ∀ t', innerForm φ (g t') (g t') ≤ c ^ 2 • innerForm ψ t' t'}

@[simp] theorem mapOfAdjointPair_ofTensor (t : E ⊗[ℂ] F) :
    mapOfAdjointPair f g hfg hf hg (ofTensor E φ t) = ofTensor E' ψ (f t) :=
  (mapCLM_ofTensor _ t).trans (congrArg _ (congrArg Pre.toTensor (preMap_ofTensor f hf t)))

/-- The adjoint of the map induced by `f` is the map induced by its adjoint `g`. -/
@[simp] theorem adjoint_mapOfAdjointPair :
    (mapOfAdjointPair f g hfg hf hg).adjoint = mapOfAdjointPair g f
      (fun t' t => by rw [← star_innerForm, ← hfg, star_innerForm]) hg hf :=
  AdjointableMap.ext fun w => AdjointableMap.adjoint_mk_apply _ _ _ w

/-- The map induced by `f` has norm at most `c` when `⟨f t, f t⟩ ≤ c² ⟨t, t⟩`. -/
theorem norm_mapOfAdjointPair_le {c : ℝ} (hc : 0 ≤ c)
    (hfc : ∀ t, innerForm ψ (f t) (f t) ≤ c ^ 2 • innerForm φ t t) :
    ‖mapOfAdjointPair f g hfg hf hg‖ ≤ c := by
  refine AdjointableMap.opNorm_le_bound _ hc fun z => ?_
  refine induction_on z (isClosed_le (map_continuous _).norm
    (continuous_const.mul continuous_norm)) fun t => ?_
  rw [mapOfAdjointPair_ofTensor, norm_ofTensor, norm_ofTensor, ← abs_of_nonneg hc]
  exact norm_pre_le hfc (Pre.ofTensor t)

/-- Mutually inverse adjoint maps on the algebraic tensor products preserve the inner forms,
so they extend to a unitary even when none of the factors are complete. -/
noncomputable def unitaryOfAdjointPair
    (f : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F') (g : E' ⊗[ℂ] F' →ₗ[ℂ] E ⊗[ℂ] F)
    (hfg : ∀ t t', innerForm ψ (f t) t' = innerForm φ t (g t'))
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) :
    CStarModuleUnitary A (InteriorTensorProduct E φ) (InteriorTensorProduct E' ψ) :=
  CStarModuleUnitary.ofAdjointableMap
    (mapOfAdjointPair f g hfg
      ⟨1, fun t ↦ by rw [hfg, hl t, one_pow, one_smul]⟩
      ⟨1, fun t ↦ by rw [← hfg, hr t, one_pow, one_smul]⟩)
    (AdjointableMap.toContinuousLinearMap_injective <| ext fun x y ↦ by
      simp only [← ofTensor_tmul, AdjointableMap.toContinuousLinearMap_apply,
        AdjointableMap.comp_apply, adjoint_mapOfAdjointPair, mapOfAdjointPair_ofTensor, hl _,
        AdjointableMap.id_apply])
    (AdjointableMap.toContinuousLinearMap_injective <| ext fun x y ↦ by
      simp only [← ofTensor_tmul, AdjointableMap.toContinuousLinearMap_apply,
        AdjointableMap.comp_apply, adjoint_mapOfAdjointPair, mapOfAdjointPair_ofTensor, hr _,
        AdjointableMap.id_apply])

@[simp] theorem unitaryOfAdjointPair_ofTensor
    {hl : Function.LeftInverse g f} {hr : Function.RightInverse g f} (t : E ⊗[ℂ] F) :
    unitaryOfAdjointPair f g hfg hl hr (ofTensor E φ t) = ofTensor E' ψ (f t) := by
  rw [unitaryOfAdjointPair, CStarModuleUnitary.ofAdjointableMap_apply, mapOfAdjointPair_ofTensor]

@[simp] theorem unitaryOfAdjointPair_symm_ofTensor
    {hl : Function.LeftInverse g f} {hr : Function.RightInverse g f} (t : E' ⊗[ℂ] F') :
    (unitaryOfAdjointPair f g hfg hl hr).symm (ofTensor E' ψ t) = ofTensor E φ (g t) := by
  rw [CStarModuleUnitary.symm_apply_eq, unitaryOfAdjointPair_ofTensor, hr t]

end AdjointPair

section RTensor

variable {A B E E' E'' F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [CompleteSpace E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E''] [SMul Bᵐᵒᵖ E''] [CStarModule Bᵐᵒᵖ E'']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F}

variable (φ) in
/-- **The induced map** `T ⊗ 1 : E ⊗_B F → E' ⊗_B F`, `x ⊗ y ↦ T x ⊗ y`, of an adjointable map
`T : E → E'`; its adjoint is `T* ⊗ 1` (`adjoint_rTensor`). -/
noncomputable def rTensor (T : AdjointableMap Bᵐᵒᵖ E E') :
    AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ) :=
  mapOfAdjointPair (InteriorTensor.rTensor F T) (InteriorTensor.rTensor F T.adjoint)
    (innerForm_rTensor_left φ T) ⟨‖T‖, innerForm_rTensor_rTensor_le φ T⟩
    ⟨‖T.adjoint‖, innerForm_rTensor_rTensor_le φ T.adjoint⟩

@[simp] theorem rTensor_ofTensor (T : AdjointableMap Bᵐᵒᵖ E E') (t : E ⊗[ℂ] F) :
    rTensor φ T (ofTensor E φ t) = ofTensor E' φ (InteriorTensor.rTensor F T t) :=
  mapOfAdjointPair_ofTensor t

@[simp] theorem rTensor_tmul (T : AdjointableMap Bᵐᵒᵖ E E') (x : E) (y : F) :
    rTensor φ T (tmul E φ x y) = tmul E' φ (T x) y := by
  rw [← ofTensor_tmul, rTensor_ofTensor, InteriorTensor.rTensor_tmul, ofTensor_tmul]

/-- `(T ⊗ 1)* = T* ⊗ 1`. -/
@[simp] theorem adjoint_rTensor (T : AdjointableMap Bᵐᵒᵖ E E') :
    (rTensor φ T).adjoint = rTensor φ T.adjoint := by
  simp only [rTensor, adjoint_mapOfAdjointPair, AdjointableMap.adjoint_adjoint]

/-- `‖T ⊗ 1‖ ≤ ‖T‖`. -/
theorem norm_rTensor_le (T : AdjointableMap Bᵐᵒᵖ E E') : ‖rTensor φ T‖ ≤ ‖T‖ :=
  norm_mapOfAdjointPair_le (norm_nonneg T) (innerForm_rTensor_rTensor_le φ T)

/-- `(S T) ⊗ 1 = (S ⊗ 1) (T ⊗ 1)`. -/
theorem rTensor_comp [CompleteSpace E''] (S : AdjointableMap Bᵐᵒᵖ E' E'')
    (T : AdjointableMap Bᵐᵒᵖ E E') :
    rTensor φ (S.comp T) = (rTensor φ S).comp (rTensor φ T) :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- `1 ⊗ 1 = 1`. -/
@[simp] theorem rTensor_one :
    rTensor φ (1 : AdjointableMap Bᵐᵒᵖ E E) = 1 :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- `id ⊗ 1 = id`. -/
@[simp] theorem rTensor_id :
    rTensor φ (AdjointableMap.id Bᵐᵒᵖ E) = AdjointableMap.id A (InteriorTensorProduct E φ) :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- `0 ⊗ 1 = 0`. -/
@[simp] theorem rTensor_zero :
    rTensor φ (0 : AdjointableMap Bᵐᵒᵖ E E') = 0 :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- `(S + T) ⊗ 1 = S ⊗ 1 + T ⊗ 1`. -/
theorem rTensor_add (S T : AdjointableMap Bᵐᵒᵖ E E') :
    rTensor φ (S + T) = rTensor φ S + rTensor φ T :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp [add_tmul]

/-- `(-T) ⊗ 1 = -(T ⊗ 1)`. -/
@[simp] theorem rTensor_neg (T : AdjointableMap Bᵐᵒᵖ E E') :
    rTensor φ (-T) = -rTensor φ T :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp [neg_tmul]

/-- `(S - T) ⊗ 1 = S ⊗ 1 - T ⊗ 1`. -/
theorem rTensor_sub (S T : AdjointableMap Bᵐᵒᵖ E E') :
    rTensor φ (S - T) = rTensor φ S - rTensor φ T :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp [sub_tmul]

/-- `(c T) ⊗ 1 = c (T ⊗ 1)`. -/
theorem rTensor_smul (c : ℂ) (T : AdjointableMap Bᵐᵒᵖ E E') :
    rTensor φ (c • T) = c • rTensor φ T :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp [smul_tmul']

/-- `T ⊗ 1` depends continuously on `T`. -/
@[fun_prop]
theorem continuous_rTensor :
    Continuous fun T : AdjointableMap Bᵐᵒᵖ E E' ↦ rTensor φ T := by
  let L : AdjointableMap Bᵐᵒᵖ E E' →+
      AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ) :=
    AddMonoidHom.mk' (fun T ↦ rTensor φ T) rTensor_add
  exact AddMonoidHomClass.continuous_of_bound L 1 fun T ↦ by simpa [L] using norm_rTensor_le T

open Filter Topology in
/-- If a norm-bounded family of operators `f i` converges strongly to `T`, then `f i ⊗ 1` converges
strongly to `T ⊗ 1`. -/
theorem tendsto_rTensor_apply_of_eventually_norm_le {ι : Type*} {l : Filter ι}
    {f : ι → AdjointableMap Bᵐᵒᵖ E E'} {T : AdjointableMap Bᵐᵒᵖ E E'} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖f i‖ ≤ C) (hf : ∀ x, Tendsto (fun i ↦ f i x) l (𝓝 (T x)))
    (z : InteriorTensorProduct E φ) :
    Tendsto (fun i ↦ rTensor φ (f i) z) l (𝓝 (rTensor φ T z)) := by
  have h := ContinuousLinearMap.tendsto_apply_of_dense (denseRange_ofTensor E φ)
    (f := fun i ↦ (rTensor φ (f i)).toContinuousLinearMap)
    (g := (rTensor φ T).toContinuousLinearMap) (C := C)
    (by
      simpa only [AdjointableMap.norm_toContinuousLinearMap] using
        hC.mono fun i hi ↦ (norm_rTensor_le (φ := φ) _).trans hi)
    (by
      rintro _ ⟨t, rfl⟩
      simp only [AdjointableMap.toContinuousLinearMap_apply]
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simpa only [map_add] using h₁.add h₂
      | tmul x y =>
        simpa only [ofTensor_tmul, rTensor_tmul, Function.comp_def, tmulRight_apply] using
          ((tmulRight E' φ y).continuous.tendsto (T x)).comp (hf x)) z
  simpa only [AdjointableMap.toContinuousLinearMap_apply] using h

variable (E φ) in
/-- **The induced left action** `L_B(E) → L_A(E ⊗_B F)`, `T ↦ T ⊗ 1`, a unital
`⋆`-homomorphism. Composed with the left action of an `A'`–`B` correspondence `E`, it makes
`E ⊗_B F` an `A'`–`A` correspondence. -/
noncomputable def rTensorStarAlgHom :
    AdjointableMap Bᵐᵒᵖ E E →⋆ₐ[ℂ] AdjointableMap A (InteriorTensorProduct E φ)
      (InteriorTensorProduct E φ) where
  toFun := rTensor φ
  map_one' := rTensor_one
  map_mul' S T := rTensor_comp S T
  map_zero' := rTensor_zero
  map_add' := rTensor_add
  commutes' c := AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by
    simp [Algebra.algebraMap_eq_smul_one, smul_tmul']
  map_star' T := (adjoint_rTensor T).symm

@[simp] theorem rTensorStarAlgHom_apply (T : AdjointableMap Bᵐᵒᵖ E E) :
    rTensorStarAlgHom E φ T = rTensor φ T :=
  (rfl)

section

omit [CompleteSpace E] [CompleteSpace E']

variable (φ) in
/-- The unitary `U ⊗ 1 : E ⊗_B F ≅ E' ⊗_B F`, `x ⊗ y ↦ U x ⊗ y`, for a unitary of
pre-Hilbert modules `U : E ≅ E'`. -/
noncomputable def rTensorUnitary (U : CStarModuleUnitary Bᵐᵒᵖ E E') :
    CStarModuleUnitary A (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ) :=
  unitaryOfAdjointPair (InteriorTensor.rTensor F U.toAdjointableMap)
    (InteriorTensor.rTensor F U.toAdjointableMap.adjoint)
    (innerForm_rTensor_left φ U.toAdjointableMap)
    (fun t ↦ by
      rw [← LinearMap.comp_apply, ← InteriorTensor.rTensor_comp,
        U.adjoint_toAdjointableMap_comp_self, ← AdjointableMap.one_def, InteriorTensor.rTensor_one,
        LinearMap.id_apply])
    (fun t ↦ by
      rw [← LinearMap.comp_apply, ← InteriorTensor.rTensor_comp,
        U.toAdjointableMap_comp_adjoint, ← AdjointableMap.one_def, InteriorTensor.rTensor_one,
        LinearMap.id_apply])

@[simp] theorem rTensorUnitary_ofTensor (U : CStarModuleUnitary Bᵐᵒᵖ E E') (t : E ⊗[ℂ] F) :
    rTensorUnitary φ U (ofTensor E φ t) =
      ofTensor E' φ (InteriorTensor.rTensor F U.toAdjointableMap t) :=
  unitaryOfAdjointPair_ofTensor t

@[simp] theorem rTensorUnitary_tmul (U : CStarModuleUnitary Bᵐᵒᵖ E E') (x : E) (y : F) :
    rTensorUnitary φ U (tmul E φ x y) = tmul E' φ (U x) y := by
  rw [← ofTensor_tmul, rTensorUnitary_ofTensor, InteriorTensor.rTensor_tmul,
    ofTensor_tmul, CStarModuleUnitary.toAdjointableMap_apply]

@[simp] theorem rTensorUnitary_symm (U : CStarModuleUnitary Bᵐᵒᵖ E E') :
    (rTensorUnitary φ U).symm = rTensorUnitary φ U.symm :=
  CStarModuleUnitary.toAdjointableMap_injective <|
    AdjointableMap.toContinuousLinearMap_injective <| ext fun x y ↦ by
      simp [CStarModuleUnitary.symm_apply_eq]

@[simp] theorem rTensorUnitary_refl :
    rTensorUnitary φ (.refl Bᵐᵒᵖ E) = .refl A (InteriorTensorProduct E φ) :=
  CStarModuleUnitary.toAdjointableMap_injective <|
    AdjointableMap.toContinuousLinearMap_injective <| ext fun x y ↦ by simp

theorem rTensorUnitary_trans (U : CStarModuleUnitary Bᵐᵒᵖ E E')
    (V : CStarModuleUnitary Bᵐᵒᵖ E' E'') :
    rTensorUnitary φ (U.trans V) = (rTensorUnitary φ U).trans (rTensorUnitary φ V) :=
  CStarModuleUnitary.toAdjointableMap_injective <|
    AdjointableMap.toContinuousLinearMap_injective <| ext fun x y ↦ by simp

end

@[simp] theorem toAdjointableMap_rTensorUnitary (U : CStarModuleUnitary Bᵐᵒᵖ E E') :
    (rTensorUnitary φ U).toAdjointableMap = rTensor φ U.toAdjointableMap :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y ↦ by simp

end RTensor

section LTensor

variable {A B E F F' F'' : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul A F'] [CStarModule A F'] [CompleteSpace F']
  [NormedAddCommGroup F''] [NormedSpace ℂ F''] [SMul A F''] [CStarModule A F'']
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F} {φ' : B →⋆ₙₐ[ℂ] AdjointableMap A F' F'}

variable (E) in
/-- **The induced map** `1 ⊗ S : E ⊗_B F → E ⊗_B F'`, `x ⊗ y ↦ x ⊗ S y`, of an adjointable map
`S : F → F'` intertwining the left actions, `S φ(b) = φ'(b) S`; its adjoint is `1 ⊗ S*`
(`adjoint_lTensor`). -/
noncomputable def lTensor {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) :
    AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ') :=
  mapOfAdjointPair (InteriorTensor.lTensor E S) (InteriorTensor.lTensor E S.adjoint)
    (innerForm_lTensor_left hS) ⟨‖S‖, innerForm_lTensor_lTensor_le hS⟩
    ⟨‖S.adjoint‖,
      innerForm_lTensor_lTensor_le (AdjointableMap.adjoint_comp_eq_comp_adjoint hS)⟩

@[simp] theorem lTensor_ofTensor {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (t : E ⊗[ℂ] F) :
    lTensor E hS (ofTensor E φ t) = ofTensor E φ' (InteriorTensor.lTensor E S t) :=
  mapOfAdjointPair_ofTensor t

@[simp] theorem lTensor_tmul {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (x : E) (y : F) :
    lTensor E hS (tmul E φ x y) = tmul E φ' x (S y) := by
  rw [← ofTensor_tmul, lTensor_ofTensor, InteriorTensor.lTensor_tmul, ofTensor_tmul]

/-- `(1 ⊗ S)* = 1 ⊗ S*`. -/
@[simp] theorem adjoint_lTensor {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) :
    (lTensor E hS).adjoint = lTensor E (AdjointableMap.adjoint_comp_eq_comp_adjoint hS) := by
  simp only [lTensor, adjoint_mapOfAdjointPair, AdjointableMap.adjoint_adjoint]

/-- `‖1 ⊗ S‖ ≤ ‖S‖`. -/
theorem norm_lTensor_le {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) : ‖lTensor E hS‖ ≤ ‖S‖ :=
  norm_mapOfAdjointPair_le (norm_nonneg S) (innerForm_lTensor_lTensor_le hS)

/-- `1 ⊗ (S' S) = (1 ⊗ S') (1 ⊗ S)`. -/
theorem lTensor_comp [CompleteSpace F''] {φ'' : B →⋆ₙₐ[ℂ] AdjointableMap A F'' F''}
    {S' : AdjointableMap A F' F''} {S : AdjointableMap A F F'}
    (hS' : ∀ b, S'.comp (φ' b) = (φ'' b).comp S') (hS : ∀ b, S.comp (φ b) = (φ' b).comp S)
    (hS'S : ∀ b, (S'.comp S).comp (φ b) = (φ'' b).comp (S'.comp S)) :
    lTensor E hS'S = (lTensor E hS').comp (lTensor E hS) :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- `1 ⊗ 1 = 1`. -/
@[simp] theorem lTensor_one (h : ∀ b, (1 : AdjointableMap A F F).comp (φ b) = (φ b).comp 1) :
    lTensor E h = 1 :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- `1 ⊗ 0 = 0`. -/
@[simp] theorem lTensor_zero
    (h : ∀ b, (0 : AdjointableMap A F F').comp (φ b) = (φ' b).comp 0) :
    lTensor E h = 0 :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- `1 ⊗ (S + S') = 1 ⊗ S + 1 ⊗ S'`. -/
theorem lTensor_add {S S' : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (hS' : ∀ b, S'.comp (φ b) = (φ' b).comp S')
    (h : ∀ b, (S + S').comp (φ b) = (φ' b).comp (S + S')) :
    lTensor E h = lTensor E hS + lTensor E hS' :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp [tmul_add]

/-- `1 ⊗ (-S) = -(1 ⊗ S)`. -/
theorem lTensor_neg {S : AdjointableMap A F F'} (hS : ∀ b, S.comp (φ b) = (φ' b).comp S)
    (h : ∀ b, (-S).comp (φ b) = (φ' b).comp (-S)) :
    lTensor E h = -lTensor E hS :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp [tmul_neg]

/-- `1 ⊗ (S - S') = 1 ⊗ S - 1 ⊗ S'`. -/
theorem lTensor_sub {S S' : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (hS' : ∀ b, S'.comp (φ b) = (φ' b).comp S')
    (h : ∀ b, (S - S').comp (φ b) = (φ' b).comp (S - S')) :
    lTensor E h = lTensor E hS - lTensor E hS' :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp [tmul_sub]

/-- `1 ⊗ (c S) = c (1 ⊗ S)`. -/
theorem lTensor_smul (c : ℂ) {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (h : ∀ b, (c • S).comp (φ b) = (φ' b).comp (c • S)) :
    lTensor E h = c • lTensor E hS :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp [tmul_smul]

section

omit [CompleteSpace F] [CompleteSpace F']

variable (E) in
/-- The unitary `1 ⊗ U : E ⊗_B F ≅ E ⊗_B F'`, `x ⊗ y ↦ x ⊗ U y`, for a unitary of
pre-Hilbert modules `U : F ≅ F'` intertwining the left actions, `U φ(b) = φ'(b) U`. -/
noncomputable def lTensorUnitary {U : CStarModuleUnitary A F F'}
    (hU : ∀ b, U.toAdjointableMap.comp (φ b) = (φ' b).comp U.toAdjointableMap) :
    CStarModuleUnitary A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ') :=
  unitaryOfAdjointPair (InteriorTensor.lTensor E U.toAdjointableMap)
    (InteriorTensor.lTensor E U.toAdjointableMap.adjoint)
    (innerForm_lTensor_left hU)
    (fun t ↦ by
      rw [← LinearMap.comp_apply, ← InteriorTensor.lTensor_comp,
        U.adjoint_toAdjointableMap_comp_self, ← AdjointableMap.one_def, InteriorTensor.lTensor_one,
        LinearMap.id_apply])
    (fun t ↦ by
      rw [← LinearMap.comp_apply, ← InteriorTensor.lTensor_comp,
        U.toAdjointableMap_comp_adjoint, ← AdjointableMap.one_def, InteriorTensor.lTensor_one,
        LinearMap.id_apply])

@[simp] theorem lTensorUnitary_ofTensor {U : CStarModuleUnitary A F F'}
    (hU : ∀ b, U.toAdjointableMap.comp (φ b) = (φ' b).comp U.toAdjointableMap) (t : E ⊗[ℂ] F) :
    lTensorUnitary E hU (ofTensor E φ t) =
      ofTensor E φ' (InteriorTensor.lTensor E U.toAdjointableMap t) :=
  unitaryOfAdjointPair_ofTensor t

@[simp] theorem lTensorUnitary_tmul {U : CStarModuleUnitary A F F'}
    (hU : ∀ b, U.toAdjointableMap.comp (φ b) = (φ' b).comp U.toAdjointableMap) (x : E) (y : F) :
    lTensorUnitary E hU (tmul E φ x y) = tmul E φ' x (U y) := by
  rw [← ofTensor_tmul, lTensorUnitary_ofTensor, InteriorTensor.lTensor_tmul,
    ofTensor_tmul, CStarModuleUnitary.toAdjointableMap_apply]

@[simp] theorem lTensorUnitary_symm {U : CStarModuleUnitary A F F'}
    (hU : ∀ b, U.toAdjointableMap.comp (φ b) = (φ' b).comp U.toAdjointableMap) :
    (lTensorUnitary E hU).symm = lTensorUnitary E (U := U.symm) (fun b ↦ by
      simpa only [CStarModuleUnitary.adjoint_toAdjointableMap] using
        AdjointableMap.adjoint_comp_eq_comp_adjoint hU b) :=
  CStarModuleUnitary.toAdjointableMap_injective <|
    AdjointableMap.toContinuousLinearMap_injective <| ext fun x y ↦ by
      simp [CStarModuleUnitary.symm_apply_eq]

@[simp] theorem lTensorUnitary_refl :
    lTensorUnitary E (φ := φ) (φ' := φ) (U := .refl A F) (fun _ ↦ by simp) =
      .refl A (InteriorTensorProduct E φ) :=
  CStarModuleUnitary.toAdjointableMap_injective <|
    AdjointableMap.toContinuousLinearMap_injective <| ext fun x y ↦ by simp

theorem lTensorUnitary_trans {φ'' : B →⋆ₙₐ[ℂ] AdjointableMap A F'' F''}
    {U : CStarModuleUnitary A F F'} {V : CStarModuleUnitary A F' F''}
    (hU : ∀ b, U.toAdjointableMap.comp (φ b) = (φ' b).comp U.toAdjointableMap)
    (hV : ∀ b, V.toAdjointableMap.comp (φ' b) = (φ'' b).comp V.toAdjointableMap) :
    lTensorUnitary E (φ := φ) (φ' := φ'') (U := U.trans V) (fun b ↦ by
      rw [CStarModuleUnitary.toAdjointableMap_trans, AdjointableMap.comp_assoc, hU,
        ← AdjointableMap.comp_assoc, hV, AdjointableMap.comp_assoc]) =
      (lTensorUnitary E hU).trans (lTensorUnitary E hV) :=
  CStarModuleUnitary.toAdjointableMap_injective <|
    AdjointableMap.toContinuousLinearMap_injective <| ext fun x y ↦ by simp

end

@[simp] theorem toAdjointableMap_lTensorUnitary {U : CStarModuleUnitary A F F'}
    (hU : ∀ b, U.toAdjointableMap.comp (φ b) = (φ' b).comp U.toAdjointableMap) :
    (lTensorUnitary E hU).toAdjointableMap = lTensor E hU :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y ↦ by simp

end LTensor

section Action

variable {A B C F F' G G' : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalNonAssocSemiring B] [DistribMulAction ℂ B] [Star B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Cᵐᵒᵖ F'] [CStarModule Cᵐᵒᵖ F']
  [CompleteSpace F']
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [SMul A G'] [CStarModule A G']
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F F} {φ' : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F' F'}
  {ψ : C →⋆ₙₐ[ℂ] AdjointableMap A G G} {ψ' : C →⋆ₙₐ[ℂ] AdjointableMap A G' G'}

variable (φ ψ) in
/-- The left action `b ↦ φ b ⊗ 1` of `B` on `F ⊗_C G`. -/
noncomputable def _root_.NonUnitalStarAlgHom.rTensorAction :
    B →⋆ₙₐ[ℂ] AdjointableMap A (InteriorTensorProduct F ψ) (InteriorTensorProduct F ψ) :=
  (NonUnitalStarAlgHom.ofClass (rTensorStarAlgHom F ψ)).comp φ

open NonUnitalStarAlgHom (rTensorAction)

@[simp] theorem _root_.NonUnitalStarAlgHom.rTensorAction_apply (b : B) :
    rTensorAction φ ψ b = rTensor ψ (φ b) :=
  rTensorStarAlgHom_apply (φ b)

/-- If `S` intertwines the left actions of `B` on `F` and `F'`, then `S ⊗ 1` intertwines the
induced left actions on `F ⊗_C G` and `F' ⊗_C G`. -/
theorem rTensor_comp_rTensorAction {S : AdjointableMap Cᵐᵒᵖ F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (b : B) :
    (rTensor ψ S).comp (rTensorAction φ ψ b) = (rTensorAction φ' ψ b).comp (rTensor ψ S) := by
  simp only [NonUnitalStarAlgHom.rTensorAction_apply, ← rTensor_comp, hS]

/-- Operators on different factors of an interior tensor product commute whenever the operator
on the second factor intertwines the coefficient actions. -/
theorem lTensor_comp_rTensor [CompleteSpace G] [CompleteSpace G']
    (T : AdjointableMap Cᵐᵒᵖ F F') {R : AdjointableMap A G G'}
    (hR : ∀ c, R.comp (ψ c) = (ψ' c).comp R) :
    (lTensor F' hR).comp (rTensor ψ T) = (rTensor ψ' T).comp (lTensor F hR) :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun y z ↦ by simp

/-- If `R` intertwines the left actions of `C` on `G` and `G'`, then `1 ⊗ R` intertwines the
induced left actions of `B` on `F ⊗_C G` and `F ⊗_C G'`. -/
theorem lTensor_comp_rTensorAction [CompleteSpace G] [CompleteSpace G'] {R : AdjointableMap A G G'}
    (hR : ∀ c, R.comp (ψ c) = (ψ' c).comp R) (b : B) :
    (lTensor F hR).comp (rTensorAction φ ψ b) = (rTensorAction φ ψ' b).comp (lTensor F hR) :=
  by simpa only [NonUnitalStarAlgHom.rTensorAction_apply] using lTensor_comp_rTensor (φ b) hR

end Action

end InteriorTensorProduct

end TauCeti
