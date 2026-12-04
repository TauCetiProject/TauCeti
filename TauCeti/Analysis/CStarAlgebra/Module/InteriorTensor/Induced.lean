/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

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

* `TauCeti.InteriorTensor.mapLeft`, `innerForm_mapLeft_left`, `innerForm_mapLeft_mapLeft_le`:
  `T ⊗ 1` on the algebraic tensor product, its adjoint identity and the `‖T‖²` bound.
* `TauCeti.InteriorTensorProduct.mapOfAdjointPair`, `adjoint_mapOfAdjointPair`,
  `norm_mapOfAdjointPair_le`: a bounded adjoint pair of linear maps of algebraic tensor products
  extended to an adjointable map of interior tensor products.
* `TauCeti.InteriorTensorProduct.mapLeft φ T : AdjointableMap A (E ⊗_B F) (E' ⊗_B F)`, with
  `mapLeft_ofTensor`, `mapLeft_tmul`, `adjoint_mapLeft`, `norm_mapLeft_le`, `mapLeft_comp`,
  `mapLeft_one`.
* `TauCeti.InteriorTensor.mapRight`, `innerForm_mapRight_left`, `innerForm_mapRight_mapRight_le`:
  `1 ⊗ S` on the algebraic tensor product for an intertwiner `S`, its adjoint identity and the
  `‖S‖²` bound.
* `TauCeti.InteriorTensorProduct.mapRight E hS : AdjointableMap A (E ⊗_B F) (E ⊗_B F')`, with
  `mapRight_ofTensor`, `mapRight_tmul`, `adjoint_mapRight`, `norm_mapRight_le`, `mapRight_comp`,
  `mapRight_one`.
* `TauCeti.InteriorTensorProduct.leftActionHom`: the unital `⋆`-homomorphism
  `L_B(E) →⋆ₐ[ℂ] L_A(E ⊗_B F)`, `T ↦ T ⊗ 1`.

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
noncomputable def mapLeft (T : AdjointableMap Bᵐᵒᵖ E E') : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F :=
  T.toContinuousLinearMap.toLinearMap.rTensor F

@[simp] theorem mapLeft_tmul (T : AdjointableMap Bᵐᵒᵖ E E') (x : E) (y : F) :
    mapLeft F T (x ⊗ₜ y) = T x ⊗ₜ y := by
  simp [mapLeft]

theorem mapLeft_comp (S : AdjointableMap Bᵐᵒᵖ E' E'') (T : AdjointableMap Bᵐᵒᵖ E E') :
    mapLeft F (S.comp T) = mapLeft F S ∘ₗ mapLeft F T :=
  TensorProduct.ext' fun _ _ => by simp

@[simp] theorem mapLeft_one :
    mapLeft F (1 : AdjointableMap Bᵐᵒᵖ E E) = LinearMap.id :=
  TensorProduct.ext' fun _ _ => by simp

theorem mapLeft_sub (S T : AdjointableMap Bᵐᵒᵖ E E') :
    mapLeft F (S - T) = mapLeft F S - mapLeft F T :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.sub_tmul]

theorem mapLeft_smul (c : ℂ) (T : AdjointableMap Bᵐᵒᵖ E E') :
    mapLeft F (c • T) = c • mapLeft F T :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.smul_tmul']

variable (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

/-- The adjoint identity `⟨(T ⊗ 1) t, t'⟩ = ⟨t, (T* ⊗ 1) t'⟩` on the algebraic tensor product. -/
theorem innerForm_mapLeft_left (T : AdjointableMap Bᵐᵒᵖ E E') (t : E ⊗[ℂ] F)
    (t' : E' ⊗[ℂ] F) :
    innerForm φ (mapLeft F T t) t' = innerForm φ t (mapLeft F T.adjoint t') := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul x y =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul x' y' => simp [AdjointableMap.unop_adjoint_inner_right]

variable [StarOrderedRing A] [StarOrderedRing B] [CompleteSpace E]

/-- **The `‖T‖²` bound.** For an adjointable `T : E → E'`,
`⟨(T ⊗ 1) t, (T ⊗ 1) t⟩ ≤ ‖T‖² ⟨t, t⟩` on the algebraic tensor product. -/
theorem innerForm_mapLeft_mapLeft_le (T : AdjointableMap Bᵐᵒᵖ E E') (t : E ⊗[ℂ] F) :
    innerForm φ (mapLeft F T t) (mapLeft F T t) ≤ (‖T‖ ^ 2 : ℝ) • innerForm φ t t := by
  set Q : AdjointableMap Bᵐᵒᵖ E E := ((‖T‖ ^ 2 : ℝ) : ℂ) • 1 - T.adjoint.comp T with hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQ, sub_nonneg, Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]
    exact T.adjoint_comp_self_le_algebraMap_norm_sq
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ0
  have hRR : 0 ≤ innerForm φ t (mapLeft F Q t) := by
    rw [hR, AdjointableMap.star_eq_adjoint, AdjointableMap.mul_def, mapLeft_comp,
      LinearMap.comp_apply, ← innerForm_mapLeft_left]
    exact innerForm_self_nonneg φ _
  rw [hQ, mapLeft_sub, mapLeft_smul, mapLeft_one, mapLeft_comp] at hRR
  rw [← Complex.coe_smul]
  simpa [map_sub, innerForm_mapLeft_left, sub_nonneg] using hRR

end InteriorTensor

namespace InteriorTensor

section MapRight

variable {A B E F F' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NonUnitalCStarAlgebra B] [PartialOrder B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul A F'] [CStarModule A F']

variable (E) in
/-- The map `1 ⊗ S : E ⊗[ℂ] F → E ⊗[ℂ] F'` induced by an adjointable map `S : F → F'`. -/
noncomputable def mapRight (S : AdjointableMap A F F') : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F' :=
  S.toContinuousLinearMap.toLinearMap.lTensor E

@[simp] theorem mapRight_tmul (S : AdjointableMap A F F') (x : E) (y : F) :
    mapRight E S (x ⊗ₜ y) = x ⊗ₜ S y := by
  simp [mapRight]

theorem mapRight_comp {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℂ F''] [SMul A F'']
    [CStarModule A F''] (S : AdjointableMap A F' F'') (T : AdjointableMap A F F') :
    mapRight E (S.comp T) = mapRight E S ∘ₗ mapRight E T :=
  TensorProduct.ext' fun _ _ => by simp

@[simp] theorem mapRight_one : mapRight E (1 : AdjointableMap A F F) = LinearMap.id :=
  TensorProduct.ext' fun _ _ => by simp

theorem mapRight_sub (S T : AdjointableMap A F F') :
    mapRight E (S - T) = mapRight E S - mapRight E T :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.tmul_sub]

theorem mapRight_smul (c : ℂ) (S : AdjointableMap A F F') :
    mapRight E (c • S) = c • mapRight E S :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.tmul_smul]

variable {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F} {φ' : B →⋆ₙₐ[ℂ] AdjointableMap A F' F'}

/-- The adjoint identity `⟨(1 ⊗ S) t, t'⟩ = ⟨t, (1 ⊗ S*) t'⟩` for an intertwiner `S`. -/
theorem innerForm_mapRight_left {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (t : E ⊗[ℂ] F) (t' : E ⊗[ℂ] F') :
    innerForm φ' (mapRight E S t) t' = innerForm φ t (mapRight E S.adjoint t') := by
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
theorem innerForm_mapRight_mapRight_le {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (t : E ⊗[ℂ] F) :
    innerForm φ' (mapRight E S t) (mapRight E S t) ≤ (‖S‖ ^ 2 : ℝ) • innerForm φ t t := by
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
  have hRc : ∀ b, R.comp (φ b) = (φ b).comp R := fun b =>
    ((hQc b).cfcₙ_nnreal NNReal.sqrt).eq
  have hRR : R.adjoint.comp R = Q := by
    rw [← AdjointableMap.star_eq_adjoint, (CFC.sqrt_nonneg Q).isSelfAdjoint.star_eq,
      ← AdjointableMap.mul_def, hR, CFC.sqrt_mul_sqrt_self Q hQ0]
  have h0 : 0 ≤ innerForm φ t (mapRight E Q t) := by
    rw [← hRR, mapRight_comp, LinearMap.comp_apply, ← innerForm_mapRight_left hRc]
    exact innerForm_self_nonneg φ _
  rw [hQ, mapRight_sub, mapRight_smul, mapRight_one, mapRight_comp] at h0
  rw [← Complex.coe_smul]
  simpa [map_sub, innerForm_mapRight_left hS, sub_nonneg] using h0

end MapRight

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

end AdjointPair

section MapLeft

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
`T : E → E'`; its adjoint is `T* ⊗ 1` (`adjoint_mapLeft`). -/
noncomputable def mapLeft (T : AdjointableMap Bᵐᵒᵖ E E') :
    AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ) :=
  mapOfAdjointPair (InteriorTensor.mapLeft F T) (InteriorTensor.mapLeft F T.adjoint)
    (innerForm_mapLeft_left φ T) ⟨‖T‖, innerForm_mapLeft_mapLeft_le φ T⟩
    ⟨‖T.adjoint‖, innerForm_mapLeft_mapLeft_le φ T.adjoint⟩

@[simp] theorem mapLeft_ofTensor (T : AdjointableMap Bᵐᵒᵖ E E') (t : E ⊗[ℂ] F) :
    mapLeft φ T (ofTensor E φ t) = ofTensor E' φ (InteriorTensor.mapLeft F T t) :=
  mapOfAdjointPair_ofTensor t

@[simp] theorem mapLeft_tmul (T : AdjointableMap Bᵐᵒᵖ E E') (x : E) (y : F) :
    mapLeft φ T (tmul E φ x y) = tmul E' φ (T x) y := by
  rw [← ofTensor_tmul, mapLeft_ofTensor, InteriorTensor.mapLeft_tmul, ofTensor_tmul]

/-- `(T ⊗ 1)* = T* ⊗ 1`. -/
@[simp] theorem adjoint_mapLeft (T : AdjointableMap Bᵐᵒᵖ E E') :
    (mapLeft φ T).adjoint = mapLeft φ T.adjoint := by
  simp only [mapLeft, adjoint_mapOfAdjointPair, AdjointableMap.adjoint_adjoint]

/-- `‖T ⊗ 1‖ ≤ ‖T‖`. -/
theorem norm_mapLeft_le (T : AdjointableMap Bᵐᵒᵖ E E') : ‖mapLeft φ T‖ ≤ ‖T‖ :=
  norm_mapOfAdjointPair_le (norm_nonneg T) (innerForm_mapLeft_mapLeft_le φ T)

/-- `(S T) ⊗ 1 = (S ⊗ 1) (T ⊗ 1)`. -/
theorem mapLeft_comp [CompleteSpace E''] (S : AdjointableMap Bᵐᵒᵖ E' E'')
    (T : AdjointableMap Bᵐᵒᵖ E E') :
    mapLeft φ (S.comp T) = (mapLeft φ S).comp (mapLeft φ T) :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- `1 ⊗ 1 = 1`. -/
@[simp] theorem mapLeft_one :
    mapLeft φ (1 : AdjointableMap Bᵐᵒᵖ E E) = 1 :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

variable (E φ) in
/-- **The induced left action** `L_B(E) → L_A(E ⊗_B F)`, `T ↦ T ⊗ 1`, a unital
`⋆`-homomorphism. Composed with the left action of an `A'`–`B` correspondence `E`, it makes
`E ⊗_B F` an `A'`–`A` correspondence. -/
noncomputable def leftActionHom :
    AdjointableMap Bᵐᵒᵖ E E →⋆ₐ[ℂ] AdjointableMap A (InteriorTensorProduct E φ)
      (InteriorTensorProduct E φ) where
  toFun := mapLeft φ
  map_one' := mapLeft_one
  map_mul' S T := mapLeft_comp S T
  map_zero' := AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp
  map_add' S T := AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by
    simp [add_tmul]
  commutes' c := AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by
    simp [Algebra.algebraMap_eq_smul_one, smul_tmul']
  map_star' T := (adjoint_mapLeft T).symm

@[simp] theorem leftActionHom_apply (T : AdjointableMap Bᵐᵒᵖ E E) :
    leftActionHom E φ T = mapLeft φ T :=
  (rfl)

end MapLeft

section MapRight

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
(`adjoint_mapRight`). -/
noncomputable def mapRight {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) :
    AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ') :=
  mapOfAdjointPair (InteriorTensor.mapRight E S) (InteriorTensor.mapRight E S.adjoint)
    (innerForm_mapRight_left hS) ⟨‖S‖, innerForm_mapRight_mapRight_le hS⟩
    ⟨‖S.adjoint‖,
      innerForm_mapRight_mapRight_le (AdjointableMap.adjoint_comp_eq_comp_adjoint hS)⟩

@[simp] theorem mapRight_ofTensor {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (t : E ⊗[ℂ] F) :
    mapRight E hS (ofTensor E φ t) = ofTensor E φ' (InteriorTensor.mapRight E S t) :=
  mapOfAdjointPair_ofTensor t

@[simp] theorem mapRight_tmul {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (x : E) (y : F) :
    mapRight E hS (tmul E φ x y) = tmul E φ' x (S y) := by
  rw [← ofTensor_tmul, mapRight_ofTensor, InteriorTensor.mapRight_tmul, ofTensor_tmul]

/-- `(1 ⊗ S)* = 1 ⊗ S*`. -/
@[simp] theorem adjoint_mapRight {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) :
    (mapRight E hS).adjoint = mapRight E (AdjointableMap.adjoint_comp_eq_comp_adjoint hS) := by
  simp only [mapRight, adjoint_mapOfAdjointPair, AdjointableMap.adjoint_adjoint]

/-- `‖1 ⊗ S‖ ≤ ‖S‖`. -/
theorem norm_mapRight_le {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) : ‖mapRight E hS‖ ≤ ‖S‖ :=
  norm_mapOfAdjointPair_le (norm_nonneg S) (innerForm_mapRight_mapRight_le hS)

/-- `1 ⊗ (S' S) = (1 ⊗ S') (1 ⊗ S)`. -/
theorem mapRight_comp [CompleteSpace F''] {φ'' : B →⋆ₙₐ[ℂ] AdjointableMap A F'' F''}
    {S' : AdjointableMap A F' F''} {S : AdjointableMap A F F'}
    (hS' : ∀ b, S'.comp (φ' b) = (φ'' b).comp S') (hS : ∀ b, S.comp (φ b) = (φ' b).comp S)
    (hS'S : ∀ b, (S'.comp S).comp (φ b) = (φ'' b).comp (S'.comp S)) :
    mapRight E hS'S = (mapRight E hS').comp (mapRight E hS) :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- `1 ⊗ 1 = 1`. -/
@[simp] theorem mapRight_one (h : ∀ b, (1 : AdjointableMap A F F).comp (φ b) = (φ b).comp 1) :
    mapRight E h = 1 :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

end MapRight

end InteriorTensorProduct

end TauCeti
