/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Continuous.GFinite.Algebraic
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic

/-!
# Tensor products and symmetric algebras of continuous locally finite representations

Let `ρ` be a continuous locally finite representation of `G` on a vector space `V` without a
topology (`Representation.IsContinuousGFinite`): every orbit spans a finite-dimensional space and
the matrix coefficients are continuous. Equivalently, every orbit map is a finite sum
`ρ g v = ∑ i, c i g • u i` with continuous scalar functions `c i`
(`Representation.isContinuousGFinite_iff_exists_sum`). In this form the condition passes
to tensor products, to symmetric algebras and to extensions of scalars.

## Main statements

* `Representation.IsContinuousGFinite.tprod`: the tensor product of two continuous locally finite
  representations is continuous and locally finite.
* `Representation.IsContinuousGFinite.symmetricAlgebra`: so is the induced representation on the
  symmetric algebra.
* `Representation.IsContinuousGFinite.baseChange`: so is the extension of scalars along a continuous
  homomorphism of fields.
-/

public section

open scoped TensorProduct

namespace Representation

variable {𝕜 G V W : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousMul 𝕜]
  [Monoid G] [TopologicalSpace G] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
  {ρ : Representation 𝕜 G V} {σ : Representation 𝕜 G W}

/-- The function `F : G → V` is a finite sum `F g = ∑ i, c i g • u i` with continuous scalar
functions `c i` and vectors `u i` independent of `g`. -/
private abbrev IsFiniteSum (𝕜 : Type*) [Field 𝕜] [TopologicalSpace 𝕜] {G V : Type*}
    [TopologicalSpace G] [AddCommGroup V] [Module 𝕜 V] (F : G → V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → G → 𝕜) (u : ι → V),
    (∀ i, Continuous (c i)) ∧ ∀ g, F g = ∑ i, c i g • u i

omit [ContinuousAdd 𝕜] [ContinuousMul 𝕜] [Monoid G] in
private theorem IsFiniteSum.add {F F' : G → V} (hF : IsFiniteSum 𝕜 F) (hF' : IsFiniteSum 𝕜 F') :
    IsFiniteSum 𝕜 fun g ↦ F g + F' g := by
  obtain ⟨ι, _, c, u, hc, h⟩ := hF
  obtain ⟨κ, _, d, w, hd, h'⟩ := hF'
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim c d, Sum.elim u w, by simp [hc, hd],
    fun g ↦ by simp [h, h']⟩

omit [ContinuousAdd 𝕜] [Monoid G] in
private theorem IsFiniteSum.map₂ {X : Type*} [AddCommGroup X] [Module 𝕜 X] {F : G → V} {F' : G → W}
    (hF : IsFiniteSum 𝕜 F) (hF' : IsFiniteSum 𝕜 F') (b : V →ₗ[𝕜] W →ₗ[𝕜] X) :
    IsFiniteSum 𝕜 fun g ↦ b (F g) (F' g) := by
  obtain ⟨ι, _, c, u, hc, h⟩ := hF
  obtain ⟨κ, _, d, w, hd, h'⟩ := hF'
  refine ⟨ι × κ, inferInstance, fun i g ↦ c i.1 g * d i.2 g, fun i ↦ b (u i.1) (w i.2),
    fun i ↦ (hc _).mul (hd _), fun g ↦ ?_⟩
  beta_reduce
  rw [h, h', LinearMap.map_sum₂, Fintype.sum_prod_type]
  simp only [map_sum, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

namespace IsContinuousGFinite

/-- The tensor product of continuous locally finite representations is continuous and locally
finite. -/
theorem tprod (hρ : ρ.IsContinuousGFinite) (hσ : σ.IsContinuousGFinite) :
    (ρ.tprod σ).IsContinuousGFinite := by
  refine isContinuousGFinite_iff_exists_sum.2 fun z ↦ ?_
  induction z with
  | add x y hx hy => simpa only [map_add] using IsFiniteSum.add hx hy
  | tmul v w =>
    simpa only [tprod_apply, TensorProduct.map_tmul, TensorProduct.mk_apply] using
      IsFiniteSum.map₂ (isContinuousGFinite_iff_exists_sum.1 hρ v)
        (isContinuousGFinite_iff_exists_sum.1 hσ w) (TensorProduct.mk 𝕜 V W)

/-- The representation on the symmetric algebra induced by a continuous locally finite
representation is continuous and locally finite. -/
theorem symmetricAlgebra (hρ : ρ.IsContinuousGFinite) :
    ρ.symmetricAlgebra.IsContinuousGFinite := by
  refine isContinuousGFinite_iff_exists_sum.2 fun p ↦ ?_
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨Unit, inferInstance, fun _ _ ↦ 1, fun _ ↦ algebraMap 𝕜 _ r,
      fun _ ↦ continuous_const, fun g ↦ by simp⟩
  | ι v =>
    obtain ⟨ι, _, c, u, hc, h⟩ := isContinuousGFinite_iff_exists_sum.1 hρ v
    exact ⟨ι, inferInstance, c, fun i ↦ SymmetricAlgebra.ι 𝕜 V (u i), hc, fun g ↦ by simp [h]⟩
  | mul x y hx hy =>
    simpa only [symmetricAlgebra_apply, map_mul, LinearMap.mul_apply'] using
      IsFiniteSum.map₂ hx hy (LinearMap.mul 𝕜 (SymmetricAlgebra 𝕜 V))
  | add x y hx hy => simpa only [map_add] using IsFiniteSum.add hx hy

/-- The extension of scalars of a continuous locally finite representation along a continuous
homomorphism of fields is continuous and locally finite. -/
theorem baseChange {𝕜' : Type*} [Field 𝕜'] [TopologicalSpace 𝕜'] [ContinuousAdd 𝕜']
    [ContinuousMul 𝕜'] [Algebra 𝕜 𝕜'] (h𝕜 : Continuous (algebraMap 𝕜 𝕜'))
    (hρ : ρ.IsContinuousGFinite) : (ρ.baseChange 𝕜').IsContinuousGFinite := by
  refine isContinuousGFinite_iff_exists_sum.2 fun z ↦ ?_
  induction z with
  | add x y hx hy => simpa only [map_add] using IsFiniteSum.add hx hy
  | tmul a v =>
    obtain ⟨ι, _, c, u, hc, h⟩ := isContinuousGFinite_iff_exists_sum.1 hρ v
    exact ⟨ι, inferInstance, fun i g ↦ algebraMap 𝕜 𝕜' (c i g), fun i ↦ a ⊗ₜ u i,
      fun i ↦ h𝕜.comp (hc i), fun g ↦ by simp [h, TensorProduct.tmul_sum]⟩

end IsContinuousGFinite

end Representation
