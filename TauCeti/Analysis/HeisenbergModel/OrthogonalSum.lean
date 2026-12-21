/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.SelfDualLattice
public import TauCeti.Analysis.HeisenbergModel.WeilOperators
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Haar.IntegralUnique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic
import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator

/-!
# Orthogonal sums of reproducing models

An *orthogonal sum* of Heisenberg data with vacua is an isomorphism of topological groups
`φ : W₁ × W₂ ≃ W` under which the Heisenberg datum and the vacuum of `W` are the products of those
of `W₁` and `W₂`. Then `e` is a vacuum for the image of `μ₁ × μ₂`, which is the Haar measure for
which `e` is a vacuum, and the tensor product `(v ⊗ w) (φ (x₁, x₂)) = v x₁ * w x₂` is a bounded
bilinear map `M(β₁, e₁) × M(β₂, e₂) → M(β, e)`, multiplicative for norms and for `⟨·, ·⟩`,
compatible with the Heisenberg operators and with the Weil representations of product actions.
For a product action, the cocycle of a multiplier that is the product of multipliers of the two
summands is the product of their cocycles.

The product `β₁ ⊠ β₂` of two Heisenberg data (`TauCeti.HeisenbergDatum.prod`), with the product
vacuum, is their orthogonal sum along the identity.

## Main definitions

* `TauCeti.HeisenbergDatum.OrthogonalSum`: an orthogonal sum of Heisenberg data with vacua.
* `TauCeti.HeisenbergDatum.OrthogonalSum.prod`: the orthogonal sum structure of the product of two
  Heisenberg data.
* `TauCeti.HeisenbergDatum.OrthogonalSum.tmul`: the tensor product of model vectors.
* `TauCeti.HeisenbergDatum.OrthogonalSum.restriction`: the restriction of a model vector to
  the second summand.
* `TauCeti.HeisenbergDatum.OrthogonalSum.contraction`: the contraction `T ⊗ 1` of model vectors with
  a functional `T` on the first summand.

## Main results

* `TauCeti.HeisenbergDatum.OrthogonalSum.isVacuum`,
  `TauCeti.HeisenbergDatum.OrthogonalSum.measurePreserving_equiv`: the product vacuum and its
  measure.
* `TauCeti.HeisenbergDatum.OrthogonalSum.cocycle_eq_mul`: the cocycle of a product multiplier
  is the product of the cocycles of the factors.
* `TauCeti.HeisenbergDatum.OrthogonalSum.tmul_apply`,
  `TauCeti.HeisenbergDatum.OrthogonalSum.norm_tmul`,
  `TauCeti.HeisenbergDatum.OrthogonalSum.innerSL_tmul`,
  `TauCeti.HeisenbergDatum.OrthogonalSum.tmul_vacuum`,
  `TauCeti.HeisenbergDatum.OrthogonalSum.heisenbergRep_tmul`,
  `TauCeti.HeisenbergDatum.OrthogonalSum.weilRep_tmul`,
  `TauCeti.HeisenbergDatum.OrthogonalSum.exists_restriction`: the tensor product.
* `TauCeti.HeisenbergDatum.OrthogonalSum.isSelfDualLattice`: if `Λ = S.equiv (Λ₁ × Λ₂)` with
  `Λ₁`, `Λ₂` self-dual lattices, then `Λ` is self-dual.
* `TauCeti.HeisenbergDatum.OrthogonalSum.restriction_apply`,
  `TauCeti.HeisenbergDatum.OrthogonalSum.integrated_eq_tmul_restriction`,
  `TauCeti.HeisenbergDatum.OrthogonalSum.restriction_tmul`: the restriction to the second
  summand.
* `TauCeti.HeisenbergDatum.OrthogonalSum.contraction_tmul`,
  `TauCeti.HeisenbergDatum.OrthogonalSum.apply_contraction`,
  `TauCeti.HeisenbergDatum.OrthogonalSum.contraction_evalCLM_zero`: the contraction sends `v ⊗ w` to
  `T v • w`, a bounded map with `L (v ⊗ w) = T v • M w` is `M ∘ (T ⊗ 1)`, and the restriction is the
  contraction with the evaluation at `0`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), file `src/Lib/Weil/Construction/WeilOperators.lean`
(`New.Heisenberg.OrthogonalSum` with `isVacuum`, `measurePreserving_equiv`, `tmul`, `tmul_apply`,
`modelInner_tmul`, `norm_tmul`, `weilRep_tmul`, `tmul_vacElem`, `heisenbergOp_tmul`,
`exists_restriction`, `New.Heisenberg.Rep.integrated_tmul`). The Haar normalisation step
(`New.addHaar_eq_of_integral_eq_one` in `src/Lib/General/Measure/HaarNormalisation.lean`) is
`MeasureTheory.Measure.eq_addHaar_of_integral_eq` in
`TauCeti/MeasureTheory/Measure/Haar/IntegralUnique.lean`.

`TauCeti.HeisenbergDatum.OrthogonalSum.contraction` and its properties are adapted from
`New.Exchange.coherentSlice` and from the proof of
`New.Exchange.integral_thetaOnRealData_eq_zero` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0, a
descendant of grh-lean). There the superposition of coherent states is written out for the Fock
spaces of a dual pair; here it is a bounded map, for any orthogonal sum.
-/

public noncomputable section

open MeasureTheory Measure
open scoped ComplexConjugate

namespace TauCeti

namespace HeisenbergDatum

variable {W W₁ W₂ : Type*} [AddCommGroup W] [TopologicalSpace W] [AddCommGroup W₁]
  [TopologicalSpace W₁] [AddCommGroup W₂] [TopologicalSpace W₂]

/-- An *orthogonal sum* of Heisenberg data with vacua: an isomorphism of topological groups
`φ : W₁ × W₂ ≃ W` with `β (φ x) (φ y) = β₁ x.1 y.1 * β₂ x.2 y.2` and
`e (φ x) = e₁ x.1 * e₂ x.2`. -/
structure OrthogonalSum (β : HeisenbergDatum W) (β₁ : HeisenbergDatum W₁)
    (β₂ : HeisenbergDatum W₂) (e : W → ℂ) (e₁ : W₁ → ℂ) (e₂ : W₂ → ℂ) where
  /-- The isomorphism `W₁ × W₂ ≃ W`. -/
  equiv : W₁ × W₂ ≃ₜ+ W
  apply_equiv_equiv (x y : W₁ × W₂) : β (equiv x) (equiv y) = β₁ x.1 y.1 * β₂ x.2 y.2
  vacuum_equiv (x : W₁ × W₂) : e (equiv x) = e₁ x.1 * e₂ x.2

/-- The product of two Heisenberg data, with the product vacuum, is their orthogonal sum along the
identity of `W₁ × W₂`. -/
def OrthogonalSum.prod (β₁ : HeisenbergDatum W₁) (β₂ : HeisenbergDatum W₂) (e₁ : W₁ → ℂ)
    (e₂ : W₂ → ℂ) :
    (β₁.prod β₂).OrthogonalSum β₁ β₂ (fun x ↦ e₁ x.1 * e₂ x.2) e₁ e₂ where
  equiv := ContinuousAddEquiv.refl (W₁ × W₂)
  apply_equiv_equiv x y := prod_apply β₁ β₂ x y
  vacuum_equiv _ := (rfl)

@[simp]
theorem OrthogonalSum.prod_equiv (β₁ : HeisenbergDatum W₁) (β₂ : HeisenbergDatum W₂)
    (e₁ : W₁ → ℂ) (e₂ : W₂ → ℂ) :
    (OrthogonalSum.prod β₁ β₂ e₁ e₂).equiv = ContinuousAddEquiv.refl (W₁ × W₂) :=
  (rfl)

section SelfDualLattice

variable {β : HeisenbergDatum W} {β₁ : HeisenbergDatum W₁} {β₂ : HeisenbergDatum W₂}
  {e : W → ℂ} {e₁ : W₁ → ℂ} {e₂ : W₂ → ℂ} {I I₁ I₂ : Type*} [AddCommGroup I] [AddCommGroup I₁]
  [AddCommGroup I₂] {φ : I →+ W} {φ₁ : I₁ →+ W₁} {φ₂ : I₂ →+ W₂}

/-- **Orthogonal sums of self-dual lattices are self-dual.** If `ψ : I₁ × I₂ ≃ I` reads the
lattice `Λ = φ(I)` as `S.equiv (Λ₁ × Λ₂)`, and `Λ₁`, `Λ₂` are self-dual, then so is `Λ`. -/
theorem OrthogonalSum.isSelfDualLattice (S : β.OrthogonalSum β₁ β₂ e e₁ e₂)
    (hφ₁ : β₁.IsSelfDualLattice φ₁) (hφ₂ : β₂.IsSelfDualLattice φ₂) (ψ : I₁ × I₂ ≃ I)
    (hψ : ∀ p, φ (ψ p) = S.equiv (φ₁ p.1, φ₂ p.2)) : β.IsSelfDualLattice φ := by
  have hψ₀ : ψ 0 = 0 := by
    obtain ⟨q, hq⟩ := ψ.surjective 0
    have h : S.equiv (φ₁ q.1, φ₂ q.2) = S.equiv 0 := by rw [← hψ, hq, map_zero, map_zero]
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 (S.equiv.injective h)
    have hq₀ : q = 0 := Prod.ext (hφ₁.eq_zero_of_forall _ fun _ ↦ by simp [h₁])
      (hφ₂.eq_zero_of_forall _ fun _ ↦ by simp [h₂])
    rwa [hq₀] at hq
  refine ⟨fun a b ↦ ?_, fun x hx ↦ ?_, fun γ hγ ↦ ?_, fun K hK ↦ ?_⟩
  · rw [← ψ.apply_symm_apply a, ← ψ.apply_symm_apply b, hψ, hψ, S.apply_equiv_equiv,
      hφ₁.apply_eq_one, hφ₂.apply_eq_one, one_mul]
  · obtain ⟨⟨x₁, x₂⟩, rfl⟩ := S.equiv.surjective x
    obtain ⟨a, rfl⟩ := hφ₁.mem_range_of_forall x₁ fun γ ↦ by
      simpa [hψ, S.apply_equiv_equiv] using hx (ψ (γ, 0))
    obtain ⟨b, rfl⟩ := hφ₂.mem_range_of_forall x₂ fun γ ↦ by
      simpa [hψ, S.apply_equiv_equiv] using hx (ψ (0, γ))
    exact ⟨ψ (a, b), hψ _⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := ψ.surjective γ
    have ha := hφ₁.eq_zero_of_forall a fun x ↦ by
      simpa [hψ, S.apply_equiv_equiv] using hγ (S.equiv (x, 0))
    have hb := hφ₂.eq_zero_of_forall b fun x ↦ by
      simpa [hψ, S.apply_equiv_equiv] using hγ (S.equiv (0, x))
    rw [ha, hb, ← hψ₀, Prod.mk_zero_zero]
  · -- `φ⁻¹(K)` lies in the image under `ψ` of the product of the preimages of the projections.
    have hK' := hK.image S.equiv.symm.continuous
    refine (((hφ₁.finite_preimage _ (hK'.image continuous_fst)).prod
      (hφ₂.finite_preimage _ (hK'.image continuous_snd))).image ψ).subset fun γ hγ ↦ ?_
    have h := hψ (ψ.symm γ)
    rw [ψ.apply_symm_apply] at h
    exact ⟨ψ.symm γ, ⟨⟨_, ⟨_, hγ, rfl⟩, by simp [h]⟩, ⟨_, ⟨_, hγ, rfl⟩, by simp [h]⟩⟩,
      ψ.apply_symm_apply γ⟩

end SelfDualLattice

namespace Representation

variable {β : HeisenbergDatum W} {β₁ : HeisenbergDatum W₁} {β₂ : HeisenbergDatum W₂}
  {e : W → ℂ} {e₁ : W₁ → ℂ} {e₂ : W₂ → ℂ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (ϱ : β.Representation X) (S : β.OrthogonalSum β₁ β₂ e e₁ e₂)

/-- The restriction `x ↦ ϱ (φ (x, 0))` of a representation to the first summand. -/
def restrictLeft : β₁.Representation X where
  toFun x := ϱ (S.equiv (x, 0))
  apply_apply' x y v := by
    rw [ϱ.apply_apply, S.apply_equiv_equiv, β₂.apply_self, mul_one, ← map_add, Prod.mk_add_mk,
      add_zero]
  norm_apply' x v := ϱ.norm_apply _ v
  continuous_uncurry' := by fun_prop

/-- The restriction `x ↦ ϱ (φ (0, x))` of a representation to the second summand. -/
def restrictRight : β₂.Representation X where
  toFun x := ϱ (S.equiv (0, x))
  apply_apply' x y v := by
    rw [ϱ.apply_apply, S.apply_equiv_equiv, β₁.apply_self, one_mul, ← map_add, Prod.mk_add_mk,
      add_zero]
  norm_apply' x v := ϱ.norm_apply _ v
  continuous_uncurry' := by fun_prop

@[simp]
theorem restrictLeft_apply (x : W₁) (v : X) : ϱ.restrictLeft S x v = ϱ (S.equiv (x, 0)) v := (rfl)

@[simp]
theorem restrictRight_apply (x : W₂) (v : X) : ϱ.restrictRight S x v = ϱ (S.equiv (0, x)) v :=
  (rfl)

theorem restrictLeft_apply_restrictRight_apply (a : W₁) (b : W₂) (v : X) :
    ϱ.restrictLeft S a (ϱ.restrictRight S b v) = ϱ (S.equiv (a, b)) v := by
  rw [restrictLeft_apply, restrictRight_apply, ϱ.apply_apply, S.apply_equiv_equiv, ← map_add,
    Prod.mk_add_mk, add_zero, zero_add]
  simp

end Representation

namespace OrthogonalSum

variable [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  [MeasurableSpace W₁] [IsTopologicalAddGroup W₁] [BorelSpace W₁] [SecondCountableTopology W₁]
  [MeasurableSpace W₂] [IsTopologicalAddGroup W₂] [BorelSpace W₂] [SecondCountableTopology W₂]
  {β : HeisenbergDatum W} {β₁ : HeisenbergDatum W₁} {β₂ : HeisenbergDatum W₂}
  {μ : Measure W} {μ₁ : Measure W₁} {μ₂ : Measure W₂} {e : W → ℂ} {e₁ : W₁ → ℂ} {e₂ : W₂ → ℂ}
  (S : β.OrthogonalSum β₁ β₂ e e₁ e₂)

omit [IsTopologicalAddGroup W₁] [SecondCountableTopology W₁] [IsTopologicalAddGroup W₂] in
/-- The product of two vacua is a vacuum for the image of the product measure. -/
theorem isVacuum [SFinite μ₁] [SFinite μ₂] (h₁ : β₁.IsVacuum μ₁ e₁) (h₂ : β₂.IsVacuum μ₂ e₂) :
    β.IsVacuum ((μ₁.prod μ₂).map S.equiv) e := by
  have he_eq : e = (fun x : W₁ × W₂ ↦ e₁ x.1 * e₂ x.2) ∘ S.equiv.symm :=
    funext fun x ↦ by rw [Function.comp_apply, ← S.vacuum_equiv, S.equiv.apply_symm_apply]
  have h_cont₁ := h₁.continuous
  have h_cont₂ := h₂.continuous
  have h_cont : Continuous e := by rw [he_eq]; fun_prop
  refine
    { continuous := h_cont
      apply_zero := by simp [he_eq, h₁.apply_zero, h₂.apply_zero]
      apply_neg := by simp [he_eq, h₁.apply_neg, h₂.apply_neg]
      conj_apply := by simp [he_eq, h₁.conj_apply, h₂.conj_apply]
      integrable := ?_
      integral_mul_apply := S.equiv.surjective.forall₂.mpr fun y x ↦ ?_ }
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, S.vacuum_equiv] using h₁.integrable.mul_prod h₂.integrable
  · -- The twisted convolution over the product is the product of the two convolutions.
    rw [integral_map (by fun_prop) (by fun_prop), S.vacuum_equiv, S.vacuum_equiv,
      mul_mul_mul_comm, ← h₁.integral_mul_apply, ← h₂.integral_mul_apply, ← integral_prod_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [← map_sub, ← map_add, S.vacuum_equiv, S.apply_equiv_equiv, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring

section Haar

variable [LocallyCompactSpace W] [LocallyCompactSpace W₁] [LocallyCompactSpace W₂]
  [μ.IsAddHaarMeasure] [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure]

/-- A vacuum fixes the normalisation of the Haar measure, so the isomorphism of an orthogonal sum
carries `μ₁ × μ₂` to `μ`. -/
theorem measurePreserving_equiv [he : β.IsVacuum μ e] [h₁ : β₁.IsVacuum μ₁ e₁]
    [h₂ : β₂.IsVacuum μ₂ e₂] : MeasurePreserving S.equiv (μ₁.prod μ₂) μ where
  measurable := by fun_prop
  map_eq := eq_addHaar_of_integral_eq
    ((S.isVacuum h₁ h₂).integral_norm_sq_eq_one.trans he.integral_norm_sq_eq_one.symm)
    (by rw [he.integral_norm_sq_eq_one]; exact one_ne_zero)

theorem integral_eq_integral_prod [β.IsVacuum μ e] [β₁.IsVacuum μ₁ e₁] [β₂.IsVacuum μ₂ e₂]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : W → X) :
    ∫ x, f x ∂μ = ∫ x : W₁ × W₂, f (S.equiv x) ∂μ₁.prod μ₂ :=
  (S.measurePreserving_equiv.integral_comp' (f := S.equiv.toMeasurableEquiv) f).symm

/-- The cocycle of a multiplier that is a product along an orthogonal sum is the product of the
cocycles of the factors: if `g` acts on `W` as `(π₁ g, π₂ g)` on `W₁ × W₂` and
`Δ g = Δ₁ (π₁ g) * Δ₂ (π₂ g)`, then `c g h = c₁ (π₁ g) (π₁ h) * c₂ (π₂ g) (π₂ h)`. -/
theorem cocycle_eq_mul [β.IsVacuum μ e] [β₁.IsVacuum μ₁ e₁] [β₂.IsVacuum μ₂ e₂]
    {G G₁ G₂ : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [Group G₁]
    [TopologicalSpace G₁] [DistribMulAction G₁ W₁] [Group G₂] [TopologicalSpace G₂]
    [DistribMulAction G₂ W₂] (Δ : β.Multiplier μ G) (Δ₁ : β₁.Multiplier μ₁ G₁)
    (Δ₂ : β₂.Multiplier μ₂ G₂) (π₁ : G →* G₁) (π₂ : G →* G₂)
    (hΔ : ∀ g, Δ g = Δ₁ (π₁ g) * Δ₂ (π₂ g))
    (h_smul : ∀ (g : G) (x : W₁ × W₂), g • S.equiv x = S.equiv (π₁ g • x.1, π₂ g • x.2))
    (g h : G) :
    Δ.cocycle e g h = Δ₁.cocycle e₁ (π₁ g) (π₁ h) * Δ₂.cocycle e₂ (π₂ g) (π₂ h) := by
  let F₁ (a c : W₁) : ℂ :=
    e₁ (π₁ h • a) * e₁ ((π₁ g * π₁ h) • c) * β₁ a c * e₁ (a + c)
  let F₂ (b d : W₂) : ℂ :=
    e₂ (π₂ h • b) * e₂ ((π₂ g * π₂ h) • d) * β₂ b d * e₂ (b + d)
  have h_split (x y : W₁ × W₂) :
      e (h • S.equiv x) * e ((g * h) • S.equiv y) * β (S.equiv x) (S.equiv y) *
        e (S.equiv x + S.equiv y) = F₁ x.1 y.1 * F₂ x.2 y.2 := by
    simp only [F₁, F₂, h_smul, ← map_add, S.vacuum_equiv, S.apply_equiv_equiv, map_mul,
      Prod.fst_add, Prod.snd_add]
    ring
  -- Both integrals over `W` become integrals over `W₁ × W₂` of products, which split.
  have h_int : ∫ x, ∫ y, e (h • x) * e ((g * h) • y) * β x y * e (x + y) ∂μ ∂μ =
      (∫ a, ∫ c, F₁ a c ∂μ₁ ∂μ₁) * ∫ b, ∫ d, F₂ b d ∂μ₂ ∂μ₂ := by
    rw [S.integral_eq_integral_prod (μ₁ := μ₁) (μ₂ := μ₂), ← integral_prod_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [S.integral_eq_integral_prod (μ₁ := μ₁) (μ₂ := μ₂), ← integral_prod_mul]
    exact integral_congr_ae (.of_forall fun y ↦ h_split x y)
  rw [Multiplier.cocycle_def, Multiplier.cocycle_def, Multiplier.cocycle_def, h_int, hΔ g, hΔ h,
    hΔ (g * h)⁻¹, map_inv, map_inv, map_mul, map_mul]
  ring

end Haar

/-! ### The tensor product -/

section TensorProduct

open ReproducingModel HeisenbergDatum.Representation

variable [μ.IsAddHaarMeasure] [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] [he : β.IsVacuum μ e]
  [h₁ : β₁.IsVacuum μ₁ e₁] [h₂ : β₂.IsVacuum μ₂ e₂] (v v' : ReproducingModel β₁ μ₁ e₁)
  (w w' : ReproducingModel β₂ μ₂ e₂)

variable (μ) in
/-- The *tensor product* of model vectors along an orthogonal sum, the bounded bilinear map
`(v, w) ↦ ∫∫ v y₁ * w y₂ • ϱ (φ (y₁, y₂)) e dμ₂(y₂) dμ₁(y₁)`. As a function it is
`φ (x₁, x₂) ↦ v x₁ * w x₂` (`TauCeti.HeisenbergDatum.OrthogonalSum.tmul_apply`). The measure `μ`
of the target model is explicit. -/
def tmul :
    ReproducingModel β₁ μ₁ e₁ →L[ℂ] ReproducingModel β₂ μ₂ e₂ →L[ℂ] ReproducingModel β μ e :=
  ((((heisenbergRep (β := β) (μ := μ) (e := e)).restrictLeft S).integrated μ₁ e₁).flip ∘L
    (((heisenbergRep (β := β) (μ := μ) (e := e)).restrictRight S).integrated μ₂ e₂).flip
      vacuum).flip

omit [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
private theorem tmul_eq : S.tmul μ v w =
    ((heisenbergRep (β := β) (μ := μ) (e := e)).restrictLeft S).integrated μ₁ e₁ v
      (((heisenbergRep (β := β) (μ := μ) (e := e)).restrictRight S).integrated μ₂ e₂ w vacuum) :=
  (rfl)

omit [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
/-- The tensor product is the product of functions: `(v ⊗ w) (φ (x₁, x₂)) = v x₁ * w x₂`. -/
theorem tmul_apply (x : W) : S.tmul μ v w x = v (S.equiv.symm x).1 * w (S.equiv.symm x).2 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := S.equiv.surjective x
  rw [S.equiv.symm_apply_apply]
  set ϱ := heisenbergRep (β := β) (μ := μ) (e := e)
  -- A translate of the vacuum by `φ (y₁, y₂)` is the product of the two reproducing kernels.
  have h_kernel (y₁ : W₁) (y₂ : W₂) :
      ϱ.restrictLeft S y₁ (ϱ.restrictRight S y₂ vacuum) (S.equiv (a, b)) =
        β₁ y₁ a * e₁ (a - y₁) * (β₂ y₂ b * e₂ (b - y₂)) := by
    rw [restrictLeft_apply_restrictRight_apply, heisenbergRep_apply, vacuum_apply, ← map_sub,
      S.apply_equiv_equiv, S.vacuum_equiv]
    simp only [Prod.mk_sub_mk]
    ring
  have h_inner (y₂ : W₂) :
      (ϱ.restrictLeft S).integrated μ₁ e₁ v (ϱ.restrictRight S y₂ vacuum) (S.equiv (a, b)) =
        v a * (β₂ y₂ b * e₂ (b - y₂)) := by
    rw [← evalCLM_apply, map_integrated, ← v.integral_mul_kernel a, ← integral_mul_const]
    simp_rw [evalCLM_apply, h_kernel, smul_eq_mul, mul_assoc]
  calc S.tmul μ v w (S.equiv (a, b))
    _ = ∫ y₂, w y₂ * (ϱ.restrictLeft S).integrated μ₁ e₁ v
          (ϱ.restrictRight S y₂ vacuum) (S.equiv (a, b)) ∂μ₂ := by
      rw [tmul_eq, ← evalCLM_apply,
        ← ContinuousLinearMap.comp_apply (evalCLM _) ((ϱ.restrictLeft S).integrated μ₁ e₁ v),
        map_integrated]
      simp only [evalCLM_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, restrictRight_apply]
      rfl
    _ = v a * ∫ y₂, w y₂ * (β₂ y₂ b * e₂ (b - y₂)) ∂μ₂ := by
      simp_rw [h_inner, ← integral_const_mul, mul_left_comm (v a)]
    _ = v a * w b := by rw [w.integral_mul_kernel b]

omit [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
/-- The tensor product of the two vacuum vectors is the vacuum vector. -/
@[simp]
theorem tmul_vacuum :
    S.tmul μ (vacuum : ReproducingModel β₁ μ₁ e₁) (vacuum : ReproducingModel β₂ μ₂ e₂) =
      (vacuum : ReproducingModel β μ e) := by
  ext x
  obtain ⟨y, rfl⟩ := S.equiv.surjective x
  simp [tmul_apply, S.vacuum_equiv]

/-- The Heisenberg operators act factorwise on tensor products:
`ϱ x (v ⊗ w) = ϱ (φ⁻¹ x).1 v ⊗ ϱ (φ⁻¹ x).2 w`. -/
theorem heisenbergRep_tmul (x : W) :
    heisenbergRep x (S.tmul μ v w) =
      S.tmul μ (heisenbergRep (S.equiv.symm x).1 v) (heisenbergRep (S.equiv.symm x).2 w) := by
  ext z
  obtain ⟨⟨a, b⟩, rfl⟩ := S.equiv.surjective x
  obtain ⟨⟨c, d⟩, rfl⟩ := S.equiv.surjective z
  simp only [heisenbergRep_apply, tmul_apply, ← map_sub, S.equiv.symm_apply_apply,
    S.apply_equiv_equiv, Prod.mk_sub_mk]
  ring

/-- A translate of the vacuum vector is the tensor product of translates of the two vacua. -/
theorem heisenbergRep_equiv_vacuum (a : W₁) (b : W₂) :
    heisenbergRep (S.equiv (a, b)) (vacuum : ReproducingModel β μ e) =
      S.tmul μ (heisenbergRep a (vacuum : ReproducingModel β₁ μ₁ e₁))
        (heisenbergRep b (vacuum : ReproducingModel β₂ μ₂ e₂)) := by
  rw [← S.tmul_vacuum (μ := μ) (μ₁ := μ₁) (μ₂ := μ₂), heisenbergRep_tmul, S.equiv.symm_apply_apply]

/-- *Restriction to the second summand*: `r u b = u (φ (0, b))` is a bounded map from the model of
`e` to the model of `e₂`, and `∫ v y • ϱ (φ (y, 0)) u dμ₁(y) = v ⊗ r u`. -/
theorem exists_restriction :
    ∃ r : ReproducingModel β μ e →L[ℂ] ReproducingModel β₂ μ₂ e₂,
      (∀ u b, r u b = u (S.equiv (0, b))) ∧
      ∀ v u, ((heisenbergRep (β := β) (μ := μ) (e := e)).restrictLeft S).integrated μ₁ e₁ v u =
        S.tmul μ v (r u) := by
  -- Translates of the vacuum are tensor products, so their restrictions `K y` are bounded, and
  -- superposition gives `r`. On tensor products the formula is `integrated_eq_smul`.
  let K (y : W) : ReproducingModel β₂ μ₂ e₂ :=
    (heisenbergRep (S.equiv.symm y).1 (vacuum : ReproducingModel β₁ μ₁ e₁)) 0 •
      heisenbergRep (S.equiv.symm y).2 vacuum
  have hK_bound (y : W) : ‖K y‖ ≤
      ‖(vacuum : ReproducingModel β₁ μ₁ e₁)‖ * ‖(vacuum : ReproducingModel β₂ μ₂ e₂)‖ := by
    simp only [K, norm_smul, Representation.norm_apply]
    exact mul_le_mul_of_nonneg_right
      ((norm_apply_le _ 0).trans (Representation.norm_apply _ _ _).le) (norm_nonneg _)
  have h_cont : Continuous e₁ := h₁.continuous
  have hK_cont : Continuous K := by
    simp only [K, heisenbergRep_apply, vacuum_apply]
    fun_prop
  obtain ⟨r, hr⟩ := exists_lift (β := β) (μ := μ) (e := e) (Y := ℂ) hK_cont hK_bound
  have h_apply (u : ReproducingModel β μ e) (b : W₂) : r u b = u (S.equiv (0, b)) := by
    have h := hr (evalCLM b) (evalCLM (S.equiv (0, b))) (S.equiv.surjective.forall.mpr
      fun ⟨a, c⟩ ↦ by
        simp only [K, S.heisenbergRep_equiv_vacuum (μ₁ := μ₁) (μ₂ := μ₂), evalCLM_apply,
          ReproducingModel.smul_apply, tmul_apply, S.equiv.symm_apply_apply]) u
    simpa using h
  refine ⟨r, h_apply, fun v u ↦ ?_⟩
  -- Both sides are bounded and linear in `u`; compare them on translates of the vacuum.
  suffices h_eq : ((heisenbergRep (β := β) (μ := μ) (e := e)).restrictLeft S).integrated μ₁ e₁ v =
      S.tmul μ v ∘L r by rw [h_eq, ContinuousLinearMap.comp_apply]
  refine hom_ext (S.equiv.surjective.forall.mpr ?_)
  rintro ⟨a, b⟩
  set f₁ : ReproducingModel β₁ μ₁ e₁ := heisenbergRep a vacuum
  set f₂ : ReproducingModel β₂ μ₂ e₂ := heisenbergRep b vacuum
  have h_restrict : r (S.tmul μ f₁ f₂) = f₁ 0 • f₂ := by
    ext c
    rw [h_apply, tmul_apply, S.equiv.symm_apply_apply, ReproducingModel.smul_apply]
  have h_intertwine (y : W₁) (f : ReproducingModel β₁ μ₁ e₁) :
      (S.tmul μ).flip f₂ (heisenbergRep y f) =
        (heisenbergRep (β := β) (μ := μ) (e := e)).restrictLeft S y ((S.tmul μ).flip f₂ f) := by
    simpa using (S.heisenbergRep_tmul f f₂ (S.equiv (y, 0))).symm
  rw [S.heisenbergRep_equiv_vacuum (μ₁ := μ₁) (μ₂ := μ₂), ContinuousLinearMap.comp_apply,
    h_restrict, map_smul]
  have h := map_integrated_of_intertwines (heisenbergRep (β := β₁) (μ := μ₁) (e := e₁))
    ((S.tmul μ).flip f₂) v f₁ h_intertwine
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply, integrated_eq_smul,
    map_smul, _root_.smul_apply] at h
  exact h.symm

/-- The *restriction* of a model vector to the second summand of an orthogonal sum: the
bounded map `r` with `r u b = u (φ (0, b))`, whose existence is
`TauCeti.HeisenbergDatum.OrthogonalSum.exists_restriction`. -/
def restriction : ReproducingModel β μ e →L[ℂ] ReproducingModel β₂ μ₂ e₂ :=
  (S.exists_restriction (μ := μ) (μ₁ := μ₁) (μ₂ := μ₂)).choose

/-- The restriction of a model vector to the second summand is evaluation along the second
summand: `(r u) b = u (φ (0, b))`. -/
@[simp]
theorem restriction_apply (u : ReproducingModel β μ e) (b : W₂) :
    S.restriction (μ₁ := μ₁) (μ₂ := μ₂) u b = u (S.equiv (0, b)) :=
  S.exists_restriction.choose_spec.1 u b

/-- The integrated action of the first summand on a model vector is the tensor product of
the integrated vector with the restriction of the vector to the second summand:
`∫ v y • ϱ (φ (y, 0)) u dμ₁(y) = v ⊗ r u`. -/
theorem integrated_eq_tmul_restriction (u : ReproducingModel β μ e) :
    ((heisenbergRep (β := β) (μ := μ) (e := e)).restrictLeft S).integrated μ₁ e₁ v u =
      S.tmul μ v (S.restriction (μ₁ := μ₁) (μ₂ := μ₂) u) :=
  S.exists_restriction.choose_spec.2 v u

/-- The restriction of a tensor product to the second summand is the second factor scaled by
the value of the first factor at `0`: `r (v ⊗ w) = v 0 • w`. -/
@[simp]
theorem restriction_tmul : S.restriction (μ₁ := μ₁) (μ₂ := μ₂) (S.tmul μ v w) = v 0 • w := by
  ext b
  rw [restriction_apply, tmul_apply, S.equiv.symm_apply_apply,
    ReproducingModel.smul_apply]

variable [LocallyCompactSpace W] [LocallyCompactSpace W₁] [LocallyCompactSpace W₂]

/-- The norm of a tensor product is the product of the norms. -/
theorem norm_tmul : ‖S.tmul μ v w‖ = ‖v‖ * ‖w‖ := by
  rw [norm_eq_integral_norm, S.integral_eq_integral_prod (μ₁ := μ₁) (μ₂ := μ₂),
    norm_eq_integral_norm, norm_eq_integral_norm, ← integral_prod_mul]
  simp [tmul_apply]

/-- The tensor product is multiplicative for `⟨·, ·⟩`. -/
theorem innerSL_tmul :
    innerSL (S.tmul μ v w) (S.tmul μ v' w') = innerSL v v' * innerSL w w' := by
  rw [innerSL_apply, S.integral_eq_integral_prod (μ₁ := μ₁) (μ₂ := μ₂), innerSL_apply,
    innerSL_apply, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [tmul_apply, S.equiv.symm_apply_apply, map_mul]
  ring

/-- The Weil representation of an action that is a product along the orthogonal sum is the tensor
product of the Weil representations of the factors: if `g` acts as `(g₁, g₂)` and
`Δ g = Δ₁ g₁ * Δ₂ g₂`, then `ω(g) (v ⊗ w) = ω(g₁) v ⊗ ω(g₂) w`. -/
theorem weilRep_tmul {G G₁ G₂ : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W]
    [ContinuousSMul G W] [Group G₁] [TopologicalSpace G₁] [DistribMulAction G₁ W₁]
    [ContinuousSMul G₁ W₁] [Group G₂] [TopologicalSpace G₂] [DistribMulAction G₂ W₂]
    [ContinuousSMul G₂ W₂] (Δ : β.Multiplier μ G) (Δ₁ : β₁.Multiplier μ₁ G₁)
    (Δ₂ : β₂.Multiplier μ₂ G₂) (hc : ∀ g h, Δ.cocycle e g h = 1)
    (hc₁ : ∀ g h, Δ₁.cocycle e₁ g h = 1) (hc₂ : ∀ g h, Δ₂.cocycle e₂ g h = 1) {g : G} {g₁ : G₁}
    {g₂ : G₂} (hΔ : Δ g = Δ₁ g₁ * Δ₂ g₂)
    (h_smul : ∀ x : W₁ × W₂, g • S.equiv x = S.equiv (g₁ • x.1, g₂ • x.2)) :
    weilRep e Δ hc g (S.tmul μ v w) =
      S.tmul μ (weilRep e₁ Δ₁ hc₁ g₁ v) (weilRep e₂ Δ₂ hc₂ g₂ w) := by
  ext x
  obtain ⟨⟨a, b⟩, rfl⟩ := S.equiv.surjective x
  let F₁ (y : W₁) : ℂ := v y * (β₁ (g₁ • y) a * e₁ (a - g₁ • y))
  let F₂ (y : W₂) : ℂ := w y * (β₂ (g₂ • y) b * e₂ (b - g₂ • y))
  have h_split (y : W₁ × W₂) :
      S.tmul μ v w (S.equiv y) * (β (g • S.equiv y) (S.equiv (a, b)) *
        e (S.equiv (a, b) - g • S.equiv y)) = F₁ y.1 * F₂ y.2 := by
    simp only [F₁, F₂, h_smul, ← map_sub, S.apply_equiv_equiv, S.vacuum_equiv, tmul_apply,
      S.equiv.symm_apply_apply, Prod.mk_sub_mk]
    ring
  calc weilRep e Δ hc g (S.tmul μ v w) (S.equiv (a, b))
    _ = Δ g * ∫ y : W₁ × W₂, F₁ y.1 * F₂ y.2 ∂μ₁.prod μ₂ := by
      rw [weilRep_apply, S.integral_eq_integral_prod (μ₁ := μ₁) (μ₂ := μ₂)]
      simp_rw [h_split]
    _ = (Δ₁ g₁ * ∫ y, F₁ y ∂μ₁) * (Δ₂ g₂ * ∫ y, F₂ y ∂μ₂) := by
      rw [integral_prod_mul, hΔ, mul_mul_mul_comm]
    _ = S.tmul μ (weilRep e₁ Δ₁ hc₁ g₁ v) (weilRep e₂ Δ₂ hc₂ g₂ w) (S.equiv (a, b)) := by
      rw [tmul_apply, S.equiv.symm_apply_apply, weilRep_apply, weilRep_apply]

/-! ### Contraction with a functional on the first summand -/

section Contraction

variable (T : ReproducingModel β₁ μ₁ e₁ →L[ℂ] ℂ)

omit [LocallyCompactSpace W] [LocallyCompactSpace W₁] [LocallyCompactSpace W₂]
  [μ.IsAddHaarMeasure] in
/-- The superposition of the vectors `T(ϱ y₁ e₁) • ϱ y₂ e₂`, `y = φ (y₁, y₂)`, is a bounded map on
the model of `e`. -/
private theorem exists_contraction :
    ∃ C : ReproducingModel β μ e →L[ℂ] ReproducingModel β₂ μ₂ e₂, ∀ u, C u =
      ∫ y, u y • T (heisenbergRep (S.equiv.symm y).1 vacuum) •
        heisenbergRep (S.equiv.symm y).2 vacuum ∂μ := by
  let K (y : W) : ReproducingModel β₂ μ₂ e₂ :=
    T (heisenbergRep (S.equiv.symm y).1 vacuum) • heisenbergRep (S.equiv.symm y).2 vacuum
  have hK_bound (y : W) : ‖K y‖ ≤
      ‖T‖ * ‖(vacuum : ReproducingModel β₁ μ₁ e₁)‖ * ‖(vacuum : ReproducingModel β₂ μ₂ e₂)‖ := by
    simp only [K, norm_smul, Representation.norm_apply]
    gcongr
    simpa only [Representation.norm_apply] using
      T.le_opNorm (heisenbergRep (S.equiv.symm y).1 vacuum)
  have hK_cont : Continuous K := by fun_prop
  have h_int (u : ReproducingModel β μ e) :
      Integrable (fun y ↦ (evalCLM y).smulRight (K y) u) μ :=
    (u.integrable.smul_bdd _ hK_cont.aestronglyMeasurable (.of_forall hK_bound)).congr
      (.of_forall fun y ↦ by simp)
  obtain ⟨C, hC⟩ := ContinuousLinearMap.exists_apply_eq_integral h_int
  exact ⟨C, fun u ↦ by simp [hC, K]⟩

/-- The *contraction* `T ⊗ 1` of model vectors with a functional `T` on the first summand of an
orthogonal sum: the bounded map with `(T ⊗ 1) (v ⊗ w) = T v • w`
(`TauCeti.HeisenbergDatum.OrthogonalSum.contraction_tmul`). -/
def contraction : ReproducingModel β μ e →L[ℂ] ReproducingModel β₂ μ₂ e₂ :=
  (S.exists_contraction (μ := μ) (μ₂ := μ₂) T).choose

omit [LocallyCompactSpace W] [LocallyCompactSpace W₁] [LocallyCompactSpace W₂]
  [μ.IsAddHaarMeasure] in
/-- The contraction is the superposition
`(T ⊗ 1) u = ∫ u (φ (y₁, y₂)) • T (ϱ y₁ e₁) • ϱ y₂ e₂ dμ`. -/
theorem contraction_eq_integral (u : ReproducingModel β μ e) :
    S.contraction (μ₂ := μ₂) T u = ∫ y, u y • T (heisenbergRep (S.equiv.symm y).1 vacuum) •
      heisenbergRep (S.equiv.symm y).2 vacuum ∂μ :=
  (S.exists_contraction (μ := μ) (μ₂ := μ₂) T).choose_spec u

/-- The contraction of a tensor product is the second factor scaled by the value of the functional
at the first: `(T ⊗ 1) (v ⊗ w) = T v • w`. -/
@[simp]
theorem contraction_tmul : S.contraction (μ₂ := μ₂) T (S.tmul μ v w) = T v • w := by
  rw [contraction_eq_integral, S.integral_eq_integral_prod (μ₁ := μ₁) (μ₂ := μ₂)]
  calc ∫ x : W₁ × W₂, S.tmul μ v w (S.equiv x) •
        T (heisenbergRep (S.equiv.symm (S.equiv x)).1 vacuum) •
          heisenbergRep (S.equiv.symm (S.equiv x)).2 vacuum ∂μ₁.prod μ₂
      = ∫ x : W₁ × W₂, (v x.1 • T (heisenbergRep x.1 vacuum)) •
          w x.2 • heisenbergRep x.2 vacuum ∂μ₁.prod μ₂ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [tmul_apply, S.equiv.symm_apply_apply, smul_smul, smul_eq_mul]
        ring_nf
    _ = T v • w := by
        rw [integral_prod_smul (fun a ↦ v a • T (heisenbergRep a vacuum))
          (fun b ↦ w b • heisenbergRep b vacuum), ← map_eq_integral v T]
        simpa using congrArg (T v • ·) (map_eq_integral w (.id ℂ _)).symm

/-- A bounded map `L` on the model of `e` with `L (v ⊗ w) = T v • M w` is the composition of `M`
with the contraction `T ⊗ 1`. -/
theorem apply_contraction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {L : ReproducingModel β μ e →L[ℂ] X} {M : ReproducingModel β₂ μ₂ e₂ →L[ℂ] X}
    (h : ∀ v w, L (S.tmul μ v w) = T v • M w) (u : ReproducingModel β μ e) :
    M (S.contraction T u) = L u := by
  have h_eq : M ∘L S.contraction T = L := hom_ext <| S.equiv.surjective.forall.mpr fun ⟨a, b⟩ ↦ by
    rw [S.heisenbergRep_equiv_vacuum (μ₁ := μ₁) (μ₂ := μ₂), ContinuousLinearMap.comp_apply,
      contraction_tmul, map_smul, h]
  rw [← h_eq, ContinuousLinearMap.comp_apply]

/-- The contraction with the evaluation at `0` is the restriction to the second summand. -/
theorem contraction_evalCLM_zero :
    S.contraction (evalCLM 0 : ReproducingModel β₁ μ₁ e₁ →L[ℂ] ℂ) =
      S.restriction (μ := μ) (μ₁ := μ₁) (μ₂ := μ₂) :=
  ContinuousLinearMap.ext fun u ↦ by
    simpa using S.apply_contraction (evalCLM 0) (L := S.restriction (μ₁ := μ₁) (μ₂ := μ₂))
      (M := .id ℂ _) (by simp) u

end Contraction

end TensorProduct

end OrthogonalSum

end HeisenbergDatum

end TauCeti
