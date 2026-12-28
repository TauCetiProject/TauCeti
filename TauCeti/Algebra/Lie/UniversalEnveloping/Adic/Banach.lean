/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Adic.BaseChange
public import TauCeti.Analysis.LocallyConvex.LatticeGauge.Basic
public import TauCeti.Analysis.Normed.Module.Bases.Orthonormal

import TauCeti.LinearAlgebra.FreeModule.LinearOrder
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Coordinates
import TauCeti.Topology.Algebra.Valued.NormedValued

/-!
# The Banach algebra `Û(L)_K`

Let `K` be a complete nonarchimedean field with ring of integers `R`, let `ϖ ∈ R` with
`0 < ‖ϖ‖ < 1`, and let `L` be an `R`-Lie algebra that is free as an `R`-module. Write
`Û(L) = (Ideal.span {ϖ}).envelopingAdicCompletion L` for its `ϖ`-adically completed enveloping
algebra and `Û(L)_K = K ⊗[R] Û(L)`. For a complete discrete valuation ring `R` with uniformiser
`ϖ` this is the `K`-Banach algebra `Û(L)_K` of Ardakov and Wadsley, whose unit ball is `Û(L)`.

The norm on `Û(L)_K` is the scalar lattice gauge of the image of `Û(L)`,
`TauCeti.envelopingAdicBaseChangeRingNorm`. It is the supremum norm of the PBW coefficients
(`Module.Basis.latticeGauge_envelopingAdicBaseChange`), and it is submultiplicative because
`Û(L)` is closed under multiplication. This file packages `Û(L)_K` as a complete ultrametric
normed `K`-algebra:

* `TauCeti.envelopingAdicBaseChangeNormedRing` and `TauCeti.envelopingAdicBaseChangeNormedAlgebra`
  are the normed ring and normed `K`-algebra structures. They are not instances, since the norm
  depends on the hypotheses identifying `R` with the integers of `K`.
* `TauCeti.completeSpace_envelopingAdicBaseChangeNormedRing`,
  `TauCeti.isUltrametricDist_envelopingAdicBaseChangeNormedRing` and
  `TauCeti.normOneClass_envelopingAdicBaseChangeNormedRing`: the norm is complete, ultrametric
  and takes the value one at one.
* `TauCeti.envelopingAdicBaseChangeNormedRing_norm_le_one_iff`: the closed unit ball is `Û(L)`.
  `TauCeti.absorbent_range_one_tmul_envelopingAdicCompletion`: the image of `Û(L)` is absorbent.
* `Module.Basis.isOrthonormalBasis_envelopingAdicBaseChange`: for every ordered basis of `L`, the
  ordered PBW monomials `u^α` form an orthonormal basis of `Û(L)_K`, so every element is the
  unconditional sum `∑ α, c α • u^α` of its PBW series, with norm `sup_α ‖c α‖`. Its coefficients
  are the PBW coefficients `Module.Basis.envelopingAdicBaseChangeCoeff`
  (`Module.Basis.repr_isOrthonormalBasis_envelopingAdicBaseChange_apply`).
* `TauCeti.denseRange_lTensor_envelopingAdicToCompletionₐ`: `K ⊗[R] U(L)` is dense in
  `Û(L)_K`. When `K` is flat over `R`, it also embeds there, by
  `Ideal.lTensor_envelopingAdicToCompletionₐ_injective`.

## References

* K. Ardakov and S. J. Wadsley, *On irreducible representations of compact p-adic analytic
  groups*, Annals of Mathematics 178 (2013), §3.7 and §10.4 (the display defining `Û(h)_K`).
* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Annals of Mathematics
  200 (2024), §4.
-/

public section

open Filter TensorProduct ZeroAtInftyContinuousMap
open scoped Topology ZeroAtInfty Pointwise

noncomputable section

namespace TauCeti

universe v

variable {R : Type*} [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L] [Module.Free R L]
  {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra R K]
  (hR : (NormedField.valuation (K := K)).Integers R) {ϖ : R} (hϖ : ϖ ≠ 0)
  (hϖ₁ : ‖algebraMap R K ϖ‖ < 1)

local notation "Û" => Ideal.envelopingAdicCompletion (Ideal.span (singleton ϖ)) L

/-- The image of `Û(L)` in `Û(L)_K`, the unit ball of its norm. -/
local notation "Û°" => Set.range fun x : Û => (1 : K) ⊗ₜ[R] x

/-! ### The unit ball -/

omit [Module.Free R L] [CompleteSpace K] in
include hR in
private theorem balanced_unitBall : Balanced K Û° := by
  rintro a ha _ ⟨_, ⟨x, rfl⟩, rfl⟩
  obtain ⟨r, rfl⟩ := hR.exists_algebraMap_eq_of_norm_le_one ha
  exact ⟨r • x, by dsimp only; rw [tmul_smul, algebraMap_smul]⟩

omit [Module.Free R L] [IsUltrametricDist K] [CompleteSpace K] in
private theorem add_unitBall_subset : Û° + Û° ⊆ Û° := by
  rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  exact ⟨x + y, tmul_add _ _ _⟩

omit [Module.Free R L] [IsUltrametricDist K] [CompleteSpace K] in
private theorem mul_unitBall_subset : Û° * Û° ⊆ Û° := by
  rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  exact ⟨x * y, by dsimp only; rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]⟩

include hR hϖ hϖ₁ in
/-- **The image of `Û(L)` absorbs `Û(L)_K`**: every element of `Û(L)_K` lies in all sufficiently
large multiples of `Û(L)`, since its PBW coefficients are bounded. -/
theorem absorbent_range_one_tmul_envelopingAdicCompletion : Absorbent K Û° := by
  have := hR.isAdicComplete_span_singleton hϖ₁
  obtain ⟨ι, _, ⟨b⟩⟩ := Module.Free.exists_linearOrder_basis R L
  intro y
  obtain ⟨C, hC⟩ :=
    (b.tendsto_envelopingAdicBaseChangeCoeff hR hϖ hϖ₁ y).norm.bddAbove_range_of_cofinite
  refine (tendsto_norm_cobounded_atTop.eventually_gt_atTop (max C 0)).mono fun a ha => ?_
  have ha₀ : a ≠ 0 := norm_pos_iff.1 ((le_max_right _ _).trans_lt ha)
  rw [Set.singleton_subset_iff, Set.mem_smul_set_iff_inv_smul_mem₀ ha₀, Set.mem_range,
    b.exists_one_tmul_envelopingAdicCompletion_eq_iff_forall_norm_le_one hR hϖ hϖ₁]
  intro α
  rw [map_smul, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 ha₀), mul_one]
  exact (hC ⟨α, rfl⟩).trans ((le_max_left _ _).trans ha.le)

/-! ### The norm -/

/-- **The norm on `Û(L)_K`**, the ring norm whose closed unit ball is `Û(L)`: the scalar lattice
gauge of the image of `Û(L)` in `K ⊗[R] Û(L)`. It is the supremum of the norms of the PBW
coefficients, by `Module.Basis.latticeGauge_envelopingAdicBaseChange`. -/
def envelopingAdicBaseChangeRingNorm : RingNorm (K ⊗[R] Û) :=
  { (latticeGaugeRingSeminorm K (balanced_unitBall L hR) (add_unitBall_subset L)
      (absorbent_range_one_tmul_envelopingAdicCompletion L hR hϖ hϖ₁) (mul_unitBall_subset L) :
        RingSeminorm (K ⊗[R] Û)) with
    eq_zero_of_map_eq_zero' y hy := by
      simp only [AddGroupSeminorm.toFun_eq_coe, RingSeminorm.toFun_eq_coe,
        coe_latticeGaugeRingSeminorm] at hy
      have := hR.isAdicComplete_span_singleton hϖ₁
      obtain ⟨ι, _, ⟨b⟩⟩ := Module.Free.exists_linearOrder_basis R L
      refine b.envelopingAdicBaseChangeCompletion_ext_elem_of_integers hR hϖ hϖ₁ fun α => ?_
      rw [map_zero, ← norm_le_zero_iff, ← hy, b.latticeGauge_envelopingAdicBaseChange hR hϖ hϖ₁]
      exact le_ciSup
        (b.tendsto_envelopingAdicBaseChangeCoeff hR hϖ hϖ₁ y).norm.bddAbove_range_of_cofinite α }

/-- The norm on `Û(L)_K` is the scalar lattice gauge of `Û(L)`. -/
@[simp]
theorem envelopingAdicBaseChangeRingNorm_apply (y : K ⊗[R] Û) :
    envelopingAdicBaseChangeRingNorm L hR hϖ hϖ₁ y = latticeGauge K Û° y :=
  congrFun (coe_latticeGaugeRingSeminorm _ _ _ _) y

/-- `Û(L)_K` as a normed ring, for the norm whose closed unit ball is `Û(L)`. This is not an
instance: see note [reducible non-instances]. -/
abbrev envelopingAdicBaseChangeNormedRing : NormedRing (K ⊗[R] Û) :=
  (envelopingAdicBaseChangeRingNorm L hR hϖ hϖ₁).toNormedRing

/-- The norm of `TauCeti.envelopingAdicBaseChangeNormedRing` is the scalar lattice gauge of
`Û(L)`. -/
theorem envelopingAdicBaseChangeNormedRing_norm (y : K ⊗[R] Û) :
    letI := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
    ‖y‖ = latticeGauge K Û° y :=
  envelopingAdicBaseChangeRingNorm_apply L hR hϖ hϖ₁ y

/-- `Û(L)_K` as a normed `K`-algebra, for the norm whose closed unit ball is `Û(L)`. This is not
an instance: see note [reducible non-instances]. -/
abbrev envelopingAdicBaseChangeNormedAlgebra :
    letI := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
    NormedAlgebra K (K ⊗[R] Û) :=
  letI := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
  { (inferInstance : Algebra K (K ⊗[R] Û)) with
    norm_smul_le c y := by
      simpa only [envelopingAdicBaseChangeNormedRing_norm] using (latticeGauge_smul _ c y).le }

/-- **The closed unit ball of `Û(L)_K` is `Û(L)`**: an element has norm at most one exactly when
it is `1 ⊗ x` for some `x ∈ Û(L)`. -/
theorem envelopingAdicBaseChangeNormedRing_norm_le_one_iff {y : K ⊗[R] Û} :
    letI := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
    ‖y‖ ≤ 1 ↔ ∃ x : Û, (1 : K) ⊗ₜ[R] x = y := by
  have := hR.isAdicComplete_span_singleton hϖ₁
  obtain ⟨ι, _, ⟨b⟩⟩ := Module.Free.exists_linearOrder_basis R L
  rw [envelopingAdicBaseChangeNormedRing_norm, b.latticeGauge_envelopingAdicBaseChange hR hϖ hϖ₁,
    b.exists_one_tmul_envelopingAdicCompletion_eq_iff_forall_norm_le_one hR hϖ hϖ₁]
  exact ciSup_le_iff
    (b.tendsto_envelopingAdicBaseChangeCoeff hR hϖ hϖ₁ y).norm.bddAbove_range_of_cofinite

/-- The norm of `Û(L)_K` is ultrametric. -/
theorem isUltrametricDist_envelopingAdicBaseChangeNormedRing :
    letI := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
    IsUltrametricDist (K ⊗[R] Û) :=
  let := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
  .isUltrametricDist_of_isNonarchimedean_norm fun x y => by
    simpa only [envelopingAdicBaseChangeNormedRing_norm] using isNonarchimedean_latticeGauge
      (balanced_unitBall L hR (ϖ := ϖ)) (add_unitBall_subset L (K := K) (ϖ := ϖ))
      (absorbent_range_one_tmul_envelopingAdicCompletion L hR hϖ hϖ₁) x y

/-! ### Completeness and the PBW orthonormal basis -/

include hR hϖ hϖ₁ in
/-- The PBW coefficients identify `Û(L)_K` isometrically with the model space
`C₀(ι →₀ ℕ, K)`. -/
private theorem exists_linearIsometryEquiv {ι : Type*} [LinearOrder ι] (b : Module.Basis ι R L)
    [TopologicalSpace (ι →₀ ℕ)] [DiscreteTopology (ι →₀ ℕ)] :
    letI := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
    ∃ c : K ⊗[R] Û ≃ₗᵢ[K] C₀(ι →₀ ℕ, K), ∀ α : ι →₀ ℕ,
      c ((1 : K) ⊗ₜ[R] (Ideal.span {ϖ}).envelopingAdicToCompletionₐ L (b.pbwBasis α)) =
        single α 1 := by
  let := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
  have := hR.isAdicComplete_span_singleton hϖ₁
  classical
  refine ⟨coordEquiv (fun α => b.envelopingAdicBaseChangeCoeff _ K α)
    (fun y => (envelopingAdicBaseChangeNormedRing_norm L hR hϖ hϖ₁ y).trans
      (b.latticeGauge_envelopingAdicBaseChange hR hϖ hϖ₁ y))
    (b.tendsto_envelopingAdicBaseChangeCoeff hR hϖ hϖ₁)
    fun c hc => b.exists_envelopingAdicBaseChangeCoeff_eq_of_tendsto hR hϖ hϖ₁ hc,
    fun α => ?_⟩
  ext β
  rw [coordEquiv_apply, single_apply]
  split_ifs with h <;> simp [h]

/-- **`Û(L)_K` is complete**, so it is a `K`-Banach algebra. -/
theorem completeSpace_envelopingAdicBaseChangeNormedRing :
    letI := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
    CompleteSpace (K ⊗[R] Û) := by
  let := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
  obtain ⟨ι, _, ⟨b⟩⟩ := Module.Free.exists_linearOrder_basis R L
  let : TopologicalSpace (ι →₀ ℕ) := ⊥
  have : DiscreteTopology (ι →₀ ℕ) := ⟨rfl⟩
  obtain ⟨c, -⟩ := exists_linearIsometryEquiv L hR hϖ hϖ₁ b
  exact c.toIsometryEquiv.completeSpace

/-- **The PBW monomials form an orthonormal basis of `Û(L)_K`.** For an ordered basis of `L`, the
images `1 ⊗ u^α` of the ordered PBW monomials form an orthonormal basis of `Û(L)_K`: the norm of
a finite combination `∑ α, c α • u^α` is `max_α ‖c α‖`, and their span is dense. -/
theorem _root_.Module.Basis.isOrthonormalBasis_envelopingAdicBaseChange {ι : Type*}
    [LinearOrder ι] (b : Module.Basis ι R L) :
    letI := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
    IsOrthonormalBasis K fun α : ι →₀ ℕ =>
      (1 : K) ⊗ₜ[R] (Ideal.span {ϖ}).envelopingAdicToCompletionₐ L (b.pbwBasis α) := by
  let := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
  let : TopologicalSpace (ι →₀ ℕ) := ⊥
  have : DiscreteTopology (ι →₀ ℕ) := ⟨rfl⟩
  classical
  obtain ⟨c, hc⟩ := exists_linearIsometryEquiv L hR hϖ hϖ₁ b
  have h : (fun α : ι →₀ ℕ =>
      (1 : K) ⊗ₜ[R] (Ideal.span {ϖ}).envelopingAdicToCompletionₐ L (b.pbwBasis α)) =
      fun α => c.symm (single α 1) :=
    funext fun α => c.eq_symm_apply.2 (hc α)
  rw [h]
  exact c.isOrthonormalBasis_symm_single

/-- **The coefficients in the PBW orthonormal basis are the PBW coefficients**: the coefficient
isometry of `Module.Basis.isOrthonormalBasis_envelopingAdicBaseChange` sends `y ∈ Û(L)_K` to its
family of PBW coefficients `Module.Basis.envelopingAdicBaseChangeCoeff`. -/
@[simp]
theorem _root_.Module.Basis.repr_isOrthonormalBasis_envelopingAdicBaseChange_apply {ι : Type*}
    [LinearOrder ι] (b : Module.Basis ι R L) [TopologicalSpace (ι →₀ ℕ)]
    [DiscreteTopology (ι →₀ ℕ)] (y : K ⊗[R] Û) (α : ι →₀ ℕ) :
    letI := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
    letI := envelopingAdicBaseChangeNormedAlgebra L hR hϖ hϖ₁
    haveI := isUltrametricDist_envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
    haveI := completeSpace_envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
    haveI := hR.isAdicComplete_span_singleton hϖ₁
    (b.isOrthonormalBasis_envelopingAdicBaseChange L hR hϖ hϖ₁).repr y α =
      b.envelopingAdicBaseChangeCoeff (Ideal.span {ϖ}) K α y := by
  let := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
  let := envelopingAdicBaseChangeNormedAlgebra L hR hϖ hϖ₁
  have := isUltrametricDist_envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
  have := completeSpace_envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
  have := hR.isAdicComplete_span_singleton hϖ₁
  refine (b.isOrthonormalBasis_envelopingAdicBaseChange L hR hϖ hϖ₁).repr_apply_of_hasSum
    (a := fun α => b.envelopingAdicBaseChangeCoeff (Ideal.span {ϖ}) K α y) ?_ α
  rw [HasSum, SummationFilter.unconditional_filter, tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_sub_rev _ y, envelopingAdicBaseChangeNormedRing_norm,
    AlgFiltration.toCompletionₐ_apply]
  exact b.tendsto_latticeGauge_sub_sum_envelopingAdicBaseChangeCoeff_smul hR hϖ hϖ₁ y

/-- The norm of `Û(L)_K` takes the value one at one. -/
theorem normOneClass_envelopingAdicBaseChangeNormedRing :
    letI := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
    NormOneClass (K ⊗[R] Û) := by
  let := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
  obtain ⟨ι, _, ⟨b⟩⟩ := Module.Free.exists_linearOrder_basis R L
  have hb := (b.isOrthonormalBasis_envelopingAdicBaseChange L hR hϖ hϖ₁).isOrthonormalFamily
  have : Nontrivial (K ⊗[R] Û) := nontrivial_of_ne
      ((1 : K) ⊗ₜ[R] (Ideal.span {ϖ}).envelopingAdicToCompletionₐ L (b.pbwBasis 0)) 0 fun h => by
    have h1 := hb.norm_apply_eq_one 0
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  exact ⟨le_antisymm ((envelopingAdicBaseChangeNormedRing_norm_le_one_iff L hR hϖ hϖ₁).2
    ⟨1, Algebra.TensorProduct.one_def.symm⟩) (one_le_norm_one _)⟩

/-- **`K ⊗[R] U(L)` is dense in `Û(L)_K`.** The base change to `K` of the canonical map
`U(L) → Û(L)` has dense range. When `K` is flat over `R`, it is also injective, by
`Ideal.lTensor_envelopingAdicToCompletionₐ_injective`. -/
theorem denseRange_lTensor_envelopingAdicToCompletionₐ :
    letI := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
    DenseRange (Algebra.TensorProduct.lTensor (S := K) K
      ((Ideal.span {ϖ}).envelopingAdicToCompletionₐ L)) := by
  let := envelopingAdicBaseChangeNormedRing L hR hϖ hϖ₁
  obtain ⟨ι, _, ⟨b⟩⟩ := Module.Free.exists_linearOrder_basis R L
  set φ := Algebra.TensorProduct.lTensor (S := K) K
    ((Ideal.span {ϖ}).envelopingAdicToCompletionₐ L)
  have h : Submodule.span K (Set.range fun α : ι →₀ ℕ =>
      (1 : K) ⊗ₜ[R] (Ideal.span {ϖ}).envelopingAdicToCompletionₐ L (b.pbwBasis α)) ≤
      LinearMap.range φ.toLinearMap :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun α =>
      ⟨1 ⊗ₜ b.pbwBasis α, by simp [φ]⟩
  refine (b.isOrthonormalBasis_envelopingAdicBaseChange L hR hϖ hϖ₁).dense_span.mono
    fun y hy => ?_
  obtain ⟨z, rfl⟩ := h hy
  exact ⟨z, rfl⟩

end TauCeti
