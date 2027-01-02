/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Theta.Mellin
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Unipotent
import TauCeti.MeasureTheory.Measure.Haar.Quotient.Fubini
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Vector
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Poisson.Pi
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.LatticeSum
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Partial
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Periodization
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Block

/-!
# Constant terms of adelic theta functions along block unipotent groups

Let `K` be a number field with adele ring `𝔸`, let `ι` and `κ` be finite types, and let `f` be a
Schwartz–Bruhat function on `𝔸^(ι ⊕ κ)`. The block unipotent matrices `n(X) = (1 X; 0 1)`
(`Matrix.upperBlockGL`), `X ∈ M_{ι × κ}(𝔸)`, act on row vectors by `(u, v) n(X) = (u, u X + v)`. The
theta function of `x ↦ f (x n(X))` depends only on the class of `X` modulo `M_{ι × κ}(K)`, and this
file computes its mean over the compact group `M_{ι × κ}(𝔸) / M_{ι × κ}(K)`:

`θ_{f (0, ·)} (c) + ‖c‖ ^ (-#κ) θ_h (c)`, where `h x = ∫ f (x, y) dy`.

The lattice points `(α, β)` with `α = 0` are fixed by `n(X)`, and give the first term. For `α ≠ 0`
the vector `α X` runs over all of `𝔸^κ / K^κ`, so that the sum over `β` unfolds to the integral of
`f (α, ·)`, and these give the second term.

Integrating against a Hecke character `χ` over `‖c‖ ≥ 1`, and doing the same for the Fourier
transform of `f`, on which `n(X)` acts through its inverse transpose, gives the mean of the
continued Mellin transforms `Λ` (`TauCeti.GlobalNumberFields.adelePiThetaMellin`):

`Λ(f (0, ·), χ) + Λ(h, χ ‖·‖ ^ (-#κ))`.

This holds for every `χ`, without a convergence condition, and is the computation behind the
constant terms of the Eisenstein series attached to the last rows of matrices.

## Main results

* `TauCeti.GlobalNumberFields.hasSum_quotientMean_comp_vecMul_upperBlockGL`: the mean of the lattice
  sums of `x ↦ f (x n(X))`, as a sum over `K^ι`.
* `TauCeti.GlobalNumberFields.quotientMean_adelePiTheta_comp_vecMul_upperBlockGL`: the mean of the
  theta functions.
* `TauCeti.GlobalNumberFields.quotientMean_adelePiThetaMellinTail_comp_vecMul_upperBlockGL`: the
  mean of the integrals over `‖c‖ ≥ 1`.
* `TauCeti.GlobalNumberFields.quotientMean_adelePiThetaMellin_comp_vecMul_upperBlockGL`: the mean of
  the continued Mellin transforms.

## References

* H. Jacquet, J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), §4.
* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL_n*, Fields
  Institute Monographs 20, 2004, Lecture 2.
-/

public section

noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing NNReal MatrixGroups

namespace TauCeti.GlobalNumberFields

open HeckeCharacter

variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Right multiplication of row vectors by `(1 X; 0 1)`, as a linear automorphism. -/
private def vecMulUpperBlock (X : Matrix ι κ 𝔸[K]) : (ι ⊕ κ → 𝔸[K]) ≃ₗ[𝔸[K]] (ι ⊕ κ → 𝔸[K]) :=
  Matrix.toLinearEquivRight'OfInv (Units.inv_mul (upperBlockGL X)) (Units.mul_inv (upperBlockGL X))

/-- The linear automorphism `vecMulUpperBlock X` is `x ↦ x n(X)`. -/
private theorem vecMulUpperBlock_apply (X : Matrix ι κ 𝔸[K]) (x : ι ⊕ κ → 𝔸[K]) :
    vecMulUpperBlock X x = x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]) := by
  ext j
  rw [vecMulUpperBlock, toLinearEquivRight'OfInv_apply, toLinearMapRight'_apply]

/-- The inverses `y ↦ y n(X)⁻¹` depend continuously on `X`. -/
private theorem continuous_vecMulUpperBlock_symm (y : ι ⊕ κ → 𝔸[K]) :
    Continuous fun X : Matrix ι κ 𝔸[K] ↦ (vecMulUpperBlock X).symm y :=
  continuous_const.matrix_vecMul (Units.continuous_coe_inv.comp continuous_upperBlockGL)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- Every adelic matrix is a rational matrix plus a point of a fixed compact set. -/
private theorem exists_mem_principalMatrixSubgroup_add (X : Matrix ι κ 𝔸[K]) :
    ∃ T : Matrix ι κ K, X - T.map (algebraMap K 𝔸[K]) ∈
      closure {M : Matrix ι κ 𝔸[K] | ∀ i j, M i j ∈ adeleFundamentalDomain K} :=
  have ⟨T, hT⟩ := (existsUnique_sub_map_mem_matrix_adeleFundamentalDomain K X).exists
  ⟨T, subset_closure hT⟩

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- The sum of `f` over the lattice points `(α, α X + β)`, `β ∈ K^κ`, is unchanged when a rational
matrix is added to `X`. -/
private theorem tsum_comp_sumElim_vecMul_add (f : (ι ⊕ κ → 𝔸[K]) → ℂ) (α : ι → K)
    (X : Matrix ι κ 𝔸[K]) {T : Matrix ι κ 𝔸[K]} (hT : T ∈ principalMatrixSubgroup K ι κ) :
    ∑' β : κ → K, f (Sum.elim (fun i ↦ algebraMap K 𝔸[K] (α i))
        ((fun i ↦ algebraMap K 𝔸[K] (α i)) ᵥ* (X + T) + fun j ↦ algebraMap K 𝔸[K] (β j))) =
      ∑' β : κ → K, f (Sum.elim (fun i ↦ algebraMap K 𝔸[K] (α i))
        ((fun i ↦ algebraMap K 𝔸[K] (α i)) ᵥ* X + fun j ↦ algebraMap K 𝔸[K] (β j))) := by
  rw [vecMul_add]
  refine tsum_comp_add_algebraMap_add (fun y ↦ f (Sum.elim _ y)) _ ?_
  obtain ⟨T, rfl⟩ := (mem_principalMatrixSubgroup K).1 hT
  exact (mem_pi_principalSubgroup_iff K).2
    ⟨α ᵥ* T, funext fun j ↦ RingHom.map_vecMul (algebraMap K 𝔸[K]) _ _ j⟩

/-- **Means of lattice sums over a block unipotent group.** For `f ∈ S(𝔸^(ι ⊕ κ))`, the mean over
`M_{ι × κ}(𝔸) / M_{ι × κ}(K)` of `X ↦ ∑_ξ f (ξ n(X))`, `ξ` running over `K^(ι ⊕ κ)`, is the sum over
`α ∈ K^ι` of the means of `X ↦ ∑_{β ∈ K^κ} f (α, α X + β)`. -/
theorem hasSum_quotientMean_comp_vecMul_upperBlockGL {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) :
    HasSum (fun α : ι → K ↦ (principalMatrixSubgroup K ι κ).quotientMean fun X ↦
        ∑' β : κ → K, f (Sum.elim (fun i ↦ algebraMap K 𝔸[K] (α i))
          ((fun i ↦ algebraMap K 𝔸[K] (α i)) ᵥ* X + fun j ↦ algebraMap K 𝔸[K] (β j))))
      ((principalMatrixSubgroup K ι κ).quotientMean fun X ↦
        ∑' ξ : ι ⊕ κ → K, f ((fun j ↦ algebraMap K 𝔸[K] (ξ j)) ᵥ*
          (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) := by
  let e := Equiv.sumArrowEquivProdArrow ι κ K
  have he (α : ι → K) (β : κ → K) (X : Matrix ι κ 𝔸[K]) :
      (fun j ↦ algebraMap K 𝔸[K] (e.symm (α, β) j)) ᵥ*
        (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]) =
      Sum.elim (fun i ↦ algebraMap K 𝔸[K] (α i))
          ((fun i ↦ algebraMap K 𝔸[K] (α i)) ᵥ* X + fun j ↦ algebraMap K 𝔸[K] (β j)) := by
    rw [← sumElim_vecMul_upperBlockGL]
    congr 1
    ext (i | j) <;> rfl
  have hsum (X : Matrix ι κ 𝔸[K]) : ∑' ξ : ι ⊕ κ → K, f ((fun j ↦ algebraMap K 𝔸[K] (ξ j)) ᵥ*
      (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K])) =
      ∑' α : ι → K, ∑' β : κ → K, f (Sum.elim (fun i ↦ algebraMap K 𝔸[K] (α i))
          ((fun i ↦ algebraMap K 𝔸[K] (α i)) ᵥ* X + fun j ↦ algebraMap K 𝔸[K] (β j))) := by
    have hs := summable_algebraMap_of_mem_adelePiSchwartzBruhat
      (comp_vecMul_mem_adelePiSchwartzBruhat (upperBlockGL X) hf)
    rw [← e.symm.tsum_eq]
    exact ((e.symm.summable_iff).2 hs).tsum_prod.trans (by simp only [Function.comp_apply, he])
  have hcont (α : ι → K) := continuous_tsum_comp_add_algebraMap
    (comp_sumElim_mem_adelePiSchwartzBruhat hf fun i ↦ algebraMap K 𝔸[K] (α i))
  simp only [hsum]
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le
    vecMulUpperBlock continuous_vecMulUpperBlock_symm hf
    ((isCompact_closure_matrix_adeleFundamentalDomain K (m := ι) (n := κ)).prod
      (isCompact_singleton (x := (0 : ι ⊕ κ → 𝔸[K]))))
  have hu' := (e.symm.summable_iff).2 hu
  refine AddSubgroup.hasSum_quotientMean _ (b := fun α ↦ ∑' β, u (e.symm (α, β)))
    (fun α ↦ (hcont α).comp (continuous_const.matrix_vecMul continuous_id))
    (fun α X T hT ↦ tsum_comp_sumElim_vecMul_add f α X hT) (fun α X ↦ ?_) hu'.prod
  obtain ⟨T, hT⟩ := exists_mem_principalMatrixSubgroup_add X
  rw [← sub_add_cancel X (T.map (algebraMap K 𝔸[K])),
    tsum_comp_sumElim_vecMul_add f α _ ((mem_principalMatrixSubgroup K).2 ⟨T, rfl⟩)]
  refine tsum_of_norm_bounded (hu'.prod_factor α).hasSum fun β ↦ ?_
  have h := hfu (e.symm (α, β)) (_, 0) ⟨hT, rfl⟩
  rwa [zero_add, vecMulUpperBlock_apply, he] at h

/-- The theta function of `x ↦ f (x n(X))` at `c` is jointly continuous in `X` and `c`. -/
theorem continuous_adelePiTheta_comp_vecMul_upperBlockGL {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) :
    Continuous fun p : Matrix ι κ 𝔸[K] × IdeleClassGroup (𝓞 K) K ↦ adelePiTheta K
      (fun x ↦ f (x ᵥ* (upperBlockGL p.1 : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) p.2 := by
  -- it suffices to lift to the ideles, where the series converges locally uniformly
  refine (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff.1
    (continuous_iff_continuousAt.2 fun p : Matrix ι κ 𝔸[K] × IdeleGroup (𝓞 K) K ↦ ?_)
  obtain ⟨S, hS, hpS⟩ := exists_compact_mem_nhds p
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le
    (fun p : Matrix ι κ 𝔸[K] × IdeleGroup (𝓞 K) K ↦
      (LinearEquiv.smulOfUnit p.2).trans (vecMulUpperBlock p.1))
    (fun y ↦ (Units.continuous_val.comp continuous_snd.inv).smul
      ((continuous_vecMulUpperBlock_symm y).comp continuous_fst))
    hf (hS.prod (isCompact_singleton (x := 0)))
  simp only [Function.comp_def, Prod.map, id, adelePiTheta_mk]
  refine ContinuousOn.continuousAt (continuousOn_tsum (fun ξ ↦ Continuous.continuousOn ?_)
    (hu.comp_injective Subtype.val_injective) fun ξ q hq ↦ ?_) hpS
  · exact (continuous_of_mem_adelePiSchwartzBruhat hf).comp
      (((Units.continuous_val.comp continuous_snd).smul continuous_const).matrix_vecMul
        (Units.continuous_val.comp (continuous_upperBlockGL.comp continuous_fst)))
  · simpa [vecMulUpperBlock_apply, LinearEquiv.smulOfUnit_apply, Units.smul_def,
      smul_vecMul] using
      hfu ξ.val (q, 0) ⟨hq, rfl⟩

/-- The theta function of `x ↦ f (x n(X))` is unchanged when a rational matrix is added to `X`. -/
theorem adelePiTheta_comp_vecMul_upperBlockGL_add (f : (ι ⊕ κ → 𝔸[K]) → ℂ) (X : Matrix ι κ 𝔸[K])
    {T : Matrix ι κ 𝔸[K]} (hT : T ∈ principalMatrixSubgroup K ι κ) :
    adelePiTheta K (fun x ↦ f (x ᵥ* (upperBlockGL (X + T) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) =
      adelePiTheta K fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K])) := by
  obtain ⟨T, rfl⟩ := (mem_principalMatrixSubgroup K).1 hT
  have h := adelePiTheta_comp_vecMul_map
    (fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) (upperBlockGL T)
  simpa only [GeneralLinearGroup.map_upperBlockGL, vecMul_vecMul, ← Units.val_mul,
    ← upperBlockGL_add, add_comm _ X] using h

/-- **Uniform growth.** For `f ∈ S(𝔸^(ι ⊕ κ))` and a real `α > #(ι ⊕ κ)`, the theta function of
`x ↦ f (x n(X))` at `c` is `O(‖c‖ ^ (-α))`, uniformly in all adelic matrices `X`. -/
theorem exists_forall_norm_adelePiTheta_comp_vecMul_upperBlockGL_le {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) {α : ℝ} (hα : Fintype.card (ι ⊕ κ) < α) :
    ∃ C : ℝ, ∀ (X : Matrix ι κ 𝔸[K]) (c : IdeleClassGroup (𝓞 K) K),
      ‖adelePiTheta K (fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) c‖ ≤
        C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-α) := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_norm_comp_linearEquiv_smul_algebraMap_le
    vecMulUpperBlock continuous_vecMulUpperBlock_symm hf hα
    (isCompact_closure_matrix_adeleFundamentalDomain K (m := ι) (n := κ))
  refine ⟨C, fun X c ↦ ?_⟩
  obtain ⟨T, hT⟩ := exists_mem_principalMatrixSubgroup_add X
  rw [← sub_add_cancel X (T.map (algebraMap K 𝔸[K])),
    adelePiTheta_comp_vecMul_upperBlockGL_add f _ ((mem_principalMatrixSubgroup K).2 ⟨T, rfl⟩)]
  induction c using QuotientGroup.induction_on with
  | H a =>
    have h := hC _ hT a
    simp only [vecMulUpperBlock_apply] at h
    rw [adelePiTheta_mk, ideleClassNorm_mk]
    exact (norm_tsum_le_tsum_norm h.1).trans h.2

omit [DecidableEq ι] in
/-- For `f ∈ S(𝔸^ι)`, the sum of `f` over `K^ι` is `f 0 + θ_f (1)`. -/
private theorem tsum_comp_algebraMap_eq {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι) :
    ∑' ξ : ι → K, f (fun i ↦ algebraMap K 𝔸[K] (ξ i)) = f 0 + adelePiTheta K f 1 := by
  simpa only [one_smul, QuotientGroup.mk_one] using
    tsum_comp_smul_algebraMap_eq_add_adelePiTheta hf 1

omit [Fintype ι] [DecidableEq ι] in
/-- The theta function at the class of `a` is that of `x ↦ f (a x)` at the trivial class. -/
private theorem adelePiTheta_comp_smul_one (f : (ι → 𝔸[K]) → ℂ) (a : IdeleGroup (𝓞 K) K) :
    adelePiTheta K (fun x ↦ f (a • x)) 1 = adelePiTheta K f a := by
  rw [adelePiTheta_comp_smul, mul_one (a : IdeleClassGroup (𝓞 K) K)]

/-- The constant term at the trivial idele class. In `∑_{α ∈ K^ι} ∑_{β ∈ K^κ} f (α, α X + β)` the
inner sum for `α ≠ 0` has mean `∫ f (α, y) dy`, as `α X` runs over all of `𝔸^κ`, and for `α = 0` it
does not depend on `X`. -/
private theorem quotientMean_adelePiTheta_one {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) :
    ((principalMatrixSubgroup K ι κ).quotientMean fun X ↦ adelePiTheta K
        (fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) 1) =
      adelePiTheta K (fun y ↦ f (Sum.elim 0 y)) 1 + adelePiTheta K
        (fun x ↦ ∫ y, f (Sum.elim x y) ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K) 1 := by
  classical
  have h0 := comp_sumElim_mem_adelePiSchwartzBruhat hf 0
  have hh := integral_comp_sumElim_mem_adelePiSchwartzBruhat hf
  have hsum := hasSum_quotientMean_comp_vecMul_upperBlockGL hf
  -- the left side, including the term `ξ = 0`
  have hL : ((principalMatrixSubgroup K ι κ).quotientMean fun X ↦
        ∑' ξ : ι ⊕ κ → K, f ((fun j ↦ algebraMap K 𝔸[K] (ξ j)) ᵥ*
          (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) =
      f 0 + (principalMatrixSubgroup K ι κ).quotientMean fun X ↦ adelePiTheta K
        (fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) 1 := by
    have h (X : Matrix ι κ 𝔸[K]) :=
      tsum_comp_algebraMap_eq (comp_vecMul_mem_adelePiSchwartzBruhat (upperBlockGL X) hf)
    simp only [h, zero_vecMul]
    refine (AddSubgroup.quotientMean_add_of_continuous _ (F₁ := fun _ ↦ f 0) (fun _ _ _ ↦ rfl)
      (fun X T hT ↦ ?_) continuous_const ((continuous_adelePiTheta_comp_vecMul_upperBlockGL
        hf).comp (Continuous.prodMk_left 1))).trans ?_
    · exact congrFun (adelePiTheta_comp_vecMul_upperBlockGL_add f X hT) 1
    · rw [AddSubgroup.quotientMean_const]
      rfl
  -- the terms of the sum over `α`
  have hR (α : ι → K) : ((principalMatrixSubgroup K ι κ).quotientMean fun X ↦
        ∑' β : κ → K, f (Sum.elim (fun i ↦ algebraMap K 𝔸[K] (α i))
          ((fun i ↦ algebraMap K 𝔸[K] (α i)) ᵥ* X + fun j ↦ algebraMap K 𝔸[K] (β j)))) =
      (∫ y, f (Sum.elim (fun i ↦ algebraMap K 𝔸[K] (α i)) y)
        ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K) +
      if α = 0 then f 0 + adelePiTheta K (fun y ↦ f (Sum.elim 0 y)) 1 -
        ∫ y, f (Sum.elim 0 y) ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K else 0 := by
    split_ifs with hα
    · have h := tsum_comp_algebraMap_eq h0
      rw [Sum.elim_zero_zero] at h
      simp only [hα, Pi.zero_apply, map_zero, ← Pi.zero_def, zero_vecMul, zero_add, h,
        AddSubgroup.quotientMean_const, add_sub_cancel]
    · have hα' := comp_sumElim_mem_adelePiSchwartzBruhat hf fun i ↦ algebraMap K 𝔸[K] (α i)
      rw [add_zero, ← quotientMean_tsum_comp_add_algebraMap hα']
      exact quotientMean_comp_map_vecMul hα (fun x _ h ↦ tsum_comp_add_algebraMap_add
        (fun y ↦ f (Sum.elim (fun i ↦ algebraMap K 𝔸[K] (α i)) y)) x h)
        (continuous_tsum_comp_add_algebraMap hα')
  have hh' := summable_algebraMap_of_mem_adelePiSchwartzBruhat hh
  simp only [hR] at hsum
  have h := hsum.unique (hh'.hasSum.add (hasSum_ite_eq 0 _))
  rw [hL, tsum_comp_algebraMap_eq hh] at h
  linear_combination h

/-- **The constant term of a theta function along a block unipotent group.** For
`f ∈ S(𝔸^(ι ⊕ κ))` the mean over `M_{ι × κ}(𝔸) / M_{ι × κ}(K)` of the theta functions of
`x ↦ f (x n(X))` at `c` is `θ_{f (0, ·)} (c) + ‖c‖ ^ (-#κ) θ_h (c)`, where `h x = ∫ f (x, y) dy`. -/
theorem quotientMean_adelePiTheta_comp_vecMul_upperBlockGL {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) (c : IdeleClassGroup (𝓞 K) K) :
    ((principalMatrixSubgroup K ι κ).quotientMean fun X ↦ adelePiTheta K
        (fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) c) =
      adelePiTheta K (fun y ↦ f (Sum.elim 0 y)) c +
        ((((ideleClassNorm c : ℝ≥0) : ℝ) : ℂ) ^ Fintype.card κ)⁻¹ * adelePiTheta K
          (fun x ↦ ∫ y, f (Sum.elim x y) ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K) c := by
  induction c using QuotientGroup.induction_on with
  | H a =>
    have h := quotientMean_adelePiTheta_one (comp_smul_mem_adelePiSchwartzBruhat a hf)
    have hsm (x : ι → 𝔸[K]) (y : κ → 𝔸[K]) : a • Sum.elim x y = Sum.elim (a • x) (a • y) := by
      ext (i | j) <;> rfl
    have hint (x : ι → 𝔸[K]) : (∫ y, f (Sum.elim x (a • y))
          ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K) =
        ((((ideleNorm a : ℝ≥0) : ℝ) : ℂ) ^ Fintype.card κ)⁻¹ *
          ∫ y, f (Sum.elim x y) ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K := by
      simpa [adelePiFourier_apply] using adelePiFourier_comp_smul a (fun y ↦ f (Sum.elim x y)) 0
    simp only [← smul_vecMul, hsm, smul_zero, hint] at h
    have h1 := adelePiTheta_comp_smul_one (fun y ↦ f (Sum.elim (0 : ι → 𝔸[K]) y)) a
    have h2 := adelePiTheta_comp_smul_one (fun x : ι → 𝔸[K] ↦ ∫ y, f (Sum.elim x y)
      ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K) a
    have h3 (X : Matrix ι κ 𝔸[K]) := adelePiTheta_comp_smul_one
      (fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) a
    rw [h1, adelePiTheta_const_mul, h2] at h
    simpa only [h3, ideleClassNorm_mk] using h

section Mellin

variable [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
  (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] {f : (ι ⊕ κ → 𝔸[K]) → ℂ}

/-- On `‖c‖ ≥ 1` the functions `c ↦ χ c θ (c)`, with `θ` the theta function of `x ↦ f (x n(X))`,
have an integrable bound which does not depend on `X`. -/
private theorem exists_integrableOn_forall_norm_mul_adelePiTheta_le
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) (χ : HeckeCharacter K) :
    ∃ b : IdeleClassGroup (𝓞 K) K → ℝ,
      IntegrableOn b {c | 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)} ν ∧ ∀ (X : Matrix ι κ 𝔸[K]) c,
        ‖(χ c : ℂ) * adelePiTheta K
          (fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) c‖ ≤ b c := by
  obtain ⟨α, hα⟩ := exists_gt (max (Fintype.card (ι ⊕ κ) : ℝ) χ.shift)
  obtain ⟨C, hC⟩ := exists_forall_norm_adelePiTheta_comp_vecMul_upperBlockGL_le hf
    ((le_max_left _ _).trans_lt hα)
  have hσ : χ.shift - α < 0 := sub_neg.2 ((le_max_right _ _).trans_lt hα)
  refine ⟨fun c ↦ C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (χ.shift - α), ?_, fun X c ↦ ?_⟩
  · refine (IntegrableOn.congr_fun (ν.integrable_min_ideleClassNorm_rpow hσ one_pos).integrableOn
      (fun c hc ↦ ?_) measurableSet_setOf_one_le_ideleClassNorm).const_mul C
    exact min_eq_left (Real.rpow_le_rpow_of_exponent_le hc (hσ.le.trans zero_le_one))
  · beta_reduce
    rw [norm_mul, norm_apply_eq_rpow_shift, sub_eq_add_neg,
      Real.rpow_add (coe_ideleClassNorm_pos c), mul_left_comm]
    gcongr
    exact hC X c

omit [BorelSpace (IdeleClassGroup (𝓞 K) K)] [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] in
/-- The integrand of the Mellin transform is jointly continuous in `X` and `c`. -/
private theorem continuous_mul_adelePiTheta_comp_vecMul_upperBlockGL
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) (χ : HeckeCharacter K) :
    Continuous fun p : Matrix ι κ 𝔸[K] × IdeleClassGroup (𝓞 K) K ↦
      (χ p.2 : ℂ) * adelePiTheta K
        (fun x ↦ f (x ᵥ* (upperBlockGL p.1 : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) p.2 :=
  (Units.continuous_val.comp (χ.continuous.comp continuous_snd)).mul
    (continuous_adelePiTheta_comp_vecMul_upperBlockGL hf)

/-- The integral over `‖c‖ ≥ 1` of the theta function of `x ↦ f (x n(X))` against `χ` is continuous
in `X`. -/
theorem continuous_adelePiThetaMellinTail_comp_vecMul_upperBlockGL
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) (χ : HeckeCharacter K) :
    Continuous fun X : Matrix ι κ 𝔸[K] ↦ adelePiThetaMellinTail ν
      (fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) χ := by
  obtain ⟨b, hb, hfb⟩ := exists_integrableOn_forall_norm_mul_adelePiTheta_le ν hf χ
  have hF := continuous_mul_adelePiTheta_comp_vecMul_upperBlockGL hf χ
  simp only [adelePiThetaMellinTail_def]
  exact continuous_of_dominated
    (fun X ↦ (hF.comp (Continuous.prodMk_right X)).aestronglyMeasurable)
    (fun X ↦ .of_forall (hfb X)) hb (.of_forall fun c ↦ hF.comp (Continuous.prodMk_left c))

/-- **The constant term of the integral over `‖c‖ ≥ 1`.** For `f ∈ S(𝔸^(ι ⊕ κ))` and every Hecke
character `χ`, the mean over `M_{ι × κ}(𝔸) / M_{ι × κ}(K)` of the integrals over `‖c‖ ≥ 1` of `χ`
times the theta function of `x ↦ f (x n(X))` is the integral for `f (0, ·)` and `χ`, plus the one
for `h x = ∫ f (x, y) dy` and `χ ‖·‖ ^ (-#κ)`. -/
theorem quotientMean_adelePiThetaMellinTail_comp_vecMul_upperBlockGL
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) (χ : HeckeCharacter K) :
    ((principalMatrixSubgroup K ι κ).quotientMean fun X ↦ adelePiThetaMellinTail ν
        (fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) χ) =
      adelePiThetaMellinTail ν (fun y ↦ f (Sum.elim 0 y)) χ +
        adelePiThetaMellinTail ν
          (fun x ↦ ∫ y, f (Sum.elim x y) ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K)
          (χ * normPow K (-Fintype.card κ)) := by
  obtain ⟨b, hb, hfb⟩ := exists_integrableOn_forall_norm_mul_adelePiTheta_le ν hf χ
  simp only [adelePiThetaMellinTail_def]
  rw [AddSubgroup.quotientMean_integral _ _
      (continuous_mul_adelePiTheta_comp_vecMul_upperBlockGL hf χ)
      (fun X c T hT ↦ by rw [adelePiTheta_comp_vecMul_upperBlockGL_add f X hT]) hb hfb,
    ← integral_add (integrableOn_mul_adelePiTheta ν
      (comp_sumElim_mem_adelePiSchwartzBruhat hf 0) χ) (integrableOn_mul_adelePiTheta ν
        (integral_comp_sumElim_mem_adelePiSchwartzBruhat hf) _)]
  refine integral_congr_ae (.of_forall fun c ↦ ?_)
  beta_reduce
  rw [AddSubgroup.quotientMean_const_mul, quotientMean_adelePiTheta_comp_vecMul_upperBlockGL hf,
    mul_apply, Units.val_mul, normPow_apply, Complex.cpow_neg, Complex.cpow_natCast]
  ring

omit [BorelSpace (IdeleClassGroup (𝓞 K) K)] in
/-- The integral over `‖c‖ ≥ 1` of the theta function of `x ↦ f (x n(X))` against `χ` is unchanged
when a rational matrix is added to `X`. -/
theorem adelePiThetaMellinTail_comp_vecMul_upperBlockGL_add
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) (f : (ι ⊕ κ → 𝔸[K]) → ℂ) (X : Matrix ι κ 𝔸[K])
    {T : Matrix ι κ 𝔸[K]} (hT : T ∈ principalMatrixSubgroup K ι κ) (χ : HeckeCharacter K) :
    adelePiThetaMellinTail ν
        (fun x ↦ f (x ᵥ* (upperBlockGL (X + T) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) χ =
      adelePiThetaMellinTail ν
        (fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) χ := by
  simp only [adelePiThetaMellinTail_def, adelePiTheta_comp_vecMul_upperBlockGL_add f X hT]

omit [BorelSpace (IdeleClassGroup (𝓞 K) K)] in
/-- The integral over `‖c‖ ≥ 1` for the transform of `x ↦ f (x n(X))` is that of the transform of
`f`, with the two blocks exchanged, composed with `n(-Xᵀ)`. -/
private theorem adelePiThetaMellinTail_adelePiFourier_comp_vecMul_upperBlockGL
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) (f : (ι ⊕ κ → 𝔸[K]) → ℂ) (X : Matrix ι κ 𝔸[K])
    (χ : HeckeCharacter K) :
    adelePiThetaMellinTail ν (adelePiFourier K (ι ⊕ κ)
        fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) χ =
      adelePiThetaMellinTail ν (fun z ↦ adelePiFourier K (ι ⊕ κ) f
        ((z ᵥ* (upperBlockGL (-Xᵀ) : Matrix (κ ⊕ ι) (κ ⊕ ι) 𝔸[K])) ∘ Equiv.sumComm ι κ)) χ := by
  rw [← adelePiThetaMellinTail_comp_equiv ν (Equiv.sumComm κ ι)]
  congr 1
  ext y
  rw [adelePiFourier_comp_vecMul_eq_inverseTranspose, GeneralLinearGroup.det_upperBlockGL, map_one,
    Units.val_one, NNReal.coe_one, inv_one, one_smul,
    GeneralLinearGroup.inverseTranspose_upperBlockGL, ← Sum.elim_comp_inl_inr y,
    sumElim_vecMul_lowerBlockGL]
  congr 1
  have h : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) ∘ Equiv.sumComm κ ι =
    Sum.elim (y ∘ Sum.inr) (y ∘ Sum.inl) := by ext (i | j) <;> rfl
  rw [h, sumElim_vecMul_upperBlockGL, add_comm]
  ext (i | j) <;> rfl

/-- The integrals over `‖c‖ ≥ 1` for the transforms of `x ↦ f (x n(X))` are invariant under
rational matrices and continuous in `X`, and their mean is the integral for the transform of
`h x = ∫ f (x, y) dy`, plus the one for the transform of `f (0, ·)` and `χ ‖·‖ ^ (-#ι)`. -/
private theorem quotientMean_adelePiThetaMellinTail_adelePiFourier
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) (χ : HeckeCharacter K) :
    (∀ X, ∀ T ∈ principalMatrixSubgroup K ι κ, adelePiThetaMellinTail ν (adelePiFourier K (ι ⊕ κ)
        fun x ↦ f (x ᵥ* (upperBlockGL (X + T) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) χ =
      adelePiThetaMellinTail ν (adelePiFourier K (ι ⊕ κ)
        fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) χ) ∧
    (Continuous fun X : Matrix ι κ 𝔸[K] ↦ adelePiThetaMellinTail ν (adelePiFourier K (ι ⊕ κ)
        fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) χ) ∧
    ((principalMatrixSubgroup K ι κ).quotientMean fun X ↦
        adelePiThetaMellinTail ν (adelePiFourier K (ι ⊕ κ)
          fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) χ) =
      adelePiThetaMellinTail ν (adelePiFourier K ι fun x ↦
          ∫ y, f (Sum.elim x y) ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K) χ +
        adelePiThetaMellinTail ν (adelePiFourier K κ fun y ↦ f (Sum.elim 0 y))
          (χ * normPow K (-Fintype.card ι)) := by
  have hF := comp_equiv_mem_adelePiSchwartzBruhat (Equiv.sumComm ι κ)
    (adelePiFourier_mem_adelePiSchwartzBruhat hf)
  -- `F Y` is the integral for the transform of `f` composed with `n(Y)`, `Y ∈ M_{κ × ι}(𝔸)`
  let F : Matrix κ ι 𝔸[K] → ℂ := fun Y ↦ adelePiThetaMellinTail ν
    (fun z ↦ adelePiFourier K (ι ⊕ κ) f
      ((z ᵥ* (upperBlockGL Y : Matrix (κ ⊕ ι) (κ ⊕ ι) 𝔸[K])) ∘ Equiv.sumComm ι κ)) χ
  have hc : Continuous F := continuous_adelePiThetaMellinTail_comp_vecMul_upperBlockGL ν hF χ
  have hper : ∀ Y, ∀ T ∈ principalMatrixSubgroup K κ ι, F (Y + T) = F Y := fun Y T hT ↦
    adelePiThetaMellinTail_comp_vecMul_upperBlockGL_add ν
      (fun z ↦ adelePiFourier K (ι ⊕ κ) f (z ∘ Equiv.sumComm ι κ)) Y hT χ
  have hmean := (quotientMean_comp_neg_transpose hper).trans
    (quotientMean_adelePiThetaMellinTail_comp_vecMul_upperBlockGL ν hF χ)
  simp only [adelePiThetaMellinTail_adelePiFourier_comp_vecMul_upperBlockGL]
  refine ⟨fun X T hT ↦ ?_, hc.comp continuous_id.matrix_transpose.neg, hmean.trans ?_⟩
  · obtain ⟨T, rfl⟩ := (mem_principalMatrixSubgroup K).1 hT
    rw [transpose_add, neg_add]
    exact hper (-Xᵀ) _ ((mem_principalMatrixSubgroup K).2 ⟨-Tᵀ, by ext; simp⟩)
  have hswap (v : κ → 𝔸[K]) (u : ι → 𝔸[K]) :
      Sum.elim v u ∘ Equiv.sumComm ι κ = Sum.elim u v := by ext (i | j) <;> rfl
  simp only [hswap]
  congr 2
  · ext y
    rw [adelePiFourier_sumElim (integrable_of_mem_adelePiSchwartzBruhat hf)]
    simp only [adelePiPartialFourier_sumElim_zero]
  · ext y
    exact (adelePiFourier_comp_zero_sumElim hf y).symm

omit [BorelSpace (IdeleClassGroup (𝓞 K) K)] [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] in
/-- The transform of `x ↦ f (x n(X))` at `0` is that of `h x = ∫ f (x, y) dy`: both are `∫ f`. -/
private theorem adelePiFourier_comp_vecMul_upperBlockGL_zero
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) (X : Matrix ι κ 𝔸[K]) :
    adelePiFourier K (ι ⊕ κ)
        (fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) 0 =
      adelePiFourier K ι
        (fun x ↦ ∫ y, f (Sum.elim x y) ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K) 0 := by
  have h := adelePiFourier_sumElim (integrable_of_mem_adelePiSchwartzBruhat hf) 0 0
  simp only [Sum.elim_zero_zero, adelePiPartialFourier_sumElim_zero] at h
  rw [adelePiFourier_comp_vecMul_eq_inverseTranspose, GeneralLinearGroup.det_upperBlockGL, map_one,
    zero_vecMul, h, Units.val_one, NNReal.coe_one, inv_one, one_smul]

/-- **The constant term of the continued Mellin transform.** For `f ∈ S(𝔸^(ι ⊕ κ))` and every Hecke
character `χ`, the mean over `M_{ι × κ}(𝔸) / M_{ι × κ}(K)` of the continued Mellin transforms at `χ`
of `x ↦ f (x n(X))` is `Λ(f (0, ·), χ) + Λ(h, χ ‖·‖ ^ (-#κ))`, where `h x = ∫ f (x, y) dy`. Both
sides use the value `0` of the polar terms at their poles. -/
theorem quotientMean_adelePiThetaMellin_comp_vecMul_upperBlockGL
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) (χ : HeckeCharacter K) :
    ((principalMatrixSubgroup K ι κ).quotientMean fun X ↦ adelePiThetaMellin ν
        (fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) χ) =
      adelePiThetaMellin ν (fun y ↦ f (Sum.elim 0 y)) χ +
        adelePiThetaMellin ν
          (fun x ↦ ∫ y, f (Sum.elim x y) ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K)
          (χ * normPow K (-Fintype.card κ)) := by
  set h : (ι → 𝔸[K]) → ℂ :=
    fun x ↦ ∫ y, f (Sum.elim x y) ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K with hh
  have hzero' : adelePiFourier K κ (fun y ↦ f (Sum.elim 0 y)) 0 = h 0 := by
    simp [hh, adelePiFourier_apply]
  have h1 : χ⁻¹ * normPow K (Fintype.card (ι ⊕ κ)) * normPow K (-Fintype.card ι) =
      χ⁻¹ * normPow K (Fintype.card κ) := by
    rw [mul_assoc χ⁻¹, ← normPow_add, Fintype.card_sum, Nat.cast_add, add_neg_cancel_comm]
  have h2 : (χ * normPow K (-Fintype.card κ))⁻¹ * normPow K (Fintype.card ι) =
      χ⁻¹ * normPow K (Fintype.card (ι ⊕ κ)) := by
    rw [mul_inv χ, normPow_neg, inv_inv (normPow K _), mul_assoc χ⁻¹, ← normPow_add,
      Fintype.card_sum, Nat.cast_add, add_comm (Fintype.card ι : ℂ)]
  have h3 : χ * normPow K (-Fintype.card κ) * normPow K (-Fintype.card ι) =
      χ * normPow K (-Fintype.card (ι ⊕ κ)) := by
    rw [mul_assoc χ, ← normPow_add, Fintype.card_sum, Nat.cast_add, neg_add_rev]
  obtain ⟨hper, hc, hmean⟩ := quotientMean_adelePiThetaMellinTail_adelePiFourier ν hf
    (χ⁻¹ * normPow K (Fintype.card (ι ⊕ κ)))
  -- the two tails depend continuously on `X`, and are invariant under rational matrices
  let H := principalMatrixSubgroup K ι κ
  let F₁ (X : Matrix ι κ 𝔸[K]) : ℂ := adelePiThetaMellinTail ν
    (fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) χ
  let F₂ (X : Matrix ι κ 𝔸[K]) : ℂ := adelePiThetaMellinTail ν (adelePiFourier K (ι ⊕ κ)
    fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K])))
      (χ⁻¹ * normPow K (Fintype.card (ι ⊕ κ)))
  have hF₁ : ∀ X, ∀ T ∈ H, F₁ (X + T) = F₁ X :=
    fun X T hT ↦ adelePiThetaMellinTail_comp_vecMul_upperBlockGL_add ν f X hT χ
  have hF₂ : ∀ X, ∀ T ∈ H, F₂ (X + T) = F₂ X := hper
  have hF₁c : Continuous F₁ := continuous_adelePiThetaMellinTail_comp_vecMul_upperBlockGL ν hf χ
  calc H.quotientMean (fun X ↦ adelePiThetaMellin ν
          (fun x ↦ f (x ᵥ* (upperBlockGL X : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸[K]))) χ)
      = H.quotientMean ((F₁ + F₂) + fun _ ↦ adelePiFourier K ι h 0 *
          polarTerm ν (χ * normPow K (-Fintype.card (ι ⊕ κ))) - f 0 * polarTerm ν χ) := by
        simp only [adelePiThetaMellin_def, adelePiFourier_comp_vecMul_upperBlockGL_zero hf,
          zero_vecMul]
        rfl
    _ = H.quotientMean F₁ + H.quotientMean F₂ + (adelePiFourier K ι h 0 *
          polarTerm ν (χ * normPow K (-Fintype.card (ι ⊕ κ))) - f 0 * polarTerm ν χ) := by
        rw [AddSubgroup.quotientMean_add_of_continuous H
          (fun X T hT ↦ congrArg₂ (· + ·) (hF₁ X T hT) (hF₂ X T hT)) (fun _ _ _ ↦ rfl)
          (hF₁c.add hc) continuous_const,
          AddSubgroup.quotientMean_add_of_continuous H hF₁ hF₂ hF₁c hc,
          AddSubgroup.quotientMean_const]
    _ = _ := by
        rw [quotientMean_adelePiThetaMellinTail_comp_vecMul_upperBlockGL ν hf, hmean,
          adelePiThetaMellin_def, adelePiThetaMellin_def, h1, h2, h3, hzero', Sum.elim_zero_zero]
        ring

end Mellin

end TauCeti.GlobalNumberFields
