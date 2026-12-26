/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.MetricMaps
public import TauCeti.Analysis.Normed.Operator.NormedAddGroupHom
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import TauCeti.Analysis.Normed.Operator.RingOpNorm

/-!
# Norm estimates on quotient modules

Descending a continuous semilinear map through a submodule contained in its kernel preserves its
operator norm, so the map is bounded by its operator norm times the quotient norm. Equivalently,
precomposition with the quotient projection preserves operator norms. These facts apply to
seminormed spaces and arbitrary submodules, and supply the metric part of the duality between a
quotient and the annihilator of its defining submodule.
Likewise, descending a bounded semilinear map to `SeparationQuotient E` via
`SeparationQuotient.liftCLM` preserves its operator norm (`SeparationQuotient.norm_liftCLM`).
The quotient projection is moreover a normed quotient map on the underlying seminormed additive
groups (`Submodule.isQuotient_toNormedAddGroupHom_mkQL`) and a metric surjection
(`Submodule.isMetricSurjection_mkQL`). For isometric scalar homomorphisms, metric surjections are
exactly the maps whose `toNormedAddGroupHom` is a normed quotient map
(`ContinuousLinearMap.isMetricSurjection_iff_isQuotient`); precomposition with these maps preserves
the operator norm (`ContinuousLinearMap.opNorm_comp_of_isQuotient`). Postcomposing a map
with the quotient projection by a larger submodule does not increase its operator norm
(`Submodule.norm_mkQL_comp_le_of_le`). If the norm of the composition of a map with the quotient
projection by `S` is less than `c`, then the values of the map on the closed unit ball are at
distance less than `c` from vectors of `S`
(`Submodule.exists_mem_norm_sub_lt_of_norm_mkQL_comp_lt`). A closed-subspace
quotient has a chosen bounded nonlinear right inverse with public bound constant two
(`Submodule.quotientRightInverse`, `Submodule.quotientRightInverse_nnnorm`).

The quotient module also inherits a contractive action of a possibly noncommutative
seminormed ring. In particular, this applies to quotients of a normed ring by left ideals.
Over such a ring, every linear map out of a quotient of a finite free module with the maximum
norm is bounded for the quotient norm (`LinearMap.exists_bound_of_pi_quotient`), by descending
the coordinate bound `LinearMap.norm_pi_apply_le_sum`. The submodule need not be closed.

The estimates reuse Mathlib's quotient norm and quotient lift for bounded additive homomorphisms.
-/

public section

open scoped NNReal

namespace Submodule

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]

/-- Descending through a quotient does not increase the operator norm. -/
theorem norm_liftQL_le (S : Submodule 𝕜 E) (f : E →SL[σ] F) (h : S ≤ f.ker) :
    ‖S.liftQL f h‖ ≤ ‖f‖ := by
  let g := f.toLinearMap.toAddMonoidHom.mkNormedAddGroupHom ‖f‖ f.le_opNorm
  have hg : ∀ x ∈ S.toAddSubgroup, g x = 0 := fun x hx ↦ h hx
  have hnorm := f.norm_eq_normedAddGroupHom g (fun _ ↦ rfl)
  calc
    ‖S.liftQL f h‖ = ‖NormedAddGroupHom.lift S.toAddSubgroup g hg‖ := by
      apply ContinuousLinearMap.norm_eq_normedAddGroupHom
      intro x
      obtain ⟨x, rfl⟩ := S.mkQ_surjective x
      -- Both quotient lifts evaluate to the original map on representatives.
      rfl
    _ ≤ ‖g‖ := NormedAddGroupHom.norm_lift_le _ _ _
    _ = ‖f‖ := hnorm.symm

/-- Precomposition with the quotient projection preserves the operator norm. -/
@[simp]
theorem norm_comp_mkQL (S : Submodule 𝕜 E) (f : E ⧸ S →SL[σ] F) :
    ‖f.comp S.mkQL‖ = ‖f‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
    intro x
    exact (f.le_opNorm (S.mkQ x)).trans
      (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le S x) (norm_nonneg f))
  · have h : S ≤ (f.comp S.mkQL).ker := by
      intro x hx
      simp [(Submodule.Quotient.mk_eq_zero S).mpr hx]
    have heq : S.liftQL (f.comp S.mkQL) h = f := by
      ext x
      obtain ⟨x, rfl⟩ := S.mkQ_surjective x
      simp
    simpa only [heq] using S.norm_liftQL_le (f.comp S.mkQL) h

/-- Descending through a quotient preserves the operator norm. -/
@[simp]
theorem norm_liftQL (S : Submodule 𝕜 E) (f : E →SL[σ] F) (h : S ≤ f.ker) :
    ‖S.liftQL f h‖ = ‖f‖ := by
  have heq : (S.liftQL f h).comp S.mkQL = f := by ext x; simp
  rw [← S.norm_comp_mkQL (S.liftQL f h), heq]

/-- A continuous semilinear map vanishing on `S` is bounded by its operator norm times the quotient
norm modulo `S`. -/
theorem norm_apply_le_norm_mul_norm_quotientMk (S : Submodule 𝕜 E) (f : E →SL[σ] F)
    (h : S ≤ f.ker) (x : E) : ‖f x‖ ≤ ‖f‖ * ‖(Submodule.Quotient.mk x : E ⧸ S)‖ := by
  simpa [S.norm_liftQL f h] using (S.liftQL f h).le_opNorm (Submodule.Quotient.mk x)

/-- The norm of a quotient class is its distance to the submodule. -/
theorem norm_mkQL_apply (S : Submodule 𝕜 E) (x : E) :
    ‖S.mkQL x‖ = Metric.infDist x (S : Set E) :=
  QuotientAddGroup.norm_mk x

/-- The quotient projection has operator norm at most one. -/
theorem norm_mkQL_le (S : Submodule 𝕜 E) : ‖S.mkQL‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using Submodule.Quotient.norm_mk_le S x

/-- Postcomposition with a quotient projection does not increase the operator norm. -/
theorem norm_mkQL_comp_le (S : Submodule 𝕜₂ F) (f : E →SL[σ] F) :
    ‖S.mkQL.comp f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg f) S.norm_mkQL_le)

/-- Postcomposition with a quotient projection does not increase the nonnegative operator norm. -/
theorem nnnorm_mkQL_comp_le (S : Submodule 𝕜₂ F) (f : E →SL[σ] F) :
    ‖S.mkQL.comp f‖₊ ≤ ‖f‖₊ := by
  exact_mod_cast S.norm_mkQL_comp_le f

/-- If a map followed by the quotient projection by `S` has operator norm less than `c`, then each
of its values on the closed unit ball is at distance less than `c` from some vector of `S`. -/
theorem exists_mem_norm_sub_lt_of_norm_mkQL_comp_lt {S : Submodule 𝕜₂ F} {f : E →SL[σ] F} {c : ℝ}
    (h : ‖S.mkQL.comp f‖ < c) {x : E} (hx : ‖x‖ ≤ 1) : ∃ y ∈ S, ‖f x - y‖ < c := by
  have hlt : Metric.infDist (f x) (S : Set F) < c := by
    rw [← S.norm_mkQL_apply]
    exact ((S.mkQL.comp f).unit_le_opNorm x hx).trans_lt h
  simpa only [SetLike.mem_coe, dist_eq_norm] using (Metric.infDist_lt_iff ⟨0, S.zero_mem⟩).1 hlt

/-- Postcomposing with the quotient projection by a larger submodule does not increase the
operator norm: the larger quotient projection factors through the smaller one by a contraction. -/
theorem norm_mkQL_comp_le_of_le {S S' : Submodule 𝕜₂ F} (h : S ≤ S') (f : E →SL[σ] F) :
    ‖S'.mkQL.comp f‖ ≤ ‖S.mkQL.comp f‖ := by
  have hker : S ≤ S'.mkQL.ker := fun x hx ↦ (Submodule.Quotient.mk_eq_zero S').mpr (h hx)
  have heq : S'.mkQL.comp f = (S.liftQL S'.mkQL hker).comp (S.mkQL.comp f) := by
    ext x
    simp
  rw [heq]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [S.norm_liftQL]
  exact S'.norm_mkQL_le

/-- Postcomposing with the quotient projection by a larger submodule does not increase the
nonnegative operator norm. -/
theorem nnnorm_mkQL_comp_le_of_le {S S' : Submodule 𝕜₂ F} (h : S ≤ S') (f : E →SL[σ] F) :
    ‖S'.mkQL.comp f‖₊ ≤ ‖S.mkQL.comp f‖₊ := by
  exact_mod_cast norm_mkQL_comp_le_of_le h f

/-- The quotient projection has norm one when the submodule is not dense. -/
theorem norm_mkQL (S : Submodule 𝕜 E) (hS : ¬ Dense (S : Set E)) : ‖S.mkQL‖ = 1 := by
  -- Both quotient projections send a representative to its class via QuotientAddGroup.mk.
  rw [S.mkQL.norm_eq_normedAddGroupHom S.toAddSubgroup.normedMk (fun _ ↦ rfl)]
  apply S.toAddSubgroup.norm_normedMk
  intro h
  apply hS
  apply dense_iff_closure_eq.mpr
  simpa only [AddSubgroup.topologicalClosure_coe, Submodule.coe_toAddSubgroup] using h

/-- The quotient projection lifts every vector of norm less than `r` to a vector of norm less
than `r`. With `Submodule.norm_mkQL_le`, this says that it is a metric quotient map. -/
theorem ball_subset_image_mkQL_ball (S : Submodule 𝕜 E) (r : ℝ) :
    Metric.ball (0 : E ⧸ S) r ⊆ S.mkQL '' Metric.ball 0 r := by
  intro x hx
  have hx' : ‖x‖ < r := mem_ball_zero_iff.1 hx
  obtain ⟨m, rfl, hm⟩ := Submodule.Quotient.norm_mk_lt x (sub_pos.2 hx')
  exact ⟨m, mem_ball_zero_iff.2 (by linarith), by simp⟩

/-- Forgetting scalar linearity sends `S.mkQL` to `S.toAddSubgroup.normedMk`. -/
@[simp]
theorem toNormedAddGroupHom_mkQL (S : Submodule 𝕜 E) :
    S.mkQL.toNormedAddGroupHom = S.toAddSubgroup.normedMk :=
  NormedAddGroupHom.ext fun x ↦ (S.mkQL.toNormedAddGroupHom_apply x).trans rfl

/-- The quotient projection by any submodule is a normed quotient map on the underlying
seminormed additive groups. -/
theorem isQuotient_toNormedAddGroupHom_mkQL (S : Submodule 𝕜 E) :
    S.mkQL.toNormedAddGroupHom.IsQuotient := by
  rw [S.toNormedAddGroupHom_mkQL]
  exact NormedAddGroupHom.isQuotientQuotient S.toAddSubgroup

end Submodule

namespace ContinuousLinearMap

variable {𝕜 𝕜₂ 𝕜₃ E F G : Type*}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F] [NormedSpace 𝕜₃ G]
  {σ₁₂ : 𝕜 →+* 𝕜₂} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁₃ : 𝕜 →+* 𝕜₃}
/-- A map `q` is a metric surjection exactly when its underlying bounded additive map is a
normed quotient map. -/
theorem isMetricSurjection_iff_isQuotient [RingHomIsometric σ₁₂] (q : E →SL[σ₁₂] F) :
    q.IsMetricSurjection ↔ q.toNormedAddGroupHom.IsQuotient := by
  constructor
  · refine fun hq ↦ .of_norm_lift
      (NormedAddGroupHom.NormNoninc.normNoninc_iff_norm_le_one.mp ?_) ?_
    · intro x
      simpa only [toNormedAddGroupHom_apply] using hq.norm_le x
    · intro ε hε y
      simpa only [toNormedAddGroupHom_apply] using hq.norm_lift y hε
  · refine fun hq ↦ ⟨fun x ↦ ?_, fun y {_} hε ↦ ?_⟩
    · simpa only [toNormedAddGroupHom_apply] using hq.norm_le x
    · simpa only [toNormedAddGroupHom_apply] using hq.norm_lift hε y

variable [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] [RingHomIsometric σ₁₂]

/-- Precomposing a continuous semilinear map with a normed quotient map preserves the operator
norm. -/
theorem opNorm_comp_of_isQuotient (T : F →SL[σ₂₃] G) {q : E →SL[σ₁₂] F}
    (hq : q.toNormedAddGroupHom.IsQuotient) : ‖T.comp q‖ = ‖T‖ :=
  T.opNorm_comp_of_isMetricSurjection (q.isMetricSurjection_iff_isQuotient.mpr hq)

/-- Precomposing a continuous semilinear map with a normed quotient map preserves the nonnegative
operator norm. -/
theorem opNNNorm_comp_of_isQuotient [RingHomIsometric σ₂₃]
    [RingHomIsometric σ₁₃] (T : F →SL[σ₂₃] G) {q : E →SL[σ₁₂] F}
    (hq : q.toNormedAddGroupHom.IsQuotient) : ‖T.comp q‖₊ = ‖T‖₊ :=
  NNReal.eq (T.opNorm_comp_of_isQuotient hq)

end ContinuousLinearMap

namespace Submodule

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The quotient projection `S.mkQL` by any submodule is a metric surjection. -/
theorem isMetricSurjection_mkQL (S : Submodule 𝕜 E) : S.mkQL.IsMetricSurjection :=
  S.mkQL.isMetricSurjection_iff_isQuotient.mpr S.isQuotient_toNormedAddGroupHom_mkQL

end Submodule

namespace SeparationQuotient

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- Lifting a bounded semilinear map to the separation quotient of its domain preserves its
operator norm. -/
@[simp]
theorem norm_liftCLM (f : E →SL[σ₁₂] F) (hf : ∀ x y, Inseparable x y → f x = f y) :
    ‖liftCLM f hf‖ = ‖f‖ := by
  rw [ContinuousLinearMap.norm_def, ContinuousLinearMap.norm_def]
  congr 1; ext c
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h ↦ surjective_mk.forall.2 fun x ↦ ?_⟩
  · simpa only [liftCLM_mk, norm_mk] using h (mk x)
  · simpa only [liftCLM_mk, norm_mk] using h x

end SeparationQuotient

namespace Submodule.Quotient

variable {R E : Type*} [SeminormedRing R] [SeminormedAddCommGroup E]
  [Module R E] [IsBoundedSMul R E]

/-- The quotient action of a seminormed ring is contractive whenever the original action is.
The ring need not be commutative, and the submodule need not be closed. -/
instance isBoundedSMul (S : Submodule R E) : IsBoundedSMul R (E ⧸ S) :=
  .of_norm_smul_le fun r x => by
    have hbound (y : E) :
        ‖r • (Submodule.Quotient.mk y : E ⧸ S)‖ ≤ ‖r‖ * ‖y‖ :=
      (norm_mk_le S (r • y)).trans (norm_smul_le r y)
    by_cases hr : ‖r‖ = 0
    · obtain ⟨y, rfl⟩ := S.mkQ_surjective x
      simpa only [Submodule.mkQ_apply, hr, zero_mul] using hbound y
    · have hrpos : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg r) (Ne.symm hr)
      apply (div_le_iff₀' hrpos).mp
      apply QuotientAddGroup.le_norm_iff.mpr
      intro y hy
      exact (div_le_iff₀' hrpos).mpr (hy ▸ hbound y)

end Submodule.Quotient

namespace LinearMap

variable {R M ι : Type*} [SeminormedRing R] [SeminormedAddCommGroup M]
  [Module R M] [IsBoundedSMul R M] [Fintype ι]

/-- A linear map out of a quotient of a finite free module is bounded for the quotient norm of
the maximum norm. The submodule need not be closed. -/
theorem exists_bound_of_pi_quotient {N : Submodule R (ι → R)} (f : ((ι → R) ⧸ N) →ₗ[R] M) :
    ∃ C > 0, ∀ x, ‖f x‖ ≤ C * ‖x‖ := by
  classical
  set C := ∑ i, ‖(f ∘ₗ N.mkQ) (Pi.single i 1)‖ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  have hbound (a : ι → R) : ‖f (Submodule.Quotient.mk a)‖ ≤ C * ‖a‖ :=
    ((f ∘ₗ N.mkQ).norm_pi_apply_le_sum a).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg a))
  refine ⟨C, hC, fun x ↦ (div_le_iff₀' hC).mp ?_⟩
  apply QuotientAddGroup.le_norm_iff.mpr
  intro a ha
  exact (div_le_iff₀' hC).mpr (ha ▸ hbound a)

end LinearMap

public section

namespace Submodule

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The quotient norm gives a right inverse of bound `2` for a closed-subspace quotient. -/
noncomputable def quotientRightInverse (W : Submodule 𝕜 F) [IsClosed (W : Set F)] :
    W.mkQL.NonlinearRightInverse := by
  classical
  have h (z : F ⧸ W) : ∃ x : F, W.mkQL x = z ∧ ‖x‖ ≤ 2 * ‖z‖ := by
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz]⟩
    · obtain ⟨x, hx, hxn⟩ := Submodule.Quotient.norm_mk_lt z (norm_pos_iff.2 hz)
      exact ⟨x, hx, by linarith⟩
  choose lift hlift using h
  exact ⟨lift, 2, fun z ↦ (hlift z).2, fun z ↦ (hlift z).1⟩

/-- The chosen quotient lift has the public uniform bound constant two. -/
@[simp]
theorem quotientRightInverse_nnnorm (W : Submodule 𝕜 F) [IsClosed (W : Set F)] :
    W.quotientRightInverse.nnNorm = 2 := by
  simp only [quotientRightInverse]

end Submodule
