/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.LinearAlgebra.LinearIndependent.Sequence
import TauCeti.LinearAlgebra.SesquilinearForm.Separating
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Basic

/-!
# Spaces with separating dual

Let `A` be a Hausdorff ring with a continuous real module action satisfying
`(r • a) * b = r • (a * b)`. If the continuous `A`-linear functionals on a module separate
points, any continuous real module action on it satisfies `(r • a) • v = r • (a • v)`
(`SeparatingDual.isScalarTower_real`).

On any topological vector space `E` over a topological field `𝕜` with separating dual
(`SeparatingDual 𝕜 E`), Mathlib's `Algebra.IsCentral.instContinuousLinearMap` establishes that
`E →L[𝕜] E` is a central `𝕜`-algebra. Equivalently, an operator `T : E →L[𝕜] E` commutes with every
continuous linear operator on `E` if and only if it is a scalar multiple of the identity
(`ContinuousLinearMap.commute_forall_iff`). In particular this applies to every normed space over
`ℝ` or `ℂ`.

Moreover, any evaluation-like map recovering continuous linear functionals is injective
(`TauCeti.injective_of_forall_apply_eq`). When `2` is invertible in `𝕜`, a vector that a
continuous linear involution negates is normalized by a continuous functional that the involution
also negates (`SeparatingDual.exists_eq_one_and_apply_eq_neg_of_involutive`).

A basis `B` of the continuous dual whose covectors are dual to vectors `vᵢ` gives every covector
`y` the coordinates `y(vⱼ)` (`Module.Basis.repr_apply_eq_of_dual`), so `y = ∑ⱼ y(vⱼ) Bⱼ`
(`Module.Basis.sum_apply_smul_self_eq_of_dual`). When the dual separates points, the `vᵢ` span
(`Module.Basis.span_range_eq_top_of_dual`) and form a basis (`Module.Basis.ofDual`), in which every
vector `ξ` has the coordinates `Bᵢ(ξ)` (`Module.Basis.repr_ofDual_apply`), so `ξ = ∑ᵢ Bᵢ(ξ) vᵢ`
(`Module.Basis.sum_apply_smul_eq_of_dual`).

For two distinct lines in a subspace, an ambient continuous functional vanishes on the first
but not the second (`Projectivization.exists_strongDual_apply_eq_zero_and_apply_ne_zero`).
Over an infinite field, a single continuous functional is nonzero at each of finitely many
nonzero vectors (`SeparatingDual.exists_forall_apply_ne_zero`) and separates a point from each
point of a finite set avoiding it (`SeparatingDual.exists_separating_of_notMem`), and a finite
linearly independent family has continuous coordinate functionals
(`LinearIndependent.exists_strongDual_apply_sum_smul_eq`). These are the continuous counterparts
of `Module.exists_dual_forall_apply_ne_zero` and of the coordinate functionals of a basis.

The continuous dual is finite-dimensional exactly when the space is
(`SeparatingDual.finiteDimensional_strongDual_iff`). Consequently an infinite-dimensional space
carries a triangular system of continuous functionals `f n` and vectors `v m`, with
`f n (v n) = 1` and `f n (v m) = 0` for `n < m` (`TauCeti.exists_strongDual_apply_eq_ite_of_le`).
-/

public section

namespace ContinuousLinearMap

section

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [TopologicalSpace 𝕜] [TopologicalSpace E]
  [IsTopologicalRing 𝕜] [Module 𝕜 E] [SeparatingDual 𝕜 E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E]

/-- An operator on a topological vector space with separating dual commutes with every continuous
linear operator if and only if it is a scalar multiple of the identity. -/
theorem commute_forall_iff {T : E →L[𝕜] E} :
    (∀ a : E →L[𝕜] E, Commute T a) ↔ ∃ c : 𝕜, T = c • 1 := by
  have hmem : (∀ a : E →L[𝕜] E, Commute T a) ↔ T ∈ Subalgebra.center 𝕜 (E →L[𝕜] E) := by
    rw [Subalgebra.mem_center_iff]
    exact forall_congr' fun _ => by simp [Commute, SemiconjBy, eq_comm]
  rw [hmem, Algebra.IsCentral.mem_center_iff (K := 𝕜)]
  exact exists_congr fun _ => by simp [Algebra.algebraMap_eq_smul_one]

end

end ContinuousLinearMap

namespace SeparatingDual

section Real

variable {A V : Type*} [Ring A] [TopologicalSpace A] [T2Space A]
  [TopologicalSpace V] [AddCommGroup V] [Module A V] [Module ℝ V] [SeparatingDual A V]

/-- If real scaling on a Hausdorff ring commutes with right multiplication, a separating
dual transfers this associativity to the module whenever both real actions are continuous. -/
theorem isScalarTower_real [Module ℝ A] [IsScalarTower ℝ A A] [ContinuousSMul ℝ A]
    [ContinuousSMul ℝ V] : IsScalarTower ℝ A V :=
  ⟨fun r a v ↦ (eq_iff_forall_dual_eq (R := A)).2 fun f ↦ by
    simp only [map_real_smul f f.continuous, map_smul, smul_assoc]⟩

end Real

variable {𝕜 E : Type*} [Field 𝕜] [Invertible (2 : 𝕜)] [AddCommGroup E] [TopologicalSpace 𝕜]
  [TopologicalSpace E] [IsTopologicalRing 𝕜] [Module 𝕜 E] [SeparatingDual 𝕜 E]

/-- When `2` is invertible in `𝕜`, a vector `v ≠ 0` that a continuous linear involution `σ`
negates is normalized by a continuous functional `ℓ` that `σ` also negates: `ℓ v = 1` and
`ℓ ∘ σ = -ℓ`. The functional is the average `½ (ℓ₀ - ℓ₀ ∘ σ)` of any `ℓ₀` with `ℓ₀ v = 1`. -/
theorem exists_eq_one_and_apply_eq_neg_of_involutive {σ : E →L[𝕜] E}
    (hσ : Function.Involutive σ) {v : E} (hv0 : v ≠ 0) (hσv : σ v = -v) :
    ∃ ℓ : StrongDual 𝕜 E, ℓ v = 1 ∧ ∀ x, ℓ (σ x) = -ℓ x := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_eq_one (R := 𝕜) hv0
  refine ⟨(⅟2 : 𝕜) • (ℓ₀ - ℓ₀.comp σ), ?_, fun x ↦ ?_⟩
  · simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, hσv, map_neg, hℓ₀,
      sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul, invOf_mul_self]
  · simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, hσ x, smul_eq_mul, ← mul_neg,
      neg_sub]

end SeparatingDual

namespace Module.Basis

variable {R E ι : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [AddCommGroup E] [TopologicalSpace E] [Module R E] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- **The coordinates of a covector in a dual basis are its values.** If the covectors of a basis
`B` of the continuous dual are dual to the vectors `vᵢ`, the `j`-th coordinate of a covector `y` in
`B` is `y(vⱼ)`. -/
theorem repr_apply_eq_of_dual (B : Basis ι R (StrongDual R E)) {v : ι → E}
    (hB : ∀ i j, B j (v i) = if i = j then 1 else 0) (y : StrongDual R E) (j : ι) :
    B.repr y j = y (v j) := by
  conv_rhs => rw [← B.linearCombination_repr y]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, hB]

/-- **A basis of the continuous dual expands covectors.** If the covectors of a basis `B` of the
continuous dual are dual to the vectors `vᵢ`, then `∑ⱼ y(vⱼ) Bⱼ = y`. -/
theorem sum_apply_smul_self_eq_of_dual (B : Basis ι R (StrongDual R E)) {v : ι → E}
    (hB : ∀ i j, B j (v i) = if i = j then 1 else 0) (y : StrongDual R E) :
    ∑ j, y (v j) • B j = y := by
  simp only [← B.repr_apply_eq_of_dual hB, B.sum_repr]

/-- **A basis of the continuous dual expands vectors.** If continuous functionals separate points
and the covectors of a basis `B` of the continuous dual are dual to the vectors `vᵢ`, then
`∑ᵢ Bᵢ(ξ) vᵢ = ξ`. -/
theorem sum_apply_smul_eq_of_dual [SeparatingDual R E] (B : Basis ι R (StrongDual R E))
    {v : ι → E} (hB : ∀ i j, B j (v i) = if i = j then 1 else 0) (ξ : E) :
    ∑ i, B i ξ • v i = ξ := by
  -- Both sides take the same value on every covector `y = ∑ⱼ y(vⱼ) Bⱼ`.
  rw [← sub_eq_zero]
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := R) fun y ↦ ?_
  have hy := congrArg (fun z : StrongDual R E ↦ z ξ) (B.sum_apply_smul_self_eq_of_dual hB y)
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul] at hy
  simp [map_sum, mul_comm, hy]

omit [Fintype ι] in
/-- **Vectors dual to a basis of the continuous dual span.** If continuous functionals separate
points and the covectors of a basis `B` of the continuous dual are dual to the vectors `vᵢ`, the
`vᵢ` span `E`. -/
theorem span_range_eq_top_of_dual [Finite ι] [SeparatingDual R E]
    (B : Basis ι R (StrongDual R E)) {v : ι → E} (hB : ∀ i j, B j (v i) = if i = j then 1 else 0) :
    Submodule.span R (Set.range v) = ⊤ := by
  have := Fintype.ofFinite ι
  exact Submodule.eq_top_iff'.2 fun ξ ↦ B.sum_apply_smul_eq_of_dual hB ξ ▸
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [Fintype ι] in
/-- **The basis dual to a basis of the continuous dual.** If continuous functionals separate points
and the covectors of a basis `B` of the continuous dual are dual to the vectors `vᵢ`, the `vᵢ` form
a basis of `E` (`Module.Basis.coe_ofDual`). -/
noncomputable def ofDual [Finite ι] [SeparatingDual R E] (B : Basis ι R (StrongDual R E))
    {v : ι → E} (hB : ∀ i j, B j (v i) = if i = j then 1 else 0) : Basis ι R E :=
  .mk (.of_pairwise_dual_eq_zero_one v (fun i ↦ (B i : E →ₗ[R] R))
    (fun i j hij ↦ by simp [hB, Ne.symm hij]) fun i ↦ by simp [hB])
    (B.span_range_eq_top_of_dual hB).ge

omit [Fintype ι] in
/-- The vectors of the basis `Module.Basis.ofDual` are the `vᵢ`. -/
@[simp]
theorem coe_ofDual [Finite ι] [SeparatingDual R E] (B : Basis ι R (StrongDual R E)) {v : ι → E}
    (hB : ∀ i j, B j (v i) = if i = j then 1 else 0) : ⇑(B.ofDual hB) = v :=
  Basis.coe_mk _ _

omit [Fintype ι] in
/-- The coordinates of a vector `ξ` in the basis `Module.Basis.ofDual` are the values `Bᵢ(ξ)`. -/
@[simp]
theorem repr_ofDual_apply [Finite ι] [SeparatingDual R E] (B : Basis ι R (StrongDual R E))
    {v : ι → E} (hB : ∀ i j, B j (v i) = if i = j then 1 else 0) (ξ : E) (i : ι) :
    (B.ofDual hB).repr ξ i = B i ξ := by
  -- Both sides are linear in `ξ` and agree on the basis vectors `vⱼ`.
  have h : (B.ofDual hB).coord i = (B i : E →ₗ[R] R) := (B.ofDual hB).ext fun j ↦ by
    rw [coord_apply, repr_self, Finsupp.single_apply, ContinuousLinearMap.coe_coe, coe_ofDual, hB]
    exact if_congr eq_comm rfl rfl
  rw [← coord_apply, h, ContinuousLinearMap.coe_coe]

end Module.Basis

section Field

variable {𝕜 E : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [AddCommGroup E]
  [TopologicalSpace E] [Module 𝕜 E] [SeparatingDual 𝕜 E]

/-- For distinct lines in a subspace of `E`, some continuous functional on `E` vanishes on
the first line and is nonzero on the second line's representative. -/
theorem Projectivization.exists_strongDual_apply_eq_zero_and_apply_ne_zero
    {V : Submodule 𝕜 E} {p q : Projectivization 𝕜 V} (hne : p ≠ q) :
    ∃ f : StrongDual 𝕜 E, f p.rep = 0 ∧ f q.rep ≠ 0 := by
  have h : ((ContinuousLinearMap.coeLM 𝕜 (M := E) (N₃ := 𝕜)).flip.comp V.subtype).SeparatingLeft :=
    LinearMap.separatingLeft_iff_injective.mpr
      ((separatingDual_iff_injective.mp ‹SeparatingDual 𝕜 E›).comp V.subtype_injective)
  obtain ⟨f, hp, hq⟩ := h.exists_apply_eq_and_apply_eq
    (Projectivization.linearIndependent_pair_iff_ne.mpr hne) 0 1
  exact ⟨f, hp, hq.trans_ne one_ne_zero⟩

/-- Over an infinite field, some continuous linear functional is nonzero at each of finitely many
nonzero vectors. This is the continuous counterpart of `Module.exists_dual_forall_apply_ne_zero`.
-/
theorem SeparatingDual.exists_forall_apply_ne_zero [Infinite 𝕜] {ι : Type*} [Finite ι]
    (v : ι → E) (hv : ∀ i, v i ≠ 0) : ∃ f : StrongDual 𝕜 E, ∀ i, f (v i) ≠ 0 := by
  simpa using Module.Dual.exists_forall_ne_zero_of_forall_exists (K := 𝕜) (M := StrongDual 𝕜 E)
    (fun i ↦ (ContinuousLinearMap.coeLM 𝕜).flip (v i))
    fun i ↦ by simpa using exists_ne_zero (R := 𝕜) (hv i)

/-- Over an infinite field, a single continuous linear functional separates a point `p` from each
point of a finite set `s` not containing it. This is the finite-set form of
`SeparatingDual.exists_separating_of_ne`. -/
theorem SeparatingDual.exists_separating_of_notMem [Infinite 𝕜] {s : Set E} (hs : s.Finite)
    {p : E} (hp : p ∉ s) : ∃ f : StrongDual 𝕜 E, ∀ x ∈ s, f x ≠ f p := by
  have := hs.to_subtype
  obtain ⟨f, hf⟩ := SeparatingDual.exists_forall_apply_ne_zero (𝕜 := 𝕜)
    (fun x : s ↦ (x : E) - p) fun x ↦ sub_ne_zero.2 fun h ↦ hp (h ▸ x.property)
  exact ⟨f, fun x hx ↦ sub_ne_zero.1 (by simpa using hf ⟨x, hx⟩)⟩

/-- A finite linearly independent family in a space with separating dual has continuous
coordinate functionals: `ℓ i (∑ j, c j • b j) = c i` for all coefficients `c`. -/
theorem LinearIndependent.exists_strongDual_apply_sum_smul_eq {ι : Type*} [Fintype ι]
    {b : ι → E} (hb : LinearIndependent 𝕜 b) :
    ∃ ℓ : ι → StrongDual 𝕜 E, ∀ i (c : ι → 𝕜), ℓ i (∑ j, c j • b j) = c i := by
  have hsurj := SeparatingDual.dualMap_surjective_iff.2
    (linearIndependent_iff_injective_fintypeLinearCombination.1 hb)
  choose ℓ hℓ using fun i ↦ hsurj (LinearMap.proj i)
  refine ⟨ℓ, fun i c ↦ ?_⟩
  simpa [Fintype.linearCombination_apply] using LinearMap.congr_fun (hℓ i) c

/-- In a space with separating dual, the continuous dual is finite-dimensional exactly when the
space is: the space embeds in the algebraic dual of its continuous dual. -/
theorem SeparatingDual.finiteDimensional_strongDual_iff :
    FiniteDimensional 𝕜 (StrongDual 𝕜 E) ↔ FiniteDimensional 𝕜 E :=
  ⟨fun _ ↦ .of_injective _ (separatingDual_iff_injective.mp ‹SeparatingDual 𝕜 E›),
    fun _ ↦ ContinuousLinearMap.finiteDimensional⟩

variable (𝕜 E) in
/-- An infinite-dimensional space with separating dual carries a **triangular system**:
continuous functionals `f n` and vectors `v m` with `f n (v n) = 1` and `f n (v m) = 0` for
`n < m`. -/
theorem TauCeti.exists_strongDual_apply_eq_ite_of_le (hE : ¬FiniteDimensional 𝕜 E) :
    ∃ (f : ℕ → StrongDual 𝕜 E) (v : ℕ → E),
      ∀ ⦃n m : ℕ⦄, n ≤ m → f n (v m) = if n = m then 1 else 0 := by
  -- The dual is infinite-dimensional, so it contains a linearly independent sequence.
  obtain ⟨f, hf⟩ := Module.exists_linearIndependent_nat_of_not_finite
    (mt SeparatingDual.finiteDimensional_strongDual_iff.1 hE)
  -- The first `m + 1` functionals take independent values, so `v m` can be chosen for each `m`.
  have key (m : ℕ) : ∃ v : E, ∀ i : Fin (m + 1), f i v = if (i : ℕ) = m then 1 else 0 := by
    obtain ⟨v, hv⟩ := (hf.comp (Fin.val : Fin (m + 1) → ℕ)
      Fin.val_injective).continuousLinearMap_pi_surjective fun i ↦ if (i : ℕ) = m then 1 else 0
    exact ⟨v, fun i ↦ by simpa using congrFun hv i⟩
  choose v hv using key
  exact ⟨f, v, fun n m hnm ↦ hv m ⟨n, Nat.lt_succ_of_le hnm⟩⟩

end Field

namespace TauCeti

/-- Any map `ev : E → H` into a family of `𝕜`-valued functions on `G` that recovers every
`φ : StrongDual 𝕜 E` along some map `p : StrongDual 𝕜 E → G` is injective when continuous
functionals separate points of `E`. -/
theorem injective_of_forall_apply_eq {𝕜 E G H : Type*} [Ring 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatingDual 𝕜 E] [FunLike H G 𝕜]
    {ev : E → H} {p : StrongDual 𝕜 E → G}
    (hev : ∀ x (φ : StrongDual 𝕜 E), ev x (p φ) = φ x) :
    Function.Injective ev := fun x y hxy ↦
  (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun φ ↦ by
    rw [← hev x φ, ← hev y φ, hxy]

end TauCeti
