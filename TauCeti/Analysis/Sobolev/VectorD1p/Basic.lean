/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Sobolev.WeakDeriv.Closed
import TauCeti.Analysis.Sobolev.WeakDeriv.Connected
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The homogeneous Sobolev space `D^{1,p}(Ω; V)` of vector-valued functions

Let `V` be a real Banach space, let `Ω` be an open subset of the finite-dimensional space `E`, and
let `1 ≤ q, p ≤ ∞`. This file defines the space

`D^{1,p}(Ω; V) = {u ∈ L^q(Ω; V) : ∇u ∈ Lᵖ(Ω; E →L[ℝ] V)}`, with norm `‖u‖_q + ‖∇u‖_p`,

where `∇u` is the weak Fréchet derivative (`TauCeti.VectorD1p`). For `V` finite-dimensional, `n` the
dimension of `E`, `Ω = E` and `q = p⋆` the Sobolev conjugate of `p`, `1/p⋆ + 1/n = 1/p`, it is the
homogeneous Sobolev space `\dot W^{1,p}(E; V)`. On `ℝ⁴`, `p = 2` and `q = 4` give
`\dot H^1(ℝ⁴; V) = {u ∈ L⁴ : ∇u ∈ L²}`, the space of connection potentials of finite energy, with
the norm that is invariant under `u ↦ λ u(λ ·)`. The norm of the derivative is taken for the
operator norm on `E →L[ℝ] V`; for finite-dimensional `V` this is equivalent to any other norm on
the derivatives, such as `(∑ᵢ |∂ᵢ u|²)^{1/2}`.

The two exponents are independent here: the space is complete for every pair `(q, p)`
(`TauCeti.VectorD1p.instCompleteSpace`), because weak differentiability is a closed relation between
`L^q` and `Lᵖ` (`TauCeti.isClosed_setOf_hasWeakFDerivOn`). The consequences of the Sobolev relation
are in `TauCeti.Analysis.Sobolev.VectorD1p.Embedding`.

The functions are classes for the restriction of `μ` to `Ω`. For `Ω = ⊤` this restriction is equal
to `μ`, but not by definition, and `TauCeti.VectorD1p.valueTopL` and
`TauCeti.VectorD1p.weakFDerivTopL` are the function and its weak derivative as classes for `μ`.

The definition does not mention a basis of `V`. A continuous linear map `L : V →L[ℝ] W` acts by
postcomposition (`ContinuousLinearMap.compVectorD1pL`), and a basis of a finite-dimensional `V`
identifies `D^{1,p}(Ω; V)` with the product of `dim V` copies of the scalar space
(`Module.Basis.vectorD1pCoordinatesEquiv`), so the componentwise definition gives the same space
in every basis.

## Main declarations

* `TauCeti.VectorD1p`: the space; `TauCeti.VectorD1p.valueL` and `TauCeti.VectorD1p.weakFDerivL`:
  the function in `L^q` and its weak derivative in `Lᵖ`; `TauCeti.VectorD1p.valueTopL` and
  `TauCeti.VectorD1p.weakFDerivTopL`: the same on the whole space, for the unrestricted measure.
* `TauCeti.VectorD1p.mk`, `TauCeti.VectorD1p.ext` and `TauCeti.VectorD1p.mem_range_valueL_iff`:
  construction from a function and a weak derivative, and extensionality in the function.
* `TauCeti.VectorD1p.weakFDerivL_injective`: on the whole space, for `q ≠ ∞`, the weak
  derivative determines the function.
* `TauCeti.VectorD1p.ofTestFunctionₗ`: the test functions inside the space.
* `ContinuousLinearMap.compVectorD1pL`: postcomposition with a continuous linear map.
* `Module.Basis.vectorD1pCoordinatesEquiv`: the coordinates in a basis of `V`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Topology

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)]

section FiniteMeasureOnCompacts

variable [IsFiniteMeasureOnCompacts μ]

/-! ### The space -/

variable (μ Ω V q p) in
/-- The closed subspace of `L^q(Ω; V) × Lᵖ(Ω; E →L[ℝ] V)`, with norm `‖u‖_q + ‖D‖_p`, of the pairs
`(u, D)` such that `D` is the weak derivative of `u`. -/
def vectorD1pSubmodule :
    ClosedSubmodule ℝ (WithLp 1 (Lp V q (μ.restrict Ω) × Lp (E →L[ℝ] V) p (μ.restrict Ω))) where
  carrier := {z | HasWeakFDerivOn μ Ω z.fst z.snd}
  zero_mem' := by
    exact (hasWeakFDerivOn_zero.congr_ae (Lp.coeFn_zero V q (μ.restrict Ω)).symm).congr_ae_deriv
      (Lp.coeFn_zero (E →L[ℝ] V) p (μ.restrict Ω)).symm
  add_mem' {z w} hz hw :=
    ((HasWeakFDerivOn.add hz hw).congr_ae (Lp.coeFn_add z.fst w.fst).symm).congr_ae_deriv
      (Lp.coeFn_add z.snd w.snd).symm
  smul_mem' c z hz :=
    ((HasWeakFDerivOn.const_smul hz c).congr_ae (Lp.coeFn_smul c z.fst).symm).congr_ae_deriv
      (Lp.coeFn_smul c z.snd).symm
  isClosed' := (isClosed_setOf_hasWeakFDerivOn Ω).preimage (WithLp.prod_continuous_ofLp 1 _ _)

/-- A pair `(u, D)` lies in `vectorD1pSubmodule` exactly when `D` is the weak derivative of `u`. -/
@[simp]
theorem mem_vectorD1pSubmodule_iff
    {z : WithLp 1 (Lp V q (μ.restrict Ω) × Lp (E →L[ℝ] V) p (μ.restrict Ω))} :
    z ∈ vectorD1pSubmodule μ Ω V q p ↔ HasWeakFDerivOn μ Ω z.fst z.snd :=
  (Iff.rfl)

variable (μ Ω V q p) in
/-- **The homogeneous Sobolev space `D^{1,p}(Ω; V)`** of the functions `u ∈ L^q(Ω; V)` with a weak
derivative `∇u ∈ Lᵖ(Ω; E →L[ℝ] V)`, with norm `‖u‖_q + ‖∇u‖_p`. For `q` the Sobolev conjugate of
`p` and `Ω = ⊤` it is `\dot W^{1,p}(E; V)`; in dimension four, `VectorD1p volume ⊤ V 4 2` is
`\dot H^1(ℝ⁴; V)`. -/
@[expose] def VectorD1p : Type _ := (vectorD1pSubmodule μ Ω V q p).toSubmodule

namespace VectorD1p

/-- The norm `‖u‖_q + ‖∇u‖_p` of `D^{1,p}(Ω; V)` (`TauCeti.VectorD1p.norm_eq`). -/
instance instNormedAddCommGroup : NormedAddCommGroup (VectorD1p μ Ω V q p) :=
  inferInstanceAs (NormedAddCommGroup (vectorD1pSubmodule μ Ω V q p).toSubmodule)

/-- `D^{1,p}(Ω; V)` is a real normed space. -/
instance instNormedSpace : NormedSpace ℝ (VectorD1p μ Ω V q p) :=
  inferInstanceAs (NormedSpace ℝ (vectorD1pSubmodule μ Ω V q p).toSubmodule)

/-- `D^{1,p}(Ω; V)` is a Banach space. -/
instance instCompleteSpace : CompleteSpace (VectorD1p μ Ω V q p) :=
  (vectorD1pSubmodule μ Ω V q p).isClosed.completeSpace_coe

variable (μ Ω V q p) in
/-- The function in `L^q(Ω; V)` underlying an element of `D^{1,p}(Ω; V)`. -/
def valueL : VectorD1p μ Ω V q p →L[ℝ] Lp V q (μ.restrict Ω) :=
  (WithLp.fstL 1 ℝ _ _).comp (vectorD1pSubmodule μ Ω V q p).toSubmodule.subtypeL

variable (μ Ω V q p) in
/-- The weak derivative in `Lᵖ(Ω; E →L[ℝ] V)` of an element of `D^{1,p}(Ω; V)`. -/
def weakFDerivL : VectorD1p μ Ω V q p →L[ℝ] Lp (E →L[ℝ] V) p (μ.restrict Ω) :=
  (WithLp.sndL 1 ℝ _ _).comp (vectorD1pSubmodule μ Ω V q p).toSubmodule.subtypeL

private theorem valueL_eq_fst (u : VectorD1p μ Ω V q p) : valueL μ Ω V q p u = u.val.fst := (rfl)

private theorem weakFDerivL_eq_snd (u : VectorD1p μ Ω V q p) :
    weakFDerivL μ Ω V q p u = u.val.snd :=
  (rfl)

/-- `weakFDerivL u` is the weak derivative of `valueL u`. -/
theorem hasWeakFDerivOn (u : VectorD1p μ Ω V q p) :
    HasWeakFDerivOn μ Ω (valueL μ Ω V q p u) (weakFDerivL μ Ω V q p u) := by
  rw [valueL_eq_fst, weakFDerivL_eq_snd]
  exact u.property

/-- The element of `D^{1,p}(Ω; V)` with function `f ∈ L^q` and weak derivative `D ∈ Lᵖ`. -/
def mk (f : Lp V q (μ.restrict Ω)) (D : Lp (E →L[ℝ] V) p (μ.restrict Ω))
    (h : HasWeakFDerivOn μ Ω f D) :
    VectorD1p μ Ω V q p :=
  ⟨WithLp.toLp 1 (f, D), h⟩

@[simp]
theorem valueL_mk (f : Lp V q (μ.restrict Ω)) (D : Lp (E →L[ℝ] V) p (μ.restrict Ω))
    (h : HasWeakFDerivOn μ Ω f D) :
    valueL μ Ω V q p (mk f D h) = f := (rfl)

@[simp]
theorem weakFDerivL_mk (f : Lp V q (μ.restrict Ω)) (D : Lp (E →L[ℝ] V) p (μ.restrict Ω))
    (h : HasWeakFDerivOn μ Ω f D) :
    weakFDerivL μ Ω V q p (mk f D h) = D := (rfl)

/-- An element of `D^{1,p}(Ω; V)` is determined by its function, since weak derivatives are
unique. -/
@[ext]
theorem ext {u v : VectorD1p μ Ω V q p} (h : valueL μ Ω V q p u = valueL μ Ω V q p v) : u = v := by
  have hD : weakFDerivL μ Ω V q p u = weakFDerivL μ Ω V q p v :=
    Lp.ext ((hasWeakFDerivOn u).ae_eq (h ▸ hasWeakFDerivOn v))
  rw [valueL_eq_fst, valueL_eq_fst] at h
  rw [weakFDerivL_eq_snd, weakFDerivL_eq_snd] at hD
  exact Subtype.ext (WithLp.ofLp_injective 1 (Prod.ext h hD))

theorem valueL_injective : Function.Injective (valueL μ Ω V q p) := fun _ _ ↦ ext

/-- The norm of `D^{1,p}(Ω; V)` is `‖u‖_q + ‖∇u‖_p`. -/
theorem norm_eq (u : VectorD1p μ Ω V q p) :
    ‖u‖ = ‖valueL μ Ω V q p u‖ + ‖weakFDerivL μ Ω V q p u‖ := by
  rw [valueL_eq_fst, weakFDerivL_eq_snd]
  exact WithLp.prod_norm_eq_of_L1 u.val

theorem norm_valueL_le (u : VectorD1p μ Ω V q p) : ‖valueL μ Ω V q p u‖ ≤ ‖u‖ := by
  rw [norm_eq]
  exact le_add_of_nonneg_right (norm_nonneg _)

theorem norm_weakFDerivL_le (u : VectorD1p μ Ω V q p) : ‖weakFDerivL μ Ω V q p u‖ ≤ ‖u‖ := by
  rw [norm_eq]
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- A function `f ∈ L^q(Ω; V)` belongs to `D^{1,p}(Ω; V)` exactly when it has a weak derivative in
`Lᵖ`. -/
theorem mem_range_valueL_iff {f : Lp V q (μ.restrict Ω)} :
    f ∈ Set.range (valueL μ Ω V q p) ↔
      ∃ D : E → E →L[ℝ] V, MemLp D p (μ.restrict Ω) ∧ HasWeakFDerivOn μ Ω f D := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, Lp.memLp _, hasWeakFDerivOn u⟩
  · rintro ⟨D, hD, h⟩
    exact ⟨mk f (hD.toLp D) (h.congr_ae_deriv hD.coeFn_toLp.symm),
      valueL_mk _ _ _⟩

/-! ### Postcomposition with a continuous linear map -/

variable (μ Ω q p) in
/-- **Postcomposition** `u ↦ L ∘ u` with a continuous linear map `L : V →L[ℝ] W`, as a continuous
linear map `D^{1,p}(Ω; V) →L[ℝ] D^{1,p}(Ω; W)`. -/
def _root_.ContinuousLinearMap.compVectorD1pL (L : V →L[ℝ] W) :
    VectorD1p μ Ω V q p →L[ℝ] VectorD1p μ Ω W q p :=
  LinearMap.mkContinuous
    { toFun u := mk (L.compLp (valueL μ Ω V q p u))
        ((ContinuousLinearMap.compL ℝ E V W L).compLp (weakFDerivL μ Ω V q p u))
        ((((hasWeakFDerivOn u).clm_comp L).congr_ae
          (Filter.EventuallyEq.symm (L.coeFn_compLp _))).congr_ae_deriv
            (Filter.EventuallyEq.symm ((ContinuousLinearMap.compL ℝ E V W L).coeFn_compLp _)))
      map_add' u v := ext <| by
        simp only [valueL_mk, map_add, ← L.compLpL_apply]
      map_smul' c u := ext <| by
        simp only [valueL_mk, map_smul, ← L.compLpL_apply, RingHom.id_apply] }
    ‖L‖ fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_eq, valueL_mk, weakFDerivL_mk, norm_eq u, mul_add]
      gcongr
      · exact L.norm_compLp_le _
      · refine (ContinuousLinearMap.norm_compLp_le _ _).trans ?_
        gcongr
        exact ContinuousLinearMap.norm_compL_apply_le L

@[simp]
theorem _root_.ContinuousLinearMap.valueL_compVectorD1pL (L : V →L[ℝ] W) (u : VectorD1p μ Ω V q p) :
    valueL μ Ω W q p (L.compVectorD1pL μ Ω q p u) = L.compLp (valueL μ Ω V q p u) := (rfl)

@[simp]
theorem _root_.ContinuousLinearMap.weakFDerivL_compVectorD1pL (L : V →L[ℝ] W)
    (u : VectorD1p μ Ω V q p) :
    weakFDerivL μ Ω W q p (L.compVectorD1pL μ Ω q p u) =
      (ContinuousLinearMap.compL ℝ E V W L).compLp (weakFDerivL μ Ω V q p u) := (rfl)

/-- Postcomposition with `L` has norm at most `‖L‖`. -/
theorem _root_.ContinuousLinearMap.norm_compVectorD1pL_le (L : V →L[ℝ] W) :
    ‖L.compVectorD1pL μ Ω q p‖ ≤ ‖L‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _

@[simp]
theorem _root_.ContinuousLinearMap.id_compVectorD1pL :
    (ContinuousLinearMap.id ℝ V).compVectorD1pL μ Ω q p = ContinuousLinearMap.id ℝ _ := by
  ext u : 2
  rw [ContinuousLinearMap.valueL_compVectorD1pL, ContinuousLinearMap.id_apply]
  exact ContinuousLinearMap.id_compLp _

@[simp]
theorem _root_.ContinuousLinearMap.zero_compVectorD1pL :
    (0 : V →L[ℝ] W).compVectorD1pL μ Ω q p = 0 := by
  ext u : 2
  rw [ContinuousLinearMap.valueL_compVectorD1pL, ContinuousLinearMap.zero_compLp, zero_apply,
    map_zero]

/-- `L ↦ L ∘ u` is additive in `L`. -/
theorem _root_.ContinuousLinearMap.add_compVectorD1pL (L M : V →L[ℝ] W) :
    (L + M).compVectorD1pL μ Ω q p = L.compVectorD1pL μ Ω q p + M.compVectorD1pL μ Ω q p := by
  ext u : 2
  simp only [ContinuousLinearMap.valueL_compVectorD1pL, add_apply, map_add,
    ContinuousLinearMap.add_compLp]

/-- `L ↦ L ∘ u` is homogeneous in `L`. -/
theorem _root_.ContinuousLinearMap.smul_compVectorD1pL (c : ℝ) (L : V →L[ℝ] W) :
    (c • L).compVectorD1pL μ Ω q p = c • L.compVectorD1pL μ Ω q p := by
  ext u : 2
  simp only [ContinuousLinearMap.valueL_compVectorD1pL, smul_apply, map_smul,
    ContinuousLinearMap.smul_compLp]

@[simp]
theorem _root_.ContinuousLinearMap.compVectorD1pL_compVectorD1pL {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (M : W →L[ℝ] X) (L : V →L[ℝ] W) (u : VectorD1p μ Ω V q p) :
    M.compVectorD1pL μ Ω q p (L.compVectorD1pL μ Ω q p u) =
      (M.comp L).compVectorD1pL μ Ω q p u := by
  refine ext ?_
  simp only [ContinuousLinearMap.valueL_compVectorD1pL]
  exact M.compLp_compLp L _

/-- Postcomposition with `M ∘ L` is postcomposition with `L` followed by postcomposition with
`M`. -/
theorem _root_.ContinuousLinearMap.comp_compVectorD1pL {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (M : W →L[ℝ] X) (L : V →L[ℝ] W) :
    (M.comp L).compVectorD1pL μ Ω q p =
      (M.compVectorD1pL μ Ω q p).comp (L.compVectorD1pL μ Ω q p) :=
  ContinuousLinearMap.ext fun u ↦ (M.compVectorD1pL_compVectorD1pL L u).symm

/-! ### Coordinates -/

section Coordinates

variable [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]

/-- A function with values in a finite-dimensional space is the sum of its coordinates times the
basis vectors. -/
theorem _root_.Module.Basis.sum_compVectorD1pL_toSpanSingleton_coord (b : Module.Basis ι ℝ V)
    (u : VectorD1p μ Ω V q p) :
    ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compVectorD1pL μ Ω q p
      ((b.coord i).toContinuousLinearMap.compVectorD1pL μ Ω q p u) = u := by
  refine ext ?_
  simp only [map_sum, ContinuousLinearMap.valueL_compVectorD1pL]
  exact (eq_sum_basis_compLpL b (valueL μ Ω V q p u)).symm

/-- **Coordinates.** A basis `b` of `V` identifies `D^{1,p}(Ω; V)` with the product of copies of
the scalar space `D^{1,p}(Ω; ℝ)`: a function is sent to its coordinates, and `(uᵢ)` to
`∑ᵢ uᵢ • bᵢ`. -/
def _root_.Module.Basis.vectorD1pCoordinatesEquiv (b : Module.Basis ι ℝ V) :
    VectorD1p μ Ω V q p ≃L[ℝ] (ι → VectorD1p μ Ω ℝ q p) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.pi fun i ↦ (b.coord i).toContinuousLinearMap.compVectorD1pL μ Ω q p)
    (∑ i, ((ContinuousLinearMap.toSpanSingleton ℝ (b i)).compVectorD1pL μ Ω q p).comp
      (ContinuousLinearMap.proj i))
    (ContinuousLinearMap.ext fun w ↦ funext fun j ↦ by
      classical
      have h (i : ι) : (b.coord j).toContinuousLinearMap.comp
          (ContinuousLinearMap.toSpanSingleton ℝ (b i)) =
            if i = j then ContinuousLinearMap.id ℝ ℝ else 0 := by
        ext
        by_cases hij : i = j <;> simp [hij]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply, sum_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply, map_sum,
        ContinuousLinearMap.compVectorD1pL_compVectorD1pL, h]
      rw [Finset.sum_eq_single j
          (fun i _ hij ↦ by
            rw [ite_eq_right hij, ContinuousLinearMap.zero_compVectorD1pL, zero_apply]) (by simp),
        ite_eq_left rfl, ContinuousLinearMap.id_compVectorD1pL, ContinuousLinearMap.id_apply])
    (ContinuousLinearMap.ext fun u ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply, sum_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply] using
        b.sum_compVectorD1pL_toSpanSingleton_coord u)

@[simp]
theorem _root_.Module.Basis.vectorD1pCoordinatesEquiv_apply (b : Module.Basis ι ℝ V)
    (u : VectorD1p μ Ω V q p) (i : ι) :
    b.vectorD1pCoordinatesEquiv u i =
      (b.coord i).toContinuousLinearMap.compVectorD1pL μ Ω q p u := (rfl)

@[simp]
theorem _root_.Module.Basis.vectorD1pCoordinatesEquiv_symm_apply (b : Module.Basis ι ℝ V)
    (u : ι → VectorD1p μ Ω ℝ q p) :
    b.vectorD1pCoordinatesEquiv.symm u =
      ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compVectorD1pL μ Ω q p (u i) := by
  simp [Module.Basis.vectorD1pCoordinatesEquiv]

end Coordinates

/-! ### The whole space -/

section Top

variable (μ V q p) in
/-- The function underlying an element of `D^{1,p}(E; V)`, as an element of `L^q` for `μ` itself.
It has the same representatives as `valueL` (`TauCeti.VectorD1p.coeFn_valueTopL`), which lands in
`L^q` for the restriction `μ.restrict ⊤`. -/
def valueTopL : VectorD1p μ ⊤ V q p →L[ℝ] Lp V q μ :=
  (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).toLinearIsometry.toContinuousLinearMap.comp
    (valueL μ ⊤ V q p)

variable (μ V q p) in
/-- The weak derivative of an element of `D^{1,p}(E; V)`, as an element of `Lᵖ` for `μ` itself. It
has the same representatives as `weakFDerivL` (`TauCeti.VectorD1p.coeFn_weakFDerivTopL`). -/
def weakFDerivTopL : VectorD1p μ ⊤ V q p →L[ℝ] Lp (E →L[ℝ] V) p μ :=
  (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).toLinearIsometry.toContinuousLinearMap.comp
    (weakFDerivL μ ⊤ V q p)

theorem coeFn_valueTopL (u : VectorD1p μ ⊤ V q p) :
    ⇑(valueTopL μ V q p u) = valueL μ ⊤ V q p u :=
  funext (coeFn_castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ) _)

theorem coeFn_weakFDerivTopL (u : VectorD1p μ ⊤ V q p) :
    ⇑(weakFDerivTopL μ V q p u) = weakFDerivL μ ⊤ V q p u :=
  funext (coeFn_castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ) _)

theorem norm_valueTopL (u : VectorD1p μ ⊤ V q p) :
    ‖valueTopL μ V q p u‖ = ‖valueL μ ⊤ V q p u‖ :=
  LinearIsometryEquiv.norm_map _ _

theorem norm_weakFDerivTopL (u : VectorD1p μ ⊤ V q p) :
    ‖weakFDerivTopL μ V q p u‖ = ‖weakFDerivL μ ⊤ V q p u‖ :=
  LinearIsometryEquiv.norm_map _ _

/-- `weakFDerivTopL u` is the weak derivative of `valueTopL u`. -/
theorem hasWeakFDerivOn_top (u : VectorD1p μ ⊤ V q p) :
    HasWeakFDerivOn μ ⊤ (valueTopL μ V q p u) (weakFDerivTopL μ V q p u) := by
  rw [coeFn_valueTopL, coeFn_weakFDerivTopL]
  exact hasWeakFDerivOn u

theorem valueTopL_injective : Function.Injective (valueTopL μ V q p) :=
  (LinearIsometryEquiv.injective _).comp valueL_injective

/-- A function `f ∈ L^q(E; V)` belongs to `D^{1,p}(E; V)` exactly when it has a weak derivative in
`Lᵖ`. This is `TauCeti.VectorD1p.mem_range_valueL_iff` for the unrestricted measure. -/
theorem mem_range_valueTopL_iff {f : Lp V q μ} :
    f ∈ Set.range (valueTopL μ V q p) ↔
      ∃ D : E → E →L[ℝ] V, MemLp D p μ ∧ HasWeakFDerivOn μ ⊤ f D := by
  have hμ := Measure.restrict_coe_opens_top μ
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, Lp.memLp _, hasWeakFDerivOn_top u⟩
  · rintro ⟨D, hD, h⟩
    have hf : ⇑(castLpₗᵢ (𝕜 := ℝ) hμ.symm f) = f := funext (coeFn_castLpₗᵢ (𝕜 := ℝ) hμ.symm f)
    obtain ⟨u, hu⟩ := mem_range_valueL_iff.2 ⟨D, by rwa [hμ], hf.symm ▸ h⟩
    refine ⟨u, Lp.ext (.of_eq ?_)⟩
    rw [coeFn_valueTopL, hu, hf]

@[simp]
theorem _root_.ContinuousLinearMap.valueTopL_compVectorD1pL (L : V →L[ℝ] W)
    (u : VectorD1p μ ⊤ V q p) :
    valueTopL μ W q p (L.compVectorD1pL μ ⊤ q p u) = L.compLp (valueTopL μ V q p u) := by
  refine Lp.ext ?_
  rw [coeFn_valueTopL, ContinuousLinearMap.valueL_compVectorD1pL]
  filter_upwards [L.coeFn_compLp (valueTopL μ V q p u),
    Measure.ae_le_ae_restrict_coe_opens_top (L.coeFn_compLp (valueL μ ⊤ V q p u))] with x h₁ h₂
  rw [h₁, h₂, coeFn_valueTopL]

@[simp]
theorem _root_.ContinuousLinearMap.weakFDerivTopL_compVectorD1pL (L : V →L[ℝ] W)
    (u : VectorD1p μ ⊤ V q p) :
    weakFDerivTopL μ W q p (L.compVectorD1pL μ ⊤ q p u) =
      (ContinuousLinearMap.compL ℝ E V W L).compLp (weakFDerivTopL μ V q p u) := by
  refine Lp.ext ?_
  rw [coeFn_weakFDerivTopL, ContinuousLinearMap.weakFDerivL_compVectorD1pL]
  filter_upwards [(ContinuousLinearMap.compL ℝ E V W L).coeFn_compLp (weakFDerivTopL μ V q p u),
    Measure.ae_le_ae_restrict_coe_opens_top
      ((ContinuousLinearMap.compL ℝ E V W L).coeFn_compLp (weakFDerivL μ ⊤ V q p u))] with x h₁ h₂
  rw [h₁, h₂, coeFn_weakFDerivTopL]

end Top

end VectorD1p

end FiniteMeasureOnCompacts

namespace VectorD1p

variable [μ.IsAddHaarMeasure]

/-! ### The weak derivative determines the function -/

/-- **An element of `D^{1,p}(E; V)` is determined by its weak derivative** when `E ≠ 0` and
`q ≠ ∞`: a function with weak derivative zero is constant, and the only constant in `L^q` of the
infinite measure `μ` is zero. For `q = ∞` the constants belong to the space, and so they do for a
domain of finite measure. -/
theorem weakFDerivL_injective [Nontrivial E] (hq : q ≠ ∞) :
    Function.Injective (weakFDerivL μ ⊤ V q p) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ valueTopL_injective ?_
  have h0 : HasWeakFDerivOn μ ⊤ (valueTopL μ V q p u) 0 := by
    rw [coeFn_valueTopL]
    exact (hasWeakFDerivOn u).congr_ae_deriv (hu ▸ Lp.coeFn_zero _ _ _)
  rw [map_zero]
  exact (Lp.eq_zero_iff_ae_eq_zero).2 (h0.ae_eq_zero_of_memLp hq (Lp.memLp _))

/-! ### Test functions -/

variable (μ Ω V q p) in
/-- The test functions `C_c^∞(Ω; V)` inside `D^{1,p}(Ω; V)`. -/
def ofTestFunctionₗ : 𝓓(Ω, V) →ₗ[ℝ] VectorD1p μ Ω V q p where
  toFun φ := mk (TestFunction.ambientToLp ℝ q (μ.restrict Ω) φ)
    (TestFunction.ambientToLp ℝ p (μ.restrict Ω) (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))
    (((TestFunction.hasWeakFDerivOn_ambientToLp (p := q) (ν := μ) le_top φ).congr_ae <|
      Filter.EventuallyEq.trans (ae_restrict_of_ae (TestFunction.coeFn_ambientToLp φ))
        (Filter.EventuallyEq.symm (TestFunction.coeFn_ambientToLp φ))).congr_ae_deriv <|
      Filter.EventuallyEq.trans (ae_restrict_of_ae (TestFunction.coeFn_ambientToLp (p := q) _))
        (Filter.EventuallyEq.symm (TestFunction.coeFn_ambientToLp _)))
  map_add' φ ψ := ext <| by simp only [valueL_mk, map_add]
  map_smul' c φ := ext <| by simp only [valueL_mk, map_smul, RingHom.id_apply]

/-- The function of a test function `φ` is the class of `φ`. -/
@[simp]
theorem valueL_ofTestFunctionₗ (φ : 𝓓(Ω, V)) :
    valueL μ Ω V q p (ofTestFunctionₗ μ Ω V q p φ) =
      TestFunction.ambientToLp ℝ q (μ.restrict Ω) φ := (rfl)

/-- The weak derivative of a test function `φ` is the class of its derivative. -/
@[simp]
theorem weakFDerivL_ofTestFunctionₗ (φ : 𝓓(Ω, V)) :
    weakFDerivL μ Ω V q p (ofTestFunctionₗ μ Ω V q p φ) =
      TestFunction.ambientToLp ℝ p (μ.restrict Ω) (TestFunction.fderivCLM ℝ ⊤ ⊤ φ) := (rfl)

/-- On the whole space, the function of a test function `φ` is the class of `φ` for the
unrestricted measure. -/
@[simp]
theorem valueTopL_ofTestFunctionₗ (φ : 𝓓((⊤ : Opens E), V)) :
    valueTopL μ V q p (ofTestFunctionₗ μ ⊤ V q p φ) = TestFunction.ambientToLp ℝ q μ φ := by
  refine Lp.ext ?_
  rw [coeFn_valueTopL, valueL_ofTestFunctionₗ]
  exact Filter.EventuallyEq.trans
    (Measure.ae_le_ae_restrict_coe_opens_top (TestFunction.coeFn_ambientToLp φ))
    (TestFunction.coeFn_ambientToLp φ).symm

/-- On the whole space, the weak derivative of a test function `φ` is the class of its derivative
for the unrestricted measure. -/
@[simp]
theorem weakFDerivTopL_ofTestFunctionₗ (φ : 𝓓((⊤ : Opens E), V)) :
    weakFDerivTopL μ V q p (ofTestFunctionₗ μ ⊤ V q p φ) =
      TestFunction.ambientToLp ℝ p μ (TestFunction.fderivCLM ℝ ⊤ ⊤ φ) := by
  refine Lp.ext ?_
  rw [coeFn_weakFDerivTopL, weakFDerivL_ofTestFunctionₗ]
  exact Filter.EventuallyEq.trans
    (Measure.ae_le_ae_restrict_coe_opens_top (TestFunction.coeFn_ambientToLp _))
    (TestFunction.coeFn_ambientToLp _).symm

/-- Postcomposition acts on test functions by postcomposition. -/
@[simp]
theorem _root_.ContinuousLinearMap.compVectorD1pL_ofTestFunctionₗ (L : V →L[ℝ] W) (φ : 𝓓(Ω, V)) :
    L.compVectorD1pL μ Ω q p (ofTestFunctionₗ μ Ω V q p φ) =
      ofTestFunctionₗ μ Ω W q p (TestFunction.postcompCLM L φ) := by
  refine ext (Lp.ext ?_)
  simp only [ContinuousLinearMap.valueL_compVectorD1pL, valueL_ofTestFunctionₗ]
  filter_upwards [L.coeFn_compLp (TestFunction.ambientToLp ℝ q (μ.restrict Ω) φ),
    TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := μ.restrict Ω) φ,
    TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := μ.restrict Ω)
      (TestFunction.postcompCLM L φ)] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, TestFunction.postcompCLM_apply, Function.comp_apply]

end VectorD1p

end TauCeti
