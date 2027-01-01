/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.LocallyConvex.Polar
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.Span

/-!
# Finite-dimensional normed spaces

Over a complete nontrivially normed field every linear functional on a finite-dimensional normed
space is continuous, so the continuous dual `E →L[𝕜] 𝕜` coincides with the algebraic dual
`Module.Dual 𝕜 E`. Mathlib records that coincidence as the linear equivalence
`LinearMap.toContinuousLinearMap`; this file reads off consequences of it that dimension counts
need: every continuous functional on a space injecting into it extends to it, hence the annihilator
of a subspace in the continuous dual has the complementary dimension, and the subspace is its
common kernel. That the continuous dual has the same dimension as the space,
`ContinuousLinearMap.dual_finrank_eq`, holds for any finite-dimensional Hausdorff topological vector
space and is in `TauCeti.Topology.Algebra.Module.FiniteDimension`.

For a finite ordered basis, `Module.Basis.norm_selectedCoords_le` bounds the norm of
each coordinate projection by the norm of the full coordinate map.

Two complements of the same space in a finite-dimensional space are continuously linearly
isomorphic. This allows pointwise choices of complements to be identified with a single model.
Any nonzero vector over `ℝ` or `ℂ` is the last basis vector `(0, 1)` of suitable linear
coordinates `E ≃ E' × 𝕜`.
In real dimension one, equal-norm vectors agree up to sign; in particular, a nonzero-radius
sphere consists of two antipodal points. A one-dimensional normed space over `ℝ` or `ℂ` is
linearly isometric to its scalars.

A linear endomorphism of a finite-dimensional normed space that is bounded below by `c > 0` is
injective, hence invertible, and its inverse is bounded by `c⁻¹`. Over any complete nontrivially
normed field, the determinant of an endomorphism of a space of dimension `n` is bounded by the
`n`-th power of its operator norm; applied to a left inverse `g` of `f`, this bounds `‖det f‖`
below by `(‖g‖ ^ n)⁻¹`, and likewise for the Jacobians of locally inverse differentiable maps.

Rescaled coordinates send any compact subset of a finite-dimensional real normed space into an
arbitrarily small ball of `Fin n → ℝ`.

A family of bases whose vectors depend continuously on a parameter has frame and coordinate maps
that depend continuously on the parameter in the operator norm. Conversely, near a point where a
continuous family of vectors in subspaces of constant dimension is linearly independent, the
vectors span those subspaces.

## Main results

* `ContinuousLinearMap.surjective_compL_flip_of_injective`: precomposition with an injective map
  into a finite-dimensional space is surjective on continuous duals.
* `StrongDual.finrank_add_finrank_polarSubmodule`: a subspace and its annihilator in the continuous
  dual have complementary dimensions.
* `StrongDual.mem_iff_forall_mem_polarSubmodule`: a subspace is the common kernel of its
  annihilator in the continuous dual.
* `TauCeti.finiteDimensional_of_finite_sphere`: a real normed space with a finite unit sphere is
  finite-dimensional.
* `TauCeti.nonempty_continuousLinearEquiv_of_prod_continuousLinearEquiv`: complements of
  the same space in a finite-dimensional space are isomorphic.
* `TauCeti.exists_continuousLinearEquiv_prod_apply_eq`: linear coordinates `E ≃ E' × 𝕜` sending a
  given nonzero vector to `(0, 1)`.
* `TauCeti.exists_isOpen_linearIndependent_span_range_eq`: a continuous family of vectors in
  subspaces of constant dimension, linearly independent at a point, spans the subspaces nearby.
* `TauCeti.continuous_det_div_conj`: the determinant phase `det A / conj (det A)` of a continuous
  family of continuous linear automorphisms varies continuously.
* `Module.Basis.continuous_equivFunL_symm_of_continuous`,
  `Module.Basis.continuous_equivFunL_of_continuous`: a family of bases whose vectors depend
  continuously on a parameter has continuously varying frame and coordinate maps.
* `Module.Basis.norm_repr_le_opNorm_equivFunL_mul`: the coordinates in a finite basis are bounded
  by a constant multiple of the norm.
* `Module.Basis.isBounded_of_norm_apply_le`: a set of continuous linear maps whose values on a
  finite basis are uniformly bounded is bounded.
* `ContinuousLinearEquiv.piRing_apply`, `ContinuousLinearEquiv.piRing_symm_apply`: the
  identification of maps out of a coordinate space with their values on the standard basis.
* `IsCompact.exists_continuousLinearEquiv_mapsTo_ball`: linear coordinates sending a compact set
  into a given ball around the origin.
* `TauCeti.exists_sq_opNorm_le_mul_sum_sq`: the values of a continuous linear map on a spanning
  subfamily of finitely many given vectors control its norm, uniformly in the subfamily.
* `ContinuousLinearMap.norm_det_le_opNorm_pow`: over a complete nontrivially normed field,
  `‖det f‖ ≤ ‖f‖ ^ n` in dimension `n`.
* `ContinuousLinearMap.inv_pow_le_norm_det_of_comp_eq_id`,
  `ContinuousLinearMap.inv_pow_le_abs_det_of_comp_eq_id`: if `g ∘L f = id` and `‖g‖ ≤ L`, then
  `(L ^ n)⁻¹ ≤ ‖det f‖`.
* `DifferentiableAt.inv_pow_le_norm_det_fderiv_of_comp_eventuallyEq_id`,
  `DifferentiableAt.inv_pow_le_abs_det_fderiv_of_comp_eventuallyEq_id`: the corresponding Jacobian
  lower bound for maps satisfying `g ∘ f =ᶠ[𝓝 x] id`.
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- Precomposition with an injective continuous linear map `L : F →L[𝕜] E` into a
finite-dimensional space is surjective on continuous duals: every continuous functional on `F`
is `g ∘L L` for some continuous functional `g` on `E`, since every linear functional on `E` is
continuous. -/
theorem _root_.ContinuousLinearMap.surjective_compL_flip_of_injective {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {L : F →L[𝕜] E} (hL : Function.Injective L) :
    Function.Surjective ((ContinuousLinearMap.compL 𝕜 F E 𝕜).flip L) := by
  intro f
  obtain ⟨g, hg⟩ := LinearMap.dualMap_surjective_of_injective (f := L.toLinearMap) hL
    f.toLinearMap
  exact ⟨LinearMap.toContinuousLinearMap g, ContinuousLinearMap.ext (LinearMap.congr_fun hg)⟩

/-- In finite dimensions a subspace `S` and its annihilator `S°` in the continuous dual have
complementary dimensions: `dim S + dim S° = dim E`. -/
theorem _root_.StrongDual.finrank_add_finrank_polarSubmodule (S : Submodule 𝕜 E) :
    Module.finrank 𝕜 S + Module.finrank 𝕜 (S.orthogonalBilin (topDualPairing 𝕜 E).flip) =
      Module.finrank 𝕜 E := by
  -- Restriction to `S` is onto the continuous dual of `S`, with kernel `S°`.
  let res : (E →L[𝕜] 𝕜) →L[𝕜] S →L[𝕜] 𝕜 := (ContinuousLinearMap.compL 𝕜 S E 𝕜).flip S.subtypeL
  have hrange : LinearMap.range (res : (E →L[𝕜] 𝕜) →ₗ[𝕜] S →L[𝕜] 𝕜) = ⊤ :=
    LinearMap.range_eq_top.mpr
      (ContinuousLinearMap.surjective_compL_flip_of_injective S.injective_subtype)
  have hker : LinearMap.ker (res : (E →L[𝕜] 𝕜) →ₗ[𝕜] S →L[𝕜] 𝕜) =
      S.orthogonalBilin (topDualPairing 𝕜 E).flip := by
    ext p
    simp [res, ContinuousLinearMap.ext_iff]
  have hrn := LinearMap.finrank_range_add_finrank_ker (res : (E →L[𝕜] 𝕜) →ₗ[𝕜] S →L[𝕜] 𝕜)
  rwa [hrange, hker, finrank_top, ContinuousLinearMap.dual_finrank_eq,
    ContinuousLinearMap.dual_finrank_eq] at hrn

/-- In finite dimensions a vector lies in a subspace `S` exactly when every functional of the
annihilator `S°` in the continuous dual vanishes on it: `S` is the common kernel of `S°`. -/
theorem _root_.StrongDual.mem_iff_forall_mem_polarSubmodule (S : Submodule 𝕜 E) {v : E} :
    v ∈ S ↔ ∀ p ∈ S.orthogonalBilin (topDualPairing 𝕜 E).flip, p v = 0 := by
  refine ⟨fun hv p hp ↦ Submodule.mem_orthogonalBilin.mp hp v hv, fun h ↦ ?_⟩
  by_contra hv
  -- A linear functional separating `v` from `S` is continuous in finite dimensions.
  obtain ⟨a, ha, haS⟩ := Submodule.exists_le_ker_of_notMem hv
  exact ha (h (LinearMap.toContinuousLinearMap a)
    (Submodule.mem_orthogonalBilin.mpr fun w hw ↦ LinearMap.mem_ker.mp (haS hw)))

/-- Over a complete field, two complements of the same space `V` in a finite-dimensional space `W`
are continuously linearly isomorphic: both have dimension `finrank W - finrank V`. -/
theorem nonempty_continuousLinearEquiv_of_prod_continuousLinearEquiv {V W F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [AddCommGroup V] [TopologicalSpace V] [Module 𝕜 V]
    [AddCommGroup W] [TopologicalSpace W] [Module 𝕜 W]
    [FiniteDimensional 𝕜 W] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    (e : (V × F) ≃L[𝕜] W) (e' : (V × F') ≃L[𝕜] W) : Nonempty (F ≃L[𝕜] F') := by
  have : FiniteDimensional 𝕜 (V × F) := e.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional 𝕜 (V × F') := e'.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional 𝕜 F :=
    .of_injective (LinearMap.inr 𝕜 V F) LinearMap.inr_injective
  have : FiniteDimensional 𝕜 F' :=
    .of_injective (LinearMap.inr 𝕜 V F') LinearMap.inr_injective
  have : FiniteDimensional 𝕜 V :=
    .of_injective (LinearMap.inl 𝕜 V F) LinearMap.inl_injective
  apply FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
  have h := e.toLinearEquiv.finrank_eq.trans e'.toLinearEquiv.finrank_eq.symm
  rw [Module.finrank_prod, Module.finrank_prod] at h
  omega

/-- **Linear coordinates adapted to a vector.** For a nonzero vector `ν` of a finite-dimensional
space `E` over `ℝ` or `ℂ` and any space `E'` of one dimension less, there are linear coordinates
`L : E ≃ E' × 𝕜` in which `ν` is the last basis vector `(0, 1)`. This construction follows
Mathlib's `integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`
(`Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean`). -/
theorem exists_continuousLinearEquiv_prod_apply_eq {𝕜 E E' : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
    (hE : Module.finrank 𝕜 E' + 1 = Module.finrank 𝕜 E) {ν : E} (hν : ν ≠ 0) :
    ∃ L : E ≃L[𝕜] E' × 𝕜, L ν = (0, 1) := by
  let L₀ : E ≃L[𝕜] E' × 𝕜 :=
    (ContinuousLinearEquiv.ofFinrankEq (by simpa using hE)).symm
  obtain ⟨M, hM⟩ : ∃ M : (E' × 𝕜) ≃L[𝕜] E' × 𝕜, M (L₀ ν) = (0, 1) :=
    SeparatingDual.exists_continuousLinearEquiv_apply_eq (by simpa using hν) (by simp)
  exact ⟨L₀.trans M, by simp [hM]⟩

/-- In a one-dimensional real normed space, vectors of equal norm agree up to sign. -/
theorem eq_or_eq_neg_of_norm_eq_of_finrank_eq_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Module.finrank ℝ V = 1) {x y : V} (hn : ‖x‖ = ‖y‖) :
    x = y ∨ x = -y := by
  by_cases hy : y = 0
  · left
    simpa [hy] using hn
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h hy x
  have hc : |c| = 1 := by
    simpa [norm_smul, Real.norm_eq_abs, norm_ne_zero_iff.mpr hy] using hn
  rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1)).mp hc with hc | hc <;>
    simp [hc]

/-- A one-dimensional normed space over `𝕜 = ℝ` or `ℂ` is linearly isometric to `𝕜`: the span of
a unit vector is everything. -/
theorem nonempty_linearIsometryEquiv_of_finrank_eq_one {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (h : Module.finrank 𝕜 V = 1) :
    Nonempty (𝕜 ≃ₗᵢ[𝕜] V) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hu : ‖(‖v‖⁻¹ : 𝕜) • v‖ = 1 := by simp [norm_smul, hv]
  exact ⟨(LinearIsometryEquiv.toSpanUnitSingleton _ hu).trans (LinearIsometryEquiv.ofTop _ _
    ((Submodule.span_singleton_eq_top_iff 𝕜 _).2
      (exists_smul_eq_of_finrank_eq_one h (by simpa using hv))))⟩

/-- **Continuous families of vectors spanning subspaces of constant dimension.** Let `Y y` be `r`
vectors of a subspace `W y` of `E`, depending continuously on `y` in an open set `U₀`, where every
`W y` with `y ∈ U₀` has dimension `r`. If the vectors `Y x₀` are linearly independent, then on an
open neighbourhood of `x₀` in `U₀` the vectors `Y y` are linearly independent and span `W y`. -/
theorem exists_isOpen_linearIndependent_span_range_eq {X : Type*} [TopologicalSpace X] {r : ℕ}
    {U₀ : Set X} (hU₀ : IsOpen U₀) {Y : X → Fin r → E} (hY : ContinuousOn Y U₀)
    {W : X → Submodule 𝕜 E} (hYW : ∀ y ∈ U₀, ∀ k, Y y k ∈ W y)
    (hW : ∀ y ∈ U₀, Module.finrank 𝕜 (W y) = r) {x₀ : X} (hx₀ : x₀ ∈ U₀)
    (hY₀ : LinearIndependent 𝕜 (Y x₀)) :
    ∃ U ⊆ U₀, IsOpen U ∧ x₀ ∈ U ∧
      ∀ y ∈ U, LinearIndependent 𝕜 (Y y) ∧ Submodule.span 𝕜 (Set.range (Y y)) = W y := by
  refine ⟨U₀ ∩ Y ⁻¹' {f | LinearIndependent 𝕜 f}, Set.inter_subset_left,
    hY.isOpen_inter_preimage hU₀ isOpen_setOfPred_linearIndependent, ⟨hx₀, hY₀⟩,
    fun y hy ↦ ⟨hy.2, ?_⟩⟩
  -- `r` independent vectors of the `r`-dimensional space `W y` span it.
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr
    (Set.range_subset_iff.mpr (hYW y hy.1))) ?_
  rw [finrank_span_eq_card hy.2, Fintype.card_fin, hW y hy.1]

/-- A real normed space whose unit sphere is finite is finite-dimensional: the sphere spans the
space, since every nonzero vector is a multiple of a unit vector. -/
theorem finiteDimensional_of_finite_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Finite (Metric.sphere (0 : V) 1)) : FiniteDimensional ℝ V := by
  have hspan : Submodule.span ℝ (Metric.sphere (0 : V) 1) = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    have hx' : x = ‖x‖ • (‖x‖⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
    rw [hx']
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [norm_smul, hx]))
  exact Module.finite_def.2 (hspan ▸ Submodule.fg_span (Set.toFinite _))

section Star

open scoped ComplexConjugate

variable {𝕜 E X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [StarRing 𝕜]
  [ContinuousStar 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace X]

/-- The determinant phase `det A / conj (det A)` of a continuous family of continuous linear
automorphisms varies continuously. Over `ℂ` this is the Maslov phase `ρ(L, A L)` of a maximal
totally real subspace `L`. -/
theorem continuous_det_div_conj (A : X → E ≃L[𝕜] E)
    (hA : Continuous fun x => (A x : E →L[𝕜] E)) :
    Continuous fun x => LinearMap.det ((A x).toLinearEquiv : E →ₗ[𝕜] E) /
      conj (LinearMap.det ((A x).toLinearEquiv : E →ₗ[𝕜] E)) := by
  have hd : Continuous fun x => LinearMap.det ((A x).toLinearEquiv : E →ₗ[𝕜] E) :=
    ContinuousLinearMap.continuous_det.comp hA
  refine hd.div (continuous_star.comp hd) fun x => (map_ne_zero _).2 ?_
  rw [← LinearEquiv.coe_det]
  exact (LinearEquiv.det (A x).toLinearEquiv).ne_zero

end Star

/-- **Rescaled coordinates.** A compact subset `C` of a finite-dimensional real normed space `X` is
sent into the ball `‖y‖ < r` of `Fin (finrank ℝ X) → ℝ`, for any `r > 0`, by a continuous linear
equivalence: the basis coordinates of `X`, scaled down far enough. -/
theorem _root_.IsCompact.exists_continuousLinearEquiv_mapsTo_ball {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {C : Set X}
    (hC : IsCompact C) {r : ℝ} (hr : 0 < r) :
    ∃ L : X ≃L[ℝ] Fin (Module.finrank ℝ X) → ℝ, Set.MapsTo L C (Metric.ball 0 r) := by
  set e := (Module.finBasis ℝ X).equivFunL
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn e.continuous.continuousOn
  set t : ℝ := r / (2 * (|R| + 1)) with ht
  have ht0 : 0 < t := by positivity
  set L : X →L[ℝ] Fin (Module.finrank ℝ X) → ℝ := t • (e : X →L[ℝ] _)
  set A : (Fin (Module.finrank ℝ X) → ℝ) →L[ℝ] X := t⁻¹ • (e.symm : _ →L[ℝ] X)
  refine ⟨.ofContinuousLinearMap L A (ContinuousLinearMap.ext fun y ↦ by simp [L, A, ht0.ne'])
    (ContinuousLinearMap.ext fun z ↦ by simp [L, A, ht0.ne']), fun z hz ↦ ?_⟩
  rw [mem_ball_zero_iff]
  calc ‖L z‖ = t * ‖e z‖ := by simp [L, norm_smul, abs_of_pos ht0]
    _ ≤ t * |R| := mul_le_mul_of_nonneg_left ((hR z hz).trans (le_abs_self R)) ht0.le
    _ < r := by
      rw [ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg R]

/-- Finitely many vectors `eₖ` being given, the values of a continuous linear map on any spanning
subfamily control its norm, with a constant independent of the subfamily. -/
theorem exists_sq_opNorm_le_mul_sum_sq {κ F G : Type*} [Finite κ] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] (e : κ → F) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset κ, Submodule.span 𝕜 (e '' s) = ⊤ → ∀ D : F →L[𝕜] G,
      ‖D‖ ^ 2 ≤ C * ∑ k ∈ s, ‖D (e k)‖ ^ 2 := by
  classical
  have := Fintype.ofFinite κ
  have h (s : Finset κ) : ∃ C : ℝ, 0 ≤ C ∧ (Submodule.span 𝕜 (e '' s) = ⊤ → ∀ D : F →L[𝕜] G,
      ‖D‖ ^ 2 ≤ C * ∑ k ∈ s, ‖D (e k)‖ ^ 2) := by
    by_cases hs : Submodule.span 𝕜 (e '' s) = ⊤
    swap
    · exact ⟨0, le_rfl, fun h ↦ (hs h).elim⟩
    -- Extract a basis from the spanning subfamily; its members are values `e k` with `k ∈ s`.
    have : FiniteDimensional 𝕜 F := .of_fg_top (hs ▸ Submodule.fg_span (s.finite_toSet.image e))
    let b := Module.Basis.ofSpan hs.ge
    have : Finite _ := Module.Finite.finite_basis b
    obtain ⟨C, -, hC⟩ := b.exists_opNorm_le (F := G)
    refine ⟨C ^ 2, sq_nonneg C, fun _ D ↦ ?_⟩
    have hS : 0 ≤ ∑ k ∈ s, ‖D (e k)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hD : ‖D‖ ≤ C * √(∑ k ∈ s, ‖D (e k)‖ ^ 2) := hC (Real.sqrt_nonneg _) fun i ↦ by
      obtain ⟨k, hk, hki⟩ := Module.Basis.ofSpan_subset hs.ge (Set.mem_range_self i)
      rw [← hki]
      exact Real.le_sqrt_of_sq_le
        (Finset.single_le_sum (f := fun k ↦ ‖D (e k)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hk)
    calc ‖D‖ ^ 2 ≤ (C * √(∑ k ∈ s, ‖D (e k)‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
      _ = C ^ 2 * ∑ k ∈ s, ‖D (e k)‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hS]
  choose C hC hCs using h
  refine ⟨∑ s, C s + 1, by positivity [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦ hC s],
    fun s hs D ↦ (hCs s hs D).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [Finset.single_le_sum (fun s _ ↦ hC s) (Finset.mem_univ s)]

end TauCeti

section

open Set Set.powersetCard

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {k : ℕ} {ι : Type*} [LinearOrder ι]

variable [NormedAddCommGroup R] [NormedSpace 𝕜 R] [Fintype ι]
  (b : Module.Basis ι 𝕜 R)

/-- All coordinate projections have a common operator norm bound. -/
theorem Module.Basis.norm_selectedCoords_le (s : powersetCard ι k) :
    ‖b.selectedCoords s‖ ≤ ‖b.equivFunL.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have he : b.selectedCoords s x = b.equivFunL x ∘ ofFinEmbEquiv.symm s :=
    funext fun i ↦ by simp
  rw [he]
  exact (pi_norm_comp_le (b.equivFunL x) (ofFinEmbEquiv.symm s)).trans
    (b.equivFunL.toContinuousLinearMap.le_opNorm x)

end

namespace Module.Basis

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {Y : Type*} [TopologicalSpace Y] {ι : Type*} [Finite ι] {B : Y → Basis ι 𝕜 F}

/-- **Continuity of a family of frames.** If every vector of a family of bases depends continuously
on the parameter, then so does the frame `x ↦ ∑ i, x i • B y i`, in the operator norm. -/
theorem continuous_equivFunL_symm_of_continuous (h : ∀ i, Continuous fun y ↦ B y i) :
    Continuous fun y ↦ ((B y).equivFunL.symm : (ι → 𝕜) →L[𝕜] F) := by
  have := Fintype.ofFinite ι
  refine continuous_clm_apply.2 fun x ↦ ?_
  simp only [ContinuousLinearEquiv.coe_coe, equivFunL_symm_apply]
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.smul (h i)

/-- **Continuity of a family of coordinate maps.** If every vector of a family of bases depends
continuously on the parameter, then so does the coordinate map `F → ι → 𝕜`, in the operator
norm. -/
theorem continuous_equivFunL_of_continuous (h : ∀ i, Continuous fun y ↦ B y i) :
    Continuous fun y ↦ ((B y).equivFunL : F →L[𝕜] ι → 𝕜) := by
  have := Fintype.ofFinite ι
  have h' : (fun y ↦ ((B y).equivFunL : F →L[𝕜] ι → 𝕜)) =
      fun y ↦ ((B y).equivFunL.symm : (ι → 𝕜) →L[𝕜] F).inverse := by
    ext1 y
    rw [ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.symm_symm]
  rw [h', continuous_iff_continuousAt]
  intro y
  have := (B y).finiteDimensional_of_finite
  have := FiniteDimensional.completeSpace 𝕜 F
  exact ContinuousAt.comp (g := ContinuousLinearMap.inverse)
    (contDiffAt_map_inverse (n := 0) (B y).equivFunL.symm).continuousAt
    (continuous_equivFunL_symm_of_continuous h).continuousAt

/-- A set of continuous linear maps is bounded when their values on the vectors of a finite basis
are uniformly bounded. -/
theorem isBounded_of_norm_apply_le {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (b : Basis ι 𝕜 F) {s : Set (F →L[𝕜] G)} {M : ℝ} (h : ∀ u ∈ s, ∀ i, ‖u (b i)‖ ≤ M) :
    Bornology.IsBounded s := by
  obtain ⟨C, -, hC⟩ := b.exists_opNorm_le (F := G)
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨C * max M 0, fun u hu ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hC (le_max_right _ _) fun i ↦ (h u hu i).trans (le_max_left _ _)

/-- The coordinates of a vector in a finite basis are bounded by its norm, uniformly:
`‖b.repr v i‖ ≤ ‖b.equivFunL‖ * ‖v‖`. -/
theorem norm_repr_le_opNorm_equivFunL_mul {𝕜 F ι : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι] (b : Basis ι 𝕜 F)
    (i : ι) (v : F) : ‖b.repr v i‖ ≤ ‖(b.equivFunL : F →L[𝕜] ι → 𝕜)‖ * ‖v‖ :=
  (norm_le_pi_norm (b.equivFunL v) i).trans ((b.equivFunL : F →L[𝕜] ι → 𝕜).le_opNorm v)

end Module.Basis

namespace ContinuousLinearEquiv

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] [DecidableEq ι]

/-- The vector of a map out of a coordinate space lists its values on the standard basis. -/
@[simp] theorem piRing_apply (f : (ι → 𝕜) →L[𝕜] E) (i : ι) :
    piRing (𝕜 := 𝕜) (E := E) ι f i = f (Pi.single i 1) :=
  LinearEquiv.piRing_apply (R := 𝕜) (S := 𝕜) f.toLinearMap i

/-- The map out of a coordinate space with prescribed values on the standard basis. -/
@[simp] theorem piRing_symm_apply (f : ι → E) (v : ι → 𝕜) :
    (piRing (𝕜 := 𝕜) (E := E) ι).symm f v = ∑ i, v i • f i :=
  LinearEquiv.piRing_symm_apply (R := 𝕜) (S := 𝕜) f v

end ContinuousLinearEquiv

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The determinant of a continuous linear endomorphism is bounded by a constant multiple of the
`n`-th power of its operator norm, where `n = finrank 𝕜 E`: the determinant is continuous at `0`
and homogeneous of degree `n`. -/
private theorem exists_norm_det_le_mul_opNorm_pow :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E →L[𝕜] E, ‖f.det‖ ≤ C * ‖f‖ ^ Module.finrank 𝕜 E := by
  rcases Nat.eq_zero_or_pos (Module.finrank 𝕜 E) with hn | hn
  · refine ⟨1, zero_le_one, fun f ↦ ?_⟩
    rw [det, LinearMap.det_eq_one_of_finrank_eq_zero hn, hn, pow_zero, norm_one, one_mul]
  have hdet0 : (0 : E →L[𝕜] E).det = 0 := by
    rw [det, toLinearMap_zero, LinearMap.det_zero, zero_pow hn.ne']
  -- A ball of radius `δ` around `0` on which the determinant has norm less than one.
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (continuous_det (𝕜 := 𝕜) (E := E)).continuousAt 1 one_pos
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  refine ⟨(δ⁻¹ * ‖c‖) ^ Module.finrank 𝕜 E, by positivity, fun f ↦ ?_⟩
  rcases eq_or_ne f 0 with rfl | hf
  · rw [hdet0, norm_zero]
    positivity
  -- Rescale `f` into that ball and use `det (d • f) = d ^ n * det f`.
  obtain ⟨d, hd, hdf, -, hdinv⟩ := rescale_to_shell hc hδ hf
  have hlt : ‖d‖ ^ Module.finrank 𝕜 E * ‖f.det‖ < 1 := by
    have h := hball (x := d • f) (by rwa [dist_zero_right])
    rw [dist_eq_norm, hdet0, sub_zero] at h
    simpa [det, LinearMap.det_smul] using h
  calc ‖f.det‖ ≤ ‖d‖⁻¹ ^ Module.finrank 𝕜 E := by
        rw [inv_pow, ← one_div, le_div_iff₀' (by positivity)]
        exact hlt.le
    _ ≤ (δ⁻¹ * ‖c‖ * ‖f‖) ^ Module.finrank 𝕜 E := by gcongr
    _ = (δ⁻¹ * ‖c‖) ^ Module.finrank 𝕜 E * ‖f‖ ^ Module.finrank 𝕜 E := mul_pow _ _ _

/-- **The determinant is bounded by the operator norm**: `‖det f‖ ≤ ‖f‖ ^ n` for a continuous
linear endomorphism `f` of a normed space of finite dimension `n` over a complete nontrivially
normed field. In infinite dimension both sides are `1`. -/
theorem norm_det_le_opNorm_pow (f : E →L[𝕜] E) : ‖f.det‖ ≤ ‖f‖ ^ Module.finrank 𝕜 E := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_det_le_mul_opNorm_pow (𝕜 := 𝕜) (E := E)
  set B := ‖f‖ ^ Module.finrank 𝕜 E
  -- Applied to the powers of `f`, the bound gives `‖det f‖ ^ (k + 1) ≤ C * B ^ (k + 1)`.
  have hpow (k : ℕ) : ‖f.det‖ ^ (k + 1) ≤ C * B ^ (k + 1) :=
    calc ‖f.det‖ ^ (k + 1) = ‖(f ^ (k + 1)).det‖ := by
          rw [det, det, toLinearMap_pow, map_pow, norm_pow]
      _ ≤ C * ‖f ^ (k + 1)‖ ^ Module.finrank 𝕜 E := hC _
      _ ≤ C * (‖f‖ ^ (k + 1)) ^ Module.finrank 𝕜 E := by
          gcongr
          exact norm_pow_le' f k.succ_pos
      _ = C * B ^ (k + 1) := by simp only [B]; ring
  by_contra! hlt
  rcases (show 0 ≤ B by positivity).eq_or_lt with hB0 | hB0
  · have h0 := hpow 0
    simp [← hB0] at h0
    simp [← hB0, h0] at hlt
  -- The powers of `‖det f‖ / B > 1` are unbounded, but they are bounded by `C`.
  have hr : 1 < ‖f.det‖ / B := (one_lt_div hB0).mpr hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hr
  have hk' := hk.trans (pow_lt_pow_right₀ hr k.lt_succ_self)
  rw [div_pow, lt_div_iff₀ (by positivity)] at hk'
  exact (hk'.trans_le (hpow k)).false

/-- If `g ∘L f = id`, then `1 ≤ ‖g‖ ^ finrank 𝕜 E * ‖det f‖`. No finite-dimensionality hypothesis
is needed: in infinite dimension `finrank 𝕜 E = 0` and `det f = 1`. -/
theorem one_le_opNorm_pow_mul_norm_det_of_comp_eq_id {f g : E →L[𝕜] E}
    (h : g.comp f = ContinuousLinearMap.id 𝕜 E) :
    1 ≤ ‖g‖ ^ Module.finrank 𝕜 E * ‖f.det‖ := by
  by_cases hfd : FiniteDimensional 𝕜 E
  · have hdet : g.det * f.det = 1 := by
      rw [det, det, ← LinearMap.det_comp]
      exact (congrArg det h).trans LinearMap.det_id
    calc (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
      _ = ‖g.det‖ * ‖f.det‖ := by rw [← hdet, norm_mul]
      _ ≤ ‖g‖ ^ Module.finrank 𝕜 E * ‖f.det‖ :=
        mul_le_mul_of_nonneg_right g.norm_det_le_opNorm_pow (norm_nonneg _)
  · rw [Module.finrank_of_not_finite hfd, pow_zero, one_mul, det,
      LinearMap.det_eq_one_of_not_module_finite hfd, norm_one]

/-- If `g ∘L f = id` and `‖g‖ ≤ L`, then `(L ^ finrank 𝕜 E)⁻¹ ≤ ‖det f‖`. -/
theorem inv_pow_le_norm_det_of_comp_eq_id {f g : E →L[𝕜] E}
    (h : g.comp f = ContinuousLinearMap.id 𝕜 E) {L : ℝ} (hL : ‖g‖ ≤ L) :
    (L ^ Module.finrank 𝕜 E)⁻¹ ≤ ‖f.det‖ := by
  have hL0 : 0 ≤ L := (norm_nonneg g).trans hL
  have h1 : 1 ≤ L ^ Module.finrank 𝕜 E * ‖f.det‖ :=
    (one_le_opNorm_pow_mul_norm_det_of_comp_eq_id h).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg g) hL _) (norm_nonneg _))
  have hpos : 0 < L ^ Module.finrank 𝕜 E := by
    rcases (pow_nonneg hL0 (Module.finrank 𝕜 E)).eq_or_lt with hp | hp
    · exfalso; linarith [hp ▸ h1]
    · exact hp
  exact (inv_le_iff_one_le_mul₀' hpos).2 h1

/-- If `g ∘L f = id` on a real normed space, then `1 ≤ ‖g‖ ^ finrank ℝ E * |det f|`. -/
theorem one_le_opNorm_pow_mul_abs_det_of_comp_eq_id {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : F →L[ℝ] F}
    (h : g.comp f = ContinuousLinearMap.id ℝ F) :
    1 ≤ ‖g‖ ^ Module.finrank ℝ F * |f.det| := by
  simpa only [Real.norm_eq_abs] using one_le_opNorm_pow_mul_norm_det_of_comp_eq_id h

/-- If `g ∘L f = id` on a real normed space and `‖g‖ ≤ L`, then `(L ^ finrank ℝ F)⁻¹ ≤ |det f|`. -/
theorem inv_pow_le_abs_det_of_comp_eq_id {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : F →L[ℝ] F}
    (h : g.comp f = ContinuousLinearMap.id ℝ F) {L : ℝ} (hL : ‖g‖ ≤ L) :
    (L ^ Module.finrank ℝ F)⁻¹ ≤ |f.det| := by
  simpa only [Real.norm_eq_abs] using inv_pow_le_norm_det_of_comp_eq_id h hL

end ContinuousLinearMap

namespace DifferentiableAt

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If `g ∘ f =ᶠ[𝓝 x] id` for maps differentiable at `x` and `f x`, and
`‖fderiv 𝕜 g (f x)‖ ≤ L`, then `(L ^ finrank 𝕜 E)⁻¹ ≤ ‖det (fderiv 𝕜 f x)‖`. -/
theorem inv_pow_le_norm_det_fderiv_of_comp_eventuallyEq_id {f g : E → E} {x : E} {L : ℝ}
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g (f x))
    (hgf : g ∘ f =ᶠ[nhds x] id) (hL : ‖fderiv 𝕜 g (f x)‖ ≤ L) :
    (L ^ Module.finrank 𝕜 E)⁻¹ ≤ ‖(fderiv 𝕜 f x).det‖ := by
  refine ContinuousLinearMap.inv_pow_le_norm_det_of_comp_eq_id ?_ hL
  calc (fderiv 𝕜 g (f x)).comp (fderiv 𝕜 f x)
      = fderiv 𝕜 (g ∘ f) x := (hg.hasFDerivAt.comp x hf.hasFDerivAt).fderiv.symm
    _ = fderiv 𝕜 (fun y ↦ y) x := hgf.fderiv_eq
    _ = ContinuousLinearMap.id 𝕜 E := fderiv_fun_id

/-- If `g ∘ f =ᶠ[𝓝 x] id` for real-differentiable maps at `x` and `f x`, and
`‖fderiv ℝ g (f x)‖ ≤ L`, then `(L ^ finrank ℝ F)⁻¹ ≤ |det (fderiv ℝ f x)|`. -/
theorem inv_pow_le_abs_det_fderiv_of_comp_eventuallyEq_id {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : F → F} {x : F} {L : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (hgf : g ∘ f =ᶠ[nhds x] id) (hL : ‖fderiv ℝ g (f x)‖ ≤ L) :
    (L ^ Module.finrank ℝ F)⁻¹ ≤ |(fderiv ℝ f x).det| := by
  simpa only [Real.norm_eq_abs] using
    hf.inv_pow_le_norm_det_fderiv_of_comp_eventuallyEq_id hg hgf hL

end DifferentiableAt

namespace LinearMap

variable {K V : Type*} [DivisionRing K] [NormedAddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A linear endomorphism of a finite-dimensional normed space bounded below by `c > 0` is
invertible, with inverse bounded by `c⁻¹`. -/
theorem exists_comp_eq_id_of_mul_norm_le {C : V →ₗ[K] V} {c : ℝ} (hc : 0 < c)
    (hC : ∀ v, c * ‖v‖ ≤ ‖C v‖) :
    ∃ G : V →ₗ[K] V, C ∘ₗ G = .id ∧ G ∘ₗ C = .id ∧ ∀ v, ‖G v‖ ≤ c⁻¹ * ‖v‖ := by
  have hinj : Function.Injective C := (injective_iff_map_eq_zero C).mpr fun v hv ↦
    norm_eq_zero.mp <| le_antisymm (nonpos_of_mul_nonpos_right (by simpa [hv] using hC v) hc)
      (norm_nonneg v)
  set e := LinearEquiv.ofInjectiveEndo C hinj
  refine ⟨e.symm, LinearEquiv.ofInjectiveEndo_right_inv C hinj,
    LinearEquiv.ofInjectiveEndo_left_inv C hinj, fun v ↦ ?_⟩
  rw [le_inv_mul_iff₀ hc]
  have hv : C (e.symm v) = v := by
    rw [← LinearEquiv.coe_ofInjectiveEndo C hinj]
    exact e.apply_symm_apply v
  simpa [hv] using hC (e.symm v)

end LinearMap

end
