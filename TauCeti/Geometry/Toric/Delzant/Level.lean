/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.LevelSet.Manifold
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Reindex
public import TauCeti.Geometry.Toric.Delzant.Labeled.Basic
public import TauCeti.Geometry.Toric.Delzant.Torus

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.LevelSet.Inclusion
import TauCeti.LinearAlgebra.LinearIndependent.Basic

/-!
# The level set of the Delzant construction

Let `i : N →+ V` be an integral lattice and let `(u, c)` be a facet presentation of a polytope
`Δ = {y ∈ V* | c j ≤ ⟨y, u j⟩ for every j}` with `d = #ι` facets. Delzant's construction realizes
`Δ` as the moment polytope of a symplectic reduction of `ℂ^ι`.

The torus `(ℝ / 2πℤ)^ι` acts on `ℂ^ι` by `z_j ↦ exp(-i θ_j) z_j`. Writing `z_j = q_j + i p_j`, this
is the weight model of `TauCeti.weightMomentMap` with the weights `t ↦ -t_j`, so with the
conventions `ω = Σ dq_j ∧ dp_j` and `ι_{X_H} ω = dH` the action has the moment map

`⟨μ(z), t⟩ = Σ_j t_j (½ |z_j|² + c_j)`

(`TauCeti.Toric.delzantMomentMap c`), normalized by the support constants `c`. The Hamiltonian
vector field of `⟨μ, t⟩` is the generator of the rotation by the angles `-t`
(`TauCeti.Toric.hamiltonianVectorField_delzantMomentMap`).

The kernel torus `N_Δ` of `(ℝ / 2πℤ)^ι → V / 2π i(N)` (`TauCeti.Toric.facetTorusHom`) has Lie
algebra `𝔫`, the kernel of `β_ℝ : ℝ^ι → V`, `t ↦ Σ_j t_j i(u_j)`. Its moment map is `μ` followed
by restriction to `𝔫`, and its zero level is

`Z = {z | ⟨μ(z), t⟩ = 0 for every t ∈ 𝔫}`

(`TauCeti.Toric.delzantLevel i u c`, `TauCeti.Toric.mem_delzantLevel`). The symplectic toric
manifold of `Δ` is the quotient `Z / N_Δ`. This file proves the properties of `Z` that this
reduction needs.

* **Moment values.** A functional vanishing on `𝔫 = ker β_ℝ` factors through `β_ℝ`. So `z ∈ Z`
  exactly when `μ(z) = β_ℝ^* y` for some `y ∈ V*`, that is `½ |z_j|² + c_j = ⟨y, u_j⟩` for all `j`
  (`TauCeti.Toric.mem_delzantLevel_iff`). Such a `y` lies in `Δ`, the facets active at `y` are
  the `j` with `z_j = 0` (`TauCeti.Toric.activeSet_eq_of_forall_eq`), and every `y ∈ Δ` arises
  from a point of `Z` (`TauCeti.Toric.setOf_exists_mem_delzantLevel`).
* **Compactness.** Since `|z_j|² = 2 (⟨y, u_j⟩ - c_j)` with `y ∈ Δ`, the level is compact when
  `Δ` is bounded (`TauCeti.Toric.isCompact_delzantLevel`), in particular for a Delzant polytope.
* **Freeness.** Let `z ∈ Z` with moment value `y ∈ Δ`. The facets active at `y` are those `j`
  with `z_j = 0`. If the real normals of these facets are linearly independent, an element `t` of
  the Lie algebra `𝔫` whose generator vanishes at `z` has `t_j = 0` wherever `z_j ≠ 0`, so
  `Σ_j t_j i(u_j) = 0` is a linear relation among the active normals and `t = 0`: the
  infinitesimal action of `𝔫` is free at `z` (`TauCeti.Toric.weightGenerator_neg_eq_zero_iff`).
  Call the presentation *simple* when this holds at every point of `Δ`. A Delzant polytope is
  simple, and so is a rational simple polytope in an integral lattice
  (`TauCeti.Toric.IsRationalSimple.linearIndepOn_real_activeSet`). For a Delzant polytope the
  active normals at `y` are moreover part of a lattice basis, at a vertex of `Δ`, and the same
  argument for angles shows that `N_Δ` itself acts freely on `Z`
  (`TauCeti.Toric.IsDelzant.weightRotation_neg_eq_self_iff`).
* **Regularity.** In the weight model the image of the derivative of the moment map at `z` has
  the dimension of the orbit through `z`. For a simple presentation the infinitesimal action is
  free, so the derivative of the moment map of `N_Δ` is surjective at every point of `Z`, and `0`
  is a regular value (`TauCeti.Toric.surjective_fderiv_delzantMomentMap_comp`).
* **Smoothness.** Hence, when moreover the real normals span `V`, `Z` is a regular level set and
  a smooth manifold of dimension `2d - (d - n) = d + n`, where `n = dim V`, for the
  implicit-function atlas of `TauCeti.levelSetChartedSpace`
  (`TauCeti.Toric.isManifold_delzantLevel`); for a Delzant polytope this is
  `TauCeti.Toric.IsDelzant.isManifold_delzantLevel`.
* **Labeled polytopes.** Lerman and Tolman realize a rational simple polytope with positive labels
  `m j` on its facets by the same construction for the labeled presentation
  `(m j • u j, m j * c j)`. Labelling changes neither the polytope nor the active facets. In an
  integral lattice the active real labeled normals are linearly independent
  (`TauCeti.Toric.IsRationalSimple.linearIndepOn_real_activeSet_nsmul`), and the real labeled
  normals span `V` (`TauCeti.Toric.IsRationalSimple.surjective_linearCombination_real`,
  `TauCeti.Toric.surjective_linearCombination_real_nsmul_iff`). So the level of a labeled
  rational simple polytope is again regular
  (`TauCeti.Toric.IsRationalSimple.surjective_fderiv_delzantMomentMap_comp_nsmul`) and, for the
  atlas `TauCeti.Toric.delzantLevelChartedSpace`, a smooth manifold of dimension `d + n`. There
  the kernel torus acts only locally freely: its isotropy groups are finite, and they are computed
  in `TauCeti.Geometry.Toric.Delzant.Isotropy`.

## Main definitions

* `TauCeti.Toric.delzantMomentMap c`: the moment map `Σ_j (½ |z_j|² + c_j) e_j^*` of the action of
  `(ℝ / 2πℤ)^ι` on `ℂ^ι` by `z_j ↦ exp(-i θ_j) z_j`.
* `TauCeti.Toric.delzantLevel i u c`: the zero level `Z` of the moment map of the kernel torus,
  with the action `z_j ↦ exp(-i θ_j) z_j` of `(ℝ / 2πℤ)^ι` by `TauCeti.torusRotation`.
* `TauCeti.Toric.delzantLevelCongr e`: the relabelling `z ↦ z ∘ e.symm` of coordinates, as a
  homeomorphism between levels which correspond along `e : ι' ≃ ι`.
* `TauCeti.Toric.delzantLevelChartedSpace`: the implicit-function atlas of the level of a simple
  presentation whose real normals span `V`, modelled on `Fin (d + n) → ℝ`;
  `TauCeti.Toric.IsDelzant.delzantLevelChartedSpace` is this atlas for a Delzant polytope.

## Main results

* `TauCeti.Toric.hamiltonianVectorField_delzantMomentMap`: `μ` is a moment map for the action.
* `TauCeti.Toric.hasFDerivAt_delzantMomentMap`, `TauCeti.Toric.contDiff_delzantMomentMap`: the
  derivative of `μ`, and its smoothness.
* `TauCeti.Toric.mem_delzantLevel_iff`: `z ∈ Z` exactly when `μ(z) = β_ℝ^* y` for some `y ∈ V*`.
* `TauCeti.Toric.setOf_exists_mem_delzantLevel`: these values `y` form the polytope `Δ`.
* `TauCeti.Toric.dense_setOf_forall_ne_zero_delzantLevel`: when some point of `Δ` lies on no facet,
  the points of `Z` with no vanishing coordinate are dense in `Z`.
* `TauCeti.Toric.mem_delzantLevel_iff_of_ker_eq_span_singleton`: when the relations between the
  real normals are the multiples of a single `W`, as for a simplex, `Z` is the weighted sphere
  `∑ j, W j |z_j|² = -2 ∑ j, W j c j`.
* `TauCeti.Toric.isCompact_delzantLevel`: `Z` is compact when `Δ` is bounded.
* `TauCeti.Toric.weightReindex_mem_delzantLevel_iff`, `TauCeti.Toric.delzantLevel_add`,
  `TauCeti.Toric.delzantLevel_comp_left`: relabelling the facets relabels the coordinates of `Z`,
  while translating `Δ` or changing the lattice compatibly does not change `Z`.
* `TauCeti.Toric.weightGenerator_neg_eq_zero_iff`: for a simple presentation, the infinitesimal
  action of the kernel torus is free on `Z`.
* `TauCeti.Toric.surjective_fderiv_delzantMomentMap_comp`: for a simple presentation, `0` is a
  regular value of the moment map of the kernel torus.
* `TauCeti.Toric.index_fderiv_delzantMomentMap_comp`: when the real normals span `V`, the
  derivative of the moment map of the kernel torus has index `d + n`.
* `TauCeti.Toric.isManifold_delzantLevel`: for a simple presentation whose real normals span `V`,
  `Z` is a smooth manifold of dimension `d + n`.
* `TauCeti.Toric.contMDiff_coe_delzantLevel`, `TauCeti.Toric.injective_mfderiv_coe_delzantLevel`,
  `TauCeti.Toric.range_mfderiv_coe_delzantLevel`: the inclusion of `Z` into `ℂ^ι` is a smooth
  immersion, and its tangent image at `x` is the kernel of the derivative of the moment map of the
  kernel torus.
* `TauCeti.Toric.contMDiff_codRestrict_delzantLevel`: a smooth map into `ℂ^ι` with values in `Z`
  is smooth into `Z`.
* `TauCeti.Toric.IsDelzant.weightRotation_neg_eq_self_iff`: for a Delzant polytope, the kernel
  torus acts freely on `Z`.
* `TauCeti.Toric.IsDelzant.isManifold_delzantLevel`, together with
  `TauCeti.Toric.IsDelzant.contMDiff_coe_delzantLevel`,
  `TauCeti.Toric.IsDelzant.injective_mfderiv_coe_delzantLevel`,
  `TauCeti.Toric.IsDelzant.range_mfderiv_coe_delzantLevel` and
  `TauCeti.Toric.IsDelzant.contMDiff_codRestrict_delzantLevel`: the same statements for the atlas
  of the level of a Delzant polytope.
* `TauCeti.Toric.IsRationalSimple.surjective_fderiv_delzantMomentMap_comp_nsmul`: the level of a
  labeled rational simple polytope is regular.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 29.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008.
-/

public section

noncomputable section

open Module Set Real
open scoped Manifold

namespace TauCeti.Toric

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ}

/-! ### The moment map of the facet torus -/

variable (c) in
/-- The moment map `⟨μ(z), t⟩ = Σ_j t_j (½ |z_j|² + c_j)` of the action of the torus
`(ℝ / 2πℤ)^ι` on `ℂ^ι` by `z_j ↦ exp(-i θ_j) z_j`, normalized by the support constants `c`. In the
real coordinates `z_j = q_j + i p_j` it is the weight-model moment map for the weights `t ↦ -t_j`
plus the constant `Σ_j c_j e_j^*`. -/
def delzantMomentMap (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : StrongDual ℝ (ι → ℝ) :=
  weightMomentMap (fun j ↦ -ContinuousLinearMap.proj j) x + ∑ j, c j • ContinuousLinearMap.proj j

@[simp]
theorem delzantMomentMap_apply (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (t : ι → ℝ) :
    delzantMomentMap c x t = ∑ j, t j * ((x.1 j ^ 2 + x.2 j ^ 2) / 2 + c j) := by
  simp only [delzantMomentMap, add_apply, weightMomentMap_apply, neg_apply,
    ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

variable (c) in
/-- The derivative of the moment map at `x`: `d⟨μ, t⟩ = Σ_j t_j (q_j dq_j + p_j dp_j)`. -/
theorem hasFDerivAt_delzantMomentMap (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    HasFDerivAt (delzantMomentMap c)
      (∑ j, ContinuousLinearMap.smulRight
        (x.1 j • (PiLp.proj 2 (fun _ ↦ ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _) +
          x.2 j • (PiLp.proj 2 (fun _ ↦ ℝ) j).comp (ContinuousLinearMap.snd ℝ _ _) :
            EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ] ℝ)
        (ContinuousLinearMap.proj j : StrongDual ℝ (ι → ℝ)))
      x := by
  refine ((hasFDerivAt_weightMomentMap (fun j ↦ -ContinuousLinearMap.proj j) x).add_const
    (∑ j, c j • ContinuousLinearMap.proj j : StrongDual ℝ (ι → ℝ))).congr_fderiv
      (Finset.sum_congr rfl fun j _ ↦ ?_)
  ext v t <;> simp

variable (c) in
/-- The moment map is smooth. -/
theorem contDiff_delzantMomentMap {n : WithTop ℕ∞} :
    ContDiff ℝ n (delzantMomentMap (ι := ι) c) := by
  have h : delzantMomentMap (ι := ι) c = fun x ↦
      ∑ j, ((x.1 j ^ 2 + x.2 j ^ 2) / 2 + c j) • ContinuousLinearMap.proj j := by
    funext x
    ext t
    simp [mul_comm]
  rw [h]
  refine ContDiff.sum fun j _ ↦ (ContDiff.add ?_ contDiff_const).smul_const _
  have h1 : ContDiff ℝ n fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ x.1 j :=
    ((PiLp.proj 2 (fun _ ↦ ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))).contDiff
  have h2 : ContDiff ℝ n fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ x.2 j :=
    ((PiLp.proj 2 (fun _ ↦ ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))).contDiff
  exact ((h1.pow 2).add (h2.pow 2)).div_const 2

variable (c) in
/-- The moment map is continuous. -/
theorem continuous_delzantMomentMap : Continuous (delzantMomentMap (ι := ι) c) :=
  (contDiff_delzantMomentMap c (n := 0)).continuous

/-- The moment map is invariant under the action of the torus. -/
@[simp]
theorem delzantMomentMap_weightRotation (θ : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    delzantMomentMap c (weightRotation θ x) = delzantMomentMap c x := by
  simp [delzantMomentMap]

/-- The moment map is invariant under the rotation torus. -/
@[simp]
theorem delzantMomentMap_torusRotation (θ : ι → AddCircle (2 * π))
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    delzantMomentMap c (torusRotation θ x) = delzantMomentMap c x := by
  ext t
  simp only [delzantMomentMap_apply, torusRotation_apply_normSq]

/-- **The moment map equation.** The Hamiltonian vector field of the component `⟨μ, t⟩` is the
generator of the rotation `z_j ↦ exp(-i t_j) z_j`. -/
theorem hamiltonianVectorField_delzantMomentMap (t : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    stdSymplecticForm.hamiltonianVectorField (fun y ↦ delzantMomentMap c y t) x =
      weightGenerator (-t) x := by
  -- By definition, `⟨μ, t⟩` is the weight-model component `⟨μ_α, t⟩` plus the constant
  -- `Σ_j c_j t_j`.
  have hf : HasFDerivAt (fun y ↦ delzantMomentMap c y t) _ x :=
    (hasFDerivAt_weightMomentMap_apply (fun j ↦ -ContinuousLinearMap.proj j) t x).add_const
      ((∑ j, c j • ContinuousLinearMap.proj j : StrongDual ℝ (ι → ℝ)) t)
  rw [stdSymplecticForm_hamiltonianVectorField hf]
  ext j <;> simp

/-! ### The level set -/

variable (i u c) in
/-- The zero level `Z` of the moment map `z ↦ μ(z)|_𝔫` of the kernel torus `N_Δ`, whose Lie
algebra is `𝔫 = ker β_ℝ`, where `β_ℝ t = Σ_j t_j i(u_j)`: the points at which `⟨μ, t⟩` vanishes for
every `t ∈ 𝔫` (`TauCeti.Toric.mem_delzantLevel`). -/
def delzantLevel : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  {x | (delzantMomentMap c x).comp
    (LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j))).subtypeL = 0}

theorem mem_delzantLevel {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    x ∈ delzantLevel i u c ↔ ∀ t ∈ LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j)),
      delzantMomentMap c x t = 0 :=
  ⟨fun h t ht ↦ by simpa using DFunLike.congr_fun h ⟨t, ht⟩,
    fun h ↦ ContinuousLinearMap.ext fun t ↦ h t t.property⟩

/-- **The level of a simplex is a weighted sphere.** If the relations between the real normals are
the multiples of `W`, a point `z = q + i p` of `ℂ^ι` lies on the zero level of the moment map of the
kernel torus exactly when `∑ j, W j |z_j|² = -2 ∑ j, W j c j`. -/
theorem mem_delzantLevel_iff_of_ker_eq_span_singleton {W : ι → ℕ}
    (hW : LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j)) =
      ℝ ∙ fun j ↦ (W j : ℝ))
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    x ∈ delzantLevel i u c ↔
      ∑ j, (W j : ℝ) * (x.1 j ^ 2 + x.2 j ^ 2) = -2 * ∑ j, (W j : ℝ) * c j := by
  have hμ : delzantMomentMap c x (fun j ↦ (W j : ℝ)) =
      (∑ j, (W j : ℝ) * (x.1 j ^ 2 + x.2 j ^ 2)) / 2 + ∑ j, (W j : ℝ) * c j := by
    rw [delzantMomentMap_apply, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [mem_delzantLevel, hW]
  constructor
  · intro h
    linarith [hμ.symm.trans (h _ (Submodule.mem_span_singleton_self _))]
  · intro h t ht
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 ht
    rw [map_smul, hμ, smul_eq_mul, h]
    ring

/-- The level is invariant under the action of the torus. -/
@[simp]
theorem weightRotation_mem_delzantLevel_iff (θ : ι → ℝ)
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    weightRotation θ x ∈ delzantLevel i u c ↔ x ∈ delzantLevel i u c := by
  simp [mem_delzantLevel]

/-- The level is invariant under the rotation torus. -/
@[simp]
theorem torusRotation_mem_delzantLevel_iff (θ : ι → AddCircle (2 * π))
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    torusRotation θ x ∈ delzantLevel i u c ↔ x ∈ delzantLevel i u c := by
  simp [mem_delzantLevel]

/-- The action `z_j ↦ exp(-i θ_j) z_j` of the torus `(ℝ / 2πℤ)^ι` on the level `Z`. -/
instance : AddAction (ι → AddCircle (2 * π)) (delzantLevel i u c) where
  -- The underlying point of `θ +ᵥ x` is `torusRotation θ x` by definition, so the action laws
  -- are those of `torusRotation` evaluated at `x`.
  vadd θ x := ⟨torusRotation θ x, (torusRotation_mem_delzantLevel_iff θ).2 x.property⟩
  zero_vadd x := Subtype.ext (DFunLike.congr_fun torusRotation_zero x.val)
  add_vadd θ θ' x := Subtype.ext (DFunLike.congr_fun (torusRotation_add θ θ') x.val)

@[simp]
theorem coe_vadd_delzantLevel (θ : ι → AddCircle (2 * π)) (x : delzantLevel i u c) :
    ((θ +ᵥ x : delzantLevel i u c) : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) =
      torusRotation θ x :=
  (rfl)

instance : ContinuousVAdd (ι → AddCircle (2 * π)) (delzantLevel i u c) :=
  ⟨continuous_induced_rng.2 (continuous_torusRotation.comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))⟩

/-- A point at which `μ = β_ℝ^* y` for some `y ∈ V*` lies on the level. -/
theorem mem_delzantLevel_of_forall_eq {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    {y : StrongDual ℝ V} (hy : ∀ j, (x.1 j ^ 2 + x.2 j ^ 2) / 2 + c j = y (i (u j))) :
    x ∈ delzantLevel i u c := by
  refine mem_delzantLevel.2 fun t ht ↦ ?_
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at ht
  simpa [hy, map_sum, map_smul, smul_eq_mul] using congrArg y ht

/-- **Points of the level.** A point `x` lies on the level exactly when `μ(x) = β_ℝ^* y` for some
`y ∈ V*`, that is `½ |z_j|² + c_j = ⟨y, u_j⟩` for every facet `j`. -/
theorem mem_delzantLevel_iff [FiniteDimensional ℝ V]
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    x ∈ delzantLevel i u c ↔
      ∃ y : StrongDual ℝ V, ∀ j, (x.1 j ^ 2 + x.2 j ^ 2) / 2 + c j = y (i (u j)) := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ mem_delzantLevel_of_forall_eq hy⟩
  -- The functional `μ(x)` vanishes on `ker β_ℝ`, so it factors through `β_ℝ`.
  have hmem : (delzantMomentMap c x : Module.Dual ℝ (ι → ℝ)) ∈
      (LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j))).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 (mem_delzantLevel.1 hx)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨y, hy⟩ := hmem
  refine ⟨LinearMap.toContinuousLinearMap y, fun j ↦ ?_⟩
  have h := LinearMap.congr_fun hy (Pi.single j 1)
  simp only [LinearMap.dualMap_apply, ContinuousLinearMap.coe_coe, delzantMomentMap_apply,
    Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [← h]
  simp [Fintype.linearCombination_apply, Pi.single_apply]

omit [Fintype ι] in
variable (c) in
/-- If `μ(x) = β_ℝ^* y`, then `y` lies in the polytope `Δ`. -/
theorem mem_facetPolyhedron_of_forall_eq {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    {y : StrongDual ℝ V} (hy : ∀ j, (x.1 j ^ 2 + x.2 j ^ 2) / 2 + c j = y (i (u j))) :
    y ∈ facetPolyhedron i u c :=
  mem_facetPolyhedron.2 fun j ↦ by
    rw [← hy j]
    linarith [sq_nonneg (x.1 j), sq_nonneg (x.2 j)]

omit [Fintype ι] in
/-- If `μ(x) = β_ℝ^* y`, the facets active at `y` are those `j` with `z_j = q_j + i p_j = 0`. -/
theorem activeSet_eq_of_forall_eq {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    {y : StrongDual ℝ V} (hy : ∀ j, (x.1 j ^ 2 + x.2 j ^ 2) / 2 + c j = y (i (u j))) :
    activeSet (facetPairing i u) c y = {j | x.1 j = 0 ∧ x.2 j = 0} := by
  ext j
  rw [mem_activeSet, facetPairing_apply, ← hy j, mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg_left (sq_nonneg (x.1 j)) (sq_nonneg (x.2 j))).1
      (by linarith)
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

variable (i u c) in
/-- **The moment image of the level.** The values `y ∈ V*` with `μ(x) = β_ℝ^* y` for some point
`x` of the level form exactly the polytope `Δ`. -/
theorem setOf_exists_mem_delzantLevel :
    {y : StrongDual ℝ V | ∃ x ∈ delzantLevel i u c,
      ∀ j, (x.1 j ^ 2 + x.2 j ^ 2) / 2 + c j = y (i (u j))} = facetPolyhedron i u c := by
  ext y
  refine ⟨fun ⟨x, _, hy⟩ ↦ mem_facetPolyhedron_of_forall_eq c hy, fun hy ↦ ?_⟩
  -- Take `z_j = √(2 (⟨y, u_j⟩ - c_j))`.
  let x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    (WithLp.toLp 2 fun j ↦ √(2 * (y (i (u j)) - c j)), 0)
  have hx : ∀ j, (x.1 j ^ 2 + x.2 j ^ 2) / 2 + c j = y (i (u j)) := fun j ↦ by
    have h : 0 ≤ 2 * (y (i (u j)) - c j) := by linarith [mem_facetPolyhedron.1 hy j]
    simp only [x, Real.sq_sqrt h, PiLp.zero_apply]
    ring
  exact ⟨x, mem_delzantLevel_of_forall_eq hx, hx⟩

/-- **Points of the level with no vanishing coordinate are dense.** If some point of the polytope
`Δ` lies on no facet, then the points `z` of the level with `z_j ≠ 0` for every `j` form a dense
subset of the level. -/
theorem dense_setOf_forall_ne_zero_delzantLevel
    (hne : ∃ y ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c y = ∅) :
    Dense {x : delzantLevel i u c |
      ∀ j, (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).1 j ≠ 0 ∨
        (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).2 j ≠ 0} := by
  -- Let `w` be a point of the level over a point of `Δ` on no facet, so `w_j ≠ 0` for every `j`.
  obtain ⟨y, hy, hy₀⟩ := hne
  rw [← setOf_exists_mem_delzantLevel] at hy
  obtain ⟨w, hw, hwy⟩ := hy
  have hpos (j : ι) : 0 < w.1 j ^ 2 + w.2 j ^ 2 := by
    refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne' fun h ↦ ?_
    have h' : j ∈ activeSet (facetPairing i u) c y := by
      rw [mem_activeSet, facetPairing_apply, ← hwy j, h, zero_div, zero_add]
    simp [hy₀] at h'
  intro x
  -- Membership in the level is affine in the `|z_j|²`. So join `x = q + i p` to a point with the
  -- moduli of `w` by a path with `|z_j|² = (1 - s) |x_j|² + s |w_j|²`, keeping the signs of `q`.
  let z (s : ℝ) : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    (WithLp.toLp 2 fun j ↦ (if 0 ≤ x.val.1 j then 1 else -1) *
      √((1 - s) * x.val.1 j ^ 2 + s * (w.1 j ^ 2 + w.2 j ^ 2)),
      WithLp.toLp 2 fun j ↦ √(1 - s) * x.val.2 j)
  have hz : Continuous z := by fun_prop
  have hz₀ : z 0 = x := by
    ext j
    · by_cases h : 0 ≤ x.val.1 j
      · simp [z, h]
      · simp [z, h, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.1 h)]
    · simp [z]
  have hsq (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (j : ι) : (z s).1 j ^ 2 + (z s).2 j ^ 2 =
      (1 - s) * (x.val.1 j ^ 2 + x.val.2 j ^ 2) + s * (w.1 j ^ 2 + w.2 j ^ 2) := by
    have h₁ : 0 ≤ 1 - s := sub_nonneg.2 hs.2.le
    have h₂ := mul_nonneg h₁ (sq_nonneg (x.val.1 j))
    have h₃ := mul_pos hs.1 (hpos j)
    simp only [z, mul_pow, Real.sq_sqrt h₁, Real.sq_sqrt (add_nonneg h₂ h₃.le), ite_pow, one_pow,
      neg_one_sq, ite_self]
    ring
  have hlim := (hz.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [hz₀] at hlim
  rw [closure_subtype]
  refine mem_closure_of_tendsto hlim
    (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun s hs ↦ ⟨⟨z s, ?_⟩, fun j ↦ ?_, rfl⟩)
  · refine mem_delzantLevel.2 fun t ht ↦ ?_
    have h : delzantMomentMap c (z s) t =
        (1 - s) * delzantMomentMap c x.val t + s * delzantMomentMap c w t := by
      simp only [delzantMomentMap_apply, hsq s hs, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h, mem_delzantLevel.1 x.property t ht, mem_delzantLevel.1 hw t ht, mul_zero, mul_zero,
      add_zero]
  · by_contra! h
    have h₁ := hsq s hs j
    rw [h.1, h.2] at h₁
    nlinarith [mul_pos hs.1 (hpos j), mul_nonneg (sub_nonneg.2 hs.2.le)
      (add_nonneg (sq_nonneg (x.val.1 j)) (sq_nonneg (x.val.2 j)))]

/-- **Compactness of the level.** The level set is compact when the polytope `Δ` is bounded, in
particular for a Delzant polytope. -/
theorem isCompact_delzantLevel [FiniteDimensional ℝ V]
    (hb : Bornology.IsBounded (facetPolyhedron i u c)) : IsCompact (delzantLevel i u c) := by
  have hclosed : IsClosed (delzantLevel i u c) :=
    isClosed_eq ((continuous_delzantMomentMap c).clm_comp continuous_const) continuous_const
  -- Bound `|z_j|² = 2 (⟨y, u_j⟩ - c_j)` using a bound `R` on the polytope.
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  set M : ι → ℝ := fun j ↦ 2 * (R * ‖i (u j)‖ + |c j|)
  have hbound : ∀ x ∈ delzantLevel i u c, ∀ j, x.1 j ^ 2 + x.2 j ^ 2 ≤ M j := by
    intro x hx j
    obtain ⟨y, hy⟩ := mem_delzantLevel_iff.1 hx
    have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 (hR (mem_facetPolyhedron_of_forall_eq c hy))
    have h1 : y (i (u j)) ≤ R * ‖i (u j)‖ :=
      (le_abs_self _).trans ((y.le_opNorm _).trans (by gcongr))
    have h2 := neg_abs_le (c j)
    have h3 := hy j
    simp only [M]
    linarith
  have hnorm : ∀ x ∈ delzantLevel i u c, ∀ z ∈ ({x.1, x.2} : Set (EuclideanSpace ℝ ι)),
      ‖z‖ ≤ √(∑ j, M j) := by
    rintro x hx z hz
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Real.norm_eq_abs, sq_abs]
    rcases hz with rfl | rfl
    · linarith [hbound x hx j, sq_nonneg (x.2 j)]
    · linarith [hbound x hx j, sq_nonneg (x.1 j)]
  refine Metric.isCompact_of_isClosed_isBounded hclosed
    ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨√(∑ j, M j), fun x hx ↦ ?_⟩)
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (hnorm x hx _ (mem_insert _ _)) (hnorm x hx _ (mem_insert_of_mem _ rfl))

/-- The derivative of the moment map `z ↦ μ(z)|_𝔫` of the kernel torus has index `d + n`, where
`d` is the number of facets and `n = dim V`, as soon as the real normals span `V`. -/
theorem index_fderiv_delzantMomentMap_comp
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ContinuousLinearMap.index (𝕜 := ℝ) (fderiv ℝ (fun y ↦ (delzantMomentMap c y).comp
      (LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j))).subtypeL) x) =
        (Fintype.card ι + finrank ℝ V : ℕ) := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (Fintype.linearCombination ℝ fun j ↦ i (u j))
  rw [LinearMap.range_eq_top.2 hβ, finrank_top, finrank_fintype_fun_eq_card] at h
  rw [ContinuousLinearMap.index_eq_of_finiteDimensional, finrank_prod, finrank_euclideanSpace,
    ← LinearMap.toContinuousLinearMap.finrank_eq, Subspace.dual_finrank_eq]
  push_cast
  omega

/-! ### Changes of presentation -/

section Presentation

variable {ι' N' V' : Type*} [Fintype ι'] [AddCommGroup N'] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {i' : N' →+ V'}

/-- **Relabelling the facets.** Listing the facets along a bijection `e : ι' ≃ ι` relabels the
coordinates of the level: `z ∈ ℂ^ι'` lies on the level of `(u ∘ e, c ∘ e)` exactly when
`z ∘ e.symm` lies on the level of `(u, c)`. -/
theorem weightReindex_mem_delzantLevel_iff (e : ι' ≃ ι)
    {x : EuclideanSpace ℝ ι' × EuclideanSpace ℝ ι'} :
    weightReindex e x ∈ delzantLevel i u c ↔ x ∈ delzantLevel i (u ∘ e) (c ∘ e) := by
  simp only [mem_delzantLevel, LinearMap.mem_ker, Fintype.linearCombination_apply,
    delzantMomentMap_apply]
  -- Transport the Lie algebra elements `t : ι → ℝ` along `e`.
  rw [(Equiv.arrowCongr e (Equiv.refl ℝ)).symm.forall_congr_left]
  refine forall_congr' fun t ↦ imp_congr ?_ ?_ <;>
    · refine Eq.congr_left (Fintype.sum_equiv e.symm _ _ fun j ↦ ?_)
      simp

/-- **Translating the polytope.** Adding `⟨y, u_j⟩` to the support constants does not change the
level, since it changes the moment map by `β_ℝ^* y`, which vanishes on the Lie algebra `ker β_ℝ`
of the kernel torus. -/
theorem delzantLevel_add (y : StrongDual ℝ V) :
    delzantLevel i u (fun j ↦ c j + y (i (u j))) = delzantLevel i u c := by
  ext x
  simp only [mem_delzantLevel]
  refine forall₂_congr fun t ht ↦ ?_
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at ht
  have hy : ∑ j, t j * y (i (u j)) = 0 := by simpa [map_sum, smul_eq_mul] using congrArg y ht
  simp only [delzantMomentMap_apply, ← add_assoc, mul_add, Finset.sum_add_distrib, hy, add_zero]

/-- **Changing the lattice.** For a map of lattices `f` and an injective linear map `g` with
`g ∘ i = i' ∘ f`, the mapped normals `f ∘ u` have the same level as `u`, since `β_ℝ` and its
composite with `g` have the same kernel. -/
theorem delzantLevel_comp_left {f : N → N'} {g : V →ₗ[ℝ] V'} (hg : Function.Injective g)
    (hfg : ∀ n, g (i n) = i' (f n)) :
    delzantLevel i' (fun j ↦ f (u j)) c = delzantLevel i u c := by
  have h : LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i' (f (u j))) =
      LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j)) := by
    ext t
    simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, ← hfg, ← map_smul, ← map_sum]
    exact map_eq_zero_iff g hg
  ext x
  simp only [mem_delzantLevel, h]

section Congr

variable (e : ι' ≃ ι) {u' : ι' → N'} {c' : ι' → ℝ}
  (hZ : ∀ x, weightReindex e x ∈ delzantLevel i u c ↔ x ∈ delzantLevel i' u' c')

/-- The relabelling `z ↦ z ∘ e.symm` of coordinates along `e`, as a homeomorphism between the
levels of two presentations whose levels correspond along it. -/
def delzantLevelCongr : delzantLevel i' u' c' ≃ₜ delzantLevel i u c :=
  (weightReindex e).toHomeomorph.subtype fun x ↦ (hZ x).symm

@[simp]
theorem coe_delzantLevelCongr (x : delzantLevel i' u' c') :
    (delzantLevelCongr e hZ x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) = weightReindex e x :=
  (rfl)

@[simp]
theorem coe_delzantLevelCongr_symm (x : delzantLevel i u c) :
    ((delzantLevelCongr e hZ).symm x : EuclideanSpace ℝ ι' × EuclideanSpace ℝ ι') =
      weightReindex e.symm x := by
  rw [← weightReindex_symm]
  rfl

/-- The relabelling of coordinates intertwines the torus actions on the levels, relabelling the
angles along `e`. -/
@[simp]
theorem delzantLevelCongr_vadd (θ : ι' → AddCircle (2 * π)) (x : delzantLevel i' u' c') :
    delzantLevelCongr e hZ (θ +ᵥ x) = (θ ∘ e.symm) +ᵥ delzantLevelCongr e hZ x :=
  Subtype.ext (by
    rw [coe_delzantLevelCongr, coe_vadd_delzantLevel, coe_vadd_delzantLevel, coe_delzantLevelCongr,
      weightReindex_torusRotation])

/-- The inverse relabelling of coordinates intertwines the torus actions on the levels. -/
@[simp]
theorem delzantLevelCongr_symm_vadd (θ : ι → AddCircle (2 * π)) (x : delzantLevel i u c) :
    (delzantLevelCongr e hZ).symm (θ +ᵥ x) = (θ ∘ e) +ᵥ (delzantLevelCongr e hZ).symm x := by
  refine (delzantLevelCongr e hZ).injective ?_
  rw [Homeomorph.apply_symm_apply, delzantLevelCongr_vadd, Homeomorph.apply_symm_apply,
    Function.comp_assoc, e.self_comp_symm, Function.comp_id]

end Congr

end Presentation

/-! ### Simple presentations -/

section Simple

variable [FiniteDimensional ℝ V]

/-- **The infinitesimal action of the kernel torus is free on the level of a simple
presentation.** Suppose that at every point of `Δ` the real normals `i (u j)` of the active facets
are linearly independent. For `t` in the Lie algebra `𝔫 = ker β_ℝ` of the kernel torus, the
generator of `z_j ↦ exp(-i t_j) z_j` vanishes at a point of the level exactly when `t = 0`. -/
theorem weightGenerator_neg_eq_zero_iff
    (hΔ : ∀ y ∈ facetPolyhedron i u c,
      LinearIndepOn ℝ (fun j ↦ i (u j)) (activeSet (facetPairing i u) c y))
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x ∈ delzantLevel i u c) {t : ι → ℝ}
    (ht : t ∈ LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j))) :
    weightGenerator (-t) x = 0 ↔ t = 0 := by
  rw [weightGenerator_apply_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨y, hy⟩ := mem_delzantLevel_iff.1 hx
  -- `t` vanishes off the facets active at `y`, as `z_j ≠ 0` there, so `β_ℝ t = 0` is a linear
  -- relation among the active normals.
  refine funext (Fintype.linearIndepOn_iff.1 (hΔ y (mem_facetPolyhedron_of_forall_eq c hy)) t
    (fun j hj ↦ ?_) (by simpa [Fintype.linearCombination_apply] using ht))
  rw [activeSet_eq_of_forall_eq hy, mem_ofPred_eq, not_and_or] at hj
  simpa using h j hj

/-- **Regularity of the level of a simple presentation.** If at every point of `Δ` the real
normals `i (u j)` of the active facets are linearly independent, then at every point of the level
the derivative of the moment map `z ↦ μ(z)|_𝔫` of the kernel torus is surjective, so `0` is a
regular value. -/
theorem surjective_fderiv_delzantMomentMap_comp
    (hΔ : ∀ y ∈ facetPolyhedron i u c,
      LinearIndepOn ℝ (fun j ↦ i (u j)) (activeSet (facetPairing i u) c y))
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x ∈ delzantLevel i u c) :
    Function.Surjective (fderiv ℝ (fun y ↦ (delzantMomentMap c y).comp
      (LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j))).subtypeL) x) := by
  set 𝔫 := LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j))
  -- Restricted to `𝔫`, `μ` is the weight-model moment map for the weights `t ↦ -t_j` on `𝔫`.
  set α : ι → StrongDual ℝ 𝔫 := fun j ↦ -(ContinuousLinearMap.proj j).comp 𝔫.subtypeL
  have hfun : (fun y ↦ (delzantMomentMap c y).comp 𝔫.subtypeL) = fun y ↦
      weightMomentMap α y + (∑ j, c j • ContinuousLinearMap.proj j).comp 𝔫.subtypeL := by
    funext y
    ext t
    simp only [ContinuousLinearMap.comp_apply, delzantMomentMap, add_apply,
      weightMomentMap_apply, α, neg_apply]
  -- The infinitesimal action of `𝔫` at `x` is injective.
  have hinj : Function.Injective (weightInfinitesimalAction α x) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    have h : weightGenerator (-(t : ι → ℝ)) x = 0 := by
      simpa [α, Pi.neg_def] using ht
    exact Subtype.ext ((weightGenerator_neg_eq_zero_iff hΔ hx t.property).1 h)
  suffices h : LinearMap.range (fderiv ℝ (fun y ↦ (delzantMomentMap c y).comp 𝔫.subtypeL)
      x).toLinearMap = ⊤ from LinearMap.range_eq_top.1 h
  have hd : HasFDerivAt (fun y ↦ (delzantMomentMap c y).comp 𝔫.subtypeL)
      (fderiv ℝ (weightMomentMap α) x) x := by
    rw [hfun]
    exact (hasFDerivAt_weightMomentMap α x).differentiableAt.hasFDerivAt.add_const _
  rw [hd.fderiv, range_fderiv_weightMomentMap]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [← finrank_range_weightInfinitesimalAction, LinearMap.finrank_range_of_inj hinj,
    ← LinearMap.toContinuousLinearMap.finrank_eq, Subspace.dual_finrank_eq]

variable (hΔ : ∀ y ∈ facetPolyhedron i u c,
    LinearIndepOn ℝ (fun j ↦ i (u j)) (activeSet (facetPairing i u) c y))
  (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))

/-- The atlas of the level `Z` of a simple presentation whose real normals span `V`, by the
implicit-function charts of the regular level set of the moment map of the kernel torus. It is
modelled on `Fin (d + n) → ℝ`, where `d` is the number of facets and `n = dim V`. -/
@[instance_reducible]
def delzantLevelChartedSpace :
    ChartedSpace (Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c) :=
  levelSetChartedSpace
    (f := fun y ↦ (delzantMomentMap c y).comp
      (LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j))).subtypeL)
    (fun _ _ ↦ ((contDiff_delzantMomentMap c).clm_comp contDiff_const).hasStrictFDerivAt
      one_ne_zero)
    (fun _ _ ↦ ContinuousLinearMap.isFredholm_of_finiteDimensional _)
    (fun _ hx ↦ surjective_fderiv_delzantMomentMap_comp hΔ hx)
    (fun _ _ ↦ index_fderiv_delzantMomentMap_comp hβ _)

/-- **The level of a simple presentation is a smooth manifold** of dimension `d + n` when the real
normals span `V`, indeed a `C^m` manifold for every `m`, including the analytic case `m = ω`, for
the atlas `TauCeti.Toric.delzantLevelChartedSpace`. -/
theorem isManifold_delzantLevel (m : WithTop ℕ∞) :
    letI := delzantLevelChartedSpace hΔ hβ
    IsManifold 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) m (delzantLevel i u c) :=
  isManifold_levelSet _ _ _ _ fun _ _ ↦
    ((contDiff_delzantMomentMap c).clm_comp contDiff_const).contDiffAt

/-- The inclusion of the level `Z` into `ℂ^ι` is smooth for the atlas
`TauCeti.Toric.delzantLevelChartedSpace`. -/
theorem contMDiff_coe_delzantLevel {m : WithTop ℕ∞} :
    letI := delzantLevelChartedSpace hΔ hβ
    ContMDiff 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) m
      ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  contMDiff_coe_levelSet _ _ _ _ fun _ _ ↦
    ((contDiff_delzantMomentMap c).clm_comp contDiff_const).contDiffAt

/-- The inclusion of the level `Z` into `ℂ^ι` is an immersion, for the atlas
`TauCeti.Toric.delzantLevelChartedSpace`. -/
theorem injective_mfderiv_coe_delzantLevel (x : delzantLevel i u c) :
    letI := delzantLevelChartedSpace hΔ hβ
    Function.Injective (mfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) x) :=
  injective_mfderiv_coe_levelSet _ _ _ _ x

/-- **The tangent space of the level.** The differential at `x` of the inclusion of the level `Z`
into `ℂ^ι` has range the kernel of the derivative at `x` of the moment map `z ↦ μ(z)|_𝔫` of the
kernel torus. -/
theorem range_mfderiv_coe_delzantLevel (x : delzantLevel i u c) :
    letI := delzantLevelChartedSpace hΔ hβ
    LinearMap.range (mfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) x).toLinearMap =
      LinearMap.ker (fderiv ℝ (fun y ↦ (delzantMomentMap c y).comp
        (LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j))).subtypeL) x).toLinearMap :=
  range_mfderiv_coe_levelSet _ _ _ _ x

/-- **Maps into the level.** A `C^m` map into `ℂ^ι` with values in the level `Z` is a `C^m` map
into `Z`, for the atlas `TauCeti.Toric.delzantLevelChartedSpace`. -/
theorem contMDiff_codRestrict_delzantLevel {E' H M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace M]
    [ChartedSpace H M] {m : WithTop ℕ∞} {g : M → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hg : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) m g)
    (hgZ : ∀ x, g x ∈ delzantLevel i u c) :
    letI := delzantLevelChartedSpace hΔ hβ
    ContMDiff I 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) m
      (fun x ↦ (⟨g x, hgZ x⟩ : delzantLevel i u c)) :=
  ContMDiff.codRestrict_levelSet
    (f := fun y ↦ (delzantMomentMap c y).comp
      (LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j))).subtypeL) (c := 0)
    (fun _ _ ↦ ((contDiff_delzantMomentMap c).clm_comp contDiff_const).hasStrictFDerivAt
      one_ne_zero)
    (fun _ _ ↦ ContinuousLinearMap.isFredholm_of_finiteDimensional _)
    (fun _ hx ↦ surjective_fderiv_delzantMomentMap_comp hΔ hx)
    (fun _ _ ↦ index_fderiv_delzantMomentMap_comp hβ _) hg hgZ

end Simple

/-! ### Delzant polytopes -/

namespace IsDelzant

variable [FiniteDimensional ℝ V] (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
include hΔ

/-- At a point `x` of the level there is a smooth vertex `v` of `Δ` such that `z_j ≠ 0` for every
facet `j` that is not active at `v`. -/
private theorem exists_isSmoothVertex_of_mem_delzantLevel
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x ∈ delzantLevel i u c) :
    ∃ v, IsSmoothVertex i u c v ∧
      ∀ j ∉ activeSet (facetPairing i u) c v, x.1 j ≠ 0 ∨ x.2 j ≠ 0 := by
  obtain ⟨y, hy⟩ := mem_delzantLevel_iff.1 hx
  obtain ⟨v, hv, hsub⟩ :=
    exists_mem_extremePoints_activeSet_subset hΔ.isCompact (mem_facetPolyhedron_of_forall_eq c hy)
  refine ⟨v, hΔ.isSmoothVertex v hv, fun j hj ↦ ?_⟩
  have hj' : j ∉ activeSet (facetPairing i u) c y := fun h ↦ hj (hsub h)
  rw [activeSet_eq_of_forall_eq hy, mem_ofPred_eq, not_and_or] at hj'
  exact hj'

include hi in
/-- **The kernel torus acts freely on the level.** Let `t` be a lift of an element of the kernel
torus `N_Δ ⊆ (ℝ / 2πℤ)^ι`. The rotation `z_j ↦ exp(-i t_j) z_j` fixes a point of the level exactly
when the element is trivial. -/
theorem weightRotation_neg_eq_self_iff {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hx : x ∈ delzantLevel i u c) {t : ι → ℝ}
    (ht : (fun j ↦ (t j : AddCircle (2 * π))) ∈ (facetTorusHom i u (2 * π)).ker) :
    weightRotation (-t) x = x ↔ (fun j ↦ (t j : AddCircle (2 * π))) = 0 := by
  rw [weightRotation_neg_apply_eq_self_iff]
  constructor
  · intro h
    obtain ⟨v, hv, hvx⟩ := hΔ.exists_isSmoothVertex_of_mem_delzantLevel hx
    exact eq_zero_of_mem_ker_facetTorusHom hi (isSmoothVertex_def.1 hv) ht fun j hj ↦
      h j (hvx j hj)
  · exact fun h j _ ↦ congrFun h j

include hi in
/-- **The infinitesimal action of the kernel torus is free on the level.** For `t` in the Lie
algebra `𝔫 = ker β_ℝ` of the kernel torus, the generator of `z_j ↦ exp(-i t_j) z_j` vanishes at
a point of the level exactly when `t = 0`. -/
theorem weightGenerator_neg_eq_zero_iff {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hx : x ∈ delzantLevel i u c) {t : ι → ℝ}
    (ht : t ∈ LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j))) :
    weightGenerator (-t) x = 0 ↔ t = 0 :=
  Toric.weightGenerator_neg_eq_zero_iff
    (fun _ ↦ hΔ.isRationalSimple.linearIndepOn_real_activeSet hi) hx ht

include hi in
/-- The atlas of the level `Z` of a Delzant polytope, the atlas
`TauCeti.Toric.delzantLevelChartedSpace` of the level of a simple presentation. It is modelled on
`Fin (d + n) → ℝ`, where `d` is the number of facets and `n = dim V`. -/
-- `expose` makes this atlas unfold, in importing modules, to the simple-presentation atlas
-- `Toric.delzantLevelChartedSpace` of the derived hypotheses. The one-line `IsDelzant`
-- specializations in `Quotient/Manifold.lean` and `Quotient/Symplectic.lean` (and the
-- `Toric.mfderiv_coe_fundamentalVectorField` step of
-- `IsDelzant.exists_mfderiv_delzantQuotientMk_eq_zero`) rely on this definitional equality
-- to apply the general lemmas stated for that atlas.
@[expose, instance_reducible]
def delzantLevelChartedSpace :
    ChartedSpace (Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c) :=
  Toric.delzantLevelChartedSpace (fun _ ↦ hΔ.isRationalSimple.linearIndepOn_real_activeSet hi)
    (surjective_linearCombination_real hi.span_range_eq_top hΔ.surjective_linearCombination)

include hi in
/-- **The level is a smooth manifold** of dimension `d + n`, indeed a `C^m` manifold for every `m`,
including the analytic case `m = ω`, for the atlas
`TauCeti.Toric.IsDelzant.delzantLevelChartedSpace`. -/
theorem isManifold_delzantLevel (m : WithTop ℕ∞) :
    letI := hΔ.delzantLevelChartedSpace hi
    IsManifold 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) m (delzantLevel i u c) :=
  Toric.isManifold_delzantLevel _ _ m

include hi in
/-- The inclusion of the level `Z` into `ℂ^ι` is smooth for the atlas
`TauCeti.Toric.IsDelzant.delzantLevelChartedSpace`. -/
theorem contMDiff_coe_delzantLevel {m : WithTop ℕ∞} :
    letI := hΔ.delzantLevelChartedSpace hi
    ContMDiff 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) m
      ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  Toric.contMDiff_coe_delzantLevel _ _

include hi in
/-- The inclusion of the level `Z` into `ℂ^ι` is an immersion, for the atlas
`TauCeti.Toric.IsDelzant.delzantLevelChartedSpace`. -/
theorem injective_mfderiv_coe_delzantLevel (x : delzantLevel i u c) :
    letI := hΔ.delzantLevelChartedSpace hi
    Function.Injective (mfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) x) :=
  Toric.injective_mfderiv_coe_delzantLevel _ _ x

include hi in
/-- **The tangent space of the level.** The differential at `x` of the inclusion of the level `Z`
into `ℂ^ι` has range the kernel of the derivative at `x` of the moment map `z ↦ μ(z)|_𝔫` of the
kernel torus. -/
theorem range_mfderiv_coe_delzantLevel (x : delzantLevel i u c) :
    letI := hΔ.delzantLevelChartedSpace hi
    LinearMap.range (mfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) x).toLinearMap =
      LinearMap.ker (fderiv ℝ (fun y ↦ (delzantMomentMap c y).comp
        (LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (u j))).subtypeL) x).toLinearMap :=
  Toric.range_mfderiv_coe_delzantLevel _ _ x

include hi in
/-- **Maps into the level.** A `C^m` map into `ℂ^ι` with values in the level `Z` is a `C^m` map
into `Z`, for the atlas `TauCeti.Toric.IsDelzant.delzantLevelChartedSpace`. -/
theorem contMDiff_codRestrict_delzantLevel {E' H M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace M]
    [ChartedSpace H M] {m : WithTop ℕ∞} {g : M → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hg : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) m g)
    (hgZ : ∀ x, g x ∈ delzantLevel i u c) :
    letI := hΔ.delzantLevelChartedSpace hi
    ContMDiff I 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) m
      (fun x ↦ (⟨g x, hgZ x⟩ : delzantLevel i u c)) :=
  Toric.contMDiff_codRestrict_delzantLevel _ _ hg hgZ

end IsDelzant

/-! ### Labeled rational simple polytopes -/

namespace IsRationalSimple

variable [FiniteDimensional ℝ V] {m : ι → ℕ}

/-- **Regularity of the level of a labeled polytope.** Let `(u, c)` be a rational simple
presentation in an integral lattice, with positive labels `m j`. At every point of the level of the
labeled presentation `(m j • u j, m j * c j)`, the derivative of the moment map
`z ↦ μ(z)|_𝔫` of the labeled kernel torus is surjective, so `0` is a regular value. -/
theorem surjective_fderiv_delzantMomentMap_comp_nsmul (hΔ : IsRationalSimple i u c)
    (hi : IsIntegralLattice i) (hm : ∀ j, m j ≠ 0) {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hx : x ∈ delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j)) :
    Function.Surjective (fderiv ℝ (fun y ↦ (delzantMomentMap (fun j ↦ m j * c j) y).comp
      (LinearMap.ker (Fintype.linearCombination ℝ fun j ↦ i (m j • u j))).subtypeL) x) :=
  Toric.surjective_fderiv_delzantMomentMap_comp
    (fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm) hx

end IsRationalSimple

end TauCeti.Toric
