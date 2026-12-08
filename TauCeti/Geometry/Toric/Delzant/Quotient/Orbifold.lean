/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.FiniteIsotropy
public import TauCeti.Geometry.Symplectic.Manifold.Opens
public import TauCeti.Geometry.Toric.Delzant.Quotient.Symplectic

import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Topology.Algebra.GroupAction.SliceChart

/-!
# Symplectic orbifold charts on the quotients of simple and labeled polytopes

Let `i : N →+ V` be an integral lattice and `(u, c)` a facet presentation of a polytope
`Δ = {y ∈ V* | c j ≤ ⟨y, u j⟩ for every j}` that is *simple*: at every point of `Δ` the real
normals `i (u j)` of the active facets are linearly independent, and they span `V`. Delzant's
construction still applies: the zero level `Z ⊆ ℂ^ι` of the moment map of the kernel torus
`N_Δ ⊆ (ℝ / 2πℤ)^ι` is a smooth manifold (`TauCeti.Toric.delzantLevelChartedSpace`), and the
quotient `M_Δ = Z / N_Δ` is the Delzant quotient `TauCeti.Toric.DelzantQuotient i u c`. Unless the
active normals at each vertex form a lattice basis, `N_Δ` does not act freely on `Z`, so `M_Δ` is
not a manifold. This file shows that it is a symplectic orbifold, by constructing orbifold charts
that carry the reduced symplectic form.

This is the situation of Lerman and Tolman's classification of compact symplectic toric orbifolds.
A rational simple polytope with positive integer labels `m j` on its facets is realized by
Delzant's construction for the *labeled* presentation `(m j • u j, m j * c j)`, which is again
simple and spanning (`TauCeti.Toric.IsRationalSimple.linearIndepOn_real_activeSet_nsmul`,
`TauCeti.Toric.surjective_linearCombination_real_nsmul_iff`), and whose kernel torus has the
finite isotropy groups computed in `TauCeti.Geometry.Toric.Delzant.Isotropy`.

* **The orbit directions.** Every element `t` of the Lie algebra `𝔫 = ker β_ℝ` is the velocity of
  the one-parameter subgroup `s ↦ [s t]` of the kernel torus, so the differential at the identity of
  the inclusion of the kernel torus into `(ℝ / 2πℤ)^ι` maps its Lie algebra onto `𝔫`
  (`TauCeti.Toric.IsIntegralLattice.exists_mfderiv_toAdd_coe_kernelTorus_eq`). Hence the orbit
  tangent space of the kernel torus at `x ∈ Z` consists exactly of the tangent vectors carried into
  `𝔫 · x` (`TauCeti.Toric.orbitTangent_fundamental_kernelTorus`), and its isotropy algebra is
  trivial, as the infinitesimal action of `𝔫` is free on the level of a simple presentation
  (`TauCeti.Toric.isotropy_fundamental_kernelTorus_eq_bot`). The kernel torus therefore acts locally
  freely on `Z`, with finite stabilizers, since it is compact.
* **The level form on slices.** The null directions of the restriction `i^* ω` of the standard
  symplectic form `ω` of `ℂ^ι` to `Z` are those carried into `𝔫 · x`
  (`TauCeti.Toric.ker_bilinFormAt_mpullback_coe_delzantLevel`), that is the orbit directions. So
  `i^* ω` pulls back to a nondegenerate form on every submanifold of `Z` transverse to the orbits
  (`TauCeti.Toric.eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero`,
  `TauCeti.Toric.isSymplectic_mpullback_slice`).
* **Orbifold charts.** At every point `x` of `Z`, the finite-isotropy slice theorem
  (`ProperSMul.exists_slice_of_isotropy_eq_bot`) gives a slice `s : U → Z` through `x`, on an open
  neighbourhood `U` of `0` in a complement of the orbit tangent space, invariant under the linear
  action of the finite stabilizer `K` of `x`. Points of `U` lie in one orbit of `N_Δ` exactly when
  they lie in one orbit of `K`, and `v ↦ [s v]` is a continuous open map `U → M_Δ`, so it
  identifies `U / K` with an open subset of `M_Δ`. The pullback of `ω` along `i ∘ s` is a
  `K`-invariant symplectic form on `U` (`TauCeti.Toric.exists_slice_isSymplectic_mpullback`). For a
  labeled rational simple polytope this gives the symplectic orbifold charts of Lerman–Tolman's
  toric orbifold (`TauCeti.Toric.IsRationalSimple.exists_slice_isSymplectic_mpullback_nsmul`), in
  which every element of the isotropy group is retained.

For a Delzant polytope the stabilizers are trivial, the charts are the slice charts of the quotient
manifold, and the form is the symplectic form
`TauCeti.Toric.IsDelzant.delzantQuotientSymplecticForm` of `M_Δ` read in them.

## Main results

* `TauCeti.Toric.orbitTangent_fundamental_kernelTorus`: the orbit tangent spaces of the kernel
  torus in the level are the tangent vectors carried into `𝔫 · x`.
* `TauCeti.Toric.isotropy_fundamental_kernelTorus_eq_bot`: the kernel torus acts locally freely on
  the level of a simple presentation.
* `TauCeti.Toric.exists_slice_isSymplectic_mpullback`: symplectic orbifold charts on the Delzant
  quotient of a simple presentation.
* `TauCeti.Toric.IsRationalSimple.exists_slice_isSymplectic_mpullback_nsmul`: symplectic orbifold
  charts on the toric orbifold of a labeled rational simple polytope.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Sections 2 and 9.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 24.5 and 29.
-/

public section

noncomputable section

open Manifold Module Set Real TauCeti.Lie TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.Toric

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ}

/-! ### The kernel torus on the level of a simple presentation -/

variable [FiniteDimensional ℝ V]

section Simple

variable (hΔ : ∀ y ∈ facetPolyhedron i u c,
    LinearIndepOn ℝ (fun j ↦ i (u j)) (activeSet (facetPairing i u) c y))
  (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
  (hi : IsIntegralLattice i)

/-- **The orbit directions of the kernel torus.** The tangent space at `x` of the orbit of the
kernel torus through a point `x` of the level `Z` of a simple presentation consists of the tangent
vectors of `Z` whose images in `ℂ^ι` lie in the orbit directions `𝔫 · x`. -/
theorem orbitTangent_fundamental_kernelTorus (x : delzantLevel i u c) :
    letI := delzantLevelChartedSpace hΔ hβ
    letI := (kernelTorusData i u hi).chartedSpace
    haveI := (kernelTorusData i u hi).lieGroup
    haveI := isManifold_delzantLevel hΔ hβ ∞
    haveI := contMDiffSMul_kernelTorus hΔ hβ hi
    (InfinitesimalAction.fundamental 𝓘(ℝ, kernelTorusLieAlgebra i u) (kernelTorus i u)
        𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c)).orbitTangent x =
      (kernelTorusOrbitTangent i u x).comap
        (mfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
          ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) x).toLinearMap := by
  let _ := delzantLevelChartedSpace hΔ hβ
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := isManifold_delzantLevel hΔ hβ ∞
  have := contMDiffSMul_kernelTorus hΔ hβ hi
  refine le_antisymm (fun v hv ↦ ?_) fun v hv ↦ ?_
  · obtain ⟨ξ, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ x).1 hv
    refine Submodule.mem_comap.2 ?_
    rw [InfinitesimalAction.fundamental_apply]
    exact mfderiv_coe_fundamentalVectorField_mem hΔ hβ hi x ξ
  · -- `v` is carried to the generator of some `t ∈ 𝔫`, which is the image of a fundamental field.
    obtain ⟨t, ht, hvt⟩ := mem_kernelTorusOrbitTangent.1 hv
    obtain ⟨ξ, hξ⟩ := hi.exists_mfderiv_toAdd_coe_kernelTorus_eq ht
    have h := mfderiv_coe_fundamentalVectorField hΔ hβ hi x ξ
    rw [hξ] at h
    obtain rfl := injective_mfderiv_coe_delzantLevel hΔ hβ x (h.trans hvt)
    exact (InfinitesimalAction.mem_orbitTangent_iff _ x).2
      ⟨ξ, congrFun (InfinitesimalAction.fundamental_apply (M := delzantLevel i u c) ξ) x⟩

/-- **The kernel torus acts locally freely on the level** of a simple presentation: its isotropy
algebra at every point of the level is trivial. A fundamental vector field vanishing at `x` is the
generator of an element of `𝔫` vanishing at `x`, which is zero since the infinitesimal action of `𝔫`
is free on the level. -/
theorem isotropy_fundamental_kernelTorus_eq_bot (x : delzantLevel i u c) :
    letI := delzantLevelChartedSpace hΔ hβ
    letI := (kernelTorusData i u hi).chartedSpace
    haveI := (kernelTorusData i u hi).lieGroup
    haveI := isManifold_delzantLevel hΔ hβ ∞
    haveI := contMDiffSMul_kernelTorus hΔ hβ hi
    (InfinitesimalAction.fundamental 𝓘(ℝ, kernelTorusLieAlgebra i u) (kernelTorus i u)
        𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c)).isotropy x = ⊥ := by
  let _ := delzantLevelChartedSpace hΔ hβ
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := isManifold_delzantLevel hΔ hβ ∞
  have := contMDiffSMul_kernelTorus hΔ hβ hi
  rw [InfinitesimalAction.isotropy_eq_bot_iff, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ξ hξ
  have h := mfderiv_coe_fundamentalVectorField hΔ hβ hi x ξ
  rw [InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply] at hξ
  rw [hξ, map_zero] at h
  have ht := (weightGenerator_neg_eq_zero_iff hΔ x.property
    (hi.mfderiv_toAdd_coe_kernelTorus_mem ξ)).1 h.symm
  -- The angles of the kernel torus are its points, so `ht` says that the differential at `1` of
  -- the inclusion of the kernel torus kills `ξ`; that differential is injective.
  exact (kernelTorusData i u hi).injective_mfderiv_subtypeVal 1 (ht.trans (map_zero _).symm)

/-- **The level form is nondegenerate on slices.** Let `s : S → Z` be a map into the level of a
simple presentation whose differential at `v` is injective with image a complement of the orbit
tangent space of the kernel torus at `s v`. Then the pullback of the standard symplectic form `ω` of
`ℂ^ι` along `i ∘ s`, for the inclusion `i` of the level, is nondegenerate at `v`: a tangent vector
`w` at `v` with `ω(d(i ∘ s) w, d(i ∘ s) w') = 0` for every `w'` is zero. -/
theorem eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero {ES HS S : Type*} [NormedAddCommGroup ES]
    [NormedSpace ℝ ES] [TopologicalSpace HS] {J : ModelWithCorners ℝ ES HS} [TopologicalSpace S]
    [ChartedSpace HS S] (s : S → delzantLevel i u c) {v : S} :
    letI := delzantLevelChartedSpace hΔ hβ
    letI := (kernelTorusData i u hi).chartedSpace
    haveI := (kernelTorusData i u hi).lieGroup
    haveI := isManifold_delzantLevel hΔ hβ ∞
    haveI := contMDiffSMul_kernelTorus hΔ hβ hi
    Function.Injective (mfderiv J 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) s v) →
      IsCompl ((InfinitesimalAction.fundamental 𝓘(ℝ, kernelTorusLieAlgebra i u) (kernelTorus i u)
          𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c)).orbitTangent (s v))
        (LinearMap.range
          (mfderiv J 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) s v).toLinearMap) →
      ∀ w : TangentSpace J v,
        (∀ w', SmoothBundleForm.eval₂ stdSymplecticForm.constSmooth
            (s v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
            (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
              (fun y ↦ (s y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) v w)
            (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
              (fun y ↦ (s y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) v w') = 0) →
          w = 0 := by
  let _ := delzantLevelChartedSpace hΔ hβ
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := isManifold_delzantLevel hΔ hβ ∞
  have := contMDiffSMul_kernelTorus hΔ hβ hi
  intro hinj hcompl w hw
  -- Where `s` is not differentiable its differential vanishes, so injectivity forces `w = 0`.
  by_cases hs : MDifferentiableAt J 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) s v
  swap
  · exact hinj (by rw [mfderiv_zero_of_not_mdifferentiableAt hs]; rfl)
  set ds := mfderiv J 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) s v
  set di := mfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
    𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    ((↑) : delzantLevel i u c → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (s v)
  -- The differential of `i ∘ s` is `di ∘ ds`.
  have hcomp (w : TangentSpace J v) : mfderiv J 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      (fun y ↦ (s y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) v w = di (ds w) :=
    mfderiv_comp_apply (I' := 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (g := Subtype.val) v
      ((contMDiff_coe_delzantLevel hΔ hβ (m := ∞)).mdifferentiableAt (by simp)) hs w
  -- The level form is nondegenerate on the image of `ds`, a complement of its kernel, the
  -- orbit tangent space.
  have hker := (ker_bilinFormAt_mpullback_coe_delzantLevel hΔ hβ (s v)).trans
    (orbitTangent_fundamental_kernelTorus hΔ hβ hi (s v)).symm
  have hnd := (SmoothForm.isAlt_bilinFormAt _ _).isRefl.nondegenerate_restrict_of_isCompl_ker
    (hker.symm ▸ hcompl).symm
  have hzero : (⟨ds w, w, rfl⟩ : LinearMap.range ds.toLinearMap) = 0 :=
    hnd.1 _ fun ⟨_, w', hw'⟩ ↦ by
      subst hw'
      have h2 := hw w'
      rw [hcomp, hcomp] at h2
      rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
        SmoothForm.bilinFormAt_apply, SmoothForm.eval₂_mpullback]
      exact h2
  -- So `ds w = 0`, and `ds` is injective.
  exact hinj ((congrArg Subtype.val hzero).trans (map_zero ds).symm)

/-- **The level form is symplectic on slices.** Let `s : W → Z` be a map into the level of a
simple presentation, smooth on an open subset `U` of `W`, whose slice map `(g, v) ↦ g • s v` is a
local diffeomorphism on `N_Δ × U`. Then the standard symplectic form of `ℂ^ι`, pulled back to `U`
along `i ∘ s` for the inclusion `i` of the level, is a symplectic form on `U`. -/
theorem isSymplectic_mpullback_slice {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {s : W → delzantLevel i u c} {U : Opens W}
    (hs : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞
      (fun v : U ↦ (s v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))) :
    letI := delzantLevelChartedSpace hΔ hβ
    letI := (kernelTorusData i u hi).chartedSpace
    ContMDiffOn 𝓘(ℝ, W) 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) ∞ s U →
      IsLocalDiffeomorphOn (𝓘(ℝ, kernelTorusLieAlgebra i u).prod 𝓘(ℝ, W))
        𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) ∞
        (fun p : kernelTorus i u × W ↦ p.1 • s p.2) (univ ×ˢ (U : Set W)) →
      SmoothTwoForm.IsSymplectic (SmoothForm.mpullback _ hs stdSymplecticForm.constSmooth) := by
  let _ := delzantLevelChartedSpace hΔ hβ
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := (kernelTorusData i u hi).finiteDimensional
  have := isManifold_delzantLevel hΔ hβ ∞
  have := contMDiffSMul_kernelTorus hΔ hβ hi
  intro hsU hloc
  refine ⟨(SymplecticForm.isClosed_constSmooth stdSymplecticForm).mpullback _ hs, ?_⟩
  -- Nondegeneracy: the slice is transverse to the orbits at each of its points.
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro v w hw
  have hvU : (v : W) ∈ (U : Set W) := v.property
  obtain ⟨-, hinj, hcompl⟩ := (isLocalDiffeomorphAt_smul_slice_iff
    (I := 𝓘(ℝ, kernelTorusLieAlgebra i u)) hsU U.isOpen hvU).1 (hloc ⟨(1, v), mem_univ _, hvU⟩)
  refine eq_zero_of_forall_eval₂_mfderiv_slice_eq_zero hΔ hβ hi s hinj hcompl w fun w' ↦ ?_
  -- On the open set `U` the differential of `i ∘ s` is that of the slice map on `W`.
  exact (SmoothTwoForm.eval₂_mpullback_comp_subtype_val
    (g := fun y : W ↦ (s y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) hs _ v w w').symm.trans
    (hw w')

/-- **Symplectic orbifold charts on the Delzant quotient of a simple presentation.** Let `(u, c)`
be a simple presentation in an integral lattice whose real normals span `V`, and let `x` be a point
of its level `Z`. The stabilizer `K` of `x` in the kernel torus is finite, and there are a
complement `W` of the orbit tangent space of the kernel torus in `T_x Z`, the representation `ρ` of
`K` on `W` by the differentials `dk_x`, a slice `s : W → Z` through `s 0 = x` with derivative the
inclusion of `W` at `0`, and an open neighbourhood `U` of `0` in `W`, such that

* the slice map `(g, v) ↦ g • s v` is a local diffeomorphism on `N_Δ × U`;
* each `k ∈ K` maps `U` to itself by `ρ k`, through maps `r k : U → U`, and `s (ρ k v) = k • s v`;
* for `v, w ∈ U`, an element `g` of the kernel torus carries `s v` to `s w` exactly when `g ∈ K`
  and `ρ g v = w`;
* the map `v ↦ [s v]` from `U` to the Delzant quotient is continuous and open;
* the standard symplectic form of `ℂ^ι`, pulled back to `U` along `i ∘ s` for the inclusion `i` of
  the level, is a symplectic form on `U`, invariant under each `r k`.

So `v ↦ [s v]` identifies `U / K` with an open neighbourhood of `[x]` in the Delzant quotient: an
orbifold chart, on which the reduced symplectic form is a symplectic form invariant under the
arrows `ρ k`. Every element of `K` is retained. -/
theorem exists_slice_isSymplectic_mpullback (x : delzantLevel i u c) :
    letI := delzantLevelChartedSpace hΔ hβ
    letI := (kernelTorusData i u hi).chartedSpace
    haveI := (kernelTorusData i u hi).lieGroup
    haveI := isManifold_delzantLevel hΔ hβ ∞
    haveI := contMDiffSMul_kernelTorus hΔ hβ hi
    (MulAction.stabilizer (kernelTorus i u) x : Set (kernelTorus i u)).Finite ∧
    ∃ (W : Submodule ℝ (Fin (Fintype.card ι + finrank ℝ V) → ℝ))
      (ρ : ContRepresentation ℝ (MulAction.stabilizer (kernelTorus i u) x) W)
      (s : W → delzantLevel i u c) (U : Opens W)
      (r : MulAction.stabilizer (kernelTorus i u) x → U → U)
      (hs : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞
        (fun v : U ↦ (s v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)))
      (hr : ∀ k, ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, W) ∞ (r k)),
      IsCompl ((InfinitesimalAction.fundamental 𝓘(ℝ, kernelTorusLieAlgebra i u) (kernelTorus i u)
          𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c)).orbitTangent x) W ∧
      (∀ k v, (ρ k v : Fin (Fintype.card ι + finrank ℝ V) → ℝ) =
        mfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          (fun y : delzantLevel i u c ↦ (k : kernelTorus i u) • y) x
          (v : Fin (Fintype.card ι + finrank ℝ V) → ℝ)) ∧
      (0 : W) ∈ U ∧ s 0 = x ∧
      (∀ v : W, mfderiv 𝓘(ℝ, W) 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) s 0 v =
        (v : Fin (Fintype.card ι + finrank ℝ V) → ℝ)) ∧
      IsLocalDiffeomorphOn (𝓘(ℝ, kernelTorusLieAlgebra i u).prod 𝓘(ℝ, W))
        𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) ∞
        (fun p : kernelTorus i u × W ↦ p.1 • s p.2) (univ ×ˢ (U : Set W)) ∧
      (∀ k (v : U), (r k v : W) = ρ k v ∧ s (ρ k v) = (k : kernelTorus i u) • s v) ∧
      (∀ g : kernelTorus i u, ∀ v ∈ U, ∀ w ∈ U,
        g • s v = s w ↔ ∃ hg : g ∈ MulAction.stabilizer (kernelTorus i u) x, ρ ⟨g, hg⟩ v = w) ∧
      Continuous (fun v : U ↦ DelzantQuotient.mk (s v)) ∧
      IsOpenMap (fun v : U ↦ DelzantQuotient.mk (s v)) ∧
      SmoothTwoForm.IsSymplectic (SmoothForm.mpullback _ hs stdSymplecticForm.constSmooth) ∧
      ∀ k, SmoothForm.mpullback (r k) (hr k)
          (SmoothForm.mpullback _ hs stdSymplecticForm.constSmooth) =
        SmoothForm.mpullback _ hs stdSymplecticForm.constSmooth := by
  let _ := delzantLevelChartedSpace hΔ hβ
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := (kernelTorusData i u hi).finiteDimensional
  have := isManifold_delzantLevel hΔ hβ ∞
  have := contMDiffSMul_kernelTorus hΔ hβ hi
  have := properSMul_kernelTorus (u := u) (c := c) hi
  have hiso := isotropy_fundamental_kernelTorus_eq_bot hΔ hβ hi x
  obtain ⟨W, ρ, s, U, hcomplW, hρ, hU, h0U, hs0, hsL, hsU, hloc, hUinv, hiff⟩ :=
    ProperSMul.exists_slice_of_isotropy_eq_bot 𝓘(ℝ, kernelTorusLieAlgebra i u) hiso
  let U' : Opens W := ⟨U, hU⟩
  have hsU' : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) ∞
      (fun v : U' ↦ s v) := fun v ↦
    ((hsU v v.property).contMDiffAt (hU.mem_nhds v.property)).comp v
      contMDiff_subtypeVal.contMDiffAt
  have hcoe := contMDiff_coe_delzantLevel hΔ hβ (m := ∞)
  have hs : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞
      (fun v : U' ↦ (s v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) := hcoe.comp hsU'
  let r (k : MulAction.stabilizer (kernelTorus i u) x) (v : U') : U' :=
    ⟨ρ k v, (hUinv k v v.property).1⟩
  have hr (k) : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, W) ∞ (r k) :=
    (ContMDiff.subtypeVal_comp_iff U' (r k)).1
      ((ρ k).contDiff.contMDiff.comp contMDiff_subtypeVal)
  -- The chart map to the Delzant quotient is the chart map to the orbit space, read through the
  -- homeomorphism of the two quotients.
  have hmk : (fun v : U' ↦ DelzantQuotient.mk (s v)) =
      (DelzantQuotient.homeomorphOrbitRelQuotient i u c).symm ∘
        fun v : U' ↦ Quotient.mk (MulAction.orbitRel (kernelTorus i u) (delzantLevel i u c))
          (s v) :=
    funext fun v ↦ (DelzantQuotient.homeomorphOrbitRelQuotient_symm_mk (s v)).symm
  refine ⟨ProperSMul.finite_stabilizer_of_isotropy_eq_bot 𝓘(ℝ, kernelTorusLieAlgebra i u) hiso,
    W, ρ, s, U', r, hs, hr, hcomplW, hρ, h0U, hs0, hsL, hloc,
    fun k v ↦ ⟨rfl, (hUinv k v v.property).2⟩, hiff,
    DelzantQuotient.continuous_mk.comp hsU'.continuous, ?_,
    isSymplectic_mpullback_slice hΔ hβ hi hs hsU hloc, fun k ↦ ?_⟩
  · rw [hmk]
    exact (DelzantQuotient.homeomorphOrbitRelQuotient i u c).symm.isOpenMap.comp
      (TauCeti.MulAction.isOpenMap_quotientMk_slice hU hloc.isLocalHomeomorphOn)
  · -- Invariance: `s ∘ r k` is `s` followed by `k`, which preserves the level form.
    have hk := ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, kernelTorusLieAlgebra i u))
      (I' := 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)) (n := ∞) (k : kernelTorus i u)
      (M := delzantLevel i u c)
    rw [SmoothForm.mpullback_mpullback_of_comp_eq (hr k) hs hsU' (hcoe.comp hk)
      (funext fun v ↦ congrArg Subtype.val (hUinv k v v.property).2),
      ← SmoothForm.mpullback_mpullback _ _ hk hcoe,
      mpullback_smul_mpullback_coe_delzantLevel hΔ hβ hi, SmoothForm.mpullback_mpullback]
    rfl

end Simple

/-! ### Labeled rational simple polytopes -/

namespace IsRationalSimple

variable {m : ι → ℕ}

/-- **Symplectic orbifold charts on the toric orbifold of a labeled polytope.** Let `(u, c)` be a
rational simple presentation in an integral lattice, with positive labels `m j` on its facets, and
let `x` be a point of the level of the labeled presentation `(m j • u j, m j * c j)`, whose quotient
by the labeled kernel torus is Lerman–Tolman's symplectic toric orbifold. The labeled presentation
is simple and its real normals span `V`, so `TauCeti.Toric.exists_slice_isSymplectic_mpullback`
applies: the stabilizer `K` of `x` is finite, and a `K`-invariant slice `s : U → Z` through `x`
identifies `U / K` with an open neighbourhood of `[x]` in the quotient, and carries the restriction
of the standard symplectic form of `ℂ^ι` to a `K`-invariant symplectic form on `U`. -/
theorem exists_slice_isSymplectic_mpullback_nsmul (hΔ : IsRationalSimple i u c)
    (hi : IsIntegralLattice i) (hm : ∀ j, m j ≠ 0)
    (x : delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j)) :
    letI := delzantLevelChartedSpace (fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm)
      ((surjective_linearCombination_real_nsmul_iff hm).2 hΔ.surjective_linearCombination_real)
    letI := (kernelTorusData i (fun j ↦ m j • u j) hi).chartedSpace
    haveI := (kernelTorusData i (fun j ↦ m j • u j) hi).lieGroup
    haveI := isManifold_delzantLevel (fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm)
      ((surjective_linearCombination_real_nsmul_iff hm).2 hΔ.surjective_linearCombination_real) ∞
    haveI := contMDiffSMul_kernelTorus (fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm)
      ((surjective_linearCombination_real_nsmul_iff hm).2 hΔ.surjective_linearCombination_real) hi
    (MulAction.stabilizer (kernelTorus i (fun j ↦ m j • u j)) x :
      Set (kernelTorus i (fun j ↦ m j • u j))).Finite ∧
    ∃ (W : Submodule ℝ (Fin (Fintype.card ι + finrank ℝ V) → ℝ))
      (ρ : ContRepresentation ℝ (MulAction.stabilizer (kernelTorus i (fun j ↦ m j • u j)) x) W)
      (s : W → delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j)) (U : Opens W)
      (r : MulAction.stabilizer (kernelTorus i (fun j ↦ m j • u j)) x → U → U)
      (hs : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞
        (fun v : U ↦ (s v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)))
      (hr : ∀ k, ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, W) ∞ (r k)),
      IsCompl ((InfinitesimalAction.fundamental
          𝓘(ℝ, kernelTorusLieAlgebra i (fun j ↦ m j • u j)) (kernelTorus i (fun j ↦ m j • u j))
          𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          (delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j))).orbitTangent x) W ∧
      (∀ k v, (ρ k v : Fin (Fintype.card ι + finrank ℝ V) → ℝ) =
        mfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          (fun y : delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j) ↦
            (k : kernelTorus i (fun j ↦ m j • u j)) • y) x
          (v : Fin (Fintype.card ι + finrank ℝ V) → ℝ)) ∧
      (0 : W) ∈ U ∧ s 0 = x ∧
      (∀ v : W, mfderiv 𝓘(ℝ, W) 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) s 0 v =
        (v : Fin (Fintype.card ι + finrank ℝ V) → ℝ)) ∧
      IsLocalDiffeomorphOn (𝓘(ℝ, kernelTorusLieAlgebra i (fun j ↦ m j • u j)).prod 𝓘(ℝ, W))
        𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) ∞
        (fun p : kernelTorus i (fun j ↦ m j • u j) × W ↦ p.1 • s p.2) (univ ×ˢ (U : Set W)) ∧
      (∀ k (v : U), (r k v : W) = ρ k v ∧
        s (ρ k v) = (k : kernelTorus i (fun j ↦ m j • u j)) • s v) ∧
      (∀ g : kernelTorus i (fun j ↦ m j • u j), ∀ v ∈ U, ∀ w ∈ U,
        g • s v = s w ↔ ∃ hg : g ∈ MulAction.stabilizer (kernelTorus i (fun j ↦ m j • u j)) x,
          ρ ⟨g, hg⟩ v = w) ∧
      Continuous (fun v : U ↦ DelzantQuotient.mk (s v)) ∧
      IsOpenMap (fun v : U ↦ DelzantQuotient.mk (s v)) ∧
      SmoothTwoForm.IsSymplectic (SmoothForm.mpullback _ hs stdSymplecticForm.constSmooth) ∧
      ∀ k, SmoothForm.mpullback (r k) (hr k)
          (SmoothForm.mpullback _ hs stdSymplecticForm.constSmooth) =
        SmoothForm.mpullback _ hs stdSymplecticForm.constSmooth :=
  Toric.exists_slice_isSymplectic_mpullback _ _ hi x

end IsRationalSimple

end TauCeti.Toric
