/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.DeformationRetract
public import TauCeti.GroupTheory.GroupAction.SubMulAction
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Localization.FixedLocus
import TauCeti.GroupTheory.GroupAction.FixedPoints

/-!
# The localization theorem for smooth torus actions on compact manifolds

Let the torus `T = (S¹)^ι` act continuously on a compact manifold `N`, through the smooth action
of a compact Lie group `K`: every `t ∈ T` acts as some element `φ t ∈ K`, and the points fixed by
`T` are fixed by `K`. For instance `K` is a torus and `T → K` a surjective homomorphism, such as
an identification of `K` with `(S¹)^ι`. Let `ETₙ ×_T N → (CPⁿ)^ι` be the `n`-th finite Borel
construction (`TauCeti.ComplexProjectiveSpace.TorusBorel`). The fixed locus `N^T`
(`SubMulAction.fixedPoints`) has the trivial action, so its Borel construction is the product
`(CPⁿ)^ι × N^T`, and the inclusion of `N^T` induces the restriction

`ρ : H*(ETₙ ×_T N; ℤ) → H*((CPⁿ)^ι × N^T; ℤ)`.

This file proves the localization theorem of Atiyah–Bott and Quillen for `ρ`, in the namespace
`TauCeti.ComplexProjectiveSpace`:
`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiffSMul`.
There are finitely many nonzero weights `a¹, …, aʳ ∈ ℤ^ι`, independent of `n`, whose product
`e = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` in the integral cohomology ring of `(CPⁿ)^ι` kills the kernel and the
cokernel of `ρ` at every finite stage:

* if `ρ y = 0`, then `π^* e * y = 0`, for the projection `π : ETₙ ×_T N → (CPⁿ)^ι`;
* for every class `z` of `(CPⁿ)^ι × N^T`, the product `pr₁^* e * z` lies in the image of `ρ`.

Here `c ∈ H²(CPⁿ; ℤ)` is the first Chern class of the Hopf line and `pᵢ : (CPⁿ)^ι → CPⁿ` are the
projections, so `∑ᵢ aᵢ pᵢ^* c` is the first Chern class of the line of the character
`t ↦ ∏ᵢ tᵢ ^ aᵢ`. So, once the nonzero weights are inverted, the equivariant cohomology of `N`
becomes that of its fixed locus. The statement is integral and holds at each finite stage; this
file does not construct the stable equivariant cohomology or its localization at the weights. The
fixed locus may have components of different dimensions.

The topological form of the theorem
(`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul`, in the
namespace `TauCeti.ComplexProjectiveSpace`) holds for a compact Hausdorff space whose fixed locus is
an equivariant deformation retract of an invariant open neighbourhood. For a smooth action of a
compact Lie group such a neighbourhood is supplied by the normal exponential of an invariant metric
(`TauCeti.exists_deformation_fixedPoints_subset_of_compactSpace`): its retraction is automatically
constant on orbits, and its deformation commutes with `K`, hence with `T`.

## Main results

* The localization theorem at the finite stages for the fixed locus of a smooth torus action on a
  compact manifold, in the namespace `TauCeti.ComplexProjectiveSpace`:
`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiffSMul`.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Annals of Mathematics 94
  (1971), 549–572, §§2–4.
* T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, Chapter III.
-/

public section

noncomputable section

open Bundle CategoryTheory Metric MulAction TauCeti.AssociatedBundle
open scoped ContDiff Manifold

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type} [Fintype ι]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  (IK : ModelWithCorners ℝ EK HK) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [ChartedSpace HK K] [IsManifold IK ∞ K]
  [MulAction K N] [ContMDiffSMul IK I ∞ K N]
  [MulAction (ι → sphere (0 : ℂ) 1) N] [ContinuousSMul (ι → sphere (0 : ℂ) 1) N]

include I IK in
/-- **The localization theorem for smooth torus actions on compact manifolds.** Let a compact Lie
group `K` act smoothly on a compact manifold `N`, and let the torus `T = (S¹)^ι` act continuously
on `N` through `K`: each `t` acts as an element `φ t` of `K`, and the points fixed by `T` are fixed
by `K`, as when `T` acts through a surjective homomorphism onto `K`. Then there are finitely many
nonzero weights `a¹, …, aʳ ∈ ℤ^ι`, with product `e = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` in the integral
cohomology ring of `(CPⁿ)^ι`, such that for every `n` the restriction
`ρ : H*(ETₙ ×_T N; ℤ) → H*((CPⁿ)^ι × N^T; ℤ)` to the Borel construction of the fixed locus `N^T`
has kernel and cokernel killed by `e`:

* if `ρ y = 0`, then `π^* e * y = 0`;
* for every class `z` of `(CPⁿ)^ι × N^T`, the product `pr₁^* e * z` lies in the image of `ρ`.

The weights do not depend on `n`. -/
theorem
exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiffSMul
    (φ : (ι → sphere (0 : ℂ) 1) → K) (hφ : ∀ (t : ι → sphere (0 : ℂ) 1) (x : N), t • x = φ t • x)
    (hfix : fixedPoints (ι → sphere (0 : ℂ) 1) N ⊆ fixedPoints K N) :
    ∃ l : List (ι → ℤ), (∀ a ∈ l, a ≠ 0) ∧ ∀ n : ℕ,
      (∀ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨totalSpaceMap (G := ι → sphere (0 : ℂ) 1)
              (P := MapFiber (torusModelProj ι n))
              (SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N).subtype ∘
              (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n))
                SubMulAction.fixedPoints.smul_eq_self).symm,
            (continuous_totalSpaceMap (G := ι → sphere (0 : ℂ) 1)
              (P := MapFiber (torusModelProj ι n))
              (SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N).subtype
              continuous_subtypeVal).comp
              (Homeomorph.continuous _)⟩) y = 0 →
        TopCat.singularCohomologyAlgHom
          (AssociatedBundle.projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) N)
          (l.map fun a ↦ DirectSum.of _ 2
            ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
              (∑ i, a i • TopCat.singularCohomologyMap
                (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
                (hopfLineFirstChernClass n)))).prod * y = 0) ∧
      ∀ z, ∃ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨totalSpaceMap (G := ι → sphere (0 : ℂ) 1)
              (P := MapFiber (torusModelProj ι n))
              (SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N).subtype ∘
              (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n))
                SubMulAction.fixedPoints.smul_eq_self).symm,
            (continuous_totalSpaceMap (G := ι → sphere (0 : ℂ) 1)
              (P := MapFiber (torusModelProj ι n))
              (SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N).subtype
              continuous_subtypeVal).comp
              (Homeomorph.continuous _)⟩) y =
          TopCat.singularCohomologyAlgHom
            (TopCat.ofHom (ContinuousMap.fst :
              C((ι → ComplexProjectiveSpace n) ×
                SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N, _)))
            (l.map fun a ↦ DirectSum.of _ 2
              ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
                (∑ i, a i • TopCat.singularCohomologyMap
                  (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))
                  2 (hopfLineFirstChernClass n)))).prod * z := by
  -- A compact manifold is second countable.
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  -- The fixed set of `K` is the fixed set of `T`, and it is an equivariant deformation retract
  -- of an invariant open `W`.
  have hKT := TauCeti.fixedPoints_subset_fixedPoints_of_smul_eq φ hφ
  obtain ⟨W, hWo, -, hWinv, hFW, r, hr, D, hD⟩ :=
    TauCeti.exists_deformation_fixedPoints_subset_of_compactSpace (N := N) (K := K) I IK
      isOpen_univ (Set.subset_univ _)
  -- Read `W` as a sub-`T`-action, and the retraction and its inclusion as `T`-maps.
  let V : SubMulAction (ι → sphere (0 : ℂ) 1) N :=
    { carrier := W
      smul_mem' t x hx := by rw [hφ]; exact (hWinv _ x).mpr hx }
  have hFV (x : N) (hx : x ∈ fixedPoints (ι → sphere (0 : ℂ) 1) N) : x ∈ W := hFW (hfix hx)
  let i : SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N →[ι → sphere (0 : ℂ) 1] V :=
    SubMulAction.inclusionOfLE fun x hx ↦ hFV x (SubMulAction.mem_fixedPoints.mp hx)
  have hi_apply (x : SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N) : (i x : N) = x := by
    simp only [i, SubMulAction.coe_inclusionOfLE]
  let r' : V →[ι → sphere (0 : ℂ) 1] SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N :=
    { toFun v := ⟨r ⟨v, v.property⟩,
        SubMulAction.mem_fixedPoints.mpr (hKT (r ⟨v, v.property⟩).property)⟩
      map_smul' t v := by
        -- The retraction is constant on `K`-orbits, by the equivariance of the deformation at
        -- time `0`.
        have h0 := hD 0 (φ t) ⟨v, v.property⟩ (by rw [← hφ]; exact (t • v).property)
        simp only [D.apply_zero, ContinuousMap.comp_apply, ContinuousMap.inclusion_apply_coe] at h0
        rw [SubMulAction.fixedPoints.smul_eq_self]
        refine Subtype.ext ?_
        simp only [SubMulAction.val_smul, hφ]
        exact h0.trans ((r ⟨v, v.property⟩).property (φ t)) }
  have hr'_apply (v : V) : (r' v : N) = r ⟨v, v.property⟩ := rfl
  have hi : Continuous i := by
    simpa only [i, SubMulAction.coe_inclusionOfLE] using continuous_inclusion _
  have hr' : Continuous r' :=
    (r.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtypeVal.subtype_mk _
  -- The deformation, read on `V`.
  let D' : ContinuousMap.Homotopy ⟨i ∘ r', hi.comp hr'⟩ (ContinuousMap.id V) :=
    { toFun p := ⟨D (p.1, ⟨p.2, p.2.property⟩), (D (p.1, ⟨p.2, p.2.property⟩)).property⟩
      continuous_toFun := (continuous_subtypeVal.comp (D.continuous.comp (continuous_fst.prodMk
        ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)))).subtype_mk _
      map_zero_left v := Subtype.ext (by
        simp only [D.apply_zero, ContinuousMap.comp_apply, ContinuousMap.inclusion_apply_coe,
          ContinuousMap.coe_mk, Function.comp_apply, hi_apply, hr'_apply])
      map_one_left v := Subtype.ext (by simp only [D.apply_one, ContinuousMap.id_apply]) }
  have hD'_apply (p : unitInterval × V) : (D' p : N) = D (p.1, ⟨p.2, p.2.property⟩) := rfl
  have hD' (s : unitInterval) (t : ι → sphere (0 : ℂ) 1) (v : V) :
      D' (s, t • v) = t • D' (s, v) := Subtype.ext <| by
    have hw : φ t • (v : N) ∈ W := by rw [← hφ]; exact (t • v).property
    simpa only [SubMulAction.val_smul, hD'_apply, hφ] using hD s (φ t) ⟨v, v.property⟩ hw
  -- `r'` is a left inverse of `i`, since `r` retracts `W` onto the fixed set of `K`.
  have hri (b : SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N) : r' (i b) = b := by
    have hb : (b : N) ∈ fixedPoints K N := hfix (SubMulAction.mem_fixedPoints.mp b.property)
    have e : (⟨i b, (i b).property⟩ : W) = ContinuousMap.inclusion hFW ⟨b, hb⟩ :=
      Subtype.ext (by simp only [ContinuousMap.inclusion_apply_coe, hi_apply])
    exact Subtype.ext (by rw [hr'_apply, e, hr])
  -- The topological theorem for `F = N^T`, whose inclusion `V.subtype.comp i` into `N` is
  -- `(SubMulAction.fixedPoints _ _).subtype`.
  have hsub : V.subtype.comp i = (SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) N).subtype :=
    MulActionHom.ext hi_apply
  obtain ⟨l, hl, h⟩ :=
    exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul V hWo hFV
      SubMulAction.fixedPoints.smul_eq_self i r' hi hr' hri D' hD'
  exact ⟨l, hl, by simpa only [hsub] using h⟩

end TauCeti.ComplexProjectiveSpace
