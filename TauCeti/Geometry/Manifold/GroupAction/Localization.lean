/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.DeformationRetract
public import TauCeti.GroupTheory.GroupAction.FixedPoints.SubMulAction
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Localization.FixedLocus
import TauCeti.GroupTheory.GroupAction.FixedPoints

/-!
# The localization theorem for smooth torus actions on compact manifolds

Let the torus `T = (S¹)^ι` act continuously on a compact manifold `N`, through the smooth action
of a compact Lie group `K`: every `t ∈ T` acts as some element `φ t ∈ K`, and the points fixed by
`T` are fixed by `K`. For instance `K` is a torus and `T → K` a surjective homomorphism, such as
an identification of `K` with `(S¹)^ι`. Let `ETₙ ×_T N → (CPⁿ)^ι` be the `n`-th finite Borel
construction (`TauCeti.ComplexProjectiveSpace.TorusBorel`). The fixed locus `N^T`
(`TauCeti.fixedPointsSubMul`) has the trivial action, so its Borel construction is the product
`(CPⁿ)^ι × N^T`, and the inclusion of `N^T` induces the restriction

`ρ : H*(ETₙ ×_T N; ℤ) → H*((CPⁿ)^ι × N^T; ℤ)`.

This file proves the localization theorem of Atiyah–Bott and Quillen for `ρ`
(`exists_forall_ne_zero_mul_eq_zero_and_exists_eq_fst_mul_of_contMDiffSMul`, in the namespace
`TauCeti.ComplexProjectiveSpace`): there are finitely many nonzero weights `a¹, …, aʳ ∈ ℤ^ι`,
independent of `n`, whose product `e = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` in the integral cohomology ring of
`(CPⁿ)^ι` kills the kernel and the cokernel of `ρ` at every finite stage:

* if `ρ y = 0`, then `π^* e * y = 0`, for the projection `π : ETₙ ×_T N → (CPⁿ)^ι`;
* for every class `z` of `(CPⁿ)^ι × N^T`, the product `pr₁^* e * z` lies in the image of `ρ`.

Here `c ∈ H²(CPⁿ; ℤ)` is the first Chern class of the Hopf line and `pᵢ : (CPⁿ)^ι → CPⁿ` are the
projections, so `∑ᵢ aᵢ pᵢ^* c` is the first Chern class of the line of the character
`t ↦ ∏ᵢ tᵢ ^ aᵢ`. So once the nonzero weights are inverted, the equivariant cohomology of `N`
becomes that of its fixed locus. The fixed locus may have components of different dimensions.

The topological form of the theorem
(`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul`, in the
namespace `TauCeti.ComplexProjectiveSpace`) holds for a compact Hausdorff space whose fixed locus is
an equivariant deformation retract of an invariant open neighbourhood. For a smooth action of a
compact Lie group such a neighbourhood is supplied by the normal exponential of an invariant metric
(`TauCeti.exists_deformation_fixedPoints_subset_of_compactSpace`): its retraction is automatically
constant on orbits, and its deformation commutes with `K`, hence with `T`.

## Main results

* `exists_forall_ne_zero_mul_eq_zero_and_exists_eq_fst_mul_of_contMDiffSMul`, in the namespace
  `TauCeti.ComplexProjectiveSpace`: the localization theorem at the finite stages for the fixed
  locus of a smooth torus action on a compact manifold.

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
  [SecondCountableTopology N] [CompactSpace N]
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
theorem exists_forall_ne_zero_mul_eq_zero_and_exists_eq_fst_mul_of_contMDiffSMul
    (φ : (ι → sphere (0 : ℂ) 1) → K) (hφ : ∀ (t : ι → sphere (0 : ℂ) 1) (x : N), t • x = φ t • x)
    (hfix : fixedPoints (ι → sphere (0 : ℂ) 1) N ⊆ fixedPoints K N) :
    ∃ l : List (ι → ℤ), (∀ a ∈ l, a ≠ 0) ∧ ∀ n : ℕ,
      (∀ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨totalSpaceMap (G := ι → sphere (0 : ℂ) 1)
              (P := MapFiber (torusModelProj ι n))
              (fixedPointsSubMul (ι → sphere (0 : ℂ) 1) N).subtype ∘
              (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n))
                smul_fixedPointsSubMul).symm,
            (continuous_totalSpaceMap (G := ι → sphere (0 : ℂ) 1)
              (P := MapFiber (torusModelProj ι n))
              (fixedPointsSubMul (ι → sphere (0 : ℂ) 1) N).subtype continuous_subtypeVal).comp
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
              (fixedPointsSubMul (ι → sphere (0 : ℂ) 1) N).subtype ∘
              (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n))
                smul_fixedPointsSubMul).symm,
            (continuous_totalSpaceMap (G := ι → sphere (0 : ℂ) 1)
              (P := MapFiber (torusModelProj ι n))
              (fixedPointsSubMul (ι → sphere (0 : ℂ) 1) N).subtype continuous_subtypeVal).comp
              (Homeomorph.continuous _)⟩) y =
          TopCat.singularCohomologyAlgHom
            (TopCat.ofHom (ContinuousMap.fst :
              C((ι → ComplexProjectiveSpace n) × fixedPointsSubMul (ι → sphere (0 : ℂ) 1) N, _)))
            (l.map fun a ↦ DirectSum.of _ 2
              ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
                (∑ i, a i • TopCat.singularCohomologyMap
                  (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))
                  2 (hopfLineFirstChernClass n)))).prod * z := by
  -- The fixed set of `K` is the fixed set of `T`, and it is an equivariant deformation retract
  -- of an invariant open `W`.
  have hKT : fixedPoints K N ⊆ fixedPoints (ι → sphere (0 : ℂ) 1) N :=
    TauCeti.fixedPoints_subset_fixedPoints_of_smul_eq φ hφ
  obtain ⟨W, hWo, -, hWinv, hFW, r, hr, D, hD⟩ :=
    TauCeti.exists_deformation_fixedPoints_subset_of_compactSpace (N := N) (K := K) I IK
      isOpen_univ (Set.subset_univ _)
  -- The retraction is constant on `K`-orbits, by the equivariance of the deformation at time `0`.
  have hr_smul (k : K) (w : W) (hkw : k • (w : N) ∈ W) : (r ⟨k • w, hkw⟩ : N) = r w := by
    have h0 := hD 0 k w hkw
    rw [D.apply_zero, D.apply_zero] at h0
    exact h0.trans ((r w).property k)
  -- Read `W` as a sub-`T`-action, and the retraction and its inclusion as `T`-maps.
  let V : SubMulAction (ι → sphere (0 : ℂ) 1) N :=
    { carrier := W
      smul_mem' t x hx := by rw [hφ]; exact (hWinv _ x).mpr hx }
  have hFV (x : N) (hx : x ∈ fixedPoints (ι → sphere (0 : ℂ) 1) N) : x ∈ W := hFW (hfix hx)
  let i : fixedPointsSubMul (ι → sphere (0 : ℂ) 1) N →[ι → sphere (0 : ℂ) 1] V :=
    { toFun x := ⟨x, hFV x (mem_fixedPointsSubMul.mp x.property)⟩
      map_smul' t x := by
        rw [smul_fixedPointsSubMul]
        exact Subtype.ext (mem_fixedPointsSubMul.mp x.property t).symm }
  let r' : V →[ι → sphere (0 : ℂ) 1] fixedPointsSubMul (ι → sphere (0 : ℂ) 1) N :=
    { toFun v := ⟨r ⟨v, v.property⟩, mem_fixedPointsSubMul.mpr (hKT (r ⟨v, v.property⟩).property)⟩
      map_smul' t v := by
        rw [smul_fixedPointsSubMul]
        refine Subtype.ext ?_
        simp only [SubMulAction.val_smul, hφ]
        exact hr_smul _ ⟨v, v.property⟩ _ }
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  have hr' : Continuous r' :=
    (continuous_subtypeVal.comp (r.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk
      _
  -- The deformation, read on `V`.
  let D' : ContinuousMap.Homotopy ⟨i ∘ r', hi.comp hr'⟩ (ContinuousMap.id V) :=
    { toFun p := ⟨D (p.1, ⟨p.2, p.2.property⟩), (D (p.1, ⟨p.2, p.2.property⟩)).property⟩
      continuous_toFun := (continuous_subtypeVal.comp (D.continuous.comp (continuous_fst.prodMk
        ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)))).subtype_mk _
      map_zero_left v := Subtype.ext (by rw [D.apply_zero]; rfl)
      map_one_left v := Subtype.ext (by rw [D.apply_one]; rfl) }
  have hD'_apply (p : unitInterval × V) : (D' p : N) = D (p.1, ⟨p.2, p.2.property⟩) := rfl
  have hD' (s : unitInterval) (t : ι → sphere (0 : ℂ) 1) (v : V) :
      D' (s, t • v) = t • D' (s, v) := by
    have hw : φ t • (v : N) ∈ W := by rw [← hφ]; exact (t • v).property
    have e : (⟨((t • v : V) : N), (t • v).property⟩ : W) = ⟨φ t • (v : N), hw⟩ :=
      Subtype.ext (by simp [hφ])
    refine Subtype.ext ?_
    rw [SubMulAction.val_smul, hD'_apply, hD'_apply, e, hD s (φ t) ⟨v, v.property⟩ hw, hφ]
  refine exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul V hWo hFV
    smul_fixedPointsSubMul i r' hi hr' (fun b ↦ Subtype.ext ?_) D' hD'
  have hb := congrArg Subtype.val (hr ⟨b, hfix (mem_fixedPointsSubMul.mp b.property)⟩)
  exact hb

end TauCeti.ComplexProjectiveSpace
