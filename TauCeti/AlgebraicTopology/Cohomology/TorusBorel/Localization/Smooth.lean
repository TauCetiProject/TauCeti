/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.DeformationRetract
public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.Topology.Algebra.MulAction.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Localization.FixedLocus

/-!
# The localization theorem for smooth torus actions on compact manifolds

Let `T = (S¹)^ι` be the torus of a finite type `ι`, acting on a compact smooth manifold `M`, and
let `ETₙ ×_T M → (CPⁿ)^ι` be the `n`-th finite Borel construction
(`TauCeti.ComplexProjectiveSpace.TorusBorel`). Write `pᵢ : (CPⁿ)^ι → CPⁿ` for the projections and
`c ∈ H²(CPⁿ; ℤ)` for the first Chern class of the Hopf line, so that a weight `a ∈ ℤ^ι` has the
class `∑ᵢ aᵢ pᵢ^* c ∈ H²((CPⁿ)^ι; ℤ)`. The torus acts trivially on its fixed locus `M^T`
(`FixedPoints.subMulAction`), so the Borel construction of `M^T` is the product `(CPⁿ)^ι × M^T`,
and the inclusion of the fixed locus gives the Borel map

`β : (CPⁿ)^ι × M^T → ETₙ ×_T M`, `(x, v) ↦ [x, v]`.

This file proves the localization theorem of Atiyah–Bott and Quillen for `β` at the finite stages,
when the action is smooth: there are finitely many nonzero weights, independent of `n`, whose
product `e` kills the kernel and the cokernel of the pullback
`β^* : H*(ETₙ ×_T M; ℤ) → H*((CPⁿ)^ι × M^T; ℤ)`. This is
`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiffSMul`,
in the namespace `TauCeti.ComplexProjectiveSpace`.

Smoothness is expressed by a compact Lie group `K` acting smoothly on `M` through which the torus
acts, `t • x = φ t • x` for a surjection `φ : T → K`, for instance an isomorphism of `T` with a
torus that is given as a Lie group. Smoothness enters only through the equivariant tubular
neighbourhoods of the fixed submanifolds: the fixed locus is an equivariant deformation retract of
an invariant open neighbourhood (`TauCeti.exists_deformation_fixedPoints_subset_of_compactSpace`),
which is the hypothesis of the topological localization theorem
(`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul`, in the
namespace `TauCeti.ComplexProjectiveSpace`).
The fixed locus may have components of different dimensions.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Annals of Mathematics 94
  (1971), 549–572, §§2–4.
* T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, Chapter III.
-/

public section

noncomputable section

open Bundle CategoryTheory ContinuousMap Metric MulAction TauCeti.AssociatedBundle
open scoped ContDiff Manifold

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type} [Fintype ι]
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [ChartedSpace HK K] [IsManifold IK ∞ K]
  [MulAction K M] [ContMDiffSMul IK I ∞ K M]

omit [Fintype ι] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M] in
include I IK in
/-- The fixed locus of the torus is an equivariant deformation retract of an invariant open
neighbourhood `V`, in the form taken by the topological localization theorem: equivariant
continuous maps `i : M^T → V` and `r : V → M^T` with `r ∘ i = id`, and a homotopy from `i ∘ r` to
the identity of `V` whose stages commute with the torus. -/
private theorem exists_retraction_fixedPoints_subMulAction [CompactSpace M] [T2Space M]
    {φ : (ι → sphere (0 : ℂ) 1) → K} (hφ : Function.Surjective φ)
    (hsmul : ∀ (t : ι → sphere (0 : ℂ) 1) (x : M), t • x = φ t • x) :
    ∃ V : SubMulAction (ι → sphere (0 : ℂ) 1) M, IsOpen (V : Set M) ∧
      (∀ v : M, (∀ t : ι → sphere (0 : ℂ) 1, t • v = v) → v ∈ V) ∧
      ∃ (i : FixedPoints.subMulAction (ι → sphere (0 : ℂ) 1) M →[ι → sphere (0 : ℂ) 1] V)
        (r : V →[ι → sphere (0 : ℂ) 1] FixedPoints.subMulAction (ι → sphere (0 : ℂ) 1) M)
        (hi : Continuous i) (hr : Continuous r), (∀ a, (i a : M) = a) ∧ (∀ a, r (i a) = a) ∧
        ∃ G : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id V),
          ∀ (s : unitInterval) (t : ι → sphere (0 : ℂ) 1) (v : V), G (s, t • v) = t • G (s, v) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hfixK : fixedPoints K M = fixedPoints (ι → sphere (0 : ℂ) 1) M :=
    fixedPoints_eq_fixedPoints_of_smul_eq hφ hsmul
  -- The fixed locus is a `K`-equivariant deformation retract of a `K`-invariant open set `W`.
  obtain ⟨W, hWo, -, hWinv, hFW, r₀, hr₀, H₀, hH₀⟩ :=
    exists_deformation_fixedPoints_subset_of_compactSpace (N := M) (K := K) I IK isOpen_univ
      (Set.subset_univ _)
  have hsmulW (t : ι → sphere (0 : ℂ) 1) {x : M} (hx : x ∈ W) : φ t • x ∈ W := (hWinv _ x).2 hx
  have hFV (x : M) (hx : x ∈ fixedPoints (ι → sphere (0 : ℂ) 1) M) : x ∈ W :=
    hFW (hfixK.symm.subset hx)
  -- The time-zero stage of the deformation is the retraction, so the retraction is invariant.
  have hr₀inv (t : ι → sphere (0 : ℂ) 1) (w : W) (htw : t • (w : M) ∈ W) :
      (r₀ ⟨t • (w : M), htw⟩ : M) = r₀ w := by
    have h := hH₀ 0 (φ t) w (hsmulW t w.property)
    simp only [ContinuousMap.HomotopyWith.apply_zero, ContinuousMap.comp_apply,
      ContinuousMap.inclusion_apply_coe] at h
    rw [show (⟨t • (w : M), htw⟩ : W) = ⟨φ t • (w : M), hsmulW t w.property⟩ from
      Subtype.ext (hsmul t w), h]
    exact (r₀ w).property (φ t)
  -- Read `W`, the inclusion, the retraction and the deformation as `T`-equivariant.
  let V : SubMulAction (ι → sphere (0 : ℂ) 1) M :=
    ⟨W, fun t x hx ↦ by rw [hsmul]; exact hsmulW t hx⟩
  let i : FixedPoints.subMulAction (ι → sphere (0 : ℂ) 1) M →[ι → sphere (0 : ℂ) 1] V :=
    ⟨fun a ↦ ⟨a, hFV a (mem_fixedPoints.2 (FixedPoints.mem_subMulAction.1 a.property))⟩,
      fun _ _ ↦ rfl⟩
  let r : V →[ι → sphere (0 : ℂ) 1] FixedPoints.subMulAction (ι → sphere (0 : ℂ) 1) M :=
    ⟨fun v ↦ ⟨r₀ ⟨v, v.property⟩, FixedPoints.mem_subMulAction.2 (hfixK.subset (r₀ _).property)⟩,
      fun t v ↦ by
        rw [FixedPoints.smul_subMulAction]
        exact Subtype.ext (hr₀inv t ⟨v, v.property⟩ (t • v).property)⟩
  have hi_apply (a : FixedPoints.subMulAction (ι → sphere (0 : ℂ) 1) M) : (i a : M) = a := rfl
  have hr_apply (v : V) : (r v : M) = r₀ ⟨v, v.property⟩ := rfl
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  have hr : Continuous r := (continuous_subtypeVal.comp
    (r₀.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _
  let G : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id V) :=
    { toFun := fun p ↦ ⟨H₀ (p.1, ⟨p.2, p.2.property⟩), (H₀ (p.1, ⟨p.2, p.2.property⟩)).property⟩
      continuous_toFun := (continuous_subtypeVal.comp (H₀.continuous.comp (continuous_fst.prodMk
        ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)))).subtype_mk _
      map_zero_left := fun v ↦ Subtype.ext <| by simp [hi_apply, hr_apply]
      map_one_left := fun v ↦ Subtype.ext <| by simp }
  have hG_apply (s : unitInterval) (v : V) : (G (s, v) : M) = H₀ (s, ⟨v, v.property⟩) := rfl
  refine ⟨V, hWo, fun v hv ↦ hFV v (mem_fixedPoints.2 hv), i, r, hi, hr, hi_apply,
    fun a ↦ Subtype.ext ?_, G, fun s t v ↦ Subtype.ext ?_⟩
  · rw [hr_apply]
    exact congrArg Subtype.val (hr₀ ⟨a, hfixK.symm.subset
      (mem_fixedPoints.2 (FixedPoints.mem_subMulAction.1 a.property))⟩)
  -- The stages of the deformation commute with `φ t`, hence with `t`.
  · rw [hG_apply, show (⟨((t • v : V) : M), (t • v).property⟩ : W) =
        ⟨φ t • (v : M), hsmulW t v.property⟩ from Subtype.ext (hsmul t v),
      hH₀ s (φ t) ⟨v, v.property⟩, SubMulAction.val_smul, hG_apply, hsmul]

include I IK in
/-- **The localization theorem for smooth torus actions at the finite Borel stages.** Let the torus
`T = (S¹)^ι` act on a compact smooth manifold `M` through a smooth action of a compact Lie group
`K`, `t • x = φ t • x` for a surjection `φ : T → K`. Then there are finitely many nonzero weights
`a¹, …, aʳ ∈ ℤ^ι`, with product `e = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` in the integral cohomology ring of
`(CPⁿ)^ι`, such that for every `n` the pullback along the Borel map of the fixed locus
`β : (CPⁿ)^ι × M^T → ETₙ ×_T M`, `(x, v) ↦ [x, v]`, has kernel and cokernel killed by `e`:

* if `β^* y = 0`, then `π^* e * y = 0`, for the projection `π : ETₙ ×_T M → (CPⁿ)^ι`;
* for every class `z` of `(CPⁿ)^ι × M^T`, the product `pr₁^* e * z` lies in the image of `β^*`.

The weights do not depend on `n`. -/
theorem
  exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiffSMul
    [CompactSpace M] [T2Space M] {φ : (ι → sphere (0 : ℂ) 1) → K} (hφ : Function.Surjective φ)
    (hsmul : ∀ (t : ι → sphere (0 : ℂ) 1) (x : M), t • x = φ t • x) :
    ∃ l : List (ι → ℤ), (∀ a ∈ l, a ≠ 0) ∧ ∀ n : ℕ,
      (∀ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨totalSpaceMap (G := ι → sphere (0 : ℂ) 1)
              (P := MapFiber (torusModelProj ι n))
              (FixedPoints.subMulAction (ι → sphere (0 : ℂ) 1) M).subtype ∘
              (prodHomeomorphOfTrivial (G := ι → sphere (0 : ℂ) 1)
                (MapFiber (torusModelProj ι n)) (FixedPoints.smul_subMulAction (α := M))).symm,
            (continuous_totalSpaceMap (G := ι → sphere (0 : ℂ) 1)
              (FixedPoints.subMulAction (ι → sphere (0 : ℂ) 1) M).subtype
              continuous_subtypeVal).comp (Homeomorph.continuous _)⟩) y = 0 →
        TopCat.singularCohomologyAlgHom
          (projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M)
          (l.map fun a ↦ DirectSum.of _ 2
            ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
              (∑ i, a i • TopCat.singularCohomologyMap
                (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
                (hopfLineFirstChernClass n)))).prod * y = 0) ∧
      ∀ z, ∃ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨totalSpaceMap (G := ι → sphere (0 : ℂ) 1)
              (P := MapFiber (torusModelProj ι n))
              (FixedPoints.subMulAction (ι → sphere (0 : ℂ) 1) M).subtype ∘
              (prodHomeomorphOfTrivial (G := ι → sphere (0 : ℂ) 1)
                (MapFiber (torusModelProj ι n)) (FixedPoints.smul_subMulAction (α := M))).symm,
            (continuous_totalSpaceMap (G := ι → sphere (0 : ℂ) 1)
              (FixedPoints.subMulAction (ι → sphere (0 : ℂ) 1) M).subtype
              continuous_subtypeVal).comp (Homeomorph.continuous _)⟩) y =
          TopCat.singularCohomologyAlgHom
            (TopCat.ofHom (ContinuousMap.fst :
              C((ι → ComplexProjectiveSpace n) × FixedPoints.subMulAction _ M, _)))
            (l.map fun a ↦ DirectSum.of _ 2
              ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
                (∑ i, a i • TopCat.singularCohomologyMap
                  (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))
                  2 (hopfLineFirstChernClass n)))).prod * z := by
  obtain ⟨V, hV, hfix, i, r, hi, hr, hi_apply, hri, G, hG⟩ :=
    exists_retraction_fixedPoints_subMulAction (I := I) (IK := IK) hφ hsmul
  -- The inclusion of the fixed locus factors through `V`.
  have hcomp : V.subtype.comp i = (FixedPoints.subMulAction (ι → sphere (0 : ℂ) 1) M).subtype :=
    MulActionHom.ext hi_apply
  simpa only [hcomp] using
    exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul V hV hfix
      FixedPoints.smul_subMulAction i r hi hr hri G hG

end TauCeti.ComplexProjectiveSpace
