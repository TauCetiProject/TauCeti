/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.DeformationRetract
public import TauCeti.Topology.Algebra.GroupAction.FixedPoints
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Localization.FixedLocus

/-!
# The localization theorem for smooth torus actions at the finite Borel stages

Let a torus act smoothly on a compact boundaryless manifold `M`. Concretely, a compact Lie group
`K` acts smoothly on `M`, and the standard torus `T = (S¹)^ι` acts continuously on `M` through a
surjective homomorphism `φ : T → K`, that is `t • x = φ t • x`; for instance `K` is a torus and
`φ` an isomorphism `(S¹)ⁿ ≃ K`. Let `ETₙ ×_T M → (CPⁿ)^ι` be the `n`-th finite Borel construction
(`TauCeti.ComplexProjectiveSpace.TorusBorel`). The fixed locus `M^T`, on which `T` acts trivially
(`TauCeti.fixedPointsSubMul`), has Borel construction `(CPⁿ)^ι × M^T`, and the inclusion
`M^T → M` induces the restriction

`ρ : H*(ETₙ ×_T M; ℤ) → H*((CPⁿ)^ι × M^T; ℤ)`.

This file proves the localization theorem of Atiyah–Bott and Quillen for `ρ` at every finite
stage: there are finitely many nonzero weights `a¹, …, aʳ ∈ ℤ^ι`, independent of `n`, with product
`e = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` in the integral cohomology ring of `(CPⁿ)^ι`, such that

* if `ρ y = 0`, then `π^* e * y = 0`, for the projection `π : ETₙ ×_T M → (CPⁿ)^ι`;
* every class `z` of `(CPⁿ)^ι × M^T` has `pr₁^* e * z` in the image of `ρ`

(`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiff`
in the namespace `TauCeti.ComplexProjectiveSpace`). Here `c ∈ H²(CPⁿ; ℤ)` is the first Chern
class of the Hopf line (`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`) and
`pᵢ : (CPⁿ)^ι → CPⁿ` are the projections. The statement is integral and holds at each finite
stage, where `e` is nilpotent, so inverting it here would kill both sides. In the limit over `n`,
it is the statement that inverting the nonzero weights identifies the equivariant cohomology of
`M` with that of its fixed locus; that limit, the stable equivariant cohomology, is not
constructed here.

The fixed locus may have components of different dimensions. The topological localization theorem
(`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul`, in the
namespace `TauCeti.ComplexProjectiveSpace`) needs the fixed locus to be an equivariant deformation
retract of an invariant open neighbourhood. For a smooth action of a compact Lie group this is the
equivariant tube of the fixed set (`TauCeti.exists_deformation_fixedPoints_subset_of_compactSpace`),
built from the normal exponential map of an invariant metric. Since `φ` is surjective, the fixed
points and the invariant sets of `T` and `K` agree
(`TauCeti.fixedPoints_eq_of_smul_eq_of_surjective`), and `K`-equivariant maps are
`T`-equivariant.

## Main results

* `exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiff`,
  in the namespace `TauCeti.ComplexProjectiveSpace`: the localization theorem at the finite stages
  for smooth torus actions on compact manifolds, relative to the fixed locus.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Annals of Mathematics 94
  (1971), 549–572, §§2–4.
* T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, Chapter III.
-/

public section

noncomputable section

open Bundle CategoryTheory ContinuousMap Metric TauCeti.AssociatedBundle
open scoped ContDiff Manifold

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [ChartedSpace HK K] [MulAction K M]
  [MulAction (ι → sphere (0 : ℂ) 1) M]

variable (I) in
include I in
/-- The fixed locus `M^T` of a torus acting through a surjective homomorphism `φ : T → K` onto a
compact Lie group acting smoothly is a `T`-equivariant deformation retract of a `T`-invariant open
neighbourhood `V`, through a homotopy whose stages commute with `T`. -/
private theorem exists_retraction_fixedPointsSubMul (IK : ModelWithCorners ℝ EK HK)
    [IsManifold IK ∞ K] [ContMDiffSMul IK I ∞ K M] (φ : (ι → sphere (0 : ℂ) 1) →* K)
    (hφ : Function.Surjective φ) (hsmul : ∀ (t : ι → sphere (0 : ℂ) 1) (x : M), t • x = φ t • x) :
    ∃ (V : SubMulAction (ι → sphere (0 : ℂ) 1) M) (_ : IsOpen (V : Set M))
      (i : fixedPointsSubMul (ι → sphere (0 : ℂ) 1) M →[ι → sphere (0 : ℂ) 1] V)
      (r : V →[ι → sphere (0 : ℂ) 1] fixedPointsSubMul (ι → sphere (0 : ℂ) 1) M)
      (hi : Continuous i) (hr : Continuous r), (∀ x, (i x : M) = x) ∧ (∀ x, r (i x) = x) ∧
      ∃ H : Homotopy (ContinuousMap.mk (i ∘ r) (hi.comp hr)) (ContinuousMap.id V),
        ∀ (s : unitInterval) (t : ι → sphere (0 : ℂ) 1) (v : V), H (s, t • v) = t • H (s, v) := by
  -- The fixed points of `T` are those of `K`.
  have hfixK : MulAction.fixedPoints (ι → sphere (0 : ℂ) 1) M = MulAction.fixedPoints K M :=
    fixedPoints_eq_of_smul_eq_of_surjective hφ hsmul
  -- The equivariant tube `W` of the fixed set of `K`, which is `T`-invariant.
  obtain ⟨W, hWo, -, hWK, hFW, r, hr, Γ, hΓ⟩ :=
    exists_deformation_fixedPoints_subset_of_compactSpace I IK isOpen_univ
      (Set.subset_univ (MulAction.fixedPoints K M))
  let V : SubMulAction (ι → sphere (0 : ℂ) 1) M :=
    { carrier := W
      smul_mem' t x hx := by rw [hsmul]; exact (hWK (φ t) x).2 hx }
  let i : fixedPointsSubMul (ι → sphere (0 : ℂ) 1) M →[ι → sphere (0 : ℂ) 1] V :=
    { toFun x := ⟨x, hFW (hfixK ▸ mem_fixedPointsSubMul.1 x.property)⟩
      map_smul' _ _ := rfl }
  have hi_apply (x : fixedPointsSubMul (ι → sphere (0 : ℂ) 1) M) : (i x : M) = x := rfl
  -- A point `t • v` of `V`, read in `W`, is `φ t • v`.
  have hW (t : ι → sphere (0 : ℂ) 1) (v : V) :
      (⟨((t • v : V) : M), (t • v).property⟩ : W) =
        ⟨φ t • (v : M), (hWK (φ t) v).2 v.property⟩ :=
    Subtype.ext (by rw [SubMulAction.val_smul, hsmul])
  -- The retraction `r` is `K`-invariant, since at time `0` the deformation is `r`.
  have hrK (k : K) (w : W) (hkw : k • (w : M) ∈ W) : (r ⟨k • (w : M), hkw⟩ : M) = r w := by
    have h0 : (r ⟨k • (w : M), hkw⟩ : M) = k • (r w : M) := by simpa using hΓ 0 k w hkw
    exact h0.trans ((r w).property k)
  let r' : V →[ι → sphere (0 : ℂ) 1] fixedPointsSubMul (ι → sphere (0 : ℂ) 1) M :=
    { toFun v := ⟨r ⟨v, v.property⟩, mem_fixedPointsSubMul.2 <|
        fixedPoints_subset_fixedPoints_of_smul_eq φ hsmul (r ⟨v, v.property⟩).property⟩
      map_smul' t v := by
        rw [smul_fixedPointsSubMul]
        refine Subtype.ext ?_
        -- Unfold `r'` at `t • v` and `v`.
        change (r ⟨((t • v : V) : M), (t • v).property⟩ : M) = r ⟨v, v.property⟩
        rw [hW]
        exact hrK (φ t) ⟨v, v.property⟩ _ }
  have hr'_apply (v : V) : (r' v : M) = r ⟨v, v.property⟩ := rfl
  have hr' : Continuous r' :=
    ((continuous_subtypeVal.comp r.continuous).comp
      (continuous_subtypeVal.subtype_mk _)).subtype_mk _
  -- The deformation `Γ`, read on `V`, joins `i ∘ r'` to the identity through equivariant maps.
  let g : C(unitInterval × V, V) :=
    ⟨fun p ↦ ⟨Γ (p.1, ⟨p.2, p.2.property⟩), (Γ (p.1, ⟨p.2, p.2.property⟩)).property⟩,
      ((continuous_subtypeVal.comp Γ.continuous).comp (continuous_fst.prodMk
        ((continuous_subtypeVal.comp continuous_snd).subtype_mk _))).subtype_mk _⟩
  have hg (p : unitInterval × V) : (g p : M) = Γ (p.1, ⟨p.2, p.2.property⟩) := rfl
  refine ⟨V, hWo, i, r', continuous_subtypeVal.subtype_mk _, hr', hi_apply, fun x ↦ ?_, ?_⟩
  · have hix : (⟨(i x : M), (i x).property⟩ : W) = ContinuousMap.inclusion hFW
        ⟨x, hfixK ▸ mem_fixedPointsSubMul.1 x.property⟩ := Subtype.ext (by simp [hi_apply])
    exact Subtype.ext (by rw [hr'_apply, hix, hr])
  refine ⟨{ toContinuousMap := g
            map_zero_left v := Subtype.ext <| by simp [hg, hi_apply, hr'_apply]
            map_one_left v := Subtype.ext <| by simp [hg] }, fun s t v ↦ ?_⟩
  refine Subtype.ext ?_
  -- The homotopy is `g`.
  change (g (s, t • v) : M) = ((t • g (s, v) : V) : M)
  rw [SubMulAction.val_smul, hg, hg, hW, hsmul]
  exact hΓ s (φ t) ⟨v, v.property⟩ _

variable (I) in
include I in
/-- **The localization theorem for smooth torus actions at the finite stages.** Let a compact Lie
group `K` act smoothly on a compact boundaryless second countable manifold `M`, and let the torus
`T = (S¹)^ι` act continuously on `M` through a surjective homomorphism `φ : T → K`,
`t • x = φ t • x`. Then there are finitely many nonzero weights `a¹, …, aʳ ∈ ℤ^ι`, with product
`e = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` in the integral cohomology ring of `(CPⁿ)^ι`, such that for every `n` the
restriction `ρ : H*(ETₙ ×_T M; ℤ) → H*((CPⁿ)^ι × M^T; ℤ)` along the map of Borel constructions
induced by the inclusion of the fixed locus `M^T` has kernel and cokernel killed by `e`:

* if `ρ y = 0`, then `π^* e * y = 0`;
* for every class `z` of `(CPⁿ)^ι × M^T`, the product `pr₁^* e * z` lies in the image of `ρ`.

The weights do not depend on `n`. -/
theorem
    exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul_of_contMDiff
    [Fintype ι] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M] [CompactSpace M]
    (IK : ModelWithCorners ℝ EK HK) [IsManifold IK ∞ K] [ContMDiffSMul IK I ∞ K M]
    (φ : (ι → sphere (0 : ℂ) 1) →* K) (hφ : Function.Surjective φ)
    (hsmul : ∀ (t : ι → sphere (0 : ℂ) 1) (x : M), t • x = φ t • x) :
    ∃ l : List (ι → ℤ), (∀ a ∈ l, a ≠ 0) ∧ ∀ n : ℕ,
      (∀ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨totalSpaceMap (G := ι → sphere (0 : ℂ) 1)
              (P := MapFiber (torusModelProj ι n))
              (fixedPointsSubMul (ι → sphere (0 : ℂ) 1) M).subtype ∘
              (prodHomeomorphOfTrivial (G := ι → sphere (0 : ℂ) 1)
                (F := fixedPointsSubMul (ι → sphere (0 : ℂ) 1) M)
                (MapFiber (torusModelProj ι n)) smul_fixedPointsSubMul).symm,
            (continuous_totalSpaceMap _ continuous_subtypeVal).comp
              (Homeomorph.continuous _)⟩) y = 0 →
        TopCat.singularCohomologyAlgHom
          (AssociatedBundle.projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M)
          (l.map fun a ↦ DirectSum.of _ 2
            ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
              (∑ i, a i • TopCat.singularCohomologyMap
                (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
                (hopfLineFirstChernClass n)))).prod * y = 0) ∧
      ∀ z, ∃ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨totalSpaceMap (G := ι → sphere (0 : ℂ) 1)
              (P := MapFiber (torusModelProj ι n))
              (fixedPointsSubMul (ι → sphere (0 : ℂ) 1) M).subtype ∘
              (prodHomeomorphOfTrivial (G := ι → sphere (0 : ℂ) 1)
                (F := fixedPointsSubMul (ι → sphere (0 : ℂ) 1) M)
                (MapFiber (torusModelProj ι n)) smul_fixedPointsSubMul).symm,
            (continuous_totalSpaceMap _ continuous_subtypeVal).comp
              (Homeomorph.continuous _)⟩) y =
          TopCat.singularCohomologyAlgHom
            (TopCat.ofHom (ContinuousMap.fst :
              C((ι → ComplexProjectiveSpace n) × fixedPointsSubMul (ι → sphere (0 : ℂ) 1) M, _)))
            (l.map fun a ↦ DirectSum.of _ 2
              ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
                (∑ i, a i • TopCat.singularCohomologyMap
                  (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))
                  2 (hopfLineFirstChernClass n)))).prod * z := by
  obtain ⟨V, hV, i, r, hi, hr, hi_apply, hri, H, hH⟩ :=
    exists_retraction_fixedPointsSubMul I IK φ hφ hsmul
  have hcomp : V.subtype.comp i = (fixedPointsSubMul (ι → sphere (0 : ℂ) 1) M).subtype :=
    MulActionHom.ext hi_apply
  obtain ⟨l, hl, h⟩ :=
    exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_fst_mul V hV
      (fun x hx ↦ by simpa only [hi_apply] using (i ⟨x, mem_fixedPointsSubMul.2 hx⟩).property)
      smul_fixedPointsSubMul i r hi hr hri H hH
  simp only [hcomp] at h
  exact ⟨l, hl, h⟩

end TauCeti.ComplexProjectiveSpace
