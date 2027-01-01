/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AtiyahBott.Kuranishi
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.LocalModel
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SliceQuotient

/-!
# The zero-level stabilizer quotient and the local gauge quotient

Let `P` be a principal `G`-bundle over a closed oriented surface `Σ` with a Riemannian metric, `G`
compact, `κ` a symmetric nondegenerate `Ad`-invariant bilinear form on the Lie algebra, and `Θ` a
connection form on `P` with central curvature, for instance a flat one. Near `Θ`, Kuranishi's
thickening is a finite-dimensional manifold with an action of the stabilizer `Z_Θ` of `Θ` in the
gauge group and with a moment map `m`, `TauCeti.PrincipalBundle.stabilizerMoment`. The singular
symplectic quotient of the thickening is the quotient of the zero level of `m` by `Z_Θ`.

This file compares this quotient with the space of gauge equivalence classes of connections with the
curvature `F_Θ` near `Θ`. There is a neighbourhood `U` of `0` in `H^s`, `s > 1`, such that the part
`Z` of the zero level formed by the smooth `η` in `U` is invariant under `Z_Θ`, and the map
`η ↦ [Θ + η]` from `Z` to gauge equivalence classes

* is constant on the orbits of `Z_Θ` and separates them, so it is injective on the quotient of `Z`
  by `Z_Θ`;
* has in its image the class of every smooth connection near `Θ` in `H^s` with curvature `F_Θ`;
* preserves stabilizers: for `η` in `Z`, the stabilizer of `Θ + η` in the gauge group is the
  stabilizer of `η` in `Z_Θ`. In particular, points of `Z` whose stabilizers are conjugate in `Z_Θ`
  give connections whose stabilizers are conjugate in the gauge group, so each orbit-type piece of
  the quotient of `Z` by `Z_Θ` maps into a single orbit-type piece of the gauge quotient.

The full stabilizers are compared, including the elements of `Z_Θ` which act trivially on all
connections.

## Main results

* `exists_mem_nhds_gaugeStabilizer_add_eq_and_mem_orbit_iff_of_stabilizerMoment_eq_zero`, in the
  namespace `TauCeti.AssociatedBundle`: the comparison.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open Bundle Filter Module TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

variable {ν : Type*} [Fintype ν]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [IsIsometricSMul G (AdjointModule IG G)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2)) (hκs : ∀ u v, κ u v = κ v u)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The norm on the model fibre `Hom(Hom(E, F), Hom(Hom(E, F), Λ² E* ⊗ F))` of quadratic terms, and
-- the continuity of addition needed for the module structure on such fibrewise bilinear maps.
attribute [local instance] SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm SmoothBundleForm.continuousAddContinuousLinearMap

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **The zero-level stabilizer quotient and the local gauge quotient.** Let `Θ` be a connection
form with central curvature on a principal bundle with compact structure group over a closed
oriented surface. There is a neighbourhood `U` of `0` in `H^s`, `dim M < 2 s`, with the following
properties. Let `Z` be the set of the smooth `η` in `U` which lie in Kuranishi's thickening and at
which the moment map of the stabilizer of `Θ` vanishes.

* For `η ∈ Z`, the stabilizer of `Θ + η` in the gauge group consists of the elements of the
  stabilizer of `Θ` which fix `η`.
* For `η`, `η'` in `Z`, the connections `Θ + η` and `Θ + η'` are gauge equivalent if and only if
  `η` and `η'` are in the same orbit of the stabilizer of `Θ`.
* The stabilizer of `Θ` preserves `Z`.
* Every smooth connection `Θ + ζ` with the curvature of `Θ`, and `ζ` small in `H^s`, is gauge
  equivalent to `Θ + η` for some `η ∈ Z`.

So `η ↦ Θ + η` induces an injective map from the quotient of `Z` by the stabilizer of `Θ` to the
gauge equivalence classes of connections with the curvature of `Θ`, whose image contains the classes
of all smooth connections near `Θ` in `H^s` with the curvature of `Θ`, and which preserves
stabilizers. -/
theorem exists_mem_nhds_gaugeStabilizer_add_eq_and_mem_orbit_iff_of_stabilizerMoment_eq_zero
    [CompactSpace G] (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    (B : SquareChartPartition ν I₀ ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace I₀ x →L[ℝ] AdjointBundle IG G P x) →L[ℝ] DensityBundle I₀ M x))
    {s : ℝ} (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ U ∈ 𝓝 (0 : B.sobolevSpace s),
      let Z : Set (adTensorialForms G P I₀ IG 1) :=
        {η | B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ U ∧
          adTensorialOneFormsEquivSection η ∈
            (covariantDerivative (F := AdjointModule IG G) Θ).kuranishiThickening
              (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P I₀))
                (leviCivitaConnection I₀ M) ∧
          stabilizerMoment hβ hΘ hκ o hκs η = 0}
      (∀ η ∈ Z, gaugeStabilizer (Θ + η.val) = gaugeStabilizer Θ ⊓ gaugeStabilizer η.val) ∧
      (∀ η ∈ Z, ∀ η' ∈ Z, Θ + η'.val ∈ MulAction.orbit (gaugeGroup G P I₀ IG) (Θ + η.val) ↔
        η'.val ∈ MulAction.orbit (gaugeStabilizer Θ) η.val) ∧
      (∀ u ∈ gaugeStabilizer Θ, ∀ η ∈ Z, gaugePullback u η ∈ Z) ∧
      ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s), ∀ ζ : adTensorialForms G P I₀ IG 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = a →
        gaugeCurvature β (Θ + ζ.val) = gaugeCurvature β Θ →
        ∃ η ∈ Z, Θ + η.val ∈ MulAction.orbit (gaugeGroup G P I₀ IG) (Θ + ζ.val) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨U, hU, h, hUinv⟩ :=
    exists_mem_nhds_forall_gaugeStabilizer_add_eq_and_mem_orbit_iff hΘ B hs
  have hZ := smoothFormalAdjoint_eq_zero_and_gaugeCurvature_add_eq_iff_stabilizerMoment
    (P := P) hβ hΘ hκ o hκs hκ' hF
  refine ⟨U, hU, fun η hη ↦ (h η hη.1 ((hZ η).2 hη.2).1).1,
    fun η hη η' hη' ↦ ((h η hη.1 ((hZ η).2 hη.2).1).2 η' hη'.1 ((hZ η').2 hη'.2).1).1,
    fun u hu η hη ↦ ⟨hUinv u hu η hη.1,
      (gaugePullback_mem_kuranishiThickening_iff_of_mem_gaugeStabilizer hΘ _ hu η).2 hη.2.1,
      ?_⟩, ?_⟩
  · -- The moment map is equivariant, and `ξ` is the transform of `Φ_{u⁻¹}^* ξ` by `u`.
    ext ξ
    have h₁ := stabilizerMoment_gaugePullback_of_mem_gaugeStabilizer hβ hΘ hκ o hκs hu η
      ⟨_, gaugePullback_mem_ker_adCovariantDeriv_of_mem_gaugeStabilizer hβ hΘ (inv_mem hu)
        ξ.property⟩
    rw [hη.2.2, LinearMap.zero_apply] at h₁
    rw [LinearMap.zero_apply]
    have hξ : gaugePullback u (gaugePullback u⁻¹ (ξ : adTensorialForms G P I₀ IG 0)) = ξ := by
      rw [← LinearMap.comp_apply, ← gaugePullback_mul, inv_mul_cancel, gaugePullback_one,
        LinearMap.id_apply]
    convert h₁ using 2
    exact Subtype.ext hξ.symm
  filter_upwards [eventually_exists_mem_orbit_gaugeGroup_and_smoothFormalAdjoint_eq_zero hβ hΘ hF B
    hs hU] with a ha ζ hζa hζ
  obtain ⟨η, hηU, hη, hηF, horb⟩ := ha ζ hζa hζ
  exact ⟨η, ⟨hηU, (hZ η).1 ⟨hη, hηF⟩⟩, horb⟩

end TauCeti.AssociatedBundle
