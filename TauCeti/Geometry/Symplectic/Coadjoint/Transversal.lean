/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Orbit
import TauCeti.Algebra.Lie.Coadjoint
import TauCeti.Geometry.Lie.Subgroup.Quotient
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Transversal
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel

/-!
# An embedded coadjoint orbit meets a transverse affine slice only at its base point

Let `G` be a real Lie group with Lie algebra `𝔤`, fix `ν ∈ 𝔤*`, and let `O` be the coadjoint orbit
of `ν`, the image of the injective immersion `ι : G ⧸ G_ν → 𝔤*`, `[g] ↦ Ad*_g ν`
(`Module.Dual.injective_differential_orbitMap_coadjointRepresentation`). Its tangent image at the
base point is `𝔤 · ν = {⁅ξ, ν⁆}`: in the direction of the generator `ξ_O` the orbit map moves at
the rate `⁅ξ, ν⁆`. Let `S ⊆ 𝔤*` be a subspace that meets `𝔤 · ν` only in `0`.

If the orbit map is a topological embedding, which for a σ-compact group happens exactly when `O`
is locally closed in `𝔤*` (`Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_iff`), then
near `ν` the orbit meets the affine slice `ν + S` only at `ν`
(`Module.Dual.eventually_eq_of_mem_range_orbitMap_coadjointRepresentation_of_sub_mem`):
for covectors `φ x` tending to `ν`, eventually `φ x ∈ O` and `φ x - ν ∈ S` force `φ x = ν`. This
is the general fact that an embedded image meets a transverse affine subspace in an isolated point
(`Topology.IsEmbedding.eventually_eq_of_sub_mem`), applied to the orbit map read in a basis of
`𝔤`. Local closedness of `O` is what makes the slice meet `O` near `ν` in only one point, rather
than in a sequence of points of `O` accumulating at `ν` from far along the orbit.

This is the transversality behind the description of `μ⁻¹(O)` near an orbit by the
Marle–Guillemin–Sternberg normal form: the momentum map of the local model takes its values near
`ν` in such a slice. Bates and Lerman likewise work with a locally closed orbit `O` (p. 8).

## Main results

* `Module.Dual.eventually_eq_of_mem_range_orbitMap_coadjointRepresentation_of_sub_mem`: an embedded
  coadjoint orbit meets a transverse affine slice through `ν` only at `ν`, near `ν`.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, p. 8 (locally closed coadjoint orbits and the preimage `μ⁻¹(O)`).
* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
-/

public section

open Function Filter Topology Module TauCeti TauCeti.Lie
open scoped Manifold ContDiff

namespace Module.Dual

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ν : Module.Dual ℝ (GroupLieAlgebra I G)} {κ : Type*}

/-- **An embedded coadjoint orbit meets a transverse affine slice only at its base point.** Let the
orbit map `[g] ↦ Ad*_g ν`, read in a basis `b` of `𝔤`, be a topological embedding, and let `S` be
a subspace of `𝔤*` containing no nonzero vector `⁅ξ, ν⁆` of the tangent space `𝔤 · ν` of the orbit.
If covectors `φ x` tend to `ν` along a filter, then eventually `φ x` lies on the orbit of `ν` with
`φ x - ν ∈ S` only when `φ x = ν`. -/
theorem eventually_eq_of_mem_range_orbitMap_coadjointRepresentation_of_sub_mem
    (b : Basis κ ℝ (GroupLieAlgebra I G))
    (hO : IsEmbedding fun o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν ↦
      fun i ↦ (coadjointRepresentation ℝ I G).orbitMap ν o (b i))
    {S : Submodule ℝ (Module.Dual ℝ (GroupLieAlgebra I G))}
    (hS : ∀ ξ : GroupLieAlgebra I G, ⁅ξ, ν⁆ ∈ S → ⁅ξ, ν⁆ = 0)
    {X : Type*} {l : Filter X} {φ : X → Module.Dual ℝ (GroupLieAlgebra I G)}
    (hφ : Tendsto (fun x i ↦ φ x (b i)) l (𝓝 fun i ↦ ν (b i))) :
    ∀ᶠ x in l, φ x ∈ Set.range ((coadjointRepresentation ℝ I G).orbitMap ν) →
      φ x - ν ∈ S → φ x = ν := by
  have : Fintype κ := @Fintype.ofFinite κ (Module.Finite.finite_basis b)
  set x₀ : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν := QuotientGroup.mk 1
  have hμ := ν.isEquivariantMomentMap_coadjointOrbitForm.toIsMomentMap
  -- Covectors read in the basis `b`.
  let c : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] κ → ℝ :=
    LinearMap.pi fun i ↦ Module.Dual.eval ℝ (GroupLieAlgebra I G) (b i)
  have hcinj : Function.Injective c := fun α β h ↦ b.ext fun i ↦ congrFun h i
  -- At the base point, the orbit map moves along the generator `ξ_O` at the rate `⁅ξ, ν⁆`.
  have hdiff (ξ : GroupLieAlgebra I G) :
      hμ.differential x₀ (fundamentalVectorField _ ξ x₀) = ⁅ξ, ν⁆ := by
    ext η
    rw [hμ.differential_apply,
      mvfderiv_orbitMap_coadjointRepresentation_apply_fundamentalVectorField,
      Representation.orbitMap_mk, map_one, one_apply_eq_self, Module.Dual.lie_apply_eq_apply_lie]
  -- So no nonzero tangent vector at `x₀` is carried into `S`.
  have hd (v : TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x₀) :
      mvfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun o i ↦ (coadjointRepresentation ℝ I G).orbitMap ν o (b i)) x₀ v ∈ S.map c →
        v = 0 := by
    rintro ⟨α, hαS, hα⟩
    obtain ⟨ξ, rfl⟩ := Subgroup.surjective_fundamentalVectorField
      (isClosed_stabilizer_coadjointRepresentation I ν) x₀ v
    have hc : c α = c ⁅ξ, ν⁆ := by
      rw [hα, ← hdiff]
      ext i
      exact hμ.mfderiv_components_apply b x₀ _ i
    have h0 : ⁅ξ, ν⁆ = 0 := hS ξ (hcinj hc ▸ hαS)
    exact ν.injective_differential_orbitMap_coadjointRepresentation x₀ (by rw [hdiff, h0, map_zero])
  have hev := hO.eventually_eq_of_sub_mem hd
  simp only [x₀, Representation.orbitMap_mk, map_one, one_apply_eq_self] at hev
  filter_upwards [hφ hev] with x hx ⟨o, ho⟩ hxS
  refine hcinj (hx ⟨o, by simp only [ho]⟩ ⟨φ x - ν, hxS, ?_⟩)
  ext i
  simp [c]

end Module.Dual
