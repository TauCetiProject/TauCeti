/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Isogeny.DualMeasure
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Chamber
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The Duistermaat–Heckman density with a finite generic stabilizer

Let a torus `G` act on a symplectic manifold `(M, σ)` through a surjective homomorphism
`φ : G → Q` onto a torus `Q` with finite kernel, an *isogeny*: `g • x = φ(g) • x`. This is the
situation of a Hamiltonian torus action whose ineffective kernel `ker φ` is finite, for instance a
circle acting on `ℂ²` with weights `(k a, k b)`, which factors through the `k`-th power map with
kernel the `k`-th roots of unity. Every point of `M` then has `ker φ` in its stabilizer, so the
generic stabilizer of `G` contains `ker φ`. Where `Q` acts freely, it is exactly the finite group
`ker φ`, which is nontrivial unless `φ` is injective. If `ν : M → 𝔮*` is a moment map of `Q`,
then `μ = ν ∘ dφ` is the moment map of `G`, and this file computes the Duistermaat–Heckman measure
of `μ` from that of `ν`.

On the duals, measure volumes by the Lebesgue measures `vol_{𝔤*}` and `vol_{𝔮*}` for which the
weight lattices have covolume one. The transpose `T : y ↦ y ∘ dφ` is a linear isomorphism
`𝔮* → 𝔤*` with `T_* vol_{𝔮*} = |ker φ|⁻¹ vol_{𝔤*}`
(`ContinuousMonoidHom.map_comp_dualMeasure_periodLatticeMap`), and the Duistermaat–Heckman
measure of `μ` is the pushforward along `T` of that of `ν`. So a density `f` of the
Duistermaat–Heckman measure of `ν` over a set of values `C` becomes the density `f ∘ T⁻¹`, divided
by `|ker φ|`, over `T(C)`
(`TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure_restrict_image_eq_smul_withDensity_of_comp`).

Combined with the Duistermaat–Heckman theorem over values where `Q` acts freely, in the form with
the lattice-normalized measure
(`duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_dualMeasure`, in the namespace
`TauCeti.SmoothTwoForm.HamiltonianTorusData` like the next result, in
`TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Chamber`), this gives the density over
values where the stabilizers of `G` are exactly `ker φ`:

`DH_μ = (2π)ⁿ |ker φ|⁻¹ vol(X_c) vol_{𝔤*}` over `T(C)`, at `T(c)`

(`duistermaatHeckmanMeasure_restrict_image_eq_smul_withDensity_of_isogeny`), where
`X_c = μ⁻¹(T c) / G = ν⁻¹(c) / Q` is the reduced space with its reduced symplectic volume.
The factor `vol(X_c) / |ker φ|` is the volume of `X_c` counted with the inverse order of the full
stabilizer, which is `ker φ` at every point: the finite generic stabilizer is not erased. For the
weights `(k, k)` on `ℂ²` at level `c` the reduced space has area `2π c / k` and the density is
`2π · (2π c / k) / k`; compare `TauCeti.Toric.map_volume_weightedNormSq_div_two`.

## Main results

* `TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure_restrict_image_eq_smul_withDensity_of_comp`:
  transport of a Duistermaat–Heckman density along an isogeny.
* `duistermaatHeckmanMeasure_restrict_image_eq_smul_withDensity_of_isogeny`, in the namespace
  `TauCeti.SmoothTwoForm.HamiltonianTorusData`: the Duistermaat–Heckman density over values where
  the stabilizers are the finite kernel of an isogeny.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (finite stabilizers and the
  Duistermaat–Heckman measure).
-/

public section

noncomputable section

open Function MeasureTheory Module Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G] [ConnectedSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]

/-! ### Transport along an isogeny -/

section Transport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HQ : Type*} [TopologicalSpace HQ] {J : ModelWithCorners ℝ F HQ} [J.Boundaryless]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] [CommGroup Q] [LieGroup J ∞ Q] [T2Space Q]
  [IsTopologicalGroup Q] [CompactSpace Q]
  [MeasurableSpace (StrongDual ℝ F)] [BorelSpace (StrongDual ℝ F)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **Transport of a Duistermaat–Heckman density along an isogeny.** Let `φ : G → Q` be a
continuous homomorphism of compact commutative Lie groups, `G` connected, with bijective
differential `dφ` at the identity, and let `μ = ν ∘ dφ` for maps `ν : M → 𝔮*` and `μ : M → 𝔤*`, as
for the moment map of an action of `G` through `φ`. If over a set `C` of values the
Duistermaat–Heckman measure of `ν` is `c` times the lattice-normalized measure with density `f`,
then over the image `T(C)` under the transpose `T : y ↦ y ∘ dφ` the Duistermaat–Heckman measure of
`μ` is `c / |ker φ|` times the lattice-normalized measure with density `f ∘ T⁻¹`. -/
theorem duistermaatHeckmanMeasure_restrict_image_eq_smul_withDensity_of_comp
    (σ : SmoothTwoForm 𝓘(ℝ, E') M) (φ : G →ₜ* Q)
    (hφ : Bijective ((φ : G →* Q).groupLieAlgebraMap I J)) {N : ℕ} [Fact (finrank ℝ E' = 2 * N)]
    {ν : M → StrongDual ℝ F} (hν : Measurable ν) {μ : M → StrongDual ℝ E}
    (hμ : ∀ x, μ x = (ν x).comp ((φ : G →* Q).groupLieAlgebraMap I J))
    {C : Set (StrongDual ℝ F)} (c : ENNReal) (f : StrongDual ℝ F → ENNReal)
    (hDH : (σ.duistermaatHeckmanMeasure N ν).restrict C =
      c • (isIntegralLattice_periodLatticeMap J Q).dualMeasure.withDensity f) :
    let T : StrongDual ℝ F ≃L[ℝ] StrongDual ℝ E :=
      (LinearEquiv.ofBijective ((φ : G →* Q).groupLieAlgebraMap I J).toLinearMap
        hφ).toContinuousLinearEquiv.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    (σ.duistermaatHeckmanMeasure N μ).restrict (T '' C) =
      (c * (Nat.card φ.ker : ENNReal)⁻¹) •
        (isIntegralLattice_periodLatticeMap I G).dualMeasure.withDensity fun y ↦ f (T.symm y) := by
  intro T
  have hT : ⇑T = fun y : StrongDual ℝ F ↦
      (y.comp ((φ : G →* Q).groupLieAlgebraMap I J) : StrongDual ℝ E) := by
    -- `T` is built on `GroupLieAlgebra`, a type synonym of the model spaces, so the `simp` lemmas
    -- for `arrowCongr` and `ofBijective` do not match it syntactically; `arrowCongr_apply` applies
    -- after unfolding the synonym.
    ext y ξ
    exact ContinuousLinearEquiv.arrowCongr_apply _ _ y ξ
  let e : StrongDual ℝ F ≃ᵐ StrongDual ℝ E := T.toHomeomorph.toMeasurableEquiv
  have he : ⇑e = ⇑T := by simp [e]
  have he_symm : ⇑e.symm = ⇑T.symm := by simp [e]
  -- The Duistermaat–Heckman measure of `μ` is the pushforward of that of `ν` along `T`.
  have hmap : σ.duistermaatHeckmanMeasure N μ = (σ.duistermaatHeckmanMeasure N ν).map e := by
    have hμT : μ = T ∘ ν := funext fun x ↦ by rw [comp_apply, hT]; exact hμ x
    rw [hμT, duistermaatHeckmanMeasure_comp T.continuous.measurable hν, he]
  -- Restricting to `T(C)` commutes with the pushforward, since `T` is a bijection.
  have hres : (σ.duistermaatHeckmanMeasure N μ).restrict (T '' C) =
      ((σ.duistermaatHeckmanMeasure N ν).restrict C).map e := by
    rw [hmap, e.restrict_map, he, Set.preimage_image_eq C T.injective]
  -- Transport the density along `e` and compare the two lattice-normalized measures.
  rw [hres, hDH, Measure.map_smul, e.map_withDensity, he_symm, he, hT,
    ContinuousMonoidHom.map_comp_dualMeasure_periodLatticeMap φ hφ, withDensity_smul_measure,
    smul_smul]
  exact e.measurable.aemeasurable

end Transport

/-! ### Finite generic stabilizers -/

namespace HamiltonianTorusData

variable [MulAction G M]
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {J'' : ModelWithCorners ℝ E'' H''}
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP}
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {r : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HQ : Type*} [TopologicalSpace HQ] {J : ModelWithCorners ℝ F HQ} [J.Boundaryless]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] [CommGroup Q] [LieGroup J ∞ Q] [T2Space Q]
  [IsTopologicalGroup Q] [CompactSpace Q] [ConnectedSpace Q]
  [MeasurableSpace (StrongDual ℝ F)] [BorelSpace (StrongDual ℝ F)]
  [MulAction Q M] [ContMDiffSMul J 𝓘(ℝ, E') ∞ Q M]

/-- **The Duistermaat–Heckman density with a finite generic stabilizer.** Let a torus `G` act on a
Lindelöf manifold `M` of dimension `2N = 2 (r + n)` through a homomorphism `φ : G → Q` to a torus
`Q` of dimension `n`, with bijective differential `dφ`, so that `φ` is onto and `ker φ` is
finite. Let
`ν : M → 𝔮*` be the moment map of Hamiltonian torus data of `Q` for a nondegenerate two-form `σ`,
so that `μ = ν ∘ dφ` is the moment map of `G`. Let `C ⊆ 𝔮*` be an open set of values over which
the stabilizer in `G` of every point is exactly `ker φ`, and present each reduced space
`X_c = ν⁻¹(c) / G` with its reduced form `τ_c`, as in
`TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_restrict_eq_withDensity`.
Then over the image `T(C)` of `C` under the transpose `T : y ↦ y ∘ dφ`, the Duistermaat–Heckman
measure of `μ` is the Lebesgue measure for which the weight lattice of `G` has covolume one, with
density `(2π)ⁿ vol(X_c, τ_c) / |ker φ|` at `T c`. -/
theorem duistermaatHeckmanMeasure_restrict_image_eq_smul_withDensity_of_isogeny
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N n : ℕ} [Fact (finrank ℝ E' = 2 * N)] [Fact (finrank ℝ E'' = 2 * r)]
    {ν : M → Module.Dual ℝ (GroupLieAlgebra J Q)} (h : σ.HamiltonianTorusData ν)
    (hσ : σ.IsNondegenerate) (hn : finrank ℝ F = n) (hN : r + n = N)
    (φ : G →ₜ* Q) (hφ : Bijective ((φ : G →* Q).groupLieAlgebraMap I J))
    (hsmul : ∀ (g : G) (x : M), g • x = φ g • x) {C : Set (StrongDual ℝ F)} (hC : IsOpen C)
    (hstab : ∀ x, (LinearMap.toContinuousLinearMap (ν x) : StrongDual ℝ F) ∈ C →
      MulAction.stabilizer G x = φ.ker)
    {P : StrongDual ℝ F → Type*} [∀ c, TopologicalSpace (P c)] [∀ c, ChartedSpace HP (P c)]
    {X : StrongDual ℝ F → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, ChartedSpace H'' (X c)]
    [∀ c, IsManifold J'' ∞ (X c)] [∀ c, T2Space (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)] [∀ c, LindelofSpace (X c)] {i : ∀ c, P c → M}
    {π : ∀ c, P c → X c} {τ : ∀ c, SmoothTwoForm J'' (X c)}
    (hi : ∀ c ∈ C, Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E') ∞ (i c))
    (hrange : ∀ c ∈ C, range (i c) =
      (fun x ↦ (LinearMap.toContinuousLinearMap (ν x) : StrongDual ℝ F)) ⁻¹' {c})
    (hπ : ∀ c ∈ C, MDifferentiable IP J'' (π c)) (hπsurj : ∀ c ∈ C, Surjective (π c))
    (hfib : ∀ c ∈ C, ∀ p p', π c p = π c p' ↔ ∃ g : G, g • i c p = i c p')
    (hτ : ∀ c ∈ C, TauCeti.mpullback IP J'' (π c) (τ c).val =
      TauCeti.mpullback IP 𝓘(ℝ, E') (i c) σ.val) :
    let T : StrongDual ℝ F ≃L[ℝ] StrongDual ℝ E :=
      (LinearEquiv.ofBijective ((φ : G →* Q).groupLieAlgebraMap I J).toLinearMap
        hφ).toContinuousLinearEquiv.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    (σ.duistermaatHeckmanMeasure N fun x ↦ (LinearMap.toContinuousLinearMap
        ((ν x).comp ((φ : G →* Q).groupLieAlgebraMap I J).toLinearMap) : StrongDual ℝ E)).restrict
        (T '' C) =
      (ENNReal.ofReal (2 * Real.pi) ^ n * (Nat.card φ.ker : ENNReal)⁻¹) •
        (isIntegralLattice_periodLatticeMap I G).dualMeasure.withDensity
          fun y ↦ C.indicator (fun c ↦ (τ c).liouvilleMeasure r univ) (T.symm y) := by
  have hφs : Surjective φ := φ.surjective_of_surjective_lieMap
    ((φ.bijective_lieMap_iff_bijective_groupLieAlgebraMap.2 hφ).2)
  -- Over `C` the effective group `Q` acts freely, with the same orbits as `G`.
  have hfreeQ (x : M) (hx : (LinearMap.toContinuousLinearMap (ν x) : StrongDual ℝ F) ∈ C) :
      MulAction.stabilizer Q x = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun q hq ↦ ?_
    obtain ⟨g, rfl⟩ := hφs q
    have hg : g ∈ MulAction.stabilizer G x := by
      rw [MulAction.mem_stabilizer_iff, hsmul]
      exact hq
    rw [hstab x hx] at hg
    exact hg
  have hfibQ (c : StrongDual ℝ F) (hc : c ∈ C) (p p' : P c) :
      π c p = π c p' ↔ ∃ q : Q, q • i c p = i c p' := by
    rw [hfib c hc]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨φ g, by rwa [← hsmul]⟩, fun ⟨q, hq⟩ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := hφs q
    exact ⟨g, by rwa [hsmul]⟩
  have hν : Measurable fun x ↦ (LinearMap.toContinuousLinearMap (ν x) : StrongDual ℝ F) :=
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable
  have hDH := h.duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_dualMeasure hσ hn hN hC
    hfreeQ hi hrange hπ hπsurj hfibQ hτ
  -- `μ = ν ∘ dφ` holds by definition: `LinearMap.toContinuousLinearMap` does not change the
  -- underlying function, and `GroupLieAlgebra J Q` is a type synonym of `F`, which keeps the
  -- rewriting lemmas for `comp` from matching across the two spellings of the duals.
  exact duistermaatHeckmanMeasure_restrict_image_eq_smul_withDensity_of_comp σ φ hφ hν
    (fun _ ↦ rfl) _ _ hDH

end HamiltonianTorusData

end TauCeti.SmoothTwoForm
