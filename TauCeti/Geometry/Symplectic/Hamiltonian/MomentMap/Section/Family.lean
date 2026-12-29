/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.RegularValue.Section
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.LinearAlgebra.LinearMap.Coprod
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Families of sections of a torus moment map through free orbits

Let a commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, act smoothly and properly on
a boundaryless manifold `M` of dimension `2 (r + dim G)`, preserving a two-form `σ`, with moment
map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`). A *family of sections* of `μ`
over an open set `U ⊆ 𝔤* × ℝ^{2r}` is a map `s`, smooth on `U`, with `μ (s (c, b)) = c`: for each
value `c` the map `b ↦ s (c, b)` is a slice of the level `μ⁻¹(c)` transverse to the orbits, which
`2r` parameters `b` chart near a point of the reduced space `μ⁻¹(c) / G`. Families of sections that
land in free orbits and meet every orbit at most once are the input of the computation of the
Liouville and Duistermaat–Heckman measures in angle coordinates
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq`).

This file constructs them. Let `x` be a point with trivial stabilizer at which `σ` is
nondegenerate. Then over an open neighbourhood `U` of `(μ x, 0)`, inside any prescribed
neighbourhood, there is a family of sections `s` through `s (μ x, 0) = x`, landing in free orbits
and meeting every orbit at most once, whose saturation `{g • s p | g ∈ G, p ∈ U}` is open
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_contMDiffOn_section_prod_injOn_smul`). So
countably many of them sweep out the free points over any open set of values of `μ`, when `M` is
second countable
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_countable_contMDiffOn_section_prod_iUnion_eq`).

**The slice.** The action is locally free at `x`, so `μ` is a submersion at `x`
(`TauCeti.SmoothTwoForm.IsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff`), and its
differential `dμ_x` vanishes on the orbit tangent space `𝔤 · x`, since `μ` is invariant. Choose a
right inverse `R` of `dμ_x` and a complement `C ≅ ℝ^{2r}` of `𝔤 · x` in `ker dμ_x`; then
`L (a, b) = R a + b` is injective, `dμ_x (L (a, b)) = a`, and its range is a complement of
`𝔤 · x` (`LinearMap.exists_prod_isCompl_of_surjective`). Along the chart slice
`ψ v = φ⁻¹(φ x + L v)` through `x`, the map `v ↦ (μ (ψ v), v.2)` has differential the identity at
`0`, so by the inverse function theorem it has a smooth local inverse `Φ⁻¹`, and `s = ψ ∘ Φ⁻¹`
satisfies `μ (s (c, b)) = c` (`TauCeti.exists_contMDiffOn_section_prod_mfderiv_eq_comp`). Its
differential at `(μ x, 0)` is `L` precomposed with a linear isomorphism, so the slice map
`(g, p) ↦ g • s p` is a local diffeomorphism at `(1, (μ x, 0))`
(`TauCeti.isLocalDiffeomorphAt_smul_slice_iff`), and properness of the action makes it injective
on `G × U` for a smaller `U` (`IsLocalDiffeomorphAt.exists_isOpen_smul_slice`). Injectivity gives
the freeness of the orbits through `s` and that `s` meets each orbit at most once, and the slice
map is open on `G × U`.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`.

* `exists_contMDiffOn_section_prod_injOn_smul`: a family of sections through a free point, landing
  in free orbits, meeting every orbit at most once and with open saturation.
* `exists_countable_contMDiffOn_section_prod_iUnion_eq`: countably many such families, with open
  saturations, sweep out the free points over an open set of values of the moment map.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268, Section 2 (local coordinates
  near a free orbit).
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 2.
* John M. Lee, *Introduction to Smooth Manifolds*, second edition, proof of Theorem 21.10 (slices
  transverse to the orbits of a free proper action).
-/

public section

noncomputable section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace SmoothTwoForm.HamiltonianTorusData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {r : ℕ}

omit [I.Boundaryless] [I'.Boundaryless] in
/-- **The linear slice at a locally free point.** At a point `x` where the action is locally free
and `σ` is nondegenerate, on a manifold of dimension `2 (r + dim G)`, some injective linear
`L : 𝔤* × ℝ^{2r} → T_x M` has `dμ_x (L (a, b)) = a` and range a complement of the orbit tangent
space `𝔤 · x`. -/
private theorem exists_continuousLinearMap_prod_isCompl (h : σ.HamiltonianTorusData μ)
    (hdim : finrank ℝ E' = 2 * (r + finrank ℝ E)) {x : M}
    (hσx : (σ.bilinFormAt x).Nondegenerate)
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    ∃ L : StrongDual ℝ E × (Fin (2 * r) → ℝ) →L[ℝ] E',
      (∀ p, mfderiv I' 𝓘(ℝ, StrongDual ℝ E)
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x (L p) = p.1) ∧
      Injective L ∧
      IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)
        (LinearMap.range L.toLinearMap) := by
  let O : Submodule ℝ E' := (InfinitesimalAction.fundamental I G I' M).orbitTangent x
  have hOdim : finrank ℝ O = finrank ℝ E :=
    InfinitesimalAction.finrank_orbitTangent_of_isotropy_eq_bot _ _ hx
  have hdual : finrank ℝ (StrongDual ℝ E) = finrank ℝ E := by
    rw [(LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).finrank_eq.symm,
      Subspace.dual_finrank_eq]
  have hdim' : finrank ℝ E' = finrank ℝ (StrongDual ℝ E) + finrank ℝ O + 2 * r := by
    rw [hOdim, hdual, hdim]
    ring
  let D : E' →L[ℝ] StrongDual ℝ E := mfderiv I' 𝓘(ℝ, StrongDual ℝ E)
    (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x
  obtain ⟨L₀, hDL, hLinj, hLc⟩ := D.toLinearMap.exists_prod_isCompl_of_surjective (k := 2 * r)
    ((h.toIsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff hσx).2 hx)
    (O := O) (orbitTangent_fundamental_le_ker_mfderiv (Eventually.of_forall fun g ↦ by
      simp only [h.apply_smul_eq])) hdim'
  exact ⟨LinearMap.toContinuousLinearMap L₀, hDL, hLinj, hLc⟩

omit [I.Boundaryless] in
/-- **A transverse family of sections through a locally free point.** At a point `x` where the
action is locally free and `σ` is nondegenerate, on a manifold of dimension `2 (r + dim G)`, there
is a family of sections `s` of the moment map over an open neighbourhood of `(μ x, 0)` in
`𝔤* × ℝ^{2r}`, through `s (μ x, 0) = x`, whose differential there is injective with range a
complement of the orbit tangent space. -/
private theorem exists_contMDiffOn_section_prod_isCompl (h : σ.HamiltonianTorusData μ)
    (hdim : finrank ℝ E' = 2 * (r + finrank ℝ E)) {x : M}
    (hσx : (σ.bilinFormAt x).Nondegenerate)
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    ∃ W : Set (StrongDual ℝ E × (Fin (2 * r) → ℝ)), IsOpen W ∧
      ((LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E), 0) ∈ W ∧
      ∃ s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M,
        s ((LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E), 0) = x ∧
        ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) I' ∞ s W ∧
        (∀ p ∈ W, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1) ∧
        Injective (mfderiv 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) I' s
          ((LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E), 0)) ∧
        IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)
          (LinearMap.range (mfderiv 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) I' s
            ((LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E), 0)).toLinearMap) := by
  obtain ⟨L, hDL, hLinj, hLc⟩ := exists_continuousLinearMap_prod_isCompl h hdim hσx hx
  obtain ⟨W, hW, hpW, s, hsx, hs, hμs, T, hT⟩ := exists_contMDiffOn_section_prod_mfderiv_eq_comp
    (h.toIsMomentMap.contMDiff_toContinuousLinearMap.contMDiffOn (s := univ)) isOpen_univ
    (mem_univ x) (by simp) hDL
  refine ⟨W, hW, hpW, s, hsx, hs, hμs, ?_, ?_⟩
  · rw [hT]
    exact fun a b hab ↦ T.injective (hLinj hab)
  · -- Precomposing with the isomorphism `T` does not change the range.
    have hrange : LinearMap.range (L.comp T.toContinuousLinearMap).toLinearMap =
        LinearMap.range L.toLinearMap := by
      rw [ContinuousLinearMap.toLinearMap_comp]
      exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 T.surjective)
    rw [hT]
    exact hrange ▸ hLc

/-- **Families of sections through a free orbit.** Let a commutative Lie group `G` act properly on
a boundaryless manifold `M` of dimension `2 (r + dim G)`, with Hamiltonian torus data `(σ, μ)`, and
let `x` be a point with trivial stabilizer at which `σ` is nondegenerate. Then inside any
neighbourhood `V` of `(μ x, 0)` in `𝔤* × ℝ^{2r}` there are an open neighbourhood `U` of `(μ x, 0)`
and a smooth family `s` of sections of the moment map over `U`, `μ (s (c, b)) = c`, through
`s (μ x, 0) = x`, landing in free orbits and meeting every orbit at most once, whose saturation
`{g • s p | g ∈ G, p ∈ U}` is open. -/
theorem exists_contMDiffOn_section_prod_injOn_smul [ProperSMul G M]
    (h : σ.HamiltonianTorusData μ)
    (hdim : finrank ℝ E' = 2 * (r + finrank ℝ E)) {x : M}
    (hσx : (σ.bilinFormAt x).Nondegenerate) (hx : MulAction.stabilizer G x = ⊥)
    {V : Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}
    (hV : V ∈ 𝓝 ((LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E), 0)) :
    ∃ U ⊆ V, IsOpen U ∧ ((LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E), 0) ∈ U ∧
      ∃ s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M,
        s ((LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E), 0) = x ∧
        ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) I' ∞ s U ∧
        (∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1) ∧
        (∀ p ∈ U, MulAction.stabilizer G (s p) = ⊥) ∧
        (∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p') ∧
        IsOpen {y | ∃ g : G, ∃ p ∈ U, g • s p = y} := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have hiso := Lie.isotropy_eq_bot_of_stabilizer_eq_bot (I := I) (I' := I') hx
  obtain ⟨W, hW, hpW, s, hsx, hs, hμs, hinj, hc⟩ :=
    exists_contMDiffOn_section_prod_isCompl h hdim hσx hiso
  -- The slice map `(g, p) ↦ g • s p` is a local diffeomorphism at `(1, (μ x, 0))`, hence injective
  -- and a local diffeomorphism on `G × U₀`.
  obtain ⟨U₀, hU₀, hpU₀, hinjU, hlocU⟩ := ((isLocalDiffeomorphAt_smul_slice_iff (G := G) hs hW
    hpW).2 ⟨by rwa [hsx], hinj, by rwa [hsx]⟩).exists_isOpen_smul_slice (by rwa [hsx])
  have hUo : IsOpen (U₀ ∩ W ∩ interior V) := (hU₀.inter hW).inter isOpen_interior
  have hslice {p p' : StrongDual ℝ E × (Fin (2 * r) → ℝ)} (hp : p ∈ U₀ ∩ W ∩ interior V)
      (hp' : p' ∈ U₀ ∩ W ∩ interior V) {g : G} (hg : g • s p = s p') : g = 1 ∧ p = p' := by
    have := hinjU (⟨mem_univ g, hp.1.1⟩ : (g, p) ∈ univ ×ˢ U₀)
      (⟨mem_univ 1, hp'.1.1⟩ : ((1 : G), p') ∈ univ ×ˢ U₀) (by simpa using hg)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  refine ⟨U₀ ∩ W ∩ interior V, fun p hp ↦ interior_subset hp.2, hUo,
    ⟨⟨hpU₀, hpW⟩, mem_interior_iff_mem_nhds.2 hV⟩, s, hsx, hs.mono fun p hp ↦ hp.1.2,
    fun p hp ↦ hμs p hp.1.2, fun p hp ↦ ?_, fun p hp p' hp' g hg ↦ (hslice hp hp' hg).2, ?_⟩
  · exact (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ (hslice hp hp hg).1
  · have himage : {y | ∃ g : G, ∃ p ∈ U₀ ∩ W ∩ interior V, g • s p = y} =
        (fun q : G × (StrongDual ℝ E × (Fin (2 * r) → ℝ)) ↦ q.1 • s q.2) ''
          (univ ×ˢ (U₀ ∩ W ∩ interior V)) := by
      ext y
      simp
    rw [himage]
    exact IsLocalHomeomorphOn.isOpen_image
      (IsLocalDiffeomorphOn.isLocalHomeomorphOn fun q ↦ hlocU ⟨q.val, mem_univ _, q.property.2.1.1⟩)
      (isOpen_univ.prod hUo)

/-- **Countably many families of sections sweep out the free points.** Let a commutative Lie group
`G` act properly on a second-countable boundaryless manifold `M` of dimension `2 (r + dim G)`, with
Hamiltonian torus data `(σ, μ)` and `σ` nondegenerate, and let `C ⊆ 𝔤*` be open. Then there is a
countable set `T ⊆ M` and, for each `y ∈ T`, a smooth family `s y` of sections
of the moment map over an open set `U y ⊆ C × ℝ^{2r}`, landing in free orbits and meeting every
orbit at most once, such that the saturations `{g • s y p | g ∈ G, p ∈ U y}`, `y ∈ T`, are open
and cover exactly the points with trivial stabilizer and moment value in `C`. -/
theorem exists_countable_contMDiffOn_section_prod_iUnion_eq [ProperSMul G M]
    [SecondCountableTopology M] (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsNondegenerate)
    (hdim : finrank ℝ E' = 2 * (r + finrank ℝ E)) {C : Set (StrongDual ℝ E)} (hC : IsOpen C) :
    ∃ T : Set M, T.Countable ∧ ∃ (U : M → Set (StrongDual ℝ E × (Fin (2 * r) → ℝ)))
      (s : M → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M),
      (∀ y ∈ T, IsOpen (U y) ∧ U y ⊆ C ×ˢ univ ∧
        ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) I' ∞ (s y) (U y) ∧
        (∀ p ∈ U y, (LinearMap.toContinuousLinearMap (μ (s y p)) : StrongDual ℝ E) = p.1) ∧
        (∀ p ∈ U y, MulAction.stabilizer G (s y p) = ⊥) ∧
        (∀ p ∈ U y, ∀ p' ∈ U y, ∀ g : G, g • s y p = s y p' → p = p') ∧
        IsOpen {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z}) ∧
      ⋃ y ∈ T, {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z} =
        {z | MulAction.stabilizer G z = ⊥ ∧
          (LinearMap.toContinuousLinearMap (μ z) : StrongDual ℝ E) ∈ C} := by
  set S := {z : M | MulAction.stabilizer G z = ⊥ ∧
    (LinearMap.toContinuousLinearMap (μ z) : StrongDual ℝ E) ∈ C}
  -- A family of sections through every point of `S`, over `C`.
  have hex (y : M) : ∃ U : Set (StrongDual ℝ E × (Fin (2 * r) → ℝ)),
      ∃ s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M, y ∈ S →
        (U ⊆ C ×ˢ univ ∧ IsOpen U ∧
          ((LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E), 0) ∈ U ∧
          s ((LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E), 0) = y ∧
          ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) I' ∞ s U ∧
          (∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1) ∧
          (∀ p ∈ U, MulAction.stabilizer G (s p) = ⊥) ∧
          (∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p') ∧
          IsOpen {z | ∃ g : G, ∃ p ∈ U, g • s p = z}) := by
    by_cases hy : y ∈ S
    · obtain ⟨U, hUV, hU⟩ := h.exists_contMDiffOn_section_prod_injOn_smul hdim
        (hσ.nondegenerate_bilinFormAt y) hy.1 (V := C ×ˢ univ)
        ((hC.prod isOpen_univ).mem_nhds ⟨hy.2, mem_univ _⟩)
      obtain ⟨hUo, hyU, s, hU⟩ := hU
      exact ⟨U, s, fun _ ↦ ⟨hUV, hUo, hyU, hU⟩⟩
    · exact ⟨∅, fun _ ↦ y, fun h ↦ (hy h).elim⟩
  choose U s hUs using hex
  -- The saturations of the sections through the points of `S` cover `S` and lie in it.
  have hsat : ⋃ y : S, {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z} = S := by
    refine subset_antisymm (iUnion_subset fun y ↦ ?_) fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, ?_⟩
    · rintro _ ⟨g, p, hp, rfl⟩
      obtain ⟨hUC, -, -, -, -, hμ, hfree, -⟩ := hUs y y.property
      refine ⟨?_, ?_⟩
      · rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, hfree p hp, Subgroup.map_bot]
      · rw [h.apply_smul_eq, hμ p hp]
        exact (hUC hp).1
    · obtain ⟨-, -, hzU, hsz, -⟩ := hUs z hz
      exact ⟨1, _, hzU, by rw [one_smul, hsz]⟩
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y : S ↦ {z | ∃ g : G, ∃ p ∈ U y, g • s y p = z}) fun y ↦ by
      obtain ⟨-, -, -, -, -, -, -, -, ho⟩ := hUs y y.property
      exact ho
  refine ⟨Subtype.val '' T, hT.image _, U, s, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    obtain ⟨hUC, hUo, -, -, hs, hμ, hfree, hinj, ho⟩ := hUs y y.property
    exact ⟨hUo, hUC, hs, hμ, hfree, hinj, ho⟩
  · rw [biUnion_image, hTU, hsat]

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
