/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPairing.Difference
public import TauCeti.LowDimTopology.Heegaard.MorseSpinC

/-!
# The difference of the `Spinᶜ` structures of two Heegaard generators

Let `f` be a Morse function on a closed oriented Riemannian three-manifold `Y`, and let
`Σ = f⁻¹(c)` be a Heegaard surface of `f`. A Heegaard generator `x`, a set of points of `Σ`, and a
basepoint `z ∈ Σ` give a class of nowhere vanishing vector fields on `Y` and a `Spinᶜ` structure
`𝔰_z(x)`. This file compares them for two pairs `(x, z)` and `(x', z')`.

The two classes of vector fields differ by an element of `H²(Y; ℤ)`. Its Poincaré dual in
`H₁(Y; ℤ)` is carried by every open neighbourhood `N` of the trajectories through the points which
lie in only one of the sets `{z} ∪ x` and `{z'} ∪ x'`
(`TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator.intCohomologyPoincareDualEquiv_vsub_mem_range`),
and so is the dual of the class of `H²(Y; ℤ)` which translates `𝔰_z(x)` to `𝔰_z'(x')`
(`TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator.intCohomologyPoincareDualEquiv_mem_range`).
In particular the two structures agree if `H₁(N; ℤ) → H₁(Y; ℤ)` is zero.

* For `z = z'` only the trajectories through the points of `x` and `x'` which are not common to both
  matter, and neither the trajectory of the basepoint nor the common points do. Ozsváth and Szabó
  show that the dual of `𝔰_z(x') - 𝔰_z(x)` is the class `ε(x, x')` of the closed curves formed by
  these trajectories.
* For `x = x'` only the trajectories through the two basepoints matter. When `z ≠ z'` they form one
  closed curve through the maximum and the minimum of `f`, and Ozsváth and Szabó show that the dual
  is the class of this curve with a suitable orientation. When `z` and `z'` are not separated by the
  attaching circles, the structures agree
  (`TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator.spinCIsoClass_eq_of_isPreconnected`).

The theorems here say near which curves the dual class is carried. They do not compute its
coefficients along the curves.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator.intCohomologyPoincareDualEquiv_vsub_mem_range`:
  the dual of the difference of the classes of vector fields is carried near the trajectories
  through the points which are not common.
* `TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator.intCohomologyPoincareDualEquiv_mem_range`:
  the same for the class translating one `Spinᶜ` structure to the other.
* `TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator.spinCIsoClass_eq_of_homologyMap_eq_zero`: the
  `Spinᶜ` structures agree if these trajectories have a homologically trivial neighbourhood.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6, Definition 2.11 and Lemma 2.19.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Module MonoidalCategory Set TopologicalSpace
open scoped ContDiff Manifold symmDiff

namespace TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The group `H²(M; ℤ)` of singular cohomology classes, in which transition classes of principal
circle bundles take values. -/
local macro "H²(" M:term "; " "ℤ" ")" : term =>
  `((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
    (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of $M) 2))

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfOne

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  {c : ℝ} {x x' : Set M} {z z' : M}
  (oM : HomologicalOrientation M E 3)
  (s : VectorBundleOrientation E (TangentSpace 𝓘(ℝ, E) : M → Type) (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3))

/-- **The classes of two Heegaard generators differ near the trajectories that are not common.** Let
`x` and `x'` be Heegaard generators and `z` and `z'` basepoints on a Heegaard level of a Morse
function on a closed oriented Riemannian three-manifold `M`. Let the open set `N` contain the
closures of the trajectories through the points which lie in only one of `{z} ∪ x` and `{z'} ∪ x'`.
Then the Poincaré dual of the difference of the classes of vector fields of `(x', z')` and `(x, z)`
lies in the image of `H₁(N; ℤ) → H₁(M; ℤ)`. -/
theorem intCohomologyPoincareDualEquiv_vsub_mem_range (hx : hX.IsHeegaardGenerator c x)
    (hz : hX.IsHeegaardBasepoint c z) (hx' : hX.IsHeegaardGenerator c x')
    (hz' : hX.IsHeegaardBasepoint c z') (hc : IsHeegaardLevel 𝓘(ℝ, E) f c)
    (hf : IsMorse 𝓘(ℝ, E) f) (hd : finrank ℝ E = 3) (N : Opens M)
    (hN : ∀ y ∈ insert z x ∆ insert z' x', closure (hX.flow.orbit y) ⊆ N) :
    haveI := 𝓘(ℝ, E).secondCountableTopology
    haveI := ChartedSpace.secondCountable_of_sigmaCompact E M
    haveI : Nonempty (VectorFieldClass E (TangentSpace 𝓘(ℝ, E) : M → Type)) :=
      ⟨hx.vectorFieldClass hz hc hf hd⟩
    letI := VectorFieldClass.addTorsor 𝓘(ℝ, E) (V := (TangentSpace 𝓘(ℝ, E) : M → Type)) s o hd hd
    oM.intCohomologyPoincareDualEquiv hd (p := 2) (q := 1) rfl
        (hx'.vectorFieldClass hz' hc hf hd -ᵥ hx.vectorFieldClass hz hc hf hd) ∈
      Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of N ⟶ TopCat.of M)).hom := by
  rw [vectorFieldClass_def, vectorFieldClass_def]
  exact (hx.isCriticalPairing hz hc hd).intCohomologyPoincareDualEquiv_vsub_mem_range oM s o
    (hx'.isCriticalPairing hz' hc hd) hf hd N
    (fun y hy ↦ hN y (.inl ⟨y.property, fun hy' ↦ hy ⟨y, hy'⟩ (hX.flow.mem_orbit_self _)⟩))
    fun y hy ↦ hN y (.inr ⟨y.property, fun hy' ↦ hy ⟨y, hy'⟩ (hX.flow.mem_orbit_self _)⟩)

/-- **The `Spinᶜ` structures of two Heegaard generators differ near the trajectories that are not
common.** Let the open set `N` contain the closures of the trajectories through the points which lie
in only one of `{z} ∪ x` and `{z'} ∪ x'`. If `a ∈ H²(M; ℤ)` translates `𝔰_z(x)` to `𝔰_z'(x')`, then
the Poincaré dual of `a` lies in the image of `H₁(N; ℤ) → H₁(M; ℤ)`. There is exactly one such `a`,
by `TauCeti.VectorFieldClass.existsUnique_vadd_eq`. -/
theorem intCohomologyPoincareDualEquiv_mem_range (hx : hX.IsHeegaardGenerator c x)
    (hz : hX.IsHeegaardBasepoint c z) (hx' : hX.IsHeegaardGenerator c x')
    (hz' : hX.IsHeegaardBasepoint c z') (hc : IsHeegaardLevel 𝓘(ℝ, E) f c)
    (hf : IsMorse 𝓘(ℝ, E) f) (hd : finrank ℝ E = 3) (N : Opens M)
    (hN : ∀ y ∈ insert z x ∆ insert z' x', closure (hX.flow.orbit y) ⊆ N) {a : H²(M; ℤ)}
    (ha : haveI := 𝓘(ℝ, E).secondCountableTopology
      haveI := ChartedSpace.secondCountable_of_sigmaCompact E M
      letI := SpinCStructure.isoClassAddAction 𝓘(ℝ, E) (F := E)
        (V := (TangentSpace 𝓘(ℝ, E) : M → Type)) (n := 3)
      a +ᵥ hx.spinCIsoClass s o hz hc hf hd = hx'.spinCIsoClass s o hz' hc hf hd) :
    oM.intCohomologyPoincareDualEquiv hd (p := 2) (q := 1) rfl a ∈
      Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of N ⟶ TopCat.of M)).hom := by
  have := 𝓘(ℝ, E).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact E M
  have : Nonempty (VectorFieldClass E (TangentSpace 𝓘(ℝ, E) : M → Type)) :=
    ⟨hx.vectorFieldClass hz hc hf hd⟩
  rw [spinCIsoClass_def, spinCIsoClass_def] at ha
  exact (VectorFieldClass.vsub_eq_iff 𝓘(ℝ, E) (V := (TangentSpace 𝓘(ℝ, E) : M → Type)) s o hd hd a
    (hx.vectorFieldClass hz hc hf hd) (hx'.vectorFieldClass hz' hc hf hd)).2 ha ▸
    hx.intCohomologyPoincareDualEquiv_vsub_mem_range oM s o hz hx' hz' hc hf hd N hN

include oM in
/-- **Generators joined by homologically trivial curves have the same `Spinᶜ` structure.** Let the
open set `N` contain the closures of the trajectories through the points which lie in only one of
`{z} ∪ x` and `{z'} ∪ x'`. If the inclusion of `N` is zero on `H₁(-; ℤ)`, then
`𝔰_z(x) = 𝔰_z'(x')`. -/
theorem spinCIsoClass_eq_of_homologyMap_eq_zero (hx : hX.IsHeegaardGenerator c x)
    (hz : hX.IsHeegaardBasepoint c z) (hx' : hX.IsHeegaardGenerator c x')
    (hz' : hX.IsHeegaardBasepoint c z') (hc : IsHeegaardLevel 𝓘(ℝ, E) f c)
    (hf : IsMorse 𝓘(ℝ, E) f) (hd : finrank ℝ E = 3) (N : Opens M)
    (hN : ∀ y ∈ insert z x ∆ insert z' x', closure (hX.flow.orbit y) ⊆ N)
    (hN₀ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).map
      (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of N ⟶ TopCat.of M) = 0) :
    hx.spinCIsoClass s o hz hc hf hd = hx'.spinCIsoClass s o hz' hc hf hd := by
  refine (hx.spinCIsoClass_eq_iff s o hz hx' hz' hc hf hd).2 ?_
  rw [vectorFieldClass_def, vectorFieldClass_def]
  obtain ⟨V, W, hV, hV₀, hW, hW₀, K, hK, hKN, hVW, hyV, hyW⟩ :=
    (hx.isCriticalPairing hz hc hd).exists_vectorFieldClass_eq_mk_eqOn_compl
      (hx'.isCriticalPairing hz' hc hd) hf hd N.isOpen
      (fun y hy ↦ hN y (.inl ⟨y.property, fun hy' ↦ hy ⟨y, hy'⟩ (hX.flow.mem_orbit_self _)⟩))
      fun y hy ↦ hN y (.inr ⟨y.property, fun hy' ↦ hy ⟨y, hy'⟩ (hX.flow.mem_orbit_self _)⟩)
  rw [hyV, hyW]
  exact VectorFieldClass.mk_eq_mk_of_nonvanishingHomotopicOn_compl s 𝓘(ℝ, E) hd hd oM hK
    ((NonvanishingHomotopicOn.refl hV.continuousOn fun x _ ↦ hV₀ x).congr (fun _ _ ↦ rfl) hVW) N
    hKN hN₀

end TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator
