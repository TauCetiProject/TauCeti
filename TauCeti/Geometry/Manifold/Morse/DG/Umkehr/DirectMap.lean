/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.SMul
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectMap.Augmentation
public import TauCeti.Geometry.Manifold.Morse.DG.Fibration
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr

/-!
# The direct map after the Umkehr map

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds of the same dimension
`n`, carrying Morse functions `f₀` and `f₁` with Morse–Smale adapted pseudo-gradients `X₀` and `X₁`,
twisting chain systems `S₀` and `S₁`, and evaluations `θ₀ : M → Y₀` and `θ : M' → Y` compared along
a based map `g : (Y₀, x₀) → (Y, y₀)` by a homotopy `H` from `g ∘ θ₀` to `θ ∘ φ`. A continuation
chain system along `φ` for `(X₀, X₁)` gives the DG Morse Umkehr map
`φ_! : C(-f₁; 𝓕) → C(-f₀; g^* 𝓕)` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`), and
a continuation chain system along `φ` for `(-X₀, -X₁)` gives the DG Morse direct map
`φ_* : C(-f₀; g^* 𝓕) → C(-f₁; 𝓕)` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`). The
composite `φ_* ∘ φ_!` is an endomorphism of the DG Morse complex of `-f₁`, the Umkehr map having
degree `n' - n = 0`. Barraud, Damian, Humilière and Oancea prove that it is multiplication by the
degree of `φ` in DG Morse homology (Proposition 10.6.1). This file proves the chain-level part of
that statement, over any coefficient ring.

* **The composite is a single continuation map.** On the underlying families, the Umkehr map acts
  through the right action of the entries of the cochain continuation cocycle
  (`TauCeti.IsAdaptedPseudoGradient.morseDirectCochainCocycle`), and the duality signs cancel
  since the two dimensions agree. Read on the critical points of `-f₁` and `-f₀`, which are those
  of `f₁` and `f₀`, these entries form a continuation cocycle between the Barraud–Cornea cocycles
  of the backward chain systems (`TauCeti.IsAdaptedPseudoGradient.morseUmkehrCocycle`). Its
  composite with the continuation cocycle of the direct map
  (`TauCeti.IsAdaptedPseudoGradient.morseDirectUmkehrCocycle`) is a continuation cocycle from the
  Barraud–Cornea cocycle of `-f₁` to itself, and `φ_* ∘ φ_!` is its continuation map
  (`dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_continuationHom`).
* **It is multiplication by a scalar when the augmentations are.** Let the DG Morse complex of
  `-f₁` with coefficients in the loop chains be a Brown model, through a cell chain system `Γ` on
  the Latour cells of `-X₁`, and suppose that at every minimum `z` of `-f₁` the composite cocycle
  multiplies the augmentation of the chain of the Latour cell of `z` by `r`:
  `∑_w ε(λ z w) ε(Γ(w)) = r ε(Γ(z))`. Then `φ_* ∘ φ_!` is chain homotopic to multiplication by `r`
  for every DG local system `𝓕`
  (`nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq`),
  hence equal to it in DG Morse homology
  (`homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_id_of_augment_eq`).
  This is the rigidity of continuation cocycles out of Brown models
  (`TauCeti.BrownModel.exists_rowFiniteParametrizedCocycle_smul_refl_of_augmentation_eq`).

The entry of the composite cocycle from `z` to `w` is `∑_x νᵀ z x μ x w`, where `νᵀ` is the
cochain continuation cocycle along `φ` for `(X₀, X₁)` and `μ` the continuation cocycle of the direct
map along `φ` for `(-X₀, -X₁)` (`morseDirectUmkehrCocycle_ν`). At a minimum `z` of `-f₁`, a maximum
of `f₁`, only maxima `x` of `f₀` contribute to the augmentation for degree reasons; the inner sums
over `w` are the degree-zero condition of the direct map, and the entries `νᵀ z x` count the
configurations from the maxima of `f₀` to `z` along `φ`, as in the count of preimages of a regular
value in `TauCeti.Geometry.Manifold.Morse.DG.TopColumn.Degree`. The theorems of this file take the
multiplication of the augmentations by `r` as a hypothesis.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseUmkehrCocycle`: the cochain continuation cocycle along `φ`, read as a continuation cocycle
  between the Barraud–Cornea cocycles of `-f₁` and `-f₀`.
* `morseDirectUmkehrCocycle`: its composite with the continuation cocycle of the direct map along
  `φ` for `(-X₀, -X₁)`, a continuation cocycle from the Barraud–Cornea cocycle of `-f₁` to itself.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_continuationHom`: the Umkehr map
  followed by the direct map is the continuation map of `morseDirectUmkehrCocycle`.
* `nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq`
  and `homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_id_of_augment_eq`:
  when that cocycle multiplies the augmentations at the minima by `r`, the composite is homotopic to
  multiplication by `r`, and is multiplication by `r` in DG Morse homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 9 and 10
  (Proposition 10.6.1).
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

open Set CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

section Umkehr

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

section Cocycle

variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (Tm' : (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀).MarkedHomotopy
    ((hX₀.neg hf₀).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀)))
  (T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) (-f₀)) (z : criticalPoints 𝓘(ℝ, E') (-f₁)) ↦
      (hX₀.neg hf₀).morseContinuationSpaceSourceComp φ (hX₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y z : criticalPoints 𝓘(ℝ, E') (-f₁)) ↦
      (hX₀.neg hf₀).morseContinuationSpaceTargetComp φ (hX₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) x y z)
    (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))

/-- **The cochain continuation cocycle along `φ`, read on the critical points of `-f₁` and `-f₀`.**
For manifolds of the same dimension, the entries `νᵀ z x` of the cochain continuation cocycle
along `φ` (`morseDirectCochainCocycle`), between critical points of `f₁` and `f₀`, form a
continuation cocycle from the Barraud–Cornea cocycle of the backward chain system of `S₁` for `θ`
to that of `S₀` for `g ∘ θ₀`, when the critical points of `-f₁` and `-f₀` are read as those of
`f₁` and `f₀`. The Umkehr map acts through these entries
(`twistedCochainComplexXEquiv_dgMorseComplexUmkehrHom_f_apply`). -/
noncomputable def morseUmkehrCocycle (hn : Module.finrank ℝ E = Module.finrank ℝ E') :
    ContinuationCocycle
      ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))
      ((hX₀.neg hf₀).barraudCorneaCocycle hf₀.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (θ := g.comp θ₀)
        (comp_apply_criticalPoints_eq
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀)) g hg)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)) :=
  (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
    T).reindex (Set.equivOfEq criticalPoints_neg) (Set.equivOfEq criticalPoints_neg)
    (Module.finrank ℝ E')
    (fun x ↦ hf₁.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank x)
    (fun x ↦ hn ▸ hf₀.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank x)
    (fun x x' ↦ hX₁.barraudCorneaCocycle_negMorseTwistingChainSystem_m hf₁ hdense₁ hθ hc₁ S₁ x x')
    (fun x x' ↦ by
      rw [map_loopChainMap_barraudCorneaCochainCocycle]
      exact hX₀.barraudCorneaCocycle_negMorseTwistingChainSystem_m hf₀ hdense₀
        (comp_apply_criticalPoints_eq hθ₀ g hg) hc₀ S₀ x x')

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] in
/-- The entries of `morseUmkehrCocycle` are those of the cochain continuation cocycle along `φ`,
between the same critical points. -/
@[simp]
theorem morseUmkehrCocycle_ν (hn : Module.finrank ℝ E = Module.finrank ℝ E')
    (z : criticalPoints 𝓘(ℝ, E') (-f₁)) (x : criticalPoints 𝓘(ℝ, E) (-f₀)) :
    (hX₀.morseUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        hn).ν z x =
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T).ν (Set.equivOfEq criticalPoints_neg z) (Set.equivOfEq criticalPoints_neg x) := by
  rw [morseUmkehrCocycle, ContinuationCocycle.reindex_ν]

/-- **The continuation cocycle of the Umkehr map followed by the direct map**: the composite of
`morseUmkehrCocycle` with the continuation cocycle of the direct map along `φ` for `(-X₀, -X₁)`
(`morseDirectCocycle`), a continuation cocycle from the Barraud–Cornea cocycle of the backward chain
system of `S₁` for `θ` to itself. -/
noncomputable def morseDirectUmkehrCocycle (hn : Module.finrank ℝ E = Module.finrank ℝ E') :
    ContinuationCocycle
      ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))
      ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)) :=
  (hX₀.morseUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
    hn).comp (loopChain_isDGAlgebra Y y₀ R)
    ((hX₀.neg hf₀).morseDirectCocycle φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg hf₁.neg
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀) (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
      (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
      (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
      (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T')

/-- The entries of `morseDirectUmkehrCocycle` are the matrix products of the entries of the cochain
continuation cocycle along `φ` with those of the continuation cocycle of the direct map along `φ`
for `(-X₀, -X₁)`. -/
@[simp]
theorem morseDirectUmkehrCocycle_ν (hn : Module.finrank ℝ E = Module.finrank ℝ E')
    (z w : criticalPoints 𝓘(ℝ, E') (-f₁)) :
    (hX₀.morseDirectUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T Tm' T' hn).ν z w =
      ∑ x, (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
          hg H Tm T).ν (Set.equivOfEq criticalPoints_neg z) (Set.equivOfEq criticalPoints_neg x) *
        ((hX₀.neg hf₀).morseDirectCocycle φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg
          hf₁.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T').ν x w := by
  simp only [morseDirectUmkehrCocycle, ContinuationCocycle.comp_ν, Matrix.mul_apply,
    Matrix.of_apply, morseUmkehrCocycle_ν]

/-- **The Umkehr map followed by the direct map is a single continuation map.** For manifolds of the
same dimension, the Umkehr map `φ_!` along `φ`, followed by the direct map `φ_*` along `φ` for the
Morse data `-f₀` and `-f₁` (both read through the identification of the shift by `n' - n = 0` with
the identity), is the continuation map of `morseDirectUmkehrCocycle`, for every DG local system
`𝓕`. -/
theorem dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_continuationHom
    (hn : Module.finrank ℝ E = Module.finrank ℝ E') (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        𝓕 ≫
      ((hX₀.neg hf₀).dgMorseComplexDirectHom φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg
        hf₁.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T'
        𝓕)⟦(Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E⟧' ≫
      (CochainComplex.shiftFunctorZero' (ModuleCat R)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (by rw [hn, sub_self])).hom.app _ =
    (hX₀.morseDirectUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T Tm' T' hn).continuationHom 𝓕.isDGRightModule := by
  -- The hypotheses of the direct map for `-f₀` and `-f₁` are those for `f₀` and `f₁` read through
  -- `Set.equivOfEq`, so `rw` only finds the direct map once they are given explicitly.
  have hD := (hX₀.neg hf₀).dgMorseComplexDirectHom_eq_comp_continuationHom φ (hX₁.neg hf₁)
    (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg hf₁.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
    (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
      (Set.equivOfEq criticalPoints_neg x) y :
      Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
    (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
      (Set.equivOfEq criticalPoints_neg x) y :
      Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
    (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
    (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
    (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T' 𝓕
  rw [hD]
  have hk : ∀ k : ℤ, k + ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) = k := fun k ↦ by
    rw [hn, sub_self, add_zero]
  -- The duality signs `(-1)^(n' k) (-1)^(n (k + n' - n))` cancel when the dimensions agree.
  have hs : ∀ a b k : ℤ, a = b → (b * k).negOnePow * (a * (k + (b - a))).negOnePow = 1 := by
    rintro a b k rfl
    rw [sub_self, add_zero, ← Int.negOnePow_add]
    exact Int.negOnePow_even _ ⟨_, rfl⟩
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
  refine (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k).injective (Subtype.ext ?_)
  refine (twistedCochainComplexXEquiv_XIsoOfEq_hom_apply _ _ _ (hk k) _).trans ?_
  refine (ContinuationCocycle.continuationHom_f_apply _ 𝓕.isDGRightModule _ _).trans ?_
  refine (congrArg (continuationMap R 𝓕 _)
    ((hX₀.neg hf₀).twistedCochainComplexXEquiv_dgMorseComplexPullbackIso_hom_f _ _ _ g hg _ _ 𝓕
      _ _)).trans ?_
  refine (congrArg (fun F ↦ continuationMap (A := loopChainAlgebra Y y₀ R) R 𝓕 _ fun x ↦
    DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕 (F x))
    (hX₀.twistedCochainComplexXEquiv_dgMorseComplexUmkehrHom_f_apply φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 k a)).trans ?_
  refine Eq.trans ?_ (ContinuationCocycle.continuationHom_f_apply _ 𝓕.isDGRightModule _ _).symm
  funext w
  rw [hs _ _ k (by rw [hn]), one_smul]
  simp only [continuationMap_apply, LinearEquiv.apply_symm_apply, morseDirectUmkehrCocycle_ν,
    Finset.op_sum, Finset.sum_smul, MulOpposite.op_mul, mul_smul, Finset.smul_sum]
  -- The sum over the critical points of `f₁` is the sum over those of `-f₁`, the same points.
  refine Finset.sum_comm.trans
    (Fintype.sum_equiv (Set.equivOfEq criticalPoints_neg) _ _ fun z ↦ ?_).symm
  simp only [Equiv.symm_apply_apply]

end Cocycle

/-! ### The composite is multiplication by a scalar -/

section Scalar

-- The rigidity of continuation cocycles out of Brown models takes the base `Y`, the coefficients
-- `R` and the generators, the critical points of `-f₁` in `M'`, in one universe.
variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type u} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (Tm' : (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀).MarkedHomotopy
    ((hX₀.neg hf₀).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀)))
  (T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) (-f₀)) (z : criticalPoints 𝓘(ℝ, E') (-f₁)) ↦
      (hX₀.neg hf₀).morseContinuationSpaceSourceComp φ (hX₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y z : criticalPoints 𝓘(ℝ, E') (-f₁)) ↦
      (hX₀.neg hf₀).morseContinuationSpaceTargetComp φ (hX₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) x y z)
    (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))

variable (K : Type*) (Γ : CellChainSystem ((hX₁.neg hf₁).morseLatourCellComp
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁)) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ.evaluatedChain ((hX₁.neg hf₁).morseCellEvaluation (h₁.neg hf₁) hf₁.neg
              (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
              (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
            (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
            (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ.evaluatedChain ((hX₁.neg hf₁).morseCellEvaluation (h₁.neg hf₁) hf₁.neg
                (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
                (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                  (Set.equivOfEq criticalPoints_neg x) y :
                  Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
                (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)

include K hε in
/-- **The Umkehr map followed by the direct map is homotopic to multiplication by a scalar.** For
manifolds of the same dimension, let the DG Morse complex of `-f₁` with coefficients in the loop
chains be a Brown model, through a cell chain system `Γ` on the Latour cells of `-X₁`, and suppose
that at every critical point `z` of index `0` of `-f₁` the continuation cocycle
`morseDirectUmkehrCocycle` multiplies the augmentation of the chain of the Latour cell of `z` by
`r`: `∑_w ε(λ z w) ε(Γ(w)) = r ε(Γ(z))`. Then, for every DG local system `𝓕`, the Umkehr map `φ_!`
followed by the direct map `φ_*` for `-f₀` and `-f₁` is chain homotopic to multiplication by
`r`. -/
theorem nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq
    (hn : Module.finrank ℝ E = Module.finrank ℝ E') (r : R)
    (hnorm : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁), manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = 0 →
      ∑ w, loopChainAugmentation Y y₀ R
          ((hX₀.morseDirectUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
            H Tm T Tm' T' hn).ν z w) * NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
        r * NormalizedCubicalChain.augment _ R (Γ.chain z 0))
    (𝓕 : DGLocalSystem Y y₀ R) :
    Nonempty (Homotopy
      (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
          T 𝓕 ≫
        ((hX₀.neg hf₀).dgMorseComplexDirectHom φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg
          hf₁.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T'
          𝓕)⟦(Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E⟧' ≫
        (CochainComplex.shiftFunctorZero' (ModuleCat R)
          ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (by rw [hn, sub_self])).hom.app _)
      (r • 𝟙 _)) := by
  classical
  -- The rigidity of continuation cocycles out of the Brown model of `-f₁`, whose cocycle is the
  -- row-finite Barraud–Cornea cocycle of the backward chain system. Naming `Γ` and `hε` fixes the
  -- hypotheses read through `Set.equivOfEq`, which `rw` would not match.
  have h𝓜 := ((hX₁.neg hf₁).morseBrownModel (h₁.neg hf₁) hf₁.neg
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
    (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
      (Set.equivOfEq criticalPoints_neg x) y :
      Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
    (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) K Γ
    hε).exists_rowFiniteParametrizedCocycle_smul_refl_of_augmentation_eq
  rw [morseBrownModel_cocycle (Γ := Γ) (hε := hε)] at h𝓜
  obtain ⟨ν', hν', ⟨η⟩⟩ := h𝓜
    ((hX₀.morseDirectUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T Tm' T' hn).toRowFiniteOfMap (by rw [loopChainMap_id, TwistingCocycle.map_id])) r
    fun z hz ↦ by
      -- The augmentation of the image of `z` is the sum of the augmentations of the entries of the
      -- cocycle times those of the evaluated Latour cells, which are those of the chains of `Γ`.
      -- The hypotheses on the critical points of `-f₁` are those on the critical points of `f₁`
      -- only up to unfolding `Set.equivOfEq`, so the goal is not type-correct at the transparency
      -- of `rw`, and the comparison of the Brown model is rewritten with `erw`.
      erw [morseBrownModel_comparison]
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum,
        CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain]
      simp_rw [ContinuationCocycle.toRowFiniteOfMap_ν, ContinuationCocycle.toRowFinite_ν,
        cubicalChainModuleAugmentation_smul, ← loopChainAugmentation_def,
        CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain]
      exact hnorm z (by exact_mod_cast hz)
  have η' := ParametrizedCocycle.ofRowFinite η
    (ν₀ := hX₀.morseDirectUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
      H Tm T Tm' T' hn)
    (ν₁ := r • ContinuationCocycle.refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero _)
    (fun x y ↦ by simp)
    (fun x y ↦ by simp) (fun x y ↦ by simp) fun x y ↦ by
      -- The scalar is pulled out first: `ContinuationCocycle.refl_ν` reads the entries as a
      -- `Matrix`, on which `Pi.smul_apply` no longer applies.
      simp only [ContinuationCocycle.smul_ν, Pi.smul_apply]
      simp [hν', Matrix.one_apply, Finsupp.single_apply, eq_comm, -Finsupp.smul_single, -smul_ite]
  rw [dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_continuationHom hX₀ φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T Tm' T' hn 𝓕]
  exact ⟨((η'.homotopy 𝓕.isDGRightModule).symm.trans
    (Homotopy.ofEq ((ContinuationCocycle.continuationHom_smul _ _ _).trans
      (congrArg (r • ·) (ContinuationCocycle.continuationHom_refl _)))))⟩

include K hε in
/-- **The Umkehr map followed by the direct map is multiplication by a scalar in DG Morse
homology**, under the hypotheses of
`nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq`: in
every degree, `φ_*` after `φ_!` is multiplication by `r`. -/
theorem homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_id_of_augment_eq
    (hn : Module.finrank ℝ E = Module.finrank ℝ E') (r : R)
    (hnorm : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁), manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = 0 →
      ∑ w, loopChainAugmentation Y y₀ R
          ((hX₀.morseDirectUmkehrCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
            H Tm T Tm' T' hn).ν z w) * NormalizedCubicalChain.augment _ R (Γ.chain w 0) =
        r * NormalizedCubicalChain.augment _ R (Γ.chain z 0))
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    HomologicalComplex.homologyMap
      (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
          T 𝓕 ≫
        ((hX₀.neg hf₀).dgMorseComplexDirectHom φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg
          hf₁.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T'
          𝓕)⟦(Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E⟧' ≫
        (CochainComplex.shiftFunctorZero' (ModuleCat R)
          ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (by rw [hn, sub_self])).hom.app _) k =
      r • 𝟙 _ := by
  obtain ⟨h⟩ :=
    nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id_of_augment_eq
      hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T Tm' T' K Γ hε hn r
      hnorm 𝓕
  rw [h.homologyMap_eq, HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id]

end Scalar

end Umkehr

end IsAdaptedPseudoGradient

end TauCeti
