/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.Map
public import TauCeti.Algebra.Homology.DG.Twisted.Reindex
public import TauCeti.AlgebraicTopology.DGLocalSystem.Basic
public import TauCeti.Geometry.Manifold.Morse.DG.Opposite

/-!
# The twisted complex of `-f` is the transposed twisted complex of `f`

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f`, `S` a twisting chain system on the trajectory spaces of `X`, graded by `ind`, and
`m = BC(S)` its Barraud–Cornea cocycle over the chain algebra `A = C_*(Ω_{y₀} Y; R)`. Reading `S`
backwards gives the twisting chain system `negTwistingChainSystem S` on the trajectory spaces of
`-X`, graded by `-ind` (`TauCeti.IsAdaptedPseudoGradient.negTwistingChainSystem`).

This file identifies the twisted complex of `-f` built from this chain system with the cochain
side of the twisted complex of `f`. Let `𝓕` be a DG local system, a DG right module over `A`.

* **The cocycle.** The Barraud–Cornea cocycle of `negTwistingChainSystem S` is the transpose `mᵀ`
  (`TauCeti.TwistingCocycle.transpose`), a twisting cocycle over the graded opposite `Aᵒᵖ`, carried
  to `A` by the reversal of loops `rev : Aᵒᵖ → A` (`TauCeti.loopChainOpReversal`) and relabelled
  from the critical points of `f` to those of `-f`, which are the same points
  (`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_negTwistingChainSystem`). This repackages
  the entrywise statement `barraudCorneaCocycle_negTwistingChainSystem_m` as an equality of twisting
  cocycles.
* **The complexes.** Hence the twisted complex `𝓕 ⊗ ⟨Crit(-f), -ind⟩` of that cocycle is isomorphic
  to the twisted complex of `mᵀ` with coefficients in the restriction `rev^* 𝓕` of `𝓕` along the
  reversal of loops, a DG right module over `Aᵒᵖ`, that is a DG left module over `A`
  (`TauCeti.IsAdaptedPseudoGradient.negTwistingChainSystemTwistedComplexIso`). The isomorphism is
  the identity on coefficients, read on the critical points of `f`
  (`twistedCochainComplexXEquiv_negTwistingChainSystemTwistedComplexIso_hom_f`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`).
* **Naturality.** The isomorphism is natural in the DG local system: a morphism `φ : 𝓕 ⟶ 𝓖`,
  applied coefficientwise, corresponds to its restriction along the reversal of loops
  (`TauCeti.IsAdaptedPseudoGradient.negTwistingChainSystemTwistedComplexIso_hom_naturality`).

The twisted complex of the transpose with coefficients in a left module is the complex of cochains
on `m` with values in that module
(`TauCeti.TwistingCocycle.twistedDifferential_transpose_single_apply`, and
`TauCeti.TwistingCocycle.dgRightModuleHomComplexIso` for its Hom-complex form): its differential
runs against the trajectories of `f`, raising the Morse index. So this is the chain-level
comparison between the DG Morse chains of `-f` with coefficients in `𝓕` and the DG Morse cochains
of `f` with coefficients in `𝓕` read through the reversal of loops, on which Poincaré duality for
DG Morse homology and the Umkehr maps built from it rest (Barraud, Damian, Humilière and Oancea,
Chapter 9). The grading here is `-ind`; the DG Morse complex of `-f` is graded by the Morse index
`dim M - ind` of `-f`, which shifts the complex by `dim M` and is not treated here.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_negTwistingChainSystem`: the Barraud–Cornea
  cocycle of `negTwistingChainSystem S` is the relabelled image of the transposed Barraud–Cornea
  cocycle of `S` under the reversal of loops.
* `TauCeti.IsAdaptedPseudoGradient.negTwistingChainSystemTwistedComplexIso`: its twisted complex
  with coefficients in `𝓕` is the transposed twisted complex of `S` with coefficients in `rev^* 𝓕`.
* `TauCeti.IsAdaptedPseudoGradient.negTwistingChainSystemTwistedComplexIso_hom_naturality`: the
  isomorphism is natural in `𝓕`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 9.
-/

public section

open Set CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f))] {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- **The Barraud–Cornea cocycle of `-f` is the transposed cocycle of `f`**, as twisting cocycles:
the Barraud–Cornea cocycle of the twisting chain system `negTwistingChainSystem S` of `-X` is the
transpose of the Barraud–Cornea cocycle of `S`, carried from the graded opposite of
`C_*(Ω_{y₀} Y)` to `C_*(Ω_{y₀} Y)` by the reversal of loops and relabelled from the critical points
of `f` to those of `-f`. -/
theorem barraudCorneaCocycle_negTwistingChainSystem :
    (hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negTwistingChainSystem hf hc S) =
      ((TwistingCocycle.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)
          (hX.barraudCorneaCocycle hf hdense hθ hc S)).map (loopChainOpReversal Y y₀ R)).reindex
        (Set.equivOfEq criticalPoints_neg) fun _ ↦ rfl :=
  TwistingCocycle.ext fun x y ↦ by
    rw [TwistingCocycle.reindex_m, TwistingCocycle.map_m]
    exact hX.barraudCorneaCocycle_negTwistingChainSystem_m hf hdense hθ hc S x y

/-- **The twisted complex of `-f` is the transposed twisted complex of `f`.** For a DG local system
`𝓕`, the twisted complex of the Barraud–Cornea cocycle of `negTwistingChainSystem S`, on the
critical points of `-f` graded by `-ind`, is isomorphic to the twisted complex of the transposed
Barraud–Cornea cocycle of `S` with coefficients in the restriction of `𝓕` along the reversal of
loops `C_*(Ω_{y₀} Y)ᵒᵖ → C_*(Ω_{y₀} Y)`. -/
noncomputable def negTwistingChainSystemTwistedComplexIso (𝓕 : DGLocalSystem Y y₀ R) :
    ((hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negTwistingChainSystem hf hc S)).twistedCochainComplex 𝓕.differential
        𝓕.isDGRightModule ≅
      (TwistingCocycle.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S)).twistedCochainComplex
        (IsDGRightModule.restrictScalarsDifferential (dM := 𝓕.differential)
          (loopChainOpReversal Y y₀ R))
        (𝓕.isDGRightModule.restrictScalars (loopChainOpReversal Y y₀ R)) :=
  eqToIso (congrArg (TwistingCocycle.twistedCochainComplex · 𝓕.differential 𝓕.isDGRightModule)
      (hX.barraudCorneaCocycle_negTwistingChainSystem hf hdense hθ hc S)) ≪≫
    (TwistingCocycle.twistedCochainComplexReindexIso _ _ (fun _ ↦ rfl) _).symm ≪≫
    (TwistingCocycle.twistedCochainComplexRestrictScalarsIso _ _ _).symm

/-- The isomorphism `negTwistingChainSystemTwistedComplexIso` is the identity on coefficients: a
family `g` on the critical points of `-f` is sent to the family on the critical points of `f` with
the same coefficients, read in the restriction of `𝓕` along the reversal of loops. -/
theorem twistedCochainComplexXEquiv_negTwistingChainSystemTwistedComplexIso_hom_f
    (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ)
    (g : (((hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negTwistingChainSystem hf hc S)).twistedCochainComplex 𝓕.differential
        𝓕.isDGRightModule).X n) :
    restrictScalarsPiEquiv (loopChainOpReversal Y y₀ R)
        (twistedCochainComplexXEquiv _ _ _ n
          (((hX.negTwistingChainSystemTwistedComplexIso hf hdense hθ hc S 𝓕).hom.f n).hom g)) =
      (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule n g :
          criticalPoints 𝓘(ℝ, E) (-f) → 𝓕) ∘
        (Set.equivOfEq criticalPoints_neg).symm := by
  simp only [negTwistingChainSystemTwistedComplexIso, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [← TwistingCocycle.twistedCochainComplexXEquiv_restrictScalarsXEquiv
      (hM := 𝓕.isDGRightModule),
    ← TwistingCocycle.twistedCochainComplexRestrictScalarsIso_hom_f_apply,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_inv_f,
    eqToIso.hom]
  exact congrArg (· ∘ _) (TwistingCocycle.twistedCochainComplexXEquiv_eqToHom_f 𝓕.differential
    (hX.barraudCorneaCocycle_negTwistingChainSystem hf hdense hθ hc S) 𝓕.isDGRightModule n g)

/-- **Naturality in the coefficients.** For a morphism `φ : 𝓕 ⟶ 𝓖` of DG local systems, applied
coefficientwise to the twisted complexes, the isomorphism `negTwistingChainSystemTwistedComplexIso`
commutes with `φ` on the side of `-f` and with its restriction along the reversal of loops on the
transposed side. -/
theorem negTwistingChainSystemTwistedComplexIso_hom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (φ : 𝓕 ⟶ 𝓖) :
    TwistingCocycle.twistedCochainComplexMap 𝓕.isDGRightModule 𝓖.isDGRightModule _ φ ≫
        (hX.negTwistingChainSystemTwistedComplexIso hf hdense hθ hc S 𝓖).hom =
      (hX.negTwistingChainSystemTwistedComplexIso hf hdense hθ hc S 𝓕).hom ≫
        TwistingCocycle.twistedCochainComplexMap
          (𝓕.isDGRightModule.restrictScalars (loopChainOpReversal Y y₀ R))
          (𝓖.isDGRightModule.restrictScalars (loopChainOpReversal Y y₀ R)) _
          (DGRightModuleHom.restrictScalars (loopChainOpReversal Y y₀ R) φ) :=
  TwistingCocycle.twistedCochainComplex_hom_ext
      (hN := 𝓖.isDGRightModule.restrictScalars (loopChainOpReversal Y y₀ R)) _ fun n g ↦
    (restrictScalarsPiEquiv (M := 𝓖) (P := criticalPoints 𝓘(ℝ, E) f)
      (loopChainOpReversal Y y₀ R)).injective <| by
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [twistedCochainComplexXEquiv_negTwistingChainSystemTwistedComplexIso_hom_f,
      TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply,
      TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply]
    funext x
    have h := congrFun
      (hX.twistedCochainComplexXEquiv_negTwistingChainSystemTwistedComplexIso_hom_f hf hdense hθ hc
        S 𝓕 n g) x
    simp only [restrictScalarsPiEquiv_apply, Function.comp_apply] at h ⊢
    rw [DGRightModuleHom.val_restrictScalars, h]

end IsAdaptedPseudoGradient

end TauCeti
