/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.LinearDual

/-!
# Morse cochains with values in `L` and the dual of the Morse complex with coefficients in `L^∨`

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale
pseudo-gradient adapted to `f` with orientation data `𝔬` for its unstable manifolds, and `L` a
local coefficient system of modules over a commutative ring `R` on `M`. The direct Morse cochains
with values in `L` (`TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainComplex`) need no dual
module. The dual of the Morse complex with coefficients in `L` is the cochain complex with values in
`L^∨` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexLinearDualIso`), so the
dual complex `Hom_R(C_*(f; L^∨), R)` is the cochain complex with values in `L^∨∨`. This file
compares the cochains with values in `L` with those with values in `L^∨∨`, and says exactly when
they agree.

* **The cochain map.** The evaluation morphism `L ⟶ L^∨∨`, `a ↦ (φ ↦ φ a)`
  (`TauCeti.LocalCoefficientSystem.dualDualEval`), induces a map of cochain complexes from the
  cochains with values in `L` to the cochains with values in `L^∨∨`
  (`IsMorseSmale.twistedMorseCochainComplexMap`).
* **When it is an isomorphism.** This map is an isomorphism exactly when the fibre of `L` at every
  critical point of `f` is reflexive
  (`IsMorseSmale.isIso_twistedMorseCochainComplexMap_dualDualEval_iff`): a cochain map induced by a
  morphism of local systems is an isomorphism exactly when the morphism is bijective at the
  critical points (`IsMorseSmale.isIso_twistedMorseCochainComplexMap_iff`). Reflexivity is needed
  only at the critical points, not at every point of `M`, and no flatness or projectivity is
  assumed. Finitely generated projective fibres, for instance free fibres of finite rank, are
  reflexive.
* **The identification.** When these fibres are reflexive, composing with
  `twistedMorseComplexLinearDualIso` for `L^∨` identifies the Morse cochain complex with values in
  `L` with the dual complex `Hom_R(C_*(f; L^∨), R)`
  (`IsMorseSmale.twistedMorseCochainComplexIsoLinearDual`); in degree `i` a cochain `a` goes to the
  form `x ↦ ±∑_q x q (a q)` on the chains of index `i` with coefficients in `L^∨`
  (`IsMorseSmale.twistedMorseDualToCochain_twistedMorseCochainComplexIsoLinearDual_hom_f`).

Over `ℤ` the fibre `ℤ/2` is not reflexive, as its dual vanishes: the dual complex with coefficients
in `L^∨` is then zero, while the cochains with values in `L` need not be. This is why the direct
cochains are the cochain model of Morse cohomology with values in an arbitrary local system.

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `isIso_twistedMorseCochainComplexMap_dualDualEval_iff`: the cochain map into `L^∨∨` is an
  isomorphism exactly when the fibres of `L` at the critical points are reflexive.
* `twistedMorseCochainComplexIsoLinearDual`: for such fibres, the Morse cochain complex with values
  in `L` is the dual of the Morse complex with coefficients in `L^∨`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (Morse cohomology as the homology of the dual complex).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (cohomology with local
  coefficients).
-/

public section

open CategoryTheory Module
open scoped ContDiff Manifold

universe u w uE uM

namespace TauCeti

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

section Reflexive

variable {R : Type u} [CommRing R] {hX : IsAdaptedPseudoGradient f X}
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
  {L : LocalCoefficientSystem.{u, uM, max u w} R (TopCat.of M)}
  (hδ : hX.twistedMorseCoboundary 𝔬 L hf ∘ₗ hX.twistedMorseCoboundary 𝔬 L hf = 0)

/-- **The cochain map into `L^∨∨` is an isomorphism exactly when the fibres of `L` at the critical
points are reflexive.** Under the Morse–Smale condition, the cochain map induced by the evaluation
`a ↦ (q ↦ (φ ↦ φ (a q)))` from the Morse cochain complex with values in `L` to the one with values
in `L^∨∨` is an isomorphism exactly when the evaluation `L(q) → L(q)^∨∨` is bijective at every
critical point `q`, that is, when these fibres are reflexive. -/
theorem isIso_twistedMorseCochainComplexMap_dualDualEval_iff :
    IsIso (h.twistedMorseCochainComplexMap hf 𝔬 hδ
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) L.dualDualEval) ↔
      ∀ q : criticalPoints 𝓘(ℝ, E) f, IsReflexive R (L.obj (FundamentalGroupoid.mk (q : M))) := by
  rw [isIso_twistedMorseCochainComplexMap_iff]
  exact forall_congr' fun q ↦ L.bijective_dualDualEval_app_iff _

end Reflexive

section LinearDual

variable {R : Type (max uM w)} [CommRing R] {hX : IsAdaptedPseudoGradient f X}
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
  {L : LocalCoefficientSystem.{max uM w, uM, max uM w} R (TopCat.of M)}
  (hδ : hX.twistedMorseCoboundary 𝔬 L hf ∘ₗ hX.twistedMorseCoboundary 𝔬 L hf = 0)

/-- **The Morse cochains with values in `L` are the dual of the Morse complex with coefficients in
`L^∨`, for reflexive fibres.** Under the Morse–Smale condition, when the fibre of `L` at every
critical point of `f` is reflexive, the Morse cochain complex of `f` with values in `L` is
isomorphic to the dual `Hom_R(C_*(f; L^∨), R)` of the Morse complex of `f` with coefficients in
`L^∨`: the cochain map induced by evaluation into `L^∨∨`
(`TauCeti.LocalCoefficientSystem.dualDualEval`) followed by the inverse of
`IsMorseSmale.twistedMorseComplexLinearDualIso` for `L^∨`. Reflexivity at the critical points is
also necessary for the first map to be an isomorphism
(`IsMorseSmale.isIso_twistedMorseCochainComplexMap_dualDualEval_iff`). -/
noncomputable def twistedMorseCochainComplexIsoLinearDual
    (hL : ∀ q : criticalPoints 𝓘(ℝ, E) f, IsReflexive R (L.obj (FundamentalGroupoid.mk (q : M)))) :
    hX.twistedMorseCochainComplex 𝔬 L hf hδ ≅
      CochainComplex.linearDual R (h.twistedMorseComplex hf 𝔬 L.dual) :=
  haveI := (h.isIso_twistedMorseCochainComplexMap_dualDualEval_iff hf 𝔬 hδ).2 hL
  asIso (h.twistedMorseCochainComplexMap hf 𝔬 hδ
      (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) L.dualDualEval) ≪≫
    (h.twistedMorseComplexLinearDualIso hf 𝔬 L.dual).symm

/-- In degree `i`, the isomorphism `twistedMorseCochainComplexIsoLinearDual` sends a cochain `a` to
the form on the chains of index `i` with coefficients in `L^∨` whose cochain
`IsMorseSmale.twistedMorseDualToCochain` is the evaluation of `a` at each critical point. -/
theorem twistedMorseDualToCochain_twistedMorseCochainComplexIsoLinearDual_hom_f
    (hL : ∀ q : criticalPoints 𝓘(ℝ, E) f, IsReflexive R (L.obj (FundamentalGroupoid.mk (q : M))))
    (i : ℤ) (a : (hX.twistedMorseCochainComplex 𝔬 L hf hδ).X i) :
    h.twistedMorseDualToCochain hf 𝔬 L.dual i (CochainComplex.linearDualXEquiv _ (neg_add_cancel i)
        ((ModuleCat.Hom.hom (B := ModuleCat.of R (CochainComplex.HomComplex.Cochain
          (h.twistedMorseComplex hf 𝔬 L.dual)
          ((CochainComplex.singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R)) i))
          ((h.twistedMorseCochainComplexIsoLinearDual hf 𝔬 hδ hL).hom.f i)) a)) =
      LinearMap.piMap
        (fun q : criticalPoints 𝓘(ℝ, E) f ↦ (L.dualDualEval.app (.mk (q : M))).hom)
        (twistedMorseCochainComplexXEquiv hf hδ i a) := by
  rw [twistedMorseCochainComplexIsoLinearDual, Iso.trans_hom, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply, Iso.symm_hom,
    twistedMorseDualToCochain_twistedMorseComplexLinearDualIso_inv_f]
  exact funext fun q ↦ h.twistedMorseCochainComplexXEquiv_twistedMorseCochainComplexMap_f hf 𝔬 hδ
    (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) L.dualDualEval i a q

end LinearDual

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
