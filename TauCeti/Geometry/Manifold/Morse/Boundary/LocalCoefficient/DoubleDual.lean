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

* **Evaluation commutes with the coboundary.** The evaluation maps `L(x) → L(x)^∨∨`,
  `a ↦ (φ ↦ φ a)` (`TauCeti.LocalCoefficientSystem.dualDualEval`), commute with transport
  (`TauCeti.LocalCoefficientSystem.transport_dual_dual_dualDualEval`). Applied at each critical
  point, they carry the coboundary with values in `L` to the coboundary with values in `L^∨∨`
  (`IsMorseSmale.twistedMorseCoboundary_dual_dual_comp_piMap_dualDualEval`).
* **The cochain map.** So evaluation is a map of cochain complexes from the cochains with values
  in `L` to the cochains with values in `L^∨∨`
  (`IsMorseSmale.twistedMorseCochainDualDualHom`).
* **When it is an isomorphism.** This map is an isomorphism exactly when the fibre of `L` at every
  critical point of `f` is reflexive (`IsMorseSmale.isIso_twistedMorseCochainDualDualHom_iff`):
  each critical point `q` lies in the degree of its Morse index, and a cochain supported at `q`
  is an arbitrary element of the fibre at `q`. Reflexivity is needed only at the critical points,
  not at every point of `M`, and no flatness or projectivity is assumed. Finitely generated
  projective fibres, for instance free fibres of finite rank, are reflexive.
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

* `twistedMorseCoboundary_dual_dual_comp_piMap_dualDualEval`: evaluation into `L^∨∨` commutes
  with the coboundary.
* `twistedMorseCochainDualDualHom`: the cochain map from the cochains with values in `L` to those
  with values in `L^∨∨`.
* `isIso_twistedMorseCochainDualDualHom_iff`: it is an isomorphism exactly when the fibres of `L`
  at the critical points are reflexive.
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

/-! ### Evaluation into the double dual commutes with the coboundary -/

section Coboundary

variable {R : Type u} [CommRing R] {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale)
  (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
  (L : LocalCoefficientSystem.{u, uM, w} R (TopCat.of M))

include h hf in
/-- **Evaluation into the double dual commutes with the components of the coboundary.** The
component from `q` to `p` of the coboundary with values in `L^∨∨` sends the evaluation at `a` to the
evaluation at the image of `a` under the component with values in `L`: evaluation commutes with
transport along the reversed trajectories
(`TauCeti.LocalCoefficientSystem.transport_dual_dual_dualDualEval`). -/
theorem twistedMorseCoboundaryMap_dual_dual_dualDualEval (q p : criticalPoints 𝓘(ℝ, E) f)
    (a : L.obj (FundamentalGroupoid.mk (q : M))) :
    hX.twistedMorseCoboundaryMap 𝔬 L.dual.dual q p (L.dualDualEval _ a) =
      L.dualDualEval _ (hX.twistedMorseCoboundaryMap 𝔬 L q p a) := by
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · have := (h.finite_morseTrajectorySlice hf hpq).to_subtype
    rw [h.twistedMorseCoboundaryMap_apply hf hpq, h.twistedMorseCoboundaryMap_apply hf hpq,
      map_finsum _ (Set.toFinite _)]
    refine finsum_congr fun y ↦ ?_
    rw [map_zsmul, LocalCoefficientSystem.transport_dual_dual_dualDualEval]
  · rw [twistedMorseCoboundaryMap_of_not_morseIndex_eq_add_one hpq,
      twistedMorseCoboundaryMap_of_not_morseIndex_eq_add_one hpq, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]

include h in
/-- **Evaluation into the double dual commutes with the coboundary.** Evaluating a cochain with
values in `L` at each critical point gives a cochain with values in `L^∨∨`, and this commutes with
the coboundaries. -/
theorem twistedMorseCoboundary_dual_dual_comp_piMap_dualDualEval :
    hX.twistedMorseCoboundary 𝔬 L.dual.dual hf ∘ₗ
        LinearMap.piMap (fun q : criticalPoints 𝓘(ℝ, E) f ↦ L.dualDualEval (.mk (q : M))) =
      LinearMap.piMap (fun p : criticalPoints 𝓘(ℝ, E) f ↦ L.dualDualEval (.mk (p : M))) ∘ₗ
        hX.twistedMorseCoboundary 𝔬 L hf := by
  have := hf.finite_criticalPoints.to_subtype
  refine LinearMap.ext fun a ↦ funext fun p ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, twistedMorseCoboundary_apply,
    LinearMap.coe_piMap, Pi.map_apply, twistedMorseCoboundary_apply,
    map_finsum _ (Set.toFinite _)]
  exact finsum_congr fun q ↦ h.twistedMorseCoboundaryMap_dual_dual_dualDualEval hf 𝔬 L q p (a q)

end Coboundary

/-! ### The cochain map and when it is an isomorphism -/

section Complex

variable {R : Type (max uM w)} [CommRing R] {hX : IsAdaptedPseudoGradient f X}
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
  {L : LocalCoefficientSystem.{max uM w, uM, max uM w} R (TopCat.of M)}
  (hδ : hX.twistedMorseCoboundary 𝔬 L hf ∘ₗ hX.twistedMorseCoboundary 𝔬 L hf = 0)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
variable (f L) in
/-- Evaluation into the double dual on the cochains of degree `i`, the families supported on the
critical points of index `i`. -/
private noncomputable def dualDualEvalGrading (i : ℤ) :
    twistedMorseCochainGrading (E := E) f L i →ₗ[R]
      twistedMorseCochainGrading (E := E) f L.dual.dual i :=
  (LinearMap.piMap fun q : criticalPoints 𝓘(ℝ, E) f ↦ L.dualDualEval (.mk (q : M))).restrict
    fun _ ha ↦ mem_twistedMorseCochainGrading_iff.2 fun q hq ↦ by
      rw [LinearMap.coe_piMap, Pi.map_apply, mem_twistedMorseCochainGrading_iff.1 ha q hq,
        map_zero]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Evaluation into the double dual is bijective on the cochains of degree `i` exactly when the
fibres of `L` at the critical points of index `i` are reflexive. -/
private theorem bijective_dualDualEvalGrading_iff (i : ℤ) :
    Function.Bijective (dualDualEvalGrading (E := E) f L i) ↔
      ∀ q : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f q : ℤ) = i →
        IsReflexive R (L.obj (FundamentalGroupoid.mk (q : M))) := by
  -- The grading pieces are the pieces of the grading of the product by the Morse index.
  have hcomp : ⇑(dualDualEvalGrading (E := E) f L i) =
      ⇑(LinearEquiv.ofEq _ _
        (congrFun (twistedMorseCochainGrading_eq_piDegreePiece (E := E) f L.dual.dual) i)).symm ∘
      ⇑((LinearMap.piMap fun q : criticalPoints 𝓘(ℝ, E) f ↦ L.dualDualEval (.mk (q : M))).restrict
        fun _ ↦ piMap_mem_piDegreePiece _) ∘
      ⇑(LinearEquiv.ofEq _ _
        (congrFun (twistedMorseCochainGrading_eq_piDegreePiece (E := E) f L) i)) :=
    -- Both sides apply `LinearMap.piMap` to the underlying family; `LinearEquiv.ofEq` and
    -- `LinearMap.restrict` only change the submodule recorded around it.
    funext fun _ ↦ rfl
  rw [hcomp, (LinearEquiv.symm _).bijective.of_comp_iff', (LinearEquiv.bijective _).of_comp_iff,
    bijective_restrict_piMap_piDegreePiece_iff]
  exact forall_congr' fun q ↦ imp_congr_right fun _ ↦ L.bijective_dualDualEval_iff _

/-- Evaluation into the double dual on the term of degree `i` of the cochain complex. -/
private noncomputable def dualDualEvalX (i : ℤ) :
    (hX.twistedMorseCochainComplex 𝔬 L hf hδ).X i →ₗ[R]
      (hX.twistedMorseCochainComplex 𝔬 L.dual.dual hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf)).X i :=
  (twistedMorseCochainComplexXEquiv hf
      (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) i).symm.toLinearMap ∘ₗ
    dualDualEvalGrading f L i ∘ₗ (twistedMorseCochainComplexXEquiv hf hδ i).toLinearMap

private theorem twistedMorseCochainComplexXEquiv_dualDualEvalX (i : ℤ)
    (a : (hX.twistedMorseCochainComplex 𝔬 L hf hδ).X i) :
    (twistedMorseCochainComplexXEquiv hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) i
        (h.dualDualEvalX hf 𝔬 hδ i a) :
        (q : criticalPoints 𝓘(ℝ, E) f) → L.dual.dual.obj (FundamentalGroupoid.mk (q : M))) =
      LinearMap.piMap (fun q : criticalPoints 𝓘(ℝ, E) f ↦ L.dualDualEval (.mk (q : M)))
        (twistedMorseCochainComplexXEquiv hf hδ i a) := by
  rw [dualDualEvalX, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  rfl

/-- **Evaluation into the double dual as a map of cochain complexes.** Under the Morse–Smale
condition, evaluating a cochain with values in `L` at each critical point,
`a ↦ (q ↦ (φ ↦ φ (a q)))`, is a map from the Morse cochain complex with values in `L` to the Morse
cochain complex with values in `L^∨∨`. -/
noncomputable def twistedMorseCochainDualDualHom :
    hX.twistedMorseCochainComplex 𝔬 L hf hδ ⟶
      hX.twistedMorseCochainComplex 𝔬 L.dual.dual hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) where
  f i := ModuleCat.ofHom (h.dualDualEvalX hf 𝔬 hδ i)
  comm' := by
    rintro i _ rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun a ↦
      (twistedMorseCochainComplexXEquiv hf _ (i + 1)).injective (Subtype.ext ?_))
    -- Read as families, both composites send `a` to the evaluation of its coboundary.
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    rw [twistedMorseCochainComplexXEquiv_d_of_add_one_eq hf _ rfl,
      twistedMorseCochainComplexXEquiv_dualDualEvalX,
      twistedMorseCochainComplexXEquiv_dualDualEvalX,
      twistedMorseCochainComplexXEquiv_d_of_add_one_eq hf _ rfl]
    exact LinearMap.congr_fun
      (h.twistedMorseCoboundary_dual_dual_comp_piMap_dualDualEval hf 𝔬 L) _

/-- In each degree, the cochain map `twistedMorseCochainDualDualHom` evaluates a cochain at each
critical point. -/
@[simp]
theorem twistedMorseCochainComplexXEquiv_twistedMorseCochainDualDualHom_f (i : ℤ)
    (a : (hX.twistedMorseCochainComplex 𝔬 L hf hδ).X i) :
    (twistedMorseCochainComplexXEquiv hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual 𝔬 hf) i
        (((h.twistedMorseCochainDualDualHom hf 𝔬 hδ).f i).hom a) :
        (q : criticalPoints 𝓘(ℝ, E) f) → L.dual.dual.obj (FundamentalGroupoid.mk (q : M))) =
      LinearMap.piMap (fun q : criticalPoints 𝓘(ℝ, E) f ↦ L.dualDualEval (.mk (q : M)))
        (twistedMorseCochainComplexXEquiv hf hδ i a) :=
  h.twistedMorseCochainComplexXEquiv_dualDualEvalX hf 𝔬 hδ i a

/-- **The cochain map into `L^∨∨` is an isomorphism exactly when the fibres of `L` at the critical
points are reflexive.** A cochain of degree `ind q` supported at a critical point `q` is an
arbitrary element of the fibre of `L` at `q`, so bijectivity in every degree is bijectivity of the
evaluation map `L(q) → L(q)^∨∨` at every critical point `q`
(`TauCeti.bijective_restrict_piMap_piDegreePiece_iff`). -/
theorem isIso_twistedMorseCochainDualDualHom_iff :
    IsIso (h.twistedMorseCochainDualDualHom hf 𝔬 hδ) ↔
      ∀ q : criticalPoints 𝓘(ℝ, E) f, IsReflexive R (L.obj (FundamentalGroupoid.mk (q : M))) := by
  -- In degree `i`, the component is evaluation on the families supported on the critical points
  -- of index `i`, between modules identified with them by `twistedMorseCochainComplexXEquiv`.
  have key (i : ℤ) : IsIso ((h.twistedMorseCochainDualDualHom hf 𝔬 hδ).f i) ↔
      ∀ q : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f q : ℤ) = i →
        IsReflexive R (L.obj (FundamentalGroupoid.mk (q : M))) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    -- The component is `ModuleCat.ofHom` of `dualDualEvalX` by definition, and the coercion of
    -- `ModuleCat.ofHom` has no rewrite lemma in the form `isIso_iff_bijective` produces.
    change Function.Bijective (h.dualDualEvalX hf 𝔬 hδ i) ↔ _
    rw [dualDualEvalX, LinearMap.coe_comp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, (LinearEquiv.bijective _).of_comp_iff',
      (LinearEquiv.bijective _).of_comp_iff, bijective_dualDualEvalGrading_iff]
  constructor
  · intro _ q
    exact (key _).1 inferInstance q rfl
  · intro hL
    have (i : ℤ) : IsIso ((h.twistedMorseCochainDualDualHom hf 𝔬 hδ).f i) :=
      (key i).2 fun q _ ↦ hL q
    exact HomologicalComplex.Hom.isIso_of_components _

/-- **The Morse cochains with values in `L` are the dual of the Morse complex with coefficients in
`L^∨`, for reflexive fibres.** Under the Morse–Smale condition, when the fibre of `L` at every
critical point of `f` is reflexive, the Morse cochain complex of `f` with values in `L` is
isomorphic to the dual `Hom_R(C_*(f; L^∨), R)` of the Morse complex of `f` with coefficients in
`L^∨`: evaluation into `L^∨∨` (`IsMorseSmale.twistedMorseCochainDualDualHom`) followed by the
inverse of `IsMorseSmale.twistedMorseComplexLinearDualIso` for `L^∨`. Reflexivity at the critical
points is also necessary for the first map to be an isomorphism
(`IsMorseSmale.isIso_twistedMorseCochainDualDualHom_iff`). -/
noncomputable def twistedMorseCochainComplexIsoLinearDual
    (hL : ∀ q : criticalPoints 𝓘(ℝ, E) f, IsReflexive R (L.obj (FundamentalGroupoid.mk (q : M)))) :
    hX.twistedMorseCochainComplex 𝔬 L hf hδ ≅
      CochainComplex.linearDual R (h.twistedMorseComplex hf 𝔬 L.dual) :=
  haveI := (h.isIso_twistedMorseCochainDualDualHom_iff hf 𝔬 hδ).2 hL
  asIso (h.twistedMorseCochainDualDualHom hf 𝔬 hδ) ≪≫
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
      LinearMap.piMap (fun q : criticalPoints 𝓘(ℝ, E) f ↦ L.dualDualEval (.mk (q : M)))
        (twistedMorseCochainComplexXEquiv hf hδ i a) := by
  rw [twistedMorseCochainComplexIsoLinearDual, Iso.trans_hom, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply, Iso.symm_hom,
    twistedMorseDualToCochain_twistedMorseComplexLinearDualIso_inv_f]
  exact h.twistedMorseCochainComplexXEquiv_twistedMorseCochainDualDualHom_f hf 𝔬 hδ i a

end Complex

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
