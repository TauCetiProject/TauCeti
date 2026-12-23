/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.NormalizedBlowup.Tower
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.CommonRefinement
import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Modification
import TauCeti.AlgebraicGeometry.Fibers.Algebraic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Factorization
import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
import TauCeti.AlgebraicGeometry.Morphisms.Modification.IsoLocus
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Scheme.Normal

/-!
# Domination of models by normalized blowups

Let `R` be a discrete valuation ring with fraction field `K`, and let `C` be a smooth curve over
`K`. Let `M` be a proper model of `C` whose total space is normal and integral. Every proper model
`N` of `C` is dominated by a finite sequence of normalized blowups of `M` in closed points: there
is a tower `T` of normalized blowups of `M`, with top `P`, and a morphism of models `P ⟶ N`
(`TauCeti.Model.exists_normalizedBlowupTower_nonempty_hom`). This is Stacks Lemma 54.5.3 for
models of smooth curves, where each normalized blowup is a model over an arbitrary, possibly
non-excellent, discrete valuation ring because the generic fibre is smooth. It is the domination
step in Lipman's resolution of a normal model by normalized blowups. When `M` is regular, a tower
of blowups in closed points with regular top suffices
(`TauCeti.Model.exists_isProper_isRegular_nonempty_hom`).

## Proof

Normalize a common proper refinement of `M` and `N` in its generic fibre, to a normal proper model
`W` mapping to `M` by a modification `p` of total spaces. The points `η` of `W` of codimension one
over the centre of `p` are finitely many, and each has a discrete valuation ring as local ring
because `W` is normal. The non-closed ones are the generic points of the curves that `p`
contracts; each has a residue transcendental over the residue field of its image, a closed point
of `M`. One tower `T` of normalized blowups of `M` separates them all: for each of them the
canonical morphism `Spec 𝒪_{W,η} ⟶ M.total` lifts to the top of `T` with a centre which is not a
closed point (`TauCeti.Model.exists_normalizedBlowupTower_forall_lift_not_isClosed`). A
modification of `M.total` from a normal Noetherian integral scheme which separates the curves
contracted by `p` in this way factors through `p`
(`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_of_forall_lift_not_isClosed`).

## Main results

* `TauCeti.Model.exists_normalizedBlowupTower_nonempty_hom`: for a proper model `M` with normal
  integral total space and any proper model `N`, some tower of normalized blowups of `M` in closed
  points has a top mapping to `N`.

## References

* The Stacks Project, [Lemma 54.5.3](https://stacks.math.columbia.edu/tag/0BBT) (dominating by
  normalized blowups) and [Lemma 54.14.3](https://stacks.math.columbia.edu/tag/0BGM), where it is
  applied.
* O. Zariski, *The reduction of the singularities of an algebraic surface*, Ann. of Math. (2) 40
  (1939), 639–689.
* J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing Order

namespace TauCeti.Model

universe u

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}

/-- **Normal models are dominated by normalized blowups** (Zariski, Lipman). Let `C` be a smooth
curve over the fraction field of a discrete valuation ring, `M` a proper model of `C` whose total
space is normal and integral, and `N` any proper model of `C`. Then there are a tower `T` of
normalized blowups of `M` in closed points, with top `P`, and a morphism of models `P ⟶ N`. -/
theorem exists_normalizedBlowupTower_nonempty_hom [SmoothOfRelativeDimension 1 toK]
    (M N : Model R K C toK) [M.IsProper] [N.IsProper] [IsIntegral M.total]
    [IsNormalScheme M.total] :
    ∃ (P : Model R K C toK) (_ : NormalizedBlowupTower M P), Nonempty (P ⟶ N) := by
  have := M.isNoetherian_total
  have : Smooth toK := SmoothOfRelativeDimension.smooth 1 toK
  obtain ⟨Q, hQ, ⟨a⟩, ⟨b⟩⟩ := exists_isProper_nonempty_hom M N
  -- The normalization `W` of the common refinement is a normal proper model mapping to `M`.
  set W := Q.normalization
  have : IsNormalScheme W.total := Q.isNormalScheme_normalization_of_smooth
  have := Q.isProper_normalization
  let e : W ⟶ M := Q.normalizationHom ≫ a
  have : AlgebraicGeometry.IsProper M.toBase := ‹M.IsProper›
  have := isModification_hom e
  have := (IsModification.birational e.hom).irreducibleSpace
  have : IsIntegral W.total := isIntegral_of_irreducibleSpace_of_isReduced W.total
  have := W.isNoetherian_total
  have := W.isDominant_toBase
  have hX : topologicalKrullDim M.total ≤ 2 := M.topologicalKrullDim_total_le (d := 1)
  -- The points of codimension one over the centre of `e` are finitely many. The non-closed ones
  -- are the generic points of the curves that `e` contracts.
  set p := e.hom
  have hSfin := p.finite_setOf_mem_centre_coheight_eq_one
  let S := {η ∈ p ⁻¹' p.centre | coheight η = 1 ∧ ¬ IsClosed ({η} : Set W.total)}
  have : Finite S := (hSfin.subset fun η (hη : η ∈ S) ↦ ⟨hη.1, hη.2.1⟩).to_subtype
  have (η : S) : IsDiscreteValuationRing (W.total.presheaf.stalk η.val) :=
    IsNormalScheme.isDiscreteValuationRing_stalk η.val η.property.2.1
  have (η : S) : IsDominant ((W.total.fromSpecStalk η.val ≫ p) ≫ M.toBase) := by
    rw [Category.assoc, e.overBase]
    infer_instance
  -- One tower `T` of normalized blowups separates the generic points of the contracted curves.
  obtain ⟨P, T, hlift⟩ := exists_normalizedBlowupTower_forall_lift_not_isClosed M
    (V := fun η : S ↦ W.total.presheaf.stalk η.val) (fun η ↦ W.total.fromSpecStalk η.val ≫ p)
    fun η ↦ by
      obtain ⟨_, hyη, hne, hfy⟩ :=
        p.exists_specializes_ne_eq_of_mem_centre hX η.property.1 η.property.2.2
      obtain ⟨_, hw⟩ := p.exists_transcendental_of_specializes hyη hne hfy
      exact p.exists_ratio_of_transcendental η.val hw
  have := T.isProper
  have := T.isNormalScheme
  have := P.isNoetherian_total
  have := isModification_hom T.toHom
  -- The tower factors through `W`.
  obtain ⟨g, hg⟩ := p.exists_comp_eq_of_forall_lift_not_isClosed
    (W.topologicalKrullDim_total_le (d := 1)) T.toHom.hom
    fun η hη h1 hcl ↦ hlift ⟨η, hη, h1, hcl⟩
  -- The factorization is a morphism of models.
  have := (IsModification.birational T.toHom.hom).irreducibleSpace
  have : IsIntegral P.total := isIntegral_of_irreducibleSpace_of_isReduced P.total
  exact ⟨P, T, ⟨liftOfComp e T.toHom g hg ≫ Q.normalizationHom ≫ b⟩⟩

end TauCeti.Model
