/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Relative
import TauCeti.AlgebraicTopology.Singular.DirectedUnion
import TauCeti.Topology.Category.TopCat.Compact

/-!
# The Milnor sequence of singular cohomology

Let `F 0 ⟶ F 1 ⟶ ⋯` be a sequence of spaces with a cocone `c` to a space `X`, and let `R` and `M`
be objects of an abelian category with coproducts. Restricting cochains, the singular cochain
complexes `C*(F n) = Hom(C(F n; R), M)` form a tower of cochain complexes
(`TauCeti.singularCochainComplexTower`), and the restrictions from `X` form a cone over it
(`TauCeti.singularCochainComplexCone`).

Suppose that the legs of `c` are embeddings and that every compact path-connected subset of `X` lies
in the range of one of them, as for the preimages of the skeleta of a CW complex. A singular simplex
of `X` has compact path-connected image, so the singular chains of `X` are the colimit of the
singular chains of the stages, and the singular cochains of `X` are the inverse limit of the
singular cochains of the stages
(`TauCeti.isLimitSingularCochainComplexCone`). Every cochain on a stage extends to the next one, so
the restrictions are surjective in every degree
(`TauCeti.singularCochainComplexTower_transition_surjective`), and the **Milnor sequence**

`0 → lim¹ₙ Hⁱ(F n) → Hⁱ⁺¹(X) → limₙ Hⁱ⁺¹(F n) → 0`

is exact (`TauCeti.limOneToSingularCohomology_injective`,
`TauCeti.exact_limOneToSingularCohomology_singularCohomologyToLim`,
`TauCeti.singularCohomologyToLim_surjective`). In degree `0` there is no `lim¹` term, and in
general the map to the limit is bijective when the preceding `lim¹` term vanishes
(`TauCeti.singularCohomologyToLim_bijective`).

The same sequence for cohomology with values in a local coefficient system is in
`TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Tower`.

## Main declarations

* `TauCeti.singularCochainComplexTower`: the tower of singular cochain complexes of a sequence of
  spaces.
* `TauCeti.isLimitSingularCochainComplexCone`: the singular cochains of `X` are its limit.
* `TauCeti.singularCohomologyToLim`, `TauCeti.limOneToSingularCohomology`: the two maps of the
  Milnor sequence.

## References

* J. Milnor, *On axiomatic homology theory*, Pacific J. Math. 12 (1962), 337–341.
* A. Hatcher, *Algebraic Topology*, Section 3.F, Theorem 3F.8.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Topology

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*)
  [Ring k] [Linear k C] (M : C)

/-- The tower of singular cochain complexes of a sequence of spaces `F 0 ⟶ F 1 ⟶ ⋯`, whose maps
restrict cochains from `F n` to `F m` for `m ≤ n`. -/
-- The body is exposed so that the terms of the tower are the singular cochain complexes of the
-- stages, which the statements about its cone and its Milnor sequence need in order to typecheck.
@[expose, simps]
def singularCochainComplexTower (F : ℕ ⥤ TopCat.{w}) : ComplexTower.{v} k (ComplexShape.up ℕ) where
  obj n := (F.obj n.unop).singularCochainComplex R k M
  map f := TopCat.singularCochainComplexMap (F.map f.unop)
  map_comp f g := by
    rw [unop_comp, Functor.map_comp, TopCat.singularCochainComplexMap_comp]

variable {F : ℕ ⥤ TopCat.{w}}

/-- The restrictions of singular cochains from the apex of a cocone to the stages, as a cone over
the tower of singular cochain complexes. -/
-- The body is exposed so that the point and legs of the cone are visible to its consumers.
@[expose, simps]
def singularCochainComplexCone (c : Cocone F) : Cone (singularCochainComplexTower R k M F) where
  pt := c.pt.singularCochainComplex R k M
  π :=
    { app n := TopCat.singularCochainComplexMap (c.ι.app n.unop)
      naturality _ _ f := (Category.id_comp _).trans <|
        (congrArg TopCat.singularCochainComplexMap (c.w f.unop)).symm.trans
          (TopCat.singularCochainComplexMap_comp _ _) }

variable {c : Cocone F}

/-- If the maps `F n ⟶ F (n + 1)` are injective, the transitions of the tower of singular cochain
complexes are surjective in every degree: a cochain on a stage extends to the next one. -/
lemma singularCochainComplexTower_transition_surjective
    (hF : ∀ n, Function.Injective (F.map (homOfLE (Nat.le_succ n)))) (i n : ℕ) :
    Function.Surjective (((singularCochainComplexTower R k M F).term i).transition n) := by
  have : Mono (F.map (homOfLE (Nat.le_succ n))) := (TopCat.mono_iff_injective _).2 (hF n)
  -- The tower transition reduces to singularCochainComplexMap on the successor inclusion.
  -- In the simplicial pair below, the first chain map is induced by this same inclusion.
  -- Taking the opposite reverses that map and linear Yoneda precomposes with it, so the
  -- degree-i component of g is definitionally the restriction in the tower. Thus h.epi_g
  -- supplies the epi instance whose degree-i component we use after unfolding transition.
  have h := ChainComplex.shortExact_map_linearYonedaFunctor k M
    ((SSetPair.of (TopCat.toSSet.map (F.map (homOfLE (Nat.le_succ n))))
      ).shortExact_chainComplexShortComplex R)
  have := h.epi_g
  rw [ModuleTower.transition_def]
  exact (ModuleCat.epi_iff_surjective _).1 (inferInstanceAs (Epi ((((
    (SSetPair.of (TopCat.toSSet.map (F.map (homOfLE (Nat.le_succ n))))
      ).chainComplexShortComplex R).op.map (ChainComplex.linearYonedaFunctor k M)).g).f i)))

/-- If the legs of the cocone are injective, the tower of singular cochain complexes has surjective
shift maps in every degree: the maps `F n ⟶ F (n + 1)` are then injective. -/
lemma singularCochainComplexTower_shift_surjective_of_injective
    (hc : ∀ n, Function.Injective (c.ι.app n)) (i : ℕ) :
    Function.Surjective ((singularCochainComplexTower R k M F).term i).shift :=
  ModuleTower.shift_surjective _ (singularCochainComplexTower_transition_surjective R k M
    (fun _ ↦ TopCat.injective_map_of_injective_ι_app hc _) i)

/-- The transitions of the tower of singular cohomology modules `Hⁱ(F n)` are the maps induced by
the maps `F n ⟶ F (n + 1)`. -/
@[simp]
lemma singularCochainComplexTower_homology_transition (i n : ℕ) :
    ((singularCochainComplexTower R k M F).homology i).transition n =
      (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (F.map (homOfLE (Nat.le_succ n))) i).hom :=
  ComplexTower.homology_transition _ i n

variable (hc : ∀ n, IsEmbedding (c.ι.app n))
  (hK : ∀ K : Set c.pt, IsCompact K → IsPathConnected K → ∃ n, K ⊆ Set.range (c.ι.app n))

/-- **Singular cochains form an inverse limit.** If the legs of a cocone `c` over a sequence of
spaces are embeddings and every compact path-connected subset of its apex `X` lies in the range of a
leg, then the singular cochain complex of `X`, with the restrictions to the stages, is the limit of
the tower of singular cochain complexes of the stages. -/
def isLimitSingularCochainComplexCone : IsLimit (singularCochainComplexCone R k M c) :=
  -- Singular chains commute with the colimit, and `Hom(-, M)` sends colimits to limits.
  -- Unfolding singularCochainComplexTower and singularCochainComplexCone gives the image of
  -- F and c under toSSet, chains with coefficients R, opposite and linear Yoneda at M.
  have : HasColimitsOfSize.{w, w} C := has_colimits_of_hasCoequalizers_and_coproducts
  have : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink.{0, 0, w, w} C
  isLimitOfPreserves (ChainComplex.linearYonedaFunctor k M)
    (isColimitOfPreserves ((SSet.chainComplexFunctor C).obj R)
      (isColimitMapCoconeToSSet c hc hK)).op

variable (c) in
/-- The map from the singular cohomology of the apex `X` of a cocone over a sequence of spaces to
the limit of the singular cohomology modules of the stages, whose components are induced by the
legs (`TauCeti.coe_singularCohomologyToLim_apply`). -/
def singularCohomologyToLim (i : ℕ) :
    c.pt.singularCohomology R k M i →ₗ[k] ((singularCochainComplexTower R k M F).homology i).lim :=
  (singularCochainComplexTower R k M F).coneHomologyToLim (singularCochainComplexCone R k M c) i

variable (c) in
/-- The map from singular cohomology to the limit of the cohomology of the stages is the map
induced by the cone of restrictions. -/
lemma singularCohomologyToLim_def (i : ℕ) :
    singularCohomologyToLim R k M c i =
      (singularCochainComplexTower R k M F).coneHomologyToLim
        (singularCochainComplexCone R k M c) i :=
  (rfl)

variable (c) in
/-- The `n`-th component of the image of a class under the map from singular cohomology to the
limit of the singular cohomology of the stages is its restriction to the stage `F n`. -/
@[simp]
lemma coe_singularCohomologyToLim_apply (i : ℕ) (x : c.pt.singularCohomology R k M i) (n : ℕ) :
    (singularCohomologyToLim R k M c i x :
        ((singularCochainComplexTower R k M F).homology i).Product) n =
      TopCat.singularCohomologyMap (c.ι.app n) i x :=
  ComplexTower.coe_coneHomologyToLim_apply (singularCochainComplexCone R k M c) i x n

/-- The map from `lim¹` of the singular cohomology modules `Hⁱ(F n)` of the stages to the singular
cohomology `Hⁱ⁺¹(X)` of the apex: the connecting map of the Milnor sequence. -/
def limOneToSingularCohomology (i : ℕ) :
    ((singularCochainComplexTower R k M F).homology i).limOne →ₗ[k]
      c.pt.singularCohomology R k M (i + 1) :=
  (singularCochainComplexTower R k M F).limOneToConeHomology
    (isLimitSingularCochainComplexCone R k M hc hK)
    (singularCochainComplexTower_shift_surjective_of_injective R k M fun n ↦ (hc n).injective)
    (ComplexShape.up_mk i (i + 1) rfl)

/-- The connecting map of the Milnor sequence of singular cohomology is the connecting map of the
Milnor sequence of the limit cone of restrictions. -/
lemma limOneToSingularCohomology_def (i : ℕ) :
    limOneToSingularCohomology R k M hc hK i =
      (singularCochainComplexTower R k M F).limOneToConeHomology
        (isLimitSingularCochainComplexCone R k M hc hK)
        (singularCochainComplexTower_shift_surjective_of_injective R k M fun n ↦ (hc n).injective)
        (ComplexShape.up_mk i (i + 1) rfl) :=
  (rfl)

/-- The connecting map of the Milnor sequence of singular cohomology is injective. -/
theorem limOneToSingularCohomology_injective (i : ℕ) :
    Function.Injective (limOneToSingularCohomology R k M hc hK i) :=
  ComplexTower.limOneToConeHomology_injective _ _ _

/-- **The Milnor sequence of singular cohomology** is exact in the middle: the image of
`lim¹ₙ Hⁱ(F n)` is the kernel of the map `Hⁱ⁺¹(X) → limₙ Hⁱ⁺¹(F n)`. -/
theorem exact_limOneToSingularCohomology_singularCohomologyToLim (i : ℕ) :
    Function.Exact (limOneToSingularCohomology R k M hc hK i)
      (singularCohomologyToLim R k M c (i + 1)) :=
  ComplexTower.exact_limOneToConeHomology_coneHomologyToLim _ _ _

include hc hK in
/-- The map from the singular cohomology of the apex to the limit of the singular cohomology of the
stages is surjective. -/
theorem singularCohomologyToLim_surjective (i : ℕ) :
    Function.Surjective (singularCohomologyToLim R k M c i) :=
  ComplexTower.coneHomologyToLim_surjective (isLimitSingularCochainComplexCone R k M hc hK)
    (singularCochainComplexTower_shift_surjective_of_injective R k M fun n ↦ (hc n).injective) i

include hc hK in
/-- The map from the singular cohomology `Hʲ(X)` of the apex to the limit of the singular cohomology
of the stages is bijective when `lim¹` of the singular cohomology modules of the stages in the
preceding degree vanishes. In degree `0` there is no condition. -/
theorem singularCohomologyToLim_bijective (j : ℕ)
    (h : ∀ i, i + 1 = j → Subsingleton ((singularCochainComplexTower R k M F).homology i).limOne) :
    Function.Bijective (singularCohomologyToLim R k M c j) :=
  ComplexTower.coneHomologyToLim_bijective_of_subsingleton_limOne
    (isLimitSingularCochainComplexCone R k M hc hK)
    (singularCochainComplexTower_shift_surjective_of_injective R k M fun n ↦ (hc n).injective) j h

end TauCeti
