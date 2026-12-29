/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.Algebra.Homology.ModuleCat.Biprod
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.PathClass
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
public import TauCeti.AlgebraicTopology.Singular.Twisted.Small.QuasiIso

/-!
# The Mayer–Vietoris sequence in cohomology with values in a local system

Let `U` and `V` be open subsets covering a space `X`, and let `L` be a local coefficient system on
`X`. This file constructs the Mayer–Vietoris long exact sequence of singular cohomology with
values in `L` (the direct cochains `TauCeti.LocalCoefficientSystem.cochainComplex`),

`⋯ ⟶ Hⁿ(X; L) ⟶ Hⁿ(U; L) ⊞ Hⁿ(V; L) ⟶ Hⁿ(U ∩ V; L) ⟶ Hⁿ⁺¹(X; L) ⟶ ⋯`,

where `L` is restricted to `U`, `V` and `U ∩ V`, the first map is given by the restrictions and the
second by the difference of the restrictions. It is the cohomological counterpart of the
Mayer–Vietoris sequence of twisted homology
(`TauCeti.LocalCoefficientSystem.twistedMayerVietorisδ`).

The pairs of cochains on `U` and on `V` agreeing on `U ∩ V` form the cochains subordinate to
`{U, V}` (`TauCeti.LocalCoefficientSystem.smallCochainComplex`), and the sequence

`0 ⟶ C*_{U,V}(X; L) ⟶ C*(U; L) ⊞ C*(V; L) ⟶ C*(U ∩ V; L) ⟶ 0`

is short exact. Two cochains agreeing on `U ∩ V` glue to a cochain of `X`
(`TauCeti.LocalCoefficientSystem.exists_cochainComplexPullback_eq_and_eq`).
The point is the small-cochain theorem: restricting the cochains of `X` to those subordinate to an
open cover is a quasi-isomorphism
(`TauCeti.LocalCoefficientSystem.quasiIso_cochainComplexToSmall`). The long exact sequence of the
short exact sequence then becomes the Mayer–Vietoris sequence.

The small-cochain theorem is derived from the small-chain theorem for twisted chains through the
path-class chains of `TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.PathClass`. The
path-class chains subordinate to a cover (`TauCeti.LocalCoefficientSystem.smallPathChainComplex`)
are a complex of projective functors, being degreewise a retract of all path-class chains, and
their inclusion is a quasi-isomorphism when it is one objectwise
(`TauCeti.LocalCoefficientSystem.quasiIso_smallPathChainι_iff`), which for an open cover is the
small-chain theorem (`TauCeti.LocalCoefficientSystem.quasiIso_smallTwistedChainComplexι_bool`). So
`Hom(-, L)` takes it to a quasi-isomorphism. Maps out of the path-class chains are the cochains of
`X`, and maps out of the small path-class chains are the cochains subordinate to `{U, V}`: a map is
determined by its restrictions to the chains pushed forward from `U` and from `V`, which span the
small chains, and every pair of cochains agreeing on `U ∩ V` arises by gluing. These are
identifications of complexes of abelian groups, and a map of complexes of modules is a
quasi-isomorphism when it is one on the underlying abelian groups. The argument uses only that the
inclusion of the small path-class chains is a quasi-isomorphism, so it applies to every couple of
subsets which is excisive for twisted chains, open or not
(`TauCeti.LocalCoefficientSystem.quasiIso_cochainComplexToSmall_of_quasiIso`).

The path-class systems have free fibres over `R`, so the small-cochain theorem and the
Mayer–Vietoris sequence are stated for local systems whose fibres lie in a universe containing
those of `R` and of `X`.

## Main definitions and results

* `TauCeti.LocalCoefficientSystem.smallCochainComplex`, with
  `TauCeti.LocalCoefficientSystem.shortExact_mayerVietorisCochainShortComplex`: the cochains
  subordinate to `{U, V}` and the short exact sequence of the cover.
* `TauCeti.LocalCoefficientSystem.cochainComplexToSmall_f_surjective`: restriction to the cochains
  subordinate to `{U, V}` is surjective.
* `TauCeti.LocalCoefficientSystem.quasiIso_cochainComplexToSmall`: **the small-cochain theorem**,
  a case of `TauCeti.LocalCoefficientSystem.quasiIso_cochainComplexToSmall_of_quasiIso` for couples
  which are excisive for twisted chains.
* `TauCeti.LocalCoefficientSystem.directMayerVietorisToBiprod`,
  `TauCeti.LocalCoefficientSystem.directMayerVietorisFromBiprod` and
  `TauCeti.LocalCoefficientSystem.directMayerVietorisδ`: the maps of the Mayer–Vietoris sequence,
  exact by `TauCeti.LocalCoefficientSystem.directMayerVietoris_exact₁`,
  `TauCeti.LocalCoefficientSystem.directMayerVietoris_exact₂` and
  `TauCeti.LocalCoefficientSystem.directMayerVietoris_exact₃`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 2.21 and
  Section 2.2 (small chains and the Mayer–Vietoris sequence), Section 3.1 (the Mayer–Vietoris
  sequence in cohomology) and Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}}

section PathChains

variable (A : Set X)

/-- Pushing the path-class chains of a subspace `A` forward into the path-class chains of `X`. -/
def subspacePathChainMap :
    pathChainComplex.{u, v, w} (R := R)
        (FundamentalGroupoid.map (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)) ⟶
      pathChainComplex.{u, v, w} (R := R) (𝟭 (FundamentalGroupoid X)) :=
  Functor.asHomologicalComplexMap
    { app x := twistedChainComplexMap (TopCat.ofHom (ContinuousMap.subtypeVal A))
        ((pathClassSystem.{u, v, w} (R := R)).obj x)
      naturality _ _ _ := (twistedChainComplexMap_naturality _ _).symm }

/-- Pushing forward the generator of a singular simplex of `A` gives the generator of its image. -/
@[simp]
lemma subspacePathChainMap_f_app_pathChainGen {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of ↥A)) _⦋n⦌) :
    ((subspacePathChainMap.{u, v, w} (R := R) A).f n).app _ (pathChainGen _ σ) =
      pathChainGen (𝟭 _)
        ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))).app _ σ) := by
  rw [pathChainGen_def, pathChainGen_def]
  exact twistedChainComplexMap_f_ι_apply (TopCat.ofHom (ContinuousMap.subtypeVal A)) _ n σ _

/-- Under the identification of maps out of path-class chains with cochains, precomposition with
the push-forward from a subspace `A` is the restriction of cochains to `A`. -/
lemma pathChainHomCochain_subspacePathChainMap (L : LocalCoefficientSystem.{u, v, max u v w} R X)
    {n : ℕ} (φ : (pathChainComplex.{u, v, w} (R := R) (𝟭 (FundamentalGroupoid X))).X n ⟶ L) :
    pathChainHomCochain _ L ((subspacePathChainMap A).f n ≫ φ) =
      (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal A)) L).f n
        (pathChainHomCochain (𝟭 _) L φ) := by
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [cochainComplexEval_pathChainHomCochain, NatTrans.comp_app, ModuleCat.comp_apply,
    subspacePathChainMap_f_app_pathChainGen]
  exact ((cochainComplexPullback_eval (TopCat.ofHom (ContinuousMap.subtypeVal A)) L n _ σ).trans
    (cochainComplexEval_pathChainHomCochain _ L φ _)).symm

/-- The cochain of a subspace `A` with values in `L` given by a map from its path-class chains to
`L`, written with `L` restricted to `A`. -/
abbrev subspacePathChainHomCochain (L : LocalCoefficientSystem.{u, v, max u v w} R X) {n : ℕ}
    (φ : (pathChainComplex.{u, v, w} (R := R)
      (FundamentalGroupoid.map (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A))).X n ⟶ L) :
    ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L).cochainComplex.X n :=
  pathChainHomCochain _ L φ

/-- `TauCeti.LocalCoefficientSystem.cochainComplexEval_pathChainHomCochain`, written with `L`
restricted to `A`. -/
private lemma cochainComplexEval_subspacePathChainHomCochain
    (L : LocalCoefficientSystem.{u, v, max u v w} R X) {n : ℕ}
    (φ : (pathChainComplex.{u, v, w} (R := R)
      (FundamentalGroupoid.map (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A))).X n ⟶ L)
    (σ : (TopCat.toSSet.obj (TopCat.of ↥A)) _⦋n⦌) :
    cochainComplexEval _ n σ (subspacePathChainHomCochain A L φ) = φ.app _ (pathChainGen _ σ) :=
  cochainComplexEval_pathChainHomCochain _ L φ σ

end PathChains

section Small

variable {ι : Type*} (U : ι → Set X)

-- The component formula for the map uses the object identification definitionally.
-- Expose it so the two sides of smallPathChainFunctor_map have the same endpoints.
/-- The twisted chains of `X` subordinate to a family `U`, with coefficients in the path-class
systems, as a functor of the end point. -/
@[expose]
def smallPathChainFunctor : FundamentalGroupoid X ⥤ ChainComplex (ModuleCat.{max u v w} R) ℕ where
  obj x := smallTwistedChainComplex.{u, v, max u w} ((pathClassSystem.{u, v, w} (R := R)).obj x) U
  map g := smallTwistedChainComplexCoefficientMap U ((pathClassSystem.{u, v, w} (R := R)).map g)
  map_id x := by
    rw [← cancel_mono (smallTwistedChainComplexι _ U)]
    simp
  map_comp g h := by
    rw [← cancel_mono (smallTwistedChainComplexι _ U)]
    simp

/-- Evaluation at an endpoint gives the small chains with the corresponding path system. -/
@[simp]
lemma smallPathChainFunctor_obj (x : FundamentalGroupoid X) :
    (smallPathChainFunctor.{u, v, w} (R := R) U).obj x =
      smallTwistedChainComplex.{u, v, max u w} ((pathClassSystem.{u, v, w} (R := R)).obj x) U :=
  (rfl)

/-- A path acts by the induced map on coefficients. -/
@[simp]
lemma smallPathChainFunctor_map {x y : FundamentalGroupoid X} (g : x ⟶ y) :
    (smallPathChainFunctor.{u, v, w} (R := R) U).map g =
      smallTwistedChainComplexCoefficientMap.{u, v, max u w} U
        ((pathClassSystem.{u, v, w} (R := R)).map g) :=
  (rfl)

/-- **The small path-class chains**: the complex of functors whose value at `x` is the complex of
twisted chains of `X` subordinate to `U` with coefficients in the path classes ending at `x`. -/
abbrev smallPathChainComplex :
    ChainComplex (FundamentalGroupoid X ⥤ ModuleCat.{max u v w} R) ℕ :=
  (smallPathChainFunctor.{u, v, w} (R := R) U).asHomologicalComplex

/-- The inclusion of the small path-class chains into all path-class chains of `X`. -/
def smallPathChainι :
    smallPathChainComplex.{u, v, w} (R := R) U ⟶
      pathChainComplex.{u, v, w} (R := R) (𝟭 (FundamentalGroupoid X)) :=
  Functor.asHomologicalComplexMap
    { app _ := smallTwistedChainComplexι _ U
      naturality _ _ _ := smallTwistedChainComplexCoefficientMap_ι U _ }

/-- The inclusion of the small path-class chains is a quasi-isomorphism of complexes of functors
exactly when, for every point `x`, the twisted chains subordinate to `U` with coefficients in the
path classes ending at `x` include into all twisted chains by a quasi-isomorphism. -/
theorem quasiIso_smallPathChainι_iff :
    QuasiIso (smallPathChainι.{u, v, w} (R := R) U) ↔
      ∀ x, QuasiIso (smallTwistedChainComplexι.{u, v, max u w}
        ((pathClassSystem.{u, v, w} (R := R)).obj x) U) :=
  Functor.quasiIso_asHomologicalComplexMap_iff _

/-- The projection of the path-class chains of `X` onto the small path-class chains, keeping the
summand of each simplex lying in a member of `U` and killing the summand of every other simplex. -/
def smallPathChainRetraction (n : ℕ) :
    (pathChainComplex.{u, v, w} (R := R) (𝟭 (FundamentalGroupoid X))).X n ⟶
      (smallPathChainComplex.{u, v, w} (R := R) U).X n where
  app x := smallTwistedChainComplexRetraction ((pathClassSystem.{u, v, w} (R := R)).obj x) U n
  naturality _ _ _ := (smallTwistedChainComplexRetraction_naturality _ U _ n).symm

/-- The small path-class chains are a retract of all path-class chains, degreewise. -/
def smallPathChainRetract (n : ℕ) :
    Retract ((smallPathChainComplex.{u, v, w} (R := R) U).X n)
      ((pathChainComplex.{u, v, w} (R := R) (𝟭 (FundamentalGroupoid X))).X n) where
  i := (smallPathChainι U).f n
  r := smallPathChainRetraction U n
  retract := by
    ext x : 2
    exact smallTwistedChainComplexι_f_comp_smallTwistedChainComplexRetraction _ U n

/-- Every term of the small path-class chains is projective. -/
instance projective_smallPathChainComplex_X (n : ℕ) :
    Projective ((smallPathChainComplex.{u, v, w} (R := R) U).X n) :=
  (smallPathChainRetract U n).projective

/-- The projection onto the small path-class chains splits their inclusion. -/
@[reassoc (attr := simp)]
lemma smallPathChainι_f_comp_smallPathChainRetraction (n : ℕ) :
    (smallPathChainι.{u, v, w} (R := R) U).f n ≫ smallPathChainRetraction U n = 𝟙 _ :=
  (smallPathChainRetract U n).retract

section Inclusion

variable {U} {κ : Type*} {V : κ → Set X}
  (h : ∀ x n, smallTwistedChains.{u, v, max u w} ((pathClassSystem.{u, v, w} (R := R)).obj x) U n ≤
    smallTwistedChains.{u, v, max u w} ((pathClassSystem.{u, v, w} (R := R)).obj x) V n)

/-- The inclusion between the small path-class chains of two families when the supports are nested,
for instance when every member of `U` lies in a member of `V`. -/
def smallPathChainInclusion :
    smallPathChainComplex.{u, v, w} (R := R) U ⟶ smallPathChainComplex.{u, v, w} (R := R) V :=
  Functor.asHomologicalComplexMap
    { app x := smallTwistedChainComplexInclusion (h x)
      naturality _ _ _ := (cancel_mono (smallTwistedChainComplexι _ V)).1 (by
        -- The objects of the functor are definitionally the small twisted chain complexes.
        erw [Category.assoc, Category.assoc, smallPathChainFunctor_map,
          smallPathChainFunctor_map, smallTwistedChainComplexInclusion_ι,
          smallTwistedChainComplexCoefficientMap_ι, smallTwistedChainComplexCoefficientMap_ι,
          smallTwistedChainComplexInclusion_ι_assoc]) }

@[simp]
lemma smallPathChainInclusion_f_app (n : ℕ) (x : FundamentalGroupoid X) :
    ((smallPathChainInclusion h).f n).app x =
      (smallTwistedChainComplexInclusion (h x)).f n := (rfl)

@[simp]
lemma smallPathChainInclusion_refl :
    smallPathChainInclusion.{u, v, w} (R := R) (U := U) (V := U)
      (fun _ _ ↦ le_rfl) = 𝟙 _ := by
  unfold smallPathChainInclusion
  rw [← Functor.asHomologicalComplexMap_id]
  congr 1
  apply NatTrans.ext
  funext x
  exact smallTwistedChainComplexInclusion_refl

@[reassoc (attr := simp)]
lemma smallPathChainInclusion_comp {μ : Type*} {W : μ → Set X}
    (k : ∀ x n,
      smallTwistedChains.{u, v, max u w} ((pathClassSystem.{u, v, w} (R := R)).obj x) V n ≤
      smallTwistedChains ((pathClassSystem (R := R)).obj x) W n) :
    smallPathChainInclusion h ≫ smallPathChainInclusion k =
      smallPathChainInclusion (fun x n ↦ (h x n).trans (k x n)) :=
  HomologicalComplex.hom_ext _ _ fun n ↦ NatTrans.ext (funext fun x ↦
    HomologicalComplex.congr_hom (smallTwistedChainComplexInclusion_comp (h x) (k x)) n)

/-- After inclusion into all path-class chains, an inclusion of supports is the original
inclusion. -/
@[reassoc (attr := simp)]
lemma smallPathChainInclusion_smallPathChainι :
    smallPathChainInclusion h ≫ smallPathChainι V = smallPathChainι U :=
  HomologicalComplex.hom_ext _ _ fun n ↦ NatTrans.ext (funext fun x ↦
    HomologicalComplex.congr_hom (smallTwistedChainComplexInclusion_ι (h x)) n)

/-- An inclusion between small path-class chains is a quasi-isomorphism of complexes of functors
exactly when, for every point `x`, it is one on the twisted chains with coefficients in the path
classes ending at `x`. -/
theorem quasiIso_smallPathChainInclusion_iff :
    QuasiIso (smallPathChainInclusion h) ↔
      ∀ x, QuasiIso (smallTwistedChainComplexInclusion (h x)) :=
  Functor.quasiIso_asHomologicalComplexMap_iff _

end Inclusion

/-- The push-forward of the path-class chains of a member `U i` of the family into the small
path-class chains. -/
def subspaceSmallPathChainMap (i : ι) :
    pathChainComplex.{u, v, w} (R := R)
        (FundamentalGroupoid.map (X := TopCat.of ↥(U i)) (ContinuousMap.subtypeVal (U i))) ⟶
      smallPathChainComplex.{u, v, w} (R := R) U :=
  Functor.asHomologicalComplexMap
    { app x := smallTwistedChainComplexLift
        (twistedChainComplexMap (TopCat.ofHom (ContinuousMap.subtypeVal (U i)))
          ((pathClassSystem.{u, v, w} (R := R)).obj x))
        fun n ↦ (range_twistedChainComplexMap_subtypeVal_f _ (U i) n).le.trans
          (smallTwistedChains_mono _ (fun _ : Unit ↦ U i) U (fun _ ↦ i) (fun _ ↦ subset_rfl) n)
      naturality _ x' g := (cancel_mono (smallTwistedChainComplexι
          ((pathClassSystem.{u, v, w} (R := R)).obj x') U)).1 (by
        -- The objects of the functor are definitionally the small twisted chain complexes.
        erw [Category.assoc, Category.assoc, smallPathChainFunctor_map,
          smallTwistedChainComplexCoefficientMap_ι]
        -- The source of the lift is the path-class chain functor at `x`, which is the twisted chain
        -- complex of the pulled-back system only after unfolding the composite functor.
        erw [smallTwistedChainComplexLift_ι, smallTwistedChainComplexLift_ι_assoc]
        exact (twistedChainComplexMap_naturality.{u, v, max u w}
          (TopCat.ofHom (ContinuousMap.subtypeVal (U i)))
          ((pathClassSystem.{u, v, w} (R := R)).map g)).symm) }

/-- The push-forward from `U i` into the small path-class chains, followed by their inclusion, is
the push-forward from `U i` into the path-class chains of `X`. -/
@[reassoc (attr := simp)]
lemma subspaceSmallPathChainMap_smallPathChainι (i : ι) :
    subspaceSmallPathChainMap.{u, v, w} (R := R) U i ≫ smallPathChainι U =
      subspacePathChainMap (U i) :=
  HomologicalComplex.hom_ext _ _ fun n ↦ NatTrans.ext (funext fun _ ↦
    HomologicalComplex.congr_hom (smallTwistedChainComplexLift_ι _ _) n)

end Small

section SmallCochains

variable (L : LocalCoefficientSystem.{u, v, w} R X) (U V : Set X)

/-- The difference of the restrictions `C*(U; L) ⊞ C*(V; L) ⟶ C*(U ∩ V; L)` of cochains with
values in `L`. -/
def mayerVietorisCochainComplexFromBiprod :
    ((pullback (X := TopCat.of ↥U) (ContinuousMap.subtypeVal U)).obj L).cochainComplex ⊞
        ((pullback (X := TopCat.of ↥V) (ContinuousMap.subtypeVal V)).obj L).cochainComplex ⟶
      ((pullback (X := TopCat.of ↥(U ∩ V)) (ContinuousMap.subtypeVal (U ∩ V))).obj
        L).cochainComplex :=
  biprod.desc (subsetCochainComplexPullback L Set.inter_subset_left)
    (-subsetCochainComplexPullback L Set.inter_subset_right)

/-- The difference of the restrictions to `U ∩ V` is the restriction from `U` minus the restriction
from `V`. -/
lemma mayerVietorisCochainComplexFromBiprod_def :
    mayerVietorisCochainComplexFromBiprod L U V =
      biprod.desc (subsetCochainComplexPullback L Set.inter_subset_left)
        (-subsetCochainComplexPullback L Set.inter_subset_right) := (rfl)

/-- The difference of restrictions to `U ∩ V` is surjective, already on the cochains of `U`. -/
instance epi_mayerVietorisCochainComplexFromBiprod :
    Epi (mayerVietorisCochainComplexFromBiprod L U V) :=
  epi_of_epi_fac (biprod.inl_desc _ _)

/-- **The cochains on the simplices subordinate to `{U, V}`**: the pairs of cochains on `U` and on
`V` with values in `L` that agree on `U ∩ V`. -/
def smallCochainComplex : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  kernel (mayerVietorisCochainComplexFromBiprod L U V)

/-- The inclusion of the cochains subordinate to `{U, V}` into the pairs of cochains on `U` and on
`V`. -/
def smallCochainComplexι :
    smallCochainComplex L U V ⟶
      ((pullback (X := TopCat.of ↥U) (ContinuousMap.subtypeVal U)).obj L).cochainComplex ⊞
        ((pullback (X := TopCat.of ↥V) (ContinuousMap.subtypeVal V)).obj L).cochainComplex :=
  kernel.ι _

instance mono_smallCochainComplexι : Mono (smallCochainComplexι L U V) :=
  inferInstanceAs (Mono (kernel.ι _))

/-- A pair of cochains subordinate to `{U, V}` agrees on `U ∩ V`. -/
@[reassoc (attr := simp)]
lemma smallCochainComplexι_mayerVietorisCochainComplexFromBiprod :
    smallCochainComplexι L U V ≫ mayerVietorisCochainComplexFromBiprod L U V = 0 :=
  kernel.condition _

/-- The cochains subordinate to `{U, V}` are the kernel of the difference of the restrictions to
`U ∩ V`: a morphism into the pairs of cochains on `U` and on `V` whose two restrictions to `U ∩ V`
agree factors uniquely through them. -/
def isLimitKernelForkSmallCochainComplexι :
    IsLimit (KernelFork.ofι _ (smallCochainComplexι_mayerVietorisCochainComplexFromBiprod L U V)) :=
  kernelIsKernel _

/-- The cochain sequence `C*_{U,V}(X; L) ⟶ C*(U; L) ⊞ C*(V; L) ⟶ C*(U ∩ V; L)` of a pair of
subsets. -/
abbrev mayerVietorisCochainShortComplex :
    ShortComplex (CochainComplex (ModuleCat.{max v w} R) ℕ) :=
  ShortComplex.mk _ _ (smallCochainComplexι_mayerVietorisCochainComplexFromBiprod L U V)

/-- The cochain sequence `0 ⟶ C*_{U,V}(X; L) ⟶ C*(U; L) ⊞ C*(V; L) ⟶ C*(U ∩ V; L) ⟶ 0` is short
exact. -/
lemma shortExact_mayerVietorisCochainShortComplex :
    (mayerVietorisCochainShortComplex L U V).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)

/-- The restriction of the cochains of `X` to the cochains subordinate to `{U, V}`. -/
def cochainComplexToSmall : L.cochainComplex ⟶ smallCochainComplex L U V :=
  kernel.lift _ (biprod.lift (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L)
    (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) L)) (by
      simp [mayerVietorisCochainComplexFromBiprod])

/-- The restriction to the cochains subordinate to `{U, V}` is the pair of restrictions to `U` and
to `V`. -/
@[reassoc (attr := simp)]
lemma cochainComplexToSmall_smallCochainComplexι :
    cochainComplexToSmall L U V ≫ smallCochainComplexι L U V =
      biprod.lift (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L)
        (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) L) :=
  kernel.lift_ι _ _ _

/-- A singular simplex of `V` whose image in `X` comes from `U` comes from `U ∩ V`. -/
private lemma mem_range_toSSet_map_inter_of_mem_range {n : ℕ}
    {τ : (TopCat.toSSet.obj (TopCat.of ↥V)) _⦋n⦌}
    (h : (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))).app _ τ ∈
      Set.range ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U))).app
        (Opposite.op ⦋n⦌))) :
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))).app _ τ ∈
      Set.range ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U ∩ V)))).app
        (Opposite.op ⦋n⦌)) := by
  have hr (S : Set X) : Set.range (TopCat.ofHom (ContinuousMap.subtypeVal S)) = S :=
    Subtype.range_coe
  have hind (S : Set X) : Topology.IsInducing (TopCat.ofHom (ContinuousMap.subtypeVal S)) :=
    Topology.IsInducing.subtypeVal
  have hτ := ((hind V).mem_range_toSSet_map_app_iff _ _).1 ⟨τ, rfl⟩
  rw [(hind U).mem_range_toSSet_map_app_iff] at h
  rw [(hind (U ∩ V)).mem_range_toSSet_map_app_iff]
  rw [hr] at h hτ ⊢
  exact Set.subset_inter h hτ

/-- A singular simplex of `X` comes from at most one singular simplex of a subset `S`. -/
private lemma injective_toSSet_map_subtypeVal_app (S : Set X) (n : ℕ) :
    Function.Injective
      ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S))).app (Opposite.op ⦋n⦌)) := by
  have : Mono (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S))) :=
    Functor.map_mono _ _
  exact (mono_iff_injective _).1 inferInstance

/-- **Gluing cochains**: a cochain on `U` and a cochain on `V` with values in `L` that agree on
`U ∩ V` are the restrictions of a single cochain of `X`. -/
theorem exists_cochainComplexPullback_eq_and_eq {n : ℕ}
    (a : ((pullback (X := TopCat.of ↥U) (ContinuousMap.subtypeVal U)).obj L).cochainComplex.X n)
    (b : ((pullback (X := TopCat.of ↥V) (ContinuousMap.subtypeVal V)).obj L).cochainComplex.X n)
    (hab : (subsetCochainComplexPullback L Set.inter_subset_left).f n a =
      (subsetCochainComplexPullback L Set.inter_subset_right).f n b) :
    ∃ c : L.cochainComplex.X n,
      (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L).f n c = a ∧
      (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) L).f n c = b := by
  have hU := injective_toSSet_map_subtypeVal_app U n
  have hV := injective_toSSet_map_subtypeVal_app V n
  let c : L.cochainComplex.X n := (cochainComplexXIso L n).inv
    (hU.piExtend (G := fun σ ↦ L.obj (initialVertex σ)) ((cochainComplexXIso _ n).hom a)
      (hV.piExtend (G := fun σ ↦ L.obj (initialVertex σ)) ((cochainComplexXIso _ n).hom b) 0))
  have hcU : (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L).f n c = a := by
    refine cochainComplex_ext _ fun τ ↦ ?_
    rw [cochainComplexPullback_eval, cochainComplexXIso_inv_eval]
    exact (hU.piExtend_apply _ _ τ).trans (cochainComplexXIso_hom_apply _ n a τ)
  have hcV : (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) L).f n c = b := by
    refine cochainComplex_ext _ fun τ ↦ ?_
    rw [cochainComplexPullback_eval, cochainComplexXIso_inv_eval]
    by_cases h : (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))).app _ τ ∈
        Set.range ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U))).app
          (Opposite.op ⦋n⦌))
    · obtain ⟨ρ, hρ⟩ := mem_range_toSSet_map_inter_of_mem_range U V h
      obtain rfl : (TopCat.toSSet.map (TopCat.ofHom
          (ContinuousMap.inclusion Set.inter_subset_right))).app _ ρ = τ := hV hρ
      -- The images of `ρ` in `X` through `V` and through `U` are the same singular simplex, by
      -- definition: both composites are the inclusion of `U ∩ V` into `X`. A rewrite cannot
      -- replace one by the other here, because the type of the value of the dependent function
      -- `piExtend` at a simplex depends on that simplex.
      change hU.piExtend _ _ ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U))).app _
        ((TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left))).app _ ρ)) = _
      refine (hU.piExtend_apply _ _ _).trans ?_
      refine (cochainComplexXIso_hom_apply _ n a _).trans ?_
      exact ((subsetCochainComplexPullback_eval L _ n a ρ).symm.trans
        (congrArg (cochainComplexEval _ n ρ) hab)).trans
          (subsetCochainComplexPullback_eval L _ n b ρ)
    · exact (hU.piExtend_apply_of_notMem _ _ h).trans
        ((hV.piExtend_apply _ _ τ).trans (cochainComplexXIso_hom_apply _ n b τ))
  exact ⟨c, hcU, hcV⟩

/-- Restriction of cochains from `X` to the cochains subordinate to `{U, V}` is surjective in every
degree. -/
theorem cochainComplexToSmall_f_surjective (n : ℕ) :
    Function.Surjective ((cochainComplexToSmall L U V).f n) := by
  intro k
  set a := ((smallCochainComplexι L U V ≫ biprod.fst).f n) k
  set b := ((smallCochainComplexι L U V ≫ biprod.snd).f n) k
  have hab : (subsetCochainComplexPullback L Set.inter_subset_left).f n a =
      (subsetCochainComplexPullback L Set.inter_subset_right).f n b := by
    have h := congrArg (fun f ↦ f.f n k)
      (smallCochainComplexι_mayerVietorisCochainComplexFromBiprod L U V)
    simp only [mayerVietorisCochainComplexFromBiprod, biprod.desc_eq, Preadditive.comp_add,
      Preadditive.comp_neg, HomologicalComplex.add_f_apply, HomologicalComplex.neg_f_apply,
      HomologicalComplex.comp_f, ModuleCat.hom_add, ModuleCat.hom_neg, LinearMap.add_apply,
      LinearMap.neg_apply, ModuleCat.comp_apply, HomologicalComplex.zero_f_apply] at h
    exact sub_eq_zero.1 ((sub_eq_add_neg _ _).trans h)
  obtain ⟨c, hcU, hcV⟩ := exists_cochainComplexPullback_eq_and_eq L U V a b hab
  refine ⟨c, (ModuleCat.mono_iff_injective ((smallCochainComplexι L U V).f n)).1 inferInstance ?_⟩
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    cochainComplexToSmall_smallCochainComplexι, HomologicalComplex.biprod_lift_f_apply, hcU, hcV]
  exact HomologicalComplex.biprod_inl_fst_add_inr_snd_f_apply _

end SmallCochains

section QuasiIso

variable {ι : Type*} {U : ι → Set X}

/-- A map out of the small path-class chains vanishes as soon as it vanishes on the push-forwards
of the path-class chains of every member of the family. -/
lemma smallPathChainComplex_X_hom_eq_zero_of_subspace {n : ℕ}
    {M : FundamentalGroupoid X ⥤ ModuleCat.{max u v w} R}
    {φ : (smallPathChainComplex.{u, v, w} (R := R) U).X n ⟶ M}
    (h : ∀ i, (subspaceSmallPathChainMap.{u, v, w} (R := R) U i).f n ≫ φ = 0) : φ = 0 := by
  ext x : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  -- Every small chain is the projection of its inclusion, and the inclusion is a sum of chains
  -- pushed forward from the members of the family.
  have hr (y : ((smallPathChainComplex.{u, v, w} (R := R) U).X n).obj x) :
      (smallPathChainRetraction U n).app x (((smallPathChainι U).f n).app x y) = y :=
    congrArg (fun f ↦ f.app x y) (smallPathChainRetract U n).retract
  have key : smallTwistedChains ((pathClassSystem.{u, v, w} (R := R)).obj x) U n ≤
      LinearMap.ker ((smallPathChainRetraction U n).app x ≫ φ.app x).hom := by
    rw [smallTwistedChains_eq_iSup]
    refine iSup_le fun i ↦ ?_
    rw [← range_twistedChainComplexMap_subtypeVal_f]
    rintro _ ⟨a, rfl⟩
    have e : ((smallPathChainι U).f n).app x (((subspaceSmallPathChainMap U i).f n).app x a) =
        ((subspacePathChainMap (U i)).f n).app x a :=
      congrArg (fun f ↦ (f.f n).app x a) (subspaceSmallPathChainMap_smallPathChainι U i)
    have e' : φ.app x (((subspaceSmallPathChainMap U i).f n).app x a) = 0 :=
      congrArg (fun f ↦ f.app x a) (h i)
    -- Membership in the kernel of a composite, with the twisted chain of `a` read as its
    -- push-forward in the path-class chains. `LinearMap.mem_ker` does not apply directly: the
    -- terms of the path-class chains are the twisted chain modules only after unfolding
    -- `twistedChainComplex`, which this module cannot see through.
    change φ.app x ((smallPathChainRetraction U n).app x
      (((subspacePathChainMap (U i)).f n).app x a)) = 0
    rw [← e, hr, e']
  have hmem : ((smallTwistedChainComplexι ((pathClassSystem.{u, v, w} (R := R)).obj x) U).f n) z ∈
      smallTwistedChains ((pathClassSystem.{u, v, w} (R := R)).obj x) U n := by
    rw [← range_smallTwistedChainComplexι_f]
    exact LinearMap.mem_range_self _ z
  have hz := key hmem
  -- As above, read membership in the kernel as the vanishing of the composite on the inclusion.
  change φ.app x ((smallPathChainRetraction U n).app x (((smallPathChainι U).f n).app x z)) = 0
    at hz
  rw [hr] at hz
  rw [NatTrans.app_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  exact hz

/-- Pushing the generator of a simplex `τ` of a member `U i` forward into the small path-class
chains gives the small chain whose underlying chain is the generator of the image of `τ`. -/
lemma smallPathChainι_f_app_subspaceSmallPathChainMap_f_app_pathChainGen (i : ι) {n : ℕ}
    (τ : (TopCat.toSSet.obj (TopCat.of ↥(U i))) _⦋n⦌) :
    ((smallPathChainι.{u, v, w} (R := R) U).f n).app _
        (((subspaceSmallPathChainMap U i).f n).app _ (pathChainGen _ τ)) =
      pathChainGen (𝟭 _)
        ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U i)))).app _ τ) :=
  (congrArg (fun f : pathChainComplex.{u, v, w} (R := R) _ ⟶ _ ↦ (f.f n).app _ (pathChainGen _ τ))
    (subspaceSmallPathChainMap_smallPathChainι U i)).trans
      (subspacePathChainMap_f_app_pathChainGen (U i) τ)

/-- The cochains on two members `U i` and `U j` read off a map out of the small path-class chains
agree on the simplices of `U i ∩ U j`. -/
lemma subsetCochainComplexPullback_pathChainHomCochain_eq
    (L : LocalCoefficientSystem.{u, v, max u v w} R X) {i j : ι} {n : ℕ}
    (φ : (smallPathChainComplex.{u, v, w} (R := R) U).X n ⟶ L) :
    (subsetCochainComplexPullback L (Set.inter_subset_left (s := U i) (t := U j))).f n
        (subspacePathChainHomCochain (U i) L ((subspaceSmallPathChainMap U i).f n ≫ φ)) =
      (subsetCochainComplexPullback L Set.inter_subset_right).f n
        (subspacePathChainHomCochain (U j) L ((subspaceSmallPathChainMap U j).f n ≫ φ)) := by
  refine cochainComplex_ext _ fun ρ ↦ ?_
  rw [subsetCochainComplexPullback_eval, subsetCochainComplexPullback_eval,
    cochainComplexEval_subspacePathChainHomCochain, cochainComplexEval_subspacePathChainHomCochain]
  refine congrArg (fun z ↦ φ.app _ z) ((ModuleCat.mono_iff_injective _).1 (inferInstance :
    Mono ((smallTwistedChainComplexι ((pathClassSystem.{u, v, w} (R := R)).obj _) U).f n)) ?_)
  -- Both are the generator of the image of `ρ` in `X`.
  exact (smallPathChainι_f_app_subspaceSmallPathChainMap_f_app_pathChainGen i
    ((TopCat.toSSet.map (TopCat.ofHom
      (ContinuousMap.inclusion Set.inter_subset_left))).app _ ρ)).trans
        (smallPathChainι_f_app_subspaceSmallPathChainMap_f_app_pathChainGen j
          ((TopCat.toSSet.map (TopCat.ofHom
            (ContinuousMap.inclusion Set.inter_subset_right))).app _ ρ)).symm

/-- Restricting a map out of the path-class chains of `X` to the small path-class chains and reading
it on a member `U i` is restricting its cochain to `U i`. -/
lemma pathChainHomCochain_smallPathChainι_subspaceSmallPathChainMap
    (L : LocalCoefficientSystem.{u, v, max u v w} R X) (i : ι) {n : ℕ}
    (φ : (pathChainComplex.{u, v, w} (R := R) (𝟭 (FundamentalGroupoid X))).X n ⟶ L) :
    subspacePathChainHomCochain (U i) L
        ((subspaceSmallPathChainMap U i).f n ≫ (smallPathChainι U).f n ≫ φ) =
      (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L).f n
        (pathChainHomCochain (𝟭 _) L φ) := by
  rw [← Category.assoc, ← HomologicalComplex.comp_f, subspaceSmallPathChainMap_smallPathChainι]
  exact pathChainHomCochain_subspacePathChainMap _ L φ

end QuasiIso

section SmallCochainsQuasiIso

variable (L : LocalCoefficientSystem.{u, v, max u v w} R X) (U V : Set X)

/-- The family `(U, V)` indexed by `Bool`. -/
private abbrev pairFamily (U V : Set X) : Bool → Set X :=
  fun b ↦ Bool.rec (motive := fun _ ↦ Set X) U V b

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

/-- `TauCeti.LocalCoefficientSystem.pathChainLinearYonedaObjIso` for the identity of the
fundamental groupoid of `X`, with source written through the functor `Hom(-, L)` and target the
cochains of `X` with values in `L`. -/
private def pathChainHomIsoX :
    (TauCeti.ChainComplex.linearYonedaFunctor ℤ L).obj
        (Opposite.op (pathChainComplex.{u, v, w} (R := R) (𝟭 (FundamentalGroupoid X)))) ≅
      (forgetCochains R).obj L.cochainComplex :=
  pathChainLinearYonedaObjIso (𝟭 _) L

/-- `TauCeti.LocalCoefficientSystem.pathChainHomIsoX` sends a map to its cochain of values on
generators. -/
private lemma pathChainHomIsoX_hom_f_apply (n : ℕ)
    (φ : ((TauCeti.ChainComplex.linearYonedaFunctor ℤ L).obj
      (Opposite.op (pathChainComplex.{u, v, w} (R := R) (𝟭 (FundamentalGroupoid X))))).X n) :
    (pathChainHomIsoX L).hom.f n φ = pathChainHomCochain (𝟭 _) L φ :=
  pathChainLinearYonedaObjIso_hom_f_apply (𝟭 _) L n φ

/-- `TauCeti.LocalCoefficientSystem.pathChainLinearYonedaObjIso` for a subspace `A`, with source
written through the functor `Hom(-, L)` and target written with `L` restricted to `A`. -/
private def pathChainHomIsoSubspace (A : Set X) :
    (TauCeti.ChainComplex.linearYonedaFunctor ℤ L).obj (Opposite.op (pathChainComplex.{u, v, w}
        (R := R) (FundamentalGroupoid.map (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)))) ≅
      (forgetCochains R).obj
        ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L).cochainComplex :=
  pathChainLinearYonedaObjIso _ L

private lemma pathChainHomIsoSubspace_hom_f_apply (A : Set X) (n : ℕ)
    (φ : ((TauCeti.ChainComplex.linearYonedaFunctor ℤ L).obj (Opposite.op
      (pathChainComplex.{u, v, w} (R := R)
        (FundamentalGroupoid.map (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A))))).X n) :
    (pathChainHomIsoSubspace L A).hom.f n φ = subspacePathChainHomCochain A L φ :=
  pathChainLinearYonedaObjIso_hom_f_apply _ L n φ

/-- Maps out of the small path-class chains of `{U, V}`, read through the push-forwards from `U`
and from `V` as pairs of cochains on `U` and on `V`. -/
private def smallPathChainHomToBiprod :
    (TauCeti.ChainComplex.linearYonedaFunctor ℤ L).obj
        (Opposite.op (smallPathChainComplex.{u, v, w} (R := R) (pairFamily U V))) ⟶
      (forgetCochains R).obj
          ((pullback (X := TopCat.of ↥U) (ContinuousMap.subtypeVal U)).obj L).cochainComplex ⊞
        (forgetCochains R).obj
          ((pullback (X := TopCat.of ↥V) (ContinuousMap.subtypeVal V)).obj L).cochainComplex :=
  biprod.lift
    ((TauCeti.ChainComplex.linearYonedaFunctor ℤ L).map
        (subspaceSmallPathChainMap (pairFamily U V) false).op ≫
      (pathChainHomIsoSubspace L U).hom)
    ((TauCeti.ChainComplex.linearYonedaFunctor ℤ L).map
        (subspaceSmallPathChainMap (pairFamily U V) true).op ≫
      (pathChainHomIsoSubspace L V).hom)

/-- A map out of the small path-class chains gives a pair of cochains agreeing on `U ∩ V`. -/
private lemma smallPathChainHomToBiprod_comp_eq_zero :
    smallPathChainHomToBiprod L U V ≫
        ((forgetCochains R).mapBiprod _ _).inv ≫
          (forgetCochains R).map (mayerVietorisCochainComplexFromBiprod L U V) = 0 := by
  have h : ((forgetCochains R).mapBiprod _ _).inv ≫
      (forgetCochains R).map (mayerVietorisCochainComplexFromBiprod L U V) =
        biprod.desc ((forgetCochains R).map (subsetCochainComplexPullback L Set.inter_subset_left))
          (-(forgetCochains R).map (subsetCochainComplexPullback L Set.inter_subset_right)) := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;>
      simp [mayerVietorisCochainComplexFromBiprod, ← Functor.map_comp]
  rw [h, smallPathChainHomToBiprod, biprod.lift_desc, Preadditive.comp_neg, add_neg_eq_zero]
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
  exact (congrArg (fun c ↦ (subsetCochainComplexPullback L
      (Set.inter_subset_left (s := U) (t := V))).f n c)
    (pathChainHomIsoSubspace_hom_f_apply L U n _)).trans
      ((subsetCochainComplexPullback_pathChainHomCochain_eq
        (U := pairFamily U V) L (i := false) (j := true) _).trans
        (congrArg (fun c ↦ (subsetCochainComplexPullback L
          (Set.inter_subset_right (s := U) (t := V))).f n c)
          (pathChainHomIsoSubspace_hom_f_apply L V n _)).symm)

/-- The comparison of the maps out of the small path-class chains of `{U, V}` with the cochains
subordinate to `{U, V}`. -/
private def smallPathChainHomToSmall :
    (TauCeti.ChainComplex.linearYonedaFunctor ℤ L).obj
        (Opposite.op (smallPathChainComplex.{u, v, w} (R := R) (pairFamily U V))) ⟶
      (forgetCochains R).obj (smallCochainComplex L U V) :=
  (KernelFork.IsLimit.lift' (KernelFork.mapIsLimit _
    (kernelIsKernel (mayerVietorisCochainComplexFromBiprod L U V)) (forgetCochains R))
    (smallPathChainHomToBiprod L U V ≫ ((forgetCochains R).mapBiprod _ _).inv)
    (by rw [Category.assoc]
        exact smallPathChainHomToBiprod_comp_eq_zero L U V)).val

private lemma smallPathChainHomToSmall_comp :
    smallPathChainHomToSmall L U V ≫ (forgetCochains R).map (smallCochainComplexι L U V) =
      smallPathChainHomToBiprod L U V ≫ ((forgetCochains R).mapBiprod _ _).inv :=
  (KernelFork.IsLimit.lift' (KernelFork.mapIsLimit _
    (kernelIsKernel (mayerVietorisCochainComplexFromBiprod L U V)) (forgetCochains R))
    (smallPathChainHomToBiprod L U V ≫ ((forgetCochains R).mapBiprod _ _).inv) _).property

/-- Restricting a map out of the path-class chains of `X` to the small path-class chains and reading
its cochain on a member of `{U, V}` is restricting its cochain to that member. -/
private lemma linearYonedaFunctor_map_smallPathChainι_subspaceSmallPathChainMap (b : Bool) :
    (TauCeti.ChainComplex.linearYonedaFunctor ℤ L).map (smallPathChainι (pairFamily U V)).op ≫
        (TauCeti.ChainComplex.linearYonedaFunctor ℤ L).map
          (subspaceSmallPathChainMap (pairFamily U V) b).op ≫
            (pathChainHomIsoSubspace L (pairFamily U V b)).hom =
      (pathChainHomIsoX L).hom ≫ (forgetCochains R).map (cochainComplexPullback
        (TopCat.ofHom (ContinuousMap.subtypeVal (pairFamily U V b))) L) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
  exact (pathChainHomIsoSubspace_hom_f_apply L (pairFamily U V b) n _).trans
    ((pathChainHomCochain_smallPathChainι_subspaceSmallPathChainMap (U := pairFamily U V) L b
      φ).trans (congrArg ((cochainComplexPullback (TopCat.ofHom
        (ContinuousMap.subtypeVal (pairFamily U V b))) L).f n)
          (pathChainHomIsoX_hom_f_apply L n φ).symm))

/-- The comparison with the cochains subordinate to `{U, V}` is compatible with the restriction of
cochains from `X`. -/
private lemma linearYonedaFunctor_map_smallPathChainι_comp_smallPathChainHomToSmall :
    (TauCeti.ChainComplex.linearYonedaFunctor ℤ L).map (smallPathChainι (pairFamily U V)).op ≫
        smallPathChainHomToSmall L U V =
      (pathChainHomIsoX L).hom ≫ (forgetCochains R).map (cochainComplexToSmall L U V) := by
  rw [← cancel_mono ((forgetCochains R).map (smallCochainComplexι L U V)), Category.assoc,
    smallPathChainHomToSmall_comp, Category.assoc, ← Functor.map_comp,
    cochainComplexToSmall_smallCochainComplexι,
    ← cancel_mono ((forgetCochains R).mapBiprod _ _).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Category.assoc, Functor.mapBiprod_hom,
    smallPathChainHomToBiprod]
  refine biprod.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, biprod.lift_fst, Category.assoc, Category.assoc, biprod.lift_fst,
      ← Functor.map_comp]
    exact (linearYonedaFunctor_map_smallPathChainι_subspaceSmallPathChainMap L U V false).trans
      (congrArg (fun g ↦ (pathChainHomIsoX L).hom ≫ (forgetCochains R).map g)
        (biprod.lift_fst _ _)).symm
  · rw [Category.assoc, biprod.lift_snd, Category.assoc, Category.assoc, biprod.lift_snd,
      ← Functor.map_comp]
    exact (linearYonedaFunctor_map_smallPathChainι_subspaceSmallPathChainMap L U V true).trans
      (congrArg (fun g ↦ (pathChainHomIsoX L).hom ≫ (forgetCochains R).map g)
        (biprod.lift_snd _ _)).symm

/-- A map out of the small path-class chains of `{U, V}` whose cochains on `U` and on `V` vanish
is zero. -/
private lemma eq_zero_of_smallPathChainHomToBiprod_f_apply_eq_zero {n : ℕ}
    (φ : ((TauCeti.ChainComplex.linearYonedaFunctor ℤ L).obj
      (Opposite.op (smallPathChainComplex.{u, v, w} (R := R) (pairFamily U V)))).X n)
    (h : (smallPathChainHomToBiprod L U V).f n φ = 0) : φ = 0 := by
  have hinj (A : Set X) (x) (hx : (pathChainHomIsoSubspace L A).hom.f n x = 0) : x = 0 := by
    have := congrArg (fun g ↦ g.f n x) (pathChainHomIsoSubspace L A).hom_inv_id
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, HomologicalComplex.id_f,
      ModuleCat.id_apply, hx, map_zero] at this
    exact this.symm
  have h₁ := congrArg (fun g ↦ g.f n φ)
    (show smallPathChainHomToBiprod L U V ≫ biprod.fst = _ from biprod.lift_fst _ _)
  have h₂ := congrArg (fun g ↦ g.f n φ)
    (show smallPathChainHomToBiprod L U V ≫ biprod.snd = _ from biprod.lift_snd _ _)
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, h, map_zero] at h₁ h₂
  refine smallPathChainComplex_X_hom_eq_zero_of_subspace (U := pairFamily U V) fun b ↦ ?_
  cases b
  exacts [hinj U _ h₁.symm, hinj V _ h₂.symm]

/-- The comparison of the maps out of the small path-class chains of `{U, V}` with the cochains
subordinate to `{U, V}` is an isomorphism: injective since the small path-class chains are sums
of chains pushed forward from `U` and from `V`, and surjective since every cochain subordinate to
`{U, V}` is a restriction of a cochain of `X`. -/
private lemma isIso_smallPathChainHomToSmall : IsIso (smallPathChainHomToSmall L U V) := by
  suffices h : ∀ n, IsIso ((smallPathChainHomToSmall L U V).f n) from
    HomologicalComplex.Hom.isIso_of_components _
  refine fun n ↦ (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun k ↦ ?_⟩
  · refine (injective_iff_map_eq_zero ((smallPathChainHomToSmall L U V).f n).hom).2 fun φ hφ ↦
      eq_zero_of_smallPathChainHomToBiprod_f_apply_eq_zero L U V φ ?_
    have e := congrArg (fun g : (TauCeti.ChainComplex.linearYonedaFunctor ℤ L).obj _ ⟶ _ ↦
      (g.f n).hom φ) ((Iso.eq_comp_inv _).1 (smallPathChainHomToSmall_comp L U V))
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at e
    rw [← e, hφ, map_zero, map_zero]
  · obtain ⟨c, rfl⟩ := cochainComplexToSmall_f_surjective L U V n k
    refine ⟨((TauCeti.ChainComplex.linearYonedaFunctor ℤ L).map
      (smallPathChainι (pairFamily U V)).op).f n ((pathChainHomIsoX L).inv.f n c), ?_⟩
    have e := congrArg (fun g ↦ g.f n ((pathChainHomIsoX L).inv.f n c))
      (linearYonedaFunctor_map_smallPathChainι_comp_smallPathChainHomToSmall L U V)
    have e' := congrArg (fun g ↦ g.f n c) (pathChainHomIsoX L).inv_hom_id
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      HomologicalComplex.id_f, ModuleCat.hom_id] at e e'
    rw [e]
    exact congrArg (fun x ↦ ((forgetCochains R).map (cochainComplexToSmall L U V)).f n x) e'

variable {U V} in
/-- **Excisive couples compute cohomology with local coefficients.** Let `U` and `V` be subsets of
`X` such that, for every point `x`, the twisted chains supported on the singular simplices lying in
`U` or in `V`, with coefficients in the path-class system ending at `x`, include into the twisted
singular chains of `X` by a quasi-isomorphism. Then restricting cochains with values in `L` to the
cochains subordinate to `{U, V}` is a quasi-isomorphism, for every local system `L`. The sets need
not be open. -/
theorem quasiIso_cochainComplexToSmall_of_quasiIso
    (h : ∀ x, QuasiIso (smallTwistedChainComplexι.{u, v, max u w}
      ((pathClassSystem.{u, v, w} (R := R)).obj x) (Bool.rec U V))) :
    QuasiIso (cochainComplexToSmall L U V) := by
  have : QuasiIso (smallPathChainι.{u, v, w} (R := R) (pairFamily U V)) :=
    (quasiIso_smallPathChainι_iff _).2 h
  have := ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective
    (smallPathChainι.{u, v, w} (R := R) (pairFamily U V)) ℤ L
  have := isIso_smallPathChainHomToSmall L U V
  have e : (forgetCochains R).map (cochainComplexToSmall L U V) = (pathChainHomIsoX L).inv ≫
      (TauCeti.ChainComplex.linearYonedaFunctor ℤ L).map (smallPathChainι (pairFamily U V)).op ≫
        smallPathChainHomToSmall L U V := by
    rw [linearYonedaFunctor_map_smallPathChainι_comp_smallPathChainHomToSmall,
      Iso.inv_hom_id_assoc]
  have : QuasiIso ((forgetCochains R).map (cochainComplexToSmall L U V)) := by
    rw [e]
    infer_instance
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (ModuleCat.restrictScalars (algebraMap ℤ R))).1 this

variable {U V} in
/-- **The small-cochain theorem with local coefficients**: for an open cover of `X` by `U` and `V`,
restricting cochains with values in `L` to the cochains subordinate to `{U, V}` is a
quasi-isomorphism. -/
theorem quasiIso_cochainComplexToSmall (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) : QuasiIso (cochainComplexToSmall L U V) :=
  quasiIso_cochainComplexToSmall_of_quasiIso.{u, v, w} L fun _ ↦
    quasiIso_smallTwistedChainComplexι_bool _ hU hV hUV

end SmallCochainsQuasiIso

section MayerVietorisMaps

variable (L : LocalCoefficientSystem.{u, v, w} R X) (U V : Set X)

/-- The map `Hⁿ(X; L) ⟶ Hⁿ(U; L) ⊞ Hⁿ(V; L)` of the Mayer–Vietoris sequence: the restrictions to
`U` and to `V`. -/
def directMayerVietorisToBiprod (n : ℕ) :
    L.cohomology n ⟶
      ((pullback (X := TopCat.of ↥U) (ContinuousMap.subtypeVal U)).obj L).cohomology n ⊞
        ((pullback (X := TopCat.of ↥V) (ContinuousMap.subtypeVal V)).obj L).cohomology n :=
  biprod.lift (cohomologyPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L n)
    (cohomologyPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) L n)

/-- The map `Hⁿ(U; L) ⊞ Hⁿ(V; L) ⟶ Hⁿ(U ∩ V; L)` of the Mayer–Vietoris sequence: the difference of
the restrictions to `U ∩ V`. -/
def directMayerVietorisFromBiprod (n : ℕ) :
    ((pullback (X := TopCat.of ↥U) (ContinuousMap.subtypeVal U)).obj L).cohomology n ⊞
        ((pullback (X := TopCat.of ↥V) (ContinuousMap.subtypeVal V)).obj L).cohomology n ⟶
      ((pullback (X := TopCat.of ↥(U ∩ V)) (ContinuousMap.subtypeVal (U ∩ V))).obj
        L).cohomology n :=
  biprod.desc
    (HomologicalComplex.homologyMap (subsetCochainComplexPullback L Set.inter_subset_left) n)
    (-HomologicalComplex.homologyMap (subsetCochainComplexPullback L Set.inter_subset_right) n)

/-- The restrictions of a class of `X` to `U` and to `V` agree on `U ∩ V`. -/
@[reassoc (attr := simp)]
lemma directMayerVietorisToBiprod_fromBiprod (n : ℕ) :
    directMayerVietorisToBiprod L U V n ≫ directMayerVietorisFromBiprod L U V n = 0 := by
  rw [directMayerVietorisToBiprod, directMayerVietorisFromBiprod, cohomologyPullback_eq,
    cohomologyPullback_eq, ← HomologicalComplex.homologyMap_neg]
  refine HomologicalComplex.biprod_lift_homologyMap_comp_desc_homologyMap ?_ n
  rw [← cochainComplexToSmall_smallCochainComplexι, Category.assoc,
    ← mayerVietorisCochainComplexFromBiprod,
    smallCochainComplexι_mayerVietorisCochainComplexFromBiprod, comp_zero]

end MayerVietorisMaps

section MayerVietorisSequence

variable (L : LocalCoefficientSystem.{u, v, max u v w} R X) {U V : Set X}
  (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

/-- The cohomology of `X` is the cohomology of the cochains subordinate to an open cover
`{U, V}`. -/
private def cohomologySmallIso (n : ℕ) :
    L.cohomology n ≅ (smallCochainComplex L U V).homology n :=
  have := quasiIso_cochainComplexToSmall L hU hV hUV
  asIso (HomologicalComplex.homologyMap (cochainComplexToSmall L U V) n)

private lemma cohomologySmallIso_hom (n : ℕ) :
    (cohomologySmallIso L hU hV hUV n).hom =
      HomologicalComplex.homologyMap (cochainComplexToSmall L U V) n := (rfl)

/-- The **Mayer–Vietoris connecting morphism** `Hⁿ(U ∩ V; L) ⟶ Hᵐ(X; L)`, `n + 1 = m`, for an open
cover of `X` by `U` and `V`: the connecting morphism of the short exact sequence of cochains
subordinate to the cover, on `U` and `V`, and on `U ∩ V`, with the cohomology of the cochains
subordinate to the cover identified with that of `X`. -/
def directMayerVietorisδ (n m : ℕ) (h : n + 1 = m := by lia) :
    ((pullback (X := TopCat.of ↥(U ∩ V)) (ContinuousMap.subtypeVal (U ∩ V))).obj
      L).cohomology n ⟶ L.cohomology m :=
  (shortExact_mayerVietorisCochainShortComplex L U V).δ n m h ≫
    (cohomologySmallIso L hU hV hUV m).inv

/-- The connecting morphism vanishes on differences of restrictions. -/
@[reassoc (attr := simp)]
lemma directMayerVietorisFromBiprod_δ (n m : ℕ) (h : n + 1 = m := by lia) :
    directMayerVietorisFromBiprod L U V n ≫ directMayerVietorisδ L hU hV hUV n m h = 0 := by
  rw [directMayerVietorisδ, ← cancel_epi (HomologicalComplex.homologyBiprodIso _ _ n).hom,
    comp_zero, directMayerVietorisFromBiprod, ← HomologicalComplex.homologyMap_neg,
    HomologicalComplex.homologyBiprodIso_hom_comp_biprod_desc_homologyMap_assoc,
    ← mayerVietorisCochainComplexFromBiprod,
    (shortExact_mayerVietorisCochainShortComplex L U V).comp_δ_assoc, zero_comp]

private lemma cohomologySmallIso_inv_comp_directMayerVietorisToBiprod (n : ℕ) :
    (cohomologySmallIso L hU hV hUV n).inv ≫ directMayerVietorisToBiprod L U V n =
      HomologicalComplex.homologyMap (smallCochainComplexι L U V) n ≫
        (HomologicalComplex.homologyBiprodIso _ _ n).hom := by
  rw [Iso.inv_comp_eq, cohomologySmallIso_hom, ← Category.assoc,
    ← HomologicalComplex.homologyMap_comp, cochainComplexToSmall_smallCochainComplexι,
    directMayerVietorisToBiprod, cohomologyPullback_eq, cohomologyPullback_eq]
  exact (HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom n).symm

/-- The image of the connecting morphism restricts to zero on `U` and on `V`. -/
@[reassoc (attr := simp)]
lemma directMayerVietorisδ_toBiprod (n m : ℕ) (h : n + 1 = m := by lia) :
    directMayerVietorisδ L hU hV hUV n m h ≫ directMayerVietorisToBiprod L U V m = 0 := by
  rw [directMayerVietorisδ, Category.assoc,
    cohomologySmallIso_inv_comp_directMayerVietorisToBiprod,
    (shortExact_mayerVietorisCochainShortComplex L U V).δ_comp_assoc, zero_comp]

/-- **Exactness of the Mayer–Vietoris sequence with local coefficients at `Hᵐ(X; L)`.** -/
lemma directMayerVietoris_exact₁ (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (directMayerVietorisδ_toBiprod L hU hV hUV n m h)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    ((shortExact_mayerVietorisCochainShortComplex L U V).homology_exact₁ n m h)
  exact ShortComplex.isoMk (Iso.refl _) (cohomologySmallIso L hU hV hUV m).symm
    (HomologicalComplex.homologyBiprodIso _ _ m)
    (by dsimp only [Iso.refl_hom, Iso.symm_hom]
        rw [Category.id_comp, directMayerVietorisδ])
    (cohomologySmallIso_inv_comp_directMayerVietorisToBiprod L hU hV hUV m)

include hU hV hUV in
/-- **Exactness of the Mayer–Vietoris sequence with local coefficients at
`Hⁿ(U; L) ⊞ Hⁿ(V; L)`.** -/
lemma directMayerVietoris_exact₂ (n : ℕ) :
    (ShortComplex.mk _ _ (directMayerVietorisToBiprod_fromBiprod L U V n)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    ((shortExact_mayerVietorisCochainShortComplex L U V).homology_exact₂ n)
  exact ShortComplex.isoMk (cohomologySmallIso L hU hV hUV n).symm
    (HomologicalComplex.homologyBiprodIso _ _ n) (Iso.refl _)
    (cohomologySmallIso_inv_comp_directMayerVietorisToBiprod L hU hV hUV n)
    (by dsimp only [Iso.refl_hom]
        rw [Category.comp_id, directMayerVietorisFromBiprod,
          ← HomologicalComplex.homologyMap_neg,
          HomologicalComplex.homologyBiprodIso_hom_comp_biprod_desc_homologyMap,
          mayerVietorisCochainComplexFromBiprod])

/-- **Exactness of the Mayer–Vietoris sequence with local coefficients at `Hⁿ(U ∩ V; L)`.** -/
lemma directMayerVietoris_exact₃ (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (directMayerVietorisFromBiprod_δ L hU hV hUV n m h)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    ((shortExact_mayerVietorisCochainShortComplex L U V).homology_exact₃ n m h)
  exact ShortComplex.isoMk (HomologicalComplex.homologyBiprodIso _ _ n) (Iso.refl _)
    (cohomologySmallIso L hU hV hUV m).symm
    (by dsimp only [Iso.refl_hom]
        rw [Category.comp_id, directMayerVietorisFromBiprod,
          ← HomologicalComplex.homologyMap_neg,
          HomologicalComplex.homologyBiprodIso_hom_comp_biprod_desc_homologyMap,
          mayerVietorisCochainComplexFromBiprod])
    (by dsimp only [Iso.refl_hom, Iso.symm_hom]
        rw [Category.id_comp, directMayerVietorisδ])

end MayerVietorisSequence

end TauCeti.LocalCoefficientSystem
