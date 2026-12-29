/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Classification
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Pullback
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Tensor
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.GroupCocycle
public import TauCeti.Geometry.Manifold.SmoothGoodCover.Exponential
public import TauCeti.Geometry.Manifold.SmoothGoodCover.SingularCohomology
public import TauCeti.Topology.Sheaves.Cech.Pullback
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.Pullback.Atlas

/-!
# Principal circle bundles on a smooth good cover are classified by Čech `H²(C; ℤ_M)`

Let `C` be a smooth good cover of a manifold `M` (`TauCeti.SmoothGoodCover`). A smooth principal
`Circle`-bundle with trivializations over the members of `C` has a smooth transition cocycle
(`TauCeti.isContMDiffGroupCocycle_coordChange`), whose class in the nonabelian Čech `H¹` of `C`
(`TauCeti.NonabelianCechH1`) determines the bundle up to smooth equivariant isomorphism
(`TauCeti.NonabelianCechH1.mk_coordChange_eq_mk_coordChange_iff_exists_equivariant`). This file
reads that class in integral Čech cohomology, as in the classical description of the first Chern
class of a circle bundle by its transition functions.

**The transition class.** Since `Circle` is commutative, the nonabelian Čech `H¹` of `C` is the
degree one Čech cohomology `H¹(C; C^∞(-, Circle))` of the sheaf of smooth circle-valued functions
(`TauCeti.NonabelianCechH1.smoothCechHomologyEquiv`). The exponential sequence
`0 → ℤ_M → C^∞(-, ℝ) → C^∞(-, Circle) → 0`, with second map `f ↦ exp (2π i f)`, is short exact on
the Čech complexes of `C` (`TauCeti.SmoothGoodCover.`
`shortExact_cechComplex_circleExponentialShortComplex`), and its connecting map carries
`H¹(C; C^∞(-, Circle))` to `H²(C; ℤ_M)`, the degree two Čech cohomology of `C` with coefficients in
the locally constant integer-valued functions. The composite is the **transition class**
`TauCeti.SmoothGoodCover.transitionClass`. Connecting maps are computed by lifting cochains
(`CategoryTheory.ShortComplex.ShortExact.δ_apply`), so on representatives this is the classical
recipe: lift each `g i j` on the contractible overlap to a smooth real function `f i j` with
`g i j = exp (2π i f i j)`; then `f j k - f i k + f i j` is a locally constant integer-valued Čech
`2`-cocycle, whose class is the transition class.

**Additivity.** The nonabelian Čech `H¹` of `C` with coefficients in `Circle` is a commutative
group under the pointwise product of cocycles (`TauCeti.NonabelianCechH1.instCommGroup`): the
product of the transition cocycles of two principal circle bundles trivialized over `C` is the
transition cocycle of their tensor product, the inverse is that of the dual bundle, and the unit is
that of the trivial bundle. Both maps composing the transition class are additive, so the
transition class is a group homomorphism (`TauCeti.SmoothGoodCover.transitionClassHom`): tensor
product, dual and trivial bundle give sum, negation and zero in `H²(C; ℤ_M)`
(`TauCeti.SmoothGoodCover.transitionClass_mul`, `TauCeti.SmoothGoodCover.transitionClass_inv`,
`TauCeti.SmoothGoodCover.transitionClass_one`), and a tensor power gives a multiple
(`TauCeti.SmoothGoodCover.transitionClass_zpow`). For the bundles themselves, the transition class
of the tensor product `P ⊗ Q` (`TauCeti.PrincipalBundle.Tensor`) is the sum of those of `P` and `Q`
(`TauCeti.SmoothGoodCover.transitionClass_mk_coordChange_tensor`), and that of the inverse bundle
`P⁻¹` (`TauCeti.PrincipalBundle.Inverse`) is the negative of that of `P`
(`TauCeti.SmoothGoodCover.transitionClass_mk_coordChange_inverse`).

**The classification.** On a Hausdorff, `σ`-compact, finite-dimensional manifold the connecting
map is an isomorphism in degree one, because the Čech complex of `C^∞(-, ℝ)` on a good cover is
acyclic in positive degrees (`TauCeti.SmoothGoodCover.`
`isIso_δ_cechComplex_circleExponentialShortComplex`). Hence the transition class is a bijection
from the nonabelian Čech `H¹` of `C` onto `H²(C; ℤ_M)`
(`TauCeti.SmoothGoodCover.transitionClass_bijective`) sending the class of the trivial cocycle,
and only it, to zero. Being additive, it is an isomorphism of groups
(`TauCeti.SmoothGoodCover.transitionClassEquiv`). Consequently:

* two smooth principal circle bundles trivialized over the members of `C` are isomorphic, by a
  smooth equivariant isomorphism over `M`, exactly when their transition classes agree
  (`TauCeti.SmoothGoodCover.transitionClass_mk_coordChange_eq_iff_exists_equivariant`);
* every class of `H²(C; ℤ_M)` is the transition class of a smooth circle-valued cocycle on `C`
  (`TauCeti.SmoothGoodCover.exists_transitionClass_mk_eq`), from which a principal circle bundle
  is glued (`TauCeti.fiberBundleCoreOfGroupCocycle`);
* the bundle glued from a cocycle has a global smooth section exactly when its transition class
  vanishes (`TauCeti.SmoothGoodCover.transitionClass_mk_eq_zero_iff_exists_section`).

**Arbitrary bundles.** The trivializations need not be indexed by `C`: it suffices that each
member of `C` lies in the base set of the chosen trivialization of the atlas. On a Hausdorff,
second countable, finite-dimensional manifold without boundary, any two smooth principal circle
bundles are trivialized in this sense over the members of a common smooth good cover, refining the
cover by the intersections of their base sets, so they are isomorphic exactly when their
transition classes on that cover agree
(`TauCeti.SmoothGoodCover.exists_transitionClass_mk_coordChange_eq_iff_exists_equivariant`).

**Refinement and pullback.** Restricting a cocycle along a refinement `C'` of `C` maps transition
classes by the refinement map of Čech complexes in degree two
(`TauCeti.SmoothGoodCover.transitionClass_refine`), by naturality of connecting maps. Since the
class of the transition cocycle of a bundle does not depend on the chosen trivializations
(`TauCeti.NonabelianCechH1.mk_coordChange_eq_mk_coordChange`), the refinement map sends the
transition class of a principal circle bundle on `C` to its transition class on `C'`, computed from
any trivializations over the members of `C'`
(`TauCeti.SmoothGoodCover.transitionClass_mk_coordChange_refine`). Likewise,
for a smooth map `f : N → M` and a smooth good cover `C'` of `N` refining the inverse-image cover
`f⁻¹(C)`, pulling a cocycle back along `f` (`TauCeti.NonabelianCechH1.comap`) and restricting it
to `C'` maps transition classes by the pullback map `H²(C; ℤ_M) ⟶ H²(C'; ℤ_N)` of Čech complexes
(`TauCeti.SmoothGoodCover.transitionClass_refine_comap`): pulling back along `f` is a morphism from
the exponential sequence on `M` to the pushforward of the exponential sequence on `N`
(`TauCeti.smoothSheafAddCommGroup.ofLocallyConstant_hom_comp_smoothSheafAddCommGroupHom`,
`TauCeti.smoothSheafAddCommGroup.circleExp_hom_comp_smoothSheafCommGroupHom`), so the connecting
maps commute with the pullback maps of Čech complexes. This is the cocycle-level form of the
naturality of the first Chern class under smooth pullback, on fixed good covers. For bundles, the
same pullback map sends the transition class of `P` to that of the pullback bundle `f *ᵖ P`,
computed from any trivializations over the members of `C'`
(`TauCeti.SmoothGoodCover.transitionClass_mk_coordChange_pullback`).

**Singular cohomology.** The comparison of `H²(C; ℤ_M)` with the singular cohomology `H²(M; ℤ)`
through the nerve theorem
(`TauCeti.SmoothGoodCover.cechHomologyLocallyConstantIsoSingularCohomology`) is compatible with
refinement and natural under pullback. Read in `H²(M; ℤ)`, the transition class of a principal
circle bundle therefore does not depend on the good cover or on the trivializations over its
members (`TauCeti.SmoothGoodCover.`
`cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_mk_coordChange_eq`): both
classes are the one computed on a common refinement. This defines the transition class
`TauCeti.circleBundleTransitionClass` of a smooth principal circle bundle in `H²(M; ℤ)`, which may
be computed on any good cover (`TauCeti.circleBundleTransitionClass_eq`) and classifies principal
circle bundles up to smooth equivariant isomorphism
(`TauCeti.circleBundleTransitionClass_eq_iff_exists_equivariant`). Every class of `H²(M; ℤ)` is
the transition class of a smooth circle-valued cocycle on any given good cover
(`TauCeti.SmoothGoodCover.`
`cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_bijective`), and the
principal circle bundle glued from such a cocycle has that class
(`TauCeti.circleBundleTransitionClass_fiberBundleCoreOfGroupCocycle`). So every class of
`H²(M; ℤ)` is the transition class of a principal circle bundle
(`TauCeti.exists_circleBundleTransitionClass_fiberBundleCoreOfGroupCocycle_eq`): the transition
class is a bijection from isomorphism classes of smooth principal circle bundles onto `H²(M; ℤ)`.
A principal circle bundle has a global smooth section exactly when its transition class vanishes
(`TauCeti.circleBundleTransitionClass_eq_zero_iff_exists_section`). Restricting a
cocycle to a refining good cover does not change its class
(`TauCeti.SmoothGoodCover.`
`cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_refine`), and pulling a
cocycle back along a smooth map pulls its class back in singular cohomology
(`TauCeti.SmoothGoodCover.`
`cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_refine_comap`).

**Tensor products and duals.** Two principal circle bundles are trivialized, at common points,
over the members of a common good cover, refining the cover by the intersections of their base
sets, and there the cover-level laws read in `H²(M; ℤ)`: the transition class of the tensor
product `P ⊗ Q` is the sum of those of `P` and `Q` (`TauCeti.circleBundleTransitionClass_tensor`),
and that of the inverse bundle `P⁻¹` is the negative of that of `P`
(`TauCeti.circleBundleTransitionClass_inverse`). With the classification, `P` is isomorphic to
`Q ⊗ R` exactly when its class is the sum of theirs, torsion classes included
(`TauCeti.circleBundleTransitionClass_eq_add_iff_exists_equivariant`).

**Pullback of bundles.** For a smooth map `f : N → M`, the transition class of the pullback
bundle `f *ᵖ P` is the pullback `f^*` of the transition class of `P`
(`TauCeti.circleBundleTransitionClass_pullback`): on a good cover of `N` refining `f⁻¹(C)`, the
pullbacks of trivializations of `P` over `C` trivialize `f *ᵖ P`. With the classification, this
recognizes pulled-back bundles. If `f` has a smooth section `g`, `f ∘ g = id`, then `g^* ∘ f^*`
is the identity, so `P` has its class in the image of `f^*` exactly when `P` is isomorphic to the
pullback `f *ᵖ (g *ᵖ P)` of its own restriction along `g`
(`TauCeti.circleBundleTransitionClass_mem_range_iff_exists_equivariant_pullback`). On a product
`S × N`, a circle bundle whose class is pulled back from `N` is therefore the pullback along the
second projection of its restriction to a slice `{s₀} × N`, torsion classes included
(`TauCeti.circleBundleTransitionClass_mem_range_snd_iff_exists_equivariant_pullback`).

The first Chern class of a circle bundle is this class up to a sign, which depends on the
character through which the associated line bundle is formed and is fixed by the normalization
on the Hopf bundle; no sign is chosen here. The class is compared with the first Chern class of
the associated line, defined as the Euler class of its underlying oriented plane bundle
(`TauCeti.lineFirstChernClass`), in
`TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.FirstChernClass`: over a compact manifold
the transition class vanishes exactly when that first Chern class does
(`TauCeti.circleBundleTransitionClass_eq_zero_iff_lineFirstChernClass_eq_zero`). In
`TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.TransitionSign` the two classes are shown to
agree, over compact manifolds, up to one universal sign
(`TauCeti.uliftIntCohomologyIso_inv_circleBundleTransitionClass`).

## Main definitions

* `TauCeti.SmoothGoodCover.transitionClass`: the class in `H²(C; ℤ_M)` of a smooth
  circle-valued cocycle on `C`.
* `TauCeti.SmoothGoodCover.transitionClassHom`: the same as an additive homomorphism.
* `TauCeti.SmoothGoodCover.transitionClassEquiv`: the same as a group isomorphism, on a
  Hausdorff, `σ`-compact, finite-dimensional manifold.
* `TauCeti.circleBundleTransitionClass`: the transition class of a smooth principal circle bundle
  in singular cohomology `H²(M; ℤ)`.

## Main results

* `TauCeti.SmoothGoodCover.transitionClass_mul`, `TauCeti.SmoothGoodCover.transitionClass_inv`:
  the transition class turns tensor products and duals into sums and negatives.
* `TauCeti.SmoothGoodCover.transitionClass_bijective`: the transition class is bijective.
* `TauCeti.SmoothGoodCover.transitionClass_mk_coordChange_eq_iff_exists_equivariant`: principal
  circle bundles trivialized over `C` are isomorphic exactly when their transition classes agree.
* `TauCeti.SmoothGoodCover.exists_transitionClass_mk_coordChange_eq_iff_exists_equivariant`: any
  two principal circle bundles are classified by their transition classes on a common good cover.
* `TauCeti.SmoothGoodCover.transitionClass_refine`,
  `TauCeti.SmoothGoodCover.transitionClass_mk_coordChange_refine`: compatibility with refinement.
* `TauCeti.SmoothGoodCover.transitionClass_refine_comap`: compatibility with pullback along smooth
  maps.
* `TauCeti.SmoothGoodCover.transitionClass_mk_coordChange_tensor`,
  `TauCeti.SmoothGoodCover.transitionClass_mk_coordChange_inverse`,
  `TauCeti.SmoothGoodCover.transitionClass_mk_coordChange_pullback`: tensor product, dual and
  pullback of bundles give sum, negation and pullback of transition classes.
* `TauCeti.SmoothGoodCover.`
  `cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_mk_coordChange_eq`: in
  singular cohomology, transition classes do not depend on the good cover.
* `TauCeti.circleBundleTransitionClass_eq_iff_exists_equivariant`: principal circle bundles are
  classified by their transition classes in `H²(M; ℤ)`.
* `TauCeti.exists_circleBundleTransitionClass_fiberBundleCoreOfGroupCocycle_eq`: every class of
  `H²(M; ℤ)` is the transition class of a principal circle bundle.
* `TauCeti.exists_circleBundleTransitionClass_eq`: every class of `H²(M; ℤ)` is the transition class
  of a smooth principal circle bundle.
* `TauCeti.circleBundleTransitionClass_eq_zero_iff_exists_section`: a principal circle bundle has a
  global smooth section exactly when its transition class vanishes.
* `TauCeti.circleBundleTransitionClass_tensor`, `TauCeti.circleBundleTransitionClass_inverse`:
  in `H²(M; ℤ)`, tensor product and dual of bundles give sum and negation of transition classes.
* `TauCeti.circleBundleTransitionClass_eq_add_iff_exists_equivariant`: a bundle is isomorphic to a
  tensor product exactly when its transition class is the sum of the two classes.
* `TauCeti.circleBundleTransitionClass_pullback`: the transition class of a pullback bundle is the
  pulled-back transition class.
* `TauCeti.singularCohomologyMap_proj_circleBundleTransitionClass_eq_zero`: the transition class
  pulls back to zero on the total space of the bundle, where the pulled-back bundle has the
  tautological section.
* `TauCeti.circleBundleTransitionClass_mem_range_iff_exists_equivariant_pullback`,
  `TauCeti.circleBundleTransitionClass_mem_range_snd_iff_exists_equivariant_pullback`: a bundle
  has its class pulled back along a smooth map with a smooth section, such as the projection of a
  product, exactly when it is the pullback of its restriction along the section.

## References

* P. Griffiths, J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1, §1 (the
  first Chern class of a line bundle as the coboundary of its transition functions in the
  exponential sequence, and the classification of smooth line bundles by `H²(M; ℤ)`).
* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Springer GTM 82 (1982), §10
  (Čech cohomology of good covers).
* Liviu I. Nicolaescu, *Lectures on the Geometry of Manifolds*, third edition, World Scientific,
  2021, Remark 8.2.2 (the smooth exponential sequence).
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace Bundle
open TauCeti.ManifoldTotalSpace
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothGoodCover

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] (C : SmoothGoodCover IM (M := M))

/-- **The transition class of a smooth circle-valued cocycle on a good cover.** The image of a
class of the nonabelian Čech `H¹` of `C` with coefficients in `Circle` under the identification
with `H¹(C; C^∞(-, Circle))` followed by the connecting map `H¹(C; C^∞(-, Circle)) ⟶ H²(C; ℤ_M)`
of the exponential sequence `0 → ℤ_M → C^∞(-, ℝ) → C^∞(-, Circle) → 0`, with second map
`f ↦ exp (2π i f)`. -/
def transitionClass (x : NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) :
    ((cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet).obj
      (TopCat.locallyConstantAddCommGrpSheaf (TopCat.of M) ℤ).obj).homology 2 :=
  -- The third sheaf of the exponential sequence, `smoothSheafCircle`, is by definition
  -- `smoothSheafCommGroup` read additively, so the codomain of `smoothCechHomologyEquiv` is the
  -- source of the connecting map.
  (C.shortExact_cechComplex_circleExponentialShortComplex 1).δ 1 2 rfl
    (NonabelianCechH1.smoothCechHomologyEquiv C.openSet x)

/-- The transition class is the connecting map of the exponential sequence applied to the class
of the cocycle in `H¹(C; C^∞(-, Circle))`. -/
theorem transitionClass_def
    (x : NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) :
    C.transitionClass x = (C.shortExact_cechComplex_circleExponentialShortComplex 1).δ 1 2 rfl
      (NonabelianCechH1.smoothCechHomologyEquiv C.openSet x) :=
  (rfl)

/-- The trivial cocycle has transition class zero. -/
@[simp]
theorem transitionClass_one :
    C.transitionClass (1 : NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) =
      0 := by
  rw [transitionClass_def, NonabelianCechH1.smoothCechHomologyEquiv_one]
  -- The source of the connecting map is, by definition, the codomain of `smoothCechHomologyEquiv`:
  -- the third sheaf of the exponential sequence is `smoothSheafCommGroup` read additively.
  exact map_zero _

/-! ### Additivity -/

/-- **The transition class is additive.** The transition class of the product of two classes,
the class of the transition cocycle of the tensor product of the corresponding principal circle
bundles, is the sum of their transition classes. -/
@[simp]
theorem transitionClass_mul
    (x y : NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) :
    C.transitionClass (x * y) = C.transitionClass x + C.transitionClass y := by
  rw [transitionClass_def, transitionClass_def, transitionClass_def,
    NonabelianCechH1.smoothCechHomologyEquiv_mul]
  -- The source of the connecting map is, by definition, the codomain of `smoothCechHomologyEquiv`:
  -- the third sheaf of the exponential sequence is `smoothSheafCommGroup` read additively.
  exact map_add _ _ _

/-- The transition class of the inverse of a class, the class of the transition cocycle of the
dual of the corresponding principal circle bundle, is the negative of its transition class. -/
@[simp]
theorem transitionClass_inv
    (x : NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) :
    C.transitionClass x⁻¹ = -C.transitionClass x := by
  rw [transitionClass_def, transitionClass_def, NonabelianCechH1.smoothCechHomologyEquiv_inv]
  -- The source of the connecting map is, by definition, the codomain of `smoothCechHomologyEquiv`:
  -- the third sheaf of the exponential sequence is `smoothSheafCommGroup` read additively.
  exact map_neg _ _

/-- **The transition class as a group homomorphism.** The transition class, as an additive
homomorphism from the nonabelian Čech `H¹` of `C` with coefficients in `Circle`, a commutative
group under the product of cocycles and read additively, to `H²(C; ℤ_M)`. -/
def transitionClassHom :
    Additive (NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) →+
      ((cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet).obj
        (TopCat.locallyConstantAddCommGrpSheaf (TopCat.of M) ℤ).obj).homology 2 where
  toFun x := C.transitionClass x.toMul
  map_zero' := C.transitionClass_one
  map_add' x y := C.transitionClass_mul x.toMul y.toMul

@[simp]
theorem transitionClassHom_apply
    (x : Additive (NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M))) :
    C.transitionClassHom x = C.transitionClass x.toMul :=
  (rfl)

/-- The transition class of a quotient of classes is the difference of their transition
classes. -/
@[simp]
theorem transitionClass_div
    (x y : NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) :
    C.transitionClass (x / y) = C.transitionClass x - C.transitionClass y :=
  map_sub C.transitionClassHom (.ofMul x) (.ofMul y)

/-- The transition class of the `n`-th power of a class, the class of the transition cocycle of
the `n`-th tensor power of the corresponding principal circle bundle, is `n` times its transition
class. -/
@[simp]
theorem transitionClass_pow
    (x : NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) (n : ℕ) :
    C.transitionClass (x ^ n) = n • C.transitionClass x :=
  map_nsmul C.transitionClassHom n (.ofMul x)

/-- The transition class of an integer power of a class is that multiple of its transition
class. -/
@[simp]
theorem transitionClass_zpow
    (x : NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) (n : ℤ) :
    C.transitionClass (x ^ n) = n • C.transitionClass x :=
  map_zsmul C.transitionClassHom n (.ofMul x)

/-- The transition class of a finite product of classes is the sum of their transition
classes. -/
@[simp]
theorem transitionClass_prod {ι : Type*} (s : Finset ι)
    (f : ι → NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) :
    C.transitionClass (∏ i ∈ s, f i) = ∑ i ∈ s, C.transitionClass (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

section Classification

variable [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Smooth circle-valued cocycles on a good cover are classified by `H²(C; ℤ_M)`.** On a
Hausdorff, `σ`-compact, finite-dimensional manifold, the transition class is a bijection from the
nonabelian Čech `H¹` of a smooth good cover `C` with coefficients in `Circle` onto the degree two
Čech cohomology of `C` with coefficients in the locally constant integer-valued functions. -/
theorem transitionClass_bijective : Function.Bijective C.transitionClass := by
  have : IsIso ((C.shortExact_cechComplex_circleExponentialShortComplex 1).δ 1 2 rfl) :=
    C.isIso_δ_cechComplex_circleExponentialShortComplex 1 one_pos
  exact (ConcreteCategory.bijective_of_isIso
    ((C.shortExact_cechComplex_circleExponentialShortComplex 1).δ 1 2 rfl)).comp
      (NonabelianCechH1.smoothCechHomologyEquiv C.openSet).bijective

/-- **The transition class as a group isomorphism.** On a Hausdorff, `σ`-compact,
finite-dimensional manifold, the transition class is an isomorphism from the nonabelian Čech `H¹`
of a smooth good cover `C` with coefficients in `Circle`, a commutative group under the product
of cocycles and read additively, onto `H²(C; ℤ_M)`. -/
def transitionClassEquiv :
    Additive (NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) ≃+
      ((cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet).obj
        (TopCat.locallyConstantAddCommGrpSheaf (TopCat.of M) ℤ).obj).homology 2 :=
  AddEquiv.ofBijective C.transitionClassHom
    (C.transitionClass_bijective.comp Additive.toMul.bijective)

@[simp]
theorem transitionClassEquiv_apply
    (x : Additive (NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M))) :
    C.transitionClassEquiv x = C.transitionClass x.toMul :=
  (rfl)

/-- Only the trivial cocycle class has transition class zero. -/
@[simp]
theorem transitionClass_eq_zero_iff
    {x : NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)} :
    C.transitionClass x = 0 ↔ x = 1 := by
  rw [← C.transitionClass_one, C.transitionClass_bijective.injective.eq_iff]

/-- **Every integral Čech class is a transition class.** Every class of `H²(C; ℤ_M)` is the
transition class of a smooth circle-valued cocycle on the smooth good cover `C`. -/
theorem exists_transitionClass_mk_eq
    (z : ((cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet).obj
      (TopCat.locallyConstantAddCommGrpSheaf (TopCat.of M) ℤ).obj).homology 2) :
    ∃ (c : C.Index → C.Index → M → Circle)
      (hc : IsContMDiffGroupCocycle IM (𝓡 1) ∞ (fun i ↦ (C.openSet i : Set M)) c),
      C.transitionClass (NonabelianCechH1.mk c hc) = z := by
  obtain ⟨x, rfl⟩ := C.transitionClass_bijective.surjective z
  induction x using NonabelianCechH1.ind with
  | mk c hc => exact ⟨c, hc, rfl⟩

/-- **The bundle glued from a cocycle is trivial exactly when its transition class vanishes.** For
a smooth circle-valued cocycle `c` on a smooth good cover `C`, the principal circle bundle glued
from `c` has a global smooth section exactly when the transition class of `c` is zero. -/
theorem transitionClass_mk_eq_zero_iff_exists_section (indexAt : M → C.Index)
    (hindex : ∀ x, x ∈ C.openSet (indexAt x)) {c : C.Index → C.Index → M → Circle}
    (hc : IsContMDiffGroupCocycle IM (𝓡 1) ∞ (fun i ↦ (C.openSet i : Set M)) c) :
    C.transitionClass (NonabelianCechH1.mk c hc) = 0 ↔
      ∃ s : M → Circle, ContMDiff IM (IM.prod (𝓡 1)) ∞ fun x ↦
        homeomorph Circle (fiberBundleCoreOfGroupCocycle (fun i ↦ (C.openSet i : Set M)) c
          hc.mul_eq Circle (fun i ↦ (C.openSet i).isOpen) indexAt hindex
          hc.continuousOn).Fiber ⟨x, s x⟩ := by
  rw [transitionClass_eq_zero_iff]
  exact NonabelianCechH1.mk_eq_one_iff_exists_section (fun i ↦ (C.openSet i).isOpen) indexAt
    hindex hc

variable {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IM (𝓡 1)]
  (e : C.Index → Trivialization Circle (π Circle P)) [∀ i, MemTrivializationAtlas (e i)]
  (he : ∀ i, (C.openSet i : Set M) ⊆ (e i).baseSet)
  {Q : M → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IM (𝓡 1)]
  (e' : C.Index → Trivialization Circle (π Circle Q)) [∀ i, MemTrivializationAtlas (e' i)]
  (he' : ∀ i, (C.openSet i : Set M) ⊆ (e' i).baseSet)

/-- **Principal circle bundles on a good cover are classified by their transition classes.** Let
`P` and `Q` be smooth principal `Circle`-bundles over a Hausdorff, `σ`-compact,
finite-dimensional manifold, with families `e i` and `e' i` of trivializations of their atlases
over the members of a smooth good cover `C`, that is, whose base sets contain these members. Then
`P` and `Q` are isomorphic, by a `Circle`-equivariant isomorphism over `M` which is smooth for the
charts through the fibre, exactly when the transition classes of their transition cocycles agree
in `H²(C; ℤ_M)`. -/
theorem transitionClass_mk_coordChange_eq_iff_exists_equivariant :
    C.transitionClass (NonabelianCechH1.mk (fun i j x ↦ (e i).coordChange (e j) x 1)
        (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ e he)) =
      C.transitionClass (NonabelianCechH1.mk (fun i j x ↦ (e' i).coordChange (e' j) x 1)
        (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ e' he')) ↔
      ∃ φ : ∀ x, P x ≃ Q x, (∀ x (g : Circle) p, φ x (MulOpposite.op g • p) =
          MulOpposite.op g • φ x p) ∧
        ContMDiff (IM.prod (𝓡 1)) (IM.prod (𝓡 1)) ∞
          (fiberwiseMap (F := Circle) (F' := Circle) fun x ↦ φ x) := by
  rw [C.transitionClass_bijective.injective.eq_iff]
  exact NonabelianCechH1.mk_coordChange_eq_mk_coordChange_iff_exists_equivariant e he
    (fun i ↦ (C.openSet i).isOpen) e' he' C.covers

end Classification

/-! ### Arbitrary principal circle bundles -/

section Bundle

variable [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M] [SecondCountableTopology M]
  [IM.Boundaryless]
  (P : M → Type*) [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IM (𝓡 1)]
  (Q : M → Type*) [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IM (𝓡 1)]

/-- **Principal circle bundles are classified by their transition classes on a good cover.** Any
two smooth principal `Circle`-bundles `P` and `Q` over a Hausdorff, second countable,
finite-dimensional manifold without boundary are trivialized over the members of a common smooth
good cover `C`: there are points `u a` such that the base sets of the trivializations of both
atlases at `u a` contain the member `C.openSet a`. Then `P` and `Q` are isomorphic, by a
`Circle`-equivariant isomorphism over `M` which is smooth for the charts through the fibre,
exactly when the transition classes of these trivializations agree in `H²(C; ℤ_M)`. For any other
good cover and trivializations over its members the same holds, by
`TauCeti.SmoothGoodCover.transitionClass_mk_coordChange_eq_iff_exists_equivariant`; the classes do
not depend on the chosen trivializations
(`TauCeti.NonabelianCechH1.mk_coordChange_eq_mk_coordChange`) and are compatible with the
refinement maps (`TauCeti.SmoothGoodCover.transitionClass_mk_coordChange_refine`). -/
theorem exists_transitionClass_mk_coordChange_eq_iff_exists_equivariant :
    ∃ (C : SmoothGoodCover IM (M := M)) (u : C.Index → M)
      (hu : ∀ a, (C.openSet a : Set M) ⊆ (trivializationAt Circle P (u a)).baseSet)
      (hu' : ∀ a, (C.openSet a : Set M) ⊆ (trivializationAt Circle Q (u a)).baseSet),
      C.transitionClass (NonabelianCechH1.mk
          (fun a b x ↦ (trivializationAt Circle P (u a)).coordChange
            (trivializationAt Circle P (u b)) x 1)
          (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ _ hu)) =
        C.transitionClass (NonabelianCechH1.mk
          (fun a b x ↦ (trivializationAt Circle Q (u a)).coordChange
            (trivializationAt Circle Q (u b)) x 1)
          (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ _ hu')) ↔
        ∃ φ : ∀ x, P x ≃ Q x, (∀ x (g : Circle) p, φ x (MulOpposite.op g • p) =
            MulOpposite.op g • φ x p) ∧
          ContMDiff (IM.prod (𝓡 1)) (IM.prod (𝓡 1)) ∞
            (fiberwiseMap (F := Circle) (F' := Circle) fun x ↦ φ x) := by
  have : LocallyCompactSpace HM := IM.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace HM M
  -- A good cover refining the cover by the intersections of the base sets at each point.
  obtain ⟨C, hC⟩ := exists_smoothGoodCover_refining (I := IM)
    (fun x : M ↦ (⟨(trivializationAt Circle P x).baseSet ∩ (trivializationAt Circle Q x).baseSet,
      (trivializationAt Circle P x).open_baseSet.inter
        (trivializationAt Circle Q x).open_baseSet⟩ : Opens M))
    fun x ↦ ⟨x, mem_baseSet_trivializationAt Circle P x,
      mem_baseSet_trivializationAt Circle Q x⟩
  choose u hu using hC
  have hP (a : C.Index) : (C.openSet a : Set M) ⊆ (trivializationAt Circle P (u a)).baseSet :=
    fun _ hx ↦ (hu a hx).1
  have hQ (a : C.Index) : (C.openSet a : Set M) ⊆ (trivializationAt Circle Q (u a)).baseSet :=
    fun _ hx ↦ (hu a hx).2
  exact ⟨C, u, hP, hQ, C.transitionClass_mk_coordChange_eq_iff_exists_equivariant _ hP _ hQ⟩

end Bundle

/-! ### Refinement -/

variable {C} in
/-- **Transition classes commute with refinement.** For a refinement `φ` of a smooth good cover
`C` by a smooth good cover `C'`, restricting a cocycle along `φ` maps its transition class by the
refinement map `H²(C; ℤ_M) ⟶ H²(C'; ℤ_M)` of Čech complexes. -/
theorem transitionClass_refine {C' : SmoothGoodCover IM (M := M)}
    (φ : Limits.FormalCoproduct.mk _ C'.openSet ⟶ Limits.FormalCoproduct.mk _ C.openSet)
    (x : NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) :
    C'.transitionClass (NonabelianCechH1.refine φ.f (fun k ↦ leOfHom (φ.φ k)) x) =
      HomologicalComplex.homologyMap (CategoryTheory.cechComplexMap
        (TopCat.locallyConstantAddCommGrpSheaf (TopCat.of M) ℤ).obj φ) 2
        (C.transitionClass x) := by
  -- The refinement maps of the three Čech complexes form a morphism of short complexes.
  let ψ : ((smoothSheafAddCommGroup.circleExponentialShortComplex IM M 1).map
        (sheafToPresheaf _ _)).map (cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet) ⟶
      ((smoothSheafAddCommGroup.circleExponentialShortComplex IM M 1).map
        (sheafToPresheaf _ _)).map (cechComplexFunctor (C := Opens (TopCat.of M)) C'.openSet) :=
    { τ₁ := CategoryTheory.cechComplexMap _ φ
      τ₂ := CategoryTheory.cechComplexMap _ φ
      τ₃ := CategoryTheory.cechComplexMap _ φ
      comm₁₂ := (CategoryTheory.cechComplexMap_naturality _ _ φ).symm
      comm₂₃ := (CategoryTheory.cechComplexMap_naturality _ _ φ).symm }
  rw [transitionClass_def, NonabelianCechH1.smoothCechHomologyEquiv_refine, transitionClass_def]
  exact (ConcreteCategory.congr_hom (HomologicalComplex.HomologySequence.δ_naturality ψ
    (C.shortExact_cechComplex_circleExponentialShortComplex 1)
    (C'.shortExact_cechComplex_circleExponentialShortComplex 1) 1 2 rfl) _).symm

variable {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IM (𝓡 1)]

variable {C} in
/-- **The transition class of a principal circle bundle commutes with refinement.** Let `P` be a
smooth principal `Circle`-bundle, `e a` trivializations of its atlas over the members of a smooth
good cover `C`, and `f k` trivializations of its atlas over the members of a smooth good cover
`C'` refining `C` along `φ`. Then the refinement map `H²(C; ℤ_M) ⟶ H²(C'; ℤ_M)` sends the
transition class of `e` to that of `f`. -/
theorem transitionClass_mk_coordChange_refine {C' : SmoothGoodCover IM (M := M)}
    (φ : Limits.FormalCoproduct.mk _ C'.openSet ⟶ Limits.FormalCoproduct.mk _ C.openSet)
    (e : C.Index → Trivialization Circle (π Circle P)) [∀ a, MemTrivializationAtlas (e a)]
    (he : ∀ a, (C.openSet a : Set M) ⊆ (e a).baseSet)
    (f : C'.Index → Trivialization Circle (π Circle P)) [∀ k, MemTrivializationAtlas (f k)]
    (hf : ∀ k, (C'.openSet k : Set M) ⊆ (f k).baseSet) :
    C'.transitionClass (NonabelianCechH1.mk (fun k l x ↦ (f k).coordChange (f l) x 1)
        (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ f hf)) =
      HomologicalComplex.homologyMap (CategoryTheory.cechComplexMap
        (TopCat.locallyConstantAddCommGrpSheaf (TopCat.of M) ℤ).obj φ) 2
        (C.transitionClass (NonabelianCechH1.mk (fun a b x ↦ (e a).coordChange (e b) x 1)
          (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ e he))) := by
  rw [← transitionClass_refine φ, NonabelianCechH1.refine_mk_coordChange e he φ.f
    (fun k ↦ leOfHom (φ.φ k)) f hf]

/-! ### Pullback -/

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N]
  [ChartedSpace HN N]

variable {C} in
/-- **Transition classes are natural under smooth pullback.** Let `f : N → M` be a smooth map,
`C` and `C'` smooth good covers of `M` and `N`, and `φ` a refinement of the inverse-image cover
`f⁻¹(C)` by `C'`. Pulling a cocycle on `C` back along `f` and restricting it along `φ` maps its
transition class by the pullback map `H²(C; ℤ_M) ⟶ H²(C'; ℤ_N)` of Čech complexes, which composes
locally constant functions with `f` and restricts along `φ`. -/
theorem transitionClass_refine_comap {C' : SmoothGoodCover IN (M := N)} {f : N → M}
    (hf : ContMDiff IN IM ∞ f)
    (φ : Limits.FormalCoproduct.mk _ C'.openSet ⟶ Limits.FormalCoproduct.mk _
      fun i ↦ (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (C.openSet i))
    (x : NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) :
    C'.transitionClass (NonabelianCechH1.refine φ.f (fun k ↦ leOfHom (φ.φ k)) (x.comap hf)) =
      HomologicalComplex.homologyMap (Functor.cechComplexPullbackAlong (Opens.map (TopCat.ofHom
        ⟨f, hf.continuous⟩))
          C.openSet _ ((TopCat.ofHom ⟨f, hf.continuous⟩).isIso_piComparison_opens_map C.openSet)
          ((TopCat.ofHom ⟨f, hf.continuous⟩).locallyConstantAddCommGrpComap ℤ) ≫
        CategoryTheory.cechComplexMap (TopCat.locallyConstantAddCommGrpSheaf (TopCat.of N) ℤ).obj
          φ) 2 (C.transitionClass x) := by
  -- The pullback map of the Čech complexes of the smooth circle-valued functions.
  let p₃ := Functor.cechComplexPullbackAlong (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)) C.openSet
    ((smoothSheafCommGroup IN (𝓡 1) N Circle).obj ⋙ commGroupAddCommGroupEquivalence.functor)
    ((TopCat.ofHom ⟨f, hf.continuous⟩).isIso_piComparison_opens_map C.openSet)
    (Functor.whiskerRight (hf.smoothSheafCommGroupHom IN IM (𝓡 1) Circle).hom
      commGroupAddCommGroupEquivalence.functor)
  -- Pulling back along `f` and refining along `φ` maps the Čech complexes of the three sheaves of
  -- the exponential sequence on `M` to those on `N`, compatibly with the maps of the sequence.
  let ψ : ((smoothSheafAddCommGroup.circleExponentialShortComplex IM M 1).map
        (sheafToPresheaf _ _)).map (cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet) ⟶
      ((smoothSheafAddCommGroup.circleExponentialShortComplex IN N 1).map
        (sheafToPresheaf _ _)).map (cechComplexFunctor (C := Opens (TopCat.of N)) C'.openSet) :=
    { τ₁ := Functor.cechComplexPullbackAlong (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩))
          C.openSet _ ((TopCat.ofHom ⟨f, hf.continuous⟩).isIso_piComparison_opens_map C.openSet)
          ((TopCat.ofHom ⟨f, hf.continuous⟩).locallyConstantAddCommGrpComap ℤ) ≫
        CategoryTheory.cechComplexMap _ φ
      τ₂ := Functor.cechComplexPullbackAlong (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩))
          C.openSet _ ((TopCat.ofHom ⟨f, hf.continuous⟩).isIso_piComparison_opens_map C.openSet)
          (hf.smoothSheafAddCommGroupHom IN IM 𝓘(ℝ) ℝ).hom ≫
        CategoryTheory.cechComplexMap _ φ
      τ₃ := p₃ ≫ CategoryTheory.cechComplexMap _ φ
      comm₁₂ := (TopCat.Hom.cechComplexPullbackAlong_comp_cechComplexMap_naturality
        (TopCat.ofHom ⟨f, hf.continuous⟩) C.openSet _ _ _ _
        (smoothSheafAddCommGroup.ofLocallyConstant_hom_comp_smoothSheafAddCommGroupHom
          (p := 1) hf) φ).symm
      comm₂₃ := (TopCat.Hom.cechComplexPullbackAlong_comp_cechComplexMap_naturality
        (TopCat.ofHom ⟨f, hf.continuous⟩) C.openSet _ _ _ _
        (smoothSheafAddCommGroup.circleExp_hom_comp_smoothSheafCommGroupHom (p := 1) hf)
        φ).symm }
  -- The class of the pulled back and refined cocycle is the image of the class of `x` under
  -- `ψ.τ₃`; conclude by naturality of the connecting maps.
  have h := (NonabelianCechH1.smoothCechHomologyEquiv_refine
    (U := fun i ↦ (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (C.openSet i)) φ
    (x.comap hf)).trans (congrArg _ (NonabelianCechH1.smoothCechHomologyEquiv_comap hf x))
  rw [transitionClass_def, transitionClass_def]
  refine (congrArg _ (h.trans ?_)).trans (ConcreteCategory.congr_hom
    (HomologicalComplex.HomologySequence.δ_naturality ψ
      (C.shortExact_cechComplex_circleExponentialShortComplex 1)
      (C'.shortExact_cechComplex_circleExponentialShortComplex 1) 1 2 rfl) _).symm
  exact (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyMap_comp p₃ (CategoryTheory.cechComplexMap _ φ) 1) _).symm

/-! ### Tensor products, duals and pullbacks of bundles -/

section Operations

variable {Q : M → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IM (𝓡 1)] (u : C.Index → M)

/-- **The transition class of a tensor product is the sum of the transition classes.** For smooth
principal `Circle`-bundles `P` and `Q` and points `u a` at which the base sets of the
trivializations of both atlases contain the member `C.openSet a` of a smooth good cover, the
transition class of the tensor product `P ⊗ Q` in `H²(C; ℤ_M)` is the sum of the transition
classes of `P` and `Q`. -/
theorem transitionClass_mk_coordChange_tensor
    (hP : ∀ a, (C.openSet a : Set M) ⊆ (trivializationAt Circle P (u a)).baseSet)
    (hQ : ∀ a, (C.openSet a : Set M) ⊆ (trivializationAt Circle Q (u a)).baseSet) :
    C.transitionClass (NonabelianCechH1.mk
        (fun a b x ↦ (trivializationAt Circle (PrincipalBundle.Tensor Circle P Q) (u a)).coordChange
          (trivializationAt Circle (PrincipalBundle.Tensor Circle P Q) (u b)) x 1)
        (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ _ fun a ↦ (Set.subset_inter (hP a)
          (hQ a)).trans (PrincipalBundle.Extend.baseSet_trivializationAt (G := Circle × Circle)
            (P := PrincipalBundle.FiberProd P Q) _ _ (u a)).ge)) =
      C.transitionClass (NonabelianCechH1.mk
          (fun a b x ↦ (trivializationAt Circle P (u a)).coordChange
            (trivializationAt Circle P (u b)) x 1)
          (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ _ hP)) +
        C.transitionClass (NonabelianCechH1.mk
          (fun a b x ↦ (trivializationAt Circle Q (u a)).coordChange
            (trivializationAt Circle Q (u b)) x 1)
          (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ _ hQ)) := by
  rw [NonabelianCechH1.mk_coordChange_tensor u hP hQ, transitionClass_mul]

/-- **The transition class of the dual bundle is the negative of the transition class.** For a
smooth principal `Circle`-bundle `P` and points `u a` at which the base sets of the trivializations
of its atlas contain the member `C.openSet a` of a smooth good cover, the transition class of the
inverse bundle `P⁻¹` in `H²(C; ℤ_M)` is the negative of the transition class of `P`. -/
theorem transitionClass_mk_coordChange_inverse
    (hP : ∀ a, (C.openSet a : Set M) ⊆ (trivializationAt Circle P (u a)).baseSet) :
    C.transitionClass (NonabelianCechH1.mk
        (fun a b x ↦ (trivializationAt Circle (PrincipalBundle.Inverse Circle P) (u a)).coordChange
          (trivializationAt Circle (PrincipalBundle.Inverse Circle P) (u b)) x 1)
        (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ _ fun a ↦ (hP a).trans
          (PrincipalBundle.Extend.baseSet_trivializationAt _ _ (u a)).ge)) =
      -C.transitionClass (NonabelianCechH1.mk
          (fun a b x ↦ (trivializationAt Circle P (u a)).coordChange
            (trivializationAt Circle P (u b)) x 1)
          (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ _ hP)) := by
  rw [NonabelianCechH1.mk_coordChange_inverse u hP, transitionClass_inv]

variable {C}

/-- **The transition class of a pulled-back bundle is the pulled-back transition class.** Let `P`
be a smooth principal `Circle`-bundle over `M`, `f : N → M` a smooth map, `C` and `C'` smooth good
covers of `M` and `N`, and `φ` a refinement of the inverse-image cover `f⁻¹(C)` by `C'`. For
trivializations `e a` of the atlas of `P` over the members of `C` and `e' k` of the atlas of the
pullback `f *ᵖ P` over the members of `C'`, the pullback map `H²(C; ℤ_M) ⟶ H²(C'; ℤ_N)` of Čech
complexes sends the transition class of `P` to that of `f *ᵖ P`. The fibre bundle structure of
`f *ᵖ P`, which the atlas refers to, uses the nonemptiness of the fibres of `P`, derived from the
structure group (`TauCeti.nonempty_fiber_of_nonempty`). -/
theorem transitionClass_mk_coordChange_pullback {C' : SmoothGoodCover IN (M := N)}
    (f : C^∞⟮IN, N; IM, M⟯)
    (φ : Limits.FormalCoproduct.mk _ C'.openSet ⟶ Limits.FormalCoproduct.mk _
      fun i ↦ (Opens.map (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩)).obj (C.openSet i))
    (e : C.Index → Trivialization Circle (π Circle P)) [∀ a, MemTrivializationAtlas (e a)]
    (he : ∀ a, (C.openSet a : Set M) ⊆ (e a).baseSet)
    (e' : C'.Index → Trivialization Circle (π Circle ((f : N → M) *ᵖ P)))
    (he' : ∀ k, (C'.openSet k : Set N) ⊆ (e' k).baseSet) :
    letI (x : M) := nonempty_fiber_of_nonempty Circle P x
    ∀ [∀ k, MemTrivializationAtlas (e' k)],
    C'.transitionClass (NonabelianCechH1.mk (fun k l x ↦ (e' k).coordChange (e' l) x 1)
        (isContMDiffGroupCocycle_coordChange IN (𝓡 1) ∞ e' he')) =
      HomologicalComplex.homologyMap (Functor.cechComplexPullbackAlong
          (Opens.map (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩)) C.openSet _
          ((TopCat.ofHom ⟨f, f.contMDiff.continuous⟩).isIso_piComparison_opens_map C.openSet)
          ((TopCat.ofHom ⟨f, f.contMDiff.continuous⟩).locallyConstantAddCommGrpComap ℤ) ≫
        CategoryTheory.cechComplexMap (TopCat.locallyConstantAddCommGrpSheaf (TopCat.of N) ℤ).obj
          φ) 2
        (C.transitionClass (NonabelianCechH1.mk (fun a b x ↦ (e a).coordChange (e b) x 1)
          (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ e he))) := by
  let (x : M) := nonempty_fiber_of_nonempty Circle P x
  intro _
  rw [NonabelianCechH1.mk_coordChange_pullback f e he e' he' φ.f fun k ↦ leOfHom (φ.φ k)]
  exact transitionClass_refine_comap f.contMDiff φ _

end Operations

/-! ### Transition classes in singular cohomology -/

variable {C} in
/-- **Transition classes in singular cohomology commute with refinement.** For a refinement `φ` of
a smooth good cover `C` by a smooth good cover `C'`, the singular class in `H²(M; ℤ)` of the
transition class of a cocycle on `C` is that of its restriction to `C'`. -/
theorem cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_refine
    {C' : SmoothGoodCover IM (M := M)}
    (φ : Limits.FormalCoproduct.mk _ C'.openSet ⟶ Limits.FormalCoproduct.mk _ C.openSet)
    (x : NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) :
    (C'.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom
        (C'.transitionClass (NonabelianCechH1.refine φ.f (fun k ↦ leOfHom (φ.φ k)) x)) =
      (C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom (C.transitionClass x) := by
  rw [transitionClass_refine φ x]
  exact ConcreteCategory.congr_hom
    (homologyMap_cechComplexMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom φ ℤ 2)
    (C.transitionClass x)

variable {C} in
/-- **Transition classes in singular cohomology are natural under smooth pullback.** Let
`f : N → M` be a smooth map, `C` and `C'` smooth good covers of `M` and `N`, and `φ` a refinement
of the inverse-image cover `f⁻¹(C)` by `C'`. Read in singular cohomology through the comparisons
with Čech cohomology, the transition class of a cocycle on `C` pulled back along `f` and restricted
along `φ` is the pullback `f^*` of its transition class. -/
theorem cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_refine_comap
    {C' : SmoothGoodCover IN (M := N)} {f : N → M} (hf : ContMDiff IN IM ∞ f)
    (φ : Limits.FormalCoproduct.mk _ C'.openSet ⟶ Limits.FormalCoproduct.mk _
      fun i ↦ (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (C.openSet i))
    (x : NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) :
    (C'.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom
        (C'.transitionClass (NonabelianCechH1.refine φ.f (fun k ↦ leOfHom (φ.φ k)) (x.comap hf))) =
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TopCat.ofHom ⟨f, hf.continuous⟩) 2)
        ((C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom (C.transitionClass x)) := by
  rw [transitionClass_refine_comap hf φ x]
  exact ConcreteCategory.congr_hom
    (homologyMap_cechComplexPullbackAlong_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom
      hf.continuous φ ℤ 2) (C.transitionClass x)

section Singular

variable [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Every integral singular class is a transition class.** On a Hausdorff, `σ`-compact,
finite-dimensional manifold, reading transition classes in singular cohomology through the
comparison with Čech cohomology is a bijection from the nonabelian Čech `H¹` of a smooth good cover
`C` with coefficients in `Circle` onto `H²(M; ℤ)`. -/
theorem cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_bijective :
    Function.Bijective fun x : NonabelianCechH1 IM (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M) ↦
      (C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom (C.transitionClass x) :=
  (ConcreteCategory.bijective_of_isIso
    (C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom).comp C.transitionClass_bijective

end Singular

section Independence

variable [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M] [SecondCountableTopology M]
  [IM.Boundaryless]

variable {C} in
/-- **Transition classes in singular cohomology do not depend on the good cover.** Let `P` be a
smooth principal `Circle`-bundle over a Hausdorff, second countable, finite-dimensional manifold
without boundary, and let `e` and `e'` be trivializations of its atlas over the members of smooth
good covers `C` and `C'`. Read in singular cohomology through the comparisons with Čech cohomology,
the transition classes of `e` and `e'` agree: both are the class computed on a common refinement. -/
theorem cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_mk_coordChange_eq
    {C' : SmoothGoodCover IM (M := M)}
    (e : C.Index → Trivialization Circle (π Circle P)) [∀ a, MemTrivializationAtlas (e a)]
    (he : ∀ a, (C.openSet a : Set M) ⊆ (e a).baseSet)
    (e' : C'.Index → Trivialization Circle (π Circle P)) [∀ b, MemTrivializationAtlas (e' b)]
    (he' : ∀ b, (C'.openSet b : Set M) ⊆ (e' b).baseSet) :
    (C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom
        (C.transitionClass (NonabelianCechH1.mk (fun a b x ↦ (e a).coordChange (e b) x 1)
          (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ e he))) =
      (C'.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom
        (C'.transitionClass (NonabelianCechH1.mk (fun a b x ↦ (e' a).coordChange (e' b) x 1)
          (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ e' he'))) := by
  -- A smooth good cover `D` refining both `C` and `C'`.
  choose c hc using C.covers
  choose c' hc' using C'.covers
  obtain ⟨D, hD⟩ := exists_smoothGoodCover_refining (I := IM)
    (fun p : C.Index × C'.Index ↦ C.openSet p.1 ⊓ C'.openSet p.2)
    fun x ↦ ⟨(c x, c' x), hc x, hc' x⟩
  choose p hp using hD
  let φ : Limits.FormalCoproduct.mk _ D.openSet ⟶ Limits.FormalCoproduct.mk _ C.openSet :=
    ⟨fun d ↦ (p d).1, fun d ↦ homOfLE ((hp d).trans inf_le_left)⟩
  let φ' : Limits.FormalCoproduct.mk _ D.openSet ⟶ Limits.FormalCoproduct.mk _ C'.openSet :=
    ⟨fun d ↦ (p d).2, fun d ↦ homOfLE ((hp d).trans inf_le_right)⟩
  -- On `D`, both classes are the transition class of the trivializations `e (p d).1`.
  have hf (d : D.Index) : (D.openSet d : Set M) ⊆ (e (p d).1).baseSet :=
    fun _ hx ↦ he _ ((hp d) hx).1
  rw [← homologyMap_cechComplexMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom φ,
    ← homologyMap_cechComplexMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom φ',
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← transitionClass_mk_coordChange_refine φ e he (fun d ↦ e (p d).1) hf,
    ← transitionClass_mk_coordChange_refine φ' e' he' (fun d ↦ e (p d).1) hf]

end Independence

end SmoothGoodCover

section CircleBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  (P : M → Type*) [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  (IM : ModelWithCorners ℝ EM HM) [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless] [ContMDiffFiberBundle ∞ Circle P IM (𝓡 1)]

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IM (𝓡 1)] in
/-- A smooth principal circle bundle is trivialized over the members of some smooth good cover. -/
private theorem exists_smoothGoodCover_subset_baseSet_trivializationAt :
    ∃ (C : SmoothGoodCover IM (M := M)) (u : C.Index → M),
      ∀ a, (C.openSet a : Set M) ⊆ (trivializationAt Circle P (u a)).baseSet := by
  obtain ⟨C, hC⟩ := exists_smoothGoodCover_refining (I := IM)
    (fun x : M ↦ (⟨(trivializationAt Circle P x).baseSet,
      (trivializationAt Circle P x).open_baseSet⟩ : Opens M))
    fun x ↦ ⟨x, mem_baseSet_trivializationAt Circle P x⟩
  choose u hu using hC
  exact ⟨C, u, fun a ↦ hu a⟩

/-- **The transition class of a principal circle bundle in `H²(M; ℤ)`.** For a smooth principal
`Circle`-bundle `P` over a Hausdorff, second countable, finite-dimensional manifold without
boundary, the transition class (`TauCeti.SmoothGoodCover.transitionClass`) of its trivializations
over the members of a smooth good cover, read in singular cohomology `H²(M; ℤ)` through the
comparison with Čech cohomology. It does not depend on the cover or on the trivializations
(`TauCeti.circleBundleTransitionClass_eq`), and it classifies `P` up to smooth equivariant
isomorphism (`TauCeti.circleBundleTransitionClass_eq_iff_exists_equivariant`). The first Chern
class of `P` is this class up to the sign fixed by the character through which its associated line
bundle is formed. -/
def circleBundleTransitionClass :
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
      (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of M) 2) :=
  let h := exists_smoothGoodCover_subset_baseSet_trivializationAt P IM
  (h.choose.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom
    (h.choose.transitionClass (NonabelianCechH1.mk
      (fun a b x ↦ (trivializationAt Circle P (h.choose_spec.choose a)).coordChange
        (trivializationAt Circle P (h.choose_spec.choose b)) x 1)
      (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ _ h.choose_spec.choose_spec)))

open SmoothGoodCover in
variable {P IM} in
/-- **The transition class of a principal circle bundle is computed on any good cover.** For
trivializations `e` of the atlas of `P` over the members of any smooth good cover `C`, the class
`TauCeti.circleBundleTransitionClass P IM` is the transition class of `e` read in singular
cohomology. -/
theorem circleBundleTransitionClass_eq (C : SmoothGoodCover IM (M := M))
    (e : C.Index → Trivialization Circle (π Circle P)) [∀ a, MemTrivializationAtlas (e a)]
    (he : ∀ a, (C.openSet a : Set M) ⊆ (e a).baseSet) :
    circleBundleTransitionClass P IM =
      (C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom
        (C.transitionClass (NonabelianCechH1.mk (fun a b x ↦ (e a).coordChange (e b) x 1)
          (isContMDiffGroupCocycle_coordChange IM (𝓡 1) ∞ e he))) :=
  cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_mk_coordChange_eq
    _ (exists_smoothGoodCover_subset_baseSet_trivializationAt P IM).choose_spec.choose_spec e he

/-- **Principal circle bundles are classified by their transition classes in `H²(M; ℤ)`.** Two
smooth principal `Circle`-bundles `P` and `Q` over a Hausdorff, second countable,
finite-dimensional manifold without boundary are isomorphic, by a `Circle`-equivariant isomorphism
over `M` which is smooth for the charts through the fibre, exactly when their transition classes in
`H²(M; ℤ)` agree. -/
theorem circleBundleTransitionClass_eq_iff_exists_equivariant
    (Q : M → Type*) [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
    [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
    [ContMDiffFiberBundle ∞ Circle Q IM (𝓡 1)] :
    circleBundleTransitionClass P IM = circleBundleTransitionClass Q IM ↔
      ∃ φ : ∀ x, P x ≃ Q x, (∀ x (g : Circle) p, φ x (MulOpposite.op g • p) =
          MulOpposite.op g • φ x p) ∧
        ContMDiff (IM.prod (𝓡 1)) (IM.prod (𝓡 1)) ∞
          (fiberwiseMap (F := Circle) (F' := Circle) fun x ↦ φ x) := by
  obtain ⟨C, u, hu, hu', h⟩ :=
    SmoothGoodCover.exists_transitionClass_mk_coordChange_eq_iff_exists_equivariant (IM := IM) P Q
  rw [← h, circleBundleTransitionClass_eq C _ hu, circleBundleTransitionClass_eq C _ hu']
  exact (ConcreteCategory.bijective_of_isIso
    (C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom).injective.eq_iff

/-- **A principal circle bundle has a global smooth section exactly when its transition class
vanishes.** A smooth principal `Circle`-bundle `P` over a Hausdorff, second countable,
finite-dimensional manifold without boundary has a global section which is smooth for the charts
through the fibre exactly when its transition class in `H²(M; ℤ)` is zero. -/
theorem circleBundleTransitionClass_eq_zero_iff_exists_section :
    circleBundleTransitionClass P IM = 0 ↔
      ∃ s : ∀ x, P x, ContMDiff IM (IM.prod (𝓡 1)) ∞ fun x ↦ homeomorph Circle P ⟨x, s x⟩ := by
  have := Manifold.locallyCompact_of_finiteDimensional IM (M := M)
  obtain ⟨C, u, hu⟩ := exists_smoothGoodCover_subset_baseSet_trivializationAt P IM
  rw [circleBundleTransitionClass_eq C _ hu, (ConcreteCategory.bijective_of_isIso
    (C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom).injective.eq_iff' (map_zero _),
    SmoothGoodCover.transitionClass_eq_zero_iff]
  exact NonabelianCechH1.mk_coordChange_eq_one_iff_exists_section _ hu
    (fun a ↦ (C.openSet a).isOpen) C.covers

section Tensor

variable (Q : M → Type*) [TopologicalSpace (TotalSpace Circle Q)]
  [∀ x, TopologicalSpace (Q x)] [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)]
  [PrincipalBundle Circle Q] [ContMDiffFiberBundle ∞ Circle Q IM (𝓡 1)]

/-- **The transition class of a tensor product is the sum of the transition classes.** For smooth
principal `Circle`-bundles `P` and `Q` over a Hausdorff, second countable, finite-dimensional
manifold without boundary, the transition class of their tensor product `P ⊗ Q`
(`TauCeti.PrincipalBundle.Tensor`) in `H²(M; ℤ)` is the sum of the transition classes of `P` and
`Q`. -/
@[simp]
theorem circleBundleTransitionClass_tensor :
    circleBundleTransitionClass (PrincipalBundle.Tensor Circle P Q) IM =
      circleBundleTransitionClass P IM + circleBundleTransitionClass Q IM := by
  -- A good cover over whose members both `P` and `Q` are trivialized, at common points.
  obtain ⟨C, u, hP, hQ, -⟩ :=
    SmoothGoodCover.exists_transitionClass_mk_coordChange_eq_iff_exists_equivariant (IM := IM) P Q
  rw [circleBundleTransitionClass_eq C
      (fun a ↦ trivializationAt Circle (PrincipalBundle.Tensor Circle P Q) (u a))
      fun a ↦ (Set.subset_inter (hP a) (hQ a)).trans
        (PrincipalBundle.Extend.baseSet_trivializationAt (G := Circle × Circle)
          (P := PrincipalBundle.FiberProd P Q) _ _ (u a)).ge,
    circleBundleTransitionClass_eq C _ hP, circleBundleTransitionClass_eq C _ hQ,
    SmoothGoodCover.transitionClass_mk_coordChange_tensor C u hP hQ, map_add]

/-- **The transition class of the dual bundle is the negative of the transition class.** For a
smooth principal `Circle`-bundle `P` over a Hausdorff, second countable, finite-dimensional
manifold without boundary, the transition class of the inverse bundle `P⁻¹`
(`TauCeti.PrincipalBundle.Inverse`) in `H²(M; ℤ)` is the negative of the transition class of
`P`. -/
@[simp]
theorem circleBundleTransitionClass_inverse :
    circleBundleTransitionClass (PrincipalBundle.Inverse Circle P) IM =
      -circleBundleTransitionClass P IM := by
  obtain ⟨C, u, hu⟩ := exists_smoothGoodCover_subset_baseSet_trivializationAt P IM
  rw [circleBundleTransitionClass_eq C
      (fun a ↦ trivializationAt Circle (PrincipalBundle.Inverse Circle P) (u a))
      fun a ↦ (hu a).trans (PrincipalBundle.Extend.baseSet_trivializationAt _ _ (u a)).ge,
    circleBundleTransitionClass_eq C _ hu,
    SmoothGoodCover.transitionClass_mk_coordChange_inverse C u hu, map_neg]

/-- **Circle bundles isomorphic to a tensor product.** A smooth principal `Circle`-bundle `P` is
isomorphic, by a `Circle`-equivariant isomorphism over `M` which is smooth for the charts through
the fibre, to the tensor product `Q ⊗ R` of two others exactly when its transition class in
`H²(M; ℤ)` is the sum of theirs. Torsion classes are included. -/
theorem circleBundleTransitionClass_eq_add_iff_exists_equivariant
    (R : M → Type*) [TopologicalSpace (TotalSpace Circle R)] [∀ x, TopologicalSpace (R x)]
    [FiberBundle Circle R] [∀ x, MulAction Circleᵐᵒᵖ (R x)] [PrincipalBundle Circle R]
    [ContMDiffFiberBundle ∞ Circle R IM (𝓡 1)] :
    circleBundleTransitionClass P IM =
        circleBundleTransitionClass Q IM + circleBundleTransitionClass R IM ↔
      ∃ φ : ∀ x, P x ≃ PrincipalBundle.Tensor Circle Q R x,
        (∀ x (g : Circle) p, φ x (MulOpposite.op g • p) = MulOpposite.op g • φ x p) ∧
          ContMDiff (IM.prod (𝓡 1)) (IM.prod (𝓡 1)) ∞
            (fiberwiseMap (F := Circle) (F' := Circle) fun x ↦ φ x) := by
  rw [← circleBundleTransitionClass_tensor]
  exact circleBundleTransitionClass_eq_iff_exists_equivariant P IM _

end Tensor

section Pullback

variable {P IM} {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N]
  [ChartedSpace HN N] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [T2Space N]
  [SecondCountableTopology N] [IN.Boundaryless]

open SmoothGoodCover in
/-- **The transition class is natural under smooth pullback.** For a smooth map `f : N → M`, the
transition class in `H²(N; ℤ)` of the pullback `f *ᵖ P` of a smooth principal circle bundle `P` is
the pullback `f^*` of the transition class of `P`. The fibre bundle structure of `f *ᵖ P` uses the
nonemptiness of the fibres of `P`, derived from the structure group
(`TauCeti.nonempty_fiber_of_nonempty`). -/
theorem circleBundleTransitionClass_pullback (f : C^∞⟮IN, N; IM, M⟯) :
    letI (x : M) := nonempty_fiber_of_nonempty Circle P x
    circleBundleTransitionClass ((f : N → M) *ᵖ P) IN =
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2)
        (circleBundleTransitionClass P IM) := by
  let (x : M) := nonempty_fiber_of_nonempty Circle P x
  obtain ⟨C, u, hu⟩ := exists_smoothGoodCover_subset_baseSet_trivializationAt P IM
  -- A good cover `D` of `N` refining the inverse-image cover `f⁻¹(C)`.
  obtain ⟨D, hD⟩ := exists_smoothGoodCover_refining (I := IN)
    (fun a ↦ (Opens.map (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩)).obj (C.openSet a))
    fun y ↦ (C.covers (f y)).imp fun _ h ↦ h
  choose τ hτ using hD
  let φ : Limits.FormalCoproduct.mk _ D.openSet ⟶ Limits.FormalCoproduct.mk _
      fun a ↦ (Opens.map (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩)).obj (C.openSet a) :=
    ⟨τ, fun k ↦ homOfLE (hτ k)⟩
  -- On `D`, the pullback bundle is trivialized by the pullbacks of the trivializations over `C`.
  let e' (k : D.Index) := (trivializationAt Circle P (u (τ k))).pullback f
  have he' (k : D.Index) : (D.openSet k : Set N) ⊆ (e' k).baseSet :=
    fun _ hx ↦ hu (τ k) (hτ k hx)
  have (k : D.Index) : MemTrivializationAtlas (e' k) :=
    Trivialization.memTrivializationAtlas_pullback _ f
  rw [circleBundleTransitionClass_eq D e' he', circleBundleTransitionClass_eq C _ hu,
    NonabelianCechH1.mk_coordChange_pullback f _ hu e' he' τ fun k ↦ hτ k]
  exact cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_refine_comap
    f.contMDiff φ _

/-- **Circle bundles with a class pulled back along a retraction.** Let `f : M → N` be a smooth
map with a smooth section `g : N → M`, `f ∘ g = id`. A smooth principal circle bundle `P` over `M`
has its transition class in the image of `f^* : H²(N; ℤ) → H²(M; ℤ)` exactly when `P` is
isomorphic, by a smooth `Circle`-equivariant isomorphism over `M`, to the pullback along `f` of its
restriction `g *ᵖ P` to `N`. Torsion classes are included: no condition beyond membership in the
image is needed. -/
theorem circleBundleTransitionClass_mem_range_iff_exists_equivariant_pullback
    (f : C^∞⟮IM, M; IN, N⟯) (g : C^∞⟮IN, N; IM, M⟯) (hfg : Function.LeftInverse f g) :
    letI (x : M) := nonempty_fiber_of_nonempty Circle P x
    letI (y : N) := nonempty_fiber_of_nonempty Circle ((g : N → M) *ᵖ P) y
    circleBundleTransitionClass P IM ∈ Set.range
        ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
            (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2)) ↔
      ∃ φ : ∀ x, P x ≃ ((f : M → N) *ᵖ ((g : N → M) *ᵖ P)) x,
        (∀ x (a : Circle) p, φ x (MulOpposite.op a • p) = MulOpposite.op a • φ x p) ∧
          ContMDiff (IM.prod (𝓡 1)) (IM.prod (𝓡 1)) ∞
            (fiberwiseMap (F := Circle) (F' := Circle) fun x ↦ φ x) := by
  let (x : M) := nonempty_fiber_of_nonempty Circle P x
  let (y : N) := nonempty_fiber_of_nonempty Circle ((g : N → M) *ᵖ P) y
  let pf := (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
      (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2)
  let pg := (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
      (TopCat.ofHom ⟨g, g.contMDiff.continuous⟩) 2)
  -- Since `f ∘ g = id`, `g^* ∘ f^* = id` on `H²(N; ℤ)`.
  have hgf (c) : pg (pf c) = c := by
    have h : TopCat.ofHom ⟨g, g.contMDiff.continuous⟩ ≫ TopCat.ofHom ⟨f, f.contMDiff.continuous⟩ =
        𝟙 (TopCat.of N) := by
      ext y
      exact hfg y
    exact TopCat.singularCohomologyMap_singularCohomologyMap_apply_of_comp_eq_id h c
  rw [← circleBundleTransitionClass_eq_iff_exists_equivariant,
    circleBundleTransitionClass_pullback f, circleBundleTransitionClass_pullback g]
  refine ⟨?_, fun h ↦ ⟨_, h.symm⟩⟩
  rintro ⟨c, hc⟩
  rw [← hc]
  exact congrArg pf (hgf c).symm

end Pullback

section Product

variable {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] {HS : Type*}
  [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} {S : Type} [TopologicalSpace S]
  [ChartedSpace HS S] [FiniteDimensional ℝ ES] [IsManifold IS ∞ S] [T2Space S]
  [SecondCountableTopology S] [IS.Boundaryless]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N]
  [ChartedSpace HN N] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [T2Space N]
  [SecondCountableTopology N] [IN.Boundaryless]
  {P : S × N → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P (IS.prod IN) (𝓡 1)]

/-- **Circle bundles on a product with a class pulled back from the second factor.** Let `s₀` be a
point of `S`, and `ι : N → S × N`, `y ↦ (s₀, y)`, the inclusion of the slice `{s₀} × N`. A smooth
principal circle bundle `P` over `S × N` has its transition class in the image of
`pr₂^* : H²(N; ℤ) → H²(S × N; ℤ)` exactly when `P` is isomorphic, by a smooth `Circle`-equivariant
isomorphism over `S × N`, to `pr₂ *ᵖ (ι *ᵖ P)`, the pullback of the restriction of `P` to the
slice. This holds for every class in the image, torsion classes included. -/
theorem circleBundleTransitionClass_mem_range_snd_iff_exists_equivariant_pullback (s₀ : S) :
    letI (x : S × N) := nonempty_fiber_of_nonempty Circle P x
    letI ι : C^∞⟮IN, N; IS.prod IN, S × N⟯ := .prodMk (.const s₀) .id
    letI (y : N) := nonempty_fiber_of_nonempty Circle ((ι : N → S × N) *ᵖ P) y
    letI pr₂ : C^∞⟮IS.prod IN, S × N; IN, N⟯ := .snd
    circleBundleTransitionClass P (IS.prod IN) ∈ Set.range
        ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
            (TopCat.ofHom ⟨pr₂, pr₂.contMDiff.continuous⟩) 2)) ↔
      ∃ φ : ∀ x, P x ≃ ((pr₂ : S × N → N) *ᵖ ((ι : N → S × N) *ᵖ P)) x,
        (∀ x (a : Circle) p, φ x (MulOpposite.op a • p) = MulOpposite.op a • φ x p) ∧
          ContMDiff ((IS.prod IN).prod (𝓡 1)) ((IS.prod IN).prod (𝓡 1)) ∞
            (fiberwiseMap (F := Circle) (F' := Circle) fun x ↦ φ x) :=
  circleBundleTransitionClass_mem_range_iff_exists_equivariant_pullback (P := P)
    (.snd : C^∞⟮IS.prod IN, S × N; IN, N⟯) (.prodMk (.const s₀) .id) fun _ ↦ rfl

end Product

end CircleBundle

section TotalSpace

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  (P : M → Type) [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  (IM : ModelWithCorners ℝ EM HM) [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless] [ContMDiffFiberBundle ∞ Circle P IM (𝓡 1)]

/-- **The transition class dies on the total space.** The pullback of the transition class of a
smooth principal circle bundle `P` to the total space of `P`, along the projection, is zero. -/
theorem singularCohomologyMap_proj_circleBundleTransitionClass_eq_zero :
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj Circle P⟩) 2)
      (circleBundleTransitionClass P IM) = 0 := by
  let (x : M) := nonempty_fiber_of_nonempty Circle P x
  -- The total space, charted through the fibre, is a manifold to which the pullback applies.
  have : T2Space (ManifoldTotalSpace Circle P) := inferInstanceAs (T2Space (TotalSpace Circle P))
  have : SecondCountableTopology (ManifoldTotalSpace Circle P) :=
    inferInstanceAs (SecondCountableTopology (TotalSpace Circle P))
  let p : C^∞⟮IM.prod (𝓡 1), ManifoldTotalSpace Circle P; IM, M⟯ :=
    ⟨fun x ↦ ((homeomorph Circle P).symm x).proj, contMDiff_proj ∞ Circle P IM (𝓡 1)⟩
  have h := circleBundleTransitionClass_pullback (P := P) (IM := IM) p
  -- The pullback of `P` to its own total space has the tautological section `x ↦ x`.
  have h0 : circleBundleTransitionClass ((p : ManifoldTotalSpace Circle P → M) *ᵖ P)
      (IM.prod (𝓡 1)) = 0 :=
    (circleBundleTransitionClass_eq_zero_iff_exists_section _ _).2
      ⟨fun x ↦ ((homeomorph Circle P).symm x).snd,
        (contMDiff_pullback_iff _ p.contMDiff).2 ⟨contMDiff_id,
          contMDiff_id.congr fun x ↦ (homeomorph Circle P).apply_symm_apply x⟩⟩
  -- The projection of the total space is the projection of its charted copy.
  have hp : TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj Circle P⟩ =
      TopCat.ofHom ⟨_, (homeomorph Circle P).continuous⟩ ≫
        TopCat.ofHom ⟨p, p.contMDiff.continuous⟩ := by
    ext x
    rw [ConcreteCategory.comp_apply]
    exact congrArg TotalSpace.proj ((homeomorph Circle P).symm_apply_apply x).symm
  rw [hp, TopCat.singularCohomologyMap_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← h, h0,
    map_zero]

end TotalSpace

section Glued

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {IM : ModelWithCorners ℝ EM HM} [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless] (C : SmoothGoodCover IM (M := M))
  (indexAt : M → C.Index) (hindex : ∀ x, x ∈ C.openSet (indexAt x))

/-- **The transition class of a glued circle bundle.** The principal circle bundle glued from a
smooth circle-valued cocycle `c` on a smooth good cover `C`
(`TauCeti.fiberBundleCoreOfGroupCocycle`) has, as its transition class in `H²(M; ℤ)`, the
transition class of `c` in `H²(C; ℤ_M)` read in singular cohomology. -/
theorem circleBundleTransitionClass_fiberBundleCoreOfGroupCocycle
    {c : C.Index → C.Index → M → Circle}
    (hc : IsContMDiffGroupCocycle IM (𝓡 1) ∞ (fun i ↦ (C.openSet i : Set M)) c) :
    haveI := contMDiffFiberBundle_fiberBundleCoreOfGroupCocycle ∞ IM (𝓡 1) Circle _ c hc.mul_eq
      (fun i ↦ (C.openSet i).isOpen) indexAt hindex hc.continuousOn hc.contMDiffOn
    circleBundleTransitionClass (fiberBundleCoreOfGroupCocycle (fun i ↦ (C.openSet i : Set M)) c
        hc.mul_eq Circle (fun i ↦ (C.openSet i).isOpen) indexAt hindex hc.continuousOn).Fiber IM =
      (C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom
        (C.transitionClass (NonabelianCechH1.mk c hc)) := by
  let Z := fiberBundleCoreOfGroupCocycle (fun i ↦ (C.openSet i : Set M)) c hc.mul_eq Circle
    (fun i ↦ (C.openSet i).isOpen) indexAt hindex hc.continuousOn
  have := contMDiffFiberBundle_fiberBundleCoreOfGroupCocycle ∞ IM (𝓡 1) Circle _ c hc.mul_eq
    (fun i ↦ (C.openSet i).isOpen) indexAt hindex hc.continuousOn hc.contMDiffOn
  have (a : C.Index) : MemTrivializationAtlas (Z.localTriv a) := ⟨⟨a, rfl⟩⟩
  rw [circleBundleTransitionClass_eq C (fun a ↦ Z.localTriv a)
    fun a ↦ (fiberBundleCoreOfGroupCocycle_localTriv_baseSet (fun i ↦ (C.openSet i : Set M)) c
      hc.mul_eq Circle (fun i ↦ (C.openSet i).isOpen) indexAt hindex hc.continuousOn a).ge]
  -- The charts of the glued bundle have the transition functions `c`.
  refine congrArg (fun x ↦ (C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom
    (C.transitionClass x))
    (NonabelianCechH1.mk_eq_mk_iff.2 (IsContMDiffCohomologous.of_eqOn fun a b x hx ↦ ?_))
  rw [fiberBundleCoreOfGroupCocycle_localTriv_coordChange _ _ _ _ _ _ _ _ a b hx, smul_eq_mul,
    mul_one]

/-- **Every integral class is the transition class of a principal circle bundle.** On a Hausdorff,
second countable, finite-dimensional manifold without boundary, every class `y` of `H²(M; ℤ)` is
the transition class of the principal circle bundle glued from some smooth circle-valued cocycle
on any given smooth good cover `C`. Together with
`TauCeti.circleBundleTransitionClass_eq_iff_exists_equivariant`, the transition class is a
bijection from isomorphism classes of smooth principal circle bundles onto `H²(M; ℤ)`. -/
theorem exists_circleBundleTransitionClass_fiberBundleCoreOfGroupCocycle_eq
    (y : (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
      (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of M) 2)) :
    ∃ (c : C.Index → C.Index → M → Circle)
      (hc : IsContMDiffGroupCocycle IM (𝓡 1) ∞ (fun i ↦ (C.openSet i : Set M)) c),
      haveI := contMDiffFiberBundle_fiberBundleCoreOfGroupCocycle ∞ IM (𝓡 1) Circle _ c hc.mul_eq
        (fun i ↦ (C.openSet i).isOpen) indexAt hindex hc.continuousOn hc.contMDiffOn
      circleBundleTransitionClass (fiberBundleCoreOfGroupCocycle (fun i ↦ (C.openSet i : Set M))
        c hc.mul_eq Circle (fun i ↦ (C.openSet i).isOpen) indexAt hindex hc.continuousOn).Fiber
        IM = y := by
  have := Manifold.locallyCompact_of_finiteDimensional IM (M := M)
  obtain ⟨x, rfl⟩ :=
    C.cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_bijective.surjective y
  induction x using NonabelianCechH1.ind with
  | mk c hc => exact ⟨c, hc, circleBundleTransitionClass_fiberBundleCoreOfGroupCocycle C _ _ hc⟩

end Glued

section Existence

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  (IM : ModelWithCorners ℝ EM HM) [IsManifold IM ∞ M] [T2Space M] [SecondCountableTopology M]
  [IM.Boundaryless]

/-- Every class of `H²(M; ℤ)` is the transition class of a smooth principal circle bundle. -/
theorem exists_circleBundleTransitionClass_eq
    (a : (CategoryTheory.forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
      (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of M) 2)) :
    ∃ (Q : M → Type) (_ : TopologicalSpace (TotalSpace Circle Q)) (_ : ∀ x, TopologicalSpace (Q x))
      (_ : FiberBundle Circle Q) (_ : ∀ x, MulAction Circleᵐᵒᵖ (Q x)) (_ : PrincipalBundle Circle Q)
      (_ : ContMDiffFiberBundle ∞ Circle Q IM (𝓡 1)), circleBundleTransitionClass Q IM = a := by
  obtain ⟨C, -⟩ := exists_smoothGoodCover_refining (I := IM) (fun _ : Unit ↦ (⊤ : Opens M))
    fun _ ↦ ⟨(), trivial⟩
  choose indexAt hindex using C.covers
  obtain ⟨c, hc, h⟩ :=
    exists_circleBundleTransitionClass_fiberBundleCoreOfGroupCocycle_eq C indexAt hindex a
  exact ⟨_, _, _, _, _, _, contMDiffFiberBundle_fiberBundleCoreOfGroupCocycle ∞ IM (𝓡 1) Circle _ c
    hc.mul_eq (fun i ↦ (C.openSet i).isOpen) indexAt hindex hc.continuousOn hc.contMDiffOn, h⟩

end Existence

end TauCeti
