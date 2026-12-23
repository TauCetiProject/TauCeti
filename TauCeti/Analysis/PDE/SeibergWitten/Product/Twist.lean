/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Product.Label
public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.FirstChernClass
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.AddCircleProd
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.FirstChernClass
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Transitive

/-!
# Twisted `Spinᶜ` structures on `(ℝ / pℤ) × Y` with pulled-back labels

Let `Y` be a space, `X = (ℝ / pℤ) × Y`, and `s₀` a `Spinᶜ` structure on a real vector bundle over
`X` whose first Chern class is pulled back from `Y` along the projection `pr₂ : X → Y`. For the
canonical `Spinᶜ` structure of an almost complex structure `J`, `c₁(s₀) = c₁(TX, J)`
(`TauCeti.OrthonormalFrameBundle.firstChernClass_canonicalSpinCStructure_eq_firstChernClass`), and
on a symplectic suspension `X_φ = (ℝ / ℤ) × Y_φ` with its block structure this class is pulled back
from `Y_φ` (`TauCeti.SmoothMappingTorus.firstChernClass_suspensionAlmostComplexStructure`). Every
`Spinᶜ` structure inducing the same orientations is a twist `s₀ ⊗ L` of `s₀` by a principal
`U(1)`-bundle `L` (`TauCeti.SpinCStructure.exists_twist_equiv_iff_fiberOrientation_eq`), with
Hermitian line `E = L ×_{U(1)} ℂ`, and

`c₁(s₀ ⊗ L) = c₁(s₀) + 2 c₁(E)`

(`TauCeti.SpinCStructure.firstChernClass_twist`). This file reads the integral pullback of labels
on `X` (`TauCeti.SeibergWitten.two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff`) on
these twists: since the cross summand `H¹(Y; ℤ)` of `H²(X; ℤ)` is torsion-free, the first Chern
class of `s₀ ⊗ L` is pulled back from `Y` if and only if `c₁(E)` is, every torsion class of
`H²(Y; ℤ)` included. The classes are read in `H²(X; ℤ)` through
`TopCat.uliftIntegralCohomologyEquiv`, since first Chern classes take values in `ULift ℤ`.

* **Integral pullback**
  (`TauCeti.SpinCStructure.`
  `firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff`): `s₀ ⊗ L` has a pulled-back
  first Chern class if and only if `E` has.
* **After an injective change of coefficients**, such as `ℤ → ℝ`
  (`TauCeti.SpinCStructure.`
  `homologyMap_firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff`): `E` has a
  pulled-back first Chern class if and only if the real first Chern class of `s₀ ⊗ L` is pulled
  back. So when `c₁(E)` is not pulled back from `Y`, neither is the real first Chern class of
  `s₀ ⊗ L`.
* **The line isomorphism**
  (`TauCeti.SpinCStructure.`
  `firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff_exists_equivariant_pullback`):
  when `Y` is a compact manifold and `L` is smooth, `s₀ ⊗ L` has a pulled-back first Chern class if
  and only if `L` is isomorphic, by a smooth `U(1)`-equivariant isomorphism, to `pr₂^* L_Y` for the
  restriction `L_Y` of `L` to a slice `{s} × Y`, two-torsion included. This is the classification
  of circle bundles over a compact manifold by the first Chern classes of their lines
  (`TauCeti.lineFirstChernClass_mem_range_snd_iff_exists_equivariant_pullback`).
* **Every `Spinᶜ` structure**
  (`TauCeti.SpinCStructure.`
  `firstChernClass_mem_range_singularCohomologyMap_snd_iff_exists_twist`): a `Spinᶜ` structure
  inducing the same orientations as `s₀` has a pulled-back first Chern class if and only if it is
  equivalent to the twist of `s₀` by a principal `U(1)`-bundle whose line has a pulled-back first
  Chern class. Equivalent `Spinᶜ` structures have the same first Chern class
  (`TauCeti.OrthonormalFrameLift.Equiv.firstChernClass_eq`).
* **From a Hermitian connection**
  (`TauCeti.SpinCStructure.`
  `lineFirstChernClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero`): when `Y` is a
  path-connected manifold, if the determinant line of `s₀ ⊗ L` carries a Hermitian connection whose
  real curvature form `f` has no circle component, `ι_{∂ₛ} f = 0`, then `c₁(E)` is pulled back from
  `Y`, two-torsion included. The connection enters through the Euler class of a Hermitian line with
  that connection, assumed equal to `c₁(s₀ ⊗ L)`. For a solution of the unperturbed Seiberg–Witten
  equations on `S¹ × Y` with the product metric and `∫ F_A ∧ F_A ≥ 0`, the energy argument gives
  `ι_{∂ₛ} F_A = 0` (`TauCeti.SeibergWitten.`
  `interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero`).

## Main results

* `TauCeti.SpinCStructure.firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff`: the
  integral pullback of twists.
* `TauCeti.SpinCStructure.`
  `homologyMap_firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff`: the same through
  an injective change of coefficients.
* `TauCeti.SpinCStructure.`
  `firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff_exists_equivariant_pullback`:
  the twisting bundle of a twist with pulled-back first Chern class is the pullback of its
  restriction to a slice.
* `TauCeti.SpinCStructure.firstChernClass_mem_range_singularCohomologyMap_snd_iff_exists_twist`:
  up to equivalence, the `Spinᶜ` structures with pulled-back first Chern classes are the twists
  of `s₀` by principal `U(1)`-bundles whose lines have pulled-back first Chern classes.
* `TauCeti.SpinCStructure.`
  `lineFirstChernClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero`: if the
  determinant line of a twist has a connection without circle curvature, then the first Chern
  class of the twisting line is pulled back.

## References

* S. Baldridge, *Seiberg–Witten invariants, orbifolds, and circle actions*, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem A.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle CategoryTheory CovariantDerivative Limits MonoidalCategory Module
open scoped ContDiff Manifold

-- As in `TauCeti.AlgebraicTopology.Cohomology.AddCircle`: for `k = ℤ`, instance search would
-- otherwise find the `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.SpinCStructure

variable {p : ℝ} [Fact (0 < p)] {Y : Type} [TopologicalSpace Y]
  {F : Type*} {V : AddCircle p × Y → Type}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V]
  [VectorBundle ℝ F V]
  (L : AddCircle p × Y → Type) [TopologicalSpace (TotalSpace Circle L)]
  [∀ x, TopologicalSpace (L x)] [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)]
  [PrincipalBundle Circle L]
  {n : ℕ} [NeZero n]

omit [Fact (0 < p)] in
/-- Read in `H²((ℝ / pℤ) × Y; ℤ)`, the first Chern class of a twist is `2 e - κ` for the class `e`
of the line and `κ = -c₁(s)`, the form of a label. -/
private theorem uliftIntegralCohomologyEquiv_firstChernClass_twist (s : SpinCStructure F V n) :
    (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 (s.twist L).firstChernClass =
      (2 : ℤ) • (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ (AssociatedBundle Circle L ℂ) (finrank_self ℂ)) -
        -(TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass := by
  rw [firstChernClass_twist, map_add, map_nsmul]
  abel

/-- **Integral pullback of twisted `Spinᶜ` structures on `(ℝ / pℤ) × Y`.** Let `s` be a `Spinᶜ`
structure on `(ℝ / pℤ) × Y` whose first Chern class is pulled back from `Y`, and `L` a principal
`U(1)`-bundle with Hermitian line `E`. Then the first Chern class of the twist `s ⊗ L` is pulled
back from `Y` if and only if `c₁(E)` is, every torsion class included: the cross class of
`c₁(s ⊗ L) = c₁(s) + 2 c₁(E)` is twice that of `c₁(E)`, and `H¹(Y; ℤ)` is torsion-free. -/
theorem firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff
    (s : SpinCStructure F V n)
    (hs : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
      (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom) :
    (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 (s.twist L).firstChernClass ∈
        LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
        (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom ↔
      (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ (AssociatedBundle Circle L ℂ) (finrank_self ℂ)) ∈
        LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
        (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom := by
  rw [uliftIntegralCohomologyEquiv_firstChernClass_twist]
  exact SeibergWitten.two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff
    (neg_mem hs)

/-- **Pullback of twisted `Spinᶜ` structures through an injective change of coefficients.** Let `s`
be a `Spinᶜ` structure on `(ℝ / pℤ) × Y` whose first Chern class is pulled back from `Y`, `L` a
principal `U(1)`-bundle with Hermitian line `E`, and `g : ℤ ⟶ M'` injective, for instance `ℤ → ℝ`.
Then `c₁(E)` is pulled back from `Y`, two-torsion included, if and only if the image of
`c₁(s ⊗ L)` in `H²((ℝ / pℤ) × Y; M')` is. -/
theorem homologyMap_firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff
    (s : SpinCStructure F V n)
    (hs : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
      (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom)
    {M' : ModuleCat.{0} ℤ} (g : 𝟙_ (ModuleCat.{0} ℤ) ⟶ M') (hg : Function.Injective g) :
    HomologicalComplex.homologyMap (((TopCat.toSSet.obj (TopCat.of (AddCircle p) ⊗
        TopCat.of Y)).chainComplex (𝟙_ (ModuleCat.{0} ℤ))).linearYonedaObjMap ℤ g) 2
        ((TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 (s.twist L).firstChernClass) ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := M') (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom ↔
      (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ (AssociatedBundle Circle L ℂ) (finrank_self ℂ)) ∈
        LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
        (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom := by
  rw [uliftIntegralCohomologyEquiv_firstChernClass_twist]
  exact SeibergWitten.homologyMap_two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff g
    hg (neg_mem hs)

/-- **The `Spinᶜ` structures on `(ℝ / pℤ) × Y` with pulled-back first Chern classes.** Let `s` be a
`Spinᶜ` structure on `(ℝ / pℤ) × Y` whose first Chern class is pulled back from `Y`, and `t` a
`Spinᶜ` structure inducing the same orientation of every fibre, on a vector bundle with continuous
fibre norms. Then the first Chern class of `t` is pulled back from `Y` if and only if `t` is
equivalent to the twist of `s` by a principal `U(1)`-bundle whose Hermitian line has a first Chern
class pulled back from `Y`. -/
theorem firstChernClass_mem_range_singularCohomologyMap_snd_iff_exists_twist
    [ContinuousFiberNorm F V] (s t : SpinCStructure F V n)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))
    (hst : ∀ x, s.fiberOrientation o x = t.fiberOrientation o x)
    (hs : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
      (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom) :
    (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 t.firstChernClass ∈
        LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
        (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom ↔
      ∃ (L : AddCircle p × Y → Type) (_ : TopologicalSpace (TotalSpace Circle L))
        (_ : ∀ x, TopologicalSpace (L x)) (_ : FiberBundle Circle L)
        (_ : ∀ x, MulAction Circleᵐᵒᵖ (L x)) (_ : PrincipalBundle Circle L),
        Nonempty ((s.twist L).Equiv t) ∧
          (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
              (lineFirstChernClass ℂ (AssociatedBundle Circle L ℂ) (finrank_self ℂ)) ∈
            LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
            (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
            (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom := by
  constructor
  · intro ht
    obtain ⟨L, _, _, _, _, _, ⟨φ⟩⟩ := (exists_twist_equiv_iff_fiberOrientation_eq s t o).2 hst
    refine ⟨L, _, _, _, _, _, ⟨φ⟩, ?_⟩
    rwa [← firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff L s hs,
      φ.firstChernClass_eq]
  · rintro ⟨L, _, _, _, _, _, ⟨φ⟩, hL⟩
    rwa [← φ.firstChernClass_eq,
      firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff L s hs]

section LineIsomorphism

open TauCeti.ManifoldTotalSpace

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H Y] [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y] [IsManifold I ∞ Y]
  [ContMDiffFiberBundle ∞ Circle L (𝓘(ℝ).prod I) (𝓡 1)]

/-- **The twisting bundle of a twist with pulled-back first Chern class is pulled back.** Let `Y`
be a compact manifold, `s` a `Spinᶜ` structure on `(ℝ / pℤ) × Y` whose first Chern class is pulled
back from `Y`, `L` a smooth principal `U(1)`-bundle, `s₀` a point of the circle and
`ι : Y → (ℝ / pℤ) × Y`, `y ↦ (s₀, y)`. Then the first Chern class of the twist `s ⊗ L` is pulled
back from `Y` if and only if `L` is isomorphic, by a smooth `U(1)`-equivariant isomorphism over
`(ℝ / pℤ) × Y`, to `pr₂ *ᵖ (ι *ᵖ L)`, the pullback of its restriction to the slice `{s₀} × Y`.
Two-torsion is included: no condition beyond the pullback of the integral class is needed. -/
theorem firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff_exists_equivariant_pullback
    (s : SpinCStructure F V n)
    (hs : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
      (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom)
    (s₀ : AddCircle p) :
    letI (x : AddCircle p × Y) := nonempty_fiber_of_nonempty Circle L x
    letI ι : C^∞⟮I, Y; 𝓘(ℝ).prod I, AddCircle p × Y⟯ := .prodMk (.const s₀) .id
    letI (y : Y) := nonempty_fiber_of_nonempty Circle ((ι : Y → AddCircle p × Y) *ᵖ L) y
    letI pr₂ : C^∞⟮𝓘(ℝ).prod I, AddCircle p × Y; I, Y⟯ := .snd
    (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 (s.twist L).firstChernClass ∈
        LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
        (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom ↔
      ∃ φ : ∀ x, L x ≃ ((pr₂ : AddCircle p × Y → Y) *ᵖ ((ι : Y → AddCircle p × Y) *ᵖ L)) x,
        (∀ x (a : Circle) q, φ x (MulOpposite.op a • q) = MulOpposite.op a • φ x q) ∧
          ContMDiff ((𝓘(ℝ).prod I).prod (𝓡 1)) ((𝓘(ℝ).prod I).prod (𝓡 1)) ∞
            (fiberwiseMap (F := Circle) (F' := Circle) fun x ↦ φ x) := by
  -- The projection `snd` of the cartesian product in `TopCat` is the smooth projection `pr₂`, by
  -- definition of the cartesian monoidal structure on `TopCat`.
  have hsnd : CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y) =
      TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ := rfl
  rw [firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff L s hs, hsnd]
  exact (TopCat.uliftIntegralCohomologyEquiv_mem_range_singularCohomologyMap_iff _ _ 2 _).trans
    (lineFirstChernClass_mem_range_snd_iff_exists_equivariant_pullback (P := L) (IS := 𝓘(ℝ))
      (IN := I) s₀)

end LineIsomorphism

section Connection

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H Y] [T2Space Y] [IsManifold I ∞ Y]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : AddCircle p × Y → Type} [TopologicalSpace (TotalSpace G W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W (𝓘(ℝ).prod I)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod I) ∞ G W]
  {cov : CovariantDerivative (𝓘(ℝ).prod I) G W} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : AddCircle p × Y, W x →L[ℝ] W x}

open IsHermitianLine in
/-- **A connection without circle curvature on the determinant line of a twist gives a pulled-back
first Chern class of the twisting line.** Let `Y` be a path-connected manifold, `s` a `Spinᶜ`
structure on `(ℝ / pℤ) × Y` whose first Chern class is pulled back from `Y`, and `L` a principal
`U(1)`-bundle with Hermitian line `E`. Let `(W, J, ∇)` be a Hermitian line over `(ℝ / pℤ) × Y`,
oriented by `o` as a complex line, with the first Chern class `c₁(s ⊗ L)`, whose real curvature form
`f` (with `i F_∇ = -f`) satisfies `ι_{∂ₛ} f = 0` for the unit field `∂ₛ = (1, 0)` of the circle
factor. Then `c₁(E)` is pulled back from `Y`, two-torsion included. -/
theorem lineFirstChernClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero
    [PathConnectedSpace Y] (s : SpinCStructure F V n)
    (hs : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
      (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom)
    (hL : cov.IsHermitianLine J) (o : VectorBundleOrientation G W (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (W x),
      b.toBasis.orientation = o x ∧ J x (b 0) = b 1)
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := ℝ)
      (fun _ ↦ ((1 : ℝ), (0 : E))) (cov.lineCurvatureForm J) = 0)
    (hW : o.eulerClass hL.finrank_eq_two = (s.twist L).firstChernClass) :
    (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
        (lineFirstChernClass ℂ (AssociatedBundle Circle L ℂ) (finrank_self ℂ)) ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
      (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom := by
  refine (firstChernClass_twist_mem_range_singularCohomologyMap_snd_iff L s hs).1 ?_
  rw [← hW]
  exact
    uliftIntegralCohomologyEquiv_eulerClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero
      hL o hJo hι

end Connection

end TauCeti.SpinCStructure
