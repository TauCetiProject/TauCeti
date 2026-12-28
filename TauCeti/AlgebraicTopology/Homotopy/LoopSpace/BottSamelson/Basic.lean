/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Pontryagin.RightMultiplication
public import TauCeti.Topology.Constructions.ReducedSuspension
public import TauCeti.Topology.Homotopy.Extension.Basic
public import TauCeti.Topology.PathSpace.Moore.Comparison.Basic
import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ContractibleCover
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Topology.Constructions.UnreducedSuspension.Cones
import TauCeti.Topology.Constructions.UnreducedSuspension.Reduced
import TauCeti.Topology.Homotopy.HomotopyClassGroup.Basic
import TauCeti.Topology.PathSpace.Moore.Comparison.Homotopic

/-!
# The homology of the loop space of a suspension

Let `X` be a space with a closed base point `x₀` which has the homotopy extension property, let `ΣX`
be its reduced suspension, and let `Ω = Ωᴹ(ΣX)` be the space of Moore loops of `ΣX` at its base
point, a topological monoid. Let `μ : X → Ω` be a continuous family of Moore loops such that `μ x`
is a reparametrization of the meridian through `x`, for instance the Moore meridians
`TauCeti.ReducedSuspension.mooreMeridian`. This file computes the homology of `Ω` in terms of right
multiplication by the loops `μ x`.

* For every ring `k` and every `n`, the two maps `Ω × X → Ω` given by `(ω, x) ↦ ω` and
  `(ω, x) ↦ ω * μ x` identify `Hₙ₊₁(Ω × X; k)` with two copies of `Hₙ₊₁(Ω; k)`
  (`TauCeti.ReducedSuspension.bijective_singularHomologyMap_fst_prod_mul_meridian`).
* For a commutative semisimple ring `k`, for instance a field, the Pontryagin product with the
  reduced classes of `X` is an isomorphism
  `⨁_{p + q = n + 1} Hₚ(Ω; k) ⊗ H~_q(X; k) ≅ Hₙ₊₁(Ω; k)`, `b ⊗ a ↦ b · μ_* a`
  (`TauCeti.ReducedSuspension.isIso_pontryaginRightMul_meridian`). More generally this holds
  whenever the Künneth map of `Ω` and `X` is an isomorphism.

The second statement is the inductive step of the theorem of Bott and Samelson, that over a field
and for path-connected `X` the Pontryagin ring `H_*(Ω; k)` is the tensor algebra on `H~_*(X; k)`:
each class of positive degree is in a unique way a sum of products `b · μ_* a`. It does not need `X`
to be path-connected. In degree zero the map is not onto, as the unit of the ring is missing.

The theorem itself, for every commutative ring over which the reduced homology of `X` is flat, is
`TauCeti.ReducedSuspension.isIso_tensorAlgebraToLoopHomology`, in
`TauCeti.AlgebraicTopology.Homotopy.LoopSpace.BottSamelson.TensorAlgebra`. It is deduced from the
James theorem, which rests on the first statement.

## The proof

Pull the space of Moore paths of `ΣX` starting at the base point back along the quotient map
`SX → ΣX` from the unreduced suspension, which is a homotopy equivalence. The total space is then
weakly contractible. Over each of the two open cones covering `SX` the pullback is homotopy
equivalent to `Ω`, and over their intersection to `Ω × X`. A trivialization over the lower cone is
given by the initial segments of the meridians and one over the upper cone by their final segments,
so the two trivializations differ over `x` by multiplication by the whole meridian. The
Mayer–Vietoris sequence of this cover, whose total space has no homology in positive degrees, gives
the first statement (`TauCeti.MoorePathPullback.bijective_singularHomologyMap_snd_prod_mul`). The
second follows from it by the Künneth theorem (`TopCat.isIso_pontryaginRightMul`).

## References

* R. Bott and H. Samelson, *On the Pontryagin product in spaces of paths*, Comment. Math. Helv. 27
  (1953), 320–337.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VII, Section 2.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.J.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory ContinuousMap Function MonoidalCategory Set unitInterval
open scoped NNReal

universe w

namespace TauCeti.ReducedSuspension

variable {X : Type w} [TopologicalSpace X] {x₀ : X}

/-! ### The families of paths over the two cones -/

variable (x₀) in
/-- Over the lower cone, the initial segments of the meridians: the path to `[x, t]` is the
meridian through `x` up to time `t`. -/
private def lowerConePaths :
    C(UnreducedSuspension.lowerCone X, MoorePath (ReducedSuspension X x₀)) :=
  UnreducedSuspension.lowerConeLift
    ⟨fun p ↦ (meridian p.1 : Path (basepoint : ReducedSuspension X x₀) basepoint).toMoorePath
      |>.truncate (toNNReal p.2), by fun_prop⟩ fun x x' ↦ by simp

private theorem lowerConePaths_mk (p : X × I) (hp) :
    lowerConePaths x₀ ⟨UnreducedSuspension.mk X p, hp⟩ =
      (meridian p.1).toMoorePath.truncate (toNNReal p.2) :=
  UnreducedSuspension.lowerConeLift_mk _ _ p hp

variable (x₀) in
/-- Over the upper cone, the final segments of the meridians, reversed: the path to `[x, t]` is the
meridian through `x` run backwards from time `1` to time `t`. -/
private def upperConePaths :
    C(UnreducedSuspension.upperCone X, MoorePath (ReducedSuspension X x₀)) :=
  UnreducedSuspension.upperConeLift
    ⟨fun p ↦ (meridian p.1 : Path (basepoint : ReducedSuspension X x₀) basepoint).toMoorePath
      |>.drop (toNNReal p.2) |>.symm, by fun_prop⟩ fun x x' ↦ by
      simp [MoorePath.drop_of_length_le]

private theorem upperConePaths_mk (p : X × I) (hp) :
    upperConePaths x₀ ⟨UnreducedSuspension.mk X p, hp⟩ =
      ((meridian p.1).toMoorePath.drop (toNNReal p.2)).symm :=
  UnreducedSuspension.upperConeLift_mk _ _ p hp

private theorem source_lowerConePaths (y : UnreducedSuspension.lowerCone X) :
    (lowerConePaths x₀ y).source = basepoint := by
  obtain ⟨y, hy⟩ := y
  induction y using UnreducedSuspension.induction with
  | h p => simp [lowerConePaths_mk]

private theorem target_lowerConePaths (y : UnreducedSuspension.lowerCone X) :
    (lowerConePaths x₀ y).target = UnreducedSuspension.toReduced x₀ y := by
  obtain ⟨y, hy⟩ := y
  induction y using UnreducedSuspension.induction with
  | h p => rw [lowerConePaths_mk, MoorePath.target_truncate, Path.toMoorePath_apply_toNNReal,
      meridian_apply, UnreducedSuspension.toReduced_mk]

private theorem source_upperConePaths (y : UnreducedSuspension.upperCone X) :
    (upperConePaths x₀ y).source = basepoint := by
  obtain ⟨y, hy⟩ := y
  induction y using UnreducedSuspension.induction with
  | h p => simp [upperConePaths_mk]

private theorem target_upperConePaths (y : UnreducedSuspension.upperCone X) :
    (upperConePaths x₀ y).target = UnreducedSuspension.toReduced x₀ y := by
  obtain ⟨y, hy⟩ := y
  induction y using UnreducedSuspension.induction with
  | h p => rw [upperConePaths_mk, MoorePath.target_symm, MoorePath.source_drop,
      Path.toMoorePath_apply_toNNReal, meridian_apply, UnreducedSuspension.toReduced_mk]

variable (x₀) in
/-- The meridians, as a family of Moore loops of length one over the intersection of the cones. -/
private def interConesLoops :
    C(↥(UnreducedSuspension.lowerCone X ∩ UnreducedSuspension.upperCone X),
      MooreLoopSpace (ReducedSuspension X x₀) basepoint) :=
  ⟨fun y ↦ (meridian ((UnreducedSuspension.interConesHomeomorph X).symm y).1).toMooreLoop,
    by fun_prop⟩

private theorem interConesLoops_mk (p : X × I) (hp) :
    interConesLoops x₀ ⟨UnreducedSuspension.mk X p, hp⟩ = (meridian p.1).toMooreLoop := by
  simp [interConesLoops]

/-- The path to `[x, t]` along the meridian through `x`, followed by the rest of that meridian, is
the whole meridian. -/
private theorem toMoorePath_interConesLoops
    (y : ↥(UnreducedSuspension.lowerCone X ∩ UnreducedSuspension.upperCone X)) :
    (interConesLoops x₀ y).toMoorePath =
      (lowerConePaths x₀ ⟨y, y.property.1⟩).trans (upperConePaths x₀ ⟨y, y.property.2⟩).symm
        (by simp [target_lowerConePaths, target_upperConePaths]) := by
  obtain ⟨y, hy⟩ := y
  induction y using UnreducedSuspension.induction with
  | h p => simp [interConesLoops_mk, lowerConePaths_mk, upperConePaths_mk,
      MoorePath.truncate_trans_drop]

/-- **The homology of `Ω ΣX × X`.** Let the base point `x₀` of `X` be closed with the homotopy
extension property, and let `μ` be a family of Moore loops of `ΣX` such that `μ x` is a
reparametrization of the meridian through `x`. For every ring `k`, the maps `(ω, x) ↦ ω` and
`(ω, x) ↦ ω * μ x` identify the homology of `Ω ΣX × X` in each positive degree with two copies of
the homology of `Ω ΣX`. -/
theorem bijective_singularHomologyMap_fst_prod_mul_meridian
    (h : HasHomotopyExtensionProperty ({x₀} : Set X)) (hx₀ : IsClosed ({x₀} : Set X))
    (μ : C(X, MooreLoopSpace (ReducedSuspension X x₀) basepoint))
    (hμ : ∀ x, (μ x).toPath = meridian x) (k : Type w) [Ring k] (n : ℕ) :
    Bijective fun z ↦
      (singularHomologyMap k (n + 1) (ContinuousMap.fst :
        C(MooreLoopSpace (ReducedSuspension X x₀) basepoint × X,
          MooreLoopSpace (ReducedSuspension X x₀) basepoint)) z,
      singularHomologyMap k (n + 1) (⟨fun z ↦ z.1 * μ z.2, by fun_prop⟩ :
        C(MooreLoopSpace (ReducedSuspension X x₀) basepoint × X,
          MooreLoopSpace (ReducedSuspension X x₀) basepoint)) z) := by
  have : Nonempty X := ⟨x₀⟩
  have key := MoorePathPullback.bijective_singularHomologyMap_snd_prod_mul (b := basepoint)
    (UnreducedSuspension.reducedHomotopyEquiv_toFun h hx₀ ▸
      (UnreducedSuspension.reducedHomotopyEquiv h hx₀).isWeakHomotopyEquivalence)
    UnreducedSuspension.isOpen_lowerCone UnreducedSuspension.isOpen_upperCone
    UnreducedSuspension.lowerCone_union_upperCone (lowerConePaths x₀) source_lowerConePaths
    target_lowerConePaths (upperConePaths x₀) source_upperConePaths target_upperConePaths
    (interConesLoops x₀) toMoorePath_interConesLoops k n
  -- the intersection of the cones is homotopy equivalent to `X`
  let e := (Homeomorph.prodComm (MooreLoopSpace (ReducedSuspension X x₀) basepoint)
    X).toHomotopyEquiv.trans ((UnreducedSuspension.interConesHomotopyEquiv X).prodCongr (.refl _))
  have hl (x : X) : interConesLoops x₀ (UnreducedSuspension.interConesHomotopyEquiv X x) =
      (meridian x).toMooreLoop := by
    rw [← interConesLoops_mk (x, half)
      (UnreducedSuspension.coe_interConesHomotopyEquiv x ▸ Subtype.property _)]
    congr 1
    exact Subtype.ext (UnreducedSuspension.coe_interConesHomotopyEquiv x)
  have hloops : (⟨fun x ↦ (meridian x).toMooreLoop, by fun_prop⟩ :
      C(X, MooreLoopSpace (ReducedSuspension X x₀) basepoint)).Homotopic μ :=
    MooreLoopSpace.homotopic_of_toPath_eq fun x ↦ by simp [hμ]
  convert key.comp (e.bijective_singularHomologyMap k (n + 1)) using 1
  funext z
  simp only [Function.comp_apply]
  rw [← singularHomologyMap_comp, ← singularHomologyMap_comp]
  refine Prod.ext ?_ ?_
  · refine DFunLike.congr_fun (congrArg _ (ContinuousMap.ext fun z ↦ ?_)) z
    simp [e]
  · refine (DFunLike.congr_fun (singularHomologyMap_eq_of_homotopic k (n + 1) ?_) z).symm
    convert (Homotopic.refl ContinuousMap.fst).mul (hloops.comp (.refl ContinuousMap.snd)) using 1
    · ext z : 1
      simp [e, hl]
    · ext z : 1
      simp

/-- **The step of the Bott–Samelson theorem, under a Künneth hypothesis.** Let the base point `x₀`
of `X` be closed with the homotopy extension property, and let `μ` be a family of Moore loops of
`ΣX` such that `μ x` is a reparametrization of the meridian through `x`. Then the Pontryagin product
with the reduced classes of `X` is an isomorphism
`⨁_{p + q = n + 1} Hₚ(Ω ΣX; k) ⊗ H~_q(X; k) ≅ Hₙ₊₁(Ω ΣX; k)`, `b ⊗ a ↦ b · μ_* a`.

The Künneth map of `Ω ΣX` and `X` has to be an isomorphism in degree `n + 1`, as it is when the
homology of `Ω ΣX` is flat (`TopCat.isIso_singularHomologyKunneth_of_flat`) or `k` is semisimple
(`TopCat.isIso_singularHomologyKunneth`). The semisimple case is
`TauCeti.ReducedSuspension.isIso_pontryaginRightMul_meridian`. -/
theorem isIso_pontryaginRightMul_meridian_of_isIso_singularHomologyKunneth
    (h : HasHomotopyExtensionProperty ({x₀} : Set X)) (hx₀ : IsClosed ({x₀} : Set X))
    (μ : C(X, MooreLoopSpace (ReducedSuspension X x₀) basepoint))
    (hμ : ∀ x, (μ x).toPath = meridian x) (k : Type w) [CommRing k] (n : ℕ)
    [IsIso (TopCat.singularHomologyKunneth
      (TopCat.of (MooreLoopSpace (ReducedSuspension X x₀) basepoint)) (TopCat.of X)
      (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) (n + 1))] :
    IsIso (TopCat.pontryaginRightMul k (TopCat.ofHom μ) (n + 1)) := by
  let Ω := TopCat.of (MooreLoopSpace (ReducedSuspension X x₀) basepoint)
  -- the space underlying `Ω ⊗ X` is `Ω × X`, and its first projection is that of the product, by
  -- the definition of the cartesian structure of `TopCat`
  have hfst : CartesianMonoidalCategory.fst Ω (TopCat.of X) = TopCat.ofHom ContinuousMap.fst := rfl
  have hmul : Ω ◁ TopCat.ofHom μ ≫ MonObj.mul (X := Ω) =
      TopCat.ofHom ⟨fun z ↦ z.1 * μ z.2, by fun_prop⟩ :=
    ConcreteCategory.hom_ext _ _ fun z ↦ by
      rw [ConcreteCategory.comp_apply, TopCat.of_mul_apply, TopCat.whiskerLeft_apply]
      -- both sides are now `z.1 * μ z.2`, the right one by evaluating `TopCat.ofHom`
      rfl
  have hbij := bijective_singularHomologyMap_fst_prod_mul_meridian h hx₀ μ hμ k n
  simp only [singularHomologyMap_eq_singularHomologyFunctor_map] at hbij
  refine TopCat.isIso_pontryaginRightMul k _ _ ?_
  rw [hfst, hmul]
  -- the unit `𝟙_ (ModuleCat k)` is the module `ModuleCat.of k k` by definition
  exact hbij

/-- **The step of the Bott–Samelson theorem.** Let the base point `x₀` of `X` be closed with the
homotopy extension property, let `μ` be a family of Moore loops of `ΣX` such that `μ x` is a
reparametrization of the meridian through `x`, and let `k` be a commutative semisimple ring, for
instance a field. Then the Pontryagin product with the reduced classes of `X` is an isomorphism
`⨁_{p + q = n + 1} Hₚ(Ω ΣX; k) ⊗ H~_q(X; k) ≅ Hₙ₊₁(Ω ΣX; k)`, `b ⊗ a ↦ b · μ_* a`. -/
theorem isIso_pontryaginRightMul_meridian
    (h : HasHomotopyExtensionProperty ({x₀} : Set X)) (hx₀ : IsClosed ({x₀} : Set X))
    (μ : C(X, MooreLoopSpace (ReducedSuspension X x₀) basepoint))
    (hμ : ∀ x, (μ x).toPath = meridian x) (k : Type w) [CommRing k] [IsSemisimpleRing k] (n : ℕ) :
    IsIso (TopCat.pontryaginRightMul k (TopCat.ofHom μ) (n + 1)) :=
  isIso_pontryaginRightMul_meridian_of_isIso_singularHomologyKunneth h hx₀ μ hμ k n

end TauCeti.ReducedSuspension
