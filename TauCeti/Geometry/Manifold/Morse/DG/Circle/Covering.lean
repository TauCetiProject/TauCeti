/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Transport
public import TauCeti.Geometry.Manifold.Morse.DG.Circle.Classical
public import TauCeti.Geometry.Manifold.Morse.DG.Circle.Signed

/-!
# DG Morse homology of the circle with coefficients in the fibre chains of a covering

Let `X` be a pseudo-gradient adapted to the height function `circleCos` of the circle
`S¹ = ℝ ⧸ 2πℤ`, with its maximum at `0` and its minimum at `π`, let `S` be a twisting chain system
on its trajectory spaces, and let `θ` be a map from the circle to a space `Y` sending both critical
points to `y₀`. For a map `p : E → Y`, the coefficients of the fibration theorem of Barraud, Damian,
Humilière and Oancea are the chains `C_*(F')` on the fibre over `y₀` of the Moore-path replacement
of `p` (`TauCeti.fibrationLocalSystem`). This file computes the DG Morse homology `H_*(S¹; C_*(F'))`
of the cosine when `p` is a covering map.

A covering map has a transitive Moore lifting function, and transport along it is a
quasi-isomorphism from `C_*(F')` onto the chains `C_*(F)` on the fibre `F = p⁻¹(y₀)` itself
(`TauCeti.isQuasiIso_transportLocalSystemHom`), which is the free module `R[F]` in degree zero with
`π₁(Y, y₀)` acting by the linear extension of the monodromy
(`IsCoveringMap.representation_comp_liftingLocalSystemEquiv`). Since the Barraud–Cornea cocycle
is semi-free, transport induces an isomorphism of DG Morse homology, and the computation of the
DG Morse homology of the circle with coefficients concentrated in degree zero applies. Write `t`
for the image under `θ` of the class of the loop once around the circle and `σ` for the monodromy
permutation of `t⁻¹` on `F`. When `S` gives the two trajectories from the maximum (of index `1`)
to the minimum (of index `0`) opposite unit coefficients:

* `H₀(S¹; C_*(F'))` is the module of coinvariants `R[F] ⧸ range (σ - 1)`
  (`TauCeti.IsAdaptedPseudoGradient.circleCosCoveringHomologyZeroLinearEquiv`);
* `H₁(S¹; C_*(F'))`, the homology in cohomological degree `-1`, is the module of invariants
  `ker (σ - 1)` (`TauCeti.IsAdaptedPseudoGradient.circleCosCoveringHomologyNegOneLinearEquiv`);
* the homology vanishes in all other degrees, for every twisting chain system
  (`isZero_circleCos_homology_fibrationLocalSystem_of_isCoveringMap`).

So `H_*(S¹; C_*(F'))` is the homology of the circle with local coefficients in the permutation
module of the monodromy. Classically this is the homology of the total space `E`, as the fibration
theorem predicts. That identification is not made here in general; for the double cover below
the result is `R` in degrees `0` and `-1`, the homology of the circle.

**The double cover.** For the double cover `x ↦ 2 • x` of `ℝ ⧸ ℤ` (`TauCeti.addCircleDoubleCover`),
whose fibre over `0` has two points exchanged by the generator, and `θ` carrying the loop once
around `S¹` to the generator, the DG Morse homology with coefficients in `C_*(F')` is `R` in
degrees `0` and `-1`
(`nonempty_circleCos_homology_fibrationLocalSystem_addCircleDoubleCover`):
the homology of the total space `S¹` of the cover, as the fibration theorem
`H_*(B; C_*(F')) ≅ H_*(E)` predicts, and not `R²` in each degree, the homology of `S¹ ⊔ S¹` that
the trivial action would give. The hypotheses hold for the collapse of the upper half-circle
(`TauCeti.circleCosArcCollapseUnit`) and for every integral representing chain system of the
cosine, which gives each trajectory its sign for a choice of orientations
(`TauCeti.IsAdaptedPseudoGradient.exists_zeroEquiv_chain_circleCos_eq`); such systems exist
(`TauCeti.IsAdaptedPseudoGradient.exists_twistingChainSystem_circleCos`). For them the computation
holds with no further hypothesis
(`nonempty_circleCos_homology_fibrationLocalSystem_addCircleDoubleCover_of_trajectorySign`).

The lemmas named without namespace above are in the namespace `TauCeti.IsAdaptedPseudoGradient`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `circleCosCoveringHomologyZeroLinearEquiv`: for a covering map, `H₀(S¹; C_*(F'))` is the
  module of coinvariants of the monodromy.
* `circleCosCoveringHomologyNegOneLinearEquiv`: for a covering map, the homology of degree `-1`
  is the module of invariants of the monodromy.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isZero_circleCos_homology_fibrationLocalSystem_of_isCoveringMap`: for a covering map, the
  homology vanishes outside degrees `0` and `-1`.
* `coe_circleCosCoveringHomologyNegOneLinearEquiv_homologyπ`,
  `circleCosCoveringHomologyZeroLinearEquiv_homologyπ`: the two equivalences read off the value of a
  cycle at the maximum, respectively the minimum, transported onto the fibre of the covering.
* `nonempty_circleCos_homology_fibrationLocalSystem_addCircleDoubleCover`: for the double cover of
  the circle, the homology is `R` in degrees `0` and `-1`.
* `nonempty_circleCos_homology_fibrationLocalSystem_addCircleDoubleCover_of_trajectorySign`: the
  same for the collapse of the upper half-circle and every integral representing chain system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1, the
  fibration theorem).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §1.3 (the monodromy action
  on the fibre of a covering) and Section 3.H (homology with local coefficients).
-/

public section

universe u

open CategoryTheory Set
open scoped Manifold Real

namespace TauCeti

local instance morseDGCircleCoveringTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

namespace IsAdaptedPseudoGradient

variable {X : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX : IsAdaptedPseudoGradient circleCos X) {ι : Type*} {c : ι → ℝ}
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ) circleCos,
    Ioo (circleCos y) (circleCos x) ⊆ closure (range c))

/-! ### Coverings of a space receiving the circle -/

section Covering

variable {Y : TopCat.{u}} {θ : C(AddCircle (2 * π), Y)} {y₀ : Y}
  {R : Type u} [CommRing R] {ind : criticalPoints 𝓘(ℝ) circleCos → ℤ}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c i ≠ circleCos x)
  (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
  {E : Type u} [TopologicalSpace E] {p : C(E, Y)} (hp : IsCoveringMap p)
  (hmax : ind circleCosMaxCrit = 1) (hmin : ind circleCosMinCrit = 0)

/-- Transport along the lifting function of a covering map identifies the DG Morse homology of the
cosine with coefficients in the chains `C_*(F')` on the fibre of the Moore-path replacement with
that with coefficients in the chains on the fibre of the covering. -/
private noncomputable def homologyTransportIso (n : ℤ) :
    letI := (hp.isTransitive hp.mooreLiftingFunction).mulAction y₀
    letI := (hp.isTransitive hp.mooreLiftingFunction).continuousSMul y₀
    ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
        (fibrationLocalSystem R p y₀).differential
        (fibrationLocalSystem R p y₀).isDGRightModule).homology n ≅
      ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
        (liftingLocalSystem (R := R) (hp.isTransitive hp.mooreLiftingFunction) y₀).differential
        (liftingLocalSystem (R := R) (hp.isTransitive hp.mooreLiftingFunction)
          y₀).isDGRightModule).homology n :=
  letI := (hp.isTransitive hp.mooreLiftingFunction).mulAction y₀
  letI := (hp.isTransitive hp.mooreLiftingFunction).continuousSMul y₀
  haveI := (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc
    S).quasiIso_twistedCochainComplexMap _ _
      (isQuasiIso_transportLocalSystemHom (R := R) (hp.isTransitive hp.mooreLiftingFunction) y₀)
  asIso (HomologicalComplex.homologyMap
    ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplexMap _ _
      (transportLocalSystemHom (R := R) (hp.isTransitive hp.mooreLiftingFunction) y₀)) n)

/-- `homologyTransportIso` sends the class of a cycle to the class of the transported cycle. -/
private theorem homologyTransportIso_hom_homologyπ (n : ℤ)
    (z : ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
      (fibrationLocalSystem R p y₀).differential
      (fibrationLocalSystem R p y₀).isDGRightModule).cycles n) :
    letI := (hp.isTransitive hp.mooreLiftingFunction).mulAction y₀
    letI := (hp.isTransitive hp.mooreLiftingFunction).continuousSMul y₀
    (homologyTransportIso hX hdense hθ hc S hp n).hom
        (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
          (fibrationLocalSystem R p y₀).differential
          (fibrationLocalSystem R p y₀).isDGRightModule).homologyπ n z) =
      ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
        (liftingLocalSystem (R := R) (hp.isTransitive hp.mooreLiftingFunction) y₀).differential
        (liftingLocalSystem (R := R) (hp.isTransitive hp.mooreLiftingFunction)
          y₀).isDGRightModule).homologyπ n
        (HomologicalComplex.cyclesMap
          ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplexMap _ _
            (transportLocalSystemHom (R := R) (hp.isTransitive hp.mooreLiftingFunction) y₀)) n
          z) := by
  let := (hp.isTransitive hp.mooreLiftingFunction).mulAction y₀
  let := (hp.isTransitive hp.mooreLiftingFunction).continuousSMul y₀
  rw [homologyTransportIso, asIso_hom, ← ConcreteCategory.comp_apply,
    HomologicalComplex.homologyπ_naturality, ConcreteCategory.comp_apply]

/-- The transported cycle is, at each critical point, the transport of the value of the cycle. -/
private theorem twistedCochainComplexXEquiv_iCycles_cyclesMap_apply (n : ℤ)
    (z : ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
      (fibrationLocalSystem R p y₀).differential
      (fibrationLocalSystem R p y₀).isDGRightModule).cycles n)
    (x : criticalPoints 𝓘(ℝ) circleCos) :
    letI := (hp.isTransitive hp.mooreLiftingFunction).mulAction y₀
    letI := (hp.isTransitive hp.mooreLiftingFunction).continuousSMul y₀
    (twistedCochainComplexXEquiv
        (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).mem_graded
        (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twisting
        (liftingLocalSystem (R := R) (hp.isTransitive hp.mooreLiftingFunction) y₀).isDGRightModule
        n (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
          (liftingLocalSystem (R := R) (hp.isTransitive hp.mooreLiftingFunction) y₀).differential
          (liftingLocalSystem (R := R) (hp.isTransitive hp.mooreLiftingFunction)
            y₀).isDGRightModule).iCycles n
          (HomologicalComplex.cyclesMap
            ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplexMap _ _
              (transportLocalSystemHom (R := R) (hp.isTransitive hp.mooreLiftingFunction) y₀)) n
            z)) : _ → liftingLocalSystem (R := R) (hp.isTransitive hp.mooreLiftingFunction) y₀) x =
      transportLocalSystemHom (R := R) (hp.isTransitive hp.mooreLiftingFunction) y₀
        ((twistedCochainComplexXEquiv
          (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).mem_graded
          (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twisting
          (fibrationLocalSystem R p y₀).isDGRightModule n
          (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
            (fibrationLocalSystem R p y₀).differential
            (fibrationLocalSystem R p y₀).isDGRightModule).iCycles n z) :
          _ → fibrationLocalSystem R p y₀) x) := by
  let := (hp.isTransitive hp.mooreLiftingFunction).mulAction y₀
  let := (hp.isTransitive hp.mooreLiftingFunction).continuousSMul y₀
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply,
    Function.comp_apply]

include hp hmax hmin in
/-- **The DG Morse homology of the circle with coefficients in the fibre chains of a covering
vanishes outside degrees `0` and `-1`.** For a covering map `p : E → Y`, transport identifies the
chains `C_*(F')` on the fibre of the Moore-path replacement with the chains on the fibre of `p`,
which are concentrated in degree zero, so the DG Morse complex of the cosine, graded with the
maximum in index `1` and the minimum in index `0`, has no homology in other degrees. -/
theorem isZero_circleCos_homology_fibrationLocalSystem_of_isCoveringMap {n : ℤ} (h₀ : n ≠ 0)
    (h₁ : n ≠ -1) :
    Limits.IsZero
      (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
        (fibrationLocalSystem R p y₀).differential
        (fibrationLocalSystem R p y₀).isDGRightModule).homology n) :=
  let := (hp.isTransitive hp.mooreLiftingFunction).mulAction y₀
  let := (hp.isTransitive hp.mooreLiftingFunction).continuousSMul y₀
  ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc
      S).isZero_twistedCochainComplex_homology_of_isConcentratedInDegreeZero
    eq_circleCosMaxCrit_or_eq_circleCosMinCrit hmax hmin
    (hp.isConcentratedInDegreeZero_liftingLocalSystem R hp.mooreLiftingFunction y₀) h₀ h₁).of_iso
    (homologyTransportIso hX hdense hθ hc S hp n)

variable {r : R}
  (hS₁ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c 1) = r)
  (hS₂ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c (-1)) = -r)
  (hr : IsUnit r)

/-- **The DG Morse homology of the circle with coefficients in the fibre chains of a covering is
the module of coinvariants of the monodromy in degree `0`.** Let `p : E → Y` be a covering map and
let `S` give the two trajectories from the maximum to the minimum opposite unit coefficients `r`
and `-r`. Then the homology of degree `0` of the DG Morse complex of the cosine with coefficients
in the chains `C_*(F')` on the fibre of the Moore-path replacement of `p` is
`R[F] ⧸ range (σ - 1)`, where `F = p⁻¹(y₀)` and `σ` is the monodromy permutation of `t⁻¹`, for
`t` the image under `θ` of the class of the loop once around the circle. -/
noncomputable def circleCosCoveringHomologyZeroLinearEquiv :
    ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
        (fibrationLocalSystem R p y₀).differential
        (fibrationLocalSystem R p y₀).isDGRightModule).homology 0 ≃ₗ[R]
      ({e // p e = y₀} →₀ R) ⧸ LinearMap.range (Finsupp.lmapDomain R R
        (fun f : {e // p e = y₀} ↦ (⟨hp.monodromy (FundamentalGroup.mapOfEq θ
            (hθ circleCosMaxCrit) (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop))⁻¹.asHom
            ⟨f, f.property⟩, (hp.monodromy (FundamentalGroup.mapOfEq θ
            (hθ circleCosMaxCrit) (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop))⁻¹.asHom
            ⟨f, f.property⟩).property⟩ : {e // p e = y₀})) - 1) :=
  letI := (hp.isTransitive hp.mooreLiftingFunction).mulAction y₀
  letI := (hp.isTransitive hp.mooreLiftingFunction).continuousSMul y₀
  (homologyTransportIso hX hdense hθ hc S hp 0).toLinearEquiv ≪≫ₗ
    hX.circleCosHomologyZeroLinearEquiv hdense hθ hc S
      (hp.isConcentratedInDegreeZero_liftingLocalSystem R hp.mooreLiftingFunction y₀)
      hS₁ hS₂ hmax hmin hr ≪≫ₗ
    Submodule.Quotient.equiv _ _ (hp.liftingLocalSystemEquiv R hp.mooreLiftingFunction y₀).symm
      (hp.map_range_representation_sub_one_liftingLocalSystemEquiv _ _ _)

/-- **The DG Morse homology of the circle with coefficients in the fibre chains of a covering is
the module of invariants of the monodromy in degree `-1`.** Let `p : E → Y` be a covering map and
let `S` give the two trajectories from the maximum to the minimum opposite unit coefficients `r`
and `-r`. Then the homology of degree `-1` of the DG Morse complex of the cosine with coefficients
in the chains `C_*(F')` on the fibre of the Moore-path replacement of `p` is `ker (σ - 1)`, where
`σ` is the monodromy permutation of `t⁻¹` on `R[F]`, `F = p⁻¹(y₀)`, for `t` the image under `θ`
of the class of the loop once around the circle. -/
noncomputable def circleCosCoveringHomologyNegOneLinearEquiv :
    ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
        (fibrationLocalSystem R p y₀).differential
        (fibrationLocalSystem R p y₀).isDGRightModule).homology (-1) ≃ₗ[R]
      LinearMap.ker (Finsupp.lmapDomain R R
        (fun f : {e // p e = y₀} ↦ (⟨hp.monodromy (FundamentalGroup.mapOfEq θ
            (hθ circleCosMaxCrit) (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop))⁻¹.asHom
            ⟨f, f.property⟩, (hp.monodromy (FundamentalGroup.mapOfEq θ
            (hθ circleCosMaxCrit) (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop))⁻¹.asHom
            ⟨f, f.property⟩).property⟩ : {e // p e = y₀})) - 1) :=
  letI := (hp.isTransitive hp.mooreLiftingFunction).mulAction y₀
  letI := (hp.isTransitive hp.mooreLiftingFunction).continuousSMul y₀
  (homologyTransportIso hX hdense hθ hc S hp (-1)).toLinearEquiv ≪≫ₗ
    hX.circleCosHomologyNegOneLinearEquiv hdense hθ hc S
      (hp.isConcentratedInDegreeZero_liftingLocalSystem R hp.mooreLiftingFunction y₀)
      hS₁ hS₂ hmax hmin hr ≪≫ₗ
    LinearEquiv.ofSubmodules (hp.liftingLocalSystemEquiv R hp.mooreLiftingFunction y₀).symm _ _
      (hp.map_ker_representation_sub_one_liftingLocalSystemEquiv _ _ _)

/-- The equivalence `circleCosCoveringHomologyZeroLinearEquiv` sends the class of a cycle to the
class of `r⁻¹ g v`, read in the basis of points of the fibre, where `v` is the value of the cycle
at the minimum transported onto the fibre of the covering and `g` is the class of the loop traced
by `θ` along the upper half-circle. -/
@[simp]
theorem circleCosCoveringHomologyZeroLinearEquiv_homologyπ
    (z : ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
      (fibrationLocalSystem R p y₀).differential
      (fibrationLocalSystem R p y₀).isDGRightModule).cycles 0) :
    hX.circleCosCoveringHomologyZeroLinearEquiv hdense hθ hc S hp hmax hmin hS₁ hS₂ hr
        (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
          (fibrationLocalSystem R p y₀).differential
          (fibrationLocalSystem R p y₀).isDGRightModule).homologyπ 0 z) =
      Submodule.Quotient.mk ((hp.liftingLocalSystemEquiv R hp.mooreLiftingFunction y₀).symm
        ((hr.unit⁻¹ : Rˣ) •
          (hp.isConcentratedInDegreeZero_liftingLocalSystem R hp.mooreLiftingFunction
            y₀).representation (MooreLoopSpace.fundamentalGroupHom y₀
              (circleCosHalfLoop θ (hθ circleCosMaxCrit) (hθ circleCosMinCrit) 1))
          (transportLocalSystemHom (R := R) (hp.isTransitive hp.mooreLiftingFunction) y₀
            ((twistedCochainComplexXEquiv
              (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).mem_graded
              (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twisting
              (fibrationLocalSystem R p y₀).isDGRightModule 0
              (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
                (fibrationLocalSystem R p y₀).differential
                (fibrationLocalSystem R p y₀).isDGRightModule).iCycles 0 z) :
              _ → fibrationLocalSystem R p y₀) circleCosMinCrit)))) := by
  let := (hp.isTransitive hp.mooreLiftingFunction).mulAction y₀
  let := (hp.isTransitive hp.mooreLiftingFunction).continuousSMul y₀
  rw [circleCosCoveringHomologyZeroLinearEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, homologyTransportIso_hom_homologyπ,
    circleCosHomologyZeroLinearEquiv_homologyπ, twistedCochainComplexXEquiv_iCycles_cyclesMap_apply,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]

/-- The equivalence `circleCosCoveringHomologyNegOneLinearEquiv` sends the class of a cycle to its
value at the maximum, transported onto the fibre of the covering and read in the basis of points
of the fibre. -/
@[simp]
theorem coe_circleCosCoveringHomologyNegOneLinearEquiv_homologyπ
    (z : ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
      (fibrationLocalSystem R p y₀).differential
      (fibrationLocalSystem R p y₀).isDGRightModule).cycles (-1)) :
    (hX.circleCosCoveringHomologyNegOneLinearEquiv hdense hθ hc S hp hmax hmin hS₁ hS₂ hr
        (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
          (fibrationLocalSystem R p y₀).differential
          (fibrationLocalSystem R p y₀).isDGRightModule).homologyπ (-1) z) :
        {e // p e = y₀} →₀ R) =
      (hp.liftingLocalSystemEquiv R hp.mooreLiftingFunction y₀).symm
        (transportLocalSystemHom (R := R) (hp.isTransitive hp.mooreLiftingFunction) y₀
          ((twistedCochainComplexXEquiv
            (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).mem_graded
            (hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twisting
            (fibrationLocalSystem R p y₀).isDGRightModule (-1)
            (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
              (fibrationLocalSystem R p y₀).differential
              (fibrationLocalSystem R p y₀).isDGRightModule).iCycles (-1) z) :
            _ → fibrationLocalSystem R p y₀) circleCosMaxCrit)) := by
  let := (hp.isTransitive hp.mooreLiftingFunction).mulAction y₀
  let := (hp.isTransitive hp.mooreLiftingFunction).continuousSMul y₀
  rw [circleCosCoveringHomologyNegOneLinearEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.ofSubmodules_apply, Iso.toLinearEquiv_apply,
    homologyTransportIso_hom_homologyπ, coe_circleCosHomologyNegOneLinearEquiv_homologyπ,
    twistedCochainComplexXEquiv_iCycles_cyclesMap_apply]

end Covering

/-! ### The double cover of the circle -/

section DoubleCover

variable {R : Type} [CommRing R] {ind : criticalPoints 𝓘(ℝ) circleCos → ℤ} {r : R}
  {θ : C(AddCircle (2 * π), TopCat.of (AddCircle (1 : ℝ)))}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ x = ((0 : ℝ) : AddCircle (1 : ℝ)))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c i ≠ circleCos x)
  (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
  (hS₁ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c 1) = r)
  (hS₂ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c (-1)) = -r)

include hS₁ hS₂ in
/-- **The DG Morse homology of the circle with coefficients in the fibre chains of its double
cover is the homology of the circle.** Let `θ` send both critical points of the cosine to
`0 ∈ ℝ ⧸ ℤ` and carry the class of the loop once around `S¹ = ℝ ⧸ 2πℤ` to the generator
`[t ↦ t]` of `π₁(ℝ ⧸ ℤ)`, and let `S` give the two trajectories from the maximum (of index `1`) to
the minimum (of index `0`) opposite unit coefficients `r` and `-r`. With coefficients in the DG
local system `C_*(F')` of the double cover `x ↦ 2 • x` of `ℝ ⧸ ℤ`, the chains on the fibre of its
Moore-path replacement, the DG Morse complex of the cosine has homology `R` in degrees `0` and
`-1`: through the grading bridge `C^{-q} = C_q`, the homology of the total space `S¹` of the
cover, as the fibration theorem `H_*(B; C_*(F')) ≅ H_*(E)` predicts. -/
theorem nonempty_circleCos_homology_fibrationLocalSystem_addCircleDoubleCover
    (hmax : ind circleCosMaxCrit = 1) (hmin : ind circleCosMinCrit = 0) (hr : IsUnit r)
    (ht : FundamentalGroup.mapOfEq θ (hθ circleCosMaxCrit)
        (MooreLoopSpace.fundamentalGroupHom 0 circleCosLoop) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 1))) :
    Nonempty (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
          (fibrationLocalSystem R (B := TopCat.of (AddCircle (1 : ℝ))) addCircleDoubleCover
            ((0 : ℝ) : AddCircle (1 : ℝ))).differential
          (fibrationLocalSystem R (B := TopCat.of (AddCircle (1 : ℝ))) addCircleDoubleCover
            ((0 : ℝ) : AddCircle (1 : ℝ))).isDGRightModule).homology 0 ≃ₗ[R] R) ∧
      Nonempty (((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).twistedCochainComplex
          (fibrationLocalSystem R (B := TopCat.of (AddCircle (1 : ℝ))) addCircleDoubleCover
            ((0 : ℝ) : AddCircle (1 : ℝ))).differential
          (fibrationLocalSystem R (B := TopCat.of (AddCircle (1 : ℝ))) addCircleDoubleCover
            ((0 : ℝ) : AddCircle (1 : ℝ))).isDGRightModule).homology (-1) ≃ₗ[R] R) := by
  obtain ⟨⟨e₀⟩, ⟨e₁⟩⟩ := hX.nonempty_circleCos_homology_linearEquiv_addCircleDoubleCover hdense hθ
    hc S hS₁ hS₂ (isCoveringMap_addCircleDoubleCover.mooreLiftingFunction
      (B := TopCat.of (AddCircle (1 : ℝ)))) hmax hmin hr ht
  -- Transport identifies the homology with that for the chains on the fibre of the cover.
  have e (n : ℤ) := (homologyTransportIso hX hdense hθ hc S
    (p := (addCircleDoubleCover : C(AddCircle (1 : ℝ), TopCat.of (AddCircle (1 : ℝ)))))
    isCoveringMap_addCircleDoubleCover n).toLinearEquiv
  exact ⟨⟨(e 0).trans e₀⟩, ⟨(e (-1)).trans e₁⟩⟩

end DoubleCover

section Representing

variable {R : Type} [CommRing R]

/-- **The fibration theorem for the double cover of the circle, for the representing chain
systems.** Let `θ` be the collapse of the upper half-circle onto `ℝ ⧸ ℤ`, and let `S` be a twisting
chain system on the trajectory spaces of the cosine, graded by the Morse index, giving each
trajectory between critical points of consecutive index its sign for orientations `𝔬` of the
unstable manifolds; such systems exist
(`TauCeti.IsAdaptedPseudoGradient.exists_twistingChainSystem_circleCos`).
With coefficients in the chains `C_*(F')` on the fibre of the Moore-path replacement of the double
cover `x ↦ 2 • x` of `ℝ ⧸ ℤ`, the DG Morse complex of the cosine has homology `R` in degrees `0` and
`-1`, the homology of the total space `S¹` of the cover. -/
theorem nonempty_circleCos_homology_fibrationLocalSystem_addCircleDoubleCover_of_trajectorySign
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c i ≠ circleCos x)
    (𝔬 : MorseOrientation circleCos X)
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ) circleCos ↦
      (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
    (hS : ∀ (x y : criticalPoints 𝓘(ℝ) circleCos)
      (hxy : manifoldMorseIndex 𝓘(ℝ) circleCos x = manifoldMorseIndex 𝓘(ℝ) circleCos y + 1)
      (w : hX.morseBrokenTrajectorySpace c x y),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          ((hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos
            (Module.finrank_self ℝ)).morseBrokenTrajectorySpaceEquivSlice isMorse_circleCos
            (hdense x y) hxy w)) :
    Nonempty (((hX.barraudCorneaCocycle isMorse_circleCos hdense
            circleCosArcCollapseUnit_apply_criticalPoints hc S).twistedCochainComplex
          (fibrationLocalSystem R (B := TopCat.of (AddCircle (1 : ℝ))) addCircleDoubleCover
            ((0 : ℝ) : AddCircle (1 : ℝ))).differential
          (fibrationLocalSystem R (B := TopCat.of (AddCircle (1 : ℝ))) addCircleDoubleCover
            ((0 : ℝ) : AddCircle (1 : ℝ))).isDGRightModule).homology 0 ≃ₗ[R] R) ∧
      Nonempty (((hX.barraudCorneaCocycle isMorse_circleCos hdense
            circleCosArcCollapseUnit_apply_criticalPoints hc S).twistedCochainComplex
          (fibrationLocalSystem R (B := TopCat.of (AddCircle (1 : ℝ))) addCircleDoubleCover
            ((0 : ℝ) : AddCircle (1 : ℝ))).differential
          (fibrationLocalSystem R (B := TopCat.of (AddCircle (1 : ℝ))) addCircleDoubleCover
            ((0 : ℝ) : AddCircle (1 : ℝ))).isDGRightModule).homology (-1) ≃ₗ[R] R) := by
  obtain ⟨r, h₁, h₂⟩ := hX.exists_zeroEquiv_chain_circleCos_eq hdense hc 𝔬 S hS
  exact hX.nonempty_circleCos_homology_fibrationLocalSystem_addCircleDoubleCover hdense
    circleCosArcCollapseUnit_apply_criticalPoints hc S h₁ h₂ (by simp) (by simp)
    (r.isUnit.map (Int.castRingHom R))
    mapOfEq_circleCosArcCollapseUnit_fundamentalGroupHom_circleCosLoop

end Representing

end IsAdaptedPseudoGradient

end TauCeti
