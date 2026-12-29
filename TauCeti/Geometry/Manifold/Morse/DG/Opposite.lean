/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra.Reversal
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.Reverse
public import TauCeti.Algebra.Homology.DG.Twisted.Shift
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.RepresentingChainSystem
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
public import TauCeti.Geometry.Manifold.Morse.DG.BarraudCornea
public import TauCeti.Geometry.Manifold.Morse.DG.TwistedComplex
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Opposite
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Representing

/-!
# The Barraud–Cornea cocycle of `-f`

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f`, and record broken trajectories on levels `c` avoiding the critical values. Then `-X` is
adapted to `-f`, which has the same critical points (`TauCeti.criticalPoints_neg`), and a broken
trajectory of `X` from `x` to `y`, read backwards, is a broken trajectory of `-X` from `y` to `x`
on the levels `-c` (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph`).
Reading backwards reverses the composition maps
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph_comp`) and the Moore
paths of the trajectories
(`TauCeti.IsAdaptedPseudoGradient.symm_morseLevelPath_morseBrokenTrajectorySpaceNegHomeomorph`).

So a twisting chain system `S` on the trajectory spaces of `X`, graded by `ind`, gives a twisting
chain system on the trajectory spaces of `-X`, graded by `-ind`
(`TauCeti.IsAdaptedPseudoGradient.negTwistingChainSystem`): the reversed chain system
(`TauCeti.TwistingChainSystem.reverse`), whose chain from `y` to `x` is
`-(-1) ^ ((ind x - ind y) choose 2)` times the signed reversal of the coordinates of the chain of
`S` from `x` to `y`, carried to the trajectory space of `-X` from `y` to `x`.

Its Barraud–Cornea cocycle, for the same map `θ : M → Y` sending the critical points to `y₀`, is the
transpose (`TauCeti.TwistingCocycle.transpose`) of the Barraud–Cornea cocycle of `S`, read through
the reversal of Moore loops `C_*(Ω_{y₀} Y)ᵒᵖ → C_*(Ω_{y₀} Y)` (`TauCeti.loopChainOpReversal`)
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_negTwistingChainSystem_m`). The twisted
complex of the transpose with coefficients in a left module is the DG Morse cochain complex of `f`
(`TauCeti.TwistingCocycle.twistedDifferential_transpose_single_apply`), so the twisted complex of
the cocycle of `negTwistingChainSystem` is the DG Morse cochain complex of `f`, read through loop
reversal. This is an ingredient of the comparison between the DG Morse complex of `-f` and the DG
Morse cochain complex of `f`, on which Poincaré duality for DG Morse homology and the Umkehr maps
built from it rest (Barraud, Damian, Humilière and Oancea, Chapter 9); it is not that comparison
itself.

The chain of `negTwistingChainSystem` from `x` to `y` is the reversed chain of `S` from `y` to
`x`, which represents the class of the chain of `S` up to the sign of the reversed system
(`TauCeti.TwistingChainSystem.isRepresentingChain_reverse_chain`), carried along the homeomorphism
of trajectory spaces, which keeps the boundaries
(`morseBrokenTrajectorySpaceNegHomeomorph_mem_morseBrokenTrajectorySpaceBoundary_iff`). So it
represents that signed class carried to the trajectory space of `-X`
(`TauCeti.IsAdaptedPseudoGradient.isRepresentingChain_negTwistingChainSystem_chain`). A unit
multiple of a fundamental class is one (`TauCeti.isFundamentalClassRel_smul_iff`), and a
homeomorphism of pairs carries fundamental classes relative to a subspace to fundamental classes
relative to its image (`TauCeti.IsFundamentalClassRel.map_homeomorph`). Hence,
if `S` represents fundamental classes of the trajectory spaces of `X` relative to their boundaries,
classes generating the local homology at every unbroken trajectory, then `negTwistingChainSystem`
represents fundamental classes of the trajectory spaces of `-X` relative to theirs
(`exists_isFundamentalClassRel_and_isRepresenting_negTwistingChainSystem`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`).

With the Morse index of `f` as the grading, `-ind` differs from the Morse index `n - ind` of `-f`
by the constant `n = dim M` (`TauCeti.IsMorse.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank`),
which does not change the twisting equations. Regrading by `n`
(`TauCeti.TwistingChainSystem.regrade`) gives a twisting chain system on the trajectory spaces of
`-X` graded by the Morse index of `-f`
(`TauCeti.IsAdaptedPseudoGradient.negMorseTwistingChainSystem`), the input of the DG Morse complex
of `-f`. That complex is the twisted complex of the cocycle of `negTwistingChainSystem`, shifted by
`n` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexNegIso`): the generator `x` sits in degree
`ind x` there and in degree `ind x - n` in the DG Morse complex of `-f`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.negTwistingChainSystem`: the twisting chain system on the
  trajectory spaces of `-X` obtained by reading a twisting chain system of `X` backwards.
* `TauCeti.IsAdaptedPseudoGradient.negMorseTwistingChainSystem`: the same chains, graded by the
  Morse index of `-f`.
* `TauCeti.IsAdaptedPseudoGradient.negBarraudCorneaCocycle`: the Barraud–Cornea cocycle of
  `negMorseTwistingChainSystem`, on the critical points of `-f`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexNegIso`: the DG Morse complex of `-f` of
  `negMorseTwistingChainSystem` is the twisted complex of the cocycle of `negTwistingChainSystem`,
  shifted by the dimension.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.negTwistingChainSystem_chain`: its chains.
* `morseLoopEvaluation_neg_comp_morseBrokenTrajectorySpaceNegHomeomorph`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient` (the full name exceeds the line length): the loop of a broken
  trajectory read backwards is the reversed loop.
* `TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_negTwistingChainSystem_m`: the
  Barraud–Cornea cocycle of `-f` is the transposed cocycle of `f`, read through loop reversal.
* `TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_negMorseTwistingChainSystem`: the
  Barraud–Cornea cocycle of `negMorseTwistingChainSystem` is the regraded cocycle of
  `negTwistingChainSystem`.
* `TauCeti.IsAdaptedPseudoGradient.zeroEquiv_negMorseTwistingChainSystem_chain`: in index
  difference one, its `0`-chains count the trajectories of `X`, run backwards, with the opposite
  coefficients.
* `TauCeti.IsAdaptedPseudoGradient.twistedCochainComplexXEquiv_dgMorseComplexNegIso_hom_f_apply`:
  in degree `k`, `dgMorseComplexNegIso` is the identity of the coefficients times `(-1)^(n k)`.
* `TauCeti.IsAdaptedPseudoGradient.isRepresentingChain_negTwistingChainSystem_chain`: its chains
  represent the classes of the chains of `S`, up to a sign, carried to the trajectory spaces of
  `-X`.
* `exists_isFundamentalClassRel_and_isRepresenting_negTwistingChainSystem`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient` (the full name exceeds the line length): if `S` represents
  fundamental classes relative to the boundaries, so does `negTwistingChainSystem` of `S`, on the
  trajectory spaces of `-X`.
* `TauCeti.IsAdaptedPseudoGradient.RepresentsFundamentalClasses.negMorseTwistingChainSystem`: the
  same for `negMorseTwistingChainSystem`, from which the DG Morse complex of `-f` is built.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3, 5 and 9.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

section Cocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)

variable (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)

/-- **The loop of a broken trajectory read backwards is the reversed loop.** For critical points
`x` and `y` of `-f`, the loop at `y₀` of the backward reading of a broken trajectory `w` of `X` from
`y` to `x`, a broken trajectory of `-X` from `x` to `y`, is the reversal of the loop of `w`. The
levels `-c` are dense between the critical values of `-f`
(`TauCeti.Ioo_neg_apply_subset_closure_range_neg`), and `θ` sends the critical points of `-f`, which
are those of `f`, to `y₀`. -/
theorem morseLoopEvaluation_neg_comp_morseBrokenTrajectorySpaceNegHomeomorph
    (x y : criticalPoints 𝓘(ℝ, E) (-f)) :
    (((hX.neg hf).morseLoopEvaluation hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) x y).comp
        (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _))).comp
          (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c (Set.equivOfEq criticalPoints_neg y)
            (Set.equivOfEq criticalPoints_neg x)).toContinuousMap =
      MooreLoopSpace.symmHom.unopContinuousMap.comp
        ((hX.morseLoopEvaluation hf hdense hθ (Set.equivOfEq criticalPoints_neg y)
          (Set.equivOfEq criticalPoints_neg x)).comp
            (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _))) := by
  refine ContinuousMap.ext fun w ↦ MooreLoopSpace.ext ?_
  have h := hX.symm_morseLevelPath_morseBrokenTrajectorySpaceNegHomeomorph hf
    (hdense (Set.equivOfEq criticalPoints_neg y) (Set.equivOfEq criticalPoints_neg x)) w
  -- The left side is the loop of `-X` at the backward reading of `w`; the trajectory spaces of
  -- `-X` at `x` and at `Set.equivOfEq criticalPoints_neg x` are the same, so this is a `refine`
  -- rather than a rewrite.
  refine ((hX.neg hf).toMoorePath_morseLoopEvaluation hf.neg _ _ x y _).trans ?_
  rw [ContinuousMap.comp_apply, ContinuousMonoidHom.unopContinuousMap_apply,
    MooreLoopSpace.symmHom_apply, MulOpposite.unop_op, MooreLoopSpace.toMoorePath_symm,
    ContinuousMap.comp_apply, toMoorePath_morseLoopEvaluation]
  exact (congrArg (MoorePath.map θ) ((MoorePath.symm_symm _).symm.trans
    (congrArg MoorePath.symm h))).trans (MoorePath.map_symm θ _)

variable {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f))] {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-- **The twisting chain system of `-X` read off from one of `X`.** A twisting chain system `S` on
the trajectory spaces of `X`, graded by `ind`, read backwards: its reversal
(`TauCeti.TwistingChainSystem.reverse`), carried along the homeomorphisms from the trajectory
spaces of `X` from `x` to `y` to those of `-X` from `y` to `x`, is a twisting chain system on the
trajectory spaces of `-X` on the levels `-c`, graded by `-ind`. -/
noncomputable def negTwistingChainSystem
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R) :
    TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) (-f) ↦
        -ind (Set.equivOfEq criticalPoints_neg x))
      ((hX.neg hf).morseBrokenTrajectorySpaceComp (neg_apply_ne_of_forall_criticalPoints_ne hc))
      R :=
  -- `Set.equivOfEq` does not move the underlying points, so after reindexing along it the spaces
  -- and composition maps below are those of `-X` up to unfolding it.
  (S.reverse.map (κ := fun y z x ↦ (hX.neg hf).morseBrokenTrajectorySpaceComp
      (neg_apply_ne_of_forall_criticalPoints_ne hc) (Set.equivOfEq criticalPoints_neg.symm y)
        (Set.equivOfEq criticalPoints_neg.symm z) (Set.equivOfEq criticalPoints_neg.symm x))
      (fun y x ↦ (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c x y).toContinuousMap)
      fun y z x v u ↦ hX.morseBrokenTrajectorySpaceNegHomeomorph_comp hf hc x z y (u, v)).reindex
    (Set.equivOfEq criticalPoints_neg) fun _ ↦ rfl

/-- The chain of `negTwistingChainSystem` from `x` to `y` is the reversed chain of `S` from `y` to
`x`, carried to the trajectory space of `-X` from `x` to `y`. -/
@[simp]
theorem negTwistingChainSystem_chain
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    (x y : criticalPoints 𝓘(ℝ, E) (-f)) :
    (hX.negTwistingChainSystem hf hc S).chain x y =
      cubicalChainSumMap R (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c
          (Set.equivOfEq criticalPoints_neg y) (Set.equivOfEq criticalPoints_neg x)).toContinuousMap
        (S.reverse.chain (Set.equivOfEq criticalPoints_neg x)
          (Set.equivOfEq criticalPoints_neg y)) := by
  rw [negTwistingChainSystem, TwistingChainSystem.reindex_chain]
  -- The two sides differ only in writing the trajectory spaces of `-X` at the points of `f` or
  -- of `-f`, which `Set.equivOfEq` identifies without moving them.
  exact TwistingChainSystem.map_chain _ _ _ _

/-- **The Barraud–Cornea cocycle of `-f` is the transposed cocycle of `f`.** For a twisting chain
system `S` on the trajectory spaces of `X`, the entry from `x` to `y` of the Barraud–Cornea cocycle
of the twisting chain system `negTwistingChainSystem` of `-X` is the entry from `x` to `y` of the
transpose of the Barraud–Cornea cocycle of `S`, carried from the graded opposite of
`C_*(Ω_{y₀} Y)` to `C_*(Ω_{y₀} Y)` by the reversal of loops. -/
theorem barraudCorneaCocycle_negTwistingChainSystem_m
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    (x y : criticalPoints 𝓘(ℝ, E) (-f)) :
    ((hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negTwistingChainSystem hf hc S)).m x y =
      loopChainOpReversal Y y₀ R
        ((TwistingCocycle.transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)
          (hX.barraudCorneaCocycle hf hdense hθ hc S)).m (Set.equivOfEq criticalPoints_neg x)
            (Set.equivOfEq criticalPoints_neg y)) := by
  rw [← TwistingCocycle.map_m, loopChainOpReversal_def,
    hX.barraudCorneaCocycle_eq_twistingCocycle hf hdense hθ hc S,
    ← TwistingChainSystem.twistingCocycle_reverse, TwistingChainSystem.twistingCocycle_m]
  refine ((hX.neg hf).barraudCorneaCocycle_m hf.neg _ _ _ _ x y).trans ?_
  rw [negTwistingChainSystem_chain,
    ← hX.morseLoopEvaluation_neg_comp_morseBrokenTrajectorySpaceNegHomeomorph hf hdense hθ]
  -- Push-forwards compose; the trajectory spaces of `-X` at the points of `f` and of `-f` agree.
  exact (LinearMap.congr_fun (cubicalChainSumMap_comp _ _) _).symm

/-! ### Grading by the Morse index of `-f` -/

section MorseIndex

/-- **The twisting chain system of `-X` graded by the Morse index of `-f`.** For a twisting chain
system `S` on the trajectory spaces of `X` graded by the Morse index of `f`, the backward reading
`negTwistingChainSystem` is graded by minus the Morse index of `f`. At every critical point the
Morse indices of `f` and `-f` add up to the dimension `n` of `M`, so moving this grading by `n`
gives the Morse index of `-f`: the regraded system
(`TauCeti.TwistingChainSystem.regrade`) is a twisting chain system of the kind the DG Morse
complex of `-f` is built from. -/
noncomputable def negMorseTwistingChainSystem
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R) :
    TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) (-f) ↦
        (manifoldMorseIndex 𝓘(ℝ, E) (-f) x : ℤ))
      ((hX.neg hf).morseBrokenTrajectorySpaceComp (neg_apply_ne_of_forall_criticalPoints_ne hc))
      R :=
  (hX.negTwistingChainSystem hf hc S).regrade (Module.finrank ℝ E)
    hf.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank

/-- The chains of `negMorseTwistingChainSystem` are those of `negTwistingChainSystem`. -/
@[simp]
theorem negMorseTwistingChainSystem_chain
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R) :
    (hX.negMorseTwistingChainSystem hf hc S).chain = (hX.negTwistingChainSystem hf hc S).chain :=
  TwistingChainSystem.regrade_chain _ _ _

/-- The **Barraud–Cornea cocycle of `-f` for the backward chain system**: the twisting cocycle over
the chains on the Moore loops of `(Y, y₀)` which the backward reading
`negMorseTwistingChainSystem S` of a twisting chain system `S` of `f` gives on the critical points
of `-f`, graded by the Morse index of `-f`. Its twisted complexes are the DG Morse complexes of
`-f` of `negMorseTwistingChainSystem S`. -/
noncomputable abbrev negBarraudCorneaCocycle
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R) :
    TwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) (criticalPoints 𝓘(ℝ, E) (-f))
      (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) (-f) x : ℤ)) :=
  (hX.neg hf).barraudCorneaCocycle hf.neg
    (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
      (Set.equivOfEq criticalPoints_neg x) y :
      Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
    (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
    (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)

/-- **The `0`-chains of the backward chain system**: in index difference one, the coefficient of a
trajectory of `X`, run backwards, is minus its coefficient in `S`. -/
theorem zeroEquiv_negMorseTwistingChainSystem_chain
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
    {q p : criticalPoints 𝓘(ℝ, E) (-f)}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg p) =
      manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg q) + 1)
    (w : hX.morseBrokenTrajectorySpace c (Set.equivOfEq criticalPoints_neg p)
      (Set.equivOfEq criticalPoints_neg q)) :
    NormalizedCubicalChain.zeroEquiv _ R ((hX.negMorseTwistingChainSystem hf hc S).chain q p 0)
        (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c (Set.equivOfEq criticalPoints_neg p)
          (Set.equivOfEq criticalPoints_neg q) w) =
      -NormalizedCubicalChain.zeroEquiv _ R (S.chain (Set.equivOfEq criticalPoints_neg p)
        (Set.equivOfEq criticalPoints_neg q) 0) w := by
  have hind : (manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg p) : ℤ) =
      manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg q) + 1 := by
    rw [hpq, Nat.cast_add_one]
  rw [negMorseTwistingChainSystem_chain, negTwistingChainSystem_chain]
  -- The trajectory spaces of `-X` at the points of `f` and of `-f` agree.
  refine (zeroEquiv_cubicalChainSumMap_apply_of_injective (Homeomorph.injective _) _ w).trans ?_
  rw [S.reverse_chain_zero hind, map_neg, neg_apply]

/-- **The Barraud–Cornea cocycle of `negMorseTwistingChainSystem`** is the Barraud–Cornea cocycle of
`negTwistingChainSystem`, regraded by the dimension of `M`: the two chain systems have the same
chains. -/
theorem barraudCorneaCocycle_negMorseTwistingChainSystem
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R) :
    (hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S) =
      ((hX.neg hf).barraudCorneaCocycle hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc)
          (hX.negTwistingChainSystem hf hc S)).regrade (Module.finrank ℝ E)
        hf.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank :=
  TwistingCocycle.ext fun x y ↦ by
    refine ((hX.neg hf).barraudCorneaCocycle_m hf.neg _ _ _ _ x y).trans ?_
    rw [negMorseTwistingChainSystem_chain, TwistingCocycle.regrade_m]
    exact ((hX.neg hf).barraudCorneaCocycle_m hf.neg _ _ _ _ x y).symm

open CategoryTheory in
/-- **The DG Morse complex of `-f` is the shifted twisted complex of the transposed cocycle.** For a
twisting chain system `S` on the trajectory spaces of `X`, graded by the Morse index of `f`, the DG
Morse complex of `-f` of `negMorseTwistingChainSystem`, with coefficients in a DG local system `𝓕`,
is the twisted complex of the Barraud–Cornea cocycle of `negTwistingChainSystem`, graded by minus
the Morse index of `f`, shifted by the dimension `n` of `M`. In degree `k` the isomorphism is the
identity of the coefficients times `(-1)^(n k)`
(`TauCeti.IsAdaptedPseudoGradient.twistedCochainComplexXEquiv_dgMorseComplexNegIso_hom_f_apply`).
The entries of that cocycle are the transposed entries of the Barraud–Cornea cocycle of `S`, read
through the reversal of loops
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_negTwistingChainSystem_m`). -/
noncomputable def dgMorseComplexNegIso
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
    (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.neg hf).dgMorseComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S) 𝓕 ≅
      (((hX.neg hf).barraudCorneaCocycle hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc)
          (hX.negTwistingChainSystem hf hc S)).twistedCochainComplex 𝓕.differential
        𝓕.isDGRightModule)⟦(Module.finrank ℝ E : ℤ)⟧ :=
  eqToIso (congrArg (TwistingCocycle.twistedCochainComplex · 𝓕.differential 𝓕.isDGRightModule)
    (hX.barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ hc S)) ≪≫
    TwistingCocycle.twistedCochainComplexRegradeIso _ 𝓕 _
      hf.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank

open CategoryTheory in
/-- **The components of `dgMorseComplexNegIso`**: in degree `k` it is the identity of the
coefficients times `(-1)^(n k)`, for `n` the dimension of `M`. -/
theorem twistedCochainComplexXEquiv_dgMorseComplexNegIso_hom_f_apply
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (g : ((hX.neg hf).dgMorseComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)
        𝓕).X k) :
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule (k + Module.finrank ℝ E)
        (((hX.dgMorseComplexNegIso hf hdense hθ hc S 𝓕).hom.f k).hom g) :
          criticalPoints 𝓘(ℝ, E) (-f) → 𝓕) =
      ((Module.finrank ℝ E : ℤ) * k).negOnePow •
        (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k g :
          criticalPoints 𝓘(ℝ, E) (-f) → 𝓕) := by
  simp only [dgMorseComplexNegIso, Iso.trans_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_hom_f_apply]
  -- The first factor is the cast along the equality of the two cocycles.
  exact congrArg _ (TwistingCocycle.twistedCochainComplexXEquiv_eqToHom_f 𝓕.differential
    (hX.barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ hc S) 𝓕.isDGRightModule k g)

open CategoryTheory in
/-- The inverse of `dgMorseComplexNegIso` is again the identity of the coefficients times
`(-1)^(n k)` in degree `k`, for `n` the dimension of `M`. -/
theorem twistedCochainComplexXEquiv_dgMorseComplexNegIso_inv_f_apply
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (g : ((((hX.neg hf).barraudCorneaCocycle hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc)
          (hX.negTwistingChainSystem hf hc S)).twistedCochainComplex 𝓕.differential
        𝓕.isDGRightModule)⟦(Module.finrank ℝ E : ℤ)⟧).X k) :
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k
        (((hX.dgMorseComplexNegIso hf hdense hθ hc S 𝓕).inv.f k).hom g) :
          criticalPoints 𝓘(ℝ, E) (-f) → 𝓕) =
      ((Module.finrank ℝ E : ℤ) * k).negOnePow •
        (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule (k + Module.finrank ℝ E) g :
          criticalPoints 𝓘(ℝ, E) (-f) → 𝓕) := by
  simp only [dgMorseComplexNegIso, Iso.trans_inv, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  -- The second factor is the cast back along the equality of the two cocycles.
  exact (TwistingCocycle.twistedCochainComplexXEquiv_eqToHom_f 𝓕.differential
    (hX.barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ hc S).symm
    𝓕.isDGRightModule k _).trans
    (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_inv_f_apply
      _ 𝓕 _ _ k g)

end MorseIndex

end IsAdaptedPseudoGradient

end Cocycle

/-! ### The fundamental classes of `-f` -/

section Representing

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type u}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f))] {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-- **The classes represented by the chains of the system of `-X`.** If the chain of `S` from `y`
to `x`, critical points of `f`, represents a class `μ` of the relative homology of
`(L(y, x), ∂L(y, x))`, then the chain of `negTwistingChainSystem` from `x` to `y`, critical points
of `-f`, represents the class `-(-1) ^ (k choose 2) • μ` with `k = ind y - ind x`, carried to
`(L'(x, y), ∂L'(x, y))` along the homeomorphism
`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph` of trajectory spaces,
which keeps the boundaries. -/
theorem isRepresentingChain_negTwistingChainSystem_chain
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      ind (hX.morseBrokenTrajectorySpaceComp hc) R}
    {x y : criticalPoints 𝓘(ℝ, E) (-f)} {n : ℕ}
    {μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c
        (Set.equivOfEq criticalPoints_neg y) (Set.equivOfEq criticalPoints_neg x)))
      (hX.morseBrokenTrajectorySpaceBoundary c (Set.equivOfEq criticalPoints_neg y)
        (Set.equivOfEq criticalPoints_neg x))).cubicalChainComplex R).homology n}
    (h : IsRepresentingChain
      (S.chain (Set.equivOfEq criticalPoints_neg y) (Set.equivOfEq criticalPoints_neg x)) μ) :
    IsRepresentingChain ((hX.negTwistingChainSystem hf hc S).chain x y)
      ((HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap R
        (TopPair.ofSubsetMap (TopCat.ofHom (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c _ _ :
            hX.morseBrokenTrajectorySpace c (Set.equivOfEq criticalPoints_neg y)
              (Set.equivOfEq criticalPoints_neg x) ≃ₜ
                (hX.neg hf).morseBrokenTrajectorySpace (-c) x y).toContinuousMap) fun _ ↦
          (hX.morseBrokenTrajectorySpaceNegHomeomorph_mem_morseBrokenTrajectorySpaceBoundary_iff
            hf c).2)) n).hom
        (-((InternalGrading.quadraticExponent (ind (Set.equivOfEq criticalPoints_neg y) -
          ind (Set.equivOfEq criticalPoints_neg x))).negOnePow • μ))) := by
  rw [negTwistingChainSystem_chain]
  exact (TwistingChainSystem.isRepresentingChain_reverse_chain
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    S h).map _ _

/-- **The chain system of `-X` read off from a representing one represents the fundamental
classes.** If a twisting chain system `S` on the trajectory spaces of `X` represents classes
`μ x y` of `H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); R)` generating the local homology at every
unbroken trajectory, the fundamental classes relative to the boundaries, then the twisting chain
system `negTwistingChainSystem` of `-X` represents classes of the trajectory spaces of `-X`
relative to their boundaries with the same property: the classes of
`isRepresentingChain_negTwistingChainSystem_chain`. -/
theorem exists_isFundamentalClassRel_and_isRepresenting_negTwistingChainSystem
    {μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex R).homology
        (ind x - ind y - 1).toNat}
    (hμ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, ind y < ind x → IsFundamentalClassRel (μ x y))
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      ind (hX.morseBrokenTrajectorySpaceComp hc) R}
    (hS : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ) :
    ∃ ν : ∀ x y : criticalPoints 𝓘(ℝ, E) (-f),
        ((TopPair.ofSubset (X := TopCat.of ((hX.neg hf).morseBrokenTrajectorySpace (-c) x y))
          ((hX.neg hf).morseBrokenTrajectorySpaceBoundary (-c) x y)).cubicalChainComplex
            R).homology
          (-ind (Set.equivOfEq criticalPoints_neg x) - -ind (Set.equivOfEq criticalPoints_neg y) -
            1).toNat,
      (∀ x y : criticalPoints 𝓘(ℝ, E) (-f),
        -ind (Set.equivOfEq criticalPoints_neg y) < -ind (Set.equivOfEq criticalPoints_neg x) →
          IsFundamentalClassRel (ν x y)) ∧
      TwistingChainSystem.IsRepresenting
        (M := fun x y : criticalPoints 𝓘(ℝ, E) (-f) ↦
          TopCat.of ((hX.neg hf).morseBrokenTrajectorySpace (-c) x y))
        (ι := (hX.neg hf).morseBrokenTrajectorySpaceComp
          (neg_apply_ne_of_forall_criticalPoints_ne hc))
        (fun x y ↦ (hX.neg hf).morseBrokenTrajectorySpaceBoundary (-c) x y)
        (hX.negTwistingChainSystem hf hc S) ν := by
  have key : ∀ x y : criticalPoints 𝓘(ℝ, E) (-f),
      ∃ ν : ((TopPair.ofSubset (X := TopCat.of ((hX.neg hf).morseBrokenTrajectorySpace (-c) x y))
          ((hX.neg hf).morseBrokenTrajectorySpaceBoundary (-c) x y)).cubicalChainComplex
            R).homology
          (-ind (Set.equivOfEq criticalPoints_neg x) - -ind (Set.equivOfEq criticalPoints_neg y) -
            1).toNat,
        -ind (Set.equivOfEq criticalPoints_neg y) < -ind (Set.equivOfEq criticalPoints_neg x) →
          IsFundamentalClassRel ν ∧
            IsRepresentingChain ((hX.negTwistingChainSystem hf hc S).chain x y) ν := by
    intro x y
    by_cases hyx :
        -ind (Set.equivOfEq criticalPoints_neg y) < -ind (Set.equivOfEq criticalPoints_neg x)
    · have hxy := neg_lt_neg_iff.1 hyx
      -- The degrees of the two trajectory spaces agree only propositionally.
      rw [show -ind (Set.equivOfEq criticalPoints_neg x) - -ind (Set.equivOfEq criticalPoints_neg y)
        - 1 = ind (Set.equivOfEq criticalPoints_neg y) - ind (Set.equivOfEq criticalPoints_neg x)
          - 1 by ring]
      refine ⟨_, fun _ ↦ ⟨?_, hX.isRepresentingChain_negTwistingChainSystem_chain hf hc
        ((TwistingChainSystem.isRepresenting_iff _ _).1 hS _ _ hxy)⟩⟩
      -- The signed class is a fundamental class, and so is its image along the homeomorphism.
      refine IsFundamentalClassRel.map_homeomorph _ (fun _ ↦
        (hX.morseBrokenTrajectorySpaceNegHomeomorph_mem_morseBrokenTrajectorySpaceBoundary_iff hf
          c).symm) ?_
      -- The sign `-ε` is a unit of `ℤ`, acting through its image in `R`.
      rw [← Units.neg_smul, Units.smul_def, ← Int.cast_smul_eq_zsmul R]
      exact (isFundamentalClassRel_smul_iff ((Units.isUnit _).map (Int.castRingHom R)) _).2
        (hμ _ _ hxy)
    · exact ⟨0, fun h ↦ absurd h hyx⟩
  choose ν hν using key
  exact ⟨ν, fun x y hyx ↦ (hν x y hyx).1, (TwistingChainSystem.isRepresenting_iff _ _).2
    fun x y hyx ↦ (hν x y hyx).2⟩

end IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M]

/-- **The chain system of `-X` graded by the Morse index of `-f` represents the fundamental
classes** when the chain system `S` of `X` does: the form of
`exists_isFundamentalClassRel_and_isRepresenting_negTwistingChainSystem` for the system
`negMorseTwistingChainSystem`, from which the DG Morse complex of `-f` is built. -/
theorem IsAdaptedPseudoGradient.RepresentsFundamentalClasses.negMorseTwistingChainSystem
    {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
    {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
    {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    [Fintype (criticalPoints 𝓘(ℝ, E) (-f))]
    {hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x}
    {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
    (hS : hX.RepresentsFundamentalClasses hc S) :
    (hX.neg hf).RepresentsFundamentalClasses (neg_apply_ne_of_forall_criticalPoints_ne hc)
      (hX.negMorseTwistingChainSystem hf hc S) := by
  obtain ⟨μ, hμ, hSμ⟩ := (hX.representsFundamentalClasses_iff hc).1 hS
  obtain ⟨ν, hν, hSν⟩ :=
    hX.exists_isFundamentalClassRel_and_isRepresenting_negTwistingChainSystem hf hc
      (fun x y hyx ↦ hμ x y (Nat.cast_lt.1 hyx)) hSμ
  have hind := hf.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank
  -- The two gradings differ by the dimension of `M`, so the degrees of the classes agree, but only
  -- propositionally.
  have key (x y : criticalPoints 𝓘(ℝ, E) (-f)) :
      ∃ ν' : ((TopPair.ofSubset (X := TopCat.of ((hX.neg hf).morseBrokenTrajectorySpace (-c) x y))
          ((hX.neg hf).morseBrokenTrajectorySpaceBoundary (-c) x y)).cubicalChainComplex
            R).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) (-f) x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) (-f) y - 1).toNat,
        manifoldMorseIndex 𝓘(ℝ, E) (-f) y < manifoldMorseIndex 𝓘(ℝ, E) (-f) x →
          IsFundamentalClassRel ν' ∧
            IsRepresentingChain ((hX.negMorseTwistingChainSystem hf hc S).chain x y) ν' := by
    rw [← Nat.cast_lt (α := ℤ), hind x, hind y, add_sub_add_right_eq_sub, add_lt_add_iff_right,
      IsAdaptedPseudoGradient.negMorseTwistingChainSystem_chain]
    exact ⟨ν x y, fun hyx ↦
      ⟨hν x y hyx, (TwistingChainSystem.isRepresenting_iff _ _).1 hSν x y hyx⟩⟩
  choose ν' hν' using key
  exact ((hX.neg hf).representsFundamentalClasses_iff _).2 ⟨ν', fun x y hyx ↦ (hν' x y hyx).1,
    (TwistingChainSystem.isRepresenting_iff _ _).2 fun x y hyx ↦
      (hν' x y (Nat.cast_lt.1 hyx)).2⟩

end Representing

end TauCeti
