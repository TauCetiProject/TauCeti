/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Fibration.Homology
public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.ClosedManifold.DGComplex
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Levels
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.IntegralRepresenting
import TauCeti.Topology.Homotopy.Extension.Finite

/-!
# DG Floer homology with coefficients in a fibration, for small autonomous Hamiltonians

Let `q : W → 𝓛M` be a Hurewicz fibration over the free loop space of a closed weakly exact
symplectic manifold `(M, ω)` of dimension `2m`, and let `y₀` be the constant loop at a point of `M`.
The coefficients are the normalized cubical chains `C_*(F')` of the fibre `F'` over `y₀` of the
Moore-path replacement of `q`, on which the Moore loops at `y₀` act strictly
(`TauCeti.fibrationLocalSystem`); they are a DG local system on `(𝓛M, y₀)`. Since `q` is a Hurewicz
fibration, the ordinary fibre `q⁻¹(y₀)` is homotopy equivalent to `F'`, so its chains are
quasi-isomorphic to `C_*(F')`. The DG Floer homology of `M` with these coefficients is the homology
of the total space of the restriction of `q` to the constant loops,

`FH_j(M; C_*(F')) ≅ H_{j + m}(W|_M)` for `j + m ≥ 0`.

This is the homology isomorphism in Theorem J of Barraud, Damian, Humilière and Oancea, which also
identifies the spectral sequences of the two sides. This file proves the homology isomorphism, and
not the comparison of spectral sequences, for the following data. Let `J₀` be a smooth almost
complex structure on `M` tamed by `ω`, and let `H` be an autonomous Hamiltonian whose contractible
one-periodic orbits are nondegenerate and whose Floer trajectories for `J₀` are all
time-independent, with `J₀ X_H = ε X`, `ε > 0`, for a pseudo-gradient `X` adapted to the Morse
function `-H`. The Floer complex is the one built from a chain system transported from the
trajectory spaces of `X`.

In the statements the orbits are graded by the Morse index of `-H` plus a constant `d`, DG Floer
homology is taken in cohomological degree `k` and the homology of the total space in homological
degree `n`, with `d + k = -n`. For `d = -m`, the shifted Morse grading that matches the formula of
the source, and `k = -j`, this is `n = j + m`. As `n` is a natural number, only the degrees with
`j + m ≥ 0` are covered.

The isomorphism is a composite of three. The DG Floer complex is the shifted DG Morse complex with
coefficients in the restriction of the local system to the constant loops
(`dgFloerHomologyOfMorseIso`). The DG local system of the restricted fibration `W|_M`, again the
chains of the fibre of its Moore-path replacement, maps to this restriction by a quasi-isomorphism
(`isQuasiIso_fibrationLocalSystemPullbackSndMap`). And DG Morse homology with coefficients in the DG
local system of a fibration is the homology of its total space
(`IsAdaptedPseudoGradient.dgMorseFibrationHomologyIso`).

As in `TauCeti.Geometry.Symplectic.Floer.TimeIndependent.ClosedManifold.DGComplex`, the isomorphism
is first built for collapse maps `θ : 𝓛M → Y` of the loop space and `θ₀ : M → Z` of `M`, with `Z`
path connected, and for a Brown model `N` of the Barraud–Cornea cocycle of `X`. Such a model exists
when `X` is Morse–Smale, the chain system extends to the Latour cells and `θ₀` is a weak homotopy
equivalence (`IsAdaptedPseudoGradient.IsMorseSmale.exists_brownModel_cocycle_eq`).
`exists_dgFloerFibrationHomologyIso` then supplies all of these for a Morse–Smale `X` on a connected
`M`, with one choice serving every fibration over `𝓛M`.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories`:

* `dgFloerFibrationHomologyIso`: DG Floer homology with coefficients in the DG local system of a
  Hurewicz fibration over `Y` is the homology of the total space of its restriction to `Z`, which in
  the main example is the total space over the constant loops.
* `dgFloerTrivialFibrationHomologyIso`: for the trivial fibration with fibre `W` this is the
  homology of `Z × W`.

## Main results

* `homologyMap_fibrationLocalSystemPullbackSndMap_dgFloerFibrationHomologyIso_hom`: the isomorphism
  is determined by that of DG Morse homology for the restricted fibration.
* `dgFloerFibrationHomologyIso_hom_naturality`: it is natural in the fibration.
* `exists_dgFloerFibrationHomologyIso`: on a closed connected manifold, the isomorphisms exist for
  all Hurewicz fibrations over the free loop space together, naturally.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorem 3.37 and Theorem J.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics **360**, Birkhäuser, 2025, for the Morse-theoretic
  counterpart.
-/

public section

noncomputable section

open CategoryTheory Function HomologicalComplex Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M] {ω : SmoothTwoForm 𝓘(ℝ, E) M} {H : M → ℝ}
  {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}

section BrownModel

variable {ι : Type*} {c : ι → ℝ}
  (hti : ω.HasTimeIndependentFloerTrajectories H J₀) (hJ : ω.Tames J₀)
  (hωe : IsWeaklyExact ω.val)
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ε : ℝ} (hε : 0 < ε)
  (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
  (hX : IsAdaptedPseudoGradient (-H) X)
  (hf : IsMorse 𝓘(ℝ, E) (-H))
  (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
    IsNondegenerateFixedPt 𝓘(ℝ, E)
      (timeDependentFlowOf (fun _ ↦ ω.hamiltonianVectorField H) 0 1) (x 0))
  (hc : ∀ i (p : criticalPoints 𝓘(ℝ, E) (-H)), c i ≠ (-H) p)
  (hdense : ∀ p q : criticalPoints 𝓘(ℝ, E) (-H), Ioo ((-H) q) ((-H) p) ⊆ closure (range c))
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) (-H))]
  [Fintype (contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1)]
  {ind : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1 → ℤ}
  {d : ℤ} (hind : ∀ x, ind x = (manifoldMorseIndex 𝓘(ℝ, E) (-H) (hti.orbitEquivCriticalPoints
    hJ.isNondegenerate (isMorse_neg_iff.1 hf).contMDiff x) : ℤ) + d)
  {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [PathConnectedSpace Z]
  {θ : C(C(AddCircle (1 : ℝ), M), Y)} {y₀ : Y} {θ₀ : C(M, Z)} {z₀ : Z} {ψ : C(Z, Y)}
  (hθ₀ : ∀ p : criticalPoints 𝓘(ℝ, E) (-H), θ₀ p = z₀) (hψ : ψ z₀ = y₀)
  (hcomp : θ.comp ContinuousMap.const' = ψ.comp θ₀)
  {S : TwistingChainSystem (fun p : criticalPoints 𝓘(ℝ, E) (-H) ↦
    (manifoldMorseIndex 𝓘(ℝ, E) (-H) p : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  {K : Type*} {N : BrownModel Z z₀ K R (criticalPoints 𝓘(ℝ, E) (-H))
    fun p ↦ (manifoldMorseIndex 𝓘(ℝ, E) (-H) p : ℤ)}
  (hN : N.cocycle = (hX.barraudCorneaCocycle hf hdense hθ₀ hc S).toRowFinite)
  {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

include hti hJ hωe hε hXH hnd hind hcomp hN in
/-- **DG Floer homology with coefficients in a Hurewicz fibration**
(the homology isomorphism of Barraud–Damian–Humilière–Oancea, Theorem J, for these Hamiltonians and
without its comparison of spectral sequences). Let `M` be closed and weakly exact, let `J₀` be a
smooth almost complex structure tamed by `ω`, let the contractible one-periodic orbits of `H` be
nondegenerate, let all Floer trajectories of `H` for `J₀` be time-independent, and let `X` be a
pseudo-gradient adapted to the Morse function `-H` with `J₀ X_H = ε X`, `ε > 0`. Let the levels `c`
avoid the critical values of `-H` and be dense between them. Let `Z` be path connected, let
`θ₀ : M → Z` collapse the critical points to `z₀`, let `ψ : Z → Y` send `z₀` to `y₀`, and let
`θ : 𝓛M → Y` be `ψ ∘ θ₀` on the constant loops. Let `N` be a Brown model of `Z` whose cocycle is the
Barraud–Cornea cocycle, evaluated through `θ₀`, of a chain system `S` on the trajectory spaces of
`X`. The DG Floer complex is the one built from the chain system transported from `S`, evaluated
through `θ`. Let `q : W → Y` be a Hurewicz fibration. The DG Floer homology of `H` with coefficients
in `fibrationLocalSystem R q y₀`, the normalized cubical chains of the fibre over `y₀` of the
Moore-path replacement of `q`, is the homology of the total space `{(z, w) | ψ z = q w}` of the
restriction of `q` along `ψ : Z → Y`. That replacement fibre is homotopy equivalent to the ordinary
fibre `q⁻¹(y₀)`. The orbits are graded by the Morse index of `-H` plus `d`, and cohomological degree
`k` corresponds to the homological degree `n = -(d + k)`, which is assumed nonnegative. -/
def dgFloerFibrationHomologyIso (q : C(W, Y)) (hq : IsHurewiczFibration.{0} q) (k : ℤ) (n : ℕ)
    (hk : d + k = -n) :
    ((hti.dgFloerComplexFunctorOfMorse hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp S).obj
        (fibrationLocalSystem R q y₀)).homology k ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of {x : Z × W // ψ x.1 = q x.2})).homology n :=
  haveI := hX.quasiIso_dgMorseComplexFunctor_map hf hdense hθ₀ hc S
    (isQuasiIso_fibrationLocalSystemPullbackSndMap (R := R) hq ψ hψ)
  hti.dgFloerHomologyOfMorseIso hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp S _ k (-n) hk ≪≫
    (isoOfQuasiIsoAt ((hX.dgMorseComplexFunctor hf hdense hθ₀ hc S).map
      (fibrationLocalSystemPullbackSndMap R q ψ hψ)) (-n)).symm ≪≫
    hX.dgMorseFibrationHomologyIso hf hdense hθ₀ hc hN _ n

/-- **The defining property of `dgFloerFibrationHomologyIso`.** On the DG Morse homology of `-H`
with coefficients in the DG local system of the restricted fibration, the chains of the fibre over
`z₀` of its Moore-path replacement, the identification with DG
Floer homology followed by `dgFloerFibrationHomologyIso` is the isomorphism
`IsAdaptedPseudoGradient.dgMorseFibrationHomologyIso` with the homology of the total space. -/
@[reassoc]
theorem homologyMap_fibrationLocalSystemPullbackSndMap_dgFloerFibrationHomologyIso_hom (q : C(W, Y))
    (hq : IsHurewiczFibration.{0} q) (k : ℤ) (n : ℕ) (hk : d + k = -n) :
    homologyMap ((hX.dgMorseComplexFunctor hf hdense hθ₀ hc S).map
          (fibrationLocalSystemPullbackSndMap R q ψ hψ)) (-n) ≫
        (hti.dgFloerHomologyOfMorseIso hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp S
          (fibrationLocalSystem R q y₀) k (-n) hk).inv ≫
        (hti.dgFloerFibrationHomologyIso hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp hN q hq
          k n hk).hom =
      (hX.dgMorseFibrationHomologyIso hf hdense hθ₀ hc hN
        (TopCat.pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom q)).hom n).hom := by
  have := hX.quasiIso_dgMorseComplexFunctor_map hf hdense hθ₀ hc S
    (isQuasiIso_fibrationLocalSystemPullbackSndMap (R := R) hq ψ hψ)
  -- The objects of `dgMorseComplexFunctor` are the DG Morse complexes only up to unfolding, so the
  -- cancellations are pasted as terms.
  exact (whisker_eq _ (Iso.inv_hom_id_assoc _ _)).trans
    ((isoOfQuasiIsoAt ((hX.dgMorseComplexFunctor hf hdense hθ₀ hc S).map
      (fibrationLocalSystemPullbackSndMap R q ψ hψ)) (-n)).hom_inv_id_assoc _)

/-- **The isomorphism of DG Floer homology with the homology of the total space is natural in the
fibration**: a map `l : V → W` over `Y` induces on DG Floer homology the map induced by `l` on the
total spaces of the restrictions along `ψ`. -/
@[reassoc]
theorem dgFloerFibrationHomologyIso_hom_naturality (q : C(W, Y)) (hq : IsHurewiczFibration.{0} q)
    (r : C(V, Y)) (hr : IsHurewiczFibration.{0} r) (l : C(V, W)) (hl : q.comp l = r) (k : ℤ)
    (n : ℕ) (hk : d + k = -n) :
    homologyMap ((hti.dgFloerComplexFunctorOfMorse hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ
          hcomp S).map (fibrationLocalSystemMap R l hl)) k ≫
        (hti.dgFloerFibrationHomologyIso hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp hN q hq
          k n hk).hom =
      (hti.dgFloerFibrationHomologyIso hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp hN r hr
          k n hk).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map
          (TopCat.pullbackMapOfCompEq (p := TopCat.ofHom r) (p' := TopCat.ofHom q)
            (f := TopCat.ofHom l) (TopCat.ofHom ψ) (by rw [← TopCat.ofHom_comp, hl]))) n := by
  have := hX.quasiIso_dgMorseComplexFunctor_map hf hdense hθ₀ hc S
    (isQuasiIso_fibrationLocalSystemPullbackSndMap (R := R) hq ψ hψ)
  have := hX.quasiIso_dgMorseComplexFunctor_map hf hdense hθ₀ hc S
    (isQuasiIso_fibrationLocalSystemPullbackSndMap (R := R) hr ψ hψ)
  have hl' : TopCat.ofHom l ≫ TopCat.ofHom q = TopCat.ofHom r := by rw [← TopCat.ofHom_comp, hl]
  let t := TopCat.pullbackMapOfCompEq (TopCat.ofHom ψ) hl'
  have ht : (TopCat.pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom q)).hom.comp t.hom =
      (TopCat.pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom r)).hom :=
    congrArg TopCat.Hom.hom (TopCat.pullbackMapOfCompEq_comp_pullbackFst (TopCat.ofHom ψ) hl')
  have h₁ := CommSq.mk (hti.dgFloerHomologyOfMorseIso_hom_naturality hJ hωe hε hXH hX hf hnd hc
    hdense hind hθ₀ hψ hcomp S (fibrationLocalSystemMap R l hl) k (-n) hk)
  have h₂ := ((CommSq.mk (fibrationLocalSystemSquareMap_comp_pullback_map R _ ψ
    (TopCat.comp_pullbackSnd_eq_comp_pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom r)) hψ _
    (TopCat.comp_pullbackSnd_eq_comp_pullbackFst (TopCat.ofHom ψ) (TopCat.ofHom q)) t.hom ht l hl
    (congrArg TopCat.Hom.hom (TopCat.pullbackMapOfCompEq_comp_pullbackSnd (TopCat.ofHom ψ)
      hl')))).map (hX.dgMorseComplexFunctor hf hdense hθ₀ hc S)).map
      (homologyFunctor (ModuleCat R) _ (-(n : ℤ)))
  have h₃ := CommSq.mk (hX.homologyMap_dgMorseComplexFunctor_map_dgMorseFibrationHomologyIso_hom hf
    hdense hθ₀ hc hN t.hom ht n)
  -- The three squares are pasted as terms, and the pasting closes the goal only by unfolding:
  -- `dgFloerFibrationHomologyIso` composes isomorphisms between the homology of the objects of
  -- `dgMorseComplexFunctor` and of the DG Morse complexes, which agree only by definition, so
  -- `Iso.trans_hom` does not split it; `(homologyFunctor _ _ _).map` is `homologyMap` by
  -- definition; and the composites are regrouped by the definitional associativity of composition
  -- in `ModuleCat`.
  exact ((h₁.vert_comp (CommSq.vert_inv
    (g := isoOfQuasiIsoAt ((hX.dgMorseComplexFunctor hf hdense hθ₀ hc S).map
      (fibrationLocalSystemPullbackSndMap R r ψ hψ)) (-(n : ℤ)))
    (h := isoOfQuasiIsoAt ((hX.dgMorseComplexFunctor hf hdense hθ₀ hc S).map
      (fibrationLocalSystemPullbackSndMap R q ψ hψ)) (-(n : ℤ))) h₂.flip)).vert_comp h₃).w

/-- **DG Floer homology with coefficients in a trivial fibration.** With coefficients in the DG
local system of the trivial fibration `Y × W → Y`, the chains of the fibre over `y₀` of its
Moore-path replacement, the DG Floer homology of `H` is the homology of `Z × W`, with the
hypotheses and degrees of `dgFloerFibrationHomologyIso`. -/
def dgFloerTrivialFibrationHomologyIso (k : ℤ) (n : ℕ) (hk : d + k = -n) :
    ((hti.dgFloerComplexFunctorOfMorse hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp S).obj
        (fibrationLocalSystem R (ContinuousMap.fst : C(Y × W, Y)) y₀)).homology k ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of (Z × W))).homology n :=
  hti.dgFloerFibrationHomologyIso hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp hN _
      (isHurewiczFibration_fst W) k n hk ≪≫
    (homologyFunctor _ _ n).mapIso ((normalizedCubicalChainComplex R).mapIso (TopCat.isoOfHomeo
      { toFun x := (x.val.1, x.val.2.2)
        invFun x := ⟨(x.1, (ψ x.1, x.2)), rfl⟩
        left_inv x := Subtype.ext (Prod.ext rfl (Prod.ext x.property rfl))
        right_inv _ := rfl }))

/-- The isomorphism for the trivial fibration is `dgFloerFibrationHomologyIso` followed by the map
induced by the homeomorphism `(z, (ψ z, w)) ↦ (z, w)` from the restriction of `Y × W` along `ψ` to
`Z × W`. -/
theorem dgFloerTrivialFibrationHomologyIso_hom (k : ℤ) (n : ℕ) (hk : d + k = -n) :
    (hti.dgFloerTrivialFibrationHomologyIso (W := W) hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ
        hcomp hN k n hk).hom =
      (hti.dgFloerFibrationHomologyIso hJ hωe hε hXH hX hf hnd hc hdense hind hθ₀ hψ hcomp hN
          (ContinuousMap.fst : C(Y × W, Y)) (isHurewiczFibration_fst W) k n hk).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom
          ⟨fun x : {x : Z × (Y × W) // ψ x.1 = (ContinuousMap.fst : C(Y × W, Y)) x.2} ↦
            (x.val.1, x.val.2.2), by fun_prop⟩)) n :=
  (rfl)

end BrownModel

/-- **DG Floer homology with coefficients in the fibrations over the free loop space**
(the homology isomorphism of Barraud–Damian–Humilière–Oancea, Theorem J, for these Hamiltonians and
without its comparison of spectral sequences). Let `M` be closed, connected and weakly exact, let
`J₀` be a smooth almost complex structure tamed by `ω`, let the contractible one-periodic orbits of
`H` be nondegenerate, let all Floer trajectories of `H` for `J₀` be time-independent, and let `X` be
a Morse–Smale pseudo-gradient adapted to the Morse function `-H` with `J₀ X_H = ε X`, `ε > 0`. Let
`m₀` be a point of `M`. There are levels `c` that avoid the critical values of `-H` and are dense
between them, a map `θ₀` homotopic to the identity which collapses the critical points to `m₀`, and
a chain system `S` representing the fundamental classes of the trajectory spaces, such that the
following holds for every Hurewicz fibration `q : W → 𝓛M`. Let `F'` be the fibre over the constant
loop at `m₀` of the Moore-path replacement of `q`, which is homotopy equivalent to the ordinary
fibre. The DG Floer homology of `H`, for the chain system transported from `S` and with coefficients
in the normalized cubical chains `C_*(F')`, is the homology of the restriction of `W` to the
constant loops, and the isomorphisms are natural in `q`. For the grading of the orbits by the Morse
index of `-H` minus `m`, where `2m` is the dimension of `M` (that is, `d = -m`), and for `k = -j`,
the degree `n` of the statement is `j + m`, and this is `FH_j(M; C_*(F')) ≅ H_{j + m}(W|_M)` for
`j + m ≥ 0`.

The enumerations of the critical points and of the orbits only enter the sums defining the
complexes, and any may be used. They exist under the other hypotheses: `hf.finite_criticalPoints`
gives the first, and `hti.orbitEquivCriticalPoints` carries it to the second. -/
theorem exists_dgFloerFibrationHomologyIso [ConnectedSpace M]
    (hti : ω.HasTimeIndependentFloerTrajectories H J₀) (hJ : ω.Tames J₀)
    (hωe : IsWeaklyExact ω.val)
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ε : ℝ} (hε : 0 < ε)
    (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
    (hX : IsAdaptedPseudoGradient (-H) X) (hMS : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) (-H))
    (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
      IsNondegenerateFixedPt 𝓘(ℝ, E)
        (timeDependentFlowOf (fun _ ↦ ω.hamiltonianVectorField H) 0 1) (x 0))
    (R : Type) [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) (-H))]
    [Fintype (contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1)] (d : ℤ)
    (m₀ : M) :
    ∃ (c : ℕ → ℝ) (hc : ∀ i (p : criticalPoints 𝓘(ℝ, E) (-H)), c i ≠ (-H) p)
      (hdense : ∀ p q : criticalPoints 𝓘(ℝ, E) (-H), Ioo ((-H) q) ((-H) p) ⊆ closure (range c))
      (θ₀ : C(M, M)) (hθ₀ : ∀ p : criticalPoints 𝓘(ℝ, E) (-H), θ₀ p = m₀)
      (hcomp : (θ₀.compLeftContinuousMap (AddCircle (1 : ℝ))).comp ContinuousMap.const' =
        ContinuousMap.const'.comp θ₀)
      (S : TwistingChainSystem (fun p : criticalPoints 𝓘(ℝ, E) (-H) ↦
        (manifoldMorseIndex 𝓘(ℝ, E) (-H) p : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R),
      (ContinuousMap.id M).Homotopic θ₀ ∧ hX.RepresentsFundamentalClasses hc S ∧
      ∃ Φ : ∀ (W : Type) [TopologicalSpace W] (q : C(W, C(AddCircle (1 : ℝ), M)))
          (_ : IsHurewiczFibration.{0} q) (k : ℤ) (n : ℕ) (_ : d + k = -n),
          ((hti.dgFloerComplexFunctorOfMorse hJ hωe hε hXH hX hf hnd hc hdense (fun _ ↦ rfl) hθ₀
            (d := d) (y₀ := .const _ m₀) rfl hcomp S).obj
              (fibrationLocalSystem R q (.const _ m₀))).homology k ≅
            ((normalizedCubicalChainComplex R).obj
              (TopCat.of {x : M × W //
                (ContinuousMap.const' : C(M, C(AddCircle (1 : ℝ), M))) x.1 = q x.2})).homology n,
        ∀ (V W : Type) [TopologicalSpace V] [TopologicalSpace W]
          (r : C(V, C(AddCircle (1 : ℝ), M))) (q : C(W, C(AddCircle (1 : ℝ), M)))
          (hr : IsHurewiczFibration.{0} r) (hq : IsHurewiczFibration.{0} q) (l : C(V, W))
          (hl : q.comp l = r) (k : ℤ) (n : ℕ) (hk : d + k = -n),
          homologyMap ((hti.dgFloerComplexFunctorOfMorse hJ hωe hε hXH hX hf hnd hc hdense
              (fun _ ↦ rfl) hθ₀ (d := d) (y₀ := .const _ m₀) rfl hcomp S).map
                (fibrationLocalSystemMap R l hl)) k ≫ (Φ W q hq k n hk).hom =
            (Φ V r hr k n hk).hom ≫ homologyMap ((normalizedCubicalChainComplex R).map
              (TopCat.pullbackMapOfCompEq (p := TopCat.ofHom r) (p' := TopCat.ofHom q)
                (f := TopCat.ofHom l)
                (TopCat.ofHom (ContinuousMap.const' : C(M, C(AddCircle (1 : ℝ), M))))
                (by rw [← TopCat.ofHom_comp, hl]))) n := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace M›
  obtain ⟨c, hc, hdense⟩ := hf.exists_levels
  obtain ⟨θ₀, hθ₀, hθm⟩ := hf.finite_criticalPoints.exists_homotopic_forall_eq E
    (ContinuousMap.id M) (y := fun _ ↦ m₀) fun x _ ↦ PathConnectedSpace.joined x m₀
  obtain ⟨S, hS, hSΓ⟩ :=
    hMS.exists_representsFundamentalClasses_and_extendsToLatourCells hf hc hdense R
  obtain ⟨N, hN⟩ := hMS.exists_brownModel_cocycle_eq hf hdense (fun p ↦ hθm p p.property) hc hSΓ
    (.of_homotopic .id hθ₀) Unit
  have hcomp : (θ₀.compLeftContinuousMap (AddCircle (1 : ℝ))).comp ContinuousMap.const' =
      ContinuousMap.const'.comp θ₀ := by
    ext p t
    simp
  exact ⟨c, hc, hdense, θ₀, fun p ↦ hθm p p.property, hcomp, S, hθ₀, hS,
    fun _ _ q hq k n hk ↦ hti.dgFloerFibrationHomologyIso hJ hωe hε hXH hX hf hnd hc hdense _ _ rfl
      hcomp hN q hq k n hk,
    fun _ _ _ _ r q hr hq l hl k n hk ↦ hti.dgFloerFibrationHomologyIso_hom_naturality hJ hωe hε hXH
      hX hf hnd hc hdense _ _ rfl hcomp hN q hq r hr l hl k n hk⟩

end TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories
