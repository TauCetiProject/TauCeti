/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.QuasiIso
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BasepointChange
public import TauCeti.AlgebraicTopology.DGLocalSystem.MarkedEvaluation

/-!
# Changing the collapse map and the basepoint of a twisting cocycle over the Moore loops

Let `M x y` be spaces indexed by pairs of elements of `P`, with composition maps
`ι x z y : M x z × M z y → M x y`, evaluated into Moore paths `e x y : M x y → P_{c x → c y} B`
which concatenate along `ι`, as for the compactified trajectory spaces of a Morse function. A map
`θ : B → X` sending every `c x` to one point turns these paths into Moore loops there, and a
twisting chain system `S` on the `M x y` into a twisting cocycle over the chains on the Moore loops
(`TauCeti.TwistingChainSystem.mooreTwistingCocycle`). For two such maps `θ₀` and `θ₁` onto the same
point, a homotopy between them gives a continuation cocycle between the two twisting cocycles
(`TauCeti.TwistingChainSystem.MarkedHomotopy.mooreHomotopyCocycle`). This file treats two maps onto
different points: `θ₀` sends every `c x` to `x₀` and `θ₁` every `c x` to `x₁`.

The two twisting cocycles then live over different algebras, the chains `C_*(Ω_{x₀} X)` and
`C_*(Ω_{x₁} X)` on the Moore loops at the two points. A homotopy `H` from `θ₀` to `θ₁` has tracks
`t ↦ H (t, c x)` which are Moore paths from `x₀` to `x₁` (`ContinuousMap.Homotopy.mooreTrackPath`).
A point `u` of `M x y` with a marked time `τ` on its path (`TauCeti.markedSpace`) is evaluated to
the Moore path from `x₀` to `x₁` that follows `θ₀ ∘ e x y u` up to the time `τ`, then the track of
`H`, then `θ₁ ∘ e x y u` (`TauCeti.markedPathEvaluation`). Along the composition maps of the marked
spaces the loops at `x₀` act in front and the loops at `x₁` behind
(`TauCeti.markedPathEvaluation_markedLeft`, `TauCeti.markedPathEvaluation_markedRight`), and the
points marked at the start or at the end of their paths go to a track followed or preceded by a
loop (`TauCeti.markedPathEvaluation_markStart`, `TauCeti.markedPathEvaluation_markEnd`). So for a
marked homotopy `T` of `S`, the point chains of the track paths on the diagonal plus the
push-forwards of the chains of `T` form a continuation cocycle through the chain bimodule
`C_*(P_{x₀→x₁} X)` (`TauCeti.TwistingChainSystem.MarkedHomotopy.moorePathHomotopyCocycle`). Its
continuation map goes from the twisted complex of a DG local system `𝓕` at `x₀` to the twisted
complex of the DG local system `𝓕 ⊗ C_*(P_{x₀→x₁} X)` at `x₁`, the basepoint change of `𝓕`.

Tensoring with the point chain of a Moore path is a homotopy equivalence
(`TauCeti.isHomotopyEquivTmul_pathChainPoint`). So when the spaces `M x y` are empty between
elements of equal index, as for the trajectory spaces of a Morse–Smale pair, this continuation map
is a quasi-isomorphism
(`TauCeti.TwistingChainSystem.MarkedHomotopy.quasiIso_continuationHom_moorePathHomotopyCocycle`).

## Main definitions

* `TauCeti.markedPathEvaluation`: the evaluation of the marked spaces into Moore paths from `x₀` to
  `x₁`, switching from `θ₀` to `θ₁` at the marked time.
* `TauCeti.TwistingChainSystem.MarkedHomotopy.moorePathHomotopyCocycle`: the continuation cocycle
  through the path chains between the twisting cocycles over the Moore loops of the two maps.

## Main results

* `TauCeti.isHomotopyEquivTmul_pathChainPoint`: tensoring with the point chain of a Moore path is a
  homotopy equivalence.
* `TauCeti.markedPathEvaluation_markedLeft`, `TauCeti.markedPathEvaluation_markedRight`: the
  evaluation of the marked spaces is equivariant along the composition maps.
* `TauCeti.TwistingChainSystem.MarkedHomotopy.quasiIso_continuationHom_moorePathHomotopyCocycle`:
  the continuation map is a quasi-isomorphism when the spaces are empty between elements of equal
  index.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 and §7.1.
-/

public section

noncomputable section

open scoped NNReal

open MulOpposite

namespace TauCeti

/-! ### Tensoring with the point chain of a path -/

/-- **Tensoring with the point chain of a Moore path is a homotopy equivalence**: for a Moore path
`δ` from `a` to `b` and a DG local system `𝓕` at `a`, the map `𝓕 → 𝓕 ⊗ C_*(P_{a→b} B)`,
`m ↦ m ⊗ [δ]`, has the homotopy inverse `m ⊗ c ↦ m · ρ(c)`, where `ρ` appends the reversal of `δ`
(`TauCeti.tensorPathChainPoint_tensorPathChainAct`,
`TauCeti.exists_tensorPathChainAct_tensorPathChainPoint`). -/
theorem isHomotopyEquivTmul_pathChainPoint {B : Type*} [TopologicalSpace B] {R : Type*}
    [CommRing R] {a b : B} (𝓕 : DGRightModuleCat (loopChain_isDGAlgebra B a R))
    (δ : MoorePathBetween B a b) :
    IsHomotopyEquivTmul 𝓕 (pathChainBimodule B a b R) (pathChainPoint R δ) := by
  obtain ⟨K, hK⟩ := exists_tensorPathChainAct_tensorPathChainPoint 𝓕 δ
  refine isHomotopyEquivTmul_iff.2 ⟨tensorPathChainAct 𝓕 δ,
    fun _ _ ht ↦ tensorPathChainAct_mem δ ht, differential_tensorPathChainAct δ,
    ⟨K, fun m ↦ ?_⟩, tensorPathChainHomotopy 𝓕 δ, fun t ↦ ?_⟩
  · rw [← hK, tensorPathChainPoint_apply]
  · rw [← tensorPathChainPoint_tensorPathChainAct, tensorPathChainPoint_apply]

/-! ### The evaluation of the marked spaces into Moore paths -/

variable {P : Type*} {M : P → P → Type*} [∀ x y, TopologicalSpace (M x y)] {B : Type*}
  [TopologicalSpace B] {e : ∀ x y, C(M x y, MoorePath B)} {ι : ∀ x y z, C(M x y × M y z, M x z)}
  {X : Type*} [TopologicalSpace X] {x₀ x₁ : X} {c : P → B}
  (he₀ : ∀ x y u, (e x y u).source = c x) (he₁ : ∀ x y u, (e x y u).target = c y)
  (he : ∀ x z y u v, e x y (ι x z y (u, v)) =
    (e x z u).trans (e z y v) ((he₁ x z u).trans (he₀ z y v).symm))
  {θ₀ θ₁ : C(B, X)} (hθ₀ : ∀ x, θ₀ (c x) = x₀) (hθ₁ : ∀ x, θ₁ (c x) = x₁) (H : θ₀.Homotopy θ₁)

/-- **The evaluation of the marked spaces into Moore paths**: a point `u` of `M x y` marked at time
`τ` goes to the Moore path from `x₀` to `x₁` that follows `θ₀ ∘ e x y u` up to time `τ`, then the
track `t ↦ H (t, e x y u τ)` of the homotopy, then `θ₁ ∘ e x y u` from time `τ` on. -/
def markedPathEvaluation (x y : P) : C(markedSpace e x y, MoorePathBetween X x₀ x₁) where
  toFun p := ⟨(e x y p.val.1).mapSplit H p.val.2, by simp [he₀, hθ₀], by simp [he₁, hθ₁]⟩
  continuous_toFun := by fun_prop

/-- The Moore path underlying the evaluation of a marked point. -/
@[simp]
theorem toMoorePath_markedPathEvaluation (x y : P) (p : markedSpace e x y) :
    (markedPathEvaluation he₀ he₁ hθ₀ hθ₁ H x y p).toMoorePath =
      (e x y p.val.1).mapSplit H p.val.2 :=
  MoorePathBetween.toMoorePath_mk _ _

include he

/-- **The evaluation of a mark on the second piece**: the loop at `x₀` of the first piece mapped by
`θ₀` acts on the evaluation of the marked second piece. -/
theorem markedPathEvaluation_markedLeft (x z y : P) (u : M x z) (v : markedSpace e z y) :
    markedPathEvaluation he₀ he₁ hθ₀ hθ₁ H x y
        (markedLeft (length_eq_add_of_eq_trans he₀ he₁ he) x z y (u, v)) =
      mooreLoopEvaluation he₀ he₁ hθ₀ x z u • markedPathEvaluation he₀ he₁ hθ₀ hθ₁ H z y v :=
  MoorePathBetween.ext <| by simp [he, MoorePath.mapSplit_trans_length_add]

/-- **The evaluation of a mark on the first piece**: the loop at `x₁` of the second piece mapped by
`θ₁` acts on the evaluation of the marked first piece. -/
theorem markedPathEvaluation_markedRight (x z y : P) (u : markedSpace e x z) (v : M z y) :
    markedPathEvaluation he₀ he₁ hθ₀ hθ₁ H x y
        (markedRight (length_eq_add_of_eq_trans he₀ he₁ he) x z y (u, v)) =
      op (mooreLoopEvaluation he₀ he₁ hθ₁ z y v) • markedPathEvaluation he₀ he₁ hθ₀ hθ₁ H x z u :=
  MoorePathBetween.ext <| by
    simp [he, MoorePath.mapSplit_trans_of_le _ _ _ _ (mem_markedSpace.1 u.property)]

omit he in
/-- **The evaluation of a point marked at the start** is the track path of the homotopy at `c x`,
followed by the loop of the point mapped by `θ₁`. -/
theorem markedPathEvaluation_markStart (x y : P) (u : M x y) :
    markedPathEvaluation he₀ he₁ hθ₀ hθ₁ H x y (markStart e x y u) =
      op (mooreLoopEvaluation he₀ he₁ hθ₁ x y u) • H.mooreTrackPath (hθ₀ x) (hθ₁ x) :=
  MoorePathBetween.ext <| by simp [he₀]

omit he in
/-- **The evaluation of a point marked at the end** is the loop of the point mapped by `θ₀`,
followed by the track path of the homotopy at `c y`. -/
theorem markedPathEvaluation_markEnd (x y : P) (u : M x y) :
    markedPathEvaluation he₀ he₁ hθ₀ hθ₁ H x y (markEnd e x y u) =
      mooreLoopEvaluation he₀ he₁ hθ₀ x y u • H.mooreTrackPath (hθ₀ y) (hθ₁ y) :=
  MoorePathBetween.ext <| by simp [he₁]

/-! ### The continuation cocycle through the path chains -/

namespace TwistingChainSystem.MarkedHomotopy

variable [Fintype P] [DecidableEq P] {ind : P → ℤ} {R : Type*} [CommRing R]
  {S : TwistingChainSystem ind ι R}

/-- **The continuation cocycle through the path chains of a homotopy of collapse maps with
different basepoints.** Let `θ₀` send every `c x` to `x₀` and `θ₁` every `c x` to `x₁`, and let
`T` be a marked homotopy of the twisting chain system `S`. The point chains `[γ_x]` of the track
paths `γ_x` from `x₀` to `x₁` of the homotopy `H` at the points `c x` on the diagonal, plus the
push-forwards of the chains of `T` along the evaluation of the marked spaces into Moore paths from
`x₀` to `x₁`, form a continuation cocycle through the chain bimodule `C_*(P_{x₀→x₁} X)` from the
twisting cocycle of `S` over the Moore loops at `x₀` for `θ₀` to the one at `x₁` for `θ₁`. -/
def moorePathHomotopyCocycle (T : S.MarkedHomotopy (length_eq_add_of_eq_trans he₀ he₁ he)) :
    BimoduleContinuationCocycle (S.mooreTwistingCocycle he₀ he₁ hθ₀ he)
      (S.mooreTwistingCocycle he₀ he₁ hθ₁ he) (pathChainBimodule X x₀ x₁ R) where
  ν x y := Matrix.diagonal (fun x ↦ pathChainPoint R (H.mooreTrackPath (hθ₀ x) (hθ₁ x))) x y +
    (cubicalChainModuleEquiv (MoorePathBetween X x₀ x₁) (MooreLoopSpace X x₁) R).symm
      (cubicalChainSumMap R (markedPathEvaluation he₀ he₁ hθ₀ hθ₁ H x y) (T.chain x y))
  mem_graded x y := by
    refine add_mem ?_ ?_
    · rw [Matrix.diagonal_apply]
      split_ifs with hxy
      · subst hxy
        rw [sub_self]
        exact pathChainPoint_mem _
      · exact zero_mem _
    · refine mem_cubicalChainModuleGrading.2 ?_
      rw [LinearEquiv.apply_symm_apply]
      exact cubicalChainSumMap_mem _ (T.mem_graded x y)
  continuation x y := by
    -- The diagonal of track paths is a cycle; with the twisting cocycles it contributes the actions
    -- `m₀ x y • [γ_y]` and `-[γ_x] • m₁ x y`, the push-forwards of the points marked at the end
    -- and at the start.
    set D := Matrix.diagonal fun x ↦ pathChainPoint R (H.mooreTrackPath (hθ₀ x) (hθ₁ x))
    have hd : cubicalChainModuleDifferential _ _ R (D x y) = 0 := by
      simp only [D, Matrix.diagonal_apply]
      split_ifs
      · exact cubicalChainModuleDifferential_pathChainPoint _
      · exact map_zero _
    have hl : ∑ z, cubicalChainSumMap R (mooreLoopEvaluation he₀ he₁ hθ₀ x z) (S.chain x z) •
        D z y = cubicalChainSumMap R (mooreLoopEvaluation he₀ he₁ hθ₀ x y) (S.chain x y) •
          pathChainPoint R (H.mooreTrackPath (hθ₀ y) (hθ₁ y)) := by
      simp [D, Matrix.diagonal_apply]
    have hr : ∑ z, (ind x - ind z - 1).negOnePow •
        (op (cubicalChainSumMap R (mooreLoopEvaluation he₀ he₁ hθ₁ z y) (S.chain z y)) • D x z) =
          -(op (cubicalChainSumMap R (mooreLoopEvaluation he₀ he₁ hθ₁ x y) (S.chain x y)) •
            pathChainPoint R (H.mooreTrackPath (hθ₀ x) (hθ₁ x))) := by
      simp [D, Matrix.diagonal_apply]
    have hEnd : (cubicalChainModuleEquiv _ (MooreLoopSpace X x₁) R).symm
        (cubicalChainSumMap R (markedPathEvaluation he₀ he₁ hθ₀ hθ₁ H x y)
          (cubicalChainSumMap R (markEnd e x y) (S.chain x y))) =
          cubicalChainSumMap R (mooreLoopEvaluation he₀ he₁ hθ₀ x y) (S.chain x y) •
            pathChainPoint R (H.mooreTrackPath (hθ₀ y) (hθ₁ y)) := by
      rw [← LinearMap.comp_apply, ← cubicalChainSumMap_comp, pathChainPoint_def]
      exact (cubicalChainSumMap_smul_cubicalChainModuleLof_point (K := MooreLoopSpace X x₁) _
        (q := (markedPathEvaluation he₀ he₁ hθ₀ hθ₁ H x y).comp (markEnd e x y))
        (fun u ↦ markedPathEvaluation_markEnd he₀ he₁ hθ₀ hθ₁ H x y u) (S.chain x y)).symm
    have hStart : (cubicalChainModuleEquiv _ (MooreLoopSpace X x₁) R).symm
        (cubicalChainSumMap R (markedPathEvaluation he₀ he₁ hθ₀ hθ₁ H x y)
          (cubicalChainSumMap R (markStart e x y) (S.chain x y))) =
          op (cubicalChainSumMap R (mooreLoopEvaluation he₀ he₁ hθ₁ x y) (S.chain x y)) •
            pathChainPoint R (H.mooreTrackPath (hθ₀ x) (hθ₁ x)) := by
      rw [← LinearMap.comp_apply, ← cubicalChainSumMap_comp, pathChainPoint_def]
      exact (op_cubicalChainSumMap_smul_cubicalChainModuleLof_point _
        (q := (markedPathEvaluation he₀ he₁ hθ₀ hθ₁ H x y).comp (markStart e x y))
        (fun u ↦ markedPathEvaluation_markStart he₀ he₁ hθ₀ hθ₁ H x y u) (S.chain x y)).symm
    -- The differential of the path chain bimodule is, by definition, the boundary of the cubical
    -- chain module, which commutes with the identification with the direct sum of chains.
    change cubicalChainModuleDifferential _ _ R (D x y + _) = _
    rw [map_add, hd, zero_add, ← cubicalChainModuleEquiv_symm_differential,
      cubicalChainDifferential_cubicalChainSumMap, T.homotopy, map_add, map_sub, map_add,
      map_sub, hEnd, hStart, cubicalChainModuleEquiv_symm_cubicalChainSumMap_continuationChainSum
        (markedPathEvaluation_markedLeft he₀ he₁ he hθ₀ hθ₁ H x · y)
        (markedPathEvaluation_markedRight he₀ he₁ he hθ₀ hθ₁ H x · y)]
    simp only [mooreTwistingCocycle_m, smul_add, Finset.sum_add_distrib, hl, hr]
    abel

/-- The entries of the continuation cocycle through the path chains of a homotopy of collapse
maps: the point chain of the track path at `c x` on the diagonal, plus the push-forward of the chain
of the marked homotopy. -/
@[simp]
theorem moorePathHomotopyCocycle_ν (T : S.MarkedHomotopy (length_eq_add_of_eq_trans he₀ he₁ he))
    (x y : P) :
    (T.moorePathHomotopyCocycle he₀ he₁ he hθ₀ hθ₁ H).ν x y =
      Matrix.diagonal (fun x ↦ pathChainPoint R (H.mooreTrackPath (hθ₀ x) (hθ₁ x))) x y +
        (cubicalChainModuleEquiv (MoorePathBetween X x₀ x₁) (MooreLoopSpace X x₁) R).symm
          (cubicalChainSumMap R (markedPathEvaluation he₀ he₁ hθ₀ hθ₁ H x y) (T.chain x y)) :=
  (rfl)

/-- Off the diagonal, the continuation cocycle through the path chains of a homotopy of collapse
maps vanishes wherever the space `M x y` of the twisting chain system is empty: the marked space is
then empty, so the chain of the marked homotopy `T` vanishes. -/
theorem moorePathHomotopyCocycle_ν_eq_zero_of_ne
    (T : S.MarkedHomotopy (length_eq_add_of_eq_trans he₀ he₁ he)) {x y : P}
    (hM : IsEmpty (M x y)) (hne : x ≠ y) :
    (T.moorePathHomotopyCocycle he₀ he₁ he hθ₀ hθ₁ H).ν x y = 0 := by
  have : IsEmpty (markedSpace e x y) := ⟨fun p ↦ isEmptyElim p.val.1⟩
  rw [moorePathHomotopyCocycle_ν, Matrix.diagonal_apply_ne _ hne, zero_add,
    Subsingleton.elim (T.chain x y) 0, map_zero, map_zero]

/-- The diagonal entry at `x` of the continuation cocycle through the path chains of a homotopy of
collapse maps is the point chain of the track path of the homotopy at `c x`, when the space
`M x x` of the twisting chain system is empty. -/
theorem moorePathHomotopyCocycle_ν_self
    (T : S.MarkedHomotopy (length_eq_add_of_eq_trans he₀ he₁ he)) {x : P}
    (hM : IsEmpty (M x x)) :
    (T.moorePathHomotopyCocycle he₀ he₁ he hθ₀ hθ₁ H).ν x x =
      pathChainPoint R (H.mooreTrackPath (hθ₀ x) (hθ₁ x)) := by
  have : IsEmpty (markedSpace e x x) := ⟨fun p ↦ isEmptyElim p.val.1⟩
  rw [moorePathHomotopyCocycle_ν, Matrix.diagonal_apply_eq, Subsingleton.elim (T.chain x x) 0,
    map_zero, map_zero, add_zero]

/-- **Changing the collapse map and the basepoint does not change the twisted cohomology.** Let `T`
be a marked homotopy of a twisting chain system `S` whose spaces `M x y` are empty between elements
of equal index, as the trajectory spaces of a Morse–Smale pair are. Then the continuation cocycle
through the path chains of a homotopy `H` from a collapse map `θ₀` onto `x₀` to a collapse map `θ₁`
onto `x₁` induces, for every DG local system `𝓕` at `x₀`, a quasi-isomorphism from the twisted
complex of `𝓕` over the twisting cocycle of `S` for `θ₀` to the twisted complex of the DG local
system `𝓕 ⊗ C_*(P_{x₀→x₁} X)` at `x₁`, the basepoint change of `𝓕`, over the twisting cocycle of
`S` for `θ₁`. -/
theorem quasiIso_continuationHom_moorePathHomotopyCocycle
    (hM : ∀ x y, ind x = ind y → IsEmpty (M x y))
    (T : S.MarkedHomotopy (length_eq_add_of_eq_trans he₀ he₁ he))
    (𝓕 : DGRightModuleCat (loopChain_isDGAlgebra X x₀ R)) :
    QuasiIso ((T.moorePathHomotopyCocycle he₀ he₁ he hθ₀ hθ₁ H).continuationHom 𝓕) := by
  refine BimoduleContinuationCocycle.quasiIso_continuationHom_of_nonpos _ _
    (fun _ hn ↦ cubicalChainModuleGrading_eq_bot hn)
    (fun x y hxy hne ↦ moorePathHomotopyCocycle_ν_eq_zero_of_ne he₀ he₁ he hθ₀ hθ₁ H T
      (hM x y hxy) hne) fun x ↦ ?_
  rw [moorePathHomotopyCocycle_ν_self he₀ he₁ he hθ₀ hθ₁ H T (hM x x rfl)]
  exact isHomotopyEquivTmul_pathChainPoint 𝓕 _

end TwistingChainSystem.MarkedHomotopy

end TauCeti
