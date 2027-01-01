/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Map
public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.Homotopy

/-!
# Evaluating twisting chain systems into Moore loops

Let `P` be a set of indices, and let `M x y` be spaces indexed by pairs of elements of `P`, with
composition maps `ι x z y : M x z × M z y → M x y`. The basic example is the family of compactified
spaces of connecting trajectories of a Morse function on a space `B`, where `ι x z y` includes the
broken trajectories through `z` into the boundary of `M x y`.

Let each `x ∈ P` sit at a point `c x` of `B`, for instance the critical points. A broken trajectory
runs along a path from `c x` to `c y`: this gives evaluation maps `e x y : M x y → P_{c x → c y} B`
into Moore paths, and since trajectories are parametrized by length, concatenating at a breaking
point is concatenation of Moore paths,

`e x y (ι x z y (u, v)) = e x z u · e z y v`.

To obtain loops, compose with a map `θ : B → X` sending every `c x` to one point `x₀`, such as the
collapse of a tree in `B` through the critical points. The images `θ ∘ e x y` are Moore loops at
`x₀` (`TauCeti.mooreLoopEvaluation`), and they are multiplicative along the composition maps
(`TauCeti.mooreLoopEvaluation_mul`). So every twisting chain system on the `M x y` gives a twisting
cocycle over the chains `C^□_*(Ω_{x₀} X; R)` on the Moore loop space
(`TauCeti.TwistingChainSystem.mooreTwistingCocycle`). All of this is natural in the target: for a
based map `g : (X, x₀) → (X', x₁)`, collapsing through `g ∘ θ` is collapsing through `θ` and then
applying `Ωg`, so the cocycle for `g ∘ θ` is the image of the one for `θ` under the morphism
`C_*(Ωg)` of chain algebras. Applied to a representing chain system, with
`e` the trajectory evaluation and `θ` the collapse of a tree through the critical points, this is
the Barraud–Cornea cocycle: evaluate into Moore paths, then into `C_*(Ω X)`.

The ends of the paths may also be indexed by two different sets `P` and `Q`, for spaces `N x y` with
`x ∈ P` and `y ∈ Q` such as the spaces of continuation trajectories between two functions
(`TauCeti.mooreLoopEvaluationBetween`). A continuation chain system on such spaces, whose paths
concatenate along both kinds of composition maps, gives a continuation cocycle between the twisting
cocycles of the two ends (`TauCeti.ContinuationChainSystem.mooreContinuationCocycle`).

## Main definitions

* `TauCeti.mooreLoopEvaluationBetween`: the evaluation into Moore loops for paths whose two ends are
  indexed by different sets.
* `TauCeti.mooreLoopEvaluation`: the evaluation `M x y → Ω_{x₀} X`, `u ↦ θ ∘ e x y u`.
* `TauCeti.TwistingChainSystem.mooreTwistingCocycle`: the twisting cocycle over
  `C^□_*(Ω_{x₀} X; R)` of a twisting chain system.
* `TauCeti.ContinuationChainSystem.mooreContinuationCocycle`: the continuation cocycle over
  `C^□_*(Ω_{x₀} X; R)` of a continuation chain system.

## Main results

* `TauCeti.mooreLoopEvaluationBetween_mul`: if a path is the concatenation of two paths, its Moore
  loop is the product of their Moore loops.
* `TauCeti.mooreLoopEvaluation_mul`: the evaluation into Moore loops is multiplicative along the
  composition maps.
* `TauCeti.TwistingChainSystem.mooreTwistingCocycle_m`: the entries of the cocycle over the Moore
  loops.
* `TauCeti.mooreLoopEvaluation_comp`,
  `TauCeti.TwistingChainSystem.map_loopChainMap_mooreTwistingCocycle` and
  `TauCeti.TwistingChainSystem.Homotopy.loopChainMap_continuationCocycle_mooreLoopEvaluation_ν`:
  the evaluation, the cocycle and the continuation cocycles of homotopies are natural in the target.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, §2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

noncomputable section

namespace TauCeti

/-! ### Evaluation of paths between two families of points -/

section Between

variable {P P' P'' : Type*} {M : P → P' → Type*} [∀ x y, TopologicalSpace (M x y)]
  {M' : P' → P'' → Type*} [∀ x y, TopologicalSpace (M' x y)]
  {M'' : P → P'' → Type*} [∀ x y, TopologicalSpace (M'' x y)]
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {x₀ : X}
  {c : P → B} {c' : P' → B} {c'' : P'' → B} {e : ∀ x y, C(M x y, MoorePath B)}
  {e' : ∀ x y, C(M' x y, MoorePath B)} {e'' : ∀ x y, C(M'' x y, MoorePath B)}
  (he₀ : ∀ x y u, (e x y u).source = c x) (he₁ : ∀ x y u, (e x y u).target = c' y)
  (he₀' : ∀ x y u, (e' x y u).source = c' x) (he₁' : ∀ x y u, (e' x y u).target = c'' y)
  (he₀'' : ∀ x y u, (e'' x y u).source = c x) (he₁'' : ∀ x y u, (e'' x y u).target = c'' y)
  {θ : C(B, X)} (hθ : ∀ x, θ (c x) = x₀) (hθ' : ∀ y, θ (c' y) = x₀) (hθ'' : ∀ y, θ (c'' y) = x₀)

/-- The **evaluation into Moore loops of paths between two families of points**: the Moore path
`e x y u` from `c x` to `c' y`, mapped along `θ : B → X`, which sends every `c x` and every `c' y`
to `x₀`. -/
def mooreLoopEvaluationBetween (x : P) (y : P') : C(M x y, MooreLoopSpace X x₀) where
  toFun u := ⟨(e x y u).map θ, by simp [he₀, hθ], by simp [he₁, hθ']⟩
  continuous_toFun := MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 <|
    (MoorePath.continuous_map θ).comp (e x y).continuous

/-- The Moore path underlying the evaluation of a point of `M x y`. -/
@[simp]
theorem toMoorePath_mooreLoopEvaluationBetween (x : P) (y : P') (u : M x y) :
    (mooreLoopEvaluationBetween he₀ he₁ hθ hθ' x y u).toMoorePath = (e x y u).map θ :=
  (rfl)

/-- **The evaluation into Moore loops is multiplicative**: if the path of `w` is the concatenation
of the paths of `u` and `v`, the loop of `w` is the product of the loops of `u` and `v`. -/
theorem mooreLoopEvaluationBetween_mul {x : P} {z : P'} {y : P''} {u : M x z} {v : M' z y}
    {w : M'' x y}
    (h : e'' x y w = (e x z u).trans (e' z y v) ((he₁ x z u).trans (he₀' z y v).symm)) :
    mooreLoopEvaluationBetween he₀'' he₁'' hθ hθ'' x y w =
      mooreLoopEvaluationBetween he₀ he₁ hθ hθ' x z u *
        mooreLoopEvaluationBetween he₀' he₁' hθ' hθ'' z y v :=
  MooreLoopSpace.ext <| by simp [h]

end Between

/-! ### Evaluation of paths between the points of one family -/

variable {R : Type*} [CommRing R] {P : Type*} {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {x₀ : X} {c : P → B} {e : ∀ x y, C(M x y, MoorePath B)}
  (he₀ : ∀ x y u, (e x y u).source = c x) (he₁ : ∀ x y u, (e x y u).target = c y)
  {θ : C(B, X)} (hθ : ∀ x, θ (c x) = x₀)

/-- The **evaluation of `M x y` into Moore loops**: the Moore path `e x y u` from `c x` to `c y`,
mapped along `θ : B → X`, which sends every `c x` to `x₀`. It is
`TauCeti.mooreLoopEvaluationBetween` for one family of points. -/
@[expose] def mooreLoopEvaluation (x y : P) : C(M x y, MooreLoopSpace X x₀) :=
  mooreLoopEvaluationBetween he₀ he₁ hθ hθ x y

/-- The Moore path underlying the evaluation of a point of `M x y`. -/
@[simp]
theorem toMoorePath_mooreLoopEvaluation (x y : P) (u : M x y) :
    (mooreLoopEvaluation he₀ he₁ hθ x y u).toMoorePath = (e x y u).map θ :=
  toMoorePath_mooreLoopEvaluationBetween ..

/-- **The evaluation into Moore loops is multiplicative along the composition maps**, as soon as
the evaluation into Moore paths takes the composition maps to concatenations. -/
theorem mooreLoopEvaluation_mul {ι : ∀ x y z, C(M x y × M y z, M x z)}
    (he : ∀ x z y u v, e x y (ι x z y (u, v)) =
      (e x z u).trans (e z y v) ((he₁ x z u).trans (he₀ z y v).symm))
    (x z y : P) (u : M x z) (v : M z y) :
    mooreLoopEvaluation he₀ he₁ hθ x y (ι x z y (u, v)) =
      mooreLoopEvaluation he₀ he₁ hθ x z u * mooreLoopEvaluation he₀ he₁ hθ z y v :=
  mooreLoopEvaluationBetween_mul he₀ he₁ he₀ he₁ he₀ he₁ hθ hθ hθ (he x z y u v)

namespace TwistingChainSystem

variable [Fintype P] {ι : ∀ x y z, C(M x y × M y z, M x z)}
  (he : ∀ x z y u v, e x y (ι x z y (u, v)) =
    (e x z u).trans (e z y v) ((he₁ x z u).trans (he₀ z y v).symm))

/-- **The twisting cocycle over the Moore loops of a twisting chain system** whose spaces are
evaluated into Moore paths, concatenating along the composition maps, and then collapsed to loops at
`x₀` by `θ`. When `S` is a representing chain system on the trajectory spaces of a Morse function,
`e` is the evaluation of trajectories into Moore paths, and `θ` is the collapse of a tree through
the critical points, this is the Barraud–Cornea cocycle with values in `C^□_*(Ω_{x₀} X; R)`. -/
@[expose] def mooreTwistingCocycle (S : TwistingChainSystem ind ι R) :
    TwistingCocycle (R := R) (A := loopChainAlgebra X x₀ R)
      (cubicalChainGrading (MooreLoopSpace X x₀) R)
      (cubicalChainDifferential (MooreLoopSpace X x₀) R) P ind :=
  S.twistingCocycle (mooreLoopEvaluation he₀ he₁ hθ) (mooreLoopEvaluation_mul he₀ he₁ hθ he)

/-- The entries of the twisting cocycle over the Moore loops are the push-forwards of the chains
along the evaluations into Moore loops. -/
@[simp]
theorem mooreTwistingCocycle_m (S : TwistingChainSystem ind ι R) (x y : P) :
    (S.mooreTwistingCocycle he₀ he₁ hθ he).m x y =
      cubicalChainSumMap R (mooreLoopEvaluation he₀ he₁ hθ x y) (S.chain x y) :=
  S.twistingCocycle_m _ x y

end TwistingChainSystem

/-! ### Continuation chain systems -/

namespace ContinuationChainSystem

variable [Fintype P] {ι : ∀ x y z, C(M x y × M y z, M x z)} {S : TwistingChainSystem ind ι R}
  {Q : Type*} [Fintype Q] {indQ : Q → ℤ} {M' : Q → Q → Type*} [∀ x y, TopologicalSpace (M' x y)]
  {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)} {S' : TwistingChainSystem indQ ι' R}
  {N : P → Q → Type*} [∀ x y, TopologicalSpace (N x y)] {κ : ∀ x y z, C(M x y × N y z, N x z)}
  {κ' : ∀ x y z, C(N x y × M' y z, N x z)} {c' : Q → B} {e' : ∀ x y, C(M' x y, MoorePath B)}
  {p : ∀ x y, C(N x y, MoorePath B)}
  (he₀' : ∀ x y u, (e' x y u).source = c' x) (he₁' : ∀ x y u, (e' x y u).target = c' y)
  (hp₀ : ∀ x y u, (p x y u).source = c x) (hp₁ : ∀ x y u, (p x y u).target = c' y)
  (hθ' : ∀ y, θ (c' y) = x₀)
  (he : ∀ x z y u v, e x y (ι x z y (u, v)) =
    (e x z u).trans (e z y v) ((he₁ x z u).trans (he₀ z y v).symm))
  (he' : ∀ x z y u v, e' x y (ι' x z y (u, v)) =
    (e' x z u).trans (e' z y v) ((he₁' x z u).trans (he₀' z y v).symm))
  (hκ : ∀ x z y u v, p x y (κ x z y (u, v)) =
    (e x z u).trans (p z y v) ((he₁ x z u).trans (hp₀ z y v).symm))
  (hκ' : ∀ x z y u v, p x y (κ' x z y (u, v)) =
    (p x z u).trans (e' z y v) ((hp₁ x z u).trans (he₀' z y v).symm))

/-- **The continuation cocycle over the Moore loops of a continuation chain system** whose spaces
`N x y` are evaluated into Moore paths from `c x` to `c' y`, concatenating along the composition
maps with the spaces of both ends, and then collapsed to loops at `x₀` by `θ`. It goes from the
twisting cocycle over the Moore loops of `S` to that of `S'`. -/
def mooreContinuationCocycle (T : ContinuationChainSystem κ κ' S S') :
    ContinuationCocycle (S.mooreTwistingCocycle he₀ he₁ hθ he)
      (S'.mooreTwistingCocycle he₀' he₁' hθ' he') :=
  T.continuationCocycle (mooreLoopEvaluationBetween hp₀ hp₁ hθ hθ')
    (mooreLoopEvaluation_mul he₀ he₁ hθ he) (mooreLoopEvaluation_mul he₀' he₁' hθ' he')
    (fun x z y u v ↦
      mooreLoopEvaluationBetween_mul he₀ he₁ hp₀ hp₁ hp₀ hp₁ hθ hθ hθ' (hκ x z y u v))
    fun x z y u v ↦
      mooreLoopEvaluationBetween_mul hp₀ hp₁ he₀' he₁' hp₀ hp₁ hθ hθ' hθ' (hκ' x z y u v)

/-- The entries of the continuation cocycle over the Moore loops are the push-forwards of the chains
along the evaluations into Moore loops. -/
@[simp]
theorem mooreContinuationCocycle_ν (T : ContinuationChainSystem κ κ' S S') (x : P) (y : Q) :
    (T.mooreContinuationCocycle he₀ he₁ hθ he₀' he₁' hp₀ hp₁ hθ' he he' hκ hκ').ν x y =
      cubicalChainSumMap R (mooreLoopEvaluationBetween hp₀ hp₁ hθ hθ' x y) (T.chain x y) :=
  T.continuationCocycle_ν ..

end ContinuationChainSystem

/-! ### Naturality in the target -/

section Target

variable {X' : Type*} [TopologicalSpace X'] {x₁ : X'} (g : C(X, X')) (hg : g x₀ = x₁)
  (hgθ : ∀ x, g.comp θ (c x) = x₁)

/-- **The evaluation into Moore loops is natural in the target**: evaluating through `g ∘ θ` is
evaluating through `θ` and then applying `Ωg`. -/
theorem mooreLoopEvaluation_comp (x y : P) :
    mooreLoopEvaluation he₀ he₁ hgθ x y =
      (MooreLoopSpace.map g hg).toContinuousMap.comp (mooreLoopEvaluation he₀ he₁ hθ x y) :=
  ContinuousMap.ext fun _ ↦ MooreLoopSpace.ext <| by simp [MoorePath.map_map]

namespace TwistingChainSystem

variable [Fintype P] {ι : ∀ x y z, C(M x y × M y z, M x z)}
  (he : ∀ x z y u v, e x y (ι x z y (u, v)) =
    (e x z u).trans (e z y v) ((he₁ x z u).trans (he₀ z y v).symm))

/-- **The twisting cocycle over the Moore loops is natural in the target**: the cocycle of `S` for
`g ∘ θ` is the image of the cocycle for `θ` under the morphism `C_*(Ωg)` of chain algebras. -/
@[simp]
theorem map_loopChainMap_mooreTwistingCocycle (S : TwistingChainSystem ind ι R) :
    (S.mooreTwistingCocycle he₀ he₁ hθ he).map (loopChainMap R g hg) =
      S.mooreTwistingCocycle he₀ he₁ hgθ he :=
  TwistingCocycle.ext fun x y ↦ by
    rw [TwistingCocycle.map_m, mooreTwistingCocycle_m, mooreTwistingCocycle_m,
      loopChainMap_cubicalChainSumMap, mooreLoopEvaluation_comp he₀ he₁ hθ g hg]

/-- **The continuation cocycle of a homotopy is natural in the target**: its entries for the
evaluation through `g ∘ θ` are the images under `C_*(Ωg)` of its entries for the evaluation
through `θ`. -/
theorem Homotopy.loopChainMap_continuationCocycle_mooreLoopEvaluation_ν [DecidableEq P]
    {S S' : TwistingChainSystem ind ι R} (T : S.Homotopy S') (x y : P) :
    loopChainMap R g hg ((T.continuationCocycle (mooreLoopEvaluation he₀ he₁ hθ)
        (mooreLoopEvaluation_mul he₀ he₁ hθ he)).ν x y) =
      (T.continuationCocycle (mooreLoopEvaluation he₀ he₁ hgθ)
        (mooreLoopEvaluation_mul he₀ he₁ hgθ he)).ν x y := by
  rw [Homotopy.continuationCocycle_ν, Homotopy.continuationCocycle_ν, map_add,
    loopChainMap_cubicalChainSumMap, mooreLoopEvaluation_comp he₀ he₁ hθ g hg, Matrix.one_apply,
    Matrix.one_apply]
  split_ifs <;> simp

end TwistingChainSystem

end Target

end TauCeti
