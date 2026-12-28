/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.MarkedEvaluation
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.HomotopicEvaluation
public import TauCeti.Topology.Homotopy.Homotopic.Homotopy

/-!
# Changing the evaluation map before a continuation cocycle

Let `S` be a twisting chain system on spaces `M x y`, with Moore paths `e x y : M x y → P B`, and
let `θ₀, θ₁ : B → X` be joined by a homotopy `H`. A marked homotopy `η` of `S` gives a continuation
cocycle from the twisting cocycle of `S` for `θ₀` to the one for `θ₁`
(`TauCeti.TwistingChainSystem.MarkedHomotopy.mooreHomotopyCocycle`). Let `T` be a continuation chain
system from `S` to `S'` on spaces `N x y`, whose points are evaluated into Moore loops
`r n = θ₁ (p n) * b n`: the image under `θ₁` of a path `p n` of `B`, followed by a path `b n` of
`X`. This file shows that the product of the two continuation cocycles is independent of the
choices of `η`, of `T` and of `H`, up to a parametrized cocycle.

The product is the continuation cocycle of one chain system, on the points of `N x y` with a
**marked time** on `p n` (`TauCeti.markedSpace`). A composition at the source is marked on one of
the two pieces (`TauCeti.markedLeft`, `TauCeti.markedRight`), and a composition at the target does
not move the mark (`TauCeti.markedTarget`). The chains

`(markStart)_* T x y + Σ_z (markedRight)_* (η x z × T z y)`

form a continuation chain system on the marked spaces (`TauCeti.ContinuationChainSystem.mark`): the
terms with the mark at the end of the first piece cancel those with the mark at the start of the
second. A marked point is evaluated by following `θ₀ ∘ p n` up to the mark, then the track of `H`,
then `θ₁ ∘ p n`, then `b n` (`TauCeti.markedContinuationEvaluation`). The push-forward of the chains
is the product of the two cocycles (`TauCeti.cubicalChainSumMap_mark_chain`).

If `T` represents classes `ν x y` of `H_*(N x y, A x y)`, then the new chain system represents the
images of `ν x y` under `markStart`, whatever `η` is, since its other terms are chains of the
subspace (`TauCeti.ContinuationChainSystem.IsRepresenting.mark`). The marked space is contracted
onto the points marked at the start, so representing chain systems on it are unique as soon as they
are on `N x y`. A homotopy of `H` relative to its ends gives a multiplicative homotopy of the
evaluation maps, so the uniqueness of continuation cocycles for homotopic evaluation maps
(`TauCeti.ContinuationChainSystem.IsRepresenting.nonempty_parametrizedCocycle_of_homotopy`) applies
(`TauCeti.nonempty_parametrizedCocycle_mooreHomotopyCocycle_comp`).

## Main definitions

* `TauCeti.markedTarget`: the composition map at the target of a marked point.
* `TauCeti.ContinuationChainSystem.mark`: the continuation chain system on the marked spaces of a
  marked homotopy and a continuation chain system.
* `TauCeti.markedContinuationEvaluation`: the evaluation of the marked spaces into Moore loops.

## Main results

* `TauCeti.cubicalChainSumMap_mark_chain`: the push-forward of the chains on the marked spaces is
  the product of the continuation cocycle of the change of evaluation map and that of `T`.
* `TauCeti.ContinuationChainSystem.IsRepresenting.mark`: marking a representing chain system gives a
  representing chain system.
* `TauCeti.nonempty_parametrizedCocycle_mooreHomotopyCocycle_comp`: independence of the product from
  the marked homotopy, the representing chain system and the homotopy up to homotopy.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped NNReal unitInterval

namespace TauCeti

universe u

variable {P Q : Type*} {B : Type*} [TopologicalSpace B]

/-! ### Composing a marked point at its target -/

section Target

variable {N : P → Q → Type*} [∀ x y, TopologicalSpace (N x y)] {M' : Q → Q → Type*}
  [∀ x y, TopologicalSpace (M' x y)] {p : ∀ x y, C(N x y, MoorePath B)}
  {κ' : ∀ x y z, C(N x y × M' y z, N x z)}
  (hp' : ∀ x z y u v, (p x y (κ' x z y (u, v))).length = (p x z u).length)

/-- The **composition map at the target of a marked point**: a point `n` of `N x z` marked at time
`τ`, followed by a point `v` of `M' z y`, gives `κ' (n, v)`, marked at the same time. Here `κ'` does
not change the length of the path `p n` on which the marks are put. -/
def markedTarget (x : P) (z y : Q) : C(markedSpace p x z × M' z y, markedSpace p x y) where
  toFun w := ⟨(κ' x z y (w.1.val.1, w.2), w.1.val.2), by
    simpa only [mem_markedSpace, hp'] using mem_markedSpace.1 w.1.property⟩
  continuous_toFun := by fun_prop

/-- Composing at the target keeps the marked time. -/
@[simp]
theorem coe_markedTarget (x : P) (z y : Q) (u : markedSpace p x z) (v : M' z y) :
    (markedTarget hp' x z y (u, v) : N x y × ℝ≥0) = (κ' x z y (u.val.1, v), u.val.2) :=
  (rfl)

/-- The composition map at the target of a marked point is associative. -/
theorem markedTarget_assoc {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)}
    (hκ' : ∀ x w z y (a : N x w) (b : M' w z) (c : M' z y),
      κ' x z y (κ' x w z (a, b), c) = κ' x w y (a, ι' w z y (b, c)))
    (x : P) (w z y : Q) (a : markedSpace p x w) (b : M' w z) (c : M' z y) :
    markedTarget hp' x z y (markedTarget hp' x w z (a, b), c) =
      markedTarget hp' x w y (a, ι' w z y (b, c)) :=
  Subtype.ext <| Prod.ext (hκ' ..) rfl

variable {M : P → P → Type*} [∀ x y, TopologicalSpace (M x y)]
  {e : ∀ x y, C(M x y, MoorePath B)} {κ : ∀ x y z, C(M x y × N y z, N x z)}
  (hp : ∀ x z y u v, (p x y (κ x z y (u, v))).length = (e x z u).length + (p z y v).length)
  (hκκ' : ∀ x w z y (a : M x w) (b : N w z) (c : M' z y),
    κ' x z y (κ x w z (a, b), c) = κ x w y (a, κ' w z y (b, c)))
include hκκ'

/-- Composing at the target commutes with composing at the source, when the second piece is
marked. -/
theorem markedTarget_markedLeft (x w : P) (z y : Q) (a : M x w) (b : markedSpace p w z)
    (c : M' z y) : markedTarget hp' x z y (markedLeft hp x w z (a, b), c) =
      markedLeft hp x w y (a, markedTarget hp' w z y (b, c)) :=
  Subtype.ext <| by simp [hκκ']

/-- Composing at the target commutes with composing at the source, when the first piece is
marked. -/
theorem markedTarget_markedRight (x w : P) (z y : Q) (a : markedSpace e x w) (b : N w z)
    (c : M' z y) : markedTarget hp' x z y (markedRight hp x w z (a, b), c) =
      markedRight hp x w y (a, κ' w z y (b, c)) :=
  Subtype.ext <| by simp [hκκ']

end Target

/-! ### Marking a continuation chain system -/

namespace ContinuationChainSystem

variable [Fintype P] [Fintype Q] {ind : P → ℤ} {indQ : Q → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {M' : Q → Q → Type*} [∀ x y, TopologicalSpace (M' x y)]
  {N : P → Q → Type*} [∀ x y, TopologicalSpace (N x y)]
  {ι : ∀ x y z, C(M x y × M y z, M x z)} {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)}
  {κ : ∀ x y z, C(M x y × N y z, N x z)} {κ' : ∀ x y z, C(N x y × M' y z, N x z)}
  {R : Type*} [CommRing R] {S : TwistingChainSystem ind ι R} {S' : TwistingChainSystem indQ ι' R}
  {e : ∀ x y, C(M x y, MoorePath B)} {p : ∀ x y, C(N x y, MoorePath B)}
  {he : ∀ x z y u v, (e x y (ι x z y (u, v))).length = (e x z u).length + (e z y v).length}

section Break

omit [Fintype P] [Fintype Q]

/-- A composite at the source marked at its start is a composite marked at the start of its first
piece. -/
private theorem cubicalChainSumMap_markStart_source
    (hp : ∀ x z y u v, (p x y (κ x z y (u, v))).length = (e x z u).length + (p z y v).length)
    (x z : P) (y : Q) (a : normalizedCubicalChainAlgebra (M x z) R)
    (b : normalizedCubicalChainAlgebra (N z y) R) :
    cubicalChainSumMap R (markStart p x y) (cubicalChainSumPairing R (κ x z y) a b) =
      cubicalChainSumPairing R (markedRight hp x z y)
        (cubicalChainSumMap R (markStart e x z) a) b := by
  rw [cubicalChainSumMap_cubicalChainSumPairing_of_comp (f' := markedRight hp x z y)
    (h := markStart e x z) (h' := ContinuousMap.id (N z y))
    (fun u v ↦ Subtype.ext <| by simp), cubicalChainSumMap_id, LinearMap.id_apply]

/-- A composite at the target marked at its start is a composite marked at the start of its first
piece. -/
private theorem cubicalChainSumMap_markStart_target
    (hp' : ∀ x z y u v, (p x y (κ' x z y (u, v))).length = (p x z u).length)
    (x : P) (z y : Q) (a : normalizedCubicalChainAlgebra (N x z) R)
    (b : normalizedCubicalChainAlgebra (M' z y) R) :
    cubicalChainSumMap R (markStart p x y) (cubicalChainSumPairing R (κ' x z y) a b) =
      cubicalChainSumPairing R (markedTarget hp' x z y)
        (cubicalChainSumMap R (markStart p x z) a) b := by
  rw [cubicalChainSumMap_cubicalChainSumPairing_of_comp (f' := markedTarget hp' x z y)
    (h := markStart p x z) (h' := ContinuousMap.id (M' z y))
    (fun u v ↦ Subtype.ext <| by simp), cubicalChainSumMap_id, LinearMap.id_apply]

/-- Marking a composite at the end of its first piece is marking it at the start of its second
piece. -/
private theorem cubicalChainSumPairing_markedRight_markEnd
    (hp : ∀ x z y u v, (p x y (κ x z y (u, v))).length = (e x z u).length + (p z y v).length)
    (x z : P) (y : Q) (a : normalizedCubicalChainAlgebra (M x z) R)
    (b : normalizedCubicalChainAlgebra (N z y) R) :
    cubicalChainSumPairing R (markedRight hp x z y) (cubicalChainSumMap R (markEnd e x z) a) b =
      cubicalChainSumPairing R (markedLeft hp x z y) a
        (cubicalChainSumMap R (markStart p z y) b) := by
  have h₁ := cubicalChainSumPairing_comp_prodMap (markedLeft hp x z y)
    (ContinuousMap.id (M x z)) (markStart p z y) a b
  have h₂ := cubicalChainSumPairing_comp_prodMap (markedRight hp x z y) (markEnd e x z)
    (ContinuousMap.id (N z y)) a b
  rw [cubicalChainSumMap_id, LinearMap.id_apply] at h₁ h₂
  rw [← h₁, ← h₂]
  exact congrArg (fun f ↦ cubicalChainSumPairing R f a b)
    (ContinuousMap.ext fun ⟨u, v⟩ ↦ Subtype.ext <| by simp)

end Break

/-- **The continuation chain system on the marked spaces** of a continuation chain system `T` from
`S` to `S'` and a marked homotopy `η` of `S`. Its chain at `(x, y)` is the chain of `T` marked at
the start, plus the products of the chains of `η` with those of `T`, marked on the first piece:

`(markStart)_* T x y + Σ_z (markedRight)_* (η x z × T z y)`.

In its boundary the terms marked at a break between `S` and `T` cancel, since the end of the first
piece is the start of the second. -/
def mark (T : ContinuationChainSystem κ κ' S S') (η : S.MarkedHomotopy he)
    (hp : ∀ x z y u v, (p x y (κ x z y (u, v))).length = (e x z u).length + (p z y v).length)
    (hp' : ∀ x z y u v, (p x y (κ' x z y (u, v))).length = (p x z u).length)
    (hκ : ∀ x w z y (a : M x w) (b : M w z) (c : N z y),
      κ x z y (ι x w z (a, b), c) = κ x w y (a, κ w z y (b, c)))
    (hκκ' : ∀ x w z y (a : M x w) (b : N w z) (c : M' z y),
      κ' x z y (κ x w z (a, b), c) = κ x w y (a, κ' w z y (b, c))) :
    ContinuationChainSystem (N := fun x y ↦ markedSpace p x y) (markedLeft hp) (markedTarget hp')
      S S' where
  chain x y := cubicalChainSumMap R (markStart p x y) (T.chain x y) +
    ∑ z, cubicalChainSumPairing R (markedRight hp x z y) (η.chain x z) (T.chain z y)
  mem_graded x y := by
    refine add_mem (cubicalChainSumMap_mem _ (T.mem_graded x y))
      (Submodule.sum_mem _ fun z _ ↦ ?_)
    have hdeg : ind z - ind x + (indQ y - ind z) = indQ y - ind x := by ring
    exact hdeg ▸ cubicalChainSumPairing_mem _ (η.mem_graded x z) (T.mem_graded z y)
  continuation x y := by
    have h₁ (z : P) := cubicalChainSumMap_markStart_source hp x z y (S.chain x z) (T.chain z y)
    have h₂ (z : Q) := cubicalChainSumMap_markStart_target hp' x z y (T.chain x z) (S'.chain z y)
    have h₃ (z : P) := cubicalChainSumPairing_markedRight_markEnd hp x z y (S.chain x z)
      (T.chain z y)
    have h₄ (z w : P) := cubicalChainSumPairing_assoc (R := R)
      (markedRight_markedLeft hp he hκ x w z y) (S.chain x w) (η.chain w z) (T.chain z y)
    have h₅ (z w : P) := cubicalChainSumPairing_assoc (R := R)
      (markedRight_assoc hp he hκ x w z y) (η.chain x w) (S.chain w z) (T.chain z y)
    have h₆ (z : Q) (w : P) := cubicalChainSumPairing_assoc (R := R)
      (markedTarget_markedRight hp' hp hκκ' x w z y) (η.chain x w) (T.chain w z) (S'.chain z y)
    have hσ (w : P) : (ind x - ind w - 1).negOnePow = -(ind w - ind x).negOnePow :=
      Int.negOnePow_eq_neg_of_odd_sub ⟨ind x - ind w - 1, by ring⟩
    have hτ (z : P) (w : Q) : (ind z - ind x).negOnePow * (ind z - indQ w - 1).negOnePow =
        (ind x - indQ w - 1).negOnePow := by
      rw [← Int.negOnePow_add]
      exact Int.negOnePow_eq_iff _ _ |>.2 ⟨ind z - ind x, by ring⟩
    simp only [map_add, map_sum, cubicalChainDifferential_cubicalChainSumMap, T.continuation,
      cubicalChainDifferential_cubicalChainSumPairing _ (η.mem_graded x _), η.homotopy,
      continuationChainSum_def, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, map_zsmul_unit, LinearMap.smul_apply, h₁, h₂, h₃, h₄, h₅, h₆,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, Finset.smul_sum, smul_smul, hσ, hτ,
      Units.neg_smul, Finset.sum_neg_distrib, map_neg, LinearMap.neg_apply]
    -- The double sums over a break marked on its first piece cancel; the others agree after
    -- exchanging the summations.
    rw [Finset.sum_comm (f := fun z w ↦ cubicalChainSumPairing R (markedLeft hp x w y) (S.chain x w)
        (cubicalChainSumPairing R (markedRight hp w z y) (η.chain w z) (T.chain z y))),
      Finset.sum_comm (f := fun z w ↦ (ind w - ind x).negOnePow •
        cubicalChainSumPairing R (markedRight hp x w y) (η.chain x w)
          (cubicalChainSumPairing R (κ w z y) (S.chain w z) (T.chain z y))),
      Finset.sum_comm (f := fun z w ↦ (ind x - indQ w - 1).negOnePow •
        cubicalChainSumPairing R (markedRight hp x z y) (η.chain x z)
          (cubicalChainSumPairing R (κ' z w y) (T.chain z w) (S'.chain w y)))]
    abel

/-- The chains of the continuation chain system on the marked spaces. -/
@[simp]
theorem mark_chain (T : ContinuationChainSystem κ κ' S S') (η : S.MarkedHomotopy he)
    (hp : ∀ x z y u v, (p x y (κ x z y (u, v))).length = (e x z u).length + (p z y v).length)
    (hp' : ∀ x z y u v, (p x y (κ' x z y (u, v))).length = (p x z u).length)
    (hκ : ∀ x w z y (a : M x w) (b : M w z) (c : N z y),
      κ x z y (ι x w z (a, b), c) = κ x w y (a, κ w z y (b, c)))
    (hκκ' : ∀ x w z y (a : M x w) (b : N w z) (c : M' z y),
      κ' x z y (κ x w z (a, b), c) = κ x w y (a, κ' w z y (b, c))) (x : P) (y : Q) :
    (T.mark η hp hp' hκ hκκ').chain x y =
      cubicalChainSumMap R (markStart p x y) (T.chain x y) +
        ∑ z, cubicalChainSumPairing R (markedRight hp x z y) (η.chain x z) (T.chain z y) :=
  (rfl)

end ContinuationChainSystem

/-! ### The evaluation of the marked continuation spaces into Moore loops -/

section Evaluation

variable {N : P → Q → Type*} [∀ x y, TopologicalSpace (N x y)] {X : Type*} [TopologicalSpace X]
  {x₀ : X} {c : P → B} {p : ∀ x y, C(N x y, MoorePath B)} {b : ∀ x y, C(N x y, MoorePath X)}
  {θ₀ θ₁ : C(B, X)} (hθ₀ : ∀ x, θ₀ (c x) = x₀) (hθ₁ : ∀ x, θ₁ (c x) = x₀)
  (H : θ₀.Homotopy θ₁) (hp₀ : ∀ x y n, (p x y n).source = c x)
  (hpb : ∀ x y n, θ₁ (p x y n).target = (b x y n).source) (hb : ∀ x y n, (b x y n).target = x₀)

/-- **The evaluation of the marked continuation spaces into Moore loops.** A point `n` of `N x y`
marked at time `τ` gives the path `θ₀ ∘ p n` up to the time `τ`, then the track of the homotopy `H`
at `p n τ`, then `θ₁ ∘ p n` after `τ`, and then the path `b n` of `X`. -/
def markedContinuationEvaluation (x : P) (y : Q) : C(markedSpace p x y, MooreLoopSpace X x₀) where
  toFun w := ⟨((p x y w.val.1).mapSplit H w.val.2).trans (b x y w.val.1) (by simp [hpb]),
    by simp [hp₀, hθ₀], by simp [hb]⟩
  continuous_toFun := by
    refine MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 ?_
    exact Continuous.moorePath_trans (f := fun w : markedSpace p x y ↦
        (p x y w.val.1).mapSplit H w.val.2) (g := fun w ↦ b x y w.val.1) (by fun_prop)
      (by fun_prop) fun w ↦ by simp [hpb]

/-- The Moore path underlying the evaluation of a marked point. -/
@[simp]
theorem toMoorePath_markedContinuationEvaluation (x : P) (y : Q) (w : markedSpace p x y) :
    (markedContinuationEvaluation hθ₀ H hp₀ hpb hb x y w).toMoorePath =
      ((p x y w.val.1).mapSplit H w.val.2).trans (b x y w.val.1) (by simp [hpb]) :=
  (rfl)

variable {r : ∀ x y, C(N x y, MooreLoopSpace X x₀)}
  (hr : ∀ x y n, (r x y n).toMoorePath = ((p x y n).map θ₁).trans (b x y n) (by simp [hpb]))

include hr in
/-- A point marked at the start is evaluated to the track of `H` at `c x` followed by its Moore loop
for `θ₁`. -/
theorem markedContinuationEvaluation_markStart (x : P) (y : Q) (n : N x y) :
    markedContinuationEvaluation hθ₀ H hp₀ hpb hb x y (markStart p x y n) =
      H.mooreTrackLoop (hθ₀ x) (hθ₁ x) * r x y n :=
  MooreLoopSpace.ext <| by
    simpa [MooreLoopSpace.toMoorePath_mul, hr, hp₀] using MoorePath.trans_assoc ..

section Source

variable {M : P → P → Type*} [∀ x y, TopologicalSpace (M x y)]
  {ι : ∀ x y z, C(M x y × M y z, M x z)} {κ : ∀ x y z, C(M x y × N y z, N x z)}
  {e : ∀ x y, C(M x y, MoorePath B)} (he₀ : ∀ x y u, (e x y u).source = c x)
  (he₁ : ∀ x y u, (e x y u).target = c y)
  (hpκ : ∀ x z y u v, p x y (κ x z y (u, v)) =
    (e x z u).trans (p z y v) ((he₁ x z u).trans (hp₀ z y v).symm))
  (hbκ : ∀ x z y u v, b x y (κ x z y (u, v)) = b z y v)

include hpκ in
/-- If the path of a composite at the source is the concatenation of the two paths, its length is
the sum of their lengths. -/
theorem length_eq_add_of_eq_trans_source (x z : P) (y : Q) (u : M x z) (v : N z y) :
    (p x y (κ x z y (u, v))).length = (e x z u).length + (p z y v).length := by
  rw [hpκ, MoorePath.length_trans]

include hbκ in
/-- The evaluation of marked points is multiplicative for the composition map marking the second
piece, with the first piece evaluated through `θ₀`. -/
theorem markedContinuationEvaluation_markedLeft (x z : P) (y : Q) (u : M x z)
    (w : markedSpace p z y) :
    markedContinuationEvaluation hθ₀ H hp₀ hpb hb x y
        (markedLeft (length_eq_add_of_eq_trans_source hp₀ he₁ hpκ) x z y (u, w)) =
      mooreLoopEvaluation he₀ he₁ hθ₀ x z u *
        markedContinuationEvaluation hθ₀ H hp₀ hpb hb z y w :=
  MooreLoopSpace.ext <| by
    simpa [hpκ, hbκ, MooreLoopSpace.toMoorePath_mul] using MoorePath.trans_assoc ..

include hbκ hr in
/-- The evaluation of marked points is multiplicative for the composition map marking the first
piece, which is evaluated as a marked point of `M x z`. -/
theorem markedContinuationEvaluation_markedRight (x z : P) (y : Q) (u : markedSpace e x z)
    (n : N z y) :
    markedContinuationEvaluation hθ₀ H hp₀ hpb hb x y
        (markedRight (length_eq_add_of_eq_trans_source hp₀ he₁ hpκ) x z y (u, n)) =
      markedLoopEvaluation he₀ he₁ hθ₀ hθ₁ H x z u * r z y n :=
  MooreLoopSpace.ext <| by
    simpa [hpκ, hbκ, hr, MoorePath.mapSplit_trans_of_le _ _ _ _ (mem_markedSpace.1 u.property),
      MooreLoopSpace.toMoorePath_mul] using MoorePath.trans_assoc ..

end Source

section Target

variable {M' : Q → Q → Type*} [∀ x y, TopologicalSpace (M' x y)]
  {κ' : ∀ x y z, C(N x y × M' y z, N x z)} {q' : ∀ x y, C(M' x y, MooreLoopSpace X x₀)}
  (hpκ' : ∀ x z y u v, p x y (κ' x z y (u, v)) = p x z u)
  (hbκ' : ∀ x z y u v, b x y (κ' x z y (u, v)) =
    (b x z u).trans (q' z y v).toMoorePath (by simp [hb]))

include hbκ' in
/-- The evaluation of marked points is multiplicative for the composition map at the target. -/
theorem markedContinuationEvaluation_markedTarget (x : P) (z y : Q) (w : markedSpace p x z)
    (v : M' z y) :
    markedContinuationEvaluation hθ₀ H hp₀ hpb hb x y
        (markedTarget (fun x z y u v ↦ congrArg MoorePath.length (hpκ' x z y u v)) x z y (w, v)) =
      markedContinuationEvaluation hθ₀ H hp₀ hpb hb x z w * q' z y v :=
  MooreLoopSpace.ext <| by
    simpa [hpκ', hbκ', MooreLoopSpace.toMoorePath_mul] using (MoorePath.trans_assoc ..).symm

end Target

/-! ### Homotopies of the evaluation -/

/-- A homotopy of homotopies relative to their ends, at time `s`. -/
private def homotopyAt {H₀ H₁ : θ₀.Homotopy θ₁}
    (F : H₀.toContinuousMap.HomotopyRel H₁.toContinuousMap ({0, 1} ×ˢ Set.univ)) (s : I) :
    θ₀.Homotopy θ₁ where
  toFun q := F (s, q)
  continuous_toFun := by fun_prop
  map_zero_left m := (F.eq_fst s (by simp)).trans (H₀.apply_zero m)
  map_one_left m := (F.eq_fst s (by simp)).trans (H₀.apply_one m)

/-- A homotopy of `H₀` to `H₁` relative to their ends gives a homotopy of the evaluation maps of the
marked points. -/
private def markedContinuationEvaluationHomotopy {H₀ H₁ : θ₀.Homotopy θ₁}
    (F : H₀.toContinuousMap.HomotopyRel H₁.toContinuousMap ({0, 1} ×ˢ Set.univ)) (x : P) (y : Q) :
    (markedContinuationEvaluation hθ₀ H₀ hp₀ hpb hb x y).Homotopy
      (markedContinuationEvaluation hθ₀ H₁ hp₀ hpb hb x y) where
  toFun w := markedContinuationEvaluation hθ₀ (homotopyAt F w.1) hp₀ hpb hb x y w.2
  continuous_toFun := by
    refine MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 ?_
    have hF : Continuous fun w : I × B ↦ (homotopyAt F w.1).mooreTrack w.2 := by
      refine MoorePath.continuous_iff.2 ⟨by simpa using continuous_const, ?_⟩
      simp only [ContinuousMap.Homotopy.mooreTrack_apply]
      exact F.continuous.comp (by fun_prop)
    simp only [Function.comp_def, toMoorePath_markedContinuationEvaluation, MoorePath.mapSplit_def]
    refine Continuous.moorePath_trans (Continuous.moorePath_trans (by fun_prop)
      (Continuous.moorePath_trans ?_ (by fun_prop) _) _) (by fun_prop) _
    exact hF.comp (by fun_prop :
      Continuous fun w : I × markedSpace p x y ↦ (w.1, p x y w.2.val.1 w.2.val.2))
  map_zero_left w := by
    congr 2
    exact ContinuousMap.Homotopy.ext F.apply_zero
  map_one_left w := by
    congr 2
    exact ContinuousMap.Homotopy.ext F.apply_one

end Evaluation

/-! ### The composite of the change of evaluation and a continuation cocycle -/

section Composite

variable [Fintype P] [Fintype Q] {ind : P → ℤ} {indQ : Q → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {M' : Q → Q → Type*} [∀ x y, TopologicalSpace (M' x y)]
  {ι : ∀ x y z, C(M x y × M y z, M x z)} {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)}
  {e : ∀ x y, C(M x y, MoorePath B)} {c : P → B} {X : Type*} [TopologicalSpace X] {x₀ : X}
  (he₀ : ∀ x y u, (e x y u).source = c x) (he₁ : ∀ x y u, (e x y u).target = c y)
  (he : ∀ x z y u v, e x y (ι x z y (u, v)) =
    (e x z u).trans (e z y v) ((he₁ x z u).trans (he₀ z y v).symm))
  {θ₀ θ₁ : C(B, X)} (hθ₀ : ∀ x, θ₀ (c x) = x₀) (hθ₁ : ∀ x, θ₁ (c x) = x₀)
  {q' : ∀ x y, C(M' x y, MooreLoopSpace X x₀)}

section Push

variable {N : P → Q → Type*} [∀ x y, TopologicalSpace (N x y)]
  {κ : ∀ x y z, C(M x y × N y z, N x z)} {κ' : ∀ x y z, C(N x y × M' y z, N x z)}
  {R : Type*} [CommRing R] {S : TwistingChainSystem ind ι R} {S' : TwistingChainSystem indQ ι' R}
  {p : ∀ x y, C(N x y, MoorePath B)} {b : ∀ x y, C(N x y, MoorePath X)}
  {r : ∀ x y, C(N x y, MooreLoopSpace X x₀)} (H : θ₀.Homotopy θ₁)
  (hp₀ : ∀ x y n, (p x y n).source = c x)
  (hpb : ∀ x y n, θ₁ (p x y n).target = (b x y n).source) (hb : ∀ x y n, (b x y n).target = x₀)
  (hr : ∀ x y n, (r x y n).toMoorePath = ((p x y n).map θ₁).trans (b x y n) (by simp [hpb]))
  (hpκ : ∀ x z y u v, p x y (κ x z y (u, v)) =
    (e x z u).trans (p z y v) ((he₁ x z u).trans (hp₀ z y v).symm))
  (hbκ : ∀ x z y u v, b x y (κ x z y (u, v)) = b z y v)
  (hpκ' : ∀ x z y u v, p x y (κ' x z y (u, v)) = p x z u)
  (hκ : ∀ x w z y (a : M x w) (b : M w z) (c : N z y),
    κ x z y (ι x w z (a, b), c) = κ x w y (a, κ w z y (b, c)))
  (hκκ' : ∀ x w z y (a : M x w) (b : N w z) (c : M' z y),
    κ' x z y (κ x w z (a, b), c) = κ x w y (a, κ' w z y (b, c)))

include hbκ hr in
/-- **The push-forward of the chains on the marked spaces is the product of two continuation
cocycles**: that of the marked homotopy `η` for the homotopy `H` of evaluation maps, and that of
`T`. -/
theorem cubicalChainSumMap_mark_chain [DecidableEq P] (T : ContinuationChainSystem κ κ' S S')
    (η : S.MarkedHomotopy (length_eq_add_of_eq_trans he₀ he₁ he)) (x : P) (y : Q) :
    cubicalChainSumMap R (markedContinuationEvaluation hθ₀ H hp₀ hpb hb x y)
        ((T.mark η (length_eq_add_of_eq_trans_source hp₀ he₁ hpκ)
          (fun x z y u v ↦ congrArg MoorePath.length (hpκ' x z y u v)) hκ hκκ').chain x y) =
      ∑ z, (η.mooreHomotopyCocycle he₀ he₁ he hθ₀ hθ₁ H).ν x z *
        cubicalChainSumMap R (r z y) (T.chain z y) := by
  rw [ContinuationChainSystem.mark_chain, map_add, map_sum, ← LinearMap.comp_apply,
    ← cubicalChainSumMap_comp, ← cubicalChainPoint_mul_cubicalChainSumMap _
      (markedContinuationEvaluation_markStart hθ₀ hθ₁ H hp₀ hpb hb hr x y)]
  simp only [TwistingChainSystem.MarkedHomotopy.mooreHomotopyCocycle_ν, add_mul,
    Finset.sum_add_distrib, fun z ↦ cubicalChainSumMap_cubicalChainSumPairing_of_mul (R := R)
      (markedContinuationEvaluation_markedRight hθ₀ hθ₁ H hp₀ hpb hb hr he₀ he₁ hpκ hbκ x z y)]
  simp [Matrix.diagonal_apply]

end Push

/-! ### Independence of the marked homotopy, the chain system and the homotopy -/

section Representing

variable {N : P → Q → TopCat.{u}} {κ : ∀ x y z, C(M x y × N y z, N x z)}
  {κ' : ∀ x y z, C(N x y × M' y z, N x z)} {k : Type u} [CommRing k]
  {S : TwistingChainSystem ind ι k} {S' : TwistingChainSystem indQ ι' k}
  {p : ∀ x y, C(N x y, MoorePath B)} {A : ∀ x y, Set (N x y)}
  {ν : ∀ x y, ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology (ind x - indQ y).toNat}

omit [Fintype P] [Fintype Q] in
variable (p) in
/-- Marking at the start carries a subset of `N x y` into the marked points over it. -/
theorem mapsTo_markStart {x : P} {y : Q} (A : Set (N x y)) :
    Set.MapsTo (markStart p x y) A (forgetMark p x y ⁻¹' A) :=
  fun u hu ↦ by simpa using hu

/-- **Marking a representing continuation chain system gives a representing one.** If `T` represents
the classes `ν x y` relative to subspaces `A x y` containing the composites at the source, then the
chain system on the marked spaces represents the images of `ν x y` under `markStart`, relative to
the marked points over `A x y`. These classes do not involve the marked homotopy `η`. -/
theorem ContinuationChainSystem.IsRepresenting.mark {T : ContinuationChainSystem κ κ' S S'}
    (hT : T.IsRepresenting A ν)
    {hl : ∀ x z y u v, (e x y (ι x z y (u, v))).length = (e x z u).length + (e z y v).length}
    (η : S.MarkedHomotopy hl)
    (hp : ∀ x z y u v, (p x y (κ x z y (u, v))).length = (e x z u).length + (p z y v).length)
    (hp' : ∀ x z y u v, (p x y (κ' x z y (u, v))).length = (p x z u).length)
    (hκ : ∀ x w z y (a : M x w) (b : M w z) (c : N z y),
      κ x z y (ι x w z (a, b), c) = κ x w y (a, κ w z y (b, c)))
    (hκκ' : ∀ x w z y (a : M x w) (b : N w z) (c : M' z y),
      κ' x z y (κ x w z (a, b), c) = κ x w y (a, κ' w z y (b, c)))
    (hA : ∀ x z y w, κ x z y w ∈ A x y) :
    (T.mark η hp hp' hκ hκκ').IsRepresenting (N := fun x y ↦ TopCat.of (markedSpace p x y))
      (fun x y ↦ forgetMark p x y ⁻¹' A x y) fun x y ↦
        (HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k
          (TopPair.ofSubsetMap (B := A x y) (B' := forgetMark p x y ⁻¹' A x y)
            (TopCat.ofHom (markStart p x y)) (mapsTo_markStart p _)))
              (ind x - indQ y).toNat).hom (ν x y) := by
  refine (ContinuationChainSystem.isRepresenting_iff
    (N := fun x y ↦ TopCat.of (markedSpace p x y)) _ _).2 fun x y hxy ↦ ?_
  let R (z : P) := (markedRight hp x z y).codRestrict (forgetMark p x y ⁻¹' A x y)
    fun ⟨u, v⟩ ↦ by simpa using hA x z y (u.val.1, v)
  have h := (((T.isRepresenting_iff ν).1 hT x y hxy).map (B := forgetMark p x y ⁻¹' A x y)
    (TopCat.ofHom (markStart p x y))
    (mapsTo_markStart p _)).sub_cubicalChainDifferential_add (zero_mem _)
      (b := ∑ z, cubicalChainSumPairing k (R z) (η.chain x z) (T.chain z y))
      (Submodule.sum_mem _ fun z _ ↦ by
        have hdeg : ind z - ind x + (indQ y - ind z) = -((ind x - indQ y).toNat : ℤ) := by omega
        exact hdeg ▸ cubicalChainSumPairing_mem _ (η.mem_graded x z) (T.mem_graded z y))
  rw [map_zero, sub_zero, map_sum] at h
  have hR (z : P) : (ContinuousMap.subtypeVal (forgetMark p x y ⁻¹' A x y)).comp (R z) =
      markedRight hp x z y := ContinuousMap.subtypeVal_comp_codRestrict _ _ _
  simp only [cubicalChainSumMap_cubicalChainSumPairing, hR] at h
  rw [ContinuationChainSystem.mark_chain]
  exact h

variable {b : ∀ x y, C(N x y, MoorePath X)} {r : ∀ x y, C(N x y, MooreLoopSpace X x₀)}

/-- **The change of evaluation map followed by a continuation cocycle does not depend on the
choices.** Let `T₀` and `T₁` be continuation chain systems from `S` to `S'` representing the same
classes `ν x y` of the pairs `(N x y, A x y)`, let `η₀` and `η₁` be marked homotopies of `S`, and
let `H₀` and `H₁` be homotopies from `θ₀` to `θ₁` which are homotopic relative to their ends. Let
the Moore loop `r n` of a point `n` of `N x y` be the image under `θ₁` of a path `p n` of `B`
followed by a path `b n` of `X`, compatibly with the composition maps. If the composites lie in the
subspaces `A x y` and the maps `H_*(N x y) → H_*(N x y, A x y)` are injective in degree
`ind x - indQ y`, then the product of the continuation cocycle of `η₀` and `H₀` with that of `T₀`,
and the product of the continuation cocycle of `η₁` and `H₁` with that of `T₁`, are related by a
parametrized cocycle. So they induce chain homotopic maps of twisted complexes
(`TauCeti.ParametrizedCocycle.homotopy`).

The continuation cocycles `μ₀` and `μ₁` of `T₀` and `T₁`, and the twisting cocycle `mQ` of `S'`, are
given up to equality of their entries, since they are often built through a different evaluation. -/
theorem nonempty_parametrizedCocycle_mooreHomotopyCocycle_comp [DecidableEq P]
    {T₀ T₁ : ContinuationChainSystem κ κ' S S'}
    (hT₀ : T₀.IsRepresenting A ν) (hT₁ : T₁.IsRepresenting A ν)
    (η₀ η₁ : S.MarkedHomotopy (length_eq_add_of_eq_trans he₀ he₁ he)) {H₀ H₁ : θ₀.Homotopy θ₁}
    (F : H₀.Homotopic H₁)
    (hp₀ : ∀ x y n, (p x y n).source = c x)
    (hpb : ∀ x y n, θ₁ (p x y n).target = (b x y n).source) (hb : ∀ x y n, (b x y n).target = x₀)
    (hr : ∀ x y n, (r x y n).toMoorePath = ((p x y n).map θ₁).trans (b x y n) (by simp [hpb]))
    (hpκ : ∀ x z y u v, p x y (κ x z y (u, v)) =
      (e x z u).trans (p z y v) ((he₁ x z u).trans (hp₀ z y v).symm))
    (hbκ : ∀ x z y u v, b x y (κ x z y (u, v)) = b z y v)
    (hpκ' : ∀ x z y u v, p x y (κ' x z y (u, v)) = p x z u)
    (hbκ' : ∀ x z y u v, b x y (κ' x z y (u, v)) =
      (b x z u).trans (q' z y v).toMoorePath (by simp [hb]))
    (hκ : ∀ x w z y (a : M x w) (b : M w z) (c : N z y),
      κ x z y (ι x w z (a, b), c) = κ x w y (a, κ w z y (b, c)))
    (hκκ' : ∀ x w z y (a : M x w) (b : N w z) (c : M' z y),
      κ' x z y (κ x w z (a, b), c) = κ x w y (a, κ' w z y (b, c)))
    (hκ' : ∀ x w z y (a : N x w) (b : M' w z) (c : M' z y),
      κ' x z y (κ' x w z (a, b), c) = κ' x w y (a, ι' w z y (b, c)))
    (hA : ∀ x z y w, κ x z y w ∈ A x y) (hA' : ∀ x z y w, κ' x z y w ∈ A x y)
    (hinj : ∀ x y, indQ y ≤ ind x → Function.Injective (HomologicalComplex.homologyMap
      (cokernel.π ((normalizedCubicalChainComplex k).map (TopPair.ofSubset (A x y)).map))
        (ind x - indQ y).toNat).hom)
    (hq' : ∀ x z y (u : M' x z) (v : M' z y), q' x y (ι' x z y (u, v)) = q' x z u * q' z y v)
    {mQ : TwistingCocycle (R := k) (A := loopChainAlgebra X x₀ k)
      (cubicalChainGrading (MooreLoopSpace X x₀) k)
      (cubicalChainDifferential (MooreLoopSpace X x₀) k) Q indQ}
    (hmQ : S'.twistingCocycle q' hq' = mQ)
    {μ₀ μ₁ : ContinuationCocycle (S.mooreTwistingCocycle he₀ he₁ hθ₁ he) mQ}
    (hμ₀ : ∀ x y, μ₀.ν x y = cubicalChainSumMap k (r x y) (T₀.chain x y))
    (hμ₁ : ∀ x y, μ₁.ν x y = cubicalChainSumMap k (r x y) (T₁.chain x y)) :
    Nonempty (ParametrizedCocycle
      ((η₀.mooreHomotopyCocycle he₀ he₁ he hθ₀ hθ₁ H₀).comp (loopChain_isDGAlgebra X x₀ k) μ₀)
      ((η₁.mooreHomotopyCocycle he₀ he₁ he hθ₀ hθ₁ H₁).comp (loopChain_isDGAlgebra X x₀ k)
        μ₁)) := by
  obtain ⟨F⟩ := ContinuousMap.Homotopy.homotopic_def.1 F
  have hp := length_eq_add_of_eq_trans_source hp₀ he₁ hpκ
  have hp' (x : P) (z y : Q) (u : N x z) (v : M' z y) :=
    congrArg MoorePath.length (hpκ' x z y u v)
  obtain ⟨h⟩ := (hT₀.mark η₀ hp hp' hκ hκκ' hA).nonempty_parametrizedCocycle_of_homotopy
    (hT₁.mark η₁ hp hp' hκ hκκ' hA) (markedLeft_assoc hp (length_eq_add_of_eq_trans he₀ he₁ he) hκ)
    (markedTarget_markedLeft hp' hp hκκ') (markedTarget_assoc hp' hκ')
    (fun x z y ⟨u, w⟩ ↦ by simpa using hA x z y (u, w.val.1))
    (fun x z y ⟨w, v⟩ ↦ by simpa using hA' x z y (w.val.1, v))
    (fun x y hxy ↦ TopPair.injective_homologyMap_cokernel_π_of_homotopy (k := k)
      (X := TopCat.of (markedSpace p x y)) (TopCat.ofHom (forgetMark p x y)) (fun _ h ↦ h)
      (TopCat.ofHom (markStart p x y)) (markedSpaceContraction p x y) _ (hinj x y hxy))
    (mooreLoopEvaluation_mul he₀ he₁ hθ₀ he) hq'
    (markedContinuationEvaluation_markedLeft hθ₀ H₀ hp₀ hpb hb he₀ he₁ hpκ hbκ)
    (markedContinuationEvaluation_markedTarget hθ₀ H₀ hp₀ hpb hb hpκ' hbκ')
    (markedContinuationEvaluation_markedLeft hθ₀ H₁ hp₀ hpb hb he₀ he₁ hpκ hbκ)
    (markedContinuationEvaluation_markedTarget hθ₀ H₁ hp₀ hpb hb hpκ' hbκ')
    (markedContinuationEvaluationHomotopy hθ₀ hp₀ hpb hb F)
    (fun x z y t ↦ markedContinuationEvaluation_markedLeft hθ₀ (homotopyAt F t) hp₀ hpb hb he₀ he₁
      hpκ hbκ x z y)
    (fun x z y t ↦ markedContinuationEvaluation_markedTarget hθ₀ (homotopyAt F t) hp₀ hpb hb hpκ'
      hbκ' x z y)
  refine ⟨h.copy rfl hmQ (fun x y ↦ ?_) fun x y ↦ ?_⟩
  · rw [ContinuationChainSystem.continuationCocycle_ν, ContinuationCocycle.comp_ν_apply]
    simp only [hμ₀]
    exact cubicalChainSumMap_mark_chain he₀ he₁ he hθ₀ hθ₁ H₀ hp₀ hpb hb hr hpκ hbκ hpκ' hκ hκκ'
      T₀ η₀ x y
  · rw [ContinuationChainSystem.continuationCocycle_ν, ContinuationCocycle.comp_ν_apply]
    simp only [hμ₁]
    exact cubicalChainSumMap_mark_chain he₀ he₁ he hθ₀ hθ₁ H₁ hp₀ hpb hb hr hpκ hbκ hpκ' hκ hκκ'
      T₁ η₁ x y

end Representing

end Composite

end TauCeti
