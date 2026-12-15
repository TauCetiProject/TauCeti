/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Arrow
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
public import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic
public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor
public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector

/-!
# Joint harmonics are edges: the definitions

Let `E` be a CM field, `S`, `T` hermitian spaces with adelic frames of signs `s` on `n` and
`t` on `n'`, and `γ`, `γ'` integer weights and doubled Harish-Chandra parameters `l`, `l'` at
the infinite places. The parameters **correspond** when they satisfy the block rule with gap
`500 (n + n') ^ 3` at every infinite place (`TauCeti.ParamsCorrespond`); the correspondence is
symmetric and is preserved by negating the parameters. At each infinite place a **joint
harmonic** for the dual pair of the two sign vectors is chosen by choice
(`TauCeti.jointHarmonicAt`), and `TauCeti.jointHarmonic` is the product of these polynomials
over the infinite places, each in its own variables.

For Weil data `W`, a theta kernel on the space of data `𝒮(W, η)` **has real part** `Ω` when
its representation acts on real insertions `v ⊗ f` through the operators `Ω` on the Fock space
of the real coordinates (`TauCeti.FramedHermitianSpace.ThetaKernel.HasRealPart`). A Fock vector
`Φ` is a **half-edge** from a kernel `e` on `G_∞(s)` to a kernel `e'` on `G_∞(t)`
(`TauCeti.FramedHermitianSpace.IsHalfEdge`) when `e` is a cusp kernel of order `0`, the zeta
integral `∫ ⟨Φ, Ω (x, 1) Φ⟩ (conj e (x) / e 1) dμs` is nonzero, the theta lift with datum
`Φ ⊗ f` of a form of type `e` is a form of type `e'` as soon as it has a level, and the lift
with any polynomial vector `v ⊗ f` is a right real convolution of the lift with `Φ ⊗ f`. An
**edge** (`TauCeti.FramedHermitianSpace.IsEdge`) is a half-edge in both directions, the second
for the exchanged action and the conjugate kernels.

## Main definitions

* `TauCeti.negIf`: negation conditioned on a boolean.
* `TauCeti.ParamsCorrespond`: corresponding doubled parameters at every infinite place.
* `TauCeti.jointHarmonicAt`, `TauCeti.jointHarmonic`: the chosen joint harmonic at one place,
  and the product over the infinite places.
* `TauCeti.FramedHermitianSpace.ThetaKernel.HasRealPart`: a theta kernel whose real points act
  through an action `Ω` on the Fock space.
* `TauCeti.FramedHermitianSpace.IsHalfEdge`, `TauCeti.FramedHermitianSpace.IsEdge`: half-edges
  and edges from `e` to `e'`.

## Main results

* `TauCeti.ParamsCorrespond.isMatch`: corresponding parameters match at every infinite place.
* `TauCeti.ParamsCorrespond.symm`: the correspondence is symmetric.
* `TauCeti.ParamsCorrespond.neg`: negating the parameters preserves the correspondence, with
  the signs `(-s, t)` and the weights `card n - γ`, `card n' - γ'`.
* `TauCeti.FramedHermitianSpace.IsHalfEdge.lift_isForm_and_eq_realConv`: for a half-edge and a
  polynomial vector `v`, one compactly supported `α` makes the lift with `v` a real convolution
  of the lift with `Φ`, which is a form of type `e'` as soon as it has a level.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Weil/Lift.lean`, declarations `New.negIf`, `New.ParamsCorrespond`,
`New.jointHarmonicAt`, `New.jointHarmonic`, `New.ThetaKernel.HasRealPart`, `New.IsHalfEdge`,
`New.IsEdge` and `New.IsHalfEdge.lift_isForm_and_eq_realConv`. Here the block rule is
`TauCeti.DiscreteSeries.IsBlockRule` with the gap `500 (n + n') ^ 3` made explicit, the joint
harmonics are those of `TauCeti.IsJointHarmonic`, the measures are parameters, and the level of
a lift is its right invariance under a subgroup of the finite adelic unitary group.
-/

public section

noncomputable section

open MeasureTheory NumberField CompactlySupported
open scoped ComplexConjugate

namespace TauCeti

/-! ### Negation conditioned on a boolean -/

/-- `-l` if `d` is true and `l` otherwise: the parameter of the forms of type `l`, or, if `d`
is true, of their conjugates. -/
abbrev negIf {α : Type*} [Neg α] (d : Bool) (l : α) : α := match d with
  | true => -l
  | false => l

/-- `negIf` at `true` is negation. -/
theorem negIf_true {α : Type*} [Neg α] (l : α) : negIf true l = -l :=
  rfl

/-- `negIf` at `false` is the identity. -/
theorem negIf_false {α : Type*} [Neg α] (l : α) : negIf false l = l :=
  rfl

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ}

/-! ### Corresponding parameters and the chosen joint harmonic -/

section ParamsCorrespondDef

variable (γ γ' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ)
  (l' : InfinitePlace E → n' → ℤ)

/-- The doubled parameters `l` for the signs `s` and `l'` for the signs `t` **correspond** for
the weights `γ`, `γ'`: at every infinite place `w` they satisfy the block rule
(`TauCeti.DiscreteSeries.IsBlockRule`) with gap `500 (card n + card n') ^ 3` for the weights
`γ w` and `γ' w`. -/
def ParamsCorrespond (s : n → ℤˣ) (t : n' → ℤˣ) : Prop :=
  ∀ w : InfinitePlace E, DiscreteSeries.IsBlockRule
    (500 * (Fintype.card n + Fintype.card n') ^ 3) s t (γ w) (γ' w) (l w) (l' w)

end ParamsCorrespondDef

section ParamsCorrespondLemmas

variable {γ γ' : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ}
  {l' : InfinitePlace E → n' → ℤ}

omit [NumberField E] [IsCMField E] [DecidableEq n] [DecidableEq n'] in
/-- If the parameters `l` and `l'` correspond for the weights `γ`, `γ'`, then they **match**
(`TauCeti.DiscreteSeries.IsMatching`) at every infinite place. -/
theorem ParamsCorrespond.isMatch (h : ParamsCorrespond γ γ' l l' s t) (w : InfinitePlace E) :
    DiscreteSeries.IsMatching (500 * (Fintype.card n + Fintype.card n') ^ 3) s t
      (γ w) (γ' w) (l w) (l' w) :=
  DiscreteSeries.isBlockRule_iff_isMatching.1 (h w)

omit [NumberField E] [IsCMField E] [DecidableEq n] [DecidableEq n'] in
/-- The correspondence of parameters is symmetric: if `l`, `l'` correspond for the signs
`s`, `t` and the weights `γ`, `γ'`, then `l'`, `l` correspond for `t`, `s` and `γ'`, `γ`. -/
theorem ParamsCorrespond.symm (h : ParamsCorrespond γ γ' l l' s t) :
    ParamsCorrespond γ' γ l' l t s := by
  intro w
  have hw := (h w).symm
  rwa [Nat.add_comm (Fintype.card n) (Fintype.card n')] at hw

omit [NumberField E] [IsCMField E] [DecidableEq n] [DecidableEq n'] in
/-- If the parameters `l`, `l'` correspond for the signs `s`, `t` and the weights `γ`, `γ'`,
then `-l`, `-l'` satisfy the block rule for the signs `-s`, `t` and the weights
`card n - γ w`, `card n' - γ' w` at every infinite place. -/
theorem ParamsCorrespond.neg (h : ParamsCorrespond γ γ' l l' s t) (w : InfinitePlace E) :
    DiscreteSeries.IsBlockRule (500 * (Fintype.card n + Fintype.card n') ^ 3) (-s) t
      (Fintype.card n - γ w) (Fintype.card n' - γ' w) (-(l w)) (-(l' w)) :=
  (h w).neg

end ParamsCorrespondLemmas

section JointHarmonicDef

variable (γ γ' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ)
  (l' : InfinitePlace E → n' → ℤ)

/-- A chosen **joint harmonic** at the infinite place `w` for the signs `t`, `s`, the weights
`γ w`, `γ' w` and the parameters `l' w`, `l w`: a polynomial satisfying
`TauCeti.IsJointHarmonic` for these data if one exists, and an arbitrary polynomial
otherwise. In the convention of `TauCeti.IsJointHarmonic`, whose column action is the
contragredient of the Fock-datum action of the source, the column parameter is `l w`: the
source's column parameter `-l w` for the datum `.std t s (γ w) (-γ' w)` becomes
`-(-l w) = l w` here, and its effective column shift `-γ' w + card n'` becomes
`card n' - (-γ' w + card n') = γ' w`. -/
def jointHarmonicAt (s : n → ℤˣ) (t : n' → ℤˣ) (w : InfinitePlace E) :
    MvPolynomial (n' × n) ℂ :=
  Classical.epsilon fun P ↦ TauCeti.IsJointHarmonic ℂ (fun a ↦ decide (t a = 1))
    (fun c ↦ decide (s c = 1)) (γ w) (γ' w) (l' w) (l w) P

/-- The **joint harmonic** for the parameters `l`, `l'`: the product over the infinite places
`w` of the chosen polynomials `jointHarmonicAt γ γ' l l' w`, each in the variables of `w`. -/
def jointHarmonic (s : n → ℤˣ) (t : n' → ℤˣ) :
    MvPolynomial (InfinitePlace E × n' × n) ℂ :=
  ∏ w : InfinitePlace E, MvPolynomial.rename (fun p : n' × n ↦ (w, p))
    (jointHarmonicAt γ γ' l l' s t w)

omit [NumberField E] [IsCMField E] in
/-- If a joint harmonic for the signs `t`, `s`, the weights `γ w`, `γ' w` and the parameters
`l' w`, `l w` exists at the infinite place `w`, then the chosen polynomial
`jointHarmonicAt γ γ' l l' s t w` is one. The unconditional form, in which the existence
hypothesis is discharged from the correspondence of the parameters, needs the
matching ⇒ existence theorem for `TauCeti.IsJointHarmonic`, which is not on main yet. -/
theorem isJointHarmonic_jointHarmonicAt (w : InfinitePlace E)
    (h : ∃ P : MvPolynomial (n' × n) ℂ, TauCeti.IsJointHarmonic ℂ (fun a ↦ decide (t a = 1))
      (fun c ↦ decide (s c = 1)) (γ w) (γ' w) (l' w) (l w) P) :
    TauCeti.IsJointHarmonic ℂ (fun a ↦ decide (t a = 1)) (fun c ↦ decide (s c = 1))
      (γ w) (γ' w) (l' w) (l w) (jointHarmonicAt γ γ' l l' s t w) :=
  Classical.epsilon_spec h

end JointHarmonicDef

/-! ### Half-edges and edges -/

namespace FramedHermitianSpace

variable {Φ : CMType E} (W : WeilData Φ)
  {m : Type*} [Fintype m] [DecidableEq m] {η : m → ℤˣ}
  {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t}
  [DecidableEq (InfinitePlace E)]

namespace ThetaKernel

variable (Θ : ThetaKernel S T (W.spaceOfData η))
  (Ω : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E t →
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) η) →L[ℂ]
      Fock.FockSpace (Fock.blockSign (InfinitePlace E) η))

/-- A theta kernel `Θ` on the space of data `𝒮(W, η)` **has real part** `Ω`: the real points
of the two groups act on a real insertion `v ⊗ f` through `Ω` on the Fock vector `v`, leaving
the finite part `f` alone, that is
`Θ.ω ((x, 1), (y, 1)) (v ⊗ f) = (Ω (x, y) v) ⊗ f`. -/
def HasRealPart : Prop :=
  ∀ (x : infiniteAdelicUnitaryGroup E s) (y : infiniteAdelicUnitaryGroup E t)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) η)) (f : W.spaceOfData η),
    Θ.ω (adelicUnitaryGroup.ofInfinite E s x, adelicUnitaryGroup.ofInfinite E t y)
        (W.realIntegrated η v f) =
      W.realIntegrated η (Ω (x, y) v) f

end ThetaKernel

variable [MeasurableSpace (adelicUnitaryGroup E s)] [MeasurableSpace (adelicUnitaryGroup E t)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  (ν : Measure (adelicUnitaryGroup E s))
  (μs : Measure (infiniteAdelicUnitaryGroup E s))
  (μt : Measure (infiniteAdelicUnitaryGroup E t))
  (Ω : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E t →
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) η) →L[ℂ]
      Fock.FockSpace (Fock.blockSign (InfinitePlace E) η))
  (e : infiniteAdelicUnitaryGroup E s → ℂ) (e' : infiniteAdelicUnitaryGroup E t → ℂ)
  (Φ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) η))

/-- A **half-edge** from `e` to `e'` for the real action `Ω`, with Fock vector `Φ`: `e` is a
cusp kernel of order `0`, and the zeta integral of `Φ` against `conj e`, normalised by `e 1`,
is not zero. For every theta kernel whose real points act through `Ω`
(`ThetaKernel.HasRealPart`) and every form `y` of type `e`, the lift with the datum `Φ ⊗ f`
is a form of type `e'` as soon as it has a level. For every polynomial Fock vector `v` there
is one continuous compactly supported `α` on `G_∞(t)` such that, for all these kernels and
forms, the lift with `v ⊗ f` is the right real convolution with `α` of the lift with `Φ ⊗ f`. -/
structure IsHalfEdge : Prop where
  /-- `e` is a cusp kernel of order `0`. -/
  isCuspKernel_source : IsCuspKernel μs 0 e
  /-- The zeta integral of `Φ` against `conj e`, normalised by `e 1`, is not zero. -/
  zetaIntegral_ne_zero :
    (∫ x, ReproducingModel.innerSL Φ (Ω (x, 1) Φ) * (star (e x) / e 1) ∂μs) ≠ 0
  /-- The lift with `Φ ⊗ f` of a form `y` of type `e` is a form of type `e'` as soon as it
  has a level. -/
  isForm_lift : ∀ (Θ : ThetaKernel S T (W.spaceOfData η)), Θ.HasRealPart W Ω →
    ∀ (f : W.spaceOfData η) (y : S.BoundedAutomorphicFunction), y ∈ S.formsOfType μs e →
      ∀ K : OpenSubgroup (finiteAdelicUnitaryGroup E n'),
        (∀ k ∈ K, ∀ g, Θ.lift ν (W.realIntegrated η Φ f) (y : adelicUnitaryGroup E s → ℂ)
            (g * adelicUnitaryGroup.ofFinite E t k) =
          Θ.lift ν (W.realIntegrated η Φ f) (y : adelicUnitaryGroup E s → ℂ) g) →
        ∃ z : T.BoundedAutomorphicFunction, z ∈ T.formsOfTypeOfLevel μt e' K ∧
          (z : adelicUnitaryGroup E t → ℂ) =
            Θ.lift ν (W.realIntegrated η Φ f) (y : adelicUnitaryGroup E s → ℂ)
  /-- Every polynomial Fock vector `v` has a continuous compactly supported `α` such that the
  lift with `v ⊗ f` of any form `y` of type `e` is the real convolution with `α` of the lift
  with `Φ ⊗ f`. -/
  exists_lift_eq_realConv : ∀ v ∈ Set.range (Fock.polyVector
      (Fock.blockSign (InfinitePlace E) η)),
    ∃ α : C_c(infiniteAdelicUnitaryGroup E t, ℂ),
      ∀ (Θ : ThetaKernel S T (W.spaceOfData η)), Θ.HasRealPart W Ω →
        ∀ (f : W.spaceOfData η) (y : S.BoundedAutomorphicFunction),
          y ∈ S.formsOfType μs e →
          Θ.lift ν (W.realIntegrated η v f) (y : adelicUnitaryGroup E s → ℂ) =
            adelicUnitaryGroup.infiniteConv μt (α : infiniteAdelicUnitaryGroup E t → ℂ)
              (Θ.lift ν (W.realIntegrated η Φ f) (y : adelicUnitaryGroup E s → ℂ))

variable {W ν μs μt Ω e e' Φ}

omit [MeasurableSpace (adelicUnitaryGroup E t)] in
/-- For a half-edge `Φ` from `e` to `e'` and a polynomial Fock vector `v`, there is one
compactly supported `α` on `G_∞(t)` such that, for every theta kernel `Θ` whose real points
act through `Ω`, every `f` and every form `y` of type `e`, the lift with `Φ ⊗ f` is a form of
type `e'` as soon as it has a level, and the lift with `v ⊗ f` is the real convolution with
`α` of the lift with `Φ ⊗ f`. -/
theorem IsHalfEdge.lift_isForm_and_eq_realConv
    (h : IsHalfEdge (S := S) (T := T) W ν μs μt Ω e e' Φ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) η))
    (hv : v ∈ Set.range (Fock.polyVector (Fock.blockSign (InfinitePlace E) η))) :
    ∃ α : C_c(infiniteAdelicUnitaryGroup E t, ℂ),
      ∀ (Θ : ThetaKernel S T (W.spaceOfData η)), Θ.HasRealPart W Ω →
        ∀ (f : W.spaceOfData η) (y : S.BoundedAutomorphicFunction),
          y ∈ S.formsOfType μs e →
          ∀ K : OpenSubgroup (finiteAdelicUnitaryGroup E n'),
            (∀ k ∈ K, ∀ g, Θ.lift ν (W.realIntegrated η Φ f)
                (y : adelicUnitaryGroup E s → ℂ)
                (g * adelicUnitaryGroup.ofFinite E t k) =
              Θ.lift ν (W.realIntegrated η Φ f) (y : adelicUnitaryGroup E s → ℂ) g) →
            (∃ z : T.BoundedAutomorphicFunction, z ∈ T.formsOfTypeOfLevel μt e' K ∧
              (z : adelicUnitaryGroup E t → ℂ) =
                Θ.lift ν (W.realIntegrated η Φ f) (y : adelicUnitaryGroup E s → ℂ)) ∧
            Θ.lift ν (W.realIntegrated η v f) (y : adelicUnitaryGroup E s → ℂ) =
              adelicUnitaryGroup.infiniteConv μt (α : infiniteAdelicUnitaryGroup E t → ℂ)
                (Θ.lift ν (W.realIntegrated η Φ f) (y : adelicUnitaryGroup E s → ℂ)) := by
  obtain ⟨α, hα⟩ := h.exists_lift_eq_realConv v hv
  exact ⟨α, fun Θ hΘ f y hy K hK ↦ ⟨h.isForm_lift Θ hΘ f y hy K hK, hα Θ hΘ f y hy⟩⟩

variable (ν' : Measure (adelicUnitaryGroup E t))

/-- An **edge** from `e` to `e'` for the real action `Ω`, with Fock vector `Φ`: a half-edge
from `e` to `e'`, and also a half-edge from `conj e'` to `conj e` for the action with the two
groups exchanged. -/
structure IsEdge extends IsHalfEdge (S := S) (T := T) W ν μs μt Ω e e' Φ where
  /-- With the two groups exchanged, `Φ` is a half-edge from `conj e'` to `conj e`. -/
  swapped : IsHalfEdge (S := T) (T := S) W ν' μt μs (fun p ↦ Ω p.swap) (star e')
    (star e) Φ

end FramedHermitianSpace

end TauCeti
