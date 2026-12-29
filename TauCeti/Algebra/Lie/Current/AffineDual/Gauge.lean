/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AdjointLift.Basic
public import TauCeti.Algebra.Lie.Current.AffineDual.Basic

/-!
# Gauge transformations are the coadjoint action of loops

Let `G` be an affine group over a commutative ring `R` whose cotangent space at the identity is
finite projective, let `𝔤` be its Lie algebra, and let `κ` be an invariant symmetric bilinear form
on `𝔤`. A loop `g ∈ G(R((t)))` acts on the connections `d + A dt` on the trivial `G`-torsor over the
punctured disc by the gauge transformation `A ↦ Ad g A - dlog g`. If `g` preserves `κ`, then it also
acts on the central extension `ĝ = 𝔤((t)) ⊕ R K` of level `κ`, by

`x + a K ↦ Ad g x + (a + Res κ(dlog g, Ad g x)) K`

(`TauCeti.CurrentAlgebra.loopMaurerCartanAction`). The connection `d + A dt` is a functional `λ_A`
of level one on `ĝ` (`TauCeti.CurrentAlgebra.affineFunctional`), and the gauge action is the action
on these functionals which is dual to the action on `ĝ`:

`λ_(g · A)(g · v) = λ_A(v)`

(`TauCeti.CurrentAlgebra.affineFunctional_lift_loopMaurerCartanAction`). If `κ` is injective
as a map from `𝔤` to its dual, then this characterizes gauge transformations
(`TauCeti.CurrentAlgebra.pointGauge_eq_iff_forall_affineFunctional`), and the gauge stabilizer of a
connection is the stabilizer of its functional
(`TauCeti.CurrentAlgebra.mem_pointGaugeStabilizer_iff_forall_affineFunctional`).

The loops here preserve the form `-κ` of the cocycle of `ĝ`, which is the same as preserving `κ`
(`Derivation.adjointFormStabilizer_neg`). The first statement is proved for every Maurer–Cartan
action of a group on the formal currents (`TauCeti.CurrentAlgebra.affineFunctional_lift`).

## Main results

* `TauCeti.CurrentAlgebra.affineFunctional_lift`: a Maurer–Cartan action on functionals.
* `TauCeti.CurrentAlgebra.affineFunctional_lift_loopMaurerCartanAction`: the action of loops
  preserving `κ` on the functionals of connections.
* `TauCeti.CurrentAlgebra.pointGauge_eq_iff_forall_affineFunctional`: if `κ` is injective as a map
  to the dual, a loop preserving `κ` carries one connection to another by a gauge transformation
  exactly when it carries the functional of the first to that of the second.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §8.3.2.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.3.
-/

public section

noncomputable section

open WithConv
open scoped TensorProduct LaurentSeries

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

/-! ### Maurer–Cartan actions -/

section Action

variable {k L Γ : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] [Group Γ]
  [TopologicalSpace k] [ContinuousAdd k] [ContinuousConstSMul k k] {κ : LinearMap.BilinForm k L}
  (hκ : κ.lieInvariant L) (hκs : κ.IsSymm)

/-- **Maurer–Cartan actions on functionals.** Let a group `Γ` act on the formal currents by Lie
automorphisms `φ g` with crossed homomorphism `θ`. The value of the functional of
`(φ g A - c θ g, c)` at `g · v` is the value of the functional of `(A, c)` at `v`, for the lifted
action on the central extension of level `κ`. -/
theorem affineFunctional_lift (ρ : MaurerCartanAction Γ (-κ)) (g : Γ) (p : currentAlgebra k L × k)
    (v : LieAlgebra.ofTwoCocycle (twoCocycleOfBilinear k L (-κ) hκ.neg hκs.neg)) :
    affineFunctional hκ hκs (ρ.toMonoidHom g p.1 - p.2 • ρ.logDeriv g, p.2)
        (ρ.lift hκ.neg hκs.neg g v) =
      affineFunctional hκ hκs p v := by
  rw [MaurerCartanAction.lift_apply, affineFunctional_maurerCartanLiftEquiv]

end Action

/-! ### Loops -/

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)
local notation "C" => currentAlgebra R 𝔤
local notation "e" => Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := R⸨X⸩)

-- The local notation `𝔤` does not elaborate in a `variable` binder, so the type is spelled out.
variable {κ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  (hκ : κ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H))) (hκs : κ.IsSymm)
  [TopologicalSpace R] [ContinuousAdd R] [ContinuousConstSMul R R]

/-- **The gauge action of loops is their coadjoint action.** For a loop `g` preserving `κ`, the
value of the functional of `(Ad g A - c dlog g, c)` at `g · v` is the value of the functional of
`(A, c)` at `v`. For `c = 1` the current `Ad g A - dlog g` is the gauge transform of the connection
`d + A dt`
(`TauCeti.CurrentAlgebra.tangentScalarExtensionEquiv_loopAdjoint_sub_loopLogDeriv`). -/
theorem affineFunctional_lift_loopMaurerCartanAction
    (g : Derivation.adjointFormStabilizer R⸨X⸩ (-κ)) (p : C × R)
    (v : LieAlgebra.ofTwoCocycle (twoCocycleOfBilinear R 𝔤 (-κ) hκ.neg hκs.neg)) :
    affineFunctional hκ hκs (loopAdjoint R H g p.1 - p.2 • loopLogDeriv R H g, p.2)
        ((loopMaurerCartanAction R H (-κ)).lift hκ.neg hκs.neg g v) =
      affineFunctional hκ hκs p v := by
  simpa using affineFunctional_lift hκ hκs (loopMaurerCartanAction R H (-κ)) g p v

/-- **Gauge transformations in terms of functionals.** If `κ` is injective as a map from the
Lie algebra to its dual, then a loop `g` preserving `κ` carries the connection `d + A dt` to
`d + A' dt` by a gauge transformation exactly when the functional of `A'` at `g · v` is the
functional of `A` at `v`, for every element `v` of the central extension. -/
theorem pointGauge_eq_iff_forall_affineFunctional
    (hκi : Function.Injective κ) (g : Derivation.adjointFormStabilizer R⸨X⸩ (-κ)) (A A' : C) :
    (relativeLaurentSeriesDerivation R R).pointGauge (g : WithConv (H →ₐ[R] R⸨X⸩)) (e A) = e A' ↔
      ∀ v, affineFunctional hκ hκs (A', 1)
          ((loopMaurerCartanAction R H (-κ)).lift hκ.neg hκs.neg g v) =
        affineFunctional hκ hκs (A, 1) v := by
  rw [← tangentScalarExtensionEquiv_loopAdjoint_sub_loopLogDeriv, EmbeddingLike.apply_eq_iff_eq]
  have key := affineFunctional_lift_loopMaurerCartanAction hκ hκs g (A, 1)
  simp only [one_smul] at key
  refine ⟨fun h v ↦ h ▸ key v, fun h ↦ ?_⟩
  refine congrArg Prod.fst (affineFunctional_injective hκ hκs hκi (a₁ := (_, 1))
    (a₂ := (A', 1)) (ContinuousLinearMap.ext fun w ↦ ?_))
  obtain ⟨v, rfl⟩ : ∃ v, (loopMaurerCartanAction R H (-κ)).lift hκ.neg hκs.neg g v = w :=
    ⟨_, LieEquiv.apply_symm_apply _ w⟩
  rw [key, h]

/-- **The gauge stabilizer of a connection is the stabilizer of its functional**, among the loops
preserving a form `κ` which is injective as a map from the Lie algebra to its dual. -/
theorem mem_pointGaugeStabilizer_iff_forall_affineFunctional
    (hκi : Function.Injective κ) (g : Derivation.adjointFormStabilizer R⸨X⸩ (-κ)) (A : C) :
    (g : WithConv (H →ₐ[R] R⸨X⸩)) ∈
        (relativeLaurentSeriesDerivation R R).pointGaugeStabilizer (e A) ↔
      ∀ v, affineFunctional hκ hκs (A, 1)
          ((loopMaurerCartanAction R H (-κ)).lift hκ.neg hκs.neg g v) =
        affineFunctional hκ hκs (A, 1) v := by
  rw [Derivation.mem_pointGaugeStabilizer_iff,
    pointGauge_eq_iff_forall_affineFunctional hκ hκs hκi]

end TauCeti.CurrentAlgebra
