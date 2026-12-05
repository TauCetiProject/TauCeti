/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.NegOnePow
public import TauCeti.Geometry.Manifold.Morse.Bott.Complex

/-!
# Continuation maps of Bott complexes

Let `f` and `f'` be Morse–Bott functions, with critical components `C` of negative-normal ranks
`λ_C` and dimensions `dim C`, and `C'` of ranks `λ'_C'` and dimensions `dim C'`, and let
`TauCeti.BottChainData` record their Bott complexes. A homotopy from `f` to `f'` gives spaces
`𝓝(C, D')` of continuation trajectories from a component `C` of `f` to a component `D'` of `f'`:
solutions of the negative gradient flow of the homotopy, with no translation to divide by. They
have dimension `n_CD' = λ_C - λ'_D' + dim C` (`TauCeti.bottContinuationDim`). The continuation
pushforward `Q_CD'` sends a chain `σ` on `C` to the endpoint pushforward of the trajectory-first
fibre product `𝓝(C, D') ×_C σ`, of dimension `dim σ + λ_C - λ'_D'`. This file proves that these
pushforwards assemble into a chain map between the two Bott complexes.

**The cobordism function.** The signs are those of the Bott complex of the function
`F(x, s) = f_s(x) + h(s)` on `M × [0, 1]`, where `f_s` is the homotopy, constant near the ends, and
`h` has a maximum at `0`, a minimum at `1` and decreases steeply enough in between that `F` has no
critical points there. Its critical components are the `C × {0}`, of rank `λ_C + 1`
(`TauCeti.bottCylinderRank`), and the `D' × {1}`, of rank `λ'_D'`; its Bott trajectories from
`C × {0}` to `D' × {1}` correspond to the continuation trajectories, and no trajectory goes from
`M × {1}` back to `M × {0}`. Orient the negative normal bundle of
`C × {0}` as `ν⁻_C ⊕ ℝ_s`, the direction `∂_s` last. Moving `ℝ_s` past `T C` in the unstable
orientation `det ν⁻ ⊗ det T C` multiplies the pushforwards along the trajectories inside
`M × {0}` by `(-1)^dim C`. The face relation of the Bott data of the cobordism function at
`(C × {0}, D' × {1})` is then the **face relation of the continuation pushforwards**
(`TauCeti.BottChainData.Continuation`):

`∂' Q_CD' = (-1)^(λ_C - λ'_D') Q_CD' ∂ + ∑_E (-1)^s_CED' Q_ED' P_CE`
`  + ∑_E' (-1)^t_CE'D' P'_E'D' Q_CE'`.

The first term is the input-boundary face, the second the faces where a trajectory of `f` breaks
off at the start, through a component `E` of `f`, and the third those where a trajectory of `f'`
breaks off at the end, through a component `E'` of `f'`. The exponents `s_CED'`
(`TauCeti.bottContinuationSourceFaceExponent`) and `t_CE'D'`
(`TauCeti.bottContinuationTargetFaceExponent`) are the broken-face exponents
`TauCeti.bottBrokenFaceExponent` of the cobordism function, the first plus `dim C`
(`TauCeti.bottBrokenFaceExponent_bottCylinderRank_inl_inl_inr`,
`TauCeti.bottBrokenFaceExponent_bottCylinderRank_inl_inr_inr`).

**The chain map.** The signed continuation correspondence is `Ψ_CD' = (-1)^ψ_CD' Q_CD'`, with
`ψ_CD' = λ_C + (λ'_D' + 1) n_CD'` (`TauCeti.bottContinuationExponent`): the sign `(-1)^λ_C` times
the correspondence `(-1)^g` of the cobordism function. Its total is the **continuation map**
`TauCeti.BottChainData.Continuation.map`, whose component in `D'` is `∑_C Ψ_CD'`. It intertwines
the Bott differentials, `D' Ψ = Ψ D` (`TauCeti.BottChainData.Continuation.differential_map`).
Componentwise it is the identity
`(-1)^λ'_D' ∂' Ψ_CD' + ∑_E' F'_E'D' Ψ_CE' = (-1)^λ_C Ψ_CD' ∂ + ∑_E Ψ_ED' F_CE`
(`TauCeti.BottChainData.Continuation.boundary_comp_correspondence_add`), whose signs reduce to
two parity identities (`TauCeti.negOnePow_bottContinuationSourceFaceExponent` and
`TauCeti.negOnePow_bottContinuationTargetFaceExponent`).
Conversely, a family of maps satisfying this component identity is the family of correspondences
of unique continuation pushforwards (`TauCeti.BottChainData.Continuation.ofCorrespondence`), so a
continuation is determined by its correspondences
(`TauCeti.BottChainData.Continuation.ext_correspondence`).
If the pushforwards shift the chain degree by `λ_C - λ'_D'`, the continuation map preserves the
total degree, and it is a morphism of Bott chain complexes
(`TauCeti.BottChainData.Continuation.chainMap`).

Conversely the boundaries and pushforwards of `B` and `B'` together with the continuation
pushforwards are Bott data of the cobordism function on the components of both
(`TauCeti.BottChainData.Continuation.cylinder`), whose face relation at `(C × {0}, D' × {1})` is
that of the continuation pushforwards. Its Bott differential is the mapping cone of `Ψ`: at
`D' × {1}` it is `D'` plus `Ψ` applied to the chains `(-1)^λ_C x_C` on `M × {0}`
(`TauCeti.BottChainData.Continuation.differential_cylinder_apply_inr`), and at `M × {0}` it is
the Bott differential of `B` with its degrees shifted by one
(`TauCeti.BottChainData.Continuation.differential_cylinder_apply_inl`). The chain map identity
is the vanishing of the off-diagonal block of its square.

**The identity continuation.** For the constant homotopy from `f` to itself, the continuation
trajectories from `C` to `C` are the constant ones, so `𝓝(C, C) = C`, oriented by
`(-1)^(λ_C + dim C (λ_C + 1))` relative to `C` in the convention above, and those between distinct
components come in families of translates whose pushforwards vanish. These pushforwards satisfy the
face relation for all Bott data (`TauCeti.BottChainData.Continuation.refl`), and their continuation
map is the identity (`TauCeti.BottChainData.Continuation.map_refl`): the signs are consistent.

## Main definitions

* `TauCeti.bottCylinderRank`: the negative-normal ranks of the cobordism function.
* `TauCeti.bottContinuationDim`, `TauCeti.bottContinuationExponent`: the dimension `n_CD'` of the
  continuation trajectories and the exponent `ψ_CD'` of the sign of the continuation
  correspondence.
* `TauCeti.bottContinuationSourceFaceExponent`, `TauCeti.bottContinuationTargetFaceExponent`: the
  exponents of the broken faces at the start and at the end.
* `TauCeti.BottChainData.Continuation`: continuation pushforwards between two Bott data,
  satisfying the face relation.
* `TauCeti.BottChainData.Continuation.correspondence`, `TauCeti.BottChainData.Continuation.map`:
  the signed continuation correspondences and the continuation map.
* `TauCeti.BottChainData.Continuation.ofCorrespondence`: the continuation with given
  correspondences.
* `TauCeti.BottChainData.Continuation.chainMap`: the morphism of Bott chain complexes.
* `TauCeti.BottChainData.Continuation.refl`: the identity continuation.
* `TauCeti.BottChainData.Continuation.cylinder`: the Bott data of the cobordism function.

## Main results

* `TauCeti.negOnePow_bottContinuationSourceFaceExponent`,
  `TauCeti.negOnePow_bottContinuationTargetFaceExponent`: the parity identities.
* `TauCeti.BottChainData.Continuation.differential_map`: the continuation map is a chain map.
* `TauCeti.BottChainData.Continuation.map_refl`, `TauCeti.BottChainData.Continuation.chainMap_refl`:
  the identity continuation induces the identity.
* `TauCeti.BottChainData.Continuation.differential_cylinder_apply_inl`,
  `TauCeti.BottChainData.Continuation.differential_cylinder_apply_inr`: the Bott differential of
  the cobordism function is the mapping cone of the continuation map.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (continuation maps of Morse complexes) and §6.2 (the
  Morse–Bott complex of geometric chains).
-/

public section

open CategoryTheory

namespace TauCeti

/-! ### Dimensions and signs -/

section Signs

variable {ι ι' : Type*} (rank : ι → ℕ) (rank' : ι' → ℕ) (dim : ι → ℕ) (dim' : ι' → ℕ)

/-- **The negative-normal ranks of the cobordism function**: a component `C × {0}` at the start
has rank `λ_C + 1`, since the direction of the cobordism is unstable there, and a component
`D' × {1}` at the end has rank `λ'_D'`. -/
def bottCylinderRank : ι ⊕ ι' → ℕ := Sum.elim (fun C ↦ rank C + 1) rank'

@[simp]
theorem bottCylinderRank_inl (C : ι) : bottCylinderRank rank rank' (.inl C) = rank C + 1 :=
  (rfl)

@[simp]
theorem bottCylinderRank_inr (D : ι') : bottCylinderRank rank rank' (.inr D) = rank' D :=
  (rfl)

/-- **The dimension of the space of continuation trajectories** from the component `C` of `f` to
the component `D` of `f'`, `n_CD = λ_C - λ'_D + dim C`. -/
def bottContinuationDim (C : ι) (D : ι') : ℤ := rank C - rank' D + dim C

theorem bottContinuationDim_def (C : ι) (D : ι') :
    bottContinuationDim rank rank' dim C D = rank C - rank' D + dim C :=
  (rfl)

/-- **The exponent of the sign of the continuation correspondence** from `C` to `D`,
`ψ_CD = λ_C + (λ'_D + 1) n_CD`: the signed continuation correspondence is `(-1)^ψ_CD` times the
endpoint pushforward of the trajectory-first fibre product. -/
def bottContinuationExponent (C : ι) (D : ι') : ℤ :=
  rank C + (rank' D + 1) * bottContinuationDim rank rank' dim C D

theorem bottContinuationExponent_def (C : ι) (D : ι') :
    bottContinuationExponent rank rank' dim C D =
      rank C + (rank' D + 1) * bottContinuationDim rank rank' dim C D :=
  (rfl)

/-- **The exponent of the sign of the broken face at the start** through the component `E` of
`f`, of the continuation trajectories from `C` to `D`:
`dim C + a + e (λ_E + 1) + a b + e (a + b) + e`, with `a = m_CE`, `b = n_ED` and `e = dim E`. It
is the broken-face exponent of the cobordism function, in which `E × {0}` has rank `λ_E + 1`, plus
the sign `dim C` of the pushforward along the trajectories of `f` inside `M × {0}`. -/
def bottContinuationSourceFaceExponent (C E : ι) (D : ι') : ℤ :=
  dim C + bottTrajectoryDim rank dim C E + dim E * (rank E + 1) +
    bottTrajectoryDim rank dim C E * bottContinuationDim rank rank' dim E D +
    dim E * (bottTrajectoryDim rank dim C E + bottContinuationDim rank rank' dim E D) + dim E

theorem bottContinuationSourceFaceExponent_def (C E : ι) (D : ι') :
    bottContinuationSourceFaceExponent rank rank' dim C E D =
      dim C + bottTrajectoryDim rank dim C E + dim E * (rank E + 1) +
        bottTrajectoryDim rank dim C E * bottContinuationDim rank rank' dim E D +
        dim E * (bottTrajectoryDim rank dim C E + bottContinuationDim rank rank' dim E D) +
        dim E :=
  (rfl)

/-- **The exponent of the sign of the broken face at the end** through the component `E` of `f'`,
of the continuation trajectories from `C` to `D`:
`a + e λ'_E + a b + e (a + b) + e`, with `a = n_CE`, `b = m'_ED` and `e = dim E`. It is the
broken-face exponent of the cobordism function. -/
def bottContinuationTargetFaceExponent (C : ι) (E D : ι') : ℤ :=
  bottContinuationDim rank rank' dim C E + dim' E * rank' E +
    bottContinuationDim rank rank' dim C E * bottTrajectoryDim rank' dim' E D +
    dim' E * (bottContinuationDim rank rank' dim C E + bottTrajectoryDim rank' dim' E D) + dim' E

theorem bottContinuationTargetFaceExponent_def (C : ι) (E D : ι') :
    bottContinuationTargetFaceExponent rank rank' dim dim' C E D =
      bottContinuationDim rank rank' dim C E + dim' E * rank' E +
        bottContinuationDim rank rank' dim C E * bottTrajectoryDim rank' dim' E D +
        dim' E * (bottContinuationDim rank rank' dim C E + bottTrajectoryDim rank' dim' E D) +
        dim' E :=
  (rfl)

/-- The Bott trajectories of the cobordism function from `C × {0}` to `D × {1}` are the
continuation trajectories: `m = n_CD`. -/
@[simp]
theorem bottTrajectoryDim_bottCylinderRank_inl_inr (C : ι) (D : ι') :
    bottTrajectoryDim (bottCylinderRank rank rank') (Sum.elim dim dim') (.inl C) (.inr D) =
      bottContinuationDim rank rank' dim C D := by
  simp only [bottTrajectoryDim_def, bottContinuationDim, bottCylinderRank_inl, bottCylinderRank_inr,
    Sum.elim_inl]
  push_cast
  ring

/-- The broken face at the start of the continuation trajectories is a broken face of the
cobordism function, through a component `E × {0}`, up to the sign `(-1)^dim C` of the
pushforward along the trajectories of `f`. -/
theorem bottBrokenFaceExponent_bottCylinderRank_inl_inl_inr (C E : ι) (D : ι') :
    bottBrokenFaceExponent (bottCylinderRank rank rank') (Sum.elim dim dim') (.inl C) (.inl E)
        (.inr D) + dim C =
      bottContinuationSourceFaceExponent rank rank' dim C E D := by
  simp only [bottBrokenFaceExponent_def, bottContinuationSourceFaceExponent, bottTrajectoryDim_def,
    bottContinuationDim, bottCylinderRank_inl, bottCylinderRank_inr, Sum.elim_inl]
  push_cast
  ring

/-- The broken face at the end of the continuation trajectories is a broken face of the
cobordism function, through a component `E × {1}`. -/
@[simp]
theorem bottBrokenFaceExponent_bottCylinderRank_inl_inr_inr (C : ι) (E D : ι') :
    bottBrokenFaceExponent (bottCylinderRank rank rank') (Sum.elim dim dim') (.inl C) (.inr E)
        (.inr D) =
      bottContinuationTargetFaceExponent rank rank' dim dim' C E D := by
  simp only [bottBrokenFaceExponent_def, bottContinuationTargetFaceExponent, bottTrajectoryDim_def,
    bottContinuationDim, bottCylinderRank_inl, bottCylinderRank_inr, Sum.elim_inl, Sum.elim_inr]
  push_cast
  ring

/-- The trajectories of the cobordism function inside `M × {0}` shift the chain degree as those
of `f`. -/
@[simp]
theorem bottDegreeShift_bottCylinderRank_inl_inl (C E : ι) :
    bottDegreeShift (bottCylinderRank rank rank') (.inl C) (.inl E) = bottDegreeShift rank C E := by
  simp only [bottDegreeShift_def, bottCylinderRank_inl]
  push_cast
  ring

/-- The continuation trajectories shift the chain degree by `λ_C - λ'_D`. -/
@[simp]
theorem bottDegreeShift_bottCylinderRank_inl_inr (C : ι) (D : ι') :
    bottDegreeShift (bottCylinderRank rank rank') (.inl C) (.inr D) = rank C - rank' D := by
  simp only [bottDegreeShift_def, bottCylinderRank_inl, bottCylinderRank_inr]
  push_cast
  ring

@[simp]
theorem bottDegreeShift_bottCylinderRank_inr_inr (C D : ι') :
    bottDegreeShift (bottCylinderRank rank rank') (.inr C) (.inr D) =
      bottDegreeShift rank' C D := by
  simp only [bottDegreeShift_def, bottCylinderRank_inr]

/-- A broken face of the cobordism function inside `M × {0}` through `E × {0}` has the
broken-face exponent of `f` plus `dim E`, since the rank of `E × {0}` is `λ_E + 1`. -/
@[simp]
theorem bottBrokenFaceExponent_bottCylinderRank_inl_inl_inl (C E D : ι) :
    bottBrokenFaceExponent (bottCylinderRank rank rank') (Sum.elim dim dim') (.inl C) (.inl E)
        (.inl D) =
      bottBrokenFaceExponent rank dim C E D + dim E := by
  simp only [bottBrokenFaceExponent_def, bottTrajectoryDim_def, bottCylinderRank_inl, Sum.elim_inl]
  push_cast
  ring

@[simp]
theorem bottBrokenFaceExponent_bottCylinderRank_inr_inr_inr (C E D : ι') :
    bottBrokenFaceExponent (bottCylinderRank rank rank') (Sum.elim dim dim') (.inr C) (.inr E)
        (.inr D) =
      bottBrokenFaceExponent rank' dim' C E D := by
  simp only [bottBrokenFaceExponent_def, bottTrajectoryDim_def, bottCylinderRank_inr, Sum.elim_inr]

@[simp]
theorem bottCorrespondenceExponent_bottCylinderRank_inr_inr (E D : ι') :
    bottCorrespondenceExponent (bottCylinderRank rank rank') (Sum.elim dim dim') (.inr E) (.inr D) =
      bottCorrespondenceExponent rank' dim' E D := by
  simp only [bottCorrespondenceExponent_def, bottTrajectoryDim_def, bottCylinderRank_inr,
    Sum.elim_inr]

/-- The correspondence of the cobordism function from `C × {0}` to `D × {1}` is
`(-1)^λ_C` times the continuation correspondence: `ψ_CD = λ_C + g_CD`. -/
theorem bottContinuationExponent_eq_add_bottCorrespondenceExponent (C : ι) (D : ι') :
    bottContinuationExponent rank rank' dim C D =
      rank C + bottCorrespondenceExponent (bottCylinderRank rank rank') (Sum.elim dim dim') (.inl C)
        (.inr D) := by
  rw [bottCorrespondenceExponent_def, bottTrajectoryDim_bottCylinderRank_inl_inr,
    bottContinuationExponent_def, bottCylinderRank_inr]

/-- The correspondence of the cobordism function from `C × {0}` to `E × {0}`, along the
pushforward `(-1)^dim C P_CE`, is `-(-1)^(λ_C + λ_E)` times the correspondence of `f`. -/
theorem negOnePow_bottCorrespondenceExponent_bottCylinderRank_inl_inl (C E : ι) :
    (bottCorrespondenceExponent (bottCylinderRank rank rank') (Sum.elim dim dim') (.inl C)
        (.inl E)).negOnePow * (dim C : ℤ).negOnePow =
      -(((rank C : ℤ) + rank E).negOnePow *
        (bottCorrespondenceExponent rank dim C E).negOnePow) := by
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_succ, Int.negOnePow_eq_iff]
  simp only [bottCorrespondenceExponent_def, bottTrajectoryDim_def, bottCylinderRank_inl,
    Sum.elim_inl]
  push_cast
  exact ⟨dim C - rank E - 1, by ring⟩

/-- **The parity at the start**: with `ψ` the continuation exponents and `g` the correspondence
exponents of `f`,
`(-1)^λ'_D (-1)^ψ_CD (-1)^s_CED = (-1)^ψ_ED (-1)^g_CE`.
It makes the broken faces at the start of the continuation trajectories the composites
`Ψ_ED F_CE`. -/
theorem negOnePow_bottContinuationSourceFaceExponent (C E : ι) (D : ι') :
    (rank' D : ℤ).negOnePow * (bottContinuationExponent rank rank' dim C D).negOnePow *
        (bottContinuationSourceFaceExponent rank rank' dim C E D).negOnePow =
      (bottContinuationExponent rank rank' dim E D).negOnePow *
        (bottCorrespondenceExponent rank dim C E).negOnePow := by
  simp only [← Int.negOnePow_add]
  rw [Int.negOnePow_eq_negOnePow_iff_intCast]
  simp only [bottContinuationExponent, bottContinuationSourceFaceExponent,
    bottCorrespondenceExponent_def, bottTrajectoryDim_def, bottContinuationDim]
  push_cast
  generalize (rank C : ZMod 2) = c, (rank E : ZMod 2) = e, (rank' D : ZMod 2) = d,
    (dim C : ZMod 2) = x, (dim E : ZMod 2) = y
  revert c e d x y
  decide

/-- **The parity at the end**: with `ψ` the continuation exponents and `g'` the correspondence
exponents of `f'`,
`(-1)^λ'_D (-1)^ψ_CD (-1)^t_CED = -(-1)^g'_ED (-1)^ψ_CE`.
It makes the broken faces at the end of the continuation trajectories cancel the composites
`F'_ED Ψ_CE`. -/
theorem negOnePow_bottContinuationTargetFaceExponent (C : ι) (E D : ι') :
    (rank' D : ℤ).negOnePow * (bottContinuationExponent rank rank' dim C D).negOnePow *
        (bottContinuationTargetFaceExponent rank rank' dim dim' C E D).negOnePow =
      -((bottCorrespondenceExponent rank' dim' E D).negOnePow *
        (bottContinuationExponent rank rank' dim C E).negOnePow) := by
  simp only [← Int.negOnePow_add, ← Int.negOnePow_succ]
  rw [Int.negOnePow_eq_negOnePow_iff_intCast]
  simp only [bottContinuationExponent, bottContinuationTargetFaceExponent,
    bottCorrespondenceExponent_def, bottTrajectoryDim_def, bottContinuationDim]
  push_cast
  generalize (rank C : ZMod 2) = c, (rank' E : ZMod 2) = e, (rank' D : ZMod 2) = d,
    (dim C : ZMod 2) = x, (dim' E : ZMod 2) = y
  revert c e d x y
  decide

/-- **The parity of the identity continuation**: if the constant continuation trajectories from
`C` to `C` carry the sign `(-1)^(λ_C + dim C (λ_C + 1))`, the broken face at the start through `D`
and the broken face at the end through `C` of the continuation trajectories from `C` to `D` carry
opposite signs. -/
theorem negOnePow_bottContinuationSourceFaceExponent_self (C D : ι) :
    (bottContinuationSourceFaceExponent rank rank dim C D D +
        (rank D + dim D * (rank D + 1))).negOnePow =
      -(bottContinuationTargetFaceExponent rank rank dim dim C C D +
        (rank C + dim C * (rank C + 1))).negOnePow := by
  rw [← Int.negOnePow_succ]
  rw [Int.negOnePow_eq_negOnePow_iff_intCast]
  simp only [bottContinuationSourceFaceExponent_def, bottContinuationTargetFaceExponent_def,
    bottTrajectoryDim_def, bottContinuationDim]
  push_cast
  generalize (rank C : ZMod 2) = c, (rank D : ZMod 2) = d, (dim C : ZMod 2) = x,
    (dim D : ZMod 2) = y
  revert c d x y
  decide

/-- The constant continuation trajectories from `C` to `C` carry the sign of the continuation
correspondence: `(-1)^ψ_CC (-1)^(λ_C + dim C (λ_C + 1)) = 1`. -/
theorem negOnePow_bottContinuationExponent_self (C : ι) :
    (bottContinuationExponent rank rank dim C C).negOnePow *
        ((rank C : ℤ) + dim C * (rank C + 1)).negOnePow = 1 := by
  rw [← Int.negOnePow_add, Int.negOnePow_eq_one_iff, bottContinuationExponent_def,
    bottContinuationDim_def, sub_self, zero_add]
  exact ⟨rank C + dim C * (rank C + 1), by ring⟩

end Signs

namespace BottChainData

variable {ι ι' : Type*} {R : Type*} [Semiring R] [Fintype ι] [Fintype ι'] {M : ι → Type*}
  {M' : ι' → Type*} [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)] [∀ D, AddCommGroup (M' D)]
  [∀ D, Module R (M' D)]

/-- **Continuation pushforwards between two Bott data** `B` and `B'`. For each component `C` of
`B` and `D` of `B'`, the pushforward `Q_CD` along the continuation trajectories from `C` to `D`
satisfies the face relation of the compactified continuation trajectory spaces: the boundary of
`Q_CD σ` consists of the input-boundary face `(-1)^(λ_C - λ'_D) Q_CD (∂σ)`, the faces
`(-1)^s_CED Q_ED P_CE σ` where a trajectory of `B` breaks off at the start through a component `E`
of `B`, and the faces `(-1)^t_CED P'_ED Q_CE σ` where a trajectory of `B'` breaks off at the end
through a component `E` of `B'`. This is the face relation of the Bott data of the cobordism
function at `(C × {0}, D × {1})`. -/
@[ext]
structure Continuation (B : BottChainData R ι M) (B' : BottChainData R ι' M') where
  /-- The endpoint pushforward along the continuation trajectories from `C` to `D`. -/
  pushforward : ∀ C D, M C →ₗ[R] M' D
  boundary_comp_pushforward : ∀ C D, B'.boundary D ∘ₗ pushforward C D =
    ((B.rank C : ℤ) - B'.rank D).negOnePow • (pushforward C D ∘ₗ B.boundary C) +
      ∑ E, (bottContinuationSourceFaceExponent B.rank B'.rank B.dim C E D).negOnePow •
        (pushforward E D ∘ₗ B.pushforward C E) +
      ∑ E, (bottContinuationTargetFaceExponent B.rank B'.rank B.dim B'.dim C E D).negOnePow •
        (B'.pushforward E D ∘ₗ pushforward C E)

namespace Continuation

variable {B : BottChainData R ι M} {B' : BottChainData R ι' M'} (Q : Continuation B B')

/-- **The signed continuation correspondence** `Ψ_CD = (-1)^ψ_CD Q_CD` from `C` to `D`. -/
def correspondence (C : ι) (D : ι') : M C →ₗ[R] M' D :=
  (bottContinuationExponent B.rank B'.rank B.dim C D).negOnePow • Q.pushforward C D

theorem correspondence_apply (C : ι) (D : ι') (x : M C) :
    Q.correspondence C D x =
      (bottContinuationExponent B.rank B'.rank B.dim C D).negOnePow • Q.pushforward C D x := by
  rw [correspondence, LinearMap.smul_apply]

/-- **The continuation map** from the chains of `B` to those of `B'`: its component in `D` is the
sum of the correspondences `Ψ_CD` applied to the `C`-components. -/
def map : (∀ C, M C) →ₗ[R] (∀ D, M' D) :=
  LinearMap.pi fun D ↦ ∑ C, Q.correspondence C D ∘ₗ LinearMap.proj C

@[simp]
theorem map_apply (x : ∀ C, M C) (D : ι') : Q.map x D = ∑ C, Q.correspondence C D (x C) := by
  simp [map, LinearMap.sum_apply]

variable (B B') in
/-- **The defect of the component identity**: for any family of maps `P_CD` from `C` to `D`, with
signed correspondences `X_CD = (-1)^ψ_CD P_CD`, the failure of the component identity of the
continuation chain map for `X` is `(-1)^λ'_D (-1)^ψ_CD` times the failure of the face relation of
continuation pushforwards for `P`. -/
private theorem componentIdentity_sub_eq (P : ∀ C D, M C →ₗ[R] M' D) (C : ι) (D : ι') :
    ((B'.rank D : ℤ).negOnePow • (B'.boundary D ∘ₗ
          ((bottContinuationExponent B.rank B'.rank B.dim C D).negOnePow • P C D)) +
        ∑ E, B'.correspondence E D ∘ₗ
          ((bottContinuationExponent B.rank B'.rank B.dim C E).negOnePow • P C E)) -
      ((B.rank C : ℤ).negOnePow •
          (((bottContinuationExponent B.rank B'.rank B.dim C D).negOnePow • P C D) ∘ₗ
            B.boundary C) +
        ∑ E, ((bottContinuationExponent B.rank B'.rank B.dim E D).negOnePow • P E D) ∘ₗ
          B.correspondence C E) =
      (B'.rank D : ℤ).negOnePow • (bottContinuationExponent B.rank B'.rank B.dim C D).negOnePow •
        (B'.boundary D ∘ₗ P C D -
          (((B.rank C : ℤ) - B'.rank D).negOnePow • (P C D ∘ₗ B.boundary C) +
            ∑ E, (bottContinuationSourceFaceExponent B.rank B'.rank B.dim C E D).negOnePow •
              (P E D ∘ₗ B.pushforward C E) +
            ∑ E, (bottContinuationTargetFaceExponent B.rank B'.rank B.dim B'.dim C E D).negOnePow •
              (B'.pushforward E D ∘ₗ P C E))) := by
  have hF : ∀ C E, B.correspondence C E =
      (bottCorrespondenceExponent B.rank B.dim C E).negOnePow • B.pushforward C E :=
    fun C E ↦ LinearMap.ext (B.correspondence_apply C E)
  have hF' : ∀ E D, B'.correspondence E D =
      (bottCorrespondenceExponent B'.rank B'.dim E D).negOnePow • B'.pushforward E D :=
    fun E D ↦ LinearMap.ext (B'.correspondence_apply E D)
  simp only [hF, hF', LinearMap.comp_smul, LinearMap.smul_comp, smul_add, smul_sub,
    Finset.smul_sum, smul_smul]
  -- the input-boundary face carries the sign `(-1)^λ_C`
  have hX : (B'.rank D : ℤ).negOnePow *
      ((bottContinuationExponent B.rank B'.rank B.dim C D).negOnePow *
        ((B.rank C : ℤ) - B'.rank D).negOnePow) =
        (B.rank C : ℤ).negOnePow *
          (bottContinuationExponent B.rank B'.rank B.dim C D).negOnePow := by
    rw [mul_left_comm, ← Int.negOnePow_add, add_sub_cancel, mul_comm]
  -- the broken faces at the start are the composites `X_ED F_CE`
  have hY : ∀ E, (B'.rank D : ℤ).negOnePow *
      ((bottContinuationExponent B.rank B'.rank B.dim C D).negOnePow *
        (bottContinuationSourceFaceExponent B.rank B'.rank B.dim C E D).negOnePow) =
      (bottCorrespondenceExponent B.rank B.dim C E).negOnePow *
        (bottContinuationExponent B.rank B'.rank B.dim E D).negOnePow := fun E ↦ by
    rw [← mul_assoc, negOnePow_bottContinuationSourceFaceExponent, mul_comm]
  -- the broken faces at the end cancel the composites `F'_ED X_CE`
  have hZ : ∀ E, (B'.rank D : ℤ).negOnePow *
      ((bottContinuationExponent B.rank B'.rank B.dim C D).negOnePow *
        (bottContinuationTargetFaceExponent B.rank B'.rank B.dim B'.dim C E D).negOnePow) =
      -((bottContinuationExponent B.rank B'.rank B.dim C E).negOnePow *
        (bottCorrespondenceExponent B'.rank B'.dim E D).negOnePow) := fun E ↦ by
    rw [← mul_assoc, negOnePow_bottContinuationTargetFaceExponent, mul_comm]
  simp only [hX, hY, hZ, Units.neg_smul, Finset.sum_neg_distrib]
  abel

/-- **The component identity of the continuation chain map**: for every component `C` of `B` and
`D` of `B'`,
`(-1)^λ'_D ∂' Ψ_CD + ∑_E F'_ED Ψ_CE = (-1)^λ_C Ψ_CD ∂ + ∑_E Ψ_ED F_CE`. -/
theorem boundary_comp_correspondence_add (C : ι) (D : ι') :
    (B'.rank D : ℤ).negOnePow • (B'.boundary D ∘ₗ Q.correspondence C D) +
        ∑ E, B'.correspondence E D ∘ₗ Q.correspondence C E =
      (B.rank C : ℤ).negOnePow • (Q.correspondence C D ∘ₗ B.boundary C) +
        ∑ E, Q.correspondence E D ∘ₗ B.correspondence C E := by
  have h := componentIdentity_sub_eq B B' Q.pushforward C D
  rwa [Q.boundary_comp_pushforward, sub_self, smul_zero, smul_zero, sub_eq_zero] at h

/-- The component identity of the continuation chain map, applied to a chain `x` on `C`. -/
theorem boundary_comp_correspondence_add_apply (C : ι) (D : ι') (x : M C) :
    (B'.rank D : ℤ).negOnePow • B'.boundary D (Q.correspondence C D x) +
        ∑ E, B'.correspondence E D (Q.correspondence C E x) =
      (B.rank C : ℤ).negOnePow • Q.correspondence C D (B.boundary C x) +
        ∑ E, Q.correspondence E D (B.correspondence C E x) := by
  simpa [LinearMap.sum_apply] using
    LinearMap.congr_fun (Q.boundary_comp_correspondence_add C D) x

/-- **The continuation map is a chain map**: it intertwines the Bott differentials of `B` and
`B'`. -/
theorem differential_map (x : ∀ C, M C) : B'.differential (Q.map x) = Q.map (B.differential x) := by
  funext D
  -- sum the component identity over the components `C` carrying the chains `x C`
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ) fun C _ ↦
    Q.boundary_comp_correspondence_add_apply C D (x C)
  simp only [Finset.sum_add_distrib, Units.smul_def] at h
  -- exchange the double sums to the order in which `D' (Ψ x)` and `Ψ (D x)` produce them
  rw [Finset.sum_comm (f := fun C E ↦ B'.correspondence E D (Q.correspondence C E (x C))),
    Finset.sum_comm (f := fun C E ↦ Q.correspondence E D (B.correspondence C E (x C)))] at h
  simpa only [differential_apply, map_apply, Units.smul_def, map_add, map_zsmul, map_sum,
    Finset.smul_sum, Finset.sum_add_distrib] using h

/-- The continuation map is a chain map, as an equality of linear maps. -/
theorem differential_comp_map : B'.differential ∘ₗ Q.map = Q.map ∘ₗ B.differential :=
  LinearMap.ext Q.differential_map

/-! ### Continuations from their correspondences -/

/-- **The continuation with given correspondences**: a family of maps `X_CD` from `C` to `D`
satisfying the component identity of a continuation chain map,
`(-1)^λ'_D ∂' X_CD + ∑_E F'_ED X_CE = (-1)^λ_C X_CD ∂ + ∑_E X_ED F_CE`, is the family of signed
correspondences of the continuation pushforwards `(-1)^ψ_CD X_CD`
(`TauCeti.BottChainData.Continuation.correspondence_ofCorrespondence`). This is the converse of
`TauCeti.BottChainData.Continuation.boundary_comp_correspondence_add`. -/
def ofCorrespondence (X : ∀ C D, M C →ₗ[R] M' D)
    (hX : ∀ C D, (B'.rank D : ℤ).negOnePow • (B'.boundary D ∘ₗ X C D) +
        ∑ E, B'.correspondence E D ∘ₗ X C E =
      (B.rank C : ℤ).negOnePow • (X C D ∘ₗ B.boundary C) + ∑ E, X E D ∘ₗ B.correspondence C E) :
    Continuation B B' where
  pushforward C D := (bottContinuationExponent B.rank B'.rank B.dim C D).negOnePow • X C D
  boundary_comp_pushforward C D := by
    have h := componentIdentity_sub_eq B B'
      (fun C D ↦ (bottContinuationExponent B.rank B'.rank B.dim C D).negOnePow • X C D) C D
    simp only [smul_smul, Int.units_mul_self, one_smul] at h
    rwa [hX C D, sub_self, eq_comm, smul_eq_zero_iff_eq, sub_eq_zero] at h

theorem ofCorrespondence_pushforward (X : ∀ C D, M C →ₗ[R] M' D)
    (hX : ∀ C D, (B'.rank D : ℤ).negOnePow • (B'.boundary D ∘ₗ X C D) +
        ∑ E, B'.correspondence E D ∘ₗ X C E =
      (B.rank C : ℤ).negOnePow • (X C D ∘ₗ B.boundary C) + ∑ E, X E D ∘ₗ B.correspondence C E)
    (C : ι) (D : ι') :
    (ofCorrespondence X hX).pushforward C D =
      (bottContinuationExponent B.rank B'.rank B.dim C D).negOnePow • X C D :=
  (rfl)

/-- The signed correspondences of `TauCeti.BottChainData.Continuation.ofCorrespondence X hX` are
the maps `X`. -/
@[simp]
theorem correspondence_ofCorrespondence (X : ∀ C D, M C →ₗ[R] M' D)
    (hX : ∀ C D, (B'.rank D : ℤ).negOnePow • (B'.boundary D ∘ₗ X C D) +
        ∑ E, B'.correspondence E D ∘ₗ X C E =
      (B.rank C : ℤ).negOnePow • (X C D ∘ₗ B.boundary C) + ∑ E, X E D ∘ₗ B.correspondence C E)
    (C : ι) (D : ι') :
    (ofCorrespondence X hX).correspondence C D = X C D := by
  rw [correspondence, ofCorrespondence_pushforward, smul_smul, Int.units_mul_self, one_smul]

/-- **Continuations are determined by their correspondences.** -/
theorem ext_correspondence {Q₁ Q₂ : Continuation B B'}
    (h : ∀ C D, Q₁.correspondence C D = Q₂.correspondence C D) : Q₁ = Q₂ := by
  ext1
  funext C D
  have h' := congrArg ((bottContinuationExponent B.rank B'.rank B.dim C D).negOnePow • ·) (h C D)
  simpa only [correspondence, smul_smul, Int.units_mul_self, one_smul] using h'

/-- Every continuation is the continuation with its own correspondences. -/
@[simp]
theorem ofCorrespondence_correspondence :
    ofCorrespondence Q.correspondence Q.boundary_comp_correspondence_add = Q :=
  ext_correspondence fun C D ↦ correspondence_ofCorrespondence _ _ C D

/-! ### The identity continuation -/

section Refl

variable [DecidableEq ι] (B : BottChainData R ι M)

/-- The face relation of the identity continuation, whose pushforward from `C` to `D` is
`(-1)^(λ_C + dim C (λ_C + 1))` times the identity of `M C` when `C = D`, and `0` otherwise. -/
private theorem boundary_comp_reflPushforward (C D : ι) :
    B.boundary D ∘ₗ (((B.rank C : ℤ) + B.dim C * (B.rank C + 1)).negOnePow •
        (LinearMap.proj D ∘ₗ LinearMap.single R M C)) =
      ((B.rank C : ℤ) - B.rank D).negOnePow •
          ((((B.rank C : ℤ) + B.dim C * (B.rank C + 1)).negOnePow •
            (LinearMap.proj D ∘ₗ LinearMap.single R M C)) ∘ₗ B.boundary C) +
        ∑ E, (bottContinuationSourceFaceExponent B.rank B.rank B.dim C E D).negOnePow •
          ((((B.rank E : ℤ) + B.dim E * (B.rank E + 1)).negOnePow •
            (LinearMap.proj D ∘ₗ LinearMap.single R M E)) ∘ₗ B.pushforward C E) +
        ∑ E, (bottContinuationTargetFaceExponent B.rank B.rank B.dim B.dim C E D).negOnePow •
          (B.pushforward E D ∘ₗ (((B.rank C : ℤ) + B.dim C * (B.rank C + 1)).negOnePow •
            (LinearMap.proj E ∘ₗ LinearMap.single R M C))) := by
  ext x : 1
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.coe_proj, LinearMap.coe_single, Function.eval,
    LinearMap.map_smul_of_tower]
  -- only `E = D` contributes at the start and only `E = C` at the end
  rw [Finset.sum_eq_single D (fun E _ hE ↦ by rw [Pi.single_eq_of_ne' hE, smul_zero, smul_zero])
      (by simp), Finset.sum_eq_single C (fun E _ hE ↦ by
        rw [Pi.single_eq_of_ne hE, map_zero, smul_zero, smul_zero]) (by simp),
    Pi.single_eq_same, Pi.single_eq_same]
  -- and these two broken faces cancel
  have hcancel : (bottContinuationSourceFaceExponent B.rank B.rank B.dim C D D).negOnePow •
        ((B.rank D : ℤ) + B.dim D * (B.rank D + 1)).negOnePow • B.pushforward C D x +
      (bottContinuationTargetFaceExponent B.rank B.rank B.dim B.dim C C D).negOnePow •
        ((B.rank C : ℤ) + B.dim C * (B.rank C + 1)).negOnePow • B.pushforward C D x = 0 := by
    rw [smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add,
      negOnePow_bottContinuationSourceFaceExponent_self, Units.neg_smul, neg_add_cancel]
  rw [add_assoc, hcancel, add_zero]
  by_cases h : C = D
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same, sub_self, Int.negOnePow_zero, one_smul]
  · rw [Pi.single_eq_of_ne' h, Pi.single_eq_of_ne' h, map_zero, smul_zero, smul_zero]

/-- **The identity continuation** of Bott data `B`, the continuation pushforwards of the constant
homotopy: the constant continuation trajectories from `C` to `C` form a copy of `C` with the sign
`(-1)^(λ_C + dim C (λ_C + 1))`, and the pushforwards between distinct components vanish. -/
def refl : Continuation B B where
  pushforward C D := ((B.rank C : ℤ) + B.dim C * (B.rank C + 1)).negOnePow •
    (LinearMap.proj D ∘ₗ LinearMap.single R M C)
  boundary_comp_pushforward := boundary_comp_reflPushforward B

@[simp]
theorem refl_pushforward_apply (C D : ι) (x : M C) :
    (refl B).pushforward C D x =
      ((B.rank C : ℤ) + B.dim C * (B.rank C + 1)).negOnePow • Pi.single C x D :=
  (rfl)

/-- The constant continuation trajectories from `C` to `C` form a copy of `C` with the sign
`(-1)^(λ_C + dim C (λ_C + 1))`. -/
theorem refl_pushforward_self (C : ι) :
    (refl B).pushforward C C =
      ((B.rank C : ℤ) + B.dim C * (B.rank C + 1)).negOnePow • LinearMap.id :=
  LinearMap.ext fun x ↦ by simp

/-- The pushforwards of the identity continuation between distinct components vanish. -/
theorem refl_pushforward_of_ne {C D : ι} (h : C ≠ D) : (refl B).pushforward C D = 0 :=
  LinearMap.ext fun x ↦ by simp [Pi.single_eq_of_ne' h]

/-- **The correspondences of the identity continuation** are the identity of `M C` from `C` to
`C` and vanish between distinct components. -/
@[simp]
theorem correspondence_refl (C D : ι) :
    (refl B).correspondence C D = LinearMap.proj D ∘ₗ LinearMap.single R M C := by
  ext x : 1
  rw [correspondence_apply, refl_pushforward_apply, smul_smul]
  by_cases h : C = D
  · subst h
    rw [negOnePow_bottContinuationExponent_self, one_smul]
    simp
  · simp [Pi.single_eq_of_ne' h]

/-- **The identity continuation induces the identity**: its continuation map is the identity of
the chains of `B`. -/
@[simp]
theorem map_refl : (refl B).map = LinearMap.id := by
  refine LinearMap.ext fun x ↦ funext fun D ↦ ?_
  rw [map_apply, Finset.sum_eq_single D (fun C _ hC ↦ by simp [Pi.single_eq_of_ne' hC]) (by simp)]
  simp

end Refl

end Continuation

end BottChainData

/-! ### The Bott data of the cobordism function -/

namespace BottChainData.Continuation

variable {ι ι' : Type*} {R : Type*} [Semiring R] [Fintype ι] [Fintype ι'] {N : ι ⊕ ι' → Type*}
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] {B : BottChainData R ι fun C ↦ N (.inl C)}
  {B' : BottChainData R ι' fun D ↦ N (.inr D)} (Q : Continuation B B')

variable (B B') in
/-- The boundaries of the chains of the cobordism function: those of `B` on `M × {0}` and those
of `B'` on `M × {1}`. -/
private def cylinderBoundary : ∀ i, N i →ₗ[R] N i
  | .inl C => B.boundary C
  | .inr D => B'.boundary D

/-- The pushforwards of the cobordism function: `(-1)^dim C P_CE` inside `M × {0}`, the
continuation pushforwards `Q_CD` from `M × {0}` to `M × {1}`, `P'_ED` inside `M × {1}`, and none
from `M × {1}` back to `M × {0}`. -/
private def cylinderPushforward : ∀ i j, N i →ₗ[R] N j
  | .inl C, .inl E => (B.dim C : ℤ).negOnePow • B.pushforward C E
  | .inl C, .inr D => Q.pushforward C D
  | .inr _, .inl _ => 0
  | .inr E, .inr D => B'.pushforward E D

/-- The face relation of the cobordism function. -/
private theorem cylinderBoundary_comp_cylinderPushforward (i j : ι ⊕ ι') :
    cylinderBoundary B B' j ∘ₗ Q.cylinderPushforward i j =
      (bottDegreeShift (bottCylinderRank B.rank B'.rank) i j).negOnePow •
          (Q.cylinderPushforward i j ∘ₗ cylinderBoundary B B' i) +
        ∑ k, (bottBrokenFaceExponent (bottCylinderRank B.rank B'.rank) (Sum.elim B.dim B'.dim) i k
          j).negOnePow • (Q.cylinderPushforward k j ∘ₗ Q.cylinderPushforward i k) := by
  rcases i with C | C <;> rcases j with D | D <;>
    simp only [Fintype.sum_sum_type, cylinderBoundary, cylinderPushforward, LinearMap.comp_zero,
      LinearMap.zero_comp, smul_zero, Finset.sum_const_zero, add_zero, zero_add]
  · -- inside `M × {0}`: the face relation of `B`, times `(-1)^dim C`
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, B.boundary_comp_pushforward, smul_add,
      Finset.smul_sum, smul_smul, bottDegreeShift_bottCylinderRank_inl_inl,
      bottBrokenFaceExponent_bottCylinderRank_inl_inl_inl, mul_comm (B.dim C : ℤ).negOnePow]
    refine congrArg _ (Finset.sum_congr rfl fun E _ ↦ congrArg (· • _) ?_)
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨-(B.dim E : ℤ), by ring⟩
  · -- from `M × {0}` to `M × {1}`: the face relation of the continuation pushforwards
    simp only [Q.boundary_comp_pushforward, bottDegreeShift_bottCylinderRank_inl_inr,
      LinearMap.comp_smul, smul_smul, ← Int.negOnePow_add,
      bottBrokenFaceExponent_bottCylinderRank_inl_inl_inr,
      bottBrokenFaceExponent_bottCylinderRank_inl_inr_inr]
    rw [add_assoc]
  · -- inside `M × {1}`: the face relation of `B'`
    simpa only [bottDegreeShift_bottCylinderRank_inr_inr,
      bottBrokenFaceExponent_bottCylinderRank_inr_inr_inr] using B'.boundary_comp_pushforward C D

/-- **The Bott data of the cobordism function** on `M × [0, 1]` built from continuation
pushforwards between `B` and `B'`: its components are those of `B`, at rank `λ_C + 1`, and those of
`B'`. Its face relation between a component of `B` and one of `B'` is the face relation of the
continuation pushforwards. -/
def cylinder : BottChainData R (ι ⊕ ι') N where
  rank := bottCylinderRank B.rank B'.rank
  dim := Sum.elim B.dim B'.dim
  boundary := cylinderBoundary B B'
  boundary_comp_boundary
    | .inl C => B.boundary_comp_boundary C
    | .inr D => B'.boundary_comp_boundary D
  pushforward := Q.cylinderPushforward
  boundary_comp_pushforward := Q.cylinderBoundary_comp_cylinderPushforward

@[simp]
theorem cylinder_rank : Q.cylinder.rank = bottCylinderRank B.rank B'.rank :=
  (rfl)

@[simp]
theorem cylinder_dim : Q.cylinder.dim = Sum.elim B.dim B'.dim :=
  (rfl)

@[simp]
theorem cylinder_boundary_inl (C : ι) : Q.cylinder.boundary (.inl C) = B.boundary C :=
  (rfl)

@[simp]
theorem cylinder_boundary_inr (D : ι') : Q.cylinder.boundary (.inr D) = B'.boundary D :=
  (rfl)

@[simp]
theorem cylinder_pushforward_inl_inl (C E : ι) :
    Q.cylinder.pushforward (.inl C) (.inl E) = (B.dim C : ℤ).negOnePow • B.pushforward C E :=
  (rfl)

@[simp]
theorem cylinder_pushforward_inl_inr (C : ι) (D : ι') :
    Q.cylinder.pushforward (.inl C) (.inr D) = Q.pushforward C D :=
  (rfl)

@[simp]
theorem cylinder_pushforward_inr_inl (D : ι') (C : ι) :
    Q.cylinder.pushforward (.inr D) (.inl C) = 0 :=
  (rfl)

@[simp]
theorem cylinder_pushforward_inr_inr (E D : ι') :
    Q.cylinder.pushforward (.inr E) (.inr D) = B'.pushforward E D :=
  (rfl)

/-- **The continuation correspondences are the off-diagonal block of the cobordism function**:
its correspondence from `C × {0}` to `D × {1}` is `(-1)^λ_C Ψ_CD`. -/
@[simp]
theorem correspondence_cylinder_inl_inr (C : ι) (D : ι') :
    Q.cylinder.correspondence (.inl C) (.inr D) =
      (B.rank C : ℤ).negOnePow • Q.correspondence C D := by
  ext x
  simp [BottChainData.correspondence_apply, correspondence_apply, smul_smul,
    bottContinuationExponent_eq_add_bottCorrespondenceExponent (dim' := B'.dim), Int.negOnePow_add,
    ← mul_assoc]

/-- Inside `M × {0}`, the correspondences of the cobordism function are `-(-1)^(λ_C + λ_E)` times
those of `B`: the Bott complex of `B` with its degrees shifted by one. -/
@[simp]
theorem correspondence_cylinder_inl_inl (C E : ι) :
    Q.cylinder.correspondence (.inl C) (.inl E) =
      -(((B.rank C : ℤ) + B.rank E).negOnePow • B.correspondence C E) := by
  ext x
  simp [BottChainData.correspondence_apply, smul_smul,
    negOnePow_bottCorrespondenceExponent_bottCylinderRank_inl_inl]

/-- Inside `M × {1}`, the correspondences of the cobordism function are those of `B'`. -/
@[simp]
theorem correspondence_cylinder_inr_inr (E D : ι') :
    Q.cylinder.correspondence (.inr E) (.inr D) = B'.correspondence E D := by
  ext x
  rw [BottChainData.correspondence_apply, BottChainData.correspondence_apply, cylinder_rank,
    cylinder_dim, bottCorrespondenceExponent_bottCylinderRank_inr_inr, cylinder_pushforward_inr_inr]

@[simp]
theorem correspondence_cylinder_inr_inl (D : ι') (C : ι) :
    Q.cylinder.correspondence (.inr D) (.inl C) = 0 := by
  ext x
  rw [BottChainData.correspondence_apply, cylinder_pushforward_inr_inl, LinearMap.zero_apply,
    smul_zero]

/-- **The Bott differential of the cobordism function on `M × {1}`**: the component of
`D x` at `D × {1}` is the Bott differential of `B'` applied to the chains on `M × {1}` plus the
continuation map applied to the chains `(-1)^λ_C x_C` on `M × {0}`. -/
theorem differential_cylinder_apply_inr (x : ∀ i, N i) (D : ι') :
    Q.cylinder.differential x (.inr D) =
      B'.differential (fun E ↦ x (.inr E)) D +
        Q.map (fun C ↦ (B.rank C : ℤ).negOnePow • x (.inl C)) D := by
  simp only [differential_apply, Fintype.sum_sum_type, cylinder_rank, bottCylinderRank_inr,
    cylinder_boundary_inr, correspondence_cylinder_inl_inr, correspondence_cylinder_inr_inr,
    map_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower]
  abel

/-- **The Bott differential of the cobordism function on `M × {0}`**: up to the signs
`(-1)^λ_C`, it is the negative of the Bott differential of `B`, which is the Bott complex of `B`
with its degrees shifted by one. -/
theorem differential_cylinder_apply_inl (x : ∀ i, N i) (D : ι) :
    Q.cylinder.differential x (.inl D) =
      -((B.rank D : ℤ).negOnePow •
        B.differential (fun C ↦ (B.rank C : ℤ).negOnePow • x (.inl C)) D) := by
  simp only [differential_apply, Fintype.sum_sum_type, cylinder_rank, bottCylinderRank_inl,
    cylinder_boundary_inl, correspondence_cylinder_inl_inl, correspondence_cylinder_inr_inl,
    LinearMap.zero_apply, Finset.sum_const_zero, add_zero, LinearMap.neg_apply,
    LinearMap.smul_apply, LinearMap.map_smul_of_tower, smul_add, Finset.smul_sum, smul_smul,
    neg_add,
    Finset.sum_neg_distrib, ← Int.negOnePow_add]
  -- The boundary of `D × {0}` carries the sign `(-1)^(λ_D + 1)`, and the shifted differential
  -- of `B` carries `-(-1)^λ_D (-1)^λ_D (-1)^λ_D`: these agree, as `λ_D + 1` and
  -- `λ_D + λ_D + λ_D + 1` have the same parity.
  have hsign : ((B.rank D + 1 : ℕ) : ℤ).negOnePow =
      -((B.rank D : ℤ) + (B.rank D + B.rank D)).negOnePow := by
    rw [← Int.negOnePow_succ, Int.negOnePow_eq_negOnePow_iff_intCast]
    push_cast
    generalize (B.rank D : ZMod 2) = r
    revert r
    decide
  rw [hsign, Units.neg_smul]
  simp_rw [add_comm (B.rank D : ℤ)]

end BottChainData.Continuation

/-! ### The morphism of Bott chain complexes -/

namespace BottChainData.Continuation

universe u v

variable {ι ι' : Type u} {R : Type*} [Ring R] [Fintype ι] [Fintype ι'] {M : ι → Type v}
  {M' : ι' → Type v} [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)] [∀ D, AddCommGroup (M' D)]
  [∀ D, Module R (M' D)] {B : BottChainData R ι M} {B' : BottChainData R ι' M'}
  (Q : Continuation B B') {S : ∀ C, ℤ → Submodule R (M C)} {S' : ∀ D, ℤ → Submodule R (M' D)}

/-- **The continuation map preserves the total degree** when each pushforward `Q_CD` shifts the
chain degree by `λ_C - λ'_D`, the dimension of the continuation trajectories less that of their
source component. -/
theorem map_mem_totalDegree
    (hpushforward : ∀ C D j, ∀ x ∈ S C j, Q.pushforward C D x ∈ S' D (j + (B.rank C - B'.rank D)))
    {k : ℤ} {x : ∀ C, M C} (hx : x ∈ B.totalDegree S k) : Q.map x ∈ B'.totalDegree S' k := by
  rw [mem_totalDegree_iff] at hx ⊢
  intro D
  rw [map_apply]
  refine sum_mem fun C _ ↦ ?_
  rw [correspondence_apply, Units.smul_def]
  refine zsmul_mem ?_ _
  convert hpushforward C D _ _ (hx C) using 2
  ring

variable (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
  (hboundary' : ∀ C j, ∀ x ∈ S' C j, B'.boundary C x ∈ S' C (j - 1))
  (hpushforward' : ∀ C D j, ∀ x ∈ S' C j,
    B'.pushforward C D x ∈ S' D (j + bottDegreeShift B'.rank C D))
  (hQ : ∀ C D j, ∀ x ∈ S C j, Q.pushforward C D x ∈ S' D (j + (B.rank C - B'.rank D)))

/-- **The continuation chain map**: the continuation map, restricted to the total-degree pieces,
is a morphism from the Bott chain complex of `B` to that of `B'`. -/
noncomputable def chainMap :
    B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward' where
  f k := ModuleCat.ofHom (Q.map.restrict fun _ hx ↦ Q.map_mem_totalDegree hQ hx)
  comm' := by
    rintro _ k rfl
    ext x : 2
    refine Subtype.ext ?_
    -- The terms `(B.chainComplex _ _).X k` are the total-degree pieces only after unfolding
    -- `chainComplex`, so the `ModuleCat` composition lemmas do not rewrite the goal; on the
    -- chains both sides are evaluated by `chainComplex_d_apply`, and they agree by
    -- `differential_map`.
    exact (B'.chainComplex_d_apply hboundary' hpushforward' k ⟨Q.map x.val, _⟩).trans
      ((Q.differential_map x.val).trans
        (congrArg Q.map (B.chainComplex_d_apply hboundary hpushforward k x).symm))

/-- The continuation chain map is the continuation map on chains. -/
@[simp]
theorem chainMap_f_apply (k : ℤ) (x : B.totalDegree S k) :
    (((Q.chainMap hboundary hpushforward hboundary' hpushforward' hQ).f k).hom x :
        B'.totalDegree S' k).val = Q.map x.val :=
  (rfl)

end BottChainData.Continuation

namespace BottChainData.Continuation

universe u v

variable {ι : Type u} {R : Type*} [Ring R] [Fintype ι] [DecidableEq ι] {M : ι → Type v}
  [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)] {B : BottChainData R ι M}
  {S : ∀ C, ℤ → Submodule R (M C)}

/-- The pushforwards of the identity continuation preserve the chain degree, as `chainMap`
requires. -/
theorem refl_pushforward_mem (C D : ι) (j : ℤ) (x : M C) (hx : x ∈ S C j) :
    (refl B).pushforward C D x ∈ S D (j + (B.rank C - B.rank D)) := by
  rw [refl_pushforward_apply, Units.smul_def]
  refine zsmul_mem ?_ _
  by_cases h : C = D
  · subst h
    simpa using hx
  · rw [Pi.single_eq_of_ne' h]
    exact zero_mem _

/-- **The identity continuation induces the identity** of the Bott chain complex. -/
@[simp]
theorem chainMap_refl
    (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
    (hpushforward : ∀ C D j, ∀ x ∈ S C j,
      B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D)) :
    (refl B).chainMap hboundary hpushforward hboundary hpushforward refl_pushforward_mem =
      𝟙 _ := by
  ext k x : 3
  refine Subtype.ext ((chainMap_f_apply _ _ _ _ _ _ k x).trans ?_)
  simp

end BottChainData.Continuation

end TauCeti
