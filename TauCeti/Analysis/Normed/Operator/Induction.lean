/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Universe-lifting induction across iterated operator spaces

For normed spaces `E : Type u` and `F : Type v` over a nontrivially normed field `𝕜`, the space
`E →L[𝕜] F` lives in `Type (max u v)`. Inductive arguments on `k : ℕ` that pass from `F` at step
`k + 1` to `E →L[𝕜] F` at step `k` therefore cannot directly generalize over `F : Type v`, since
`E →L[𝕜] F` leaves `Type v`.

`TauCeti.nat_induction_clm_max` performs the induction on `k` over spaces in `Type (max u v)`,
and `TauCeti.nat_induction_clm_ulift` specializes it to `ULift.{u} F`.
`TauCeti.nat_induction_clm_max₂` and `TauCeti.nat_induction_clm_ulift₂` handle predicates on two
codomains `F` and `G` by universally quantifying `G` in the motive.
`TauCeti.nat_induction_fun_clm_ulift` packages universe-lifting induction for function-indexed
predicates `P k F g`, concluding at `(LinearIsometryEquiv.ulift 𝕜 F).symm ∘ f`.
-/

public section

namespace TauCeti

universe u v w

/-- An induction principle on `k : ℕ` for predicates indexed by a normed space
`F : Type (max u v)` over `𝕜`, whose inductive step passes from `E →L[𝕜] F` at `k` to `F` at
`k + 1`. -/
theorem nat_induction_clm_max (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (motive : ℕ → ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F], Prop)
    (h0 : ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F], motive 0 F)
    (hsucc : ∀ (k : ℕ) (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F],
      motive k (E →L[𝕜] F) → motive (k + 1) F)
    (k : ℕ) (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F] :
    motive k F := by
  induction k generalizing F with
  | zero => exact h0 F
  | succ k ih => exact hsucc k F (ih (E →L[𝕜] F))

/-- Universe-lifting specialization of `TauCeti.nat_induction_clm_max` to `ULift.{u} F` for an
arbitrary `F : Type v`. -/
theorem nat_induction_clm_ulift (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (motive : ℕ → ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F], Prop)
    (h0 : ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F], motive 0 F)
    (hsucc : ∀ (k : ℕ) (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F],
      motive k (E →L[𝕜] F) → motive (k + 1) F)
    (k : ℕ) (F : Type v) [NormedAddCommGroup F] [NormedSpace 𝕜 F] :
    motive k (ULift.{u} F) :=
  nat_induction_clm_max 𝕜 E motive h0 hsucc k (ULift.{u} F)

/-- Two-codomain counterpart of `TauCeti.nat_induction_clm_max`: the inductive step passes from
`E →L[𝕜] F` and `E →L[𝕜] G` at `k` to `F` and `G` at `k + 1`. -/
theorem nat_induction_clm_max₂ (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (motive : ℕ → ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
      (G : Type (max u w)) [NormedAddCommGroup G] [NormedSpace 𝕜 G], Prop)
    (h0 : ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
      (G : Type (max u w)) [NormedAddCommGroup G] [NormedSpace 𝕜 G], motive 0 F G)
    (hsucc : ∀ (k : ℕ) (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
      (G : Type (max u w)) [NormedAddCommGroup G] [NormedSpace 𝕜 G],
      motive k (E →L[𝕜] F) (E →L[𝕜] G) → motive (k + 1) F G)
    (k : ℕ) (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (G : Type (max u w)) [NormedAddCommGroup G] [NormedSpace 𝕜 G] :
    motive k F G :=
  nat_induction_clm_max 𝕜 E
    (fun k F _ _ => ∀ (G : Type (max u w)) [NormedAddCommGroup G] [NormedSpace 𝕜 G], motive k F G)
    (fun F _ _ G _ _ => h0 F G)
    (fun k F _ _ ih G _ _ => hsucc k F G (ih (E →L[𝕜] G)))
    k F G

/-- Universe-lifting specialization of `TauCeti.nat_induction_clm_max₂` to `ULift.{u} F` and
`ULift.{u} G` for arbitrary `F : Type v` and `G : Type w`. -/
theorem nat_induction_clm_ulift₂ (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (motive : ℕ → ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
      (G : Type (max u w)) [NormedAddCommGroup G] [NormedSpace 𝕜 G], Prop)
    (h0 : ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
      (G : Type (max u w)) [NormedAddCommGroup G] [NormedSpace 𝕜 G], motive 0 F G)
    (hsucc : ∀ (k : ℕ) (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
      (G : Type (max u w)) [NormedAddCommGroup G] [NormedSpace 𝕜 G],
      motive k (E →L[𝕜] F) (E →L[𝕜] G) → motive (k + 1) F G)
    (k : ℕ) (F : Type v) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (G : Type w) [NormedAddCommGroup G] [NormedSpace 𝕜 G] :
    motive k (ULift.{u} F) (ULift.{u} G) :=
  nat_induction_clm_max₂ 𝕜 E motive h0 hsucc k (ULift.{u} F) (ULift.{u} G)

/-- Universe-lifting induction for predicates indexed by functions `E → F` into iterated
continuous linear map spaces: proves
`motive k (ULift.{u} F) ((LinearIsometryEquiv.ulift 𝕜 F).symm ∘ f)` from a base case at `k = 0` and
an inductive step from `E →L[𝕜] F` at `k` to `F` at `k + 1`. -/
theorem nat_induction_fun_clm_ulift (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (motive : ℕ → ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F],
      (E → F) → Prop)
    (h0 : ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F] (g : E → F),
      motive 0 F g)
    (hsucc : ∀ (k : ℕ) (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F],
      (∀ D : E → E →L[𝕜] F, motive k (E →L[𝕜] F) D) → ∀ g : E → F, motive (k + 1) F g)
    {k : ℕ} {F : Type v} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E → F) :
    motive k (ULift.{u} F) (fun z => (LinearIsometryEquiv.ulift 𝕜 F).symm (f z)) :=
  nat_induction_clm_ulift 𝕜 E (fun k F _ _ => ∀ g : E → F, motive k F g)
    (fun _ _ _ g => h0 _ g) (fun k F _ _ ih g => hsucc k F ih g) k F _

end TauCeti
