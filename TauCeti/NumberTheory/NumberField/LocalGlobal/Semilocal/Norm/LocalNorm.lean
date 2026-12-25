/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Units
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm

/-!
# Elements that are norms at a place

Let `K` be a number field and `L` any `K`-algebra. An element `x ∈ Kˣ` is a *local norm* at a place
of `K` when its image in the completion `K_v` is a norm from the algebra `K_v ⊗[K] L`. When `L` is
a number field, using the scalar extension, rather than one completion `L_w` above `v`, keeps
every place of `L` above `v`: by `TauCeti.mem_normGroup_adicCompletion_iff` the local norms are
then the products of norms from all the completions `L_w` with `w ∣ v`. This file defines

* `TauCeti.GlobalNumberFields.IsFiniteLocalNorm`, the local norm condition at a finite place;
* `TauCeti.GlobalNumberFields.IsInfiniteLocalNorm`, the local norm condition at an infinite place,
  on Mathlib's completion `w.Completion`;
* `TauCeti.GlobalNumberFields.IsLocalNormEverywhere`, the conjunction of both conditions at every
  finite and every infinite place.

Complex places are not dropped from `IsLocalNormEverywhere`; instead, for `L/K` nonzero and finite,
their condition is proved to be automatic (`isInfiniteLocalNorm_of_isComplex`), since every complex
number is an `[L : K]`-th power.

## Main results

* `TauCeti.GlobalNumberFields.isLocalNormEverywhere_normUnits`: a norm from any `K`-algebra `L` is a
  local norm everywhere, the easy half of the Hasse norm principle.
* `TauCeti.GlobalNumberFields.isFiniteLocalNorm_iff` and
  `TauCeti.GlobalNumberFields.isInfiniteLocalNorm_iff`: for number fields, the local norm conditions
  as products of norms from the completions of `L` above the place.
* For `L/K` nonzero and finite,
  `TauCeti.GlobalNumberFields.isInfiniteLocalNorm_of_pos`: an element positive at an infinite place
  `w` (a condition only when `w` is real) is a local norm at `w`, and
  `TauCeti.GlobalNumberFields.isInfiniteLocalNorm_of_isTotallyPositive`: a totally positive element
  is a local norm at every infinite place.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter VII, §2.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §2.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
open scoped TensorProduct AdicCompletionExtension
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [Ring L] [Algebra K L]

/-- `x ∈ Kˣ` is a **local norm at the infinite place `w`** for a finite algebra `L/K`: its image
in `K_w` is the norm of a unit of `K_w ⊗[K] L`. If `L/K` is not finite, the image must be `1`. -/
def IsInfiniteLocalNorm (w : InfinitePlace K) (x : Kˣ) : Prop :=
  Units.map (algebraMap K w.Completion).toMonoidHom x ∈
    normGroup w.Completion (w.Completion ⊗[K] L)

variable [NumberField K]

/-- `x ∈ Kˣ` is a **local norm at the finite place `v`** for a finite algebra `L/K`: its image
in `K_v` is the norm of a unit of `K_v ⊗[K] L`. For number fields this accounts for every place of
`L` above `v`. If `L/K` is not finite, this says that the image is `1`. -/
def IsFiniteLocalNorm (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) : Prop :=
  Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
    normGroup (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)

/-- `x ∈ Kˣ` is a **local norm everywhere** for a finite algebra `L/K`: it is a local norm at
every finite place and at every infinite place of `K`, complex places included. -/
def IsLocalNormEverywhere (x : Kˣ) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K), IsFiniteLocalNorm K L v x) ∧
    ∀ w : InfinitePlace K, IsInfiniteLocalNorm K L w x

section Def

variable {K L}

omit [NumberField K] in
/-- The defining characterization of `IsInfiniteLocalNorm`: membership in the local norm group. -/
theorem isInfiniteLocalNorm_def (w : InfinitePlace K) (x : Kˣ) :
    IsInfiniteLocalNorm K L w x ↔
      Units.map (algebraMap K w.Completion).toMonoidHom x ∈
        normGroup w.Completion (w.Completion ⊗[K] L) :=
  Iff.rfl

/-- The defining characterization of `IsFiniteLocalNorm`: membership in the local norm group. -/
theorem isFiniteLocalNorm_def (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    IsFiniteLocalNorm K L v x ↔
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
        normGroup (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) :=
  Iff.rfl

/-- The defining characterization of `IsLocalNormEverywhere`: a local norm at every finite and
every infinite place. -/
theorem isLocalNormEverywhere_def (x : Kˣ) :
    IsLocalNormEverywhere K L x ↔
      (∀ v : HeightOneSpectrum (𝓞 K), IsFiniteLocalNorm K L v x) ∧
        ∀ w : InfinitePlace K, IsInfiniteLocalNorm K L w x :=
  Iff.rfl

end Def

section Group

/-! ### Closure under the group operations of `Kˣ` -/

variable {K L}

omit [NumberField K] in
/-- `1` is a local norm at every infinite place. -/
@[simp]
theorem isInfiniteLocalNorm_one (w : InfinitePlace K) : IsInfiniteLocalNorm K L w 1 := by
  simp [isInfiniteLocalNorm_def]

omit [NumberField K] in
/-- Local norms at an infinite place are closed under multiplication. -/
theorem IsInfiniteLocalNorm.mul {w : InfinitePlace K} {x y : Kˣ}
    (hx : IsInfiniteLocalNorm K L w x) (hy : IsInfiniteLocalNorm K L w y) :
    IsInfiniteLocalNorm K L w (x * y) := by
  rw [isInfiniteLocalNorm_def] at *
  simpa only [map_mul] using mul_mem hx hy

omit [NumberField K] in
/-- `x⁻¹` is a local norm at an infinite place exactly when `x` is. -/
@[simp]
theorem isInfiniteLocalNorm_inv {w : InfinitePlace K} {x : Kˣ} :
    IsInfiniteLocalNorm K L w x⁻¹ ↔ IsInfiniteLocalNorm K L w x := by
  simp only [isInfiniteLocalNorm_def, map_inv, inv_mem_iff]

/-- `1` is a local norm at every finite place. -/
@[simp]
theorem isFiniteLocalNorm_one (v : HeightOneSpectrum (𝓞 K)) : IsFiniteLocalNorm K L v 1 := by
  simp [isFiniteLocalNorm_def]

/-- Local norms at a finite place are closed under multiplication. -/
theorem IsFiniteLocalNorm.mul {v : HeightOneSpectrum (𝓞 K)} {x y : Kˣ}
    (hx : IsFiniteLocalNorm K L v x) (hy : IsFiniteLocalNorm K L v y) :
    IsFiniteLocalNorm K L v (x * y) := by
  rw [isFiniteLocalNorm_def] at *
  simpa only [map_mul] using mul_mem hx hy

/-- `x⁻¹` is a local norm at a finite place exactly when `x` is. -/
@[simp]
theorem isFiniteLocalNorm_inv {v : HeightOneSpectrum (𝓞 K)} {x : Kˣ} :
    IsFiniteLocalNorm K L v x⁻¹ ↔ IsFiniteLocalNorm K L v x := by
  simp only [isFiniteLocalNorm_def, map_inv, inv_mem_iff]

/-- `1` is a local norm everywhere. -/
@[simp]
theorem isLocalNormEverywhere_one : IsLocalNormEverywhere K L 1 := by
  simp [isLocalNormEverywhere_def]

/-- Local norms everywhere are closed under multiplication. -/
theorem IsLocalNormEverywhere.mul {x y : Kˣ} (hx : IsLocalNormEverywhere K L x)
    (hy : IsLocalNormEverywhere K L y) : IsLocalNormEverywhere K L (x * y) :=
  ⟨fun v ↦ (hx.1 v).mul (hy.1 v), fun w ↦ (hx.2 w).mul (hy.2 w)⟩

/-- `x⁻¹` is a local norm everywhere exactly when `x` is. -/
@[simp]
theorem isLocalNormEverywhere_inv {x : Kˣ} :
    IsLocalNormEverywhere K L x⁻¹ ↔ IsLocalNormEverywhere K L x := by
  simp only [isLocalNormEverywhere_def, isFiniteLocalNorm_inv, isInfiniteLocalNorm_inv]

omit [NumberField K] in
/-- A global norm is a local norm at every infinite place. -/
@[simp]
theorem _root_.NumberField.InfinitePlace.isInfiniteLocalNorm_normUnits
    (w : InfinitePlace K) (y : Lˣ) :
    IsInfiniteLocalNorm K L w (Algebra.normUnits K y) :=
  map_normGroup_le_normGroup_baseChange K L _ ⟨_, normUnits_mem_normGroup _ _ y, rfl⟩

/-- A global norm is a local norm at every finite place. -/
@[simp]
theorem _root_.IsDedekindDomain.HeightOneSpectrum.isFiniteLocalNorm_normUnits
    (v : HeightOneSpectrum (𝓞 K)) (y : Lˣ) :
    IsFiniteLocalNorm K L v (Algebra.normUnits K y) :=
  map_normGroup_le_normGroup_baseChange K L _ ⟨_, normUnits_mem_normGroup _ _ y, rfl⟩

/-- **A global norm is a local norm everywhere**, the easy half of the Hasse norm principle. -/
@[simp]
theorem isLocalNormEverywhere_normUnits (y : Lˣ) :
    IsLocalNormEverywhere K L (Algebra.normUnits K y) :=
  ⟨fun v ↦ v.isFiniteLocalNorm_normUnits y, fun w ↦ w.isInfiniteLocalNorm_normUnits y⟩

end Group

section Complex

variable {K L} [Nontrivial L] [FiniteDimensional K L]

omit [NumberField K] in
/-- **The local norm condition at a complex place is automatic** if `L/K` is nonzero finite. It is
kept in `IsLocalNormEverywhere` rather than silently omitted, and this theorem discharges it. -/
theorem isInfiniteLocalNorm_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex) (x : Kˣ) :
    IsInfiniteLocalNorm K L w x :=
  mem_normGroup_completion_of_isComplex L hw _

end Complex

section Positive

variable {K L} [Nontrivial L] [FiniteDimensional K L]

omit [NumberField K] in
/-- **Positive elements are local norms at an infinite place.** For a nonzero finite algebra
`L/K`, an element `x ∈ Kˣ` positive at the infinite place `w` when `w` is real is a norm from
`K_w ⊗[K] L`: it is an `[L : K]`-th power in `K_w`. At a complex place the hypothesis is empty;
compare `isInfiniteLocalNorm_of_isComplex`. -/
theorem isInfiniteLocalNorm_of_pos {w : InfinitePlace K} {x : Kˣ}
    (hx : ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (x : K)) : IsInfiniteLocalNorm K L w x :=
  mem_normGroup_completion_of_pos L _ fun hw ↦ by simpa using hx hw

omit [NumberField K] in
/-- **Totally positive elements are local norms at every infinite place.** For a nonzero
finite algebra `L/K`, an `x ∈ Kˣ` positive at every real place is a norm from `K_w ⊗[K] L` at
every infinite place `w`. -/
theorem isInfiniteLocalNorm_of_isTotallyPositive {x : Kˣ} (hx : IsTotallyPositive (x : K))
    (w : InfinitePlace K) : IsInfiniteLocalNorm K L w x :=
  isInfiniteLocalNorm_of_pos (isTotallyPositive_iff.1 hx w)

end Positive

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- `x` is a local norm at the finite place `v` exactly when its image in `K_v` is a product of
norms from the completions of `L` at the places above `v`. -/
theorem isFiniteLocalNorm_iff (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    IsFiniteLocalNorm K L v x ↔
      ∃ u : (w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}) →
          (w.val.adicCompletion L)ˣ,
        (∏ᶠ w, Algebra.normUnits (v.adicCompletion K) (u w)) =
          Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x :=
  mem_normGroup_adicCompletion_iff K L v _

/-- `x` is a local norm at the infinite place `w` exactly when its image in `K_w` is a product of
norms from the completions of `L` at the places above `w`. -/
theorem isInfiniteLocalNorm_iff (w : InfinitePlace K) (x : Kˣ) :
    IsInfiniteLocalNorm K L w x ↔
      ∃ u : (w' : {w' : InfinitePlace L // w'.LiesOver w}) → w'.val.Completionˣ,
        (∏ᶠ w', Algebra.normUnits w.Completion (u w')) =
          Units.map (algebraMap K w.Completion).toMonoidHom x :=
  mem_normGroup_completion_iff K L w _

end TauCeti.GlobalNumberFields
