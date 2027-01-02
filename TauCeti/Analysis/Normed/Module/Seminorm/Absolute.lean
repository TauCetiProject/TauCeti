/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Module.Convex

/-!
# Absolute seminorms

A seminorm `p` on a product `Π i, E i` of seminormed groups is *absolute* (`Seminorm.IsAbsolute`)
when `p v` depends only on the norms `‖v i‖` of the coordinates. For real tuples this is the
condition `p |v| = p v` (`Seminorm.isAbsolute_iff_abs`), and for scalar tuples over a normed
field with a normed `ℝ`-algebra structure it says that `p` takes the same value at `v` and at the
tuple of moduli `‖v i‖`
(`Seminorm.isAbsolute_iff_apply_norm`). The supremum norm and the `ℓᵖ`
norms with `1 ≤ p` are absolute.

Over a normed field over `ℝ`, a seminorm on a finite product is absolute if and only if it is
monotone in the norms of the coordinates: `p v ≤ p w` whenever `‖v i‖ ≤ ‖w i‖` for every `i`
(`Seminorm.isAbsolute_iff_forall_le`). Finiteness of the index type is needed. On `ℕ → ℝ`, the
modulus `|φ [v]|` of a linear functional `φ` of the class `[v]` of `v` in an ultrapower of `ℝ` is
absolute, since `[|v|] = ±[v]`, but when the ultrafilter is nonprincipal `φ` can vanish at the class
of the constant `1` and not at the class of `n ↦ 1 / (n + 1)`.

The monotonicity comes from a statement about convex sets: a convex set of tuples over a finite
index type that is closed under replacing one coordinate by another vector of the same norm is
closed under replacing every coordinate by a vector of no larger norm
(`Convex.mem_of_forall_norm_le`).

## Main declarations

* `Seminorm.IsAbsolute`: absolute seminorms.
* `Seminorm.isAbsolute_iff_apply_norm`, `Seminorm.isAbsolute_iff_abs`: characterizations on
  scalar tuples.
* `Seminorm.IsAbsolute.apply_le_of_norm_le`, `Seminorm.isAbsolute_iff_forall_le`: absolute
  seminorms on finite products are the monotone ones.
* `Seminorm.IsAbsolute.apply_le_of_abs_le`: the case of real tuples.
* `Seminorm.isAbsolute_zero`, `Seminorm.IsAbsolute.add`, `Seminorm.IsAbsolute.smul`,
  `Seminorm.IsAbsolute.sup`: closure properties.
* `Seminorm.isAbsolute_normSeminorm`, `Seminorm.isAbsolute_piLp`: the supremum norm and the `ℓᵖ`
  norms are absolute.

## References

* F. L. Bauer, J. Stoer, C. Witzgall, Absolute and monotonic norms, *Numer. Math.* 3 (1961),
  257–264.
-/

public section

open Function
open scoped ENNReal NNReal

variable {ι : Type*} {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]

/-! ### Absolute seminorms -/

namespace Seminorm

section Basic

variable {𝕜 : Type*} [SeminormedRing 𝕜] [∀ i, SMul 𝕜 (E i)] {p q : Seminorm 𝕜 (∀ i, E i)}

/-- A seminorm on a product of seminormed groups is **absolute** when it takes the same value at
any two tuples whose coordinates have the same norms. -/
def IsAbsolute (p : Seminorm 𝕜 (∀ i, E i)) : Prop :=
  ∀ ⦃v w : ∀ i, E i⦄, (∀ i, ‖v i‖ = ‖w i‖) → p v = p w

/-- The defining property of an absolute seminorm. -/
theorem isAbsolute_def :
    p.IsAbsolute ↔ ∀ ⦃v w : ∀ i, E i⦄, (∀ i, ‖v i‖ = ‖w i‖) → p v = p w :=
  Iff.rfl

/-- The zero seminorm is absolute. -/
@[simp] theorem isAbsolute_zero : (0 : Seminorm 𝕜 (∀ i, E i)).IsAbsolute := fun _ _ _ ↦ by simp

/-- The sum of two absolute seminorms is absolute. -/
theorem IsAbsolute.add (hp : p.IsAbsolute) (hq : q.IsAbsolute) : (p + q).IsAbsolute :=
  fun _ _ h ↦ by simp [hp h, hq h]

/-- A nonnegative multiple of an absolute seminorm is absolute. -/
theorem IsAbsolute.smul {R : Type*} [SMul R ℝ] [SMul R ℝ≥0] [IsScalarTower R ℝ≥0 ℝ]
    (hp : p.IsAbsolute) (r : R) : (r • p).IsAbsolute :=
  fun _ _ h ↦ by simp [hp h]

/-- The pointwise maximum of two absolute seminorms is absolute. -/
theorem IsAbsolute.sup (hp : p.IsAbsolute) (hq : q.IsAbsolute) : (p ⊔ q).IsAbsolute :=
  fun _ _ h ↦ by simp [hp h, hq h]

end Basic

section RealAlgebra

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- A seminorm on scalar tuples is absolute if and only if it takes the same value at a tuple
`v` and at the tuple of moduli
`‖v i‖`. -/
theorem isAbsolute_iff_apply_norm {p : Seminorm 𝕜 (ι → 𝕜)} :
    p.IsAbsolute ↔ ∀ v : ι → 𝕜, p (fun i ↦ algebraMap ℝ 𝕜 ‖v i‖) = p v := by
  refine ⟨fun hp v ↦ hp fun i ↦ by simp, fun h v w hvw ↦ ?_⟩
  rw [← h v, ← h w]
  simp only [hvw]

/-- A seminorm on real tuples is absolute if and only if `p |v| = p v` for every `v`. -/
theorem isAbsolute_iff_abs {p : Seminorm ℝ (ι → ℝ)} :
    p.IsAbsolute ↔ ∀ v : ι → ℝ, p |v| = p v := by
  simp [isAbsolute_iff_apply_norm, Pi.abs_def]

/-- An absolute seminorm on real tuples takes the same value at `v` and at `|v|`. -/
@[simp] theorem IsAbsolute.map_abs {p : Seminorm ℝ (ι → ℝ)} (hp : p.IsAbsolute) (v : ι → ℝ) :
    p |v| = p v :=
  isAbsolute_iff_abs.mp hp v

variable [∀ i, NormedSpace 𝕜 (E i)] {p : Seminorm 𝕜 (∀ i, E i)}

/-- **Absolute seminorms are monotone.** An absolute seminorm `p` on a finite product satisfies
`p v ≤ p w` whenever `‖v i‖ ≤ ‖w i‖` for every `i`. -/
theorem IsAbsolute.apply_le_of_norm_le [Finite ι] (hp : p.IsAbsolute) {v w : ∀ i, E i}
    (h : ∀ i, ‖v i‖ ≤ ‖w i‖) : p v ≤ p w := by
  classical
  let _ (i : ι) : NormedSpace ℝ (E i) := NormedSpace.restrictScalars ℝ 𝕜 (E i)
  -- The real scalar action was defined through that of `𝕜`.
  have _ (i : ι) : IsScalarTower ℝ 𝕜 (E i) := .of_algebraMap_smul fun _ _ ↦ rfl
  have hK : Convex ℝ {u | p u ≤ p w} := by simpa using p.convexOn.convex_le (p w)
  refine hK.mem_of_forall_norm_le (x := w) (fun u hu i a ha ↦ ?_) (Set.mem_ofPred.2 le_rfl) h
  refine (hp fun j ↦ ?_).trans_le hu
  rcases eq_or_ne j i with rfl | hj
  · simpa using ha
  · rw [update_of_ne hj]

/-- On a finite product, a seminorm is absolute if and only if it is monotone in the norms of the
coordinates. -/
theorem isAbsolute_iff_forall_le [Finite ι] :
    p.IsAbsolute ↔ ∀ ⦃v w : ∀ i, E i⦄, (∀ i, ‖v i‖ ≤ ‖w i‖) → p v ≤ p w :=
  ⟨fun hp _ _ h ↦ hp.apply_le_of_norm_le h,
    fun h _ _ hvw ↦ (h fun i ↦ (hvw i).le).antisymm (h fun i ↦ (hvw i).ge)⟩

/-- An absolute seminorm on real tuples over a finite index type satisfies `p v ≤ p w` whenever
`|v| ≤ |w|` coordinatewise. -/
theorem IsAbsolute.apply_le_of_abs_le [Finite ι] {p : Seminorm ℝ (ι → ℝ)} (hp : p.IsAbsolute)
    {v w : ι → ℝ} (h : |v| ≤ |w|) : p v ≤ p w :=
  hp.apply_le_of_norm_le fun i ↦ by simpa using h i

end RealAlgebra

section Examples

variable [Fintype ι] {𝕜 : Type*} [NormedField 𝕜] [∀ i, NormedSpace 𝕜 (E i)]

/-- For `1 ≤ p ≤ ∞`, the `ℓᵖ` norm on a finite product, read through `WithLp.toLp`, is
absolute. -/
@[simp] theorem isAbsolute_piLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ((normSeminorm 𝕜 (PiLp p E)).comp
      (WithLp.linearEquiv p 𝕜 (∀ i, E i)).symm.toLinearMap).IsAbsolute :=
  fun _ _ h ↦ by simpa using PiLp.norm_eq_of_forall_norm_eq (by simpa using h)

/-- The supremum norm on a finite product is absolute. -/
@[simp] theorem isAbsolute_normSeminorm : (normSeminorm 𝕜 (∀ i, E i)).IsAbsolute :=
  fun _ _ h ↦ by simp [Pi.norm_def, ← norm_toNNReal, h]

end Examples

end Seminorm
