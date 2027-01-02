/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.LieDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Data.ENat.Monoid

/-!
# Lie derivatives within a set, and their iterates

The Lie derivative `g' u` of a map `g : E → F` along a vector field `u`, with the derivative of `g`
taken within a set `s`. On a set of unique differentiability, for instance a region with boundary,
this is the derivative along `u` of a map which is only given on the region. The field `u` need not
be tangent to the boundary.

The iterates of this operation are the higher derivatives of `g` along `u`. They obey the
Leibniz rule for the pairing of a field of operators with a map, and taking the full derivative
commutes with them up to the derivative of `u`, where the second derivative of `g` is symmetric:

    D (L_u g) = L_u (D g) + D g ∘ D u.

## Main declarations

* `TauCeti.lieDerivWithin`: the Lie derivative within a set.
* `TauCeti.iteratedLieDerivWithin`: its iterates.
* `TauCeti.lieDerivWithin_clm_apply`, `TauCeti.iteratedLieDerivWithin_succ_clm_apply`: the Leibniz
  rule, and one step of it for the iterates.
* `Filter.EventuallyEq.iteratedLieDerivWithin`, `TauCeti.iteratedLieDerivWithin_congr`,
  `TauCeti.iteratedLieDerivWithin_inter`, `TauCeti.iteratedLieDerivWithin_of_isOpen`: the iterates
  are local, and on an open set they are the iterates of `TauCeti.lieDeriv`.
* `TauCeti.lieDerivWithin_fderivWithin`,
  `TauCeti.lieDerivWithin_fderivWithin_of_contDiffWithinAt`: the commutation rule with the
  derivative.
* `ContinuousLinearMap.iteratedLieDerivWithin_comp_left`: the iterates commute with a continuous
  linear map.
* `TauCeti.contDiffWithinAt_iteratedLieDerivWithin`, `TauCeti.contDiffOn_iteratedLieDerivWithin`:
  regularity of the iterates.

The rules for the iterates at a point `y` of `s` only assume that the maps and the field are smooth
within `s` at `y`.
-/

public section

open Set
open scoped ContDiff Topology

namespace TauCeti

section Defs

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- The Lie derivative `y ↦ g' y (u y)` of a map `g` along a vector field `u`, with `g'` the
derivative of `g` within the set `s`. -/
noncomputable def lieDerivWithin (g : E → F) (u : E → E) (s : Set E) (y : E) : F :=
  fderivWithin 𝕜 g s y (u y)

/-- The Lie derivative of `g` along `u` within `s` at `y` is `fderivWithin 𝕜 g s y (u y)`. -/
theorem lieDerivWithin_apply (g : E → F) (u : E → E) (s : Set E) (y : E) :
    lieDerivWithin 𝕜 g u s y = fderivWithin 𝕜 g s y (u y) := (rfl)

/-- The Lie derivative within the whole space is the Lie derivative. -/
@[simp]
theorem lieDerivWithin_univ (g : E → F) (u : E → E) :
    lieDerivWithin 𝕜 g u univ = lieDeriv 𝕜 g u := by
  ext y
  rw [lieDerivWithin_apply, fderivWithin_univ, lieDeriv_apply]

/-- The Lie derivative along the zero vector field vanishes. -/
@[simp]
theorem lieDerivWithin_zero_right (g : E → F) (s : Set E) :
    lieDerivWithin 𝕜 g (0 : E → E) s = 0 := by
  ext y
  rw [lieDerivWithin_apply, Pi.zero_apply, map_zero, Pi.zero_apply]

/-- The `k`-th Lie derivative of a map `g` along a vector field `u` within the set `s`. -/
noncomputable def iteratedLieDerivWithin (k : ℕ) (g : E → F) (u : E → E) (s : Set E) : E → F :=
  (fun h ↦ lieDerivWithin 𝕜 h u s)^[k] g

/-- The zeroth Lie derivative of a map is the map. -/
@[simp]
theorem iteratedLieDerivWithin_zero (g : E → F) (u : E → E) (s : Set E) :
    iteratedLieDerivWithin 𝕜 0 g u s = g := (rfl)

/-- The `(k + 1)`-st Lie derivative is the Lie derivative of the `k`-th one. -/
theorem iteratedLieDerivWithin_succ (k : ℕ) (g : E → F) (u : E → E) (s : Set E) :
    iteratedLieDerivWithin 𝕜 (k + 1) g u s =
      lieDerivWithin 𝕜 (iteratedLieDerivWithin 𝕜 k g u s) u s :=
  Function.iterate_succ_apply' _ _ _

/-- The `(k + 1)`-st Lie derivative is the `k`-th one of the Lie derivative. -/
theorem iteratedLieDerivWithin_succ' (k : ℕ) (g : E → F) (u : E → E) (s : Set E) :
    iteratedLieDerivWithin 𝕜 (k + 1) g u s =
      iteratedLieDerivWithin 𝕜 k (lieDerivWithin 𝕜 g u s) u s :=
  Function.iterate_succ_apply _ _ _

/-- The first iterated Lie derivative is the Lie derivative. -/
@[simp]
theorem iteratedLieDerivWithin_one (g : E → F) (u : E → E) (s : Set E) :
    iteratedLieDerivWithin 𝕜 1 g u s = lieDerivWithin 𝕜 g u s :=
  iteratedLieDerivWithin_succ 𝕜 0 g u s

/-- The iterated Lie derivatives within the whole space are the iterates of the Lie derivative. -/
@[simp]
theorem iteratedLieDerivWithin_univ (k : ℕ) (g : E → F) (u : E → E) :
    iteratedLieDerivWithin 𝕜 k g u univ = (fun h ↦ lieDeriv 𝕜 h u)^[k] g := by
  simp only [iteratedLieDerivWithin, lieDerivWithin_univ]

end Defs

section Locality

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  {g h : E → F} {u v : E → E} {s t : Set E} {y : E}

/-- The Lie derivative within `s` at a point of `s` only depends on the values of the map
on `s`, and on the value of the field at the point. -/
theorem lieDerivWithin_congr (hgh : EqOn g h s) (huv : u y = v y) (hy : y ∈ s) :
    lieDerivWithin 𝕜 g u s y = lieDerivWithin 𝕜 h v s y := by
  rw [lieDerivWithin_apply, lieDerivWithin_apply, fderivWithin_congr hgh (hgh hy), huv]

/-- If two maps and two fields agree near `y` within `s`, then so do the iterated Lie derivatives
within `s`. -/
theorem _root_.Filter.EventuallyEq.iteratedLieDerivWithin (hgh : g =ᶠ[𝓝[s] y] h)
    (huv : u =ᶠ[𝓝[s] y] v) (k : ℕ) :
    iteratedLieDerivWithin 𝕜 k g u s =ᶠ[𝓝[s] y] iteratedLieDerivWithin 𝕜 k h v s := by
  induction k with
  | zero => exact hgh
  | succ k ih =>
    filter_upwards [ih.fderivWithin (𝕜 := 𝕜), huv] with z hz huvz
    rw [iteratedLieDerivWithin_succ, iteratedLieDerivWithin_succ, lieDerivWithin_apply,
      lieDerivWithin_apply, hz, huvz]

/-- On `s`, the iterated Lie derivatives within `s` only depend on the values of the map and of the
field on `s`. -/
theorem iteratedLieDerivWithin_congr (hgh : EqOn g h s) (huv : EqOn u v s) (k : ℕ) :
    EqOn (iteratedLieDerivWithin 𝕜 k g u s) (iteratedLieDerivWithin 𝕜 k h v s) s := fun _ hy ↦
  ((hgh.eventuallyEq_of_mem self_mem_nhdsWithin).iteratedLieDerivWithin
    (huv.eventuallyEq_of_mem self_mem_nhdsWithin) k).eq_of_nhdsWithin hy

/-- The Lie derivative within a set at `y` does not change when the set is intersected with a
neighborhood of `y`. -/
theorem lieDerivWithin_inter (ht : t ∈ 𝓝 y) :
    lieDerivWithin 𝕜 g u (s ∩ t) y = lieDerivWithin 𝕜 g u s y := by
  rw [lieDerivWithin_apply, lieDerivWithin_apply, fderivWithin_inter ht]

/-- The Lie derivative within a neighborhood of `y` is the Lie derivative at `y`. -/
theorem lieDerivWithin_of_mem_nhds (hs : s ∈ 𝓝 y) :
    lieDerivWithin 𝕜 g u s y = lieDeriv 𝕜 g u y := by
  rw [lieDerivWithin_apply, fderivWithin_of_mem_nhds hs, lieDeriv_apply]

/-- The Lie derivative within an open set is the Lie derivative at the points of the set. -/
theorem lieDerivWithin_of_isOpen (hs : IsOpen s) (hy : y ∈ s) :
    lieDerivWithin 𝕜 g u s y = lieDeriv 𝕜 g u y :=
  lieDerivWithin_of_mem_nhds (hs.mem_nhds hy)

/-- The iterated Lie derivatives within `s` and within `s ∩ t` agree on `s ∩ t` if `t` is open. -/
theorem iteratedLieDerivWithin_inter (ht : IsOpen t) (k : ℕ) :
    EqOn (iteratedLieDerivWithin 𝕜 k g u (s ∩ t)) (iteratedLieDerivWithin 𝕜 k g u s) (s ∩ t) := by
  induction k with
  | zero => exact eqOn_refl g _
  | succ k ih =>
    intro y hy
    rw [iteratedLieDerivWithin_succ, iteratedLieDerivWithin_succ, lieDerivWithin_congr ih rfl hy,
      lieDerivWithin_inter (ht.mem_nhds hy.2)]

/-- On an open set, the iterated Lie derivatives within the set are the iterates of the Lie
derivative. -/
theorem iteratedLieDerivWithin_of_isOpen (hs : IsOpen s) (k : ℕ) :
    EqOn (iteratedLieDerivWithin 𝕜 k g u s) ((fun h ↦ lieDeriv 𝕜 h u)^[k] g) s := by
  simpa only [univ_inter, iteratedLieDerivWithin_univ] using
    iteratedLieDerivWithin_inter (𝕜 := 𝕜) (g := g) (u := u) (s := univ) hs k

end Locality

section Normed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {g h : E → F} {u : E → E} {s : Set E} {y : E}

variable (𝕜) in
/-- The Lie derivatives of a constant map vanish. -/
@[simp]
theorem lieDerivWithin_const (c : F) (u : E → E) (s : Set E) :
    lieDerivWithin 𝕜 (fun _ ↦ c) u s = 0 := by
  ext y
  rw [lieDerivWithin_apply, fderivWithin_const_apply, zero_apply, Pi.zero_apply]

variable (𝕜) in
/-- The Lie derivatives of the zero map vanish. -/
@[simp]
theorem lieDerivWithin_zero_left (u : E → E) (s : Set E) :
    lieDerivWithin 𝕜 (0 : E → F) u s = 0 :=
  lieDerivWithin_const 𝕜 0 u s

variable (𝕜) in
/-- The iterated Lie derivatives of the zero map vanish. -/
@[simp]
theorem iteratedLieDerivWithin_zero_left (k : ℕ) (u : E → E) (s : Set E) :
    iteratedLieDerivWithin 𝕜 k (0 : E → F) u s = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedLieDerivWithin_succ, ih, lieDerivWithin_zero_left]

variable (𝕜) in
/-- The iterated Lie derivatives of positive order of a constant map vanish. -/
theorem iteratedLieDerivWithin_const {k : ℕ} (hk : k ≠ 0) (c : F) (u : E → E) (s : Set E) :
    iteratedLieDerivWithin 𝕜 k (fun _ ↦ c) u s = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [iteratedLieDerivWithin_succ', lieDerivWithin_const, iteratedLieDerivWithin_zero_left]

/-- The iterated Lie derivatives within `s` of a map which vanishes on `s` vanish on `s`. -/
theorem iteratedLieDerivWithin_eq_zero (hg : ∀ y ∈ s, g y = 0) (k : ℕ) (hy : y ∈ s) :
    iteratedLieDerivWithin 𝕜 k g u s y = 0 := by
  rw [iteratedLieDerivWithin_congr (h := 0) hg (eqOn_refl u s) k hy,
    iteratedLieDerivWithin_zero_left, Pi.zero_apply]

/-- The Lie derivative of a sum. -/
theorem lieDerivWithin_add (hs : UniqueDiffWithinAt 𝕜 s y) (hg : DifferentiableWithinAt 𝕜 g s y)
    (hh : DifferentiableWithinAt 𝕜 h s y) :
    lieDerivWithin 𝕜 (fun z ↦ g z + h z) u s y =
      lieDerivWithin 𝕜 g u s y + lieDerivWithin 𝕜 h u s y := by
  simp only [lieDerivWithin_apply, fderivWithin_fun_add hs hg hh, add_apply]

/-- The Lie derivative of a difference. -/
theorem lieDerivWithin_sub (hs : UniqueDiffWithinAt 𝕜 s y) (hg : DifferentiableWithinAt 𝕜 g s y)
    (hh : DifferentiableWithinAt 𝕜 h s y) :
    lieDerivWithin 𝕜 (fun z ↦ g z - h z) u s y =
      lieDerivWithin 𝕜 g u s y - lieDerivWithin 𝕜 h u s y := by
  simp only [lieDerivWithin_apply, fderivWithin_fun_sub hs hg hh, sub_apply]

/-- **The Leibniz rule** for the pairing of a field of operators with a map. -/
theorem lieDerivWithin_clm_apply {A : E → F →L[𝕜] G} (hs : UniqueDiffWithinAt 𝕜 s y)
    (hA : DifferentiableWithinAt 𝕜 A s y) (hg : DifferentiableWithinAt 𝕜 g s y) :
    lieDerivWithin 𝕜 (fun z ↦ A z (g z)) u s y =
      A y (lieDerivWithin 𝕜 g u s y) + lieDerivWithin 𝕜 A u s y (g y) := by
  simp only [lieDerivWithin_apply, fderivWithin_clm_apply hs hA hg, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

/-- **The chain rule** for the Lie derivative of a composition. -/
theorem lieDerivWithin_comp {f : F → G} (hs : UniqueDiffWithinAt 𝕜 s y)
    (hf : DifferentiableAt 𝕜 f (g y)) (hg : DifferentiableWithinAt 𝕜 g s y) :
    lieDerivWithin 𝕜 (fun z ↦ f (g z)) u s y =
      fderiv 𝕜 f (g y) (lieDerivWithin 𝕜 g u s y) := by
  have h : fderivWithin 𝕜 (fun z ↦ f (g z)) s y = (fderiv 𝕜 f (g y)).comp (fderivWithin 𝕜 g s y) :=
    fderiv_comp_fderivWithin y hf hg hs
  rw [lieDerivWithin_apply, h, ContinuousLinearMap.comp_apply, lieDerivWithin_apply]

/-- **The Lie derivative and the derivative commute up to the derivative of the field**:
`L_u (D g) = D (L_u g) - D g ∘ D u` where the second derivative of `g` within `s` is symmetric. -/
theorem lieDerivWithin_fderivWithin (hs : UniqueDiffWithinAt 𝕜 s y)
    (hg : DifferentiableWithinAt 𝕜 (fderivWithin 𝕜 g s) s y) (hu : DifferentiableWithinAt 𝕜 u s y)
    (hsymm : IsSymmSndFDerivWithinAt 𝕜 g s y) :
    lieDerivWithin 𝕜 (fderivWithin 𝕜 g s) u s y =
      fderivWithin 𝕜 (lieDerivWithin 𝕜 g u s) s y -
        (fderivWithin 𝕜 g s y).comp (fderivWithin 𝕜 u s y) := by
  have h : fderivWithin 𝕜 (lieDerivWithin 𝕜 g u s) s y =
      (fderivWithin 𝕜 g s y).comp (fderivWithin 𝕜 u s y) +
        (fderivWithin 𝕜 (fderivWithin 𝕜 g s) s y).flip (u y) :=
    fderivWithin_clm_apply hs hg hu
  rw [h, add_sub_cancel_left]
  ext w
  rw [lieDerivWithin_apply, ContinuousLinearMap.flip_apply, hsymm.eq]

/-- **The commutation rule for a map which is `C²` at the point**:
`L_u (D g) = D (L_u g) - D g ∘ D u`. The point is a limit of interior points of `s`, so that the
second derivative of `g` within `s` is symmetric. Over `ℝ` and `ℂ` the smoothness assumption is
`2 ≤ n`. -/
theorem lieDerivWithin_fderivWithin_of_contDiffWithinAt {n : ℕ∞ω} (hs : UniqueDiffOn 𝕜 s)
    (hg : ContDiffWithinAt 𝕜 n g s y) (hn : minSmoothness 𝕜 2 ≤ n)
    (hu : DifferentiableWithinAt 𝕜 u s y) (hyi : y ∈ closure (interior s)) (hy : y ∈ s) :
    lieDerivWithin 𝕜 (fderivWithin 𝕜 g s) u s y =
      fderivWithin 𝕜 (lieDerivWithin 𝕜 g u s) s y -
        (fderivWithin 𝕜 g s y).comp (fderivWithin 𝕜 u s y) :=
  have h2 : (1 : ℕ∞ω) + 1 ≤ n := one_add_one_eq_two.trans_le (le_minSmoothness.trans hn)
  lieDerivWithin_fderivWithin (hs y hy)
    ((hg.fderivWithin_right hs h2 hy).differentiableWithinAt one_ne_zero) hu
    (hg.isSymmSndFDerivWithinAt hn hs hyi hy)

/-- The Lie derivative within `s` is differentiable at a point where the derivative of the map and
the field are. -/
theorem differentiableWithinAt_lieDerivWithin
    (hg : DifferentiableWithinAt 𝕜 (fderivWithin 𝕜 g s) s y)
    (hu : DifferentiableWithinAt 𝕜 u s y) :
    DifferentiableWithinAt 𝕜 (lieDerivWithin 𝕜 g u s) s y :=
  hg.clm_apply hu

/-- On a set of unique differentiability, the Lie derivative is `C^m` at a point where the map is
`C^(m+1)` and the field is `C^m`. -/
theorem contDiffWithinAt_lieDerivWithin {m n : ℕ∞ω} (hg : ContDiffWithinAt 𝕜 n g s y)
    (hu : ContDiffWithinAt 𝕜 m u s y) (hs : UniqueDiffOn 𝕜 s) (hmn : m + 1 ≤ n) (hy : y ∈ s) :
    ContDiffWithinAt 𝕜 m (lieDerivWithin 𝕜 g u s) s y :=
  (hg.fderivWithin_right hs hmn hy).clm_apply hu

/-- On a set of unique differentiability, the Lie derivative of a `C^(m+1)` map along a `C^m` field
is `C^m`. -/
theorem contDiffOn_lieDerivWithin {m n : ℕ∞ω} (hg : ContDiffOn 𝕜 n g s) (hu : ContDiffOn 𝕜 m u s)
    (hs : UniqueDiffOn 𝕜 s) (hmn : m + 1 ≤ n) : ContDiffOn 𝕜 m (lieDerivWithin 𝕜 g u s) s :=
  fun y hy ↦ contDiffWithinAt_lieDerivWithin (hg y hy) (hu y hy) hs hmn hy

/-- On a set of unique differentiability, the `k`-th Lie derivative is `C^m` at a point where the
map is `C^(m+k)` and the field is `C^(m+k-1)`. -/
theorem contDiffWithinAt_iteratedLieDerivWithin {k : ℕ} {m n : ℕ∞ω}
    (hg : ContDiffWithinAt 𝕜 (m + k) g s y) (hu : ContDiffWithinAt 𝕜 n u s y)
    (hs : UniqueDiffOn 𝕜 s) (hn : m + k ≤ n + 1) (hy : y ∈ s) :
    ContDiffWithinAt 𝕜 m (iteratedLieDerivWithin 𝕜 k g u s) s y := by
  induction k generalizing g with
  | zero => simpa only [iteratedLieDerivWithin_zero, Nat.cast_zero, add_zero] using hg
  | succ k ih =>
    rw [Nat.cast_add_one, ← add_assoc] at hg hn
    have hn' : m + k ≤ n := ENat.withTop_add_one_le_add_one_iff.1 hn
    rw [iteratedLieDerivWithin_succ']
    exact ih (contDiffWithinAt_lieDerivWithin hg (hu.of_le hn') hs le_rfl hy)
      (hn'.trans le_self_add)

/-- On a set of unique differentiability, the `k`-th Lie derivative of a `C^(m+k)` map along a field
of class `C^(m+k-1)` is `C^m`. -/
theorem contDiffOn_iteratedLieDerivWithin {k : ℕ} {m n : ℕ∞ω} (hg : ContDiffOn 𝕜 (m + k) g s)
    (hu : ContDiffOn 𝕜 n u s) (hs : UniqueDiffOn 𝕜 s) (hn : m + k ≤ n + 1) :
    ContDiffOn 𝕜 m (iteratedLieDerivWithin 𝕜 k g u s) s :=
  fun y hy ↦ contDiffWithinAt_iteratedLieDerivWithin (hg y hy) (hu y hy) hs hn hy

/-- The iterated Lie derivatives of a sum. -/
theorem iteratedLieDerivWithin_add {k : ℕ} {n : ℕ∞ω} (hg : ContDiffWithinAt 𝕜 k g s y)
    (hh : ContDiffWithinAt 𝕜 k h s y) (hu : ContDiffWithinAt 𝕜 n u s y) (hs : UniqueDiffOn 𝕜 s)
    (hn : k ≤ n + 1) (hy : y ∈ s) :
    iteratedLieDerivWithin 𝕜 k (fun z ↦ g z + h z) u s y =
      iteratedLieDerivWithin 𝕜 k g u s y + iteratedLieDerivWithin 𝕜 k h u s y := by
  induction k generalizing g h with
  | zero => rfl
  | succ k ih =>
    have hk : ((k : ℕ∞ω) + 1) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast le_rfl
    have hkn : (k : ℕ∞ω) ≤ n := ENat.withTop_add_one_le_add_one_iff.1 (by exact_mod_cast hn)
    have h1 : (1 : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_add_left 1 k
    have hle := nhdsWithin_mono y (subset_insert y s)
    have hu' : ContDiffWithinAt 𝕜 k u s y := hu.of_le hkn
    simp only [iteratedLieDerivWithin_succ']
    rw [← ih (contDiffWithinAt_lieDerivWithin hg hu' hs hk hy)
      (contDiffWithinAt_lieDerivWithin hh hu' hs hk hy) (hkn.trans le_self_add)]
    refine (Filter.EventuallyEq.iteratedLieDerivWithin ?_ .rfl k).eq_of_nhdsWithin hy
    filter_upwards [(hg.eventually_differentiableWithinAt h1).filter_mono hle,
      (hh.eventually_differentiableWithinAt h1).filter_mono hle, self_mem_nhdsWithin]
      with z hgz hhz hz
    exact lieDerivWithin_add (hs z hz) hgz hhz

/-- **One step of the iterated Leibniz rule**:
`L_u^(k+1) (A g) = L_u^k (A (L_u g)) + L_u^k ((L_u A) g)`. -/
theorem iteratedLieDerivWithin_succ_clm_apply {k : ℕ} {A : E → F →L[𝕜] G}
    (hs : UniqueDiffOn 𝕜 s) (hA : ContDiffWithinAt 𝕜 (k + 1 : ℕ) A s y)
    (hg : ContDiffWithinAt 𝕜 (k + 1 : ℕ) g s y) (hu : ContDiffWithinAt 𝕜 k u s y) (hy : y ∈ s) :
    iteratedLieDerivWithin 𝕜 (k + 1) (fun z ↦ A z (g z)) u s y =
      iteratedLieDerivWithin 𝕜 k (fun z ↦ A z (lieDerivWithin 𝕜 g u s z)) u s y +
        iteratedLieDerivWithin 𝕜 k (fun z ↦ lieDerivWithin 𝕜 A u s z (g z)) u s y := by
  have hk : ((k : ℕ∞ω) + 1) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast le_rfl
  have hk' : (k : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast k.le_succ
  have h1 : (1 : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_add_left 1 k
  have hle := nhdsWithin_mono y (subset_insert y s)
  have hsum : lieDerivWithin 𝕜 (fun z ↦ A z (g z)) u s =ᶠ[𝓝[s] y]
      fun z ↦ A z (lieDerivWithin 𝕜 g u s z) + lieDerivWithin 𝕜 A u s z (g z) := by
    filter_upwards [(hA.eventually_differentiableWithinAt h1).filter_mono hle,
      (hg.eventually_differentiableWithinAt h1).filter_mono hle, self_mem_nhdsWithin]
      with z hAz hgz hz
    exact lieDerivWithin_clm_apply (hs z hz) hAz hgz
  rw [iteratedLieDerivWithin_succ', (hsum.iteratedLieDerivWithin .rfl k).eq_of_nhdsWithin hy]
  exact iteratedLieDerivWithin_add
    ((hA.of_le hk').clm_apply (contDiffWithinAt_lieDerivWithin hg hu hs hk hy))
    ((contDiffWithinAt_lieDerivWithin hA hu hs hk hy).clm_apply (hg.of_le hk')) hu hs le_self_add hy

/-- Iterated Lie derivatives commute with a fixed continuous linear map. -/
theorem _root_.ContinuousLinearMap.iteratedLieDerivWithin_comp_left {k : ℕ} {n : ℕ∞ω}
    (L : F →L[𝕜] G) (hg : ContDiffWithinAt 𝕜 k g s y) (hu : ContDiffWithinAt 𝕜 n u s y)
    (hs : UniqueDiffOn 𝕜 s) (hn : k ≤ n + 1) (hy : y ∈ s) :
    iteratedLieDerivWithin 𝕜 k (fun z ↦ L (g z)) u s y =
      L (iteratedLieDerivWithin 𝕜 k g u s y) := by
  induction k generalizing g with
  | zero => simp only [iteratedLieDerivWithin_zero]
  | succ k ih =>
    have hk : ((k : ℕ∞ω) + 1) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast le_rfl
    have hkn : (k : ℕ∞ω) ≤ n := ENat.withTop_add_one_le_add_one_iff.1 (by exact_mod_cast hn)
    simp only [iteratedLieDerivWithin_succ']
    rw [← ih (contDiffWithinAt_lieDerivWithin hg (hu.of_le hkn) hs hk hy) (hkn.trans le_self_add)]
    refine (Filter.EventuallyEq.iteratedLieDerivWithin ?_ .rfl k).eq_of_nhdsWithin hy
    have h1 : (1 : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_add_left 1 k
    filter_upwards [(hg.eventually_differentiableWithinAt h1).filter_mono
      (nhdsWithin_mono y (subset_insert y s)), self_mem_nhdsWithin] with z hgz hz
    rw [lieDerivWithin_comp (hs z hz) L.differentiableAt hgz, L.fderiv]

/-- The iterated Lie derivatives of a difference. -/
theorem iteratedLieDerivWithin_sub {k : ℕ} {n : ℕ∞ω} (hg : ContDiffWithinAt 𝕜 k g s y)
    (hh : ContDiffWithinAt 𝕜 k h s y) (hu : ContDiffWithinAt 𝕜 n u s y) (hs : UniqueDiffOn 𝕜 s)
    (hn : k ≤ n + 1) (hy : y ∈ s) :
    iteratedLieDerivWithin 𝕜 k (fun z ↦ g z - h z) u s y =
      iteratedLieDerivWithin 𝕜 k g u s y - iteratedLieDerivWithin 𝕜 k h u s y := by
  have hsum := iteratedLieDerivWithin_add (hg.sub hh) hh hu hs hn hy
  simp only [sub_add_cancel] at hsum
  exact eq_sub_of_add_eq hsum.symm

end Normed

end TauCeti
