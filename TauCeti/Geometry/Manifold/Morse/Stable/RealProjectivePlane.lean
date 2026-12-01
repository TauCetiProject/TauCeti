/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.RealProjectivePlane
public import TauCeti.Geometry.Manifold.Morse.Boundary.UniqueExtremum
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Diffeomorph
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# The stable and unstable manifolds of the moment function on `ℝℙ²`

On the real projective plane `ℝℙ² = ℙ ℝ (Fin 3 → ℝ)`, the moment function
`f [v] = (∑ i, w i * v i ^ 2) / ∑ i, v i ^ 2` with three distinct weights has a minimum `[eᵢ]`, a
saddle and a maximum `[eₖ]` at the coordinate points
(`TauCeti.criticalPoints_projectiveMomentFunction`).
Let `X` be a pseudo-gradient adapted to `f` which commutes with the sign changes of the homogeneous
coordinates, such as the one of
`TauCeti.exists_isAdaptedPseudoGradient_projectiveMomentFunction_mfderiv_smul`. This file computes
the stable manifold of the minimum and the unstable manifold of the maximum of `X`: they are the
affine opens of the standard charts at these points,

`W^s([eᵢ]) = {[v] | v i ≠ 0}`, `W^u([eₖ]) = {[v] | v k ≠ 0}`

(`TauCeti.IsAdaptedPseudoGradient.stableSet_mk_single_projectiveMomentFunction_real`,
`TauCeti.IsAdaptedPseudoGradient.unstableSet_mk_single_projectiveMomentFunction_real`). Since the
stable manifolds of the critical points partition `ℝℙ²`, the stable manifolds of the saddle and of
the maximum together make up the projective line `v i = 0` through them, and dually the unstable
manifolds of the saddle and of the minimum make up the line `v k = 0`. These lines are what make the
Y-shaped flow lines of three such pseudo-gradients, which count the Morse cup product, computable.

**Invariant lines.** The reflection negating the `i`-th homogeneous coordinate fixes exactly the
line `v i = 0` and the point `[eᵢ]` (`TauCeti.mulSingle_neg_one_smul_eq_of_notMem_affineOpen`,
`TauCeti.eq_mk_single_of_mulSingle_neg_one_smul_eq`). A flow commuting with it and resting at `[eᵢ]`
therefore preserves the line, which is closed, so the trajectories through its points converge to
critical points on it (`TauCeti.IsAdaptedPseudoGradient.notMem_affineOpen_of_mem_stableSet`). This
applies to `X` and to `-X`, and gives the inclusions of the line, away from the maximum, in the
stable manifold of the saddle, and away from the saddle, in the unstable manifold of the maximum.

**Counting.** Conversely, every point `y ≠ [eⱼ]` of the stable manifold of the saddle `[eⱼ]` lies on
a trajectory from the maximum, and the level of `f` through `y` meets the trajectories from the
maximum to the saddle in exactly two points
(`TauCeti.IsAdaptedPseudoGradient.ncard_unstableSet_inter_stableSet_inter_level_eq_two`). The line
`v i = 0` already supplies two such points, `[v]` with `v i = 0`, `v j = 1` and `v k = ±t`, so `y`
is one of them. So no point of the affine open at `i` flows to the saddle or to the maximum.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `notMem_affineOpen_of_mem_stableSet`: for a pseudo-gradient commuting with the reflection
  negating the `i`-th coordinate and resting at `[eᵢ]`, the trajectories through the line `v i = 0`
  converge to points of that line.
* `stableSet_mk_single_projectiveMomentFunction_real`: the stable manifold of the minimum `[eᵢ]` is
  the affine open at `i`.
* `unstableSet_mk_single_projectiveMomentFunction_real`: the unstable manifold of the maximum `[eₖ]`
  is the affine open at `k`.
* `notMem_affineOpen_of_mem_stableSet_projectiveMomentFunction_real`,
  `notMem_affineOpen_of_mem_unstableSet_projectiveMomentFunction_real`: the stable manifolds of the
  other critical points lie in the line `v i = 0`, and the unstable manifolds of the other critical
  points in the line `v k = 0`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the Morse complex of the real projective plane).
-/

public section

open Function Set Filter Projectivization
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### Invariant coordinate lines -/

section Reflection

variable {g : ℙ ℝ (Fin 3 → ℝ) → ℝ} {Y : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}

/-- **Trajectories through an invariant coordinate line converge on it.** Let `Y` be a
pseudo-gradient on `ℝℙ²` which commutes with the reflection negating the `i`-th homogeneous
coordinate and which rests at `[eᵢ]`. If a point `z` of the line `v i = 0` lies on the stable
manifold of `m`, then `m` lies on that line too: the flow preserves the fixed points of the
reflection other than its rest point `[eᵢ]`, which form this closed line. -/
theorem notMem_affineOpen_of_mem_stableSet (hY : IsAdaptedPseudoGradient g Y) {i : Fin 3}
    (hi : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) g
      (Projectivization.mk ℝ (Pi.single i 1 : Fin 3 → ℝ) (by simp)) = 0)
    (hYi : ∀ x, mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      ((Pi.mulSingle i (-1) : Fin 3 → ℤˣ) • ·) x (Y x) = Y ((Pi.mulSingle i (-1) : Fin 3 → ℤˣ) • x))
    {z m : ℙ ℝ (Fin 3 → ℝ)} (hz : z ∉ affineOpen i) (hzm : z ∈ hY.flow.stableSet m) :
    m ∉ affineOpen i := by
  set ρ : ℙ ℝ (Fin 3 → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯ ℙ ℝ (Fin 3 → ℝ) :=
    Diffeomorph.constSmul 𝓘(ℝ, Fin 2 → ℝ) ∞ (Pi.mulSingle i (-1) : Fin 3 → ℤˣ)
  have hρ (y : ℙ ℝ (Fin 3 → ℝ)) :
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ρ y (Y y) = Y (ρ y) := by
    rw [Diffeomorph.coe_constSmul]
    exact hYi y
  have hfix : ρ z = z := by
    rw [Diffeomorph.constSmul_apply]
    exact mulSingle_neg_one_smul_eq_of_notMem_affineOpen hz
  -- The flow carries `z` through fixed points of `ρ`, none of which is the rest point `[eᵢ]`.
  have hout (t : ℝ) : hY.flow t z ∈ (affineOpen i)ᶜ := fun hmem ↦ by
    have hσt : ρ (hY.flow t z) = hY.flow t z := by
      rw [← flow_apply_diffeomorph hY hY hρ, hfix]
    rw [Diffeomorph.constSmul_apply] at hσt
    have hq := eq_mk_single_of_mulSingle_neg_one_smul_eq hσt hmem
    have hzi : z = Projectivization.mk ℝ (Pi.single i 1 : Fin 3 → ℝ) (by simp) := by
      rw [← hY.flow_apply_of_mfderiv_eq_zero hi (-t), ← hq, ← Flow.map_add, neg_add_cancel,
        Flow.map_zero_apply]
    exact hz (hzi ▸ (mk_single_mem_affineOpen_iff i i).2 rfl)
  exact (isOpen_affineOpen i).isClosed_compl.mem_of_tendsto (Flow.mem_stableSet.1 hzm)
    (Eventually.of_forall hout)

end Reflection

/-! ### The stable manifold of the minimum -/

/-- Over `Fin 3`, a sum is the sum of its values at three distinct points. -/
private theorem sum_fin_three_eq_add_add {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (F : Fin 3 → ℝ) : ∑ l, F l = F i + F j + F k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> ring

/-- Every element of `Fin 3` is one of three distinct elements. -/
private theorem eq_or_eq_or_eq_of_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (l : Fin 3) : l = i ∨ l = j ∨ l = k := by
  revert i j k l
  decide

variable {w : Fin 3 → ℝ} {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}
  (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
  (hXε : ∀ (ε : Fin 3 → ℤˣ) x,
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ε • ·) x (X x) = X (ε • x))

/-- The coordinate points are critical points of the moment function. -/
private theorem mfderiv_mk_single_eq_zero (l : Fin 3) :
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)) = 0 :=
  mem_criticalPoints_iff_mfderiv_eq_zero.1
    (mk_single_mem_criticalPoints_projectiveMomentFunction (𝕜 := ℝ) w l)

/-- A critical point of the moment function with distinct weights is a coordinate point. -/
private theorem exists_eq_mk_single (hw : Injective w) {c : ℙ ℝ (Fin 3 → ℝ)}
    (hc : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w) c = 0) :
    ∃ l, c = Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp) := by
  have hc' := mem_criticalPoints_iff_mfderiv_eq_zero.2 hc
  rw [criticalPoints_projectiveMomentFunction hw] at hc'
  obtain ⟨l, rfl⟩ := hc'
  exact ⟨l, rfl⟩

/-- The point `[v]` of the line `v i = 0` with `v j = 1` and `v k = s`, for distinct `i`, `j`,
`k`. -/
private noncomputable def linePoint (j k : Fin 3) (hjk : j ≠ k) (s : ℝ) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (Pi.single j 1 + Pi.single k s) fun h ↦ by
    simpa [Pi.single_eq_of_ne hjk] using congrFun h j

private theorem linePoint_notMem_affineOpen {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (s : ℝ) : linePoint j k hjk s ∉ affineOpen i := by
  simp [linePoint, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik]

private theorem linePoint_injective {j k : Fin 3} (hjk : j ≠ k) {s s' : ℝ}
    (h : linePoint j k hjk s = linePoint j k hjk s') : s = s' := by
  rw [linePoint, linePoint, mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have hj := congrFun ha j
  have hk := congrFun ha k
  simp only [Pi.smul_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk,
    Pi.single_eq_of_ne hjk.symm, smul_eq_mul] at hj hk
  simp only [add_zero, mul_one] at hj
  simp only [zero_add, hj, one_mul] at hk
  exact hk.symm

/-- The value of the moment function at `linePoint j k s`. -/
private theorem projectiveMomentFunction_linePoint {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (s : ℝ) :
    projectiveMomentFunction ℝ w (linePoint j k hjk s) = (w j + w k * s ^ 2) / (1 + s ^ 2) := by
  rw [linePoint, projectiveMomentFunction_mk, sum_fin_three_eq_add_add hij hik hjk,
    sum_fin_three_eq_add_add hij hik hjk]
  simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hjk,
    Pi.single_eq_of_ne hjk.symm]

/-- The value of the moment function at the points `linePoint j k (±s)` of the line through `[eⱼ]`
and `[eₖ]` with `s ^ 2 = (c - w j) / (w k - c)` is `c`, for `w j < c < w k`. -/
private theorem projectiveMomentFunction_linePoint_eq {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {c σ : ℝ} (hc : c ∈ Ioo (w j) (w k)) (hσ : σ ^ 2 = (c - w j) / (w k - c)) :
    projectiveMomentFunction ℝ w (linePoint j k hjk σ) = c := by
  rw [projectiveMomentFunction_linePoint hij hik hjk, hσ]
  have hkc : w k - c ≠ 0 := by linarith [hc.2]
  have hden : 1 + (c - w j) / (w k - c) ≠ 0 :=
    (add_pos one_pos (div_pos (by linarith [hc.1]) (by linarith [hc.2]))).ne'
  rw [div_eq_iff hden]
  field_simp
  ring

include hXε in
/-- A point of the line `v i = 0` through `[eₗ]` and `[eₘ]`, at a level strictly between `w l` and
`w m`, lies on a trajectory from `[eₘ]` to `[eₗ]`: the line is invariant in both directions of
time, and the flow decreases the moment function. -/
private theorem linePoint_mem_unstableSet_inter_stableSet (hw : Injective w) {i l m : Fin 3}
    (hli : l ≠ i) (hmi : m ≠ i) (hlm : l ≠ m) {σ : ℝ}
    (hl : w l < projectiveMomentFunction ℝ w (linePoint l m hlm σ))
    (hm : projectiveMomentFunction ℝ w (linePoint l m hlm σ) < w m) :
    linePoint l m hlm σ ∈
      hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single m 1 : Fin 3 → ℝ) (by simp)) ∩
      hX.flow.stableSet (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)) := by
  have hf := isMorse_projectiveMomentFunction (𝕜 := ℝ) hw
  have hout := linePoint_notMem_affineOpen hli.symm hmi.symm hlm σ
  refine ⟨?_, ?_⟩
  · -- Backward, the trajectory converges to a critical point on the line, above the level.
    have hXn := hX.neg hf
    obtain ⟨b, hb, hzb⟩ := hXn.exists_mem_stableSet (linePoint l m hlm σ)
    have hbi := hXn.notMem_affineOpen_of_mem_stableSet
      (mfderiv_neg_eq_zero_iff.2 (mfderiv_mk_single_eq_zero i))
      (fun x ↦ by rw [Pi.neg_apply, Pi.neg_apply, map_neg, hXε]) hout hzb
    obtain ⟨b, rfl⟩ := exists_eq_mk_single hw (mfderiv_neg_eq_zero_iff.1 hb)
    rw [hX.unstableSet_eq_stableSet_neg hf]
    rcases eq_or_eq_or_eq_of_ne hli.symm hmi.symm hlm b with rfl | rfl | rfl
    · exact absurd ((mk_single_mem_affineOpen_iff b b).2 rfl) hbi
    · have hle' := Flow.le_of_mem_stableSet_of_antitone hzb
        hXn.mdifferentiable.continuous.continuousAt (hXn.antitone_flow _)
      simp only [Pi.neg_apply, projectiveMomentFunction_mk_single] at hle'
      linarith
    · exact hzb
  · -- Forward, the trajectory converges to a critical point on the line, below the level.
    obtain ⟨b, hb, hzb⟩ := hX.exists_mem_stableSet (linePoint l m hlm σ)
    have hbi := hX.notMem_affineOpen_of_mem_stableSet (mfderiv_mk_single_eq_zero i) (hXε _) hout
      hzb
    obtain ⟨b, rfl⟩ := exists_eq_mk_single hw hb
    rcases eq_or_eq_or_eq_of_ne hli.symm hmi.symm hlm b with rfl | rfl | rfl
    · exact absurd ((mk_single_mem_affineOpen_iff b b).2 rfl) hbi
    · exact hzb
    · have hle' := Flow.le_of_mem_stableSet_of_antitone hzb
        hX.mdifferentiable.continuous.continuousAt (hX.antitone_flow _)
      rw [projectiveMomentFunction_mk_single] at hle'
      linarith

/-- A point `y ≠ [eₗ]` flowing to a coordinate point `[eₗ]` other than the minimum `[eᵢ]` comes
from a coordinate point `[eₘ]`, with `i`, `l` and `m` distinct. Then `[eₗ]` is the saddle and
`[eₘ]` the maximum, from which every trajectory into `[eₗ]` comes. -/
private theorem exists_mem_unstableSet_of_mem_stableSet_mk_single (hw : Injective w) {i l : Fin 3}
    (hi : ∀ l, l ≠ i → w i < w l) (hli : l ≠ i) {y : ℙ ℝ (Fin 3 → ℝ)}
    (hy : y ∈ hX.flow.stableSet (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)))
    (hyl : y ≠ Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)) :
    ∃ m, m ≠ i ∧ l ≠ m ∧
      y ∈ hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single m 1 : Fin 3 → ℝ) (by simp)) ∧
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)
        (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)) + 1 = 2 ∧
      ∀ z ∈ hX.flow.stableSet (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)),
        z ≠ Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp) →
        z ∈ hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single m 1 : Fin 3 → ℝ) (by simp)) := by
  have hf := isMorse_projectiveMomentFunction (𝕜 := ℝ) hw
  have h := hX.isMorseSmale_projectiveMomentFunction_real hw
  have hsub := subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw
  have hind (l : Fin 3) := manifoldMorseIndex_projectiveMomentFunction (𝕜 := ℝ) w l
  have hle (x : ℙ ℝ (Fin 3 → ℝ)) :
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) x ≤ 2 :=
    manifoldMorseIndex_le_finrank.trans_eq (Module.finrank_fin_fun ℝ)
  obtain ⟨p, hp, hyp⟩ := hX.exists_mem_unstableSet y
  obtain ⟨m, rfl⟩ := exists_eq_mk_single hw hp
  have hml : Projectivization.mk ℝ (Pi.single m 1 : Fin 3 → ℝ) (by simp) ≠
      Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp) := by
    rintro hml
    rw [hml] at hyp
    exact hyl (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hyp, hy⟩)
  -- The index increases from `[eₗ]` to `[eₘ]`; it is at least `1` at `[eₗ]` and `0` at `[eᵢ]`.
  have hlt := h.manifoldMorseIndex_lt hf hml ⟨y, hyp, hy⟩
  have hl1 : 1 ≤ manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)) := by
    rw [hind, Module.finrank_self, one_mul]
    exact (ncard_pos (toFinite _)).2 ⟨i, hi l hli⟩
  have hi0 : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single i 1 : Fin 3 → ℝ) (by simp)) = 0 := by
    rw [hind, Module.finrank_self, one_mul, ncard_eq_zero]
    exact eq_empty_of_forall_notMem fun x (hx : w x < w i) ↦ by
      rcases eq_or_ne x i with rfl | hxi
      · exact lt_irrefl _ hx
      · exact (hi x hxi).not_gt hx
  have hm2 := hle (Projectivization.mk ℝ (Pi.single m 1 : Fin 3 → ℝ) (by simp))
  refine ⟨m, fun h ↦ by rw [h, hi0] at hlt; omega, fun h ↦ hml (by rw [h]), hyp, by omega,
    fun z hz hzl ↦ ?_⟩
  -- Every trajectory into the saddle comes from a critical point of index `2`, the maximum.
  obtain ⟨p', hp', hzp'⟩ := hX.exists_mem_unstableSet z
  have hp'l : p' ≠ Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp) := by
    rintro rfl
    exact hzl (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hzp', hz⟩)
  have hlt' := h.manifoldMorseIndex_lt hf hp'l ⟨z, hzp', hz⟩
  have := hle p'
  rwa [← hsub 2 ⟨hp', by omega⟩ ⟨mfderiv_mk_single_eq_zero m, by omega⟩]

include hXε in
/-- **The stable manifolds of the saddle and of the maximum lie on a line.** Let `[eᵢ]` be the
minimum of the moment function on `ℝℙ²`, for distinct weights, and `X` an adapted pseudo-gradient
commuting with the sign changes. Then every point flowing to another critical point `c` lies on the
line `v i = 0`. -/
theorem notMem_affineOpen_of_mem_stableSet_projectiveMomentFunction_real (hw : Injective w)
    {i : Fin 3} (hi : ∀ l, l ≠ i → w i < w l) {c y : ℙ ℝ (Fin 3 → ℝ)}
    (hc : c ≠ Projectivization.mk ℝ (Pi.single i 1 : Fin 3 → ℝ) (by simp))
    (hy : y ∈ hX.flow.stableSet c) :
    y ∉ affineOpen i := by
  obtain ⟨l, rfl⟩ := exists_eq_mk_single hw (hX.mfderiv_eq_zero_of_mem_stableSet hy)
  have hli : l ≠ i := fun h ↦ hc (by rw [h])
  -- The coordinate point `[eₗ]` itself is off the affine open at `i`.
  by_cases hyl : y = Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)
  · rw [hyl, mk_single_mem_affineOpen_iff]
    exact fun h ↦ hli h.symm
  -- Otherwise `y` lies on a trajectory from the maximum `[eₘ]` to the saddle `[eₗ]`, at a level
  -- `c` strictly between their values.
  obtain ⟨m, hmi, hlm, hyp, hind, hW⟩ :=
    exists_mem_unstableSet_of_mem_stableSet_mk_single hX hw hi hli hy hyl
  have hIoo := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (fun h ↦ hlm (mk_single_injective
    h).symm) ⟨hyp, hy⟩
  rw [projectiveMomentFunction_mk_single, projectiveMomentFunction_mk_single] at hIoo
  set c := projectiveMomentFunction ℝ w y
  -- That level meets these trajectories in exactly two points.
  have hcount := hX.ncard_unstableSet_inter_stableSet_inter_level_eq_two
    (mfderiv_mk_single_eq_zero l) (by rw [Module.finrank_fin_fun]; omega) hW (c := c)
    (by rw [projectiveMomentFunction_mk_single]; exact hIoo.1)
    (by rw [projectiveMomentFunction_mk_single]; exact hIoo.2)
  -- The line `v i = 0` supplies two of them, `linePoint l m (±s)`.
  have hpos : 0 < (c - w l) / (w m - c) := div_pos (by linarith [hIoo.1]) (by linarith [hIoo.2])
  set s := Real.sqrt ((c - w l) / (w m - c))
  have hs : 0 < s := Real.sqrt_pos.2 hpos
  have hs2 : s ^ 2 = (c - w l) / (w m - c) := Real.sq_sqrt hpos.le
  have hmem (σ : ℝ) (hσ : σ ^ 2 = s ^ 2) : linePoint l m hlm σ ∈
      hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single m 1 : Fin 3 → ℝ) (by simp)) ∩
        hX.flow.stableSet (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)) ∩
        {z | projectiveMomentFunction ℝ w z = c} := by
    have hval := projectiveMomentFunction_linePoint_eq hli.symm hmi.symm hlm hIoo (hσ.trans hs2)
    exact ⟨linePoint_mem_unstableSet_inter_stableSet hX hXε hw hli hmi hlm
      (hval ▸ hIoo.1) (hval ▸ hIoo.2), hval⟩
  -- So `y`, a third point of this level, is one of them, and lies on the line.
  by_contra hyi
  have hne (σ : ℝ) : y ≠ linePoint l m hlm σ := fun h ↦
    linePoint_notMem_affineOpen hli.symm hmi.symm hlm σ (h ▸ hyi)
  have hne₃ : linePoint l m hlm s ≠ linePoint l m hlm (-s) := fun h ↦ by
    have := linePoint_injective hlm h
    linarith
  have hsub3 : ({y, linePoint l m hlm s, linePoint l m hlm (-s)} : Set _) ⊆
      hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single m 1 : Fin 3 → ℝ) (by simp)) ∩
        hX.flow.stableSet (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)) ∩
        {z | projectiveMomentFunction ℝ w z = c} := by
    rintro z (rfl | rfl | rfl)
    · exact ⟨⟨hyp, hy⟩, rfl⟩
    · exact hmem s rfl
    · exact hmem (-s) (by ring)
  have h3 := ncard_le_ncard hsub3 (finite_of_ncard_ne_zero (by rw [hcount]; norm_num))
  rw [ncard_insert_of_notMem (by simp [hne s, hne (-s)]), ncard_pair hne₃, hcount] at h3
  omega

include hXε in
/-- **The stable manifold of the minimum of `ℝℙ²` is an affine open.** For distinct weights and an
adapted pseudo-gradient of the moment function on the real projective plane commuting with the sign
changes of the homogeneous coordinates, the stable manifold of the minimum `[eᵢ]` is the affine open
`{[v] | v i ≠ 0}`. -/
theorem stableSet_mk_single_projectiveMomentFunction_real (hw : Injective w) {i : Fin 3}
    (hi : ∀ l, l ≠ i → w i < w l) :
    hX.flow.stableSet (Projectivization.mk ℝ (Pi.single i 1 : Fin 3 → ℝ) (by simp)) =
      affineOpen i := by
  ext y
  constructor
  · intro hy
    by_contra hyi
    exact hX.notMem_affineOpen_of_mem_stableSet (mfderiv_mk_single_eq_zero i) (hXε _) hyi hy
      ((mk_single_mem_affineOpen_iff i i).2 rfl)
  · intro hyi
    obtain ⟨c, hc, hyc⟩ := hX.exists_mem_stableSet y
    by_contra hy
    have hci : c ≠ Projectivization.mk ℝ (Pi.single i 1 : Fin 3 → ℝ) (by simp) := by
      rintro rfl
      exact hy hyc
    exact hX.notMem_affineOpen_of_mem_stableSet_projectiveMomentFunction_real hXε hw hi hci hyc hyi

include hXε in
/-- **The unstable manifold of the maximum of `ℝℙ²` is an affine open.** For distinct weights and
an adapted pseudo-gradient of the moment function on the real projective plane commuting with the
sign changes of the homogeneous coordinates, the unstable manifold of the maximum `[eₖ]` is the
affine open `{[v] | v k ≠ 0}`. -/
theorem unstableSet_mk_single_projectiveMomentFunction_real (hw : Injective w) {k : Fin 3}
    (hk : ∀ l, l ≠ k → w l < w k) :
    hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single k 1 : Fin 3 → ℝ) (by simp)) =
      affineOpen k := by
  -- Reverse the flow: `-X` is adapted to the moment function of `-w`, whose minimum is `[eₖ]`.
  have hf := isMorse_projectiveMomentFunction (𝕜 := ℝ) hw
  have hneg : -projectiveMomentFunction ℝ w = projectiveMomentFunction ℝ (-w) := by
    funext x
    induction x using ind with | h v hv =>
    simp [neg_div, Finset.sum_neg_distrib]
  rw [hX.unstableSet_eq_stableSet_neg hf]
  -- The flow of `-X` only depends on `-X`, so it may be read as adapted to `-w`.
  suffices key : ∀ (g : ℙ ℝ (Fin 3 → ℝ) → ℝ) (hg : IsAdaptedPseudoGradient g (-X)),
      g = projectiveMomentFunction ℝ (-w) →
        hg.flow.stableSet (Projectivization.mk ℝ (Pi.single k 1 : Fin 3 → ℝ) (by simp)) =
          affineOpen k from key _ (hX.neg hf) hneg
  rintro g hg rfl
  exact hg.stableSet_mk_single_projectiveMomentFunction_real
    (fun ε x ↦ by rw [Pi.neg_apply, Pi.neg_apply, map_neg, hXε])
    (fun a b hab ↦ hw (by simpa using hab)) fun l hl ↦ neg_lt_neg (hk l hl)

include hXε in
/-- **The unstable manifolds of the saddle and of the minimum lie on a line.** Let `[eₖ]` be the
maximum of the moment function on `ℝℙ²`, for distinct weights, and `X` an adapted pseudo-gradient
commuting with the sign changes. Then every point coming from another critical point `c` lies on
the line `v k = 0`. -/
theorem notMem_affineOpen_of_mem_unstableSet_projectiveMomentFunction_real (hw : Injective w)
    {k : Fin 3} (hk : ∀ l, l ≠ k → w l < w k) {c y : ℙ ℝ (Fin 3 → ℝ)}
    (hc : c ≠ Projectivization.mk ℝ (Pi.single k 1 : Fin 3 → ℝ) (by simp))
    (hy : y ∈ hX.flow.unstableSet c) :
    y ∉ affineOpen k := by
  rw [← hX.unstableSet_mk_single_projectiveMomentFunction_real hXε hw hk]
  exact fun hyk ↦ hc (Classical.byContradiction fun hne ↦
    disjoint_left.1 (Flow.disjoint_unstableSet hne) hy hyk)

end IsAdaptedPseudoGradient

end TauCeti
