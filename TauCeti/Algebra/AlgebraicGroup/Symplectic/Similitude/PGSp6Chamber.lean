/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# The Weyl chamber of `PGSp₆` in Siegel Levi coordinates

The Siegel Levi `M₃ ≅ GL₃` of `PGSp₆` acts on the three exterior-square vectors
`x₁₂, x₁₃, x₂₃` of the fifteen-dimensional Jordan model `∧²F⁶ ⊗ ν⁻¹`, and this action gives
coordinates on its diagonal torus. In these coordinates a (real) character is a triple
`s = (s₁, s₂, s₃)` and a cocharacter is an integer triple `c`, paired by `∑ cᵢ sᵢ`. This file
records the simple roots and coroots, simple reflections, positive coroots and positive Weyl
chamber of `PGSp₆` written in this coordinate system, following Gan and Savin, who use it to
describe the exponents of Jacquet modules of `PGSp₆`.

The simple coroots are the cocharacters `(1, t, t⁻¹)`, `(t, t⁻¹, 1)` and `(1, t, t)`, that is
the integer triples `(0, 1, -1)`, `(1, -1, 0)` and `(0, 1, 1)`. The corresponding simple roots
are `(0, 1, -1)`, `(1, -1, 0)` and `(-1, 1, 1)`, and the simple reflections on characters are
`s ↦ s - ⟨s, αⱼ∨⟩ αⱼ`: the first two exchange adjacent coordinates, and the third is
`(s₁, s₂, s₃) ↦ (s₁ + s₂ + s₃, -s₃, -s₂)`. They are orthogonal for the invariant quadratic form
`∑ sᵢ² + (∑ sᵢ)²` on characters. This form replaces the expression `∑ sᵢ² - (∑ sᵢ)²/4` printed
in Gan and Savin's §9, which the third reflection does not preserve. The nine positive coroots
are `sᵢ - sⱼ` and `sᵢ + sⱼ` for `i < j`, and `sᵢ + ∑ⱼ sⱼ`; a real character is strictly positive
on all of them exactly when `s₁ > s₂ > |s₃|`, which is therefore the open positive Weyl chamber.

Characters and cocharacters are kept apart: the reflections act on characters with coefficients
in an arbitrary commutative ring `R`, and by the transposed reflections on integral
cocharacters. Their positive coroots form an explicit `Finset`, so the combinatorics of the
coroots is decided by computation.

## Main declarations

* `TauCeti.PGSp6.simpleCoroot`, `TauCeti.PGSp6.simpleRoot`: the simple coroots and roots.
* `TauCeti.PGSp6.pairing`: the linear form on characters given by a cocharacter, additive in
  the cocharacter (`TauCeti.PGSp6.pairing_add`, `TauCeti.PGSp6.pairing_sum`).
* `TauCeti.PGSp6.simpleReflection`: the simple reflections on characters, involutions
  (`TauCeti.PGSp6.simpleReflection_simpleReflection`) given by the explicit formulas
  `TauCeti.PGSp6.simpleReflection_zero_apply`, `TauCeti.PGSp6.simpleReflection_one_apply` and
  `TauCeti.PGSp6.simpleReflection_two_apply`.
* `TauCeti.PGSp6.invariantForm`: the quadratic form `∑ sᵢ² + (∑ sᵢ)²`, preserved by every simple
  reflection (`TauCeti.PGSp6.invariantForm_simpleReflection`).
* `TauCeti.PGSp6.simpleCoreflection`: the transposed reflections on cocharacters, with
  `TauCeti.PGSp6.pairing_simpleCoreflection`.
* `TauCeti.PGSp6.positiveCoroots`: the nine positive coroots, listed by
  `TauCeti.PGSp6.mem_positiveCoroots`, natural combinations of the simple coroots
  (`TauCeti.PGSp6.exists_eq_sum_nsmul_simpleCoroot`).
  `TauCeti.PGSp6.image_simpleCoreflection_erase_simpleCoroot` says that a simple reflection
  permutes the positive coroots other than its own, which it negates.
* `TauCeti.PGSp6.rootHyperplanes`: the root hyperplanes of the nine positive coroots
  (`TauCeti.PGSp6.mem_rootHyperplanes`), permuted by every simple reflection
  (`TauCeti.PGSp6.image_map_simpleReflection_rootHyperplanes`).
* `TauCeti.PGSp6.forall_pos_pairing_positiveCoroots_iff`: strict positivity on all positive
  coroots is equivalent to `s₁ > s₂ > |s₃|`.

## References

* W. T. Gan and G. Savin, *Howe duality and dichotomy for exceptional theta correspondences*,
  arXiv:2102.00372v1, §9 (the group `PGSp₆`, its Siegel parabolic and its Weyl chamber).
-/

public section

namespace TauCeti.PGSp6

/-! ### Simple roots and coroots -/

/-- The simple coroots of `PGSp₆` in Siegel Levi coordinates: the cocharacters `(1, t, t⁻¹)`,
`(t, t⁻¹, 1)` and `(1, t, t)`, written as integer exponent triples. -/
def simpleCoroot : Fin 3 → Fin 3 → ℤ := ![![0, 1, -1], ![1, -1, 0], ![0, 1, 1]]

/-- The simple roots of `PGSp₆` in Siegel Levi coordinates: the characters `(0, 1, -1)`,
`(1, -1, 0)` and `(-1, 1, 1)`, each pairing to `2` with the corresponding simple coroot. -/
def simpleRoot : Fin 3 → Fin 3 → ℤ := ![![0, 1, -1], ![1, -1, 0], ![-1, 1, 1]]

@[simp]
theorem simpleCoroot_zero : simpleCoroot 0 = ![0, 1, -1] := (rfl)

@[simp]
theorem simpleCoroot_one : simpleCoroot 1 = ![1, -1, 0] := (rfl)

@[simp]
theorem simpleCoroot_two : simpleCoroot 2 = ![0, 1, 1] := (rfl)

@[simp]
theorem simpleRoot_zero : simpleRoot 0 = ![0, 1, -1] := (rfl)

@[simp]
theorem simpleRoot_one : simpleRoot 1 = ![1, -1, 0] := (rfl)

@[simp]
theorem simpleRoot_two : simpleRoot 2 = ![-1, 1, 1] := (rfl)

/-- Each simple root pairs to `2` with its simple coroot. -/
theorem simpleRoot_dotProduct_simpleCoroot (j : Fin 3) :
    simpleRoot j ⬝ᵥ simpleCoroot j = 2 := by
  fin_cases j <;> decide

/-! ### The pairing of cocharacters with characters -/

variable {R : Type*} [CommRing R]

/-- The linear form `s ↦ ∑ cᵢ sᵢ` on characters with coefficients in `R` given by an integral
cocharacter `c`. -/
def pairing (c : Fin 3 → ℤ) : Module.Dual R (Fin 3 → R) :=
  dotProductEquiv R (Fin 3) fun i ↦ (c i : R)

theorem pairing_apply (c : Fin 3 → ℤ) (s : Fin 3 → R) :
    pairing c s = (c 0 : R) * s 0 + c 1 * s 1 + c 2 * s 2 := by
  simp [pairing, dotProduct, Fin.sum_univ_three]

@[simp]
theorem pairing_zero : pairing (R := R) 0 = 0 := by
  ext s; simp [pairing_apply]

@[simp]
theorem pairing_add (c d : Fin 3 → ℤ) : pairing (R := R) (c + d) = pairing c + pairing d := by
  ext s; simp [pairing_apply]; ring

@[simp]
theorem pairing_neg (c : Fin 3 → ℤ) : pairing (R := R) (-c) = -pairing c := by
  ext s; simp [pairing_apply]; ring

@[simp]
theorem pairing_sub (c d : Fin 3 → ℤ) : pairing (R := R) (c - d) = pairing c - pairing d := by
  ext s; simp [pairing_apply]; ring

theorem pairing_zsmul (n : ℤ) (c : Fin 3 → ℤ) : pairing (R := R) (n • c) = n • pairing c := by
  ext s; simp [pairing_apply, zsmul_eq_mul]; ring

theorem pairing_nsmul (n : ℕ) (c : Fin 3 → ℤ) : pairing (R := R) (n • c) = n • pairing c := by
  ext s; simp [pairing_apply, nsmul_eq_mul]; ring

@[simp]
theorem pairing_sum {ι : Type*} (t : Finset ι) (c : ι → Fin 3 → ℤ) :
    pairing (R := R) (∑ i ∈ t, c i) = ∑ i ∈ t, pairing (c i) :=
  map_sum (AddMonoidHom.mk' pairing pairing_add) c t

@[simp]
theorem pairing_vecCons (a b d : ℤ) (s : Fin 3 → R) :
    pairing ![a, b, d] s = a * s 0 + b * s 1 + d * s 2 :=
  pairing_apply _ _

/-! ### Simple reflections on characters -/

theorem pairing_simpleCoroot_simpleRoot (j : Fin 3) :
    pairing (simpleCoroot j) (fun i ↦ (simpleRoot j i : R)) = 2 := by
  fin_cases j <;> norm_num [pairing_apply]

/-- The simple reflection `s ↦ s - ⟨s, αⱼ∨⟩ αⱼ` on characters with coefficients in `R`. -/
def simpleReflection (j : Fin 3) : (Fin 3 → R) ≃ₗ[R] (Fin 3 → R) :=
  Module.reflection (pairing_simpleCoroot_simpleRoot j)

theorem simpleReflection_apply (j : Fin 3) (s : Fin 3 → R) :
    simpleReflection j s = s - pairing (simpleCoroot j) s • fun i ↦ (simpleRoot j i : R) :=
  Module.reflection_apply _ _

/-- The first simple reflection exchanges `s₂` and `s₃`. -/
@[simp]
theorem simpleReflection_zero_apply (s : Fin 3 → R) :
    simpleReflection 0 s = ![s 0, s 2, s 1] := by
  ext i; fin_cases i <;> simp [simpleReflection_apply]

/-- The second simple reflection exchanges `s₁` and `s₂`. -/
@[simp]
theorem simpleReflection_one_apply (s : Fin 3 → R) :
    simpleReflection 1 s = ![s 1, s 0, s 2] := by
  ext i; fin_cases i <;> simp [simpleReflection_apply]

/-- The third simple reflection sends `(s₁, s₂, s₃)` to `(s₁ + s₂ + s₃, -s₃, -s₂)`. -/
@[simp]
theorem simpleReflection_two_apply (s : Fin 3 → R) :
    simpleReflection 2 s = ![s 0 + s 1 + s 2, -s 2, -s 1] := by
  ext i; fin_cases i <;> simp [simpleReflection_apply]
  ring

@[simp]
theorem simpleReflection_simpleReflection (j : Fin 3) (s : Fin 3 → R) :
    simpleReflection j (simpleReflection j s) = s :=
  Module.involutive_reflection _ s

theorem involutive_simpleReflection (j : Fin 3) :
    Function.Involutive (simpleReflection (R := R) j) :=
  simpleReflection_simpleReflection j

@[simp]
theorem simpleReflection_symm (j : Fin 3) :
    (simpleReflection (R := R) j).symm = simpleReflection j :=
  Module.reflection_symm _

/-- A simple reflection negates its own simple root. -/
@[simp]
theorem simpleReflection_simpleRoot (j : Fin 3) :
    simpleReflection j (fun i ↦ (simpleRoot j i : R)) = -fun i ↦ (simpleRoot j i : R) :=
  Module.reflection_apply_self _

/-! ### The invariant quadratic form -/

/-- The quadratic form `∑ sᵢ² + (∑ sᵢ)²` on characters. -/
def invariantForm : QuadraticForm R (Fin 3 → R) :=
  QuadraticMap.weightedSumSquares R (1 : Fin 3 → R) +
    QuadraticMap.sq.comp (dotProductEquiv R (Fin 3) 1)

theorem invariantForm_apply (s : Fin 3 → R) :
    invariantForm s = s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + (s 0 + s 1 + s 2) ^ 2 := by
  simp [invariantForm, dotProduct, Fin.sum_univ_three]; ring

/-- The polar form of `invariantForm` against a simple root is a multiple of the simple coroot.
When `2` is not a zero divisor in `R`, this makes each simple reflection the orthogonal
reflection in its simple root; that every simple reflection preserves the form holds over any `R`
(`invariantForm_simpleReflection`). -/
theorem polar_invariantForm_simpleRoot (j : Fin 3) (s : Fin 3 → R) :
    QuadraticMap.polar invariantForm (fun i ↦ (simpleRoot j i : R)) s =
      invariantForm (fun i ↦ (simpleRoot j i : R)) * pairing (simpleCoroot j) s := by
  fin_cases j <;> simp [QuadraticMap.polar, invariantForm_apply, pairing_apply] <;> ring

/-- Every simple reflection preserves the invariant form `∑ sᵢ² + (∑ sᵢ)²`. -/
@[simp]
theorem invariantForm_simpleReflection (j : Fin 3) (s : Fin 3 → R) :
    invariantForm (simpleReflection j s) = invariantForm s := by
  fin_cases j <;> simp [invariantForm_apply] <;> ring

/-! ### Simple reflections on cocharacters -/

/-- The simple reflection `c ↦ c - ⟨αⱼ, c⟩ αⱼ∨` on integral cocharacters, the transpose of
`simpleReflection`. -/
def simpleCoreflection (j : Fin 3) : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ) :=
  Module.reflection (f := dotProductEquiv ℤ (Fin 3) (simpleRoot j))
    (simpleRoot_dotProduct_simpleCoroot j)

theorem simpleCoreflection_apply (j : Fin 3) (c : Fin 3 → ℤ) :
    simpleCoreflection j c = c - (simpleRoot j ⬝ᵥ c) • simpleCoroot j :=
  Module.reflection_apply _ _

@[simp]
theorem simpleCoreflection_zero_apply (c : Fin 3 → ℤ) :
    simpleCoreflection 0 c = ![c 0, c 2, c 1] := by
  ext i; fin_cases i <;> simp [simpleCoreflection_apply, dotProduct, Fin.sum_univ_three]

@[simp]
theorem simpleCoreflection_one_apply (c : Fin 3 → ℤ) :
    simpleCoreflection 1 c = ![c 1, c 0, c 2] := by
  ext i; fin_cases i <;> simp [simpleCoreflection_apply, dotProduct, Fin.sum_univ_three]

@[simp]
theorem simpleCoreflection_two_apply (c : Fin 3 → ℤ) :
    simpleCoreflection 2 c = ![c 0, c 0 - c 2, c 0 - c 1] := by
  ext i; fin_cases i <;> simp [simpleCoreflection_apply, dotProduct, Fin.sum_univ_three] <;> ring

@[simp]
theorem simpleCoreflection_simpleCoreflection (j : Fin 3) (c : Fin 3 → ℤ) :
    simpleCoreflection j (simpleCoreflection j c) = c :=
  Module.involutive_reflection _ c

theorem involutive_simpleCoreflection (j : Fin 3) : Function.Involutive (simpleCoreflection j) :=
  simpleCoreflection_simpleCoreflection j

@[simp]
theorem simpleCoreflection_symm (j : Fin 3) : (simpleCoreflection j).symm = simpleCoreflection j :=
  Module.reflection_symm _

@[simp]
theorem simpleCoreflection_simpleCoroot (j : Fin 3) :
    simpleCoreflection j (simpleCoroot j) = -simpleCoroot j :=
  Module.reflection_apply_self _

/-- The reflection of a cocharacter is the transpose of the reflection of characters. -/
theorem pairing_simpleCoreflection (j : Fin 3) (c : Fin 3 → ℤ) (s : Fin 3 → R) :
    pairing (simpleCoreflection j c) s = pairing c (simpleReflection j s) := by
  fin_cases j <;> simp [pairing_apply] <;> ring

/-! ### Positive coroots and root hyperplanes -/

/-- The nine positive coroots of `PGSp₆`: the forms `sᵢ - sⱼ` and `sᵢ + sⱼ` for `i < j`, and the
forms `sᵢ + ∑ⱼ sⱼ`. -/
def positiveCoroots : Finset (Fin 3 → ℤ) :=
  {![1, -1, 0], ![1, 0, -1], ![0, 1, -1], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1],
    ![2, 1, 1], ![1, 2, 1], ![1, 1, 2]}

/-- The nine positive coroots, listed explicitly. -/
@[simp]
theorem mem_positiveCoroots {c : Fin 3 → ℤ} :
    c ∈ positiveCoroots ↔ c = ![1, -1, 0] ∨ c = ![1, 0, -1] ∨ c = ![0, 1, -1] ∨
      c = ![1, 1, 0] ∨ c = ![1, 0, 1] ∨ c = ![0, 1, 1] ∨ c = ![2, 1, 1] ∨ c = ![1, 2, 1] ∨
      c = ![1, 1, 2] := by
  simp only [positiveCoroots, Finset.mem_insert, Finset.mem_singleton]

theorem card_positiveCoroots : positiveCoroots.card = 9 := by
  decide

/-- Every positive coroot is a combination of the simple coroots with natural coefficients. -/
theorem exists_eq_sum_nsmul_simpleCoroot {c : Fin 3 → ℤ} (hc : c ∈ positiveCoroots) :
    ∃ n : Fin 3 → ℕ, c = ∑ j, n j • simpleCoroot j := by
  rw [mem_positiveCoroots] at hc
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hc
  · exact ⟨![0, 1, 0], by decide⟩
  · exact ⟨![1, 1, 0], by decide⟩
  · exact ⟨![1, 0, 0], by decide⟩
  · exact ⟨![1, 1, 1], by decide⟩
  · exact ⟨![0, 1, 1], by decide⟩
  · exact ⟨![0, 0, 1], by decide⟩
  · exact ⟨![1, 2, 2], by decide⟩
  · exact ⟨![1, 1, 2], by decide⟩
  · exact ⟨![0, 1, 2], by decide⟩

theorem simpleCoroot_mem_positiveCoroots (j : Fin 3) : simpleCoroot j ∈ positiveCoroots := by
  fin_cases j <;> decide

/-- A simple reflection permutes the positive coroots other than its own simple coroot. -/
theorem image_simpleCoreflection_erase_simpleCoroot (j : Fin 3) :
    (positiveCoroots.erase (simpleCoroot j)).image (simpleCoreflection j) =
      positiveCoroots.erase (simpleCoroot j) := by
  match j with
  | 0 => rw [show ⇑(simpleCoreflection 0) = _ from funext simpleCoreflection_zero_apply]; decide
  | 1 => rw [show ⇑(simpleCoreflection 1) = _ from funext simpleCoreflection_one_apply]; decide
  | 2 => rw [show ⇑(simpleCoreflection 2) = _ from funext simpleCoreflection_two_apply]; decide

theorem simpleCoreflection_mem_positiveCoroots {j : Fin 3} {c : Fin 3 → ℤ}
    (hc : c ∈ positiveCoroots) (hcj : c ≠ simpleCoroot j) :
    simpleCoreflection j c ∈ positiveCoroots := by
  have h := image_simpleCoreflection_erase_simpleCoroot j ▸
    Finset.mem_image_of_mem (simpleCoreflection j) (Finset.mem_erase.2 ⟨hcj, hc⟩)
  exact Finset.mem_of_mem_erase h

/-- The kernel of the pairing with a cocharacter: the root hyperplane of a coroot. -/
def rootHyperplane (c : Fin 3 → ℤ) : Submodule R (Fin 3 → R) := LinearMap.ker (pairing c)

@[simp]
theorem mem_rootHyperplane {c : Fin 3 → ℤ} {s : Fin 3 → R} :
    s ∈ rootHyperplane c ↔ pairing c s = 0 :=
  LinearMap.mem_ker

@[simp]
theorem rootHyperplane_neg (c : Fin 3 → ℤ) :
    rootHyperplane (R := R) (-c) = rootHyperplane c := by
  ext s; simp

theorem map_simpleReflection_rootHyperplane (j : Fin 3) (c : Fin 3 → ℤ) :
    (rootHyperplane c).map (simpleReflection (R := R) j).toLinearMap =
      rootHyperplane (simpleCoreflection j c) := by
  ext s
  rw [Submodule.mem_map_equiv, simpleReflection_symm, mem_rootHyperplane, mem_rootHyperplane,
    pairing_simpleCoreflection]

/-- The root hyperplanes of the nine positive coroots: `sᵢ - sⱼ = 0` and `sᵢ + sⱼ = 0` for
`i < j`, and `sᵢ + ∑ⱼ sⱼ = 0`. Over a ring of characteristic `2` some of them coincide. -/
def rootHyperplanes : Set (Submodule R (Fin 3 → R)) :=
  rootHyperplane '' positiveCoroots

@[simp]
theorem mem_rootHyperplanes {H : Submodule R (Fin 3 → R)} :
    H ∈ rootHyperplanes ↔ ∃ c ∈ positiveCoroots, rootHyperplane c = H :=
  Iff.rfl

/-- Every simple reflection permutes the root hyperplanes of the nine positive coroots. -/
theorem image_map_simpleReflection_rootHyperplanes (j : Fin 3) :
    (·.map (simpleReflection (R := R) j).toLinearMap) '' rootHyperplanes = rootHyperplanes := by
  have key : ∀ c ∈ positiveCoroots,
      (rootHyperplane c).map (simpleReflection (R := R) j).toLinearMap ∈
        rootHyperplanes := by
    intro c hc
    rw [map_simpleReflection_rootHyperplane]
    by_cases hcj : c = simpleCoroot j
    · subst hcj
      rw [simpleCoreflection_simpleCoroot, rootHyperplane_neg]
      exact Set.mem_image_of_mem _ hc
    · exact Set.mem_image_of_mem _ (simpleCoreflection_mem_positiveCoroots hc hcj)
  refine Set.Subset.antisymm ?_ fun H hH ↦ ?_
  · rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact key c hc
  · obtain ⟨c, hc, rfl⟩ := hH
    refine ⟨_, key c hc, ?_⟩
    ext s
    simp [Submodule.mem_map_equiv]

/-! ### The positive Weyl chamber -/

section Chamber

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- A character is strictly positive on the three simple coroots exactly when
`s₁ > s₂ > |s₃|`. -/
theorem forall_pos_pairing_simpleCoroot_iff (s : Fin 3 → R) :
    (∀ j, 0 < pairing (simpleCoroot j) s) ↔ s 1 < s 0 ∧ |s 2| < s 1 := by
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, abs_lt]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, simpleCoroot_zero, simpleCoroot_one,
    simpleCoroot_two, pairing_vecCons]
  push_cast
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A character is strictly positive on all nine positive coroots exactly when it is strictly
positive on the three simple coroots. -/
theorem forall_pos_pairing_positiveCoroots_iff_simpleCoroot (s : Fin 3 → R) :
    (∀ c ∈ positiveCoroots, 0 < pairing c s) ↔ ∀ j, 0 < pairing (simpleCoroot j) s :=
  ⟨fun h j ↦ h _ (simpleCoroot_mem_positiveCoroots j), fun h ↦ by
    rw [forall_pos_pairing_simpleCoroot_iff, abs_lt] at h
    obtain ⟨h₀, h₁, h₂⟩ := h
    simp only [mem_positiveCoroots, forall_eq_or_imp,
      forall_eq, pairing_vecCons]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith⟩

/-- **The positive Weyl chamber of `PGSp₆`.** A character is strictly positive on all nine
positive coroots exactly when `s₁ > s₂ > |s₃|`. -/
theorem forall_pos_pairing_positiveCoroots_iff (s : Fin 3 → R) :
    (∀ c ∈ positiveCoroots, 0 < pairing c s) ↔ s 1 < s 0 ∧ |s 2| < s 1 := by
  rw [forall_pos_pairing_positiveCoroots_iff_simpleCoroot, forall_pos_pairing_simpleCoroot_iff]

end Chamber

end TauCeti.PGSp6
