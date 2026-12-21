/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.RingTheory.GlobalDimension.Weak

import TauCeti.LinearAlgebra.Matrix.UpperTriangular.OffDiagonalIdeal
import TauCeti.RingTheory.GlobalDimension.Noetherian
import TauCeti.RingTheory.Idempotents.Projective
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Tests: Small's triangular ring

Let `D` be a commutative ring with a ring map to a field `K` (an `Algebra D K`), typically a
subring of `K`. **Small's triangular ring** `TauCeti.SmallTriangular D K` is the ring
`[[D, K], [0, K]]` of upper triangular `2 × 2` matrices over `K` whose top left entry lies in the
image of `D`. For `D = ℤ` and
`K = ℚ` it is L. Small's example `[[ℤ, ℚ], [0, ℚ]]` of a ring whose left and right global
dimensions differ.

Right modules over the ring are modules over its opposite ring. This file proves:

* the ring is never von Neumann regular
  (`TauCeti.SmallTriangular.not_isVonNeumannRegularRing`);
* when `D` is a principal ideal ring, every right ideal is projective
  (`TauCeti.SmallTriangular.projective_rightIdeal`), so the right global dimension is `1`
  (`TauCeti.SmallTriangular.globalDimension_mulOpposite_eq_one`): the ring is right hereditary.
  Its weak global dimension is `1` (`TauCeti.SmallTriangular.weakGlobalDimension_eq_one`), and it
  is right Noetherian (`TauCeti.SmallTriangular.isNoetherianRing_mulOpposite`).
* when `D` is a Dedekind domain, every left ideal has projective dimension at most `1`
  (`TauCeti.SmallTriangular.hasProjectiveDimensionLE_ideal`), so the left global dimension is at
  most `2` (`TauCeti.SmallTriangular.globalDimension_le_two`).

When moreover `D` is not a field (with `algebraMap D K` injective):

* the left ideal `[[0, K], [0, 0]]` is not projective
  (`TauCeti.SmallTriangular.not_projective_topRightIdeal`), so the left global dimension exceeds
  `1` (`TauCeti.SmallTriangular.one_lt_globalDimension`): the ring is not left hereditary;
* if `D` is also a Dedekind domain, the left global dimension is exactly `2`
  (`TauCeti.SmallTriangular.globalDimension_eq_two`);
* the ring is not left Noetherian (`TauCeti.SmallTriangular.not_isNoetherianRing`).

So the equality of the global and weak global dimensions holds on the right, as it must over a
right Noetherian ring (`TauCeti.globalDimension_eq_weakGlobalDimension`, Auslander's theorem), and
fails on the left. The left non-Noetherianity is deduced from this failure and Auslander's
theorem.

## Proofs

Write `e₀ = [[1, 0], [0, 0]]`, `e₁ = [[0, 0], [0, 1]]` and `u = [[0, 1], [0, 0]]`. A right ideal
`I` containing an element with nonzero bottom right entry contains an idempotent `g` with
`e₁ g = e₁`, and `x ↦ (x - g x, g x)` splits `I` into `g T` and the right ideal `N` of elements of
`I` with vanishing bottom right entry. The top left entries of `N` form an ideal `(d)` of `D`. If
`d` maps to `0` in `K`, then `N` is `0` or `u T ≅ e₁ T`; otherwise `N = [[d, 0], [0, 0]] T ≅ e₀ T`.
These are all projective.

For left ideals, write `ε : T → D'` for the top left entry, a ring homomorphism onto the image
`D'` of `D` in `K`, split by `r ↦ [[r, 0], [0, 0]]`; so `D'` is a projective left `T`-module. A
left ideal `I` containing an element with nonzero bottom right entry contains `e₁`, and then
`x - x e₁` has vanishing bottom right entry for every `x ∈ I`; otherwise every element of `I` has
vanishing bottom right entry. Taking `g = e₁` or `g = 0` accordingly, the map
`(v, y) ↦ ∑ [[v x, 0], [0, 0]] x + y` from the projective module `(I →₀ D') × T g` onto `I` has a
kernel embedding into `I →₀ D'` by the first projection. Its image is a left submodule on which
`T` acts through `ε`, hence a submodule of a free module over `D'`, which is a Dedekind domain
(isomorphic to `D` or to a field).
It is projective over `D'`, so over `T` (`Module.Projective.trans`). Thus `I` has projective
dimension at most `1`, and every cyclic module `T ⧸ I` has projective dimension at most `2`.

The left ideal `L = [[0, K], [0, 0]]` is the module `K` with `T` acting through its top left entry.
Since `K` is divisible by the nonzero elements of `D`, every `T`-linear map `L → T` has values with
zero top left entry, so by the dual basis lemma a projective `L` would be annihilated by those
values, hence zero. Lam phrases this as the reduction of `L` modulo the kernel of `T → D` being
the module `K`, which is not projective over `D`.

## References

* L. W. Small, *An example in Noetherian rings*, Proc. Nat. Acad. Sci. U.S.A. 54 (1965),
  1035–1036.
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §2F, Small's Example (2.33), pp. 46–47, and Example (5.62b), p. 185. Lam works with right
  modules, so Lam's right global dimension is the global dimension of the opposite ring here;
  (5.62b) records that the left global dimension of `[[ℤ, ℚ], [0, ℚ]]` is `2` and its right
  global dimension is `1`.
-/

public section

open MulOpposite Submodule

namespace TauCeti

universe u v

variable (D : Type*) [CommRing D] (K : Type u) [Field K] [Algebra D K]

/-- The subring of `2 × 2` matrices `[[a, b], [0, c]]` over a field `K` whose top left entry `a`
lies in the image of `D`. -/
def smallTriangularSubring : Subring (Matrix (Fin 2) (Fin 2) K) where
  carrier := {x | x.BlockTriangular id ∧ x 0 0 ∈ (algebraMap D K).range}
  mul_mem' := by
    rintro x y ⟨hx, a, ha⟩ ⟨hy, b, hb⟩
    have hy₁₀ : y 1 0 = 0 := hy Fin.zero_lt_one
    exact ⟨hx.mul hy, a * b, by simp [Matrix.mul_apply, hy₁₀, ha, hb]⟩
  one_mem' := ⟨Matrix.blockTriangular_one, by simp⟩
  add_mem' hx hy := ⟨hx.1.add hy.1, add_mem hx.2 hy.2⟩
  zero_mem' := ⟨.zero, zero_mem _⟩
  neg_mem' hx := ⟨hx.1.neg, neg_mem hx.2⟩

/-- Membership in `TauCeti.smallTriangularSubring`: the bottom left entry vanishes and the top left
entry lies in the image of `D`. -/
@[simp]
theorem mem_smallTriangularSubring {x : Matrix (Fin 2) (Fin 2) K} :
    x ∈ smallTriangularSubring D K ↔ x 1 0 = 0 ∧ x 0 0 ∈ (algebraMap D K).range :=
  and_congr_left' ⟨fun h ↦ h Fin.zero_lt_one, fun h i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- **Small's triangular ring** `[[D, K], [0, K]]`: the upper triangular `2 × 2` matrices over
the field `K` whose top left entry lies in the image of `D`. For `D = ℤ` and `K = ℚ` it is right
hereditary but not left hereditary. -/
abbrev SmallTriangular : Type u :=
  smallTriangularSubring D K

namespace SmallTriangular

variable {D K}

instance [Small.{v} K] : Small.{v} (SmallTriangular D K) :=
  small_of_injective (f := fun x : SmallTriangular D K ↦ Matrix.of.symm x.val)
    (Matrix.of.symm.injective.comp Subtype.val_injective)

/-- The bottom left entry of an element of Small's triangular ring vanishes. -/
@[simp]
theorem val_one_zero (x : SmallTriangular D K) : x.val 1 0 = 0 :=
  -- The scalars of the algebra of upper triangular matrices play no role here, so we take `ℤ`.
  UpperTriangularTwo.apply_one_zero (R := ℤ)
    ⟨x.val, Matrix.mem_blockTriangularSubalgebra.2 x.property.1⟩

/-- The top left entry of an element of Small's triangular ring lies in the image of `D`. -/
theorem exists_algebraMap_eq_val_zero_zero (x : SmallTriangular D K) :
    ∃ a : D, algebraMap D K a = x.val 0 0 :=
  x.property.2

/-- An element of Small's triangular ring is determined by its three possibly nonzero entries. -/
@[ext]
theorem ext {x y : SmallTriangular D K} (h₀₀ : x.val 0 0 = y.val 0 0)
    (h₀₁ : x.val 0 1 = y.val 0 1) (h₁₁ : x.val 1 1 = y.val 1 1) : x = y := by
  -- As in `val_one_zero`, the choice of the scalars `ℤ` is immaterial.
  have h := UpperTriangularTwo.ext (R := ℤ)
    (x := ⟨x.val, Matrix.mem_blockTriangularSubalgebra.2 x.property.1⟩)
    (y := ⟨y.val, Matrix.mem_blockTriangularSubalgebra.2 y.property.1⟩) h₀₀ h₀₁ h₁₁
  exact Subtype.ext (Subtype.mk.inj h)

/-- The top left entry of a product `x M`. -/
@[simp]
theorem val_mul_zero_zero (x : SmallTriangular D K) (M : Matrix (Fin 2) (Fin 2) K) :
    (x.val * M) 0 0 = x.val 0 0 * M 0 0 + x.val 0 1 * M 1 0 := by
  simp [Matrix.mul_apply]

/-- The top right entry of a product `x M`. -/
@[simp]
theorem val_mul_zero_one (x : SmallTriangular D K) (M : Matrix (Fin 2) (Fin 2) K) :
    (x.val * M) 0 1 = x.val 0 0 * M 0 1 + x.val 0 1 * M 1 1 := by
  simp [Matrix.mul_apply]

/-- The bottom left entry of a product `x M`. -/
@[simp]
theorem val_mul_one_zero (x : SmallTriangular D K) (M : Matrix (Fin 2) (Fin 2) K) :
    (x.val * M) 1 0 = x.val 1 1 * M 1 0 := by
  simp [Matrix.mul_apply]

/-- The bottom right entry of a product `x M`. -/
@[simp]
theorem val_mul_one_one (x : SmallTriangular D K) (M : Matrix (Fin 2) (Fin 2) K) :
    (x.val * M) 1 1 = x.val 1 1 * M 1 1 := by
  simp [Matrix.mul_apply]

/-- The element `[[a, b], [0, c]]` of Small's triangular ring. -/
def mk (a : D) (b c : K) : SmallTriangular D K :=
  ⟨!![algebraMap D K a, b; 0, c],
    (mem_smallTriangularSubring D K).2 ⟨by simp, a, by simp⟩⟩

/-- The top left entry of `mk a b c`. -/
@[simp]
theorem val_mk_zero_zero (a : D) (b c : K) : (mk a b c).val 0 0 = algebraMap D K a := by
  simp [mk]

/-- The top right entry of `mk a b c`. -/
@[simp]
theorem val_mk_zero_one (a : D) (b c : K) : (mk a b c).val 0 1 = b := by
  simp [mk]

/-- The bottom right entry of `mk a b c`. -/
@[simp]
theorem val_mk_one_one (a : D) (b c : K) : (mk a b c).val 1 1 = c := by
  simp [mk]

/-! ### Right ideals -/

section RightIdeal

/-- The right ideal of elements with vanishing bottom right entry. -/
private def rowZero : Submodule (SmallTriangular D K)ᵐᵒᵖ (SmallTriangular D K) where
  carrier := {x | x.val 1 1 = 0}
  add_mem' {x y} hx hy := by simp_all
  zero_mem' := by simp
  smul_mem' c x hx := by simp_all [smul_eq_mul_unop]

/-- Membership in `rowZero`. -/
private theorem mem_rowZero {x : SmallTriangular D K} : x ∈ rowZero ↔ x.val 1 1 = 0 :=
  Iff.rfl

/-- Every right ideal `I` contains an idempotent `g` such that `x - g x` has vanishing bottom
right entry for all `x ∈ I`. -/
private theorem exists_isIdempotentElem_sub_mul_mem
    (I : Submodule (SmallTriangular D K)ᵐᵒᵖ (SmallTriangular D K)) :
    ∃ g ∈ I, IsIdempotentElem g ∧ ∀ x ∈ I, x - g * x ∈ I ⊓ rowZero := by
  by_cases h : ∃ x ∈ I, x.val 1 1 ≠ 0
  · obtain ⟨x, hx, hx1⟩ := h
    -- `g = x [[0, 0], [0, x₁₁⁻¹]]` has bottom right entry `1`.
    have hgI (y : SmallTriangular D K) : x * mk 0 0 (x.val 1 1)⁻¹ * y ∈ I := by
      rw [mul_assoc, ← op_smul_eq_mul]
      exact I.smul_mem _ hx
    generalize hg : x * mk 0 0 (x.val 1 1)⁻¹ = g at hgI
    have h00 : g.val 0 0 = 0 := by simp [← hg]
    have h11 : g.val 1 1 = 1 := by simp [← hg, hx1]
    refine ⟨g, by simpa using hgI 1, ext ?_ ?_ ?_, fun y hy ↦ ⟨I.sub_mem hy (hgI y), ?_⟩⟩ <;>
      simp [mem_rowZero, h00, h11]
  · push Not at h
    exact ⟨0, I.zero_mem, .zero, fun y hy ↦
      ⟨by simpa using hy, by simpa [mem_rowZero] using h y hy⟩⟩

/-- The top left entries of a right ideal `N` form an ideal of `D`. If `D` is a principal ideal
ring, it is generated by the top left entry `d` of some element of `N`. -/
private theorem exists_val_zero_zero_dvd [IsPrincipalIdealRing D]
    (N : Submodule (SmallTriangular D K)ᵐᵒᵖ (SmallTriangular D K)) :
    ∃ d : D, (∃ x ∈ N, x.val 0 0 = algebraMap D K d) ∧
      ∀ x ∈ N, ∃ r : D, x.val 0 0 = algebraMap D K (r * d) := by
  let J : Ideal D :=
    { carrier := {a | ∃ x ∈ N, x.val 0 0 = algebraMap D K a}
      add_mem' := by
        rintro a b ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩
        exact ⟨x + y, N.add_mem hx hy, by simp [hxa, hyb]⟩
      zero_mem' := ⟨0, N.zero_mem, by simp⟩
      smul_mem' := by
        rintro r a ⟨x, hx, hxa⟩
        refine ⟨x * mk r 0 0, by rw [← op_smul_eq_mul]; exact N.smul_mem _ hx, ?_⟩
        simp [hxa, mul_comm] }
  refine ⟨IsPrincipal.generator J, IsPrincipal.generator_mem J, fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_val_zero_zero x
  obtain ⟨r, rfl⟩ := (IsPrincipal.mem_iff_eq_smul_generator J).1 ⟨x, hx, ha.symm⟩
  exact ⟨r, ha.symm⟩

/-- A right ideal whose elements have vanishing bottom right entry is `0`, the right ideal
`[[0, K], [0, 0]]` generated by `u`, or the right ideal `[[(d), K], [0, 0]]` generated by
`[[d, 0], [0, 0]]` for some `d` with nonzero image in `K`. -/
private theorem eq_bot_or_eq_span_of_val_one_one_eq_zero [IsPrincipalIdealRing D]
    (N : Submodule (SmallTriangular D K)ᵐᵒᵖ (SmallTriangular D K))
    (hN : ∀ x ∈ N, x.val 1 1 = 0) :
    N = ⊥ ∨ N = span (SmallTriangular D K)ᵐᵒᵖ {mk 0 1 0} ∨
      ∃ d : D, algebraMap D K d ≠ 0 ∧ N = span (SmallTriangular D K)ᵐᵒᵖ {mk d 0 0} := by
  obtain ⟨d, ⟨x, hx, hxd⟩, hJ⟩ := exists_val_zero_zero_dvd N
  by_cases hd' : algebraMap D K d = 0
  · -- All elements of `N` lie in `[[0, K], [0, 0]]`.
    have h00 (x) (hx : x ∈ N) : x.val 0 0 = 0 := by
      obtain ⟨r, hr⟩ := hJ x hx
      simpa [hd'] using hr
    rcases eq_or_ne N ⊥ with h | h
    · exact Or.inl h
    refine Or.inr (Or.inl (le_antisymm (fun y hy ↦ ?_) ?_))
    · refine mem_span_singleton.2 ⟨op (mk 0 0 (y.val 0 1) : SmallTriangular D K), ext ?_ ?_ ?_⟩ <;>
        simp [h00 y hy, hN y hy]
    · obtain ⟨x, hx, hx0⟩ := N.ne_bot_iff.1 h
      have h01 : x.val 0 1 ≠ 0 := fun h01 ↦ hx0 (ext (by simp [h00 x hx]) (by simp [h01])
        (by simp [hN x hx]))
      have : (mk 0 1 0 : SmallTriangular D K) =
          op (mk 0 0 (x.val 0 1)⁻¹ : SmallTriangular D K) • x := by
        ext <;> simp [h00 x hx, hN x hx, h01]
      rw [span_singleton_le_iff_mem, this]
      exact N.smul_mem _ hx
  · -- `N` is generated by `[[d, 0], [0, 0]]`.
    refine Or.inr (Or.inr ⟨d, hd', le_antisymm (fun y hy ↦ ?_) ?_⟩)
    · obtain ⟨r, hr⟩ := hJ y hy
      refine mem_span_singleton.2 ⟨op (mk r (y.val 0 1 / algebraMap D K d) 0), ext ?_ ?_ ?_⟩ <;>
        simp [hr, hN y hy, mul_div_cancel₀ _ hd', mul_comm]
    · have : (mk d 0 0 : SmallTriangular D K) = op (mk 1 0 0 : SmallTriangular D K) • x := by
        ext <;> simp [hxd]
      rw [span_singleton_le_iff_mem, this]
      exact N.smul_mem _ hx

/-- **Small's triangular ring is right hereditary**: when `D` is a principal ideal ring, every
right ideal is a projective right module. Lam, *Lectures on modules and rings*, (2.33) (a). -/
theorem projective_rightIdeal [IsPrincipalIdealRing D]
    (I : Submodule (SmallTriangular D K)ᵐᵒᵖ (SmallTriangular D K)) :
    Module.Projective (SmallTriangular D K)ᵐᵒᵖ I := by
  obtain ⟨g, hgI, hg, hsub⟩ := exists_isIdempotentElem_sub_mul_mem I
  -- The right ideal `I ⊓ rowZero` is `0`, `u T ≅ e₁ T` or `[[d, 0], [0, 0]] T ≅ e₀ T`.
  have hN : Module.Projective (SmallTriangular D K)ᵐᵒᵖ ↥(I ⊓ rowZero) := by
    obtain h | h | ⟨d, hd', h⟩ :=
      eq_bot_or_eq_span_of_val_one_one_eq_zero (I ⊓ rowZero) fun x hx ↦ hx.2
    · rw [h]
      infer_instance
    · have hu : (mk 0 1 0 * mk 0 0 1 : SmallTriangular D K) = mk 0 1 0 :=
        ext (by simp) (by simp) (by simp)
      have := IsIdempotentElem.projective_mulOpposite_span_singleton_mul (R := SmallTriangular D K)
        (c := mk 0 1 0) (g := mk 0 0 1)
        (ext (by simp) (by simp) (by simp)) fun y hy ↦
          ext (by simp) (by simp) (by simpa using congrArg (·.val 0 1) hy)
      rwa [hu, ← h] at this
    · have hdd : (mk d 0 0 * mk 1 0 0 : SmallTriangular D K) = mk d 0 0 :=
        ext (by simp) (by simp) (by simp)
      have := IsIdempotentElem.projective_mulOpposite_span_singleton_mul (R := SmallTriangular D K)
        (c := mk d 0 0) (g := mk 1 0 0)
        (ext (by simp) (by simp) (by simp)) fun y hy ↦
          ext (by simpa [hd'] using congrArg (·.val 0 0) hy)
            (by simpa [hd'] using congrArg (·.val 0 1) hy) (by simp)
      rwa [hdd, ← h] at this
  have hG : Module.Projective (SmallTriangular D K)ᵐᵒᵖ (span (SmallTriangular D K)ᵐᵒᵖ {g}) := by
    have := hg.projective_mulOpposite_span_singleton_mul (c := 1) (by simp)
    rwa [one_mul] at this
  -- `x ↦ (x - g x, g x)` exhibits `I` as a retract of `(I ⊓ rowZero) × g T`.
  let i : I →ₗ[(SmallTriangular D K)ᵐᵒᵖ] ↥(I ⊓ rowZero) × span (SmallTriangular D K)ᵐᵒᵖ {g} :=
    (((LinearMap.id - LinearMap.mulLeft _ g).comp I.subtype).codRestrict _
      fun x ↦ by simpa using hsub x x.property).prod
      (((LinearMap.mulLeft _ g).comp I.subtype).codRestrict _ fun x ↦ by
        simpa using mul_mem_span_mulOpposite_singleton g x)
  let s : ↥(I ⊓ rowZero) × span (SmallTriangular D K)ᵐᵒᵖ {g} →ₗ[(SmallTriangular D K)ᵐᵒᵖ] I :=
    (inclusion inf_le_left).coprod (inclusion ((span_singleton_le_iff_mem _ _).2 hgI))
  refine .of_split i s (LinearMap.ext fun x ↦ Subtype.ext ?_)
  simp [i, s]

/-- **Small's triangular ring is right Noetherian** when `D` is a principal ideal ring: every
right ideal is finitely generated. -/
theorem isNoetherianRing_mulOpposite [IsPrincipalIdealRing D] :
    IsNoetherianRing (SmallTriangular D K)ᵐᵒᵖ := by
  have : IsNoetherian (SmallTriangular D K)ᵐᵒᵖ (SmallTriangular D K) := by
    refine isNoetherian_def.2 fun I ↦ ?_
    obtain ⟨g, hgI, -, hsub⟩ := exists_isIdempotentElem_sub_mul_mem I
    have hN : (I ⊓ rowZero).FG := by
      obtain h | h | ⟨d, -, h⟩ :=
        eq_bot_or_eq_span_of_val_one_one_eq_zero (I ⊓ rowZero) fun x hx ↦ hx.2 <;> rw [h]
      exacts [fg_bot, fg_span_singleton _, fg_span_singleton _]
    have hI : I = (I ⊓ rowZero) ⊔ span (SmallTriangular D K)ᵐᵒᵖ {g} :=
      le_antisymm (fun x hx ↦ mem_sup.2 ⟨_, hsub x hx, _,
        mul_mem_span_mulOpposite_singleton g x, sub_add_cancel _ _⟩)
        (sup_le inf_le_left ((span_singleton_le_iff_mem _ _).2 hgI))
    rw [hI]
    exact hN.sup (fg_span_singleton g)
  exact isNoetherian_of_linearEquiv (opLinearEquiv _)

/-- When `D` is a principal ideal ring, the right global dimension of Small's triangular ring
is at most `1`: it is the global dimension of the opposite ring. -/
theorem globalDimension_mulOpposite_le_one [Small.{v} K] [IsPrincipalIdealRing D] :
    globalDimension.{v} (SmallTriangular D K)ᵐᵒᵖ ≤ 1 := by
  refine (globalDimension_le_one_iff_forall_projective _).2 fun I ↦ ?_
  have := projective_rightIdeal (D := D) (K := K)
    (Submodule.map (opLinearEquiv (SmallTriangular D K)ᵐᵒᵖ).symm.toLinearMap I)
  exact .of_equiv' ((opLinearEquiv _).symm.submoduleMap I).symm

end RightIdeal

/-! ### The left ideal `[[0, K], [0, 0]]` -/

section LeftIdeal

variable (D K) in
/-- The ideal `[[0, K], [0, 0]]` of Small's triangular ring: the elements with vanishing diagonal.
When `algebraMap D K` is injective and `D` is not a field, it is not projective as a left module
(`TauCeti.SmallTriangular.not_projective_topRightIdeal`). -/
def topRightIdeal : Ideal (SmallTriangular D K) where
  carrier := {x | x.val 0 0 = 0 ∧ x.val 1 1 = 0}
  add_mem' {x y} hx hy := by simp_all
  zero_mem' := by simp
  smul_mem' c x hx := by simp_all

/-- Membership in `TauCeti.SmallTriangular.topRightIdeal`: both diagonal entries vanish. -/
@[simp]
theorem mem_topRightIdeal {x : SmallTriangular D K} :
    x ∈ topRightIdeal D K ↔ x.val 0 0 = 0 ∧ x.val 1 1 = 0 :=
  Iff.rfl

variable [FaithfulSMul D K]

/-- If `algebraMap D K` is injective and `D` is not a field, then every left linear map
`[[0, K], [0, 0]] → T` takes values with vanishing top left entry, since `K` is divisible by the
nonzero elements of `D`. -/
private theorem val_zero_zero_apply_eq_zero (hD : ¬IsField D)
    (φ : topRightIdeal D K →ₗ[SmallTriangular D K] SmallTriangular D K)
    (x : topRightIdeal D K) : (φ x).val 0 0 = 0 := by
  have hinj := FaithfulSMul.algebraMap_injective D K
  have := (algebraMap D K).domain_nontrivial
  obtain ⟨t, ht, htu⟩ := Ring.exists_not_isUnit_of_not_isField hD
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_val_zero_zero (φ x)
  by_contra h
  rw [← ha] at h
  have ht' : algebraMap D K t ≠ 0 := (map_ne_zero_iff _ hinj).2 ht
  -- Write `x = [[a t, 0], [0, 0]] x'` with `x'` in the ideal.
  let x' : topRightIdeal D K :=
    ⟨mk 0 ((x : SmallTriangular D K).val 0 1 / algebraMap D K (a * t)) 0,
      by simp [mem_topRightIdeal]⟩
  have hx : x = (mk (a * t) 0 0 : SmallTriangular D K) • x' := by
    refine Subtype.ext (ext ?_ ?_ ?_)
    · simpa [x'] using (mem_topRightIdeal.1 x.property).1
    · simp [x', mul_div_cancel₀ _ (mul_ne_zero h ht')]
    · simpa [x'] using (mem_topRightIdeal.1 x.property).2
  obtain ⟨b, hb⟩ := exists_algebraMap_eq_val_zero_zero (φ x')
  have hab : algebraMap D K a = algebraMap D K a * algebraMap D K t * algebraMap D K b := by
    simpa [← ha, ← hb] using congrArg (fun y : SmallTriangular D K ↦ y.val 0 0) (congrArg φ hx)
  refine htu (.of_mul_eq_one b (hinj ?_))
  rw [map_mul, map_one]
  exact mul_left_cancel₀ h (by rw [mul_one, ← mul_assoc, ← hab])

/-- **Small's triangular ring is not left hereditary**: if `algebraMap D K` is injective and `D`
is not a field, then the left ideal `[[0, K], [0, 0]]` is not projective. Lam, *Lectures on modules
and rings*, (2.33) (b). -/
theorem not_projective_topRightIdeal (hD : ¬IsField D) :
    ¬Module.Projective (SmallTriangular D K) (topRightIdeal D K) := by
  rintro ⟨s, hs⟩
  -- The top right entry, as an additive map on the ideal.
  let E : topRightIdeal D K →+ K :=
    ((Matrix.entryAddMonoidHom K 0 1).comp (smallTriangularSubring D K).subtype.toAddMonoidHom).comp
      (topRightIdeal D K).subtype.toAddMonoidHom
  have hE (y : topRightIdeal D K) : E y = (y : SmallTriangular D K).val 0 1 := by
    simp [E]
  let u : topRightIdeal D K := ⟨mk 0 1 0, by simp⟩
  have hu : E u = 1 := by simp [hE, u]
  -- By the dual basis lemma `u = ∑ (s u p) p`, whose top right entry vanishes.
  have h := congrArg E (hs u)
  rw [Finsupp.linearCombination_apply, map_finsuppSum] at h
  refine one_ne_zero (hu.symm.trans (h.symm.trans (Finset.sum_eq_zero fun p _ ↦ ?_)))
  have hp := val_zero_zero_apply_eq_zero hD
    ((FunLike.evalLinearMap (SmallTriangular D K) _ p).comp s) u
  simp only [LinearMap.comp_apply, FunLike.evalLinearMap_apply] at hp
  simp [hE, hp, (mem_topRightIdeal.1 p.property).2]

end LeftIdeal

/-! ### Projective dimension of left ideals -/

section LeftIdealDimension

open CategoryTheory

variable (D K) in
/-- The top left entry, as a ring homomorphism from Small's triangular ring onto the image of `D`
in `K`. -/
private def topLeft : SmallTriangular D K →+* (algebraMap D K).range where
  toFun x := ⟨x.val 0 0, x.property.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- The value of `topLeft`. -/
@[simp]
private theorem coe_topLeft (x : SmallTriangular D K) : (topLeft D K x : K) = x.val 0 0 :=
  rfl

/-- The element `[[r, 0], [0, 0]]` of Small's triangular ring, for `r` in the image of `D`. -/
private def ofTopLeft (r : (algebraMap D K).range) : SmallTriangular D K :=
  ⟨!![(r : K), 0; 0, 0], (mem_smallTriangularSubring D K).2 ⟨by simp, by simp⟩⟩

/-- The top left entry of `ofTopLeft r`. -/
@[simp]
private theorem val_ofTopLeft_zero_zero (r : (algebraMap D K).range) :
    (ofTopLeft r).val 0 0 = r := by
  simp [ofTopLeft]

/-- The top right entry of `ofTopLeft r`. -/
@[simp]
private theorem val_ofTopLeft_zero_one (r : (algebraMap D K).range) :
    (ofTopLeft r).val 0 1 = 0 := by
  simp [ofTopLeft]

/-- The bottom right entry of `ofTopLeft r`. -/
@[simp]
private theorem val_ofTopLeft_one_one (r : (algebraMap D K).range) :
    (ofTopLeft r).val 1 1 = 0 := by
  simp [ofTopLeft]

/-- `ofTopLeft` is a section of `topLeft`. -/
@[simp]
private theorem topLeft_ofTopLeft (r : (algebraMap D K).range) : topLeft D K (ofTopLeft r) = r :=
  Subtype.ext (by simp)

/-- `[[1, 0], [0, 0]]` is a left identity for the elements with vanishing bottom right entry. -/
private theorem ofTopLeft_one_mul {x : SmallTriangular D K} (hx : x.val 1 1 = 0) :
    ofTopLeft 1 * x = x := by
  ext <;> simp [hx]

/-- The image of `D` in `K` is a left module over Small's triangular ring through the top left
entry: it is the left ideal `[[D, 0], [0, 0]]`. -/
private abbrev moduleRange : Module (SmallTriangular D K) (algebraMap D K).range :=
  Module.compHom _ (topLeft D K)

attribute [local instance] moduleRange

/-- The action of Small's triangular ring on the image of `D` is multiplication by the top left
entry. -/
private theorem smul_topLeft_def (x : SmallTriangular D K) (r : (algebraMap D K).range) :
    x • r = topLeft D K x * r :=
  rfl

/-- The top left entry action makes the image of `D` a scalar tower over itself. -/
private theorem isScalarTower_range :
    IsScalarTower (SmallTriangular D K) (algebraMap D K).range (algebraMap D K).range :=
  ⟨fun x r s ↦ by simp only [smul_topLeft_def, smul_eq_mul, mul_assoc]⟩

attribute [local instance] isScalarTower_range

/-- `ofTopLeft` as a left linear map onto the left ideal `[[D, 0], [0, 0]]`. -/
private def ofTopLeftLinearMap :
    (algebraMap D K).range →ₗ[SmallTriangular D K] SmallTriangular D K where
  toFun := ofTopLeft
  map_add' r s := by ext <;> simp
  map_smul' x r := by ext <;> simp [smul_topLeft_def]

/-- The value of `ofTopLeftLinearMap`. -/
@[simp]
private theorem ofTopLeftLinearMap_apply (r : (algebraMap D K).range) :
    ofTopLeftLinearMap r = ofTopLeft r :=
  rfl

/-- The image of `D` is a projective left module over Small's triangular ring: `ofTopLeft` splits
the top left entry `T → D`. -/
private theorem projective_range : Module.Projective (SmallTriangular D K) (algebraMap D K).range :=
  .of_split ofTopLeftLinearMap
    { toFun := topLeft D K
      map_add' := map_add _
      map_smul' x y := by simp [smul_topLeft_def] }
    (LinearMap.ext topLeft_ofTopLeft)

/-- When `D` is a Dedekind domain, so is its image in `K`: the kernel of `algebraMap D K` is a
prime ideal, so the image is isomorphic to `D` when the kernel is zero, and is a field otherwise. -/
private theorem isDedekindDomain_range [IsDedekindDomain D] :
    IsDedekindDomain (algebraMap D K).range := by
  -- A ring isomorphic to the image of `D` transfers its Dedekind property to it.
  have of_equiv {A : Type _} [CommRing A] [IsDedekindDomain A]
      (e : A ≃+* (algebraMap D K).range) : IsDedekindDomain (algebraMap D K).range :=
    have := isNoetherianRing_of_ringEquiv A e
    have := Ring.DimensionLEOne.of_ringEquiv e.symm
    have := IsIntegrallyClosed.of_equiv e
    { }
  let f := (algebraMap D K).quotientKerEquivRange
  by_cases h : RingHom.ker (algebraMap D K) = ⊥
  · exact of_equiv ((RingEquiv.quotientBot D).symm.trans ((Ideal.quotEquivOfEq h).symm.trans f))
  · -- The kernel is a nonzero prime ideal, hence maximal, so the image of `D` is a field.
    have := Ring.DimensionLEOne.maximalOfPrime h (RingHom.ker_isPrime (algebraMap D K))
    let := Ideal.Quotient.field (RingHom.ker (algebraMap D K))
    exact of_equiv f

/-- When `D` is a Dedekind domain, every left submodule of a free module over the image of `D`,
with Small's triangular ring acting through the top left entry, is projective: it is a submodule
over the image of `D`, a Dedekind domain (`isDedekindDomain_range`). -/
private theorem projective_submodule [IsDedekindDomain D] {ι : Type u}
    (N : Submodule (SmallTriangular D K) (ι →₀ (algebraMap D K).range)) :
    Module.Projective (SmallTriangular D K) N := by
  have := isDedekindDomain_range (D := D) (K := K)
  have := projective_range (D := D) (K := K)
  -- The top left entry is surjective, so `N` is also a submodule over the image of `D`.
  let N' : Submodule (algebraMap D K).range (ι →₀ (algebraMap D K).range) :=
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' r v hv := by
        have : r • v = ofTopLeft r • v := by ext; simp [smul_topLeft_def]
        rw [this]
        exact N.smul_mem _ hv }
  have : Module.Projective (algebraMap D K).range N' := by
    have := (projective_iff_hasProjectiveDimensionLE_zero (ModuleCat.of _ N')).mpr
      (N'.hasProjectiveDimensionLE_of_globalDimension_le (n := 0)
        (by exact_mod_cast globalDimension_le_one_of_isDedekindDomain))
    exact ModuleCat.projective_of_module_projective (ModuleCat.of _ N')
  have := Module.Projective.trans (SmallTriangular D K) (algebraMap D K).range N'
  exact .of_equiv (M := N')
    ({ toFun x := ⟨x.val, x.property⟩
       invFun x := ⟨x.val, x.property⟩
       map_add' _ _ := rfl
       map_smul' _ _ := rfl } : N' ≃ₗ[SmallTriangular D K] N)

/-- Every left ideal `I` contains an idempotent `g`, namely `0` or `[[0, 0], [0, 1]]`, such that
`x - x g` has vanishing bottom right entry for all `x ∈ I`. -/
private theorem exists_isIdempotentElem_val_one_one_sub_mul_eq_zero
    (I : Ideal (SmallTriangular D K)) :
    ∃ g ∈ I, IsIdempotentElem g ∧ ∀ x ∈ I, (x - x * g).val 1 1 = 0 := by
  by_cases h : ∃ x ∈ I, x.val 1 1 ≠ 0
  · obtain ⟨x, hx, hx1⟩ := h
    have he : (mk 0 0 1 : SmallTriangular D K) = mk 0 0 (x.val 1 1)⁻¹ * x := by
      ext <;> simp [hx1]
    exact ⟨mk 0 0 1, he ▸ I.mul_mem_left _ hx, ext (by simp) (by simp) (by simp),
      fun y _ ↦ by simp⟩
  · push Not at h
    exact ⟨0, I.zero_mem, .zero, fun y hy ↦ by simpa using h y hy⟩

/-- When `D` is a Dedekind domain, every left ideal of Small's triangular ring has projective
dimension at most `1`. When moreover `D` is not a field and `algebraMap D K` is injective, the left
ideal `[[0, K], [0, 0]]` is not projective (`TauCeti.SmallTriangular.not_projective_topRightIdeal`).
-/
theorem hasProjectiveDimensionLE_ideal [IsDedekindDomain D] (I : Ideal (SmallTriangular D K)) :
    HasProjectiveDimensionLE (ModuleCat.of (SmallTriangular D K) I) 1 := by
  obtain ⟨g, hgI, hg, hsub⟩ := exists_isIdempotentElem_val_one_one_sub_mul_eq_zero I
  have := projective_range (D := D) (K := K)
  have := hg.projective_span_singleton
  -- `f (v, y) = ∑ [[v x, 0], [0, 0]] x + y` maps `(I →₀ D) × T g` onto `I`.
  let f : (I →₀ (algebraMap D K).range) × Ideal.span {g} →ₗ[SmallTriangular D K] I :=
    (Finsupp.lsum ℕ fun x ↦ (LinearMap.toSpanSingleton _ _ x).comp ofTopLeftLinearMap).coprod
      (Submodule.inclusion ((Ideal.span_singleton_le_iff_mem _).2 hgI))
  have hf : Function.Surjective f := by
    intro x
    refine ⟨(Finsupp.single ⟨x - x * g, I.sub_mem x.property (I.mul_mem_left _ hgI)⟩ 1,
      ⟨x * g, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self g)⟩), Subtype.ext ?_⟩
    simp only [f, LinearMap.coprod_apply, Finsupp.lsum_single, LinearMap.comp_apply,
      ofTopLeftLinearMap_apply, LinearMap.toSpanSingleton_apply, Submodule.coe_add,
      Submodule.coe_smul, Submodule.coe_inclusion, smul_eq_mul,
      ofTopLeft_one_mul (hsub x x.property), sub_add_cancel]
  refine (f.hasProjectiveDimensionLE_succ_iff_ker hf 0).2 ?_
  -- The first projection embeds the kernel of `f` into `I →₀ D`.
  let φ := (LinearMap.fst _ _ _).comp (LinearMap.ker f).subtype
  have hφ : Function.Injective φ := by
    rintro ⟨⟨v, y⟩, hk⟩ ⟨⟨v', y'⟩, hk'⟩ hv
    obtain rfl : v = v' := by
      simpa only [φ, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.fst_apply] using hv
    have h := (LinearMap.mem_ker.1 hk).trans (LinearMap.mem_ker.1 hk').symm
    simp only [f, LinearMap.coprod_apply, add_right_inj] at h
    obtain rfl : y = y' := Submodule.inclusion_injective _ h
    rfl
  have := projective_submodule (LinearMap.range φ)
  have : Module.Projective _ (LinearMap.ker f) := .of_equiv (LinearEquiv.ofInjective φ hφ).symm
  exact (projective_iff_hasProjectiveDimensionLE_zero _).1 inferInstance

end LeftIdealDimension

/-! ### Global and weak global dimensions -/

section Dimension

/-- If `algebraMap D K` is injective and `D` is not a field, then the left global dimension of
Small's triangular ring exceeds `1`. Lam, *Lectures on modules and rings*, (5.62b). -/
theorem one_lt_globalDimension [FaithfulSMul D K] [Small.{v} K] (hD : ¬IsField D) :
    1 < globalDimension.{v} (SmallTriangular D K) :=
  not_le.1 fun h ↦
    not_projective_topRightIdeal hD ((globalDimension_le_one_iff_forall_projective _).1 h _)

/-- When `D` is a Dedekind domain, the left global dimension of Small's triangular ring is at
most `2`, since its left ideals have projective dimension at most `1`
(`TauCeti.SmallTriangular.hasProjectiveDimensionLE_ideal`). -/
theorem globalDimension_le_two [Small.{v} K] [IsDedekindDomain D] :
    globalDimension.{v} (SmallTriangular D K) ≤ 2 :=
  (globalDimension_le_succ_iff _ 1).2 hasProjectiveDimensionLE_ideal

/-- When `D` is a Dedekind domain that is not a field (with `algebraMap D K` injective),
**the left global dimension of Small's triangular ring is `2`**, while its right global dimension
is `1` (`TauCeti.SmallTriangular.globalDimension_mulOpposite_eq_one`). Lam, *Lectures on modules
and rings*, (5.62b), for `D = ℤ` and `K = ℚ`. -/
theorem globalDimension_eq_two [FaithfulSMul D K] [Small.{v} K] [IsDedekindDomain D]
    (hD : ¬IsField D) : globalDimension.{v} (SmallTriangular D K) = 2 := by
  refine globalDimension_le_two.antisymm ?_
  have h : 1 < globalDimension.{v} (SmallTriangular D K) := one_lt_globalDimension hD
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 h.ne_bot
  rw [← hd] at h ⊢
  rw [← WithBot.coe_ofNat, WithBot.coe_le_coe, ← one_add_one_eq_two]
  exact Order.add_one_le_of_lt (WithBot.coe_lt_coe.1 h)

/-- Small's triangular ring is not von Neumann regular: the element `u = [[0, 1], [0, 0]]` has no
inner inverse, since `u b u = 0` for every `b`. -/
theorem not_isVonNeumannRegularRing : ¬IsVonNeumannRegularRing (SmallTriangular D K) := by
  rintro ⟨h⟩
  obtain ⟨b, hb⟩ := h (mk 0 1 0)
  have h01 := congrArg (fun y : SmallTriangular D K ↦ y.val 0 1) hb
  simp [Matrix.mul_assoc] at h01

/-- When `D` is a principal ideal ring, the weak global dimension of Small's triangular ring is
`1`. Lam, *Lectures on modules and rings*, (5.62b). -/
theorem weakGlobalDimension_eq_one [Small.{v} K] [IsPrincipalIdealRing D] :
    weakGlobalDimension.{v} (SmallTriangular D K) = 1 :=
  ((weakGlobalDimension_le_globalDimension_mulOpposite _).trans
      globalDimension_mulOpposite_le_one).antisymm
    ((WithBot.one_le_iff_pos _).2 (lt_of_not_ge fun h ↦ not_isVonNeumannRegularRing
      ((isVonNeumannRegularRing_iff_weakGlobalDimension_le_zero _).2 h)))

/-- When `D` is a principal ideal ring, the right global dimension of Small's triangular ring is
`1`: the ring is right hereditary. Lam, *Lectures on modules and rings*, (2.33) (a) and (5.62b). -/
theorem globalDimension_mulOpposite_eq_one [Small.{v} K] [IsPrincipalIdealRing D] :
    globalDimension.{v} (SmallTriangular D K)ᵐᵒᵖ = 1 :=
  globalDimension_mulOpposite_le_one.antisymm
    (weakGlobalDimension_eq_one (D := D) (K := K) ▸
      weakGlobalDimension_le_globalDimension_mulOpposite (SmallTriangular D K))

/-- When `D` is a principal ideal domain that is not a field (with `algebraMap D K` injective),
**Small's triangular ring is not left Noetherian**: otherwise Auslander's theorem
`TauCeti.globalDimension_eq_weakGlobalDimension` would make its left global dimension equal to its
weak global dimension `1`. Lam, *Lectures on modules and rings*, (2.33). -/
theorem not_isNoetherianRing [FaithfulSMul D K] [IsPrincipalIdealRing D] (hD : ¬IsField D) :
    ¬IsNoetherianRing (SmallTriangular D K) := fun _ ↦
  (one_lt_globalDimension hD : 1 < globalDimension.{u} (SmallTriangular D K)).ne'
    ((globalDimension_eq_weakGlobalDimension _).trans weakGlobalDimension_eq_one)

end Dimension

end SmallTriangular

end TauCeti

/-! ### Small's example `[[ℤ, ℚ], [0, ℚ]]` -/

/-- Small's ring `[[ℤ, ℚ], [0, ℚ]]` is right hereditary but not left hereditary: its right global
dimension and its weak global dimension are `1`, while its left global dimension is `2`. Lam,
*Lectures on modules and rings*, (5.62b). -/
example :
    TauCeti.globalDimension.{0} (TauCeti.SmallTriangular ℤ ℚ)ᵐᵒᵖ = 1 ∧
      TauCeti.weakGlobalDimension.{0} (TauCeti.SmallTriangular ℤ ℚ) = 1 ∧
      TauCeti.globalDimension.{0} (TauCeti.SmallTriangular ℤ ℚ) = 2 :=
  ⟨TauCeti.SmallTriangular.globalDimension_mulOpposite_eq_one,
    TauCeti.SmallTriangular.weakGlobalDimension_eq_one,
    TauCeti.SmallTriangular.globalDimension_eq_two Int.not_isField⟩

/-- Small's ring `[[ℤ, ℚ], [0, ℚ]]` is right Noetherian but not left Noetherian. -/
example :
    IsNoetherianRing (TauCeti.SmallTriangular ℤ ℚ)ᵐᵒᵖ ∧
      ¬IsNoetherianRing (TauCeti.SmallTriangular ℤ ℚ) :=
  ⟨TauCeti.SmallTriangular.isNoetherianRing_mulOpposite,
    TauCeti.SmallTriangular.not_isNoetherianRing Int.not_isField⟩
