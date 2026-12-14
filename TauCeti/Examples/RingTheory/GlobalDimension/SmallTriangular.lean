/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.RingTheory.GlobalDimension.Weak

import TauCeti.RingTheory.GlobalDimension.Noetherian
import TauCeti.RingTheory.Idempotents.Projective

/-!
# Tests: Small's triangular ring

Let `D` be a commutative ring contained in a field `K` (an `Algebra D K` with injective structure
map). **Small's triangular ring** `TauCeti.SmallTriangular D K` is the ring `[[D, K], [0, K]]` of
upper triangular `2 × 2` matrices over `K` whose top left entry lies in `D`. For `D = ℤ` and
`K = ℚ` it is L. Small's example `[[ℤ, ℚ], [0, ℚ]]` of a ring whose left and right global
dimensions differ.

Right modules over the ring are modules over its opposite ring. When `D` is a principal ideal
domain that is not a field, this file proves:

* every right ideal is projective (`TauCeti.SmallTriangular.projective_rightIdeal`), so the right
  global dimension is `1` (`TauCeti.SmallTriangular.globalDimension_mulOpposite_eq_one`): the ring
  is right hereditary;
* the ring is not von Neumann regular, and its weak global dimension is `1`
  (`TauCeti.SmallTriangular.weakGlobalDimension_eq_one`);
* the left ideal `[[0, K], [0, 0]]` is not projective
  (`TauCeti.SmallTriangular.not_projective_topRightIdeal`), so the left global dimension exceeds
  `1` (`TauCeti.SmallTriangular.one_lt_globalDimension`): the ring is not left hereditary;
* the ring is right Noetherian (`TauCeti.SmallTriangular.isNoetherianRing_mulOpposite`) but not
  left Noetherian (`TauCeti.SmallTriangular.not_isNoetherianRing`).

So the equality of the global and weak global dimensions holds on the right, as it must over a
right Noetherian ring (`TauCeti.globalDimension_eq_weakGlobalDimension`, Auslander's theorem), and
fails on the left. The left non-Noetherianity is deduced from this failure and Auslander's
theorem.

## Proofs

Write `e₀ = [[1, 0], [0, 0]]`, `e₁ = [[0, 0], [0, 1]]` and `u = [[0, 1], [0, 0]]`. A right ideal
`I` containing an element with nonzero bottom right entry contains an idempotent `g` with
`e₁ g = e₁`, and `x ↦ (x - g x, g x)` splits `I` into `g T` and the right ideal `N` of elements of
`I` with vanishing bottom right entry. The top left entries of `N` form an ideal `(d)` of `D`. If
`d = 0`, then `N` is `0` or `u T ≅ e₁ T`; otherwise `N = [[d, 0], [0, 0]] T ≅ e₀ T`. These are
all projective.

The left ideal `L = [[0, K], [0, 0]]` is the module `K` with `T` acting through its top left entry.
Since `K` is divisible by the nonzero elements of `D`, every `T`-linear map `L → T` has values with
zero top left entry, so by the dual basis lemma a projective `L` would be annihilated by those
values, hence zero. Lam phrases this as the reduction of `L` modulo the kernel of `T → D` being
the module `K`, which is not projective over `D`.

## References

* L. W. Small, *An example in Noetherian rings*, Proc. Nat. Acad. Sci. U.S.A. 54 (1965),
  1035–1036.
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §2F, Small's Example (2.33), pp. 46–47, and Example (5.62b), p. 185 (for right modules, so
  Lam's right global dimension is the global dimension of the opposite ring here).
-/

public section

open MulOpposite Submodule

namespace TauCeti

universe u v

variable (D : Type*) [CommRing D] (K : Type u) [Field K] [Algebra D K]

/-- The subring of `2 × 2` matrices `[[a, b], [0, c]]` over a field `K` whose top left entry `a`
lies in the image of `D`. -/
def smallTriangularSubring : Subring (Matrix (Fin 2) (Fin 2) K) where
  carrier := {x | x 1 0 = 0 ∧ x 0 0 ∈ (algebraMap D K).range}
  mul_mem' := by
    rintro x y ⟨hx, a, ha⟩ ⟨hy, b, hb⟩
    refine ⟨by simp [Matrix.mul_apply, hx, hy], a * b, ?_⟩
    simp [Matrix.mul_apply, hy, ha, hb]
  one_mem' := ⟨by simp, 1, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, a, ha⟩ ⟨hy, b, hb⟩
    exact ⟨by simp [hx, hy], a + b, by simp [ha, hb]⟩
  zero_mem' := ⟨rfl, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨hx, a, ha⟩
    exact ⟨by simp [hx], -a, by simp [ha]⟩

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
  x.property.1

/-- The top left entry of an element of Small's triangular ring lies in the image of `D`. -/
theorem exists_algebraMap_eq_val_zero_zero (x : SmallTriangular D K) :
    ∃ a : D, algebraMap D K a = x.val 0 0 :=
  x.property.2

/-- An element of Small's triangular ring is determined by its three possibly nonzero entries. -/
theorem ext {x y : SmallTriangular D K} (h₀₀ : x.val 0 0 = y.val 0 0)
    (h₀₁ : x.val 0 1 = y.val 0 1) (h₁₁ : x.val 1 1 = y.val 1 1) : x = y := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j
  exacts [h₀₀, h₀₁, (val_one_zero x).trans (val_one_zero y).symm, h₁₁]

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
  ⟨!![algebraMap D K a, b; 0, c], by simp, a, by simp⟩

/-- The top left entry of `mk a b c`. -/
@[simp]
theorem mk_val_zero_zero (a : D) (b c : K) : (mk a b c).val 0 0 = algebraMap D K a := by
  simp [mk]

/-- The top right entry of `mk a b c`. -/
@[simp]
theorem mk_val_zero_one (a : D) (b c : K) : (mk a b c).val 0 1 = b := by
  simp [mk]

/-- The bottom right entry of `mk a b c`. -/
@[simp]
theorem mk_val_one_one (a : D) (b c : K) : (mk a b c).val 1 1 = c := by
  simp [mk]

/-! ### Right ideals -/

section RightIdeal

/-- If left multiplication by `c` is injective on the right ideal `g T` of an idempotent `g`,
then the right ideal `c g T` is projective, being isomorphic to `g T`. -/
private theorem projective_span_mul {c g : SmallTriangular D K} (hg : IsIdempotentElem g)
    (hc : ∀ y, c * (g * y) = 0 → g * y = 0) :
    Module.Projective (SmallTriangular D K)ᵐᵒᵖ (span (SmallTriangular D K)ᵐᵒᵖ {c * g}) := by
  let e := opLinearEquiv (SmallTriangular D K)ᵐᵒᵖ (M := SmallTriangular D K)
  -- The right ideal `g T` is the principal left ideal of `op g` in the opposite ring.
  have hop : IsIdempotentElem (op g) := by
    rw [IsIdempotentElem, ← op_mul, hg.eq]
  have : Module.Projective (SmallTriangular D K)ᵐᵒᵖ (span (SmallTriangular D K)ᵐᵒᵖ {g}) := by
    have := hop.projective_span_singleton
    have h : Ideal.span {op g} = (span (SmallTriangular D K)ᵐᵒᵖ {g}).map e.toLinearMap := by
      rw [map_span, Set.image_singleton]
      rfl
    exact .of_equiv' ((LinearEquiv.ofEq _ _ h).trans (e.submoduleMap _).symm)
  -- Left multiplication by `c` maps `g T` isomorphically onto `c g T`.
  let f := (LinearMap.mulLeft (SmallTriangular D K)ᵐᵒᵖ c).comp
    (span (SmallTriangular D K)ᵐᵒᵖ {g}).subtype
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun ⟨y, hy⟩ h ↦ ?_
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 hy
    exact Subtype.ext (hc a.unop h)
  have hrange : LinearMap.range f = span (SmallTriangular D K)ᵐᵒᵖ {c * g} := by
    rw [LinearMap.range_comp, range_subtype, map_span, Set.image_singleton,
      LinearMap.mulLeft_apply]
  exact .of_equiv' ((LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hrange))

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
      rw [mul_assoc]
      exact I.smul_mem (op _) hx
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
        refine ⟨x * mk r 0 0, N.smul_mem (op (mk r 0 0)) hx, ?_⟩
        simp [hxa, mul_comm] }
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal J
  refine ⟨d, (show d ∈ J by rw [hd]; exact mem_span_singleton_self d), fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_val_zero_zero x
  have : a ∈ J := ⟨x, hx, ha.symm⟩
  rw [hd, mem_span_singleton] at this
  obtain ⟨r, rfl⟩ := this
  exact ⟨r, ha.symm⟩

variable [FaithfulSMul D K]

/-- A right ideal whose elements have vanishing bottom right entry is `0`, the right ideal
`[[0, K], [0, 0]]` generated by `u`, or the right ideal `[[(d), K], [0, 0]]` generated by
`[[d, 0], [0, 0]]` for some nonzero `d`. -/
private theorem eq_bot_or_eq_span_of_val_one_one_eq_zero [IsPrincipalIdealRing D]
    (N : Submodule (SmallTriangular D K)ᵐᵒᵖ (SmallTriangular D K))
    (hN : ∀ x ∈ N, x.val 1 1 = 0) :
    N = ⊥ ∨ N = span (SmallTriangular D K)ᵐᵒᵖ {mk 0 1 0} ∨
      ∃ d : D, d ≠ 0 ∧ N = span (SmallTriangular D K)ᵐᵒᵖ {mk d 0 0} := by
  have hinj := FaithfulSMul.algebraMap_injective D K
  obtain ⟨d, ⟨x, hx, hxd⟩, hJ⟩ := exists_val_zero_zero_dvd N
  by_cases hd0 : d = 0
  · -- All elements of `N` lie in `[[0, K], [0, 0]]`.
    subst hd0
    have h00 (x) (hx : x ∈ N) : x.val 0 0 = 0 := by
      obtain ⟨r, hr⟩ := hJ x hx
      simpa using hr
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
        refine ext ?_ ?_ ?_ <;> simp [h00 x hx, hN x hx, h01]
      rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, this]
      exact N.smul_mem _ hx
  · -- `N` is generated by `[[d, 0], [0, 0]]`.
    have hd' : algebraMap D K d ≠ 0 := (map_ne_zero_iff _ hinj).2 hd0
    refine Or.inr (Or.inr ⟨d, hd0, le_antisymm (fun y hy ↦ ?_) ?_⟩)
    · obtain ⟨r, hr⟩ := hJ y hy
      refine mem_span_singleton.2 ⟨op (mk r (y.val 0 1 / algebraMap D K d) 0), ext ?_ ?_ ?_⟩ <;>
        simp [hr, hN y hy, mul_div_cancel₀ _ hd', mul_comm]
    · have : (mk d 0 0 : SmallTriangular D K) = op (mk 1 0 0 : SmallTriangular D K) • x := by
        refine ext ?_ ?_ ?_ <;> simp [hxd]
      rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, this]
      exact N.smul_mem _ hx

/-- **Small's triangular ring is right hereditary**: when `D` is a principal ideal domain, every
right ideal is a projective right module. Lam, *Lectures on modules and rings*, (2.33) (a). -/
theorem projective_rightIdeal [IsPrincipalIdealRing D]
    (I : Submodule (SmallTriangular D K)ᵐᵒᵖ (SmallTriangular D K)) :
    Module.Projective (SmallTriangular D K)ᵐᵒᵖ I := by
  have hinj := FaithfulSMul.algebraMap_injective D K
  obtain ⟨g, hgI, hg, hsub⟩ := exists_isIdempotentElem_sub_mul_mem I
  -- The right ideal `I ⊓ rowZero` is `0`, `u T ≅ e₁ T` or `[[d, 0], [0, 0]] T ≅ e₀ T`.
  have hN : Module.Projective (SmallTriangular D K)ᵐᵒᵖ ↥(I ⊓ rowZero) := by
    obtain h | h | ⟨d, hd, h⟩ :=
      eq_bot_or_eq_span_of_val_one_one_eq_zero (I ⊓ rowZero) fun x hx ↦ hx.2
    · rw [h]
      infer_instance
    · have := projective_span_mul (D := D) (K := K) (c := mk 0 1 0) (g := mk 0 0 1)
        (ext (by simp) (by simp) (by simp)) fun y hy ↦
          ext (by simp) (by simp) (by simpa using congrArg (·.val 0 1) hy)
      rwa [show (mk 0 1 0 * mk 0 0 1 : SmallTriangular D K) = mk 0 1 0 from
        ext (by simp) (by simp) (by simp), ← h] at this
    · have hd' : algebraMap D K d ≠ 0 := (map_ne_zero_iff _ hinj).2 hd
      have := projective_span_mul (D := D) (K := K) (c := mk d 0 0) (g := mk 1 0 0)
        (ext (by simp) (by simp) (by simp)) fun y hy ↦
          ext (by simpa [hd'] using congrArg (·.val 0 0) hy)
            (by simpa [hd'] using congrArg (·.val 0 1) hy) (by simp)
      rwa [show (mk d 0 0 * mk 1 0 0 : SmallTriangular D K) = mk d 0 0 from
        ext (by simp) (by simp) (by simp), ← h] at this
  have hG : Module.Projective (SmallTriangular D K)ᵐᵒᵖ (span (SmallTriangular D K)ᵐᵒᵖ {g}) := by
    have := projective_span_mul (c := 1) hg (by simp)
    rwa [one_mul] at this
  -- `x ↦ (x - g x, g x)` exhibits `I` as a retract of `(I ⊓ rowZero) × g T`.
  let i : I →ₗ[(SmallTriangular D K)ᵐᵒᵖ] ↥(I ⊓ rowZero) × span (SmallTriangular D K)ᵐᵒᵖ {g} :=
    (((LinearMap.id - LinearMap.mulLeft _ g).comp I.subtype).codRestrict _
      fun x ↦ hsub x x.property).prod
      (((LinearMap.mulLeft _ g).comp I.subtype).codRestrict _
        fun x ↦ mem_span_singleton.2 ⟨op x.val, rfl⟩)
  let s : ↥(I ⊓ rowZero) × span (SmallTriangular D K)ᵐᵒᵖ {g} →ₗ[(SmallTriangular D K)ᵐᵒᵖ] I :=
    (inclusion inf_le_left).coprod (inclusion (span_le.2 (Set.singleton_subset_iff.2 hgI)))
  exact .of_split i s (LinearMap.ext fun x ↦ Subtype.ext (sub_add_cancel x.val (g * x.val)))

/-- **Small's triangular ring is right Noetherian** when `D` is a principal ideal domain: every
right ideal is generated by at most two elements. -/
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
      le_antisymm (fun x hx ↦ mem_sup.2 ⟨_, hsub x hx, _, mem_span_singleton.2 ⟨op x, rfl⟩,
        sub_add_cancel _ _⟩) (sup_le inf_le_left (span_le.2 (Set.singleton_subset_iff.2 hgI)))
    rw [hI]
    exact hN.sup (fg_span_singleton g)
  exact isNoetherian_of_linearEquiv (opLinearEquiv _)

/-- When `D` is a principal ideal domain, the right global dimension of Small's triangular ring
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

/-- The ideal `[[0, K], [0, 0]]` of Small's triangular ring: the elements with vanishing diagonal.
As a left module it is not projective (`TauCeti.SmallTriangular.not_projective_topRightIdeal`). -/
def topRightIdeal : Ideal (SmallTriangular D K) where
  carrier := {x | x.val 0 0 = 0 ∧ x.val 1 1 = 0}
  add_mem' {x y} hx hy := by simp_all
  zero_mem' := by simp
  smul_mem' c x hx := by simp_all

theorem mem_topRightIdeal {x : SmallTriangular D K} :
    x ∈ topRightIdeal ↔ x.val 0 0 = 0 ∧ x.val 1 1 = 0 :=
  Iff.rfl

variable [FaithfulSMul D K]

/-- If `D` is not a field, then every left linear map `[[0, K], [0, 0]] → T` takes values with
vanishing top left entry, since `K` is divisible by the nonzero elements of `D`. -/
private theorem val_zero_zero_apply_eq_zero (hD : ¬IsField D)
    (φ : topRightIdeal (D := D) (K := K) →ₗ[SmallTriangular D K] SmallTriangular D K)
    (x : topRightIdeal (D := D) (K := K)) : (φ x).val 0 0 = 0 := by
  have hinj := FaithfulSMul.algebraMap_injective D K
  have := (algebraMap D K).domain_nontrivial
  obtain ⟨t, ht, htu⟩ := Ring.exists_not_isUnit_of_not_isField hD
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_val_zero_zero (φ x)
  by_contra h
  rw [← ha] at h
  have ht' : algebraMap D K t ≠ 0 := (map_ne_zero_iff _ hinj).2 ht
  -- Write `x = [[a t, 0], [0, 0]] x'` with `x'` in the ideal.
  let x' : topRightIdeal (D := D) (K := K) :=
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

/-- **Small's triangular ring is not left hereditary**: if `D` is not a field, then the left ideal
`[[0, K], [0, 0]]` is not projective. Lam, *Lectures on modules and rings*, (2.33) (b). -/
theorem not_projective_topRightIdeal (hD : ¬IsField D) :
    ¬Module.Projective (SmallTriangular D K) (topRightIdeal (D := D) (K := K)) := by
  rintro ⟨s, hs⟩
  -- The top right entry, as an additive map on the ideal.
  let E : topRightIdeal (D := D) (K := K) →+ K :=
    { toFun y := (y : SmallTriangular D K).val 0 1
      map_zero' := by simp
      map_add' y z := by simp }
  have hE (y : topRightIdeal (D := D) (K := K)) : E y = (y : SmallTriangular D K).val 0 1 := rfl
  let u : topRightIdeal (D := D) (K := K) := ⟨mk 0 1 0, by simp [mem_topRightIdeal]⟩
  -- By the dual basis lemma `u = ∑ (s u p) p`, whose top right entry vanishes.
  have h := congrArg E (hs u)
  rw [Finsupp.linearCombination_apply, map_finsuppSum] at h
  refine one_ne_zero ((show (1 : K) = E u by simp [hE, u]).trans
    (h.symm.trans (Finset.sum_eq_zero fun p _ ↦ ?_)))
  have hp := val_zero_zero_apply_eq_zero hD ((Finsupp.lapply p).comp s) u
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply] at hp
  simp [hE, hp, (mem_topRightIdeal.1 p.property).2]

end LeftIdeal

/-! ### Global and weak global dimensions -/

section Dimension

variable [FaithfulSMul D K]

/-- If `D` is not a field, then the left global dimension of Small's triangular ring exceeds `1`.
Lam, *Lectures on modules and rings*, (5.62b). -/
theorem one_lt_globalDimension [Small.{v} K] (hD : ¬IsField D) :
    1 < globalDimension.{v} (SmallTriangular D K) :=
  not_le.1 fun h ↦
    not_projective_topRightIdeal hD ((globalDimension_le_one_iff_forall_projective _).1 h _)

/-- If `D` is not a field, then Small's triangular ring is not von Neumann regular: a nonzero
nonunit `t` of `D` gives the element `[[t, 0], [0, 0]]`, which has no inner inverse. -/
theorem not_isVonNeumannRegularRing (hD : ¬IsField D) :
    ¬IsVonNeumannRegularRing (SmallTriangular D K) := by
  rintro ⟨h⟩
  have hinj := FaithfulSMul.algebraMap_injective D K
  have := (algebraMap D K).domain_nontrivial
  obtain ⟨t, ht, htu⟩ := Ring.exists_not_isUnit_of_not_isField hD
  obtain ⟨b, hb⟩ := h (mk t 0 0)
  obtain ⟨b', hb'⟩ := exists_algebraMap_eq_val_zero_zero b
  have htb : algebraMap D K t * (algebraMap D K b' * algebraMap D K t) = algebraMap D K t := by
    simpa [← hb', Matrix.mul_assoc] using congrArg (fun y : SmallTriangular D K ↦ y.val 0 0) hb
  refine htu (.of_mul_eq_one b' (hinj ?_))
  rw [map_mul, map_one]
  exact mul_right_cancel₀ ((map_ne_zero_iff _ hinj).2 ht) (by rw [one_mul, mul_assoc, htb])

/-- An element of `WithBot ℕ∞` that is at most `1` but not at most `0` is `1`. -/
private theorem eq_one_of_le_one_of_not_le_zero {n : WithBot ℕ∞} (h₁ : n ≤ 1) (h₀ : ¬n ≤ 0) :
    n = 1 := by
  induction n using WithBot.recBotCoe with
  | bot => exact (h₀ bot_le).elim
  | coe n =>
    induction n using ENat.recTopCoe with
    | top => exact (h₁.not_gt (by decide)).elim
    | coe n =>
      norm_cast at h₁ h₀ ⊢
      omega

/-- When `D` is a principal ideal domain that is not a field, the weak global dimension of Small's
triangular ring is `1`. Lam, *Lectures on modules and rings*, (5.62b). -/
theorem weakGlobalDimension_eq_one [Small.{v} K] [IsPrincipalIdealRing D] (hD : ¬IsField D) :
    weakGlobalDimension.{v} (SmallTriangular D K) = 1 :=
  eq_one_of_le_one_of_not_le_zero
    ((weakGlobalDimension_le_globalDimension_mulOpposite _).trans
      globalDimension_mulOpposite_le_one)
    fun h ↦ not_isVonNeumannRegularRing hD
      ((isVonNeumannRegularRing_iff_weakGlobalDimension_le_zero _).2 h)

/-- When `D` is a principal ideal domain that is not a field, the right global dimension of
Small's triangular ring is `1`: the ring is right hereditary. Lam, *Lectures on modules and
rings*, (2.33) (a) and (5.62b). -/
theorem globalDimension_mulOpposite_eq_one [Small.{v} K] [IsPrincipalIdealRing D]
    (hD : ¬IsField D) : globalDimension.{v} (SmallTriangular D K)ᵐᵒᵖ = 1 :=
  globalDimension_mulOpposite_le_one.antisymm
    (weakGlobalDimension_eq_one (K := K) hD ▸
      weakGlobalDimension_le_globalDimension_mulOpposite (SmallTriangular D K))

/-- When `D` is a principal ideal domain that is not a field, **Small's triangular ring is not
left Noetherian**: otherwise Auslander's theorem `TauCeti.globalDimension_eq_weakGlobalDimension`
would make its left global dimension equal to its weak global dimension `1`. Lam, *Lectures on
modules and rings*, (2.33). -/
theorem not_isNoetherianRing [IsPrincipalIdealRing D] (hD : ¬IsField D) :
    ¬IsNoetherianRing (SmallTriangular D K) := fun _ ↦
  (one_lt_globalDimension hD : 1 < globalDimension.{u} (SmallTriangular D K)).ne'
    ((globalDimension_eq_weakGlobalDimension _).trans (weakGlobalDimension_eq_one hD))

end Dimension

end SmallTriangular

end TauCeti

/-! ### Small's example `[[ℤ, ℚ], [0, ℚ]]` -/

/-- Small's ring `[[ℤ, ℚ], [0, ℚ]]` is right hereditary but not left hereditary: its right global
dimension and its weak global dimension are `1`, while its left global dimension exceeds `1`. -/
example :
    TauCeti.globalDimension.{0} (TauCeti.SmallTriangular ℤ ℚ)ᵐᵒᵖ = 1 ∧
      TauCeti.weakGlobalDimension.{0} (TauCeti.SmallTriangular ℤ ℚ) = 1 ∧
      1 < TauCeti.globalDimension.{0} (TauCeti.SmallTriangular ℤ ℚ) :=
  ⟨TauCeti.SmallTriangular.globalDimension_mulOpposite_eq_one Int.not_isField,
    TauCeti.SmallTriangular.weakGlobalDimension_eq_one Int.not_isField,
    TauCeti.SmallTriangular.one_lt_globalDimension Int.not_isField⟩

/-- Small's ring `[[ℤ, ℚ], [0, ℚ]]` is right Noetherian but not left Noetherian. -/
example :
    IsNoetherianRing (TauCeti.SmallTriangular ℤ ℚ)ᵐᵒᵖ ∧
      ¬IsNoetherianRing (TauCeti.SmallTriangular ℤ ℚ) :=
  ⟨TauCeti.SmallTriangular.isNoetherianRing_mulOpposite,
    TauCeti.SmallTriangular.not_isNoetherianRing Int.not_isField⟩
