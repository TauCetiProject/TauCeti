/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BCHGroup
public import TauCeti.LinearAlgebra.End.Exp

/-!
# Exponentiating locally nilpotent representations by the BCH formula

Let `f : 𝔫 → End V` be a representation of a rational Lie algebra `𝔫`, and let `v` be a vector
killed by all sufficiently long products of operators `f x`, that is a vector of some
`Module.End.wordKer f n`. The main result, `LieHom.locallyNilpotentExp_apply_eq_of_map_eq_bch`,
says that at `v` the exponentials of the operators of `f` multiply by the
Baker–Campbell–Hausdorff formula.

Neither `𝔫` nor the image of `f` has to be nilpotent. Instead, let `π : 𝔫 → 𝔮` be a homomorphism to
a nilpotent Lie algebra whose kernel kills `v`. If `π z` is the BCH product of `π x` and `π y`, then
`exp (f z) v = exp (f x) (exp (f y) v)`. The proof restricts `f` to the vectors which are killed by
all products of `n` operators and by the kernel of `π`. These form a stable submodule, on which `f`
factors through a nilpotent Lie algebra and has nilpotent image, so that `LieHom.exp_map_bch`
applies.

This is the form needed for a pronilpotent Lie algebra, such as the positive currents
`t ^ N 𝔤⟦t⟧`, acting on a module where each vector is killed by some term of the filtration: the
quotient `𝔮` may depend on the vector.

## Main results

* `LieHom.locallyNilpotentExp_apply_eq_of_map_eq_bch`: the exponentials multiply by the BCH formula
  at a vector killed by all sufficiently long products.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1–3*, Springer (1989), Chapter II, §6.
-/

public section

open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieHom

open TauCeti Module.End

variable {S 𝔫 𝔮 V : Type*} [Ring S] [Algebra ℚ S] [LieRing 𝔫] [LieAlgebra ℚ 𝔫] [LieRing 𝔮]
  [LieAlgebra ℚ 𝔮] [AddCommGroup V] [Module S V] [Module ℚ V]

/-- The vectors killed by the ideal `I` and by all products of `n` operators of `f`. -/
private def jetSubmodule (f : 𝔫 →ₗ⁅ℚ⁆ Module.End S V) (I : LieIdeal ℚ 𝔫) (n : ℕ) :
    Submodule S V :=
  wordKer f n ⊓ ⨅ x : I, LinearMap.ker (f x)

private theorem mem_jetSubmodule {f : 𝔫 →ₗ⁅ℚ⁆ Module.End S V} {I : LieIdeal ℚ 𝔫} {n : ℕ} {w : V} :
    w ∈ jetSubmodule f I n ↔ w ∈ wordKer f n ∧ ∀ x ∈ I, f x w = 0 := by
  simp [jetSubmodule]

/-- These vectors form a subrepresentation, since `I` is an ideal. -/
private theorem apply_mem_jetSubmodule (f : 𝔫 →ₗ⁅ℚ⁆ Module.End S V) (I : LieIdeal ℚ 𝔫) (n : ℕ)
    (y : 𝔫) {w : V} (hw : w ∈ jetSubmodule f I n) : f y w ∈ jetSubmodule f I n := by
  rw [mem_jetSubmodule] at hw ⊢
  refine ⟨mem_wordKer_succ f |>.1 (monotone_wordKer f n.le_succ hw.1) y, fun x hx ↦ ?_⟩
  have h := LinearMap.congr_fun (f.map_lie x y) w
  rwa [hw.2 _ (lie_mem_left ℚ 𝔫 I x y hx), LieRing.of_associative_ring_bracket,
    LinearMap.sub_apply, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, hw.2 x hx, map_zero,
    sub_zero, eq_comm] at h

/-- The representation of `𝔫` on `jetSubmodule f I n`. -/
private def jetRestrict (f : 𝔫 →ₗ⁅ℚ⁆ Module.End S V) (I : LieIdeal ℚ 𝔫) (n : ℕ) :
    𝔫 →ₗ⁅ℚ⁆ Module.End S (jetSubmodule f I n) where
  toFun x := (f x).restrict fun _ hw ↦ apply_mem_jetSubmodule f I n x hw
  map_add' x y := by ext; simp
  map_smul' q x := by ext; simp
  map_lie' {x y} := by ext; simp [LieRing.of_associative_ring_bracket]

private theorem coe_jetRestrict_apply (f : 𝔫 →ₗ⁅ℚ⁆ Module.End S V) (I : LieIdeal ℚ 𝔫) (n : ℕ)
    (x : 𝔫) (w : jetSubmodule f I n) : (jetRestrict f I n x w : V) = f x w :=
  LinearMap.coe_restrict_apply (fun _ hw ↦ apply_mem_jetSubmodule f I n x hw) w

private theorem le_ker_jetRestrict (f : 𝔫 →ₗ⁅ℚ⁆ Module.End S V) (I : LieIdeal ℚ 𝔫) (n : ℕ) :
    I ≤ (jetRestrict f I n).ker := fun x hx ↦ by
  rw [LieHom.mem_ker]
  ext w
  rw [coe_jetRestrict_apply, (mem_jetSubmodule.1 w.property).2 x hx, LinearMap.zero_apply,
    ZeroMemClass.coe_zero]

/-- On `jetSubmodule f I n` all products of `n` operators of the representation vanish. -/
private theorem range_jetRestrict_pow_subset (f : 𝔫 →ₗ⁅ℚ⁆ Module.End S V) (I : LieIdeal ℚ 𝔫)
    (n : ℕ) : Set.range (jetRestrict f I n) ^ n ⊆ {0} := by
  intro F hF
  obtain ⟨p, rfl⟩ := Set.mem_pow.1 hF
  choose q hq using fun i ↦ (p i).property
  have hpq : (fun i ↦ (p i : Module.End S (jetSubmodule f I n))) = jetRestrict f I n ∘ q :=
    funext fun i ↦ (hq i).symm
  rw [Set.mem_singleton_iff, hpq, ← List.map_ofFn]
  refine LinearMap.ext fun w ↦ (mem_wordKer_iff (jetRestrict f I n)).1 ?_ _ List.length_ofFn
  have hg (x : 𝔫) : (jetSubmodule f I n).subtype ∘ₗ jetRestrict f I n x =
      f x ∘ₗ (jetSubmodule f I n).subtype :=
    LinearMap.ext fun w ↦ coe_jetRestrict_apply f I n x w
  rw [← comap_wordKer_of_injective hg (Submodule.subtype_injective _)]
  exact (mem_jetSubmodule.1 w.property).1

/-- On `jetSubmodule f I n` the exponential of `f x` is the exponential of a nilpotent
endomorphism. -/
private theorem coe_exp_jetRestrict_apply (f : 𝔫 →ₗ⁅ℚ⁆ Module.End S V) (I : LieIdeal ℚ 𝔫) (n : ℕ)
    {x : 𝔫} (hx : ∀ w, ∃ m, (f x ^ m) w = 0) (w : jetSubmodule f I n) :
    (IsNilpotent.exp (jetRestrict f I n x) w : V) = locallyNilpotentExp (f x) hx w := by
  have hnil : IsNilpotent (jetRestrict f I n x) :=
    ⟨n, range_jetRestrict_pow_subset f I n (Set.pow_mem_pow ⟨x, rfl⟩)⟩
  rw [← locallyNilpotentExp_eq_exp _ hnil, LinearEquiv.coe_toLinearMap]
  exact map_locallyNilpotentExp _ _ _ (jetSubmodule f I n).subtype
    (fun w ↦ coe_jetRestrict_apply f I n x w) w

/-- **The Baker–Campbell–Hausdorff formula at a vector killed by long products.** Let `f` be a
representation of a rational Lie algebra `𝔫`, let `v` be a vector killed by all products of `n`
operators of `f`, and let `π` be a homomorphism from `𝔫` to a nilpotent Lie algebra whose kernel
kills `v`. If `π z` is the BCH product of `π x` and `π y`, and `f x`, `f y`, `f z` are locally
nilpotent, then `exp (f z) v = exp (f x) (exp (f y) v)`. -/
theorem locallyNilpotentExp_apply_eq_of_map_eq_bch [LieRing.IsNilpotent 𝔮]
    (f : 𝔫 →ₗ⁅ℚ⁆ Module.End S V) (π : 𝔫 →ₗ⁅ℚ⁆ 𝔮) {v : V} {n : ℕ} (hvn : v ∈ wordKer f n)
    (hv : ∀ x, π x = 0 → f x v = 0) {x y z : 𝔫} (hz : π z = bch (π x) (π y))
    (hfx : ∀ w, ∃ m, (f x ^ m) w = 0) (hfy : ∀ w, ∃ m, (f y ^ m) w = 0)
    (hfz : ∀ w, ∃ m, (f z ^ m) w = 0) :
    locallyNilpotentExp (f z) hfz v =
      locallyNilpotentExp (f x) hfx (locallyNilpotentExp (f y) hfy v) := by
  have hvW : v ∈ jetSubmodule f π.ker (n + 1) :=
    mem_jetSubmodule.2 ⟨monotone_wordKer f n.le_succ hvn, fun x hx ↦ hv x (LieHom.mem_ker.1 hx)⟩
  -- The representation on `jetSubmodule f π.ker (n + 1)` factors through the nilpotent `𝔫 ⧸ π.ker`.
  have hπ : Function.Injective (LieIdeal.liftQ π.ker π le_rfl) :=
    (LieIdeal.liftQ_injective_iff _ _ _).2 le_rfl
  have : LieRing.IsNilpotent (𝔫 ⧸ π.ker) := hπ.lieAlgebra_isNilpotent
  have hz' : (LieSubmodule.Quotient.mk z : 𝔫 ⧸ π.ker) =
      bch (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y) := hπ <| by
    simp only [LieHom.map_bch, LieIdeal.liftQ_apply, hz]
  have hrange : Set.range (LieIdeal.liftQ π.ker _ (le_ker_jetRestrict f π.ker (n + 1))) =
      Set.range (jetRestrict f π.ker (n + 1)) := by
    rw [← (LieIdeal.surjective_mkQ π.ker).range_comp, ← LieHom.coe_comp, LieIdeal.liftQ_mkQ]
  have h := LieHom.exp_map_bch (LieIdeal.liftQ π.ker _ (le_ker_jetRestrict f π.ker (n + 1)))
    (hrange ▸ range_jetRestrict_pow_subset f π.ker (n + 1))
    (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y)
  rw [← hz'] at h
  simp only [LieIdeal.liftQ_apply] at h
  simpa only [_root_.mul_apply_eq_comp, coe_exp_jetRestrict_apply f _ _ hfx,
    coe_exp_jetRestrict_apply f _ _ hfy, coe_exp_jetRestrict_apply f _ _ hfz] using
    congrArg Subtype.val (LinearMap.congr_fun h ⟨v, hvW⟩)

end LieHom
