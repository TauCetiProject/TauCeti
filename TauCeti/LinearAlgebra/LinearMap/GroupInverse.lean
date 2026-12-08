/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection

/-!
# The group inverse of a linear map whose range and kernel are complementary

Let `f : M → M` be a linear endomorphism whose range and kernel are complementary submodules,
`M = range f ⊕ ker f`, and write `Π = (ker f).projection (range f)` for the projection onto the
kernel along the range. Then `f` restricts to a linear automorphism of `range f`, and the **group
inverse** `f^#` of `f` (`LinearMap.groupInverse`) inverts this automorphism after projecting onto
`range f` along `ker f`. It vanishes on `ker f`, takes values in `range f` and

`f (f^# x) = x - Π x`, `f^# (f x) = x - Π x`

(`LinearMap.apply_groupInverse`, `LinearMap.groupInverse_apply`). These characterize it: `f^# x` is
the only `u ∈ range f` with `f u = x - Π x` (`LinearMap.groupInverse_eq_iff`). In the language of
Drazin, `f` has index at most one, and `f^#` is its Drazin inverse; it commutes with `f`
(`LinearMap.commute_groupInverse`) and with every linear map intertwining `f`
(`LinearMap.groupInverse_comp_of_comp_eq`).

This is the algebraic form of the **Green operator** of a Laplacian. On the smooth sections of a
bundle over a compact manifold, the range and kernel of an elliptic formally self-adjoint Laplacian
`Δ` are complementary; `Π` is the projection onto the harmonic sections and `G = Δ^#` satisfies
`Δ G = G Δ = 1 - Π`. If moreover `Δ = P P' + Q' Q` is the Laplacian of a complex
`M₁ --P--> M₂ --Q--> M₃` with maps `P'`, `Q'` going back, then every `x` with `Q x = 0` satisfies
`P (P' (G x)) = x - Π x` (`LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_ker`), as
soon as `Q ∘ P = 0`, the range of `Q'` meets the kernel of `Q` trivially and the harmonic elements
are killed by `Q`. So `P' ∘ G` chooses a primitive of every element of the range of `P`.

## Main definitions

* `LinearMap.groupInverse f h`: the group inverse of `f`, for `h : IsCompl (range f) (ker f)`.

## Main results

* `LinearMap.apply_groupInverse`, `LinearMap.groupInverse_apply`: `f f^# = f^# f = 1 - Π`.
* `LinearMap.groupInverse_eq_iff`: the characterization of `f^# x`.
* `LinearMap.ker_groupInverse`, `LinearMap.range_groupInverse`: `f^#` has the kernel and the range
  of `f`; in particular `f^# = 0` exactly when `f = 0` (`LinearMap.groupInverse_eq_zero_iff`).
* `LinearMap.projection_comp_of_comp_eq`, `LinearMap.groupInverse_comp_of_comp_eq`: a linear map
  intertwining two such endomorphisms intertwines their kernel projections and group inverses.
* `LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_ker`: the primitive given by the group
  inverse of the Laplacian of a complex.

## References

* M. P. Drazin, *Pseudo-inverses in associative rings and semigroups*, Amer. Math. Monthly **65**
  (1958), 506–514.
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94, §6.10
  (the Green operator).
-/

public section

noncomputable section

namespace LinearMap

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {f : M →ₗ[R] M} (h : IsCompl (range f) (ker f))

/-- `f` as an endomorphism of its range. -/
private def restrictRange (f : M →ₗ[R] M) : range f →ₗ[R] range f :=
  f.restrict fun x _ ↦ mem_range_self f x

/-- If the range and the kernel of `f` are complementary, `f` restricts to an automorphism of its
range. -/
private theorem bijective_restrictRange (h : IsCompl (range f) (ker f)) :
    Function.Bijective (restrictRange f) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · -- An element of the range killed by `f` lies in the range and in the kernel.
    exact Submodule.disjoint_def.1 h.disjoint _ x.property
      (mem_ker.2 (congrArg Subtype.val hx))
  · -- `f` takes the same value at `z` and at its component in the range.
    obtain ⟨z, hz⟩ := y.property
    refine ⟨(range f).projectionOnto (ker f) h z, Subtype.ext ?_⟩
    have hk := mem_ker.1 (Submodule.sub_projection_mem h z)
    rw [map_sub, sub_eq_zero] at hk
    exact hk.symm.trans hz

/-- The **group inverse** of a linear endomorphism `f` whose range and kernel are complementary:
it vanishes on `ker f` and inverts `f` on `range f`. For the projection `Π` onto `ker f` along
`range f`, `f^# x` is the only element `u` of `range f` with `f u = x - Π x`
(`LinearMap.groupInverse_eq_iff`). -/
def groupInverse (f : M →ₗ[R] M) (h : IsCompl (range f) (ker f)) : M →ₗ[R] M :=
  (range f).subtype ∘ₗ (LinearEquiv.ofBijective _ (bijective_restrictRange h)).symm.toLinearMap ∘ₗ
    (range f).projectionOnto (ker f) h

/-- The group inverse takes values in the range of `f`. -/
theorem groupInverse_apply_mem_range (x : M) : f.groupInverse h x ∈ range f :=
  ((LinearEquiv.ofBijective _ (bijective_restrictRange h)).symm
    ((range f).projectionOnto (ker f) h x)).property

/-- The group inverse takes values in the kernel of the projection onto `ker f` along `range f`. -/
@[simp]
theorem projection_groupInverse (x : M) :
    (ker f).projection (range f) h.symm (f.groupInverse h x) = 0 :=
  Submodule.projection_apply_of_mem_right h.symm (groupInverse_apply_mem_range h x)

/-- **`f f^# = 1 - Π`**: the group inverse inverts `f` up to the projection `Π` onto `ker f` along
`range f`. -/
@[simp]
theorem apply_groupInverse (x : M) :
    f (f.groupInverse h x) = x - (ker f).projection (range f) h.symm x := by
  have hx := congrArg Subtype.val
    ((LinearEquiv.ofBijective _ (bijective_restrictRange h)).apply_symm_apply
      ((range f).projectionOnto (ker f) h x))
  rw [Submodule.projection_eq_self_sub_projection, sub_sub_cancel]
  exact hx

/-- **Uniqueness.** `f^# x` is the only element `u` of the range of `f` with `f u = x - Π x`. -/
theorem groupInverse_eq_iff {x u : M} :
    f.groupInverse h x = u ↔
      u ∈ range f ∧ f u = x - (ker f).projection (range f) h.symm x := by
  refine ⟨fun hu ↦ hu ▸ ⟨groupInverse_apply_mem_range h x, apply_groupInverse h x⟩,
    fun ⟨hu, hfu⟩ ↦ ?_⟩
  -- The difference of `f^# x` and `u` lies in the range and in the kernel.
  rw [← sub_eq_zero]
  refine Submodule.disjoint_def.1 h.disjoint _ (sub_mem (groupInverse_apply_mem_range h x) hu) ?_
  rw [mem_ker, map_sub, apply_groupInverse, hfu, sub_self]

/-- **`f^# f = 1 - Π`**: the group inverse is a left inverse of `f` up to the projection `Π` onto
`ker f` along `range f`. -/
@[simp]
theorem groupInverse_apply (x : M) :
    f.groupInverse h (f x) = x - (ker f).projection (range f) h.symm x := by
  refine (groupInverse_eq_iff h).2 ⟨Submodule.sub_projection_mem h.symm x, ?_⟩
  rw [map_sub, mem_ker.1 (Submodule.projection_apply_mem h.symm x),
    Submodule.projection_apply_of_mem_right h.symm (mem_range_self f x)]

/-- The group inverse commutes with `f`. -/
theorem commute_groupInverse : Commute f (f.groupInverse h) :=
  LinearMap.ext fun x ↦ (apply_groupInverse h x).trans (groupInverse_apply h x).symm

/-- The group inverse vanishes exactly on the kernel of `f`. -/
theorem groupInverse_apply_eq_zero_iff {x : M} : f.groupInverse h x = 0 ↔ x ∈ ker f := by
  rw [groupInverse_eq_iff, map_zero, eq_comm (a := (0 : M)), sub_eq_zero, eq_comm,
    Submodule.projection_eq_self_iff]
  exact and_iff_right (zero_mem _)

/-- The kernel of the group inverse is the kernel of `f`. -/
@[simp]
theorem ker_groupInverse : ker (f.groupInverse h) = ker f :=
  Submodule.ext fun _ ↦ mem_ker.trans (groupInverse_apply_eq_zero_iff h)

/-- The range of the group inverse is the range of `f`. -/
@[simp]
theorem range_groupInverse : range (f.groupInverse h) = range f := by
  refine le_antisymm (range_le_iff_comap.2 (eq_top_iff.2 fun x _ ↦
    groupInverse_apply_mem_range h x)) fun y hy ↦ ⟨f y, ?_⟩
  rw [groupInverse_apply, Submodule.projection_apply_of_mem_right h.symm hy, sub_zero]

/-- The group inverse is zero exactly when `f` is zero, that is when the kernel of `f`, on which
the group inverse vanishes, is everything. -/
theorem groupInverse_eq_zero_iff : f.groupInverse h = 0 ↔ f = 0 := by
  rw [← ker_eq_top, ker_groupInverse, ker_eq_top]

/-- **Intertwining the kernel projections.** If `T : M → N` intertwines `f` and `f'`, both with
complementary range and kernel, then `T` intertwines the projections onto their kernels along their
ranges. -/
theorem projection_comp_of_comp_eq {f' : N →ₗ[R] N} (h' : IsCompl (range f') (ker f'))
    {T : M →ₗ[R] N} (hT : f' ∘ₗ T = T ∘ₗ f) :
    (ker f').projection (range f') h'.symm ∘ₗ T = T ∘ₗ (ker f).projection (range f) h.symm := by
  ext x
  -- `T x` splits into `T (Π x)`, killed by `f'`, and `T (x - Π x) = T (f (f^# x))`, in the range.
  have hker : T ((ker f).projection (range f) h.symm x) ∈ ker f' := by
    rw [mem_ker, ← comp_apply, hT, comp_apply, mem_ker.1 (Submodule.projection_apply_mem _ x),
      map_zero]
  have hrange : T (x - (ker f).projection (range f) h.symm x) ∈ range f' := by
    rw [← apply_groupInverse h, ← comp_apply T, ← hT, comp_apply]
    exact mem_range_self f' _
  rw [comp_apply, comp_apply, ← sub_add_cancel (T x) (T _), ← map_sub, map_add,
    Submodule.projection_apply_of_mem_right h'.symm hrange,
    Submodule.projection_apply_of_mem_left h'.symm hker, zero_add]

/-- **Intertwining the group inverses.** If `T : M → N` intertwines `f` and `f'`, both with
complementary range and kernel, then `T` intertwines their group inverses. -/
theorem groupInverse_comp_of_comp_eq {f' : N →ₗ[R] N} (h' : IsCompl (range f') (ker f'))
    {T : M →ₗ[R] N} (hT : f' ∘ₗ T = T ∘ₗ f) :
    f'.groupInverse h' ∘ₗ T = T ∘ₗ f.groupInverse h := by
  ext x
  rw [comp_apply, comp_apply, groupInverse_eq_iff]
  refine ⟨?_, ?_⟩
  · -- `f^# x = f (f^# (f^# x))` lies in the range of `f`, so `T (f^# x)` lies in that of `f'`.
    obtain ⟨y, hy⟩ := groupInverse_apply_mem_range h x
    rw [← hy, ← comp_apply T, ← hT, comp_apply]
    exact mem_range_self f' _
  · rw [← comp_apply f', hT, comp_apply, apply_groupInverse, map_sub, ← comp_apply T,
      ← projection_comp_of_comp_eq h h' hT, comp_apply]

/-! ### The Laplacian of a complex -/

section Complex

variable {M₁ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₃] [Module R M₃]
  {P : M₁ →ₗ[R] M} {P' : M →ₗ[R] M₁} {Q : M →ₗ[R] M₃} {Q' : M₃ →ₗ[R] M}

/-- **The group inverse of the Laplacian of a complex chooses primitives.** Let
`M₁ --P--> M --Q--> M₃` be linear maps with `Q ∘ P = 0`, with maps `P'` and `Q'` going back, and
let the range and kernel of the Laplacian `Δ = P P' + Q' Q` be complementary. If the range of `Q'`
meets the kernel of `Q` trivially and the kernel of `Δ` is killed by `Q`, then every `x` with
`Q x = 0` satisfies `P (P' (Δ^# x)) = x - Π x`, for the projection `Π` onto `ker Δ` along
`range Δ`. -/
theorem apply_apply_groupInverse_comp_add_comp_of_mem_ker
    (h : IsCompl (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker (P ∘ₗ P' + Q' ∘ₗ Q))) (hQP : Q ∘ₗ P = 0)
    (hQ' : Disjoint (range Q') (ker Q)) (hker : ker (P ∘ₗ P' + Q' ∘ₗ Q) ≤ ker Q) {x : M}
    (hx : x ∈ ker Q) :
    P (P' ((P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h x)) =
      x - (ker (P ∘ₗ P' + Q' ∘ₗ Q)).projection (range (P ∘ₗ P' + Q' ∘ₗ Q)) h.symm x := by
  set y := (P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h x
  have hy := apply_groupInverse h x
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply] at hy
  -- `Q' (Q y) = x - Π x - P (P' y)` is killed by `Q`, so it vanishes.
  have hQy : Q' (Q y) = 0 := by
    refine Submodule.disjoint_def.1 hQ' _ (mem_range_self Q' _) ?_
    rw [eq_sub_of_add_eq' hy, mem_ker, map_sub, map_sub, mem_ker.1 hx,
      mem_ker.1 (hker (Submodule.projection_apply_mem h.symm x)), ← LinearMap.comp_apply Q P, hQP,
      LinearMap.zero_apply, sub_self, sub_zero]
  rw [← hy, hQy, add_zero]

end Complex

end LinearMap
