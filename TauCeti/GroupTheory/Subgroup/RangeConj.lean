/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.End

/-!
# Ranges and kernels of conjugate homomorphisms

If two group homomorphisms `f : G →* K` and `g : H →* K` agree up to conjugation by `c : K`
after reparametrising the source along a surjective homomorphism `e : G →* H`, that is
`f z = c * g (e z) * c⁻¹` for all `z`, then the range of `f` is the conjugate of the range of `g`
by `c`.

If two group homomorphisms `f` and `f'` are conjugate, then their composites with a homomorphism `g`
have the same kernel.

## Main results

* `MonoidHom.range_eq_map_conj`: the range of `f` is the image of the range of `g` under
  conjugation by `c`.
* `MonoidHom.ker_comp_eq_of_conj`: the kernels of `g ∘ f'` and `g ∘ f` agree if `f'` and `f` are
  conjugate.
-/

public section

namespace MonoidHom

/-- If `f z = c * g (e z) * c⁻¹` for a surjective homomorphism `e`, then the range of `f` is the
conjugate of the range of `g` by `c`. -/
theorem range_eq_map_conj {G H K : Type*} [Group G] [Group H] [Group K] (f : G →* K)
    (g : H →* K) (e : G →* H) (he : Function.Surjective e) (c : K)
    (h : ∀ z, f z = c * g (e z) * c⁻¹) :
    f.range = g.range.map (MulAut.conj c).toMonoidHom := by
  have hf : f = ((MulAut.conj c).toMonoidHom.comp g).comp e := by
    ext z
    simp [h]
  rw [hf, MonoidHom.range_comp, MonoidHom.range_eq_top.2 he, ← MonoidHom.range_eq_map,
    MonoidHom.range_comp]

/-- If `f'` is the conjugate of `f` by `c`, then the composites of `f'` and `f` with a homomorphism
`g` have the same kernel. -/
theorem ker_comp_eq_of_conj {G H M : Type*} [Group G] [Group H] [MulOneClass M] {f f' : G →* H}
    {c : H} (h : ∀ x, f' x = c * f x * c⁻¹) (g : H →* M) : (g.comp f').ker = (g.comp f).ker := by
  ext x
  rw [← comap_ker, ← comap_ker, Subgroup.mem_comap, Subgroup.mem_comap, h,
    g.normal_ker.mem_comm_iff, inv_mul_cancel_left]

end MonoidHom
