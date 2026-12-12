/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.LocalNorm
import TauCeti.Analysis.Normed.Field.Powers

/-!
# Local norms at a finite place from limits of global norms

For a finite extension `L` of a number field `K` and a finite place `v` of `K`, this file shows
that `x ∈ Kˣ` is a local norm at `v`, that is a norm from the local étale algebra `K_v ⊗[K] L`,
as soon as its image in `K_v` is a limit of global norms `N_{L/K}(y)`, `y ∈ L`.

The `[L : K]`-th powers of `K_vˣ` are local norms (the norm of a scalar) and are open in `K_vˣ`
(`TauCeti.isOpen_range_powMonoidHom_units`), so the local norms form an open, hence closed,
subgroup of `K_vˣ`. Since the units are open in `K_v`, the local norms together with `0` form a
closed subset of `K_v`. It contains the image of every global norm, hence their closure: a nonzero
element of the closure of `N_{L/K}(L)` in `K_v` is a local norm.

The corresponding statements at the infinite places are
`TauCeti.GlobalNumberFields.isInfiniteLocalNorm_of_pos` and
`TauCeti.GlobalNumberFields.isInfiniteLocalNorm_of_isTotallyPositive`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.isOpen_range_finiteLocalNormMap`: the local norms at a
  finite place form an open subgroup of `K_vˣ`.
* `IsDedekindDomain.HeightOneSpectrum.isFiniteLocalNorm_of_mem_closure`: if the image of
  `x ∈ Kˣ` in `K_v` lies in the closure of the image of `N_{L/K}(L)`, then `x` is a local norm
  at `v`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §2.
-/

public section
noncomputable section

open NumberField TauCeti.GlobalNumberFields
open scoped TensorProduct

namespace IsDedekindDomain.HeightOneSpectrum

variable {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **The local norms at a finite place form an open subgroup.** For a finite extension `L/K`
and a finite place `v` of the number field `K`, the norms from `K_v ⊗[K] L` contain the
`[L : K]`-th powers, which are open in `K_vˣ`. -/
theorem isOpen_range_finiteLocalNormMap (v : HeightOneSpectrum (𝓞 K)) :
    IsOpen ((finiteLocalNormMap K L v).range : Set (v.adicCompletion K)ˣ) := by
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  exact Subgroup.isOpen_mono
    (TauCeti.Algebra.range_powMonoidHom_le_range_normUnits_baseChange K L (v.adicCompletion K))
    (TauCeti.isOpen_range_powMonoidHom_units (Nat.cast_ne_zero.2 Module.finrank_pos.ne'))

/-- **Elements of the closure of the norms are local norms.** For a finite extension `L` of a
number field `K` and a finite place `v` of `K`, if the image of `x ∈ Kˣ` in `K_v` lies in the
closure of the image of `N_{L/K}(L)`, then `x` is a norm from `K_v ⊗[K] L`. -/
theorem isFiniteLocalNorm_of_mem_closure (v : HeightOneSpectrum (𝓞 K)) {x : Kˣ}
    (hx : algebraMap K (v.adicCompletion K) x ∈
      closure (Set.range fun y : L ↦ algebraMap K (v.adicCompletion K) (Algebra.norm K y))) :
    IsFiniteLocalNorm K L v x := by
  by_contra hxN
  rw [isFiniteLocalNorm_def] at hxN
  -- The units of `K_v` outside the local norms form an open subset `O` of `K_v` containing `x`.
  set O : Set (v.adicCompletion K) :=
    Units.val '' ((finiteLocalNormMap K L v).range : Set (v.adicCompletion K)ˣ)ᶜ
  have hO : IsOpen O := Units.isOpenMap_val _
    (Subgroup.isClosed_of_isOpen _ (v.isOpen_range_finiteLocalNormMap (L := L))).isOpen_compl
  obtain ⟨_, ⟨u, hu, rfl⟩, y, hy⟩ :=
    mem_closure_iff.1 hx O hO ⟨_, hxN, by simp⟩
  -- A norm `N_{L/K}(y)` that is a unit of `K_v` comes from `y ≠ 0`, and it is the norm of the
  -- unit `1 ⊗ y` of `K_v ⊗[K] L`.
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp only [Algebra.norm_zero, map_zero] at hy
    exact u.ne_zero hy.symm
  refine hu ⟨Units.map (Algebra.TensorProduct.includeRight : L →ₐ[K] _).toMonoidHom
    (Units.mk0 y hy0), Units.ext ?_⟩
  simp [hy]

end IsDedekindDomain.HeightOneSpectrum
