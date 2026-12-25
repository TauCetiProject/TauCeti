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

For a nonzero finite algebra `L` over a number field `K` and a finite place `v`, this file shows
that `x ∈ Kˣ` is a local norm at `v`, that is a norm from the algebra `K_v ⊗[K] L`,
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

* `IsDedekindDomain.HeightOneSpectrum.isOpen_normGroup_adicCompletion`: the local norms at a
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

variable {K L : Type*} [Field K] [NumberField K] [Ring L] [Nontrivial L] [Algebra K L]
  [FiniteDimensional K L]

/-- **The local norms at a finite place form an open subgroup.** For a nonzero finite algebra `L/K`
and a finite place `v` of the number field `K`, the norms from `K_v ⊗[K] L` contain the
`[L : K]`-th powers, which are open in `K_vˣ`. -/
theorem isOpen_normGroup_adicCompletion (v : HeightOneSpectrum (𝓞 K)) :
    IsOpen (TauCeti.normGroup (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) :
      Set (v.adicCompletion K)ˣ) := by
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  exact Subgroup.isOpen_mono
    (TauCeti.range_powMonoidHom_le_normGroup_baseChange K L (v.adicCompletion K))
    (TauCeti.isOpen_range_powMonoidHom_units (Nat.cast_ne_zero.2 Module.finrank_pos.ne'))

/-- **Elements of the closure of the norms are local norms.** For a nonzero finite algebra `L` over
a number field `K` and a finite place `v` of `K`, if the image of `x ∈ Kˣ` in `K_v` lies in the
closure of the image of `N_{L/K}(L)`, then `x` is a norm from `K_v ⊗[K] L`. -/
theorem isFiniteLocalNorm_of_mem_closure (v : HeightOneSpectrum (𝓞 K)) {x : Kˣ}
    (hx : algebraMap K (v.adicCompletion K) x ∈
      closure (Set.range fun y : L ↦ algebraMap K (v.adicCompletion K) (Algebra.norm K y))) :
    IsFiniteLocalNorm K L v x := by
  by_contra hxN
  rw [isFiniteLocalNorm_def] at hxN
  -- The units of `K_v` outside the local norms form an open subset `O` of `K_v` containing `x`.
  set O : Set (v.adicCompletion K) :=
    Units.val '' (↑(TauCeti.normGroup (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)))ᶜ
  have hO : IsOpen O := Units.isOpenMap_val _
    (Subgroup.isClosed_of_isOpen _ (v.isOpen_normGroup_adicCompletion (L := L))).isOpen_compl
  obtain ⟨_, ⟨u, hu, rfl⟩, y, hy⟩ :=
    mem_closure_iff.1 hx O hO ⟨_, hxN, by simp⟩
  refine hu (TauCeti.mem_normGroup_of_norm_eq (x := 1 ⊗ₜ[K] y) ?_)
  rw [TauCeti.Algebra.norm_baseChange_tmul]
  exact hy

end IsDedekindDomain.HeightOneSpectrum
