/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.Module.Submodule.Saturation
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.Dual.Basic

/-!
# Finiteness of torsionless modules

A module `M` over a commutative ring `R` is *torsionless* when the evaluation map
`Module.Dual.eval R M` into its double dual is injective, that is, when linear functionals
`M → R` separate the points of `M`; see `TauCeti.Module.Dual.injective_eval_iff`. For a finitely
generated module over a domain this is the same as being torsion-free, but without finite
generation it is stronger: `ℚ` is a torsion-free `ℤ`-module of rank one with no nonzero functional.

Over a Noetherian ring torsionless modules have no room for unbounded denominators. A functional on
the saturation of a finitely generated submodule `P` is determined by its restriction to `P`, so
these functionals form a finitely generated module, and the saturation embeds in the dual of that
module. Hence the saturation of `P` is finitely generated
(`Submodule.FG.saturation_nonZeroDivisors`), and over a Noetherian domain a torsionless module of
finite rank is finitely generated (`Module.Finite.of_injective_dual_eval`).

## References

* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §4, for torsionless modules.
-/

public section

open Module Cardinal

variable {R M : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]

/-- Over a Noetherian ring, let `M` be a module whose points are separated by linear functionals.
Then the saturation of a finitely generated submodule of `M` by the nonzerodivisors of the ring is
finitely generated. For projective `M` the hypothesis is `Module.eval_apply_injective`. -/
theorem Submodule.FG.saturation_nonZeroDivisors {P : Submodule R M} (hP : P.FG)
    (hM : Function.Injective (Dual.eval R M)) : (saturation (nonZeroDivisors R) P).FG := by
  let N := saturation (nonZeroDivisors R) P
  have hPN : P ≤ N := (saturation (nonZeroDivisors R)).le_closure P
  have : Module.Finite R P := .of_fg hP
  -- a functional on the saturation is determined by its restriction to `P`
  have hres : Function.Injective (inclusion hPN).dualMap :=
    dualMap_inclusion_injective_of_forall_exists_smul_mem hPN fun x hx ↦ by
      obtain ⟨r, hr, hrx⟩ := mem_saturation_iff.1 hx
      exact ⟨r, (isRegular_iff_mem_nonZeroDivisors.2 hr).left, hrx⟩
  have : Module.Finite R (Dual R N) := .of_injective _ hres
  refine Module.Finite.iff_fg.1 (.of_injective (Dual.eval R N) fun x y hxy ↦ ?_)
  exact Subtype.ext (hM (LinearMap.ext fun φ ↦ LinearMap.congr_fun hxy (φ.domRestrict N)))

/-- Over a Noetherian domain, a module of finite rank whose points are separated by linear
functionals is finitely generated. -/
theorem Module.Finite.of_injective_dual_eval [IsDomain R]
    (hM : Function.Injective (Dual.eval R M)) (hrank : Module.rank R M < ℵ₀) :
    Module.Finite R M := by
  obtain ⟨s, hli, hs⟩ := exists_maximal_linearIndepOn R (id : M → M)
  have hfin : s.Finite :=
    mk_set_lt_aleph0_iff.1 (hli.linearIndependent.cardinal_le_rank.trans_lt hrank)
  have h := (Submodule.fg_span hfin).saturation_nonZeroDivisors hM
  rwa [(Submodule.eq_top_iff' (p := Submodule.saturation _ _)).2 fun x ↦ ?_,
    ← Module.finite_def] at h
  by_cases hx : x ∈ s
  · exact Submodule.mem_saturation_of_mem (Submodule.subset_span hx)
  · obtain ⟨a, ha, hax⟩ := hs x hx
    exact Submodule.mem_saturation_iff.2 ⟨a, mem_nonZeroDivisors_of_ne_zero ha, by simpa using hax⟩
