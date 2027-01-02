/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.LinearAlgebra.Span.Basic
public import TauCeti.LinearAlgebra.Span.LocallyCyclic
import TauCeti.RingTheory.Finiteness.Projective

/-!
# Projective locally cyclic modules

A module `M` over a semiring `A` is *locally cyclic* when its cyclic submodules `A ∙ x` form a
directed family (see `TauCeti.LinearAlgebra.Span.LocallyCyclic`).

Over a semiring without zero divisors, a nonzero linear functional on a locally cyclic module
vanishes at no nonzero element (`LinearMap.eq_zero_of_apply_eq_zero_of_directed`). So in a dual
basis of a projective locally cyclic module, the coordinate functionals that do not vanish at a
fixed nonzero element are the only nonzero ones. Hence the module is finitely generated
(`Module.Finite.of_projective_of_forall_comp_eq_zero`), and then cyclic
(`Directed.isPrincipal_top_of_projective`). Conversely, a cyclic module `A ∙ x` that
is torsion-free over a domain is free of rank at most one (`Submodule.free_span_singleton`),
hence projective (`Module.Projective.of_free`).
So a torsion-free locally cyclic module over a domain is projective exactly when it is cyclic
(`Directed.projective_iff_isPrincipal_top`). For nonzero modules, this is the projective
dimension `0` case of Osofsky's computation of the projective dimension of such modules from the
number of generators they need.

## Main results

* `Directed.isPrincipal_top_of_projective`: over a semiring without zero divisors, a projective
  locally cyclic module is cyclic.
* `Directed.projective_iff_isPrincipal_top`: a torsion-free locally cyclic module over a domain is
  projective if and only if it is cyclic.

## References

* B. L. Osofsky, *Homological dimension and the continuum hypothesis*, Trans. Amer. Math. Soc.
  132 (1968), 217–230, Lemma 7.3, p. 227, for a countable chain of cyclic submodules over a ring
  with no zero divisors.
* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, Theorem 4.9, p. 438, the case `n = -1`.
-/

public section

variable {A M : Type*}

namespace Directed

open Submodule in
/-- Over a semiring without zero divisors, a projective locally cyclic module is cyclic. -/
theorem isPrincipal_top_of_projective [Semiring A] [AddCommMonoid M] [Module A M]
    [NoZeroDivisors A] [Module.Projective A M]
    (h : Directed (· ≤ ·) fun x : M ↦ A ∙ x) : (⊤ : Submodule A M).IsPrincipal := by
  obtain _ | _ := subsingleton_or_nontrivial M
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  -- A functional that vanishes on `A ∙ x` is zero, so `M` is finitely generated.
  have : Module.Finite A M :=
    .of_projective_of_forall_comp_eq_zero (LinearMap.toSpanSingleton A M x) fun φ hφ ↦
      φ.eq_zero_of_apply_eq_zero_of_directed h hx (by simpa using LinearMap.congr_fun hφ 1)
  obtain ⟨T, hT⟩ := Module.finite_def.mp this
  -- The finitely many generators in `T` lie in one cyclic submodule `A ∙ z`.
  obtain ⟨z, hz⟩ := h.finset_le T
  exact ⟨z, (top_le_iff.mp
    (hT ▸ span_le.mpr fun m hm ↦ hz m hm (mem_span_singleton_self m))).symm⟩

/-- A torsion-free locally cyclic module over a domain is projective if and only if it is
cyclic. -/
theorem projective_iff_isPrincipal_top [Ring A] [IsDomain A] [AddCommGroup M] [Module A M]
    [Module.IsTorsionFree A M]
    (h : Directed (· ≤ ·) fun x : M ↦ A ∙ x) :
    Module.Projective A M ↔ (⊤ : Submodule A M).IsPrincipal :=
  ⟨fun _ ↦ h.isPrincipal_top_of_projective, fun ⟨_, hz⟩ ↦
    .of_equiv' ((LinearEquiv.ofEq _ _ hz).symm.trans Submodule.topEquiv)⟩

end Directed
