/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Projective.SequentialColimit
public import TauCeti.Algebra.Module.Projective.LocallyCyclic

/-!
# Projective dimension of countably generated locally cyclic modules

Let `M` be a torsion-free locally cyclic module over a domain `A`: `r • x = 0` forces `r = 0` or
`x = 0`, and the cyclic submodules `A ∙ x` form a directed family. If `M` is countably generated,
it is the union of an increasing sequence of cyclic submodules `A ∙ z₀ ⊆ A ∙ z₁ ⊆ ⋯`
(`Directed.exists_monotone_iSup_span_singleton_eq_top`), each free of rank at most one. The
telescope sequence of this union shows that `M` has projective dimension at most `1`
(`Directed.hasProjectiveDimensionLE_one`). Since `M` is projective only when it is cyclic
(`Directed.projective_iff_isPrincipal_top`), a countably generated torsion-free locally cyclic
module that is not cyclic has projective dimension exactly `1`
(`Directed.projectiveDimension_eq_one`).

Osofsky's theorem says that a directed union of a chain of torsion-free cyclic modules that is not
cyclic has projective dimension `n + 1` exactly when it needs `ℵₙ` generators. The cyclic case is
`Directed.projective_iff_isPrincipal_top`: a nonzero module of this kind has projective dimension
`0` exactly when it is cyclic. The results here are one direction of the case `n = 0`: countable
generation gives projective dimension at most `1`, with equality when the module is not cyclic.
The converse needs Osofsky's lower bounds. For example, `ℚ` is a countably generated torsion-free
locally cyclic `ℤ`-module that is not cyclic, so it has projective dimension `1` over `ℤ`.

## References

* B. L. Osofsky, *Homological dimension and the continuum hypothesis*, Trans. Amer. Math. Soc.
  132 (1968), 217–230, Lemma 7.3 and Theorem 7.4, p. 227.
* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, Theorem 4.9, p. 438, one direction of the case `n = 0`.
-/

public section

open CategoryTheory

universe v u

namespace Directed

variable {A : Type u} [Ring A] [IsDomain A] {M : Type v} [AddCommGroup M] [Module A M]
  [Module.IsTorsionFree A M]

/-- A countably generated torsion-free locally cyclic module over a domain has projective dimension
at most `1`. -/
theorem hasProjectiveDimensionLE_one (h : Directed (· ≤ ·) fun x : M ↦ A ∙ x)
    {s : Set M} (hs : s.Countable) (hspan : Submodule.span A s = ⊤) :
    HasProjectiveDimensionLE (ModuleCat.of A M) 1 := by
  obtain _ | _ := subsingleton_or_nontrivial M
  · have := (ModuleCat.isZero_of_subsingleton (ModuleCat.of A M)).hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 _ (Nat.zero_le _)
  -- `a ↦ a • x` embeds `A` into `M` for `x ≠ 0`, so `ModuleCat.{v} A` has enough projectives.
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have : Small.{v} A := small_of_injective (smul_left_injective A hx)
  obtain ⟨z, hmono, htop⟩ := h.exists_monotone_iSup_span_singleton_eq_top hs hspan
  -- `M` is the colimit of the sequence of projective modules `A ∙ z n`.
  have := ModuleCat.hasProjectiveDimensionLT_succ_of_isColimit _
    (TauCeti.ModuleCat.submoduleCoconeIsColimit _ hmono ⊤ htop) 1 fun n ↦ by
      rw [TauCeti.ModuleCat.submoduleFunctor_obj]
      infer_instance
  rw [TauCeti.ModuleCat.submoduleCocone_pt] at this
  exact hasProjectiveDimensionLT_of_iso Submodule.topEquiv.toModuleIso 2

/-- A countably generated torsion-free locally cyclic module over a domain that is not cyclic has
projective dimension `1`. -/
theorem projectiveDimension_eq_one (h : Directed (· ≤ ·) fun x : M ↦ A ∙ x)
    {s : Set M} (hs : s.Countable) (hspan : Submodule.span A s = ⊤)
    (hM : ¬ (⊤ : Submodule A M).IsPrincipal) :
    projectiveDimension (ModuleCat.of A M) = 1 := by
  -- `M` is nonzero, as it is not cyclic, so `a ↦ a • x` embeds `A` into `M` for some `x ≠ 0`.
  obtain _ | _ := subsingleton_or_nontrivial M
  · exact absurd ⟨0, Subsingleton.elim _ _⟩ hM
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have : Small.{v} A := small_of_injective (smul_left_injective A hx)
  refine le_antisymm ((projectiveDimension_le_iff _ 1).mpr
    (h.hasProjectiveDimensionLE_one hs hspan)) ?_
  rw [← Nat.cast_one, projectiveDimension_ge_iff, ← projective_iff_hasProjectiveDimensionLT_one,
    ← IsProjective.iff_projective, h.projective_iff_isPrincipal_top]
  exact hM

end Directed
