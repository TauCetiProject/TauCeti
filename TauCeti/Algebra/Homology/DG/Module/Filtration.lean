/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Int.Init
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.Directed
import Mathlib.Tactic.Abel

/-!
# Comparing filtered complexes on their graded pieces

Let `M` and `N` be `R`-modules with square-zero differentials `dM` and `dN`, and let `f : M → N`
commute with them. We say that the relative cycles of `f` are relative boundaries when every pair
`(u, w)` with `dM u = 0` and `f u = dN w` is of the form `(dM u', f u' + dN w')`: for a degree-zero
map of differential graded modules this is the acyclicity of the mapping cone of `f`, written on
elements, so it says that `f` is a quasi-isomorphism (compare
`TauCeti.DGRightModuleHom.isQuasiIso_iff_forall_exists`). The same statement, with `u` and `u'` in
a submodule `M₁` and `w` and `w'` in a submodule `N₁`, says that `f` is a quasi-isomorphism from
`M₁` to `N₁` when these are subcomplexes with `f(M₁) ⊆ N₁`; and with the equations only required
modulo submodules `M₀ ≤ M₁` and `N₀ ≤ N₁`, that `f` is a quasi-isomorphism from `M₁ / M₀` to
`N₁ / N₀`.

This file proves the **comparison theorem for filtered complexes** in this element form. For one
step (`TauCeti.exists_differential_eq_and_add_eq_of_le`): if the relative cycles of `f` from `M₀`
to `N₀` are relative boundaries there, and so are those from `M₁` to `N₁` modulo `M₀` and `N₀`,
then the relative cycles of `f` from `M₁` to `N₁` are relative boundaries there. This is the five
lemma for the short exact sequences `0 → M₀ → M₁ → M₁ / M₀ → 0` and `0 → N₀ → N₁ → N₁ / N₀ → 0`,
written as a chase on elements so that no quotient complex is formed. Iterating along increasing
filtrations `F` of `M` and `G` of `N` indexed by `ℤ`, starting from a stage `q₀`, gives the same
conclusion at every later stage (`TauCeti.exists_differential_eq_and_add_eq_of_monotone`), and
when both filtrations are exhaustive, for `f` itself
(`TauCeti.exists_differential_eq_and_add_eq_of_iSup_eq_top`): a map of filtered complexes that is
a quasi-isomorphism on the graded pieces, between filtrations that are exhaustive and start with a
stage on which it is a quasi-isomorphism, is a quasi-isomorphism.

That `f` is a quasi-isomorphism from `M₁ / M₀` to `N₁ / N₀` in this sense is the predicate
`TauCeti.IsRelativeQuasiIso`. The same chase runs modulo a base stage
(`TauCeti.IsRelativeQuasiIso.trans` and its iterates): a map that is a quasi-isomorphism on the
graded pieces above the stage `q₀` is a quasi-isomorphism from `M / F q₀` to `N / G q₀`
(`TauCeti.exists_differential_sub_mem_and_add_sub_mem_of_iSup_eq_top`), with nothing asked on the
stage `q₀` itself. This is the comparison of the relative complexes of a pair.

For three stages `Mb ≤ M₀ ≤ M₁` and `Nb ≤ N₀ ≤ N₁`, one step of the comparison relative to a base
composes the quasi-isomorphisms from `M₀ / Mb` to `N₀ / Nb` and from `M₁ / M₀` to `N₁ / N₀` to one
from `M₁ / Mb` to `N₁ / Nb`. The other two cases of two out of three hold too: either of the first
two can be cancelled from the third
(`TauCeti.IsRelativeQuasiIso.cancel_left`, `TauCeti.IsRelativeQuasiIso.cancel_right`). When
`M₁ ≤ M₀` and `N₁ / N₀` is acyclic there is nothing to compare
(`TauCeti.IsRelativeQuasiIso.of_le_of_forall_exists`).

Such a map also identifies the images of the stages in homology
(`TauCeti.exists_sub_differential_mem_iff`). If `f` carries `M₁` into `N₁`, is surjective in
homology from `M₁` to `N₁` and injective in homology from `M` to `N`, as a quasi-isomorphism both
on the stage and globally is, then a cycle `u` of `M` is homologous to an element of `M₁` exactly
when `f u` is homologous to an element of `N₁`: the class of `u` comes from `M₁` exactly when the
class of `f u` comes from `N₁`.

No grading is used, and the submodules need not be stable under the differentials, nor need `f`
preserve the filtrations: the hypotheses are statements about elements. This is the form in which
the comparison maps of Brown's twisted tensor products, filtered by the cells of a CW complex on
one side and by the preimages of its skeleta on the other, are shown to be quasi-isomorphisms one
skeleton at a time, as in the Serre spectral sequence.

## Main definitions

* `TauCeti.IsRelativeQuasiIso`: every relative cycle of `f` from `M₁` to `N₁` modulo `M₀` and `N₀`
  is a relative boundary there.

## Main results

* `TauCeti.exists_differential_eq_and_add_eq_of_le`: one step of the comparison.
* `TauCeti.exists_differential_eq_and_add_eq_of_monotone`: the comparison at every stage of two
  increasing filtrations.
* `TauCeti.exists_differential_eq_and_add_eq_of_iSup_eq_top`: the comparison for exhaustive
  filtrations.
* `TauCeti.IsRelativeQuasiIso.trans`,
  `TauCeti.exists_differential_sub_mem_and_add_sub_mem_of_monotone`,
  `TauCeti.exists_differential_sub_mem_and_add_sub_mem_of_iSup_eq_top`: the same, modulo a base
  stage.
* `TauCeti.IsRelativeQuasiIso.cancel_left`, `TauCeti.IsRelativeQuasiIso.cancel_right`:
  cancellation of the lower or the upper of two successive steps.
* `TauCeti.IsRelativeQuasiIso.of_le_of_forall_exists`: a step which adds nothing to the source and
  an acyclic quotient to the target.
* `TauCeti.exists_sub_differential_mem_iff`: a map injective in homology and surjective in
  homology on a stage detects the classes coming from that stage.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Theorem 5.5.11 (the comparison theorem for filtered complexes).
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

namespace TauCeti

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}

/-- **A quasi-isomorphism between quotients, on elements.** Every relative cycle `(u, w)` of
`f : M → N` from `M₁` to `N₁` modulo `M₀` and `N₀`, with `dM u ∈ M₀` and `f u - dN w ∈ N₀`, is a
relative boundary `(dM u', f u' + dN w')` modulo `M₀` and `N₀`, with `u' ∈ M₁` and `w' ∈ N₁`. When
`M₀ ≤ M₁` and `N₀ ≤ N₁` are subcomplexes preserved by the chain map `f`, this says that `f` is a
quasi-isomorphism from `M₁ / M₀` to `N₁ / N₀`. -/
def IsRelativeQuasiIso (f : M →ₗ[R] N) (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) (M₀ M₁ : Submodule R M)
    (N₀ N₁ : Submodule R N) : Prop :=
  ∀ u ∈ M₁, ∀ w ∈ N₁, dM u ∈ M₀ → f u - dN w ∈ N₀ →
    ∃ u' ∈ M₁, ∃ w' ∈ N₁, dM u' - u ∈ M₀ ∧ f u' + dN w' - w ∈ N₀

/-- `f` is a quasi-isomorphism from `M₁` modulo `M₀` to `N₁` modulo `N₀` exactly when every relative
cycle between them is a relative boundary. -/
theorem isRelativeQuasiIso_iff {M₀ M₁ : Submodule R M} {N₀ N₁ : Submodule R N} :
    IsRelativeQuasiIso f dM dN M₀ M₁ N₀ N₁ ↔
      ∀ u ∈ M₁, ∀ w ∈ N₁, dM u ∈ M₀ → f u - dN w ∈ N₀ →
        ∃ u' ∈ M₁, ∃ w' ∈ N₁, dM u' - u ∈ M₀ ∧ f u' + dN w' - w ∈ N₀ :=
  Iff.rfl

namespace IsRelativeQuasiIso

/-- **One step of the comparison of filtered complexes, relative to a base.** Let `f : M → N`
commute with the square-zero differentials `dM` and `dN`, and let `Mb ≤ M₀ ≤ M₁` and
`Nb ≤ N₀ ≤ N₁` be submodules. Suppose that every relative cycle of `f` from `M₀` to `N₀` modulo
`Mb` and `Nb` is a relative boundary there, and that every relative cycle of `f` from `M₁` to `N₁`
modulo `M₀` and `N₀` is a relative boundary there. Then every relative cycle `(u, w)` of `f` from
`M₁` to `N₁` modulo `Mb` and `Nb`, with `dM u ∈ Mb` and `f u - dN w ∈ Nb`, is a relative boundary
`(dM u', f u' + dN w')` there, with `u' ∈ M₁` and `w' ∈ N₁`. For `Mb = ⊥` and `Nb = ⊥` this is
`TauCeti.exists_differential_eq_and_add_eq_of_le`. -/
theorem trans {Mb M₀ M₁ : Submodule R M} {Nb N₀ N₁ : Submodule R N}
    (h₀ : IsRelativeQuasiIso f dM dN Mb M₀ Nb N₀) (h₁ : IsRelativeQuasiIso f dM dN M₀ M₁ N₀ N₁)
    (hf : ∀ x, f (dM x) = dN (f x)) (hdM : ∀ x, dM (dM x) = 0) (hdN : ∀ x, dN (dN x) = 0)
    (hMb : Mb ≤ M₀) (hNb : Nb ≤ N₀) (hM : M₀ ≤ M₁) (hN : N₀ ≤ N₁) :
    IsRelativeQuasiIso f dM dN Mb M₁ Nb N₁ := by
  intro u hu w hw hdu huw
  -- Modulo the middle stages, `(u, w)` is a relative boundary `(dM u₁, f u₁ + dN w₁)`.
  obtain ⟨u₁, hu₁, w₁, hw₁, ha, hb⟩ := h₁ u hu w hw (hMb hdu) (hNb huw)
  -- The errors `(dM u₁ - u, f u₁ + dN w₁ - w)` form a relative cycle of the middle stages modulo
  -- the base.
  obtain ⟨u₀, hu₀, w₀, hw₀, hdu₀, hfu₀⟩ := h₀ _ ha _ hb
    (by rw [map_sub, hdM, zero_sub]; exact neg_mem hdu)
    (by
      convert neg_mem huw using 1
      rw [map_sub, hf, map_sub, map_add, hdN]
      abel)
  refine ⟨u₁ - u₀, M₁.sub_mem hu₁ (hM hu₀), w₁ - w₀, N₁.sub_mem hw₁ (hN hw₀), ?_, ?_⟩
  · convert neg_mem hdu₀ using 1
    rw [map_sub]
    abel
  · convert neg_mem hfu₀ using 1
    rw [map_sub, map_sub]
    abel

/-- **Cancelling the lower of two steps.** Let `f : M → N` commute with the square-zero
differentials `dM` and `dN`, and let `Mb ≤ M₀ ≤ M₁` and `Nb ≤ N₀ ≤ N₁` be submodules. Suppose that
every relative cycle of `f` modulo `Mb` and `Nb` is a relative boundary there, both from `M₁` to
`N₁` and from `M₀` to `N₀`. Then every relative cycle of `f` from `M₁` to `N₁` modulo `M₀` and `N₀`
is a relative boundary there. -/
theorem cancel_left {Mb M₀ M₁ : Submodule R M} {Nb N₀ N₁ : Submodule R N}
    (h : IsRelativeQuasiIso f dM dN Mb M₁ Nb N₁) (h₀ : IsRelativeQuasiIso f dM dN Mb M₀ Nb N₀)
    (hf : ∀ x, f (dM x) = dN (f x)) (hdM : ∀ x, dM (dM x) = 0) (hdN : ∀ x, dN (dN x) = 0)
    (hMb : Mb ≤ M₀) (hNb : Nb ≤ N₀) (hM : M₀ ≤ M₁) (hN : N₀ ≤ N₁) :
    IsRelativeQuasiIso f dM dN M₀ M₁ N₀ N₁ := by
  intro u hu w hw hdu huw
  -- The boundary `(dM u, f u - dN w)` is a relative cycle of the middle stages, so it is a relative
  -- boundary `(dM u₀, f u₀ + dN w₀)` there.
  obtain ⟨u₀, hu₀, w₀, hw₀, hdu₀, hfu₀⟩ := h₀ _ hdu _ huw (by simp [hdM])
    (by simp [map_sub, hf, hdN])
  -- So `(u - u₀, w + w₀)` is a relative cycle modulo the base.
  obtain ⟨u', hu', w', hw', hdu', hfu'⟩ := h (u - u₀) (sub_mem hu (hM hu₀)) (w + w₀)
    (add_mem hw (hN hw₀)) (by rw [map_sub, ← neg_sub]; exact neg_mem hdu₀)
    (by
      convert neg_mem hfu₀ using 1
      rw [map_sub, map_add]
      abel)
  refine ⟨u', hu', w', hw', ?_, ?_⟩
  · convert sub_mem (hMb hdu') hu₀ using 1
    abel
  · convert add_mem (hNb hfu') hw₀ using 1
    abel

/-- **Cancelling the upper of two steps.** Let `f : M → N` commute with the differentials `dM` and
`dN`, which square to zero, and let `Mb ≤ M₀ ≤ M₁` and `Nb ≤ N₀ ≤ N₁` be submodules. Suppose that
every relative cycle of `f` from `M₁` to `N₁` is a relative boundary there, both modulo `Mb` and
`Nb` and modulo `M₀` and `N₀`. Then every relative cycle of `f` from `M₀` to `N₀` modulo `Mb` and
`Nb` is a relative boundary there. -/
theorem cancel_right {Mb M₀ M₁ : Submodule R M} {Nb N₀ N₁ : Submodule R N}
    (h : IsRelativeQuasiIso f dM dN Mb M₁ Nb N₁) (h₁ : IsRelativeQuasiIso f dM dN M₀ M₁ N₀ N₁)
    (hf : ∀ x, f (dM x) = dN (f x)) (hdM : ∀ x, dM (dM x) = 0) (hdN : ∀ x, dN (dN x) = 0)
    (hMb : Mb ≤ M₀) (hNb : Nb ≤ N₀) (hM : M₀ ≤ M₁) (hN : N₀ ≤ N₁) :
    IsRelativeQuasiIso f dM dN Mb M₀ Nb N₀ := by
  intro u hu w hw hdu huw
  -- In the upper stages, `(u, w)` is a relative boundary `(dM u', f u' + dN w')`.
  obtain ⟨u', hu', w', hw', hdu', hfu'⟩ := h u (hM hu) w (hN hw) hdu huw
  -- As `(u, w)` lies in the middle stages, `(u', -w')` is a relative cycle modulo them.
  obtain ⟨u₁, -, w₁, -, hdu₁, hfu₁⟩ := h₁ u' hu' (-w') (neg_mem hw')
    (by simpa using add_mem (hMb hdu') hu) (by simpa using add_mem (hNb hfu') hw)
  -- Correcting `(u', w')` by the boundary of `(u₁, w₁)` moves it into the middle stages.
  refine ⟨u' - dM u₁, by simpa using neg_mem hdu₁, w' + (f u₁ + dN w₁), ?_, ?_, ?_⟩
  · convert hfu₁ using 1
    abel
  · rwa [map_sub, hdM, sub_zero]
  · convert hfu' using 1
    rw [map_sub, map_add, map_add, hf, hdN]
    abel

/-- **A step with nothing to compare.** If `M₁ ≤ M₀`, the map `f` sends `M₀` into `N₀`, and every
element of `N₁` with boundary in `N₀` is a boundary of `N₁` up to an element of `N₀`, then every
relative cycle of `f` from `M₁` to `N₁` modulo `M₀` and `N₀` is a relative boundary there. For
subcomplexes `N₀ ≤ N₁`, the last condition says that `N₁ / N₀` is acyclic. -/
theorem of_le_of_forall_exists {M₀ M₁ : Submodule R M} {N₀ N₁ : Submodule R N} (hM : M₁ ≤ M₀)
    (hf : ∀ u ∈ M₀, f u ∈ N₀) (hN : ∀ w ∈ N₁, dN w ∈ N₀ → ∃ y ∈ N₁, w - dN y ∈ N₀) :
    IsRelativeQuasiIso f dM dN M₀ M₁ N₀ N₁ := by
  intro u hu w hw _ huw
  -- The boundary of `w` lies in `N₀`, so `w` is a boundary up to an element of `N₀`.
  have hdw := sub_mem (hf u (hM hu)) huw
  rw [sub_sub_cancel] at hdw
  obtain ⟨y, hy, hwy⟩ := hN w hw hdw
  refine ⟨0, zero_mem _, y, hy, by simpa using hM hu, ?_⟩
  rw [map_zero, zero_add, ← neg_sub]
  exact neg_mem hwy

end IsRelativeQuasiIso

/-- **One step of the comparison of filtered complexes.** Let `f : M → N` commute with the
square-zero differentials `dM` and `dN`, and let `M₀ ≤ M₁` and `N₀ ≤ N₁` be submodules. Suppose
that every relative cycle of `f` from `M₀` to `N₀` is a relative boundary there, and that every
relative cycle of `f` from `M₁` to `N₁` modulo `M₀` and `N₀` is a relative boundary there. Then
every relative cycle `(u, w)` of `f` from `M₁` to `N₁`, with `dM u = 0` and `f u = dN w`, is a
relative boundary `(dM u', f u' + dN w')` with `u' ∈ M₁` and `w' ∈ N₁`. -/
theorem exists_differential_eq_and_add_eq_of_le (hf : ∀ x, f (dM x) = dN (f x))
    (hdM : ∀ x, dM (dM x) = 0) (hdN : ∀ x, dN (dN x) = 0) {M₀ M₁ : Submodule R M}
    {N₀ N₁ : Submodule R N} (hM : M₀ ≤ M₁) (hN : N₀ ≤ N₁)
    (h₀ : ∀ u ∈ M₀, ∀ w ∈ N₀, dM u = 0 → f u = dN w →
      ∃ u' ∈ M₀, ∃ w' ∈ N₀, dM u' = u ∧ f u' + dN w' = w)
    (h₁ : ∀ u ∈ M₁, ∀ w ∈ N₁, dM u ∈ M₀ → f u - dN w ∈ N₀ →
      ∃ u' ∈ M₁, ∃ w' ∈ N₁, dM u' - u ∈ M₀ ∧ f u' + dN w' - w ∈ N₀)
    {u : M} (hu : u ∈ M₁) {w : N} (hw : w ∈ N₁) (hdu : dM u = 0) (huw : f u = dN w) :
    ∃ u' ∈ M₁, ∃ w' ∈ N₁, dM u' = u ∧ f u' + dN w' = w := by
  -- This is the case of the zero base.
  have hbot : IsRelativeQuasiIso f dM dN ⊥ M₀ ⊥ N₀ := fun u hu w hw hdu huw ↦ by
    obtain ⟨u', hu', w', hw', h₁', h₂'⟩ := h₀ u hu w hw (by simpa using hdu)
      (by simpa [sub_eq_zero] using huw)
    exact ⟨u', hu', w', hw', by simp [h₁'], by simp [h₂']⟩
  obtain ⟨u', hu', w', hw', h₁', h₂'⟩ := hbot.trans h₁ hf hdM hdN bot_le bot_le hM hN u hu w hw
    (by simp [hdu]) (by simp [huw])
  exact ⟨u', hu', w', hw', by simpa [sub_eq_zero] using h₁', by simpa [sub_eq_zero] using h₂'⟩

/-- **The comparison of filtered complexes relative to a stage, stage by stage.** Let `f : M → N`
commute with the square-zero differentials `dM` and `dN`, and let `F` and `G` be increasing
filtrations of `M` and `N` indexed by `ℤ`. Suppose that for every `q ≥ q₀`, every relative cycle of
`f` from `F (q + 1)` to `G (q + 1)` modulo `F q` and `G q` is a relative boundary there. Then for
every `q ≥ q₀`, every relative cycle of `f` from `F q` to `G q` modulo `F q₀` and `G q₀` is a
relative boundary there. Nothing is asked of `f` on the stage `q₀` itself. -/
theorem exists_differential_sub_mem_and_add_sub_mem_of_monotone (hf : ∀ x, f (dM x) = dN (f x))
    (hdM : ∀ x, dM (dM x) = 0) (hdN : ∀ x, dN (dN x) = 0) {F : ℤ → Submodule R M}
    {G : ℤ → Submodule R N} (hF : Monotone F) (hG : Monotone G) {q₀ : ℤ}
    (hsucc : ∀ q, q₀ ≤ q → ∀ u ∈ F (q + 1), ∀ w ∈ G (q + 1), dM u ∈ F q → f u - dN w ∈ G q →
      ∃ u' ∈ F (q + 1), ∃ w' ∈ G (q + 1), dM u' - u ∈ F q ∧ f u' + dN w' - w ∈ G q)
    {q : ℤ} (hq : q₀ ≤ q) :
    ∀ u ∈ F q, ∀ w ∈ G q, dM u ∈ F q₀ → f u - dN w ∈ G q₀ →
      ∃ u' ∈ F q, ∃ w' ∈ G q, dM u' - u ∈ F q₀ ∧ f u' + dN w' - w ∈ G q₀ := by
  induction q, hq using Int.leInduction with
  | base =>
    -- On the stage `q₀` itself, `(0, 0)` is a relative boundary modulo that stage.
    exact fun u hu w hw _ _ ↦ ⟨0, zero_mem _, 0, zero_mem _, by simpa using neg_mem hu,
      by simpa using neg_mem hw⟩
  | succ q hq ih =>
    exact IsRelativeQuasiIso.trans ih (hsucc q hq) hf hdM hdN (hF hq) (hG hq)
      (hF (Int.le_add_one le_rfl)) (hG (Int.le_add_one le_rfl))

/-- **The comparison of filtered complexes, stage by stage.** Let `f : M → N` commute with the
square-zero differentials `dM` and `dN`, and let `F` and `G` be increasing filtrations of `M` and
`N` indexed by `ℤ`. Suppose that every relative cycle of `f` from `F q₀` to `G q₀` is a relative
boundary there, and that for every `q ≥ q₀`, every relative cycle of `f` from `F (q + 1)` to
`G (q + 1)` modulo `F q` and `G q` is a relative boundary there. Then for every `q ≥ q₀`, every
relative cycle of `f` from `F q` to `G q` is a relative boundary there. -/
theorem exists_differential_eq_and_add_eq_of_monotone (hf : ∀ x, f (dM x) = dN (f x))
    (hdM : ∀ x, dM (dM x) = 0) (hdN : ∀ x, dN (dN x) = 0) {F : ℤ → Submodule R M}
    {G : ℤ → Submodule R N} (hF : Monotone F) (hG : Monotone G) {q₀ : ℤ}
    (h₀ : ∀ u ∈ F q₀, ∀ w ∈ G q₀, dM u = 0 → f u = dN w →
      ∃ u' ∈ F q₀, ∃ w' ∈ G q₀, dM u' = u ∧ f u' + dN w' = w)
    (hsucc : ∀ q, q₀ ≤ q → ∀ u ∈ F (q + 1), ∀ w ∈ G (q + 1), dM u ∈ F q → f u - dN w ∈ G q →
      ∃ u' ∈ F (q + 1), ∃ w' ∈ G (q + 1), dM u' - u ∈ F q ∧ f u' + dN w' - w ∈ G q)
    {q : ℤ} (hq : q₀ ≤ q) :
    ∀ u ∈ F q, ∀ w ∈ G q, dM u = 0 → f u = dN w →
      ∃ u' ∈ F q, ∃ w' ∈ G q, dM u' = u ∧ f u' + dN w' = w :=
  -- One step from the stage `q₀` to the stage `q`, relative to `q₀`.
  fun _ hu _ hw hdu huw ↦ exists_differential_eq_and_add_eq_of_le hf hdM hdN (hF hq) (hG hq) h₀
    (exists_differential_sub_mem_and_add_sub_mem_of_monotone hf hdM hdN hF hG hsucc hq) hu hw hdu
    huw

/-- **The comparison theorem for filtered complexes, relative to a stage.** Let `f : M → N` commute
with the square-zero differentials `dM` and `dN`, and let `F` and `G` be exhaustive increasing
filtrations of `M` and `N` indexed by `ℤ`. Suppose that for every `q ≥ q₀`, every relative cycle of
`f` from `F (q + 1)` to `G (q + 1)` modulo `F q` and `G q` is a relative boundary there. Then every
relative cycle `(u, w)` of `f` modulo `F q₀` and `G q₀`, with `dM u ∈ F q₀` and
`f u - dN w ∈ G q₀`, is a relative boundary `(dM u', f u' + dN w')` modulo them: when the
filtrations are by subcomplexes preserved by `f`, a map that is a quasi-isomorphism on the graded
pieces above `q₀` is a quasi-isomorphism from `M / F q₀` to `N / G q₀`. -/
theorem exists_differential_sub_mem_and_add_sub_mem_of_iSup_eq_top
    (hf : ∀ x, f (dM x) = dN (f x)) (hdM : ∀ x, dM (dM x) = 0) (hdN : ∀ x, dN (dN x) = 0)
    {F : ℤ → Submodule R M} {G : ℤ → Submodule R N} (hF : Monotone F) (hG : Monotone G)
    (hFtop : ⨆ q, F q = ⊤) (hGtop : ⨆ q, G q = ⊤) {q₀ : ℤ}
    (hsucc : ∀ q, q₀ ≤ q → ∀ u ∈ F (q + 1), ∀ w ∈ G (q + 1), dM u ∈ F q → f u - dN w ∈ G q →
      ∃ u' ∈ F (q + 1), ∃ w' ∈ G (q + 1), dM u' - u ∈ F q ∧ f u' + dN w' - w ∈ G q)
    {u : M} {w : N} (hdu : dM u ∈ F q₀) (huw : f u - dN w ∈ G q₀) :
    ∃ u' w', dM u' - u ∈ F q₀ ∧ f u' + dN w' - w ∈ G q₀ := by
  -- Both `u` and `w` lie in a common stage of the filtrations, at or above `q₀`.
  obtain ⟨q₁, hq₁⟩ := (Submodule.mem_iSup_of_directed F hF.directed_le).1
    (hFtop ▸ Submodule.mem_top (x := u))
  obtain ⟨q₂, hq₂⟩ := (Submodule.mem_iSup_of_directed G hG.directed_le).1
    (hGtop ▸ Submodule.mem_top (x := w))
  obtain ⟨u', -, w', -, h⟩ := exists_differential_sub_mem_and_add_sub_mem_of_monotone hf hdM hdN
    hF hG hsucc (q := max q₀ (max q₁ q₂)) (le_max_left _ _) u
    (hF ((le_max_left _ _).trans (le_max_right _ _)) hq₁) w
    (hG ((le_max_right _ _).trans (le_max_right _ _)) hq₂) hdu huw
  exact ⟨u', w', h⟩

/-- **The comparison theorem for filtered complexes.** Let `f : M → N` commute with the
square-zero differentials `dM` and `dN`, and let `F` and `G` be exhaustive increasing filtrations of
`M` and `N` indexed by `ℤ`. Suppose that every relative cycle of `f` from `F q₀` to `G q₀` is a
relative boundary there, and that for every `q ≥ q₀`, every relative cycle of `f` from `F (q + 1)`
to `G (q + 1)` modulo `F q` and `G q` is a relative boundary there. Then every relative cycle
`(u, w)` of `f`, with `dM u = 0` and `f u = dN w`, is a relative boundary `(dM u', f u' + dN w')`:
when the filtrations are by subcomplexes preserved by `f`, a map that is a quasi-isomorphism on
the stage `q₀` and on the later graded pieces is a quasi-isomorphism. -/
theorem exists_differential_eq_and_add_eq_of_iSup_eq_top (hf : ∀ x, f (dM x) = dN (f x))
    (hdM : ∀ x, dM (dM x) = 0) (hdN : ∀ x, dN (dN x) = 0) {F : ℤ → Submodule R M}
    {G : ℤ → Submodule R N} (hF : Monotone F) (hG : Monotone G) (hFtop : ⨆ q, F q = ⊤)
    (hGtop : ⨆ q, G q = ⊤) {q₀ : ℤ}
    (h₀ : ∀ u ∈ F q₀, ∀ w ∈ G q₀, dM u = 0 → f u = dN w →
      ∃ u' ∈ F q₀, ∃ w' ∈ G q₀, dM u' = u ∧ f u' + dN w' = w)
    (hsucc : ∀ q, q₀ ≤ q → ∀ u ∈ F (q + 1), ∀ w ∈ G (q + 1), dM u ∈ F q → f u - dN w ∈ G q →
      ∃ u' ∈ F (q + 1), ∃ w' ∈ G (q + 1), dM u' - u ∈ F q ∧ f u' + dN w' - w ∈ G q)
    {u : M} {w : N} (hdu : dM u = 0) (huw : f u = dN w) :
    ∃ u' w', dM u' = u ∧ f u' + dN w' = w := by
  -- One step from the stage `q₀` to the whole complexes, relative to `q₀`.
  obtain ⟨u', -, w', -, h⟩ := exists_differential_eq_and_add_eq_of_le (M₁ := ⊤) (N₁ := ⊤) hf hdM
    hdN le_top le_top h₀ (fun _ _ _ _ hdu huw ↦
      let ⟨u', w', h⟩ := exists_differential_sub_mem_and_add_sub_mem_of_iSup_eq_top hf hdM hdN hF
        hG hFtop hGtop hsucc hdu huw
      ⟨u', trivial, w', trivial, h⟩)
    (Submodule.mem_top (x := u)) (Submodule.mem_top (x := w)) hdu huw
  exact ⟨u', w', h⟩

/-- **A map injective in homology detects the classes coming from a stage on which it is
surjective in homology.** Let `f : M → N` commute with the differentials `dM` and `dN`, where `dN`
squares to zero, and carry the submodule `M₁` into `N₁`. Suppose that every cycle of `N₁` is
homologous in `N` to the image of a cycle of `M₁`, and that a cycle of `M` whose image is a
boundary is itself a boundary. Then a cycle `u` of `M` is homologous to an element of `M₁` exactly
when `f u` is homologous to an element of `N₁`. Both hypotheses hold when `f` is a
quasi-isomorphism from `M₁` to `N₁` and from `M` to `N`. -/
theorem exists_sub_differential_mem_iff (hf : ∀ x, f (dM x) = dN (f x))
    (hdN : ∀ x, dN (dN x) = 0) {M₁ : Submodule R M} {N₁ : Submodule R N}
    (hMN : ∀ u ∈ M₁, f u ∈ N₁)
    (h₁ : ∀ w ∈ N₁, dN w = 0 → ∃ u₁ ∈ M₁, ∃ w₁, dM u₁ = 0 ∧ f u₁ + dN w₁ = w)
    (h : ∀ u w, dM u = 0 → f u = dN w → ∃ u', dM u' = u)
    {u : M} (hu : dM u = 0) :
    (∃ v, u - dM v ∈ M₁) ↔ ∃ w, f u - dN w ∈ N₁ := by
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨f v, ?_⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  · simpa only [map_sub, hf] using hMN _ hv
  -- The cycle `f u - dN w` of `N₁` is homologous to `f u₁` for a cycle `u₁` of `M₁`.
  obtain ⟨u₁, hu₁, w₁, hdu₁, hfu₁⟩ := h₁ _ hw
    (by rw [map_sub, ← hf, hu, map_zero, hdN, sub_zero])
  -- Then `f (u - u₁)` is a boundary, so `u - u₁` is one too.
  obtain ⟨v, hv⟩ := h (u - u₁) (w + w₁) (by rw [map_sub, hu, hdu₁, sub_zero])
    (by rw [map_sub, map_add, eq_sub_of_add_eq hfu₁]; abel)
  exact ⟨v, by rwa [hv, sub_sub_cancel]⟩

end TauCeti
