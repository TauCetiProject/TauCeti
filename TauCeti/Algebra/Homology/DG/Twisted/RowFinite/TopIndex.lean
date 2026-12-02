/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Filtration

/-!
# The coefficients at the generators of top index of a row-finite twisted complex

Let `m` be a one-sided row-finite twisting cocycle on generators `P` graded by `ind`
(`m x y = 0` whenever `ind x ≤ ind y`), and let `ℳ ⊗ ⟨P⟩` be its twisted complex with
coefficients in a DG right module `ℳ`, on the finite-support vectors `P →₀ M`, filtered by the
indices of the generators (`TauCeti.rowFiniteIndexFiltration`). On a vector `f` of the stage
`F_p`, the twisted differential acts at a generator of index `p` by the differential of `ℳ`
alone (`TauCeti.RowFiniteTwistingCocycle.coefficientDifferential_apply_of_eq`), since every
twisting term strictly lowers the index.

This file shows that the coefficients of `f` at the generators of index `p` detect whether `f`
can be pushed one stage down: `f - D g` lies in `F_{p-1}` for some `g ∈ F_p` exactly when every
coefficient of `f` at a generator of index `p` is a boundary of `ℳ`
(`TauCeti.RowFiniteTwistingCocycle.exists_sub_coefficientDifferential_mem_iff`). For a cycle `f`
this says that its class comes from `F_{p-1}` through `F_p` exactly when its components at the
generators of index `p`, which are cycles of `ℳ`
(`TauCeti.RowFiniteTwistingCocycle.dM_apply_eq_zero_of_coefficientDifferential_eq_zero`), vanish
in the homology of `ℳ`. When the
indices are bounded by `p`, every vector lies in `F_p` and this is the statement for the whole
twisted complex. With a single generator `x` of index `p`, as for a CW complex with a single top
cell or a Morse function with a unique maximum, it is the vanishing of the component at `x`
(`TauCeti.RowFiniteTwistingCocycle.exists_sub_coefficientDifferential_mem_iff_of_unique`).

This is the row-finite, element form of the characterization of the classes detected on the top
column by `TauCeti.TwistingCocycle.topComponentCohomology_eq_zero_iff` for finitely many
generators. It is the algebraic half of the chain characterization of Barraud, Damian, Humilière
and Oancea of the classes living over the fundamental class of the base, by their component at
the top generator (their Proposition 2.5).

## Main results

* `TauCeti.RowFiniteTwistingCocycle.dM_apply_eq_zero_of_coefficientDifferential_eq_zero`: the
  coefficients of a cycle of `F_p` at the generators of index `p` are cycles.
* `TauCeti.RowFiniteTwistingCocycle.exists_sub_coefficientDifferential_mem_iff`: a vector of
  `F_p` is congruent modulo the boundaries of vectors of `F_p` to a vector of `F_{p-1}` exactly
  when its coefficients at the generators of index `p` are boundaries.
* `TauCeti.RowFiniteTwistingCocycle.exists_sub_coefficientDifferential_mem_iff_of_unique`: the
  same with a single generator of index `p`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Proposition 2.5.
-/

public section

namespace TauCeti.RowFiniteTwistingCocycle

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM} {P : Type uP}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {ind : P → ℤ} {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA} {dM : M →ₗ[R] M}
  {m : RowFiniteTwistingCocycle 𝒜 dA P ind} (hM : IsDGRightModule hA ℳ dM)
  (hm : ∀ x y, ind x ≤ ind y → m.m x y = 0)

include hm

/-- **The coefficients of a cycle at the generators of top index are cycles.** For a one-sided
cocycle, the coefficient of a cycle `f` of the stage `F_p` of the index filtration at a generator
of index `p` is a cycle of the coefficient module. -/
theorem dM_apply_eq_zero_of_coefficientDifferential_eq_zero {p : ℤ} {f : P →₀ M}
    (hf : f ∈ rowFiniteIndexFiltration (R := R) ind p)
    (hdf : m.coefficientDifferential hM f = 0) {x : P} (hx : ind x = p) :
    dM (f x) = 0 := by
  rw [← m.coefficientDifferential_apply_of_eq hM hm hf hx, hdf, Finsupp.zero_apply]

/-- An elementary vector at a generator `x` of index `p` whose coefficient is a boundary
`dM β` is congruent to a vector of `F_{p-1}` modulo the boundary of the vector `single x β` of
`F_p`. -/
private theorem exists_single_sub_coefficientDifferential_mem {p : ℤ} {x : P} (hx : ind x = p)
    {β : M} :
    ∃ g ∈ rowFiniteIndexFiltration (R := R) ind p,
      Finsupp.single x (dM β) - m.coefficientDifferential hM g ∈
        rowFiniteIndexFiltration (R := R) ind (p - 1) := by
  refine ⟨Finsupp.single x β, (mem_rowFiniteIndexFiltration_iff ind).2 fun y hy ↦ ?_, ?_⟩
  · exact Finsupp.single_eq_of_ne (by rintro rfl; omega)
  · have := neg_mem (m.coefficientDifferential_single_sub_mem hM hm x β)
    rwa [neg_sub, hx] at this

/-- **The coefficients at the generators of top index detect the lower stage.** For a one-sided
cocycle and a vector `f` of the stage `F_p` of the index filtration, `f - D g` lies in `F_{p-1}`
for some `g ∈ F_p` exactly when the coefficient of `f` at every generator of index `p` is a
boundary of the coefficient module. -/
theorem exists_sub_coefficientDifferential_mem_iff {p : ℤ} {f : P →₀ M}
    (hf : f ∈ rowFiniteIndexFiltration (R := R) ind p) :
    (∃ g ∈ rowFiniteIndexFiltration (R := R) ind p,
        f - m.coefficientDifferential hM g ∈ rowFiniteIndexFiltration (R := R) ind (p - 1)) ↔
      ∀ x, ind x = p → f x ∈ LinearMap.range dM := by
  classical
  refine ⟨fun ⟨g, hg, hfg⟩ x hx ↦ ⟨g x, ?_⟩, fun h ↦ ?_⟩
  · -- At `x` the vector `f - D g` of `F_{p-1}` vanishes, and `D g` is `dM (g x)` there.
    have := (mem_rowFiniteIndexFiltration_iff ind).1 hfg x (by omega)
    rwa [Finsupp.sub_apply, sub_eq_zero, m.coefficientDifferential_apply_of_eq hM hm hg hx,
      eq_comm] at this
  · -- Push each elementary vector `single x (f x)` of `f` down separately and sum.
    have hx (x : P) : ∃ g ∈ rowFiniteIndexFiltration (R := R) ind p,
        Finsupp.single x (f x) - m.coefficientDifferential hM g ∈
          rowFiniteIndexFiltration (R := R) ind (p - 1) := by
      by_cases hxp : ind x = p
      · obtain ⟨β, hβ⟩ := h x hxp
        rw [← hβ]
        exact exists_single_sub_coefficientDifferential_mem hM hm hxp
      · refine ⟨0, zero_mem _, ?_⟩
        rw [map_zero, sub_zero, rowFiniteIndexFiltration_eq_supported]
        by_cases hfx : f x = 0
        · rw [hfx, Finsupp.single_zero]
          exact zero_mem _
        -- A nonzero coefficient of `f ∈ F_p` sits at a generator of index at most `p`.
        have := not_lt.1 (mt ((mem_rowFiniteIndexFiltration_iff ind).1 hf x) hfx)
        exact Finsupp.single_mem_supported R _ (show ind x ≤ p - 1 by omega)
    choose g hg hfg using hx
    refine ⟨f.sum fun x _ ↦ g x, Submodule.finsuppSum_mem _ _ _ _ fun x _ ↦ hg x, ?_⟩
    have hsum : (f.sum fun x α ↦ Finsupp.single x α - m.coefficientDifferential hM (g x)) =
        f - m.coefficientDifferential hM (f.sum fun x _ ↦ g x) := by
      rw [Finsupp.sum_sub, Finsupp.sum_single, map_finsuppSum]
    rw [← hsum]
    exact Submodule.finsuppSum_mem _ _ _ _ fun x _ ↦ hfg x

/-- **The component at the only generator of top index detects the lower stage.** For a
one-sided cocycle with a single generator `x` of index `p` and a vector `f` of the stage `F_p` of
the index filtration, `f - D g` lies in `F_{p-1}` for some `g ∈ F_p` exactly when the coefficient
of `f` at `x` is a boundary of the coefficient module. -/
theorem exists_sub_coefficientDifferential_mem_iff_of_unique {p : ℤ} {x : P} (hx : ind x = p)
    (hxu : ∀ y, ind y = p → y = x) {f : P →₀ M}
    (hf : f ∈ rowFiniteIndexFiltration (R := R) ind p) :
    (∃ g ∈ rowFiniteIndexFiltration (R := R) ind p,
        f - m.coefficientDifferential hM g ∈ rowFiniteIndexFiltration (R := R) ind (p - 1)) ↔
      f x ∈ LinearMap.range dM := by
  rw [exists_sub_coefficientDifferential_mem_iff hM hm hf]
  exact ⟨fun h ↦ h x hx, fun h y hy ↦ hxu y hy ▸ h⟩

end TauCeti.RowFiniteTwistingCocycle
