/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Filtration
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Continuation
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Equivalence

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
(`TauCeti.RowFiniteTwistingCocycle.exists_sub_coefficientDifferential_mem_iff`). This holds more
generally for a filtration by any index on the generators under which no generator of index at
most `p` involves a generator of index at least `p` in its row, as for a relative cell filtration
that puts base generators below every cell. For a cycle `f` this says that its class comes from
`F_{p-1}` through `F_p` exactly when its components at the generators of index `p`, which are
cycles of `ℳ`
(`TauCeti.RowFiniteTwistingCocycle.dM_apply_eq_zero_of_coefficientDifferential_eq_zero`), vanish
in the homology of `ℳ`. When the
indices are bounded by `p`, every vector lies in `F_p` and this is the statement for the whole
twisted complex. With a single generator `x` of index `p`, as for a CW complex with a single top
cell or a Morse function with a unique maximum, it is the vanishing of the component at `x`
(`TauCeti.RowFiniteTwistingCocycle.exists_sub_coefficientDifferential_mem_iff_of_unique`).

This criterion is invariant under homologous cocycles. Let `mQ` be a second one-sided cocycle,
homologous to `m` through continuation cocycles `ν` and `ν'` that never raise the index, as over an
algebra concentrated in cohomological degrees `≤ 0`, and let the indices of both be bounded by
`p`. For a cycle `f` of the twisted complex of `m`, the coefficients of `f` at the generators of
index `p` are boundaries exactly when those of `ν f` are
(`TauCeti.RowFiniteHomologous.forall_mem_range_iff_forall_coefficientMap_mem_range`). Indeed `ν`
preserves the index filtration and commutes with the differentials, so it carries a vector
congruent to one of `F_{p-1}` to another; conversely `ν' ν f` differs from `f` by the boundary of
the homotopy applied to `f`. With a single generator of index `p` on each side this compares the
two components at the top
(`TauCeti.RowFiniteHomologous.mem_range_iff_coefficientMap_mem_range_of_unique`): the component of
a cycle at the top cell of a CW complex is a boundary exactly when its component at the unique
maximum of a Morse function is, along any homology between the two models.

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
* `TauCeti.RowFiniteHomologous.forall_mem_range_iff_forall_coefficientMap_mem_range`: homologous
  cocycles with indices bounded by `p` agree on whether the coefficients of a cycle at the
  generators of index `p` are boundaries.
* `TauCeti.RowFiniteHomologous.mem_range_iff_coefficientMap_mem_range_of_unique`: the same with a
  single generator of index `p` on each side.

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
  rw [← m.coefficientDifferential_apply_of_eq hM hm hf hx, hdf, zero_apply]

omit hm in
/-- An elementary vector at a generator `x` of index `p` for an index `φ` whose coefficient is a
boundary `dM β` is congruent to a vector of `F_{p-1}` modulo the boundary of the vector
`single x β` of `F_p`, provided no generator of index at most `p` involves one of index at least
`p` in its row. -/
private theorem exists_single_sub_coefficientDifferential_mem {φ : P → ℤ} {p : ℤ}
    (hm : ∀ x y, φ x ≤ p → p ≤ φ y → m.m x y = 0) {x : P} (hx : φ x = p) {β : M} :
    ∃ g ∈ rowFiniteIndexFiltration (R := R) φ p,
      Finsupp.single x (dM β) - m.coefficientDifferential hM g ∈
        rowFiniteIndexFiltration (R := R) φ (p - 1) := by
  refine ⟨Finsupp.single x β, (mem_rowFiniteIndexFiltration_iff φ).2 fun y hy ↦ ?_,
    (mem_rowFiniteIndexFiltration_iff φ).2 fun z hz ↦ ?_⟩
  · exact Finsupp.single_eq_of_ne (by rintro rfl; omega)
  · rw [← neg_sub, _root_.neg_apply,
      m.coefficientDifferential_single_sub_apply_of_m_eq_zero hM x β (hm x z hx.le (by omega)),
      neg_zero]

omit hm in
/-- **The coefficients at the generators of top index detect the lower stage.** Let `φ` be an index
on the generators such that no generator of index at most `p` involves a generator of index at
least `p` in its row, as for a one-sided cocycle filtered by its own index. For a vector `f` of the
stage `F_p` of the filtration by `φ`, `f - D g` lies in `F_{p-1}` for some `g ∈ F_p` exactly when
the coefficient of `f` at every generator of index `p` is a boundary of the coefficient module. -/
theorem exists_sub_coefficientDifferential_mem_iff {φ : P → ℤ} {p : ℤ}
    (hm : ∀ x y, φ x ≤ p → p ≤ φ y → m.m x y = 0) {f : P →₀ M}
    (hf : f ∈ rowFiniteIndexFiltration (R := R) φ p) :
    (∃ g ∈ rowFiniteIndexFiltration (R := R) φ p,
        f - m.coefficientDifferential hM g ∈ rowFiniteIndexFiltration (R := R) φ (p - 1)) ↔
      ∀ x, φ x = p → f x ∈ LinearMap.range dM := by
  classical
  refine ⟨fun ⟨g, hg, hfg⟩ x hx ↦ ⟨g x, ?_⟩, fun h ↦ ?_⟩
  · -- At `x` the vector `f - D g` of `F_{p-1}` vanishes, and `D g` is `dM (g x)` there.
    have := (mem_rowFiniteIndexFiltration_iff φ).1 hfg x (by omega)
    rwa [sub_apply, sub_eq_zero, m.coefficientDifferential_apply_of_forall_m_eq_zero hM
      fun y hy ↦ hm y x (le_of_not_gt fun h ↦ hy ((mem_rowFiniteIndexFiltration_iff φ).1 hg y h))
        hx.ge, eq_comm] at this
  · -- Push each elementary vector `single x (f x)` of `f` down separately and sum.
    have hx (x : P) : ∃ g ∈ rowFiniteIndexFiltration (R := R) φ p,
        Finsupp.single x (f x) - m.coefficientDifferential hM g ∈
          rowFiniteIndexFiltration (R := R) φ (p - 1) := by
      by_cases hxp : φ x = p
      · obtain ⟨β, hβ⟩ := h x hxp
        rw [← hβ]
        exact exists_single_sub_coefficientDifferential_mem hM hm hxp
      · refine ⟨0, zero_mem _, ?_⟩
        rw [map_zero, sub_zero, rowFiniteIndexFiltration_eq_supported]
        by_cases hfx : f x = 0
        · rw [hfx, Finsupp.single_zero]
          exact zero_mem _
        -- A nonzero coefficient of `f ∈ F_p` sits at a generator of index at most `p`.
        have := not_lt.1 (mt ((mem_rowFiniteIndexFiltration_iff φ).1 hf x) hfx)
        exact Finsupp.single_mem_supported R _ (show φ x ≤ p - 1 by omega)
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
  rw [exists_sub_coefficientDifferential_mem_iff hM (fun x y hx hy ↦ hm x y (hx.trans hy)) hf]
  exact ⟨fun h ↦ h x hx, fun h y hy ↦ hxu y hy ▸ h⟩

end TauCeti.RowFiniteTwistingCocycle

namespace TauCeti.RowFiniteHomologous

universe uQ

open RowFiniteTwistingCocycle

variable {R : Type uR} {A : Type uA} {M : Type uM} {P : Type uP} {Q : Type uQ}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {indP : P → ℤ} {indQ : Q → ℤ} {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA} {dM : M →ₗ[R] M}
  {mP : RowFiniteTwistingCocycle 𝒜 dA P indP} {mQ : RowFiniteTwistingCocycle 𝒜 dA Q indQ}
  (hM : IsDGRightModule hA ℳ dM) (H : RowFiniteHomologous hA mP mQ)
  (hmP : ∀ x y, indP x ≤ indP y → mP.m x y = 0) (hmQ : ∀ x y, indQ x ≤ indQ y → mQ.m x y = 0)
  (hν : ∀ x y, indP x < indQ y → H.ν.ν x y = 0) (hν' : ∀ y x, indQ y < indP x → H.ν'.ν y x = 0)

include hmP hmQ hν hν'

/-- **Homologous cocycles detect the same top coefficients.** Let `mP` and `mQ` be one-sided
row-finite twisting cocycles with indices bounded by `p`, homologous through continuation cocycles
`ν` and `ν'` with no entries strictly increasing the index. For a cycle `f` of the twisted complex
of `mP`, the coefficients of `f` at the generators of index `p` are all boundaries of the
coefficient module exactly when the coefficients of `ν f` at the generators of index `p` are. -/
theorem forall_mem_range_iff_forall_coefficientMap_mem_range {p : ℤ} (hP : ∀ x, indP x ≤ p)
    (hQ : ∀ y, indQ y ≤ p) {f : P →₀ M} (hf : mP.coefficientDifferential hM f = 0) :
    (∀ x, indP x = p → f x ∈ LinearMap.range dM) ↔
      ∀ y, indQ y = p → H.ν.coefficientMap f y ∈ LinearMap.range dM := by
  -- With indices bounded by `p`, every vector lies in the stage `F_p` of the index filtration.
  have hFP (g : P →₀ M) : g ∈ rowFiniteIndexFiltration (R := R) indP p :=
    (mem_rowFiniteIndexFiltration_iff indP).2 fun x hx ↦ absurd (hP x) (not_le.2 hx)
  have hFQ (g : Q →₀ M) : g ∈ rowFiniteIndexFiltration (R := R) indQ p :=
    (mem_rowFiniteIndexFiltration_iff indQ).2 fun y hy ↦ absurd (hQ y) (not_le.2 hy)
  rw [← exists_sub_coefficientDifferential_mem_iff hM
      (fun x y hx hy ↦ hmP x y (hx.trans hy)) (hFP f),
    ← exists_sub_coefficientDifferential_mem_iff hM (fun x y hx hy ↦ hmQ x y (hx.trans hy))
      (hFQ _)]
  refine ⟨fun ⟨g, _, hg⟩ ↦ ⟨H.ν.coefficientMap g, hFQ _, ?_⟩, fun ⟨g, _, hg⟩ ↦
    ⟨H.ν'.coefficientMap g - H.homP.coefficientHomotopy ℳ f, hFP _, ?_⟩⟩
  · -- `ν f - D (ν g) = ν (f - D g)`, and `ν` preserves `F_{p-1}`.
    rw [H.ν.coefficientMap_differential hM, ← map_sub]
    exact H.ν.coefficientMap_mem_rowFiniteIndexFiltration hν hg
  · -- `f - D (ν' g - h f) = ν' (ν f - D g)`, since `ν' ν f - f = D (h f)` for the cycle `f`.
    have hh := H.homP_coefficientHomotopy_differential hM f
    rw [hf, map_zero, add_zero] at hh
    have : f - mP.coefficientDifferential hM
        (H.ν'.coefficientMap g - H.homP.coefficientHomotopy ℳ f) =
        H.ν'.coefficientMap (H.ν.coefficientMap f - mQ.coefficientDifferential hM g) := by
      rw [map_sub, map_sub, hh, ← H.ν'.coefficientMap_differential hM]
      abel
    rw [this]
    exact H.ν'.coefficientMap_mem_rowFiniteIndexFiltration hν' hg

/-- **Homologous cocycles detect the same top component.** Let `mP` and `mQ` be one-sided
row-finite twisting cocycles with indices bounded by `p` and single generators `x` and `y` of index
`p`, homologous through continuation cocycles `ν` and `ν'` with no entries strictly increasing the
index. For a cycle `f` of the twisted complex of `mP`, the component of `f` at `x` is a boundary of
the coefficient module exactly when the component of `ν f` at `y` is. -/
theorem mem_range_iff_coefficientMap_mem_range_of_unique {p : ℤ} (hP : ∀ x, indP x ≤ p)
    (hQ : ∀ y, indQ y ≤ p) {x : P} (hx : indP x = p) (hxu : ∀ x', indP x' = p → x' = x) {y : Q}
    (hy : indQ y = p) (hyu : ∀ y', indQ y' = p → y' = y) {f : P →₀ M}
    (hf : mP.coefficientDifferential hM f = 0) :
    f x ∈ LinearMap.range dM ↔ H.ν.coefficientMap f y ∈ LinearMap.range dM := by
  have := forall_mem_range_iff_forall_coefficientMap_mem_range hM H hmP hmQ hν hν' hP hQ hf
  exact ⟨fun h ↦ this.1 (fun x' hx' ↦ hxu x' hx' ▸ h) y hy,
    fun h ↦ this.2 (fun y' hy' ↦ hyu y' hy' ▸ h) x hx⟩

end TauCeti.RowFiniteHomologous
