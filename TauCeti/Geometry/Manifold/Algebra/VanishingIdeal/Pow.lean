/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Basic
public import TauCeti.RingTheory.Derivation.DifferentialOperator
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Powers of the vanishing ideal of a point and jets of smooth functions

Let `I_x` be the ideal of smooth real functions on a manifold `M` vanishing at an interior point
`x`, and write `φ = extChartAt I x` for the extended chart at `x`. For every `m`, the power
`I_x ^ (m + 1)`, the ideal of finite sums of products of `m + 1` functions vanishing at `x`,
consists exactly of the smooth functions `f` whose chart expression `f ∘ φ⁻¹` has vanishing
derivatives of every order at most `m` at `φ x`. Consequently the quotient `C^∞(M) / I_x ^ (m + 1)`
is the space of `m`-jets of smooth functions at `x`: two functions have the same class exactly
when their chart expressions have the same Taylor coefficients of order at most `m`.

Combined with the algebraic fact that a differential operator of order at most `m`, in
Grothendieck's sense of iterated commutators with multiplication operators, maps
`I_x ^ (m + 1)` into `I_x`, this shows that such an operator on `C^∞(M)` is local of order `m`:
the value `(D f)(x)` depends only on the `m`-jet of `f` at `x`. No continuity of `D` is assumed.

The inclusion of `I_x ^ (m + 1)` in the functions with vanishing `m`-jet holds because orders of
vanishing add under multiplication. It only uses that chart expressions of smooth functions are
smooth at the image of an interior point, so it needs neither finite dimensionality, the Hausdorff
property nor a smooth manifold structure on `M`. On a smooth manifold the same argument applies
in the chart at `x` at every point `y` of its source whose image lies in the interior of the chart
target, which lets one chart serve all nearby points. The converse is Hadamard's lemma of order `m`,
`TauCeti.mem_smoothVanishingIdeal_pow_succ_of_iteratedFDeriv_eq_zero`, proved in
`TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Basic`. The case `m = 1` is
`TauCeti.mem_smoothVanishingIdeal_sq_iff_of_isInteriorPoint`.

## Main results

* `TauCeti.mem_smoothVanishingIdeal_pow_succ_iff_of_isInteriorPoint`: at an interior point of a
  finite-dimensional Hausdorff manifold, `f ∈ I_x ^ (m + 1)` if and only if the derivatives of
  order at most `m` of `f ∘ φ⁻¹` vanish at `φ x`.
* `TauCeti.mem_smoothVanishingIdeal_pow_succ_iff`: the same at every point of a boundaryless
  manifold.
* `TauCeti.exists_mem_smoothVanishingIdeal_pow_eventuallyEq_comp_subtype_val`: on an open subset
  `U ∋ x`, an element of `I_x(U) ^ n` agrees near `x` with the restriction of an element of
  `I_x(M) ^ n`.
* `TauCeti.quotient_mk_smoothVanishingIdeal_pow_succ_eq_iff`: two smooth functions have the same
  class modulo `I_x ^ (m + 1)` if and only if their chart expressions have the same derivatives of
  order at most `m` at `φ x`.
* `TauCeti.iteratedFDeriv_comp_eq_zero_of_mem_smoothVanishingIdeal_pow`: for a map `ψ` into `M`
  along which smooth functions stay smooth at `z`, a function in `I_{ψ z} ^ (m + 1)` composed
  with `ψ` has vanishing derivatives of order at most `m` at `z`.
* `TauCeti.differentialOperators_apply_eq_zero_of_mem_smoothVanishingIdeal_pow`,
  `TauCeti.differentialOperators_apply_eq_of_sub_mem_smoothVanishingIdeal_pow`: a differential
  operator of order at most `m` on `C^∞(M)` vanishes at `x` on `I_x ^ (m + 1)`.
* `TauCeti.mem_differentialOperators_iff_forall_apply_eq_zero`: conversely, a linear endomorphism
  of `C^∞(M)` vanishing at every `x` on `I_x ^ (m + 1)` is a differential operator of order at
  most `m`.
* `TauCeti.mem_differentialOperators_of_forall_apply_eq_zero_of_iteratedFDeriv_eq_zero`: on a
  manifold modelled on `E`, an operator whose value at each `x` vanishes on the functions with
  vanishing `m`-jet in some chart of the maximal atlas around `x` has order at most `m`. It rests on
  `OpenPartialHomeomorph.iteratedFDeriv_comp_symm_eq_zero_of_mem_smoothVanishingIdeal_pow`, the
  jet inclusion in any chart of the maximal atlas.
* `TauCeti.differentialOperators_apply_eq_of_iteratedFDeriv_eq`: a differential operator of order
  at most `m` on `C^∞(M)` takes the same value at `x` on two functions with the same `m`-jet at
  `x`.
* `TauCeti.differentialOperators_apply_eq_of_eventuallyEq`,
  `TauCeti.tsupport_differentialOperators_apply_subset`: in particular differential operators are
  local and do not enlarge supports.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural operations in differential geometry*, Springer,
  1993, §§1.3–1.6 and §12.
* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8.
-/

public section

open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Orders of vanishing pass to compositions.** If `ψ : F → M`, defined on any real normed
space `F`, sends `z` to `y` and every smooth function on `M` composed with `ψ` is smooth at `z`,
then for every `f ∈ I_y ^ (m + 1)` the derivatives of order at most `m` of `f ∘ ψ` vanish at `z`.
For `ψ` the inverse of a chart this says that `f` has vanishing `m`-jet at `y` in that chart. -/
theorem iteratedFDeriv_comp_eq_zero_of_mem_smoothVanishingIdeal_pow
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : F → M} {z : F} {y : M}
    (hψ : ψ z = y) (hs : ∀ g : C^∞⟮I, M; ℝ⟯, ContDiffAt ℝ ∞ ((g : M → ℝ) ∘ ψ) z)
    {m : ℕ} {f : C^∞⟮I, M; ℝ⟯} (hf : f ∈ smoothVanishingIdeal I y ^ (m + 1)) {k : ℕ}
    (hk : k ≤ m) :
    iteratedFDeriv ℝ k ((f : M → ℝ) ∘ ψ) z = 0 := by
  induction m generalizing f k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [zero_add, pow_one, mem_smoothVanishingIdeal_iff] at hf
    rw [← norm_eq_zero, norm_iteratedFDeriv_zero, Function.comp_apply, hψ, hf, norm_zero]
  | succ m ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on
      (C := fun r : C^∞⟮I, M; ℝ⟯ ↦ ∀ k ≤ m + 1, iteratedFDeriv ℝ k ((r : M → ℝ) ∘ ψ) z = 0)
      hf (fun u hu v hv k hk ↦ ?_) (fun u v hu hv k hk ↦ ?_) k hk
    · -- Orders of vanishing add: `u` vanishes to order `m + 1` and `v` to order `1`.
      rw [ContMDiffMap.coe_mul, Pi.mul_comp]
      refine iteratedFDeriv_mul_eq_zero_of_lt_add (hs u) (hs v) (m := m + 1) (n := 1)
        (fun i hi ↦ ih hu (by omega)) (fun i hi ↦ ?_) (by omega) (by exact_mod_cast le_top)
      obtain rfl : i = 0 := by omega
      rw [← norm_eq_zero, norm_iteratedFDeriv_zero, Function.comp_apply, hψ,
        mem_smoothVanishingIdeal_iff.1 hv, norm_zero]
    · rw [ContMDiffMap.coe_add, Pi.add_comp,
        iteratedFDeriv_add_apply ((hs u).of_le (by simp)) ((hs v).of_le (by simp)), hu k hk,
        hv k hk, add_zero]

/-- A function in `I_x ^ (m + 1)` has a chart expression whose derivatives of order at most `m`
vanish at the image of `x`. -/
theorem iteratedFDeriv_comp_extChartAt_symm_eq_zero_of_mem_smoothVanishingIdeal_pow {x : M}
    (hx : I.IsInteriorPoint x) {m : ℕ} {f : C^∞⟮I, M; ℝ⟯}
    (hf : f ∈ smoothVanishingIdeal I x ^ (m + 1)) {k : ℕ} (hk : k ≤ m) :
    iteratedFDeriv ℝ k ((f : M → ℝ) ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 :=
  iteratedFDeriv_comp_eq_zero_of_mem_smoothVanishingIdeal_pow
    ((extChartAt I x).left_inv (mem_extChartAt_source x))
    (fun g ↦ g.contMDiff.contMDiffAt.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx) hf hk

/-- On a smooth manifold, a function in `I_y ^ (m + 1)` has a chart expression whose derivatives
of order at most `m` vanish at the image of `y`, in the extended chart at any point `x` whose
source contains `y` and whose target contains the image of `y` in its interior. -/
theorem iteratedFDeriv_comp_extChartAt_symm_eq_zero_of_mem_smoothVanishingIdeal_pow_of_mem_source
    [IsManifold I ∞ M] {x y : M} (hy : y ∈ (extChartAt I x).source)
    (hy' : extChartAt I x y ∈ interior (extChartAt I x).target) {m : ℕ} {f : C^∞⟮I, M; ℝ⟯}
    (hf : f ∈ smoothVanishingIdeal I y ^ (m + 1)) {k : ℕ} (hk : k ≤ m) :
    iteratedFDeriv ℝ k ((f : M → ℝ) ∘ (extChartAt I x).symm) (extChartAt I x y) = 0 :=
  iteratedFDeriv_comp_eq_zero_of_mem_smoothVanishingIdeal_pow
    ((extChartAt I x).left_inv hy) (fun g ↦ contMDiffAt_iff_contDiffAt.mp
      ((g.contMDiff.contMDiffAt.comp_contMDiffWithinAt _
        (contMDiffWithinAt_extChartAt_symm_target x (interior_subset hy'))).contMDiffAt
          (mem_interior_iff_mem_nhds.mp hy'))) hf hk

/-- A differential operator of order at most `m` on `C^∞(M)` vanishes at `x` on every function
in `I_x ^ (m + 1)`. -/
theorem differentialOperators_apply_eq_zero_of_mem_smoothVanishingIdeal_pow {m : ℕ}
    {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m) {x : M}
    {f : C^∞⟮I, M; ℝ⟯} (hf : f ∈ smoothVanishingIdeal I x ^ (m + 1)) :
    D f x = 0 := by
  have h := apply_mem_smul_top_of_mem_pow_smul_top hD (smoothVanishingIdeal I x)
    (x := f) (by simpa using hf)
  rwa [smul_eq_mul, Ideal.mul_top, mem_smoothVanishingIdeal_iff] at h

/-- A differential operator of order at most `m` on `C^∞(M)` takes the same value at `x` on two
smooth functions whose difference lies in `I_x ^ (m + 1)`. -/
theorem differentialOperators_apply_eq_of_sub_mem_smoothVanishingIdeal_pow {m : ℕ}
    {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m) {x : M}
    {f g : C^∞⟮I, M; ℝ⟯} (hfg : f - g ∈ smoothVanishingIdeal I x ^ (m + 1)) :
    D f x = D g x := by
  have h := differentialOperators_apply_eq_zero_of_mem_smoothVanishingIdeal_pow hD hfg
  rwa [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at h

/-- **Differential operators on `C^∞(M)` through the powers of the vanishing ideals.** A linear
endomorphism `D` of `C^∞(M)` is a differential operator of order at most `m`, in the sense of
iterated commutators with multiplication operators, if and only if `(D f)(x) = 0` for every point
`x` and every `f ∈ I_x ^ (m + 1)`. No continuity of `D` is assumed. -/
theorem mem_differentialOperators_iff_forall_apply_eq_zero {m : ℕ}
    {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯} :
    D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m ↔
      ∀ x, ∀ f ∈ smoothVanishingIdeal I x ^ (m + 1), D f x = 0 := by
  rw [mem_differentialOperators_iff_forall_apply_mem_smul_top
    (fun x : M ↦ (ContMDiffMap.evalAlgHom x : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ))
    ContMDiffMap.eq_zero_of_forall_mem_ker_evalAlgHom_smul_top]
  -- The kernel of evaluation at `x` is `I_x`, and `I_x • C^∞(M) = I_x`.
  simp only [ker_evalAlgHom_eq_smoothVanishingIdeal, smul_eq_mul, Ideal.mul_top,
    mem_smoothVanishingIdeal_iff]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- **The powers of the vanishing ideal.** At an interior point `x` of a finite-dimensional
Hausdorff real manifold, a smooth function is a finite sum of products of `m + 1` smooth functions
vanishing at `x` if and only if its chart expression has vanishing derivatives of every order at
most `m` at the image of `x`. -/
theorem mem_smoothVanishingIdeal_pow_succ_iff_of_isInteriorPoint {x : M}
    (hx : I.IsInteriorPoint x) (m : ℕ) (f : C^∞⟮I, M; ℝ⟯) :
    f ∈ smoothVanishingIdeal I x ^ (m + 1) ↔ ∀ k ≤ m,
      iteratedFDeriv ℝ k ((f : M → ℝ) ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 :=
  ⟨fun hf _ hk ↦
    iteratedFDeriv_comp_extChartAt_symm_eq_zero_of_mem_smoothVanishingIdeal_pow hx hf hk,
    mem_smoothVanishingIdeal_pow_succ_of_iteratedFDeriv_eq_zero hx⟩

/-- **The powers of the vanishing ideal**, indexed by the order of vanishing. At an interior point
`x`, a smooth function lies in `I_x ^ m` if and only if its chart expression has vanishing
derivatives of every order `k < m` at the image of `x`. For `m = 0` both sides always hold. -/
theorem mem_smoothVanishingIdeal_pow_iff_of_isInteriorPoint {x : M}
    (hx : I.IsInteriorPoint x) (m : ℕ) (f : C^∞⟮I, M; ℝ⟯) :
    f ∈ smoothVanishingIdeal I x ^ m ↔ ∀ k < m,
      iteratedFDeriv ℝ k ((f : M → ℝ) ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [mem_smoothVanishingIdeal_pow_succ_iff_of_isInteriorPoint hx, Nat.lt_succ_iff]

/-- **The powers of the vanishing ideal.** On a finite-dimensional Hausdorff boundaryless real
manifold, a smooth function is a finite sum of products of `m + 1` smooth functions vanishing at
`x` if and only if its chart expression has vanishing derivatives of every order at most `m` at
the image of `x`. -/
theorem mem_smoothVanishingIdeal_pow_succ_iff [BoundarylessManifold I M] (x : M) (m : ℕ)
    (f : C^∞⟮I, M; ℝ⟯) :
    f ∈ smoothVanishingIdeal I x ^ (m + 1) ↔ ∀ k ≤ m,
      iteratedFDeriv ℝ k ((f : M → ℝ) ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 :=
  mem_smoothVanishingIdeal_pow_succ_iff_of_isInteriorPoint BoundarylessManifold.isInteriorPoint m f

/-- **Powers of the vanishing ideal on an open subset.** A smooth function on an open subset
`U ∋ x` in the `n`-th power of the vanishing ideal at `x` agrees near `x` with the restriction of a
smooth function on `M` in the `n`-th power of the vanishing ideal at `x`. -/
theorem exists_mem_smoothVanishingIdeal_pow_eventuallyEq_comp_subtype_val
    {U : TopologicalSpace.Opens M} {x : U} {n : ℕ} {h : C^∞⟮I, U; ℝ⟯}
    (hh : h ∈ smoothVanishingIdeal I x ^ n) :
    ∃ g ∈ smoothVanishingIdeal I (x : M) ^ n, (g : M → ℝ) ∘ Subtype.val =ᶠ[𝓝 x] h := by
  induction n generalizing h with
  | zero =>
    obtain ⟨g, hg⟩ := h.contMDiff.exists_contMDiffMap_eventuallyEq_comp_subtype_val (x := x)
    exact ⟨g, by simp, hg⟩
  | succ n ih =>
    rw [pow_succ'] at hh
    refine Submodule.mul_induction_on hh (fun a ha b hb ↦ ?_) fun h₁ h₂ ↦ ?_
    · obtain ⟨g, hg⟩ := a.contMDiff.exists_contMDiffMap_eventuallyEq_comp_subtype_val (x := x)
      obtain ⟨g', hg', hbg⟩ := ih hb
      have hgx : g ∈ smoothVanishingIdeal I (x : M) := by
        rw [mem_smoothVanishingIdeal_iff]
        exact hg.eq_of_nhds.trans (mem_smoothVanishingIdeal_iff.1 ha)
      exact ⟨g * g', pow_succ' (smoothVanishingIdeal I (x : M)) n ▸ Ideal.mul_mem_mul hgx hg',
        hg.mul hbg⟩
    · rintro ⟨g₁, hg₁, hgh₁⟩ ⟨g₂, hg₂, hgh₂⟩
      exact ⟨g₁ + g₂, add_mem hg₁ hg₂, hgh₁.add hgh₂⟩

/-- **Jets as quotients.** At an interior point `x`, two smooth functions have the same class in
`C^∞(M) / I_x ^ (m + 1)`, the space of `m`-jets at `x`, if and only if their chart expressions have
the same derivatives of every order at most `m` at the image of `x`. -/
theorem quotient_mk_smoothVanishingIdeal_pow_succ_eq_iff {x : M} (hx : I.IsInteriorPoint x)
    (m : ℕ) (f g : C^∞⟮I, M; ℝ⟯) :
    Ideal.Quotient.mk (smoothVanishingIdeal I x ^ (m + 1)) f =
        Ideal.Quotient.mk (smoothVanishingIdeal I x ^ (m + 1)) g ↔
      ∀ k ≤ m, iteratedFDeriv ℝ k ((f : M → ℝ) ∘ (extChartAt I x).symm) (extChartAt I x x) =
        iteratedFDeriv ℝ k ((g : M → ℝ) ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  have hx' := (ModelWithCorners.isInteriorPoint_iff (I := I)).mp hx
  obtain ⟨u, hu, hfu⟩ := exists_contDiff_comp_extChartAt_symm_eventuallyEq hx' f
  obtain ⟨v, hv, hgv⟩ := exists_contDiff_comp_extChartAt_symm_eventuallyEq hx' g
  have hsub : ((f - g : C^∞⟮I, M; ℝ⟯) : M → ℝ) ∘ (extChartAt I x).symm =ᶠ[𝓝 _] u - v :=
    hfu.sub hgv
  rw [Ideal.Quotient.eq, mem_smoothVanishingIdeal_pow_succ_iff_of_isInteriorPoint hx]
  refine forall₂_congr fun k _ ↦ ?_
  rw [(hsub.iteratedFDeriv ℝ k).eq_of_nhds, (hfu.iteratedFDeriv ℝ k).eq_of_nhds,
    (hgv.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_sub_apply (hu.contDiffAt.of_le (by simp)) (hv.contDiffAt.of_le (by simp)),
    sub_eq_zero]

/-- **Differential operators factor through jets.** At an interior point `x`, a differential
operator of order at most `m` on `C^∞(M)`, in the sense of iterated commutators with
multiplication operators, takes the same value at `x` on two smooth functions whose chart
expressions have the same derivatives of every order at most `m` at the image of `x`. -/
theorem differentialOperators_apply_eq_of_iteratedFDeriv_eq {m : ℕ}
    {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m) {x : M}
    (hx : I.IsInteriorPoint x) {f g : C^∞⟮I, M; ℝ⟯}
    (hfg : ∀ k ≤ m,
      iteratedFDeriv ℝ k ((f : M → ℝ) ∘ (extChartAt I x).symm) (extChartAt I x x) =
        iteratedFDeriv ℝ k ((g : M → ℝ) ∘ (extChartAt I x).symm) (extChartAt I x x)) :
    D f x = D g x :=
  differentialOperators_apply_eq_of_sub_mem_smoothVanishingIdeal_pow hD <| by
    rw [← Ideal.Quotient.eq]
    exact (quotient_mk_smoothVanishingIdeal_pow_succ_eq_iff hx m f g).mpr hfg

/-- **Differential operators are local.** A differential operator of order at most `m` on
`C^∞(M)` takes the same value at `x` on two smooth functions that agree near `x`: their difference
vanishes near `x`, so it lies in `I_x ^ (m + 1)`. This holds at boundary points as well. -/
theorem differentialOperators_apply_eq_of_eventuallyEq {m : ℕ}
    {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m) {x : M}
    {f g : C^∞⟮I, M; ℝ⟯} (hfg : (f : M → ℝ) =ᶠ[𝓝 x] g) :
    D f x = D g x :=
  differentialOperators_apply_eq_of_sub_mem_smoothVanishingIdeal_pow hD <|
    mem_smoothVanishingIdeal_pow_of_eventuallyEq_zero
      (by simpa [ContMDiffMap.coe_sub, sub_eq_zero] using hfg.sub_eq) _

/-- A differential operator on `C^∞(M)` does not enlarge supports: `D f` vanishes outside the
closed support of `f`. -/
theorem tsupport_differentialOperators_apply_subset {m : ℕ}
    {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m)
    (f : C^∞⟮I, M; ℝ⟯) : tsupport (D f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
  by_contra hf
  have h := differentialOperators_apply_eq_of_eventuallyEq hD
    (g := 0) (by simpa using (notMem_tsupport_iff_eventuallyEq.1 hf))
  exact hx (by simpa using h)

/-- A differential operator on `C^∞(M)` sends compactly supported functions to compactly supported
functions. -/
theorem _root_.HasCompactSupport.differentialOperators_apply {m : ℕ}
    {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hD : D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m)
    {f : C^∞⟮I, M; ℝ⟯} (hf : HasCompactSupport f) : HasCompactSupport (D f) :=
  hf.mono' (subset_tsupport _ |>.trans (tsupport_differentialOperators_apply_subset hD f))

end TauCeti

/-! ### Jets in the charts of the maximal atlas -/

namespace OpenPartialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A function in `I_x ^ (m + 1)` has a chart expression whose derivatives of order at most `m`
vanish at `e x`, in every chart `e` of the maximal atlas whose source contains `x`. -/
theorem iteratedFDeriv_comp_symm_eq_zero_of_mem_smoothVanishingIdeal_pow
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {x : M}
    (hx : x ∈ e.source) {m : ℕ} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hf : f ∈ TauCeti.smoothVanishingIdeal 𝓘(ℝ, E) x ^ (m + 1)) {k : ℕ} (hk : k ≤ m) :
    iteratedFDeriv ℝ k ((f : M → ℝ) ∘ e.symm) (e x) = 0 :=
  TauCeti.iteratedFDeriv_comp_eq_zero_of_mem_smoothVanishingIdeal_pow (e.left_inv hx)
    (fun g ↦ ContMDiffAt.contDiffAt_comp_symm_of_mem_maximalAtlas g.contMDiff.contMDiffAt he hx)
    hf hk

end OpenPartialHomeomorph

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **Operators depending on chart jets are differential operators.** If every point `x` lies in
the source of a chart `e` of the maximal atlas such that `(D f)(x) = 0` whenever the chart
expression `f ∘ e⁻¹` has vanishing derivatives of order at most `m` at `e x`, then `D` is a
differential operator of order at most `m` in Grothendieck's sense. -/
theorem mem_differentialOperators_of_forall_apply_eq_zero_of_iteratedFDeriv_eq_zero {m : ℕ}
    {D : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (h : ∀ x : M, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, x ∈ e.source ∧
      ∀ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
        (∀ k ≤ m, iteratedFDeriv ℝ k ((f : M → ℝ) ∘ e.symm) (e x) = 0) → D f x = 0) :
    D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ m := by
  refine mem_differentialOperators_iff_forall_apply_eq_zero.2 fun x f hf ↦ ?_
  obtain ⟨e, he, hx, hD⟩ := h x
  exact hD f fun k hk ↦
    e.iteratedFDeriv_comp_symm_eq_zero_of_mem_smoothVanishingIdeal_pow he hx hf hk

end TauCeti
