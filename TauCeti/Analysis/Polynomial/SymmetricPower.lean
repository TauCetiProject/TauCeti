/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import TauCeti.RingTheory.Polynomial.SymmetricPower
public import TauCeti.Topology.Algebra.Polynomial.Basic
public import TauCeti.Topology.Sym.Disjoint
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Polynomial.Monic.RootBound
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# The elementary symmetric chart is a homeomorphism

`Sym.coeffEquiv` presents the `n`-th symmetric power of an algebraically closed field `K`
as the affine space `Fin n → K`, by sending an unordered `n`-tuple to the lower coefficients of the
monic polynomial having it as its root multiset. That equivalence is pure algebra. This file proves
that, when `K` is a proper normed field — `ℂ` being the case of interest — it is a
**homeomorphism** for the quotient topology of `Sym.instTopologicalSpace`.

Both halves are elementary, but neither is formal:

* the coefficients are polynomial in the roots, so the chart is continuous;
* the roots are *not* a polynomial function of the coefficients, and continuity of the inverse is
  the classical statement that the roots of a monic polynomial depend continuously on its
  coefficients. It is obtained here from **Cauchy's bound** `Polynomial.cauchyBound`: a root of a
  monic polynomial is bounded by its coefficients, so the coefficient map is proper, hence closed,
  and a closed continuous bijection is a homeomorphism.

## Main declarations

* `Sym.continuous_coeffEquiv_comp_ofFn`: the coefficients depend continuously on an
  ordered tuple of roots.
* `Sym.continuous_coeffEquiv`: they depend continuously on the unordered tuple.
* `TauCeti.Polynomial.analyticAt_coeff_prod_X_sub_C` and
  `Sym.analyticAt_coeffEquiv_ofFn`: the same forward coefficient map is analytic over any
  nontrivially normed field.
* `Sym.continuous_esymm`: the elementary symmetric functions of an unordered tuple depend
  continuously on it, over any topological semiring.
* `Sym.continuous_sum_map_mul_esymm_erase`: so does the weighted sum
  `∑_{w ∈ s} f(w) e_k(s ∖ w)`, for a continuous weight `f`, over any topological ring.
* `Sym.continuous_eval_toMonic`, `Sym.continuous_eval_toMonic_const`: the monic polynomial
  `∏_{a ∈ s} (X - a)` of a tuple, evaluated at a point, is jointly continuous in the point and the
  tuple, over any topological ring.
* `Sym.tendstoLocallyUniformlyOn_eval_toMonic`: along a continuous family of tuples, these values
  converge locally uniformly as the point converges.
* `Sym.norm_le_norm_coeffEquiv_ofFn_add_one`: Cauchy's bound on the symmetric power, that
  an ordered tuple is bounded by one more than the norm of its coefficient tuple.
* `Sym.isProperMap_coeffEquiv_comp_ofFn`: consequently the coefficient map
  `(Fin n → K) → (Fin n → K)` is proper.
* `Sym.coeffHomeomorph`: the **elementary symmetric chart** `Sym K n ≃ₜ (Fin n → K)`.
* `Sym.continuous_ofEsymm`: the unordered tuple with prescribed elementary symmetric functions
  depends continuously on them.
* `Sym.continuousOn_comp_of_esymm`, `Sym.tendstoLocallyUniformlyOn_comp_of_esymm`: so a
  continuous function on `Sym K n` of `n` roots is continuous in, and converges locally uniformly
  with, their elementary symmetric functions.
* `Sym.eventually_exists_ofFn_eq_coeffEquiv_symm`: the inverse of `Sym.coeffHomeomorph` read on
  ordered tuples, that nearby coefficient tuples come from ordered tuples close coordinate by
  coordinate; this is continuity of roots with multiplicity, stated for polynomials in
  `TauCeti/Analysis/Polynomial/ContinuityOfRoots/Basic.lean`.
* `Sym.isOpenEmbedding_coeffEquiv_comp_map`: the chart induced by an open coordinate
  embedding, whose symmetric power is an open subspace of affine space.
* `Sym.isOpenEmbedding_coeffEquiv_comp_ofFn_map`: the chart on a product mapped into
  pairwise disjoint open coordinate ranges, one point in each.
* `Polynomial.analyticOnNhd_coeffEquiv_map_eval_coeffEquiv_symm`: applying a univariate
  polynomial to every point induces an analytic map in coefficient coordinates, including at
  tuples where points collide.

In Heegaard Floer theory the symmetric product `Sym^g(Σ)` of a surface carries the complex structure
induced by the one of `Σ` (Ozsváth--Szabó, [arXiv:math/0101206](https://arxiv.org/abs/math/0101206),
§2.2). Elementary symmetric functions give its charts: a holomorphic coordinate on the surface
identifies a neighbourhood in `Sym^g(Σ)` with an open subset of `Sym^g(ℂ)`, and the chart below is
what makes that a chart on a topological manifold; the charted structure is assembled from it in
`TauCeti/Geometry/Manifold/SymmetricPower.lean`. Away from the diagonal the continuity proved here
is upgraded to analyticity in `TauCeti/Analysis/Polynomial/SimpleRoots/Basic.lean`, and its assembly
across the blocks of an elementary-symmetric chart, including colliding points over `ℂ`, is in
`TauCeti/Analysis/Polynomial/RootSum/Family.lean`. The complex atlas is
`TauCeti.isManifold_symChartedSpace`; the tangent-space criterion for products of locally
parametrized immersed curves is `TauCeti.isMaximalTotallyReal_range_fderiv_symChartAt_ofFn`. For
transition maps at colliding tuples, this file also handles the case induced by a univariate
polynomial; the general holomorphic case over `ℂ` is
`Sym.analyticAt_coeffEquiv_map_coeffEquiv_symm_of_analyticAt` in
`TauCeti/Analysis/Polynomial/RootSum.lean`.
-/

public section

-- `Polynomial` is opened outside `namespace TauCeti` so that it names Mathlib's namespace rather
-- than `TauCeti.Polynomial`, which the import above populates.
open Filter Polynomial Topology

namespace TauCeti

namespace Polynomial

/-! ### Analyticity of the coefficients -/

section Analyticity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The image of the monic polynomial with lower coefficients `c` under a linear map depends
analytically on `c`: it is affine in `c`. -/
theorem analyticAt_linearMap_monicOfCoeff {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ} (Λ : 𝕜[X] →ₗ[𝕜] F) (c₀ : Fin n → 𝕜) :
    AnalyticAt 𝕜 (fun c => Λ (monicOfCoeff c)) c₀ := by
  have h : (fun c : Fin n → 𝕜 => Λ (monicOfCoeff c)) =
      fun c => Λ (X ^ n) + ∑ i : Fin n, c i • Λ (monomial (i : ℕ) 1) := by
    funext c
    have hp : monicOfCoeff c = X ^ n + ∑ i : Fin n, c i • monomial (i : ℕ) (1 : 𝕜) :=
      Polynomial.funext fun z => by
        simp [eval_monicOfCoeff, eval_finsetSum, smul_monomial]
    simp [hp, map_sum, map_smul]
  rw [h]
  exact analyticAt_const.add (Finset.univ.analyticAt_fun_sum fun i _ =>
    ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n => 𝕜) i).analyticAt c₀).smul
      analyticAt_const)

/-- The coefficients of `∏ i ∈ s, (X - C (v i))` depend analytically on the tuple `v` of roots.

This is the elementary half of the chart, and the analytic counterpart of
`TauCeti.Polynomial.continuous_coeff_prod_X_sub_C`: each coefficient is, up to sign, an elementary
symmetric function of the roots, so the analyticity of the ring operations is all that is used. -/
theorem analyticAt_coeff_prod_X_sub_C {ι : Type*} [Fintype ι] (s : Finset ι) (k : ℕ)
    (v₀ : ι → 𝕜) : AnalyticAt 𝕜 (fun v : ι → 𝕜 => (∏ i ∈ s, (X - C (v i))).coeff k) v₀ := by
  classical
  have hproj : ∀ i : ι, AnalyticAt 𝕜 (fun v : ι → 𝕜 => v i) v₀ := fun i =>
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι => 𝕜) i).analyticAt _
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    exact analyticAt_const
  | @insert a s ha ih =>
    cases k with
    | zero =>
      have hpt : (fun v : ι → 𝕜 => (∏ i ∈ insert a s, (X - C (v i))).coeff 0) =
          fun v => -v a * (∏ i ∈ s, (X - C (v i))).coeff 0 := by
        funext v
        rw [Finset.prod_insert ha, mul_coeff_zero]
        simp
      rw [hpt]
      exact (hproj a).neg.mul (ih 0)
    | succ k =>
      have hpt : (fun v : ι → 𝕜 => (∏ i ∈ insert a s, (X - C (v i))).coeff (k + 1)) =
          fun v => (∏ i ∈ s, (X - C (v i))).coeff k
            - v a * (∏ i ∈ s, (X - C (v i))).coeff (k + 1) := by
        funext v
        rw [Finset.prod_insert ha, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      rw [hpt]
      exact (ih k).sub ((hproj a).mul (ih (k + 1)))

end Analyticity

end Polynomial

end TauCeti

namespace Sym

/-! ### Analyticity of the coefficients -/

section Analyticity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsAlgClosed 𝕜] {n : ℕ}

/-- The elementary symmetric chart is analytic in an ordered presentation of the tuple: by Vieta's
formulas its coordinates are, up to sign, the elementary symmetric polynomials of the ordered
tuple. -/
theorem analyticAt_coeffEquiv_ofFn (v₀ : Fin n → 𝕜) :
    AnalyticAt 𝕜 (fun v : Fin n → 𝕜 => coeffEquiv 𝕜 n (Sym.ofFn v)) v₀ := by
  refine AnalyticAt.pi fun i => ?_
  simp only [coeffEquiv_ofFn_apply]
  exact TauCeti.Polynomial.analyticAt_coeff_prod_X_sub_C _ _ _

end Analyticity

/-- The elementary symmetric functions of an unordered tuple depend continuously on it: read on an
ordered tuple `f`, the `k`-th one is the value at `f` of the elementary symmetric polynomial
`MvPolynomial.esymm (Fin n) R k`. -/
@[continuity, fun_prop]
theorem continuous_esymm {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] {n : ℕ} (k : ℕ) :
    Continuous fun s : Sym R n => (s : Multiset R).esymm k := by
  rw [continuous_iff_comp_ofFn]
  have h : (fun s : Sym R n => (s : Multiset R).esymm k) ∘ ofFn =
      fun f : Fin n → R => MvPolynomial.eval f (MvPolynomial.esymm (Fin n) R k) := by
    funext f
    rw [Function.comp_apply, coe_ofFn, ← Fin.univ_val_map,
      ← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) R k f, MvPolynomial.aeval_eq_eval]
  rw [h]
  exact MvPolynomial.continuous_eval _

/-- For a continuous weight `f`, the sum `∑_{w ∈ s} f(w) e_k(s ∖ w)` over the points of an
unordered tuple `s` depends continuously on `s`. -/
@[continuity, fun_prop]
theorem continuous_sum_map_mul_esymm_erase {R : Type*} [CommRing R] [DecidableEq R]
    [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ} {f : R → R} (hf : Continuous f) (k : ℕ) :
    Continuous fun s : Sym R n =>
      ((s : Multiset R).map fun w => f w * ((s : Multiset R).erase w).esymm k).sum := by
  simp_rw [Multiset.sum_map_mul_esymm_erase]
  exact continuous_finsetSum _ fun i _ => (continuous_const.mul (continuous_esymm _)).mul
    (continuous_sum_map ((continuous_pow i).mul hf))

/-- The monic polynomial `∏_{a ∈ s} (X - a)` of an unordered tuple `s`, evaluated at `q`, depends
jointly continuously on `q` and `s`: by Vieta's formulas it is
`∑ i ≤ n, (-1) ^ (n - i) e_{n - i}(s) q ^ i`. -/
theorem continuous_eval_toMonic {R : Type*} [CommRing R] [Nontrivial R] [TopologicalSpace R]
    [IsTopologicalRing R] {n : ℕ} :
    Continuous fun p : R × Sym R n => (toMonic p.2 : R[X]).eval p.1 := by
  have h (p : R × Sym R n) : (toMonic p.2 : R[X]).eval p.1 =
      ∑ i ∈ Finset.range (n + 1), (-1) ^ (n - i) * (p.2 : Multiset R).esymm (n - i) * p.1 ^ i := by
    rw [eval_eq_sum_range, natDegree_toMonic]
    exact Finset.sum_congr rfl fun i hi => by
      rw [coeff_toMonic _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.mul ((continuous_esymm _).comp continuous_snd)).mul (continuous_fst.pow i)

/-- For a fixed point `q`, the value `∏_{a ∈ s} (q - a)` of the monic polynomial of an unordered
tuple `s` depends continuously on `s`. -/
theorem continuous_eval_toMonic_const {R : Type*} [CommRing R] [Nontrivial R] [TopologicalSpace R]
    [IsTopologicalRing R] {n : ℕ} (q : R) :
    Continuous fun s : Sym R n => (toMonic s : R[X]).eval q :=
  continuous_eval_toMonic.comp (Continuous.prodMk_right q)

/-- Along a continuous family `v` of unordered tuples on an open subset `T` of a locally compact
space, the functions `z ↦ ∏_{a ∈ v z} (q - a)` converge locally uniformly on `T` to
`z ↦ ∏_{a ∈ v z} (p₀ - a)` as `q` tends to `p₀`, along any filter finer than `𝓝 p₀`. -/
theorem tendstoLocallyUniformlyOn_eval_toMonic {R X : Type*} [CommRing R] [Nontrivial R]
    [UniformSpace R] [IsTopologicalRing R] [TopologicalSpace X] [LocallyCompactSpace X] {n : ℕ}
    {v : X → Sym R n} {T : Set X} (hT : IsOpen T) (hv : ContinuousOn v T) {p₀ : R}
    {l : Filter R} (hl : l ≤ 𝓝 p₀) :
    TendstoLocallyUniformlyOn (fun q z => (toMonic (v z) : R[X]).eval q)
      (fun z => (toMonic (v z) : R[X]).eval p₀) l T := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hT).2 fun L hLT hL u hu => ?_
  -- Elaborated without an expected type: unifying the composite with the uncurried family
  -- below is slow.
  have hH := (continuous_eval_toMonic (R := R) (n := n)).comp_continuousOn
    (continuousOn_fst.prodMk
      (hv.comp continuousOn_snd fun p (hp : p ∈ Set.univ ×ˢ L) => hLT hp.2))
  obtain ⟨N, hN, hNu⟩ := hL.mem_uniformity_of_prod
    (f := fun q z => (toMonic (v z) : R[X]).eval q) hH (Set.mem_univ p₀) (symm_le_uniformity hu)
  rw [nhdsWithin_univ] at hN
  exact mem_of_superset (hl hN) fun q hq z hz => hNu q hq z hz

section Chart

variable {K : Type*} [NormedField K] [IsAlgClosed K] {n : ℕ}

/-- The coefficient map `(Fin n → K) → (Fin n → K)`, the elementary symmetric chart read on ordered
tuples, is continuous. -/
@[continuity, fun_prop]
theorem continuous_coeffEquiv_comp_ofFn :
    Continuous fun f : Fin n → K => coeffEquiv K n (Sym.ofFn f) := by
  refine continuous_pi fun i => ?_
  simp only [coeffEquiv_ofFn_apply]
  exact TauCeti.Polynomial.continuous_coeff_prod_X_sub_C Finset.univ i

/-- The elementary symmetric chart is continuous: the coefficients of a monic polynomial depend
continuously on the unordered tuple of its roots. -/
@[continuity, fun_prop]
theorem continuous_coeffEquiv : Continuous (coeffEquiv K n) :=
  Sym.continuous_iff_comp_ofFn.2 continuous_coeffEquiv_comp_ofFn

/-- **Cauchy's bound** on the symmetric power: the points of an unordered tuple are bounded by one
more than the sup-norm of its elementary symmetric chart, because each of them is a root of the
monic polynomial those coordinates present. -/
theorem norm_le_norm_coeffEquiv_ofFn_add_one (f : Fin n → K) :
    ‖f‖ ≤ ‖coeffEquiv K n (Sym.ofFn f)‖ + 1 := by
  have hnonneg : (0 : ℝ) ≤ ‖coeffEquiv K n (Sym.ofFn f)‖ + 1 := by positivity
  refine (pi_norm_le_iff_of_nonneg hnonneg).2 fun j => ?_
  have hmonic : (toMonic (Sym.ofFn f) : K[X]).Monic := monic_toMonic _
  have hroot : (toMonic (Sym.ofFn f) : K[X]).IsRoot (f j) :=
    mem_iff_isRoot.1 (Sym.mem_coe.2 (Sym.mem_ofFn.2 ⟨j, rfl⟩))
  refine (hroot.norm_lt_add_one hmonic fun i hi => ?_).le
  rw [natDegree_toMonic] at hi
  have hcoord := norm_le_pi_norm (coeffEquiv K n (Sym.ofFn f)) ⟨i, hi⟩
  rwa [coeffEquiv_apply_eq_coeff] at hcoord

variable [ProperSpace K]

/-- The coefficient map is proper: bounded coefficients force bounded roots, by Cauchy's bound. -/
theorem isProperMap_coeffEquiv_comp_ofFn :
    IsProperMap fun f : Fin n → K => coeffEquiv K n (Sym.ofFn f) := by
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨continuous_coeffEquiv_comp_ofFn, ?_⟩
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun f => ?_)
    (tendsto_atTop_add_const_right _ (-1) tendsto_norm_cobounded_atTop)
  have := norm_le_norm_coeffEquiv_ofFn_add_one f
  linarith

/-- The elementary symmetric chart is a closed map. -/
theorem isClosedMap_coeffEquiv : IsClosedMap (coeffEquiv K n) := by
  intro C hC
  have himage : coeffEquiv K n '' C =
      (fun f : Fin n → K => coeffEquiv K n (Sym.ofFn f)) '' (Sym.ofFn ⁻¹' C) := by
    rw [← Set.image_image (coeffEquiv K n) Sym.ofFn (Sym.ofFn ⁻¹' C),
      Set.image_preimage_eq _ Sym.ofFn_surjective]
  rw [himage]
  exact isProperMap_coeffEquiv_comp_ofFn.isClosedMap _ (hC.preimage Sym.continuous_ofFn)

variable (K n)

/-- The **elementary symmetric chart** on the `n`-th symmetric power of a proper algebraically
closed normed field is a homeomorphism onto affine `n`-space: an unordered `n`-tuple is determined,
continuously and with continuous inverse, by the lower coefficients of its monic polynomial.

Continuity of the inverse is the classical continuity of the roots of a monic polynomial in its
coefficients; it comes from `Sym.isProperMap_coeffEquiv_comp_ofFn`, and hence from Cauchy's
bound. -/
noncomputable def coeffHomeomorph : Sym K n ≃ₜ (Fin n → K) :=
  (coeffEquiv K n).toHomeomorphOfContinuousClosed continuous_coeffEquiv isClosedMap_coeffEquiv

/-- The chart homeomorphism is the chart equivalence. -/
@[simp]
theorem coeffHomeomorph_apply (s : Sym K n) : coeffHomeomorph K n s = coeffEquiv K n s := by
  simp [coeffHomeomorph]

/-- The inverse chart homeomorphism is the inverse chart equivalence. -/
@[simp]
theorem coeffHomeomorph_symm_apply (f : Fin n → K) :
    ((coeffHomeomorph K n).symm f : Sym K n) = (coeffEquiv K n).symm f := by
  simp [coeffHomeomorph]

variable {K n}

/-- The inverse of the elementary symmetric chart is continuous: the roots of a monic polynomial
depend continuously on its coefficients. -/
@[continuity, fun_prop]
theorem continuous_coeffEquiv_symm : Continuous (coeffEquiv K n).symm :=
  (coeffHomeomorph K n).symm.continuous.congr (coeffHomeomorph_symm_apply K n)

/-- The unordered tuple with prescribed elementary symmetric functions depends continuously on
them: the roots of a monic polynomial depend continuously on its coefficients. -/
@[continuity, fun_prop]
theorem continuous_ofEsymm : Continuous fun d : Fin n → K => ofEsymm d := by
  have h : (fun d : Fin n → K => ofEsymm d) =
      fun d => (coeffHomeomorph K n).symm fun i : Fin n => (-1) ^ (n - (i : ℕ)) * d i.rev :=
    funext fun d => by
      rw [coeffHomeomorph_symm_apply, Equiv.eq_symm_apply]
      exact funext (coeffEquiv_ofEsymm d)
  rw [h]
  exact (coeffHomeomorph K n).symm.continuous.comp <|
    continuous_pi fun i => continuous_const.mul (continuous_apply i.rev)

/-- **Continuity of roots on ordered tuples.** Every coefficient tuple close enough to that of the
ordered tuple `a` is the coefficient tuple of an ordered tuple `b` with each `b i` close to `a i`.

This is the continuity of `(coeffHomeomorph K n).symm`, read through the open quotient map
`Sym.ofFn`: it matches the roots with multiplicity, not merely each root to a nearby one. -/
theorem eventually_exists_ofFn_eq_coeffEquiv_symm (a : Fin n → K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 (coeffEquiv K n (Sym.ofFn a)),
      ∃ b : Fin n → K, Sym.ofFn b = (coeffEquiv K n).symm c ∧ ∀ i, ‖a i - b i‖ < ε := by
  have hnhds : Sym.ofFn '' Metric.ball a ε ∈
      𝓝 ((coeffHomeomorph K n).symm (coeffHomeomorph K n (Sym.ofFn a))) := by
    rw [Homeomorph.symm_apply_apply]
    exact Sym.isOpenMap_ofFn.image_mem_nhds (Metric.ball_mem_nhds a hε)
  rw [← coeffHomeomorph_apply]
  filter_upwards [(coeffHomeomorph K n).symm.continuous.continuousAt.preimage_mem_nhds hnhds]
    with c ⟨b, hb, hbc⟩
  refine ⟨b, by simpa using hbc, fun i => ?_⟩
  rw [norm_sub_rev, ← dist_eq_norm]
  exact (dist_pi_lt_iff hε).1 hb i

/-- **The elementary symmetric chart on a coordinate patch.** An open coordinate embedding into
`K` induces an open embedding of its `n`-th symmetric power into affine `n`-space, charted by the
elementary symmetric functions of its points.

This is the local model of the symmetric power of a Riemann surface at a tuple all of whose points
lie in one coordinate patch; a general tuple is split into such groups by
`Sym.isOpenEmbedding_sumSubtype`. -/
theorem isOpenEmbedding_coeffEquiv_comp_map {X : Type*} [TopologicalSpace X] {f : X → K}
    (hf : IsOpenEmbedding f) :
    IsOpenEmbedding fun s : Sym X n => coeffEquiv K n (Sym.map f s) := by
  have hemb := (coeffHomeomorph K n).isOpenEmbedding.comp
    (Sym.isOpenEmbedding_map (n := n) hf)
  simpa [Function.comp_def] using hemb

/-- **The elementary symmetric chart away from the diagonal.** For open coordinate embeddings with
pairwise disjoint ranges, one point in each, the elementary symmetric functions chart the tuple of
points: their product is an open subspace of affine `n`-space.

For `Sym^g` of a Riemann surface this is the chart in which the totally real torus of a Heegaard
diagram, a product of `g` curves lying in disjoint pieces, is read. -/
theorem isOpenEmbedding_coeffEquiv_comp_ofFn_map {X : Fin n → Type*}
    [∀ i, TopologicalSpace (X i)] (f : ∀ i, X i → K)
    (hf : ∀ i, IsOpenEmbedding (f i))
    (h : Pairwise (Function.onFun Disjoint fun i => Set.range (f i))) :
    IsOpenEmbedding fun x : ∀ i, X i => coeffEquiv K n (Sym.ofFn fun i => f i (x i)) := by
  have hemb := (coeffHomeomorph K n).isOpenEmbedding.comp (Sym.isOpenEmbedding_ofFn_map f hf h)
  simpa [Function.comp_def] using hemb

/-! ### Continuous functions of the roots -/

/-- **A continuous function of the roots depends continuously on the coefficients.** Let `Φ` be a
function of multisets in `K` that is continuous on `Sym K n`. If `R₀ z` has `n` elements for
`z ∈ U` and its elementary symmetric functions `e_j(R₀ z)`, `1 ≤ j ≤ n`, are continuous on `U`,
then so is `z ↦ Φ (R₀ z)`. -/
theorem continuousOn_comp_of_esymm {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {Φ : Multiset K → E} (hΦ : Continuous fun s : Sym K n => Φ s) {U : Set X}
    {R₀ : X → Multiset K} (hcard : ∀ z ∈ U, Multiset.card (R₀ z) = n)
    (hR₀ : ∀ j ∈ Finset.Icc 1 n, ContinuousOn (fun z => (R₀ z).esymm j) U) :
    ContinuousOn (fun z => Φ (R₀ z)) U :=
  ((hΦ.comp continuous_ofEsymm).comp_continuousOn
    (continuousOn_pi.2 fun i => hR₀ _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩))).congr
    fun z hz => congrArg Φ (congrArg Subtype.val (ofEsymm_esymm ⟨R₀ z, hcard z hz⟩)).symm

/-- **A continuous function of the roots converges with the coefficients.** Let `Φ` be a function
of multisets in `K` that is continuous on `Sym K n`, and let `R i z` and `R₀ z` have `n` elements
for `z ∈ U`, an open subset of a locally compact space. If the elementary symmetric functions
`e_j(R i z)` converge locally uniformly on `U` to `e_j(R₀ z)`, `1 ≤ j ≤ n`, and these limits are
continuous on `U`, then `Φ (R i z)` converges locally uniformly on `U` to `Φ (R₀ z)`. -/
theorem tendstoLocallyUniformlyOn_comp_of_esymm {X E ι : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [UniformSpace E] {l : Filter ι} {Φ : Multiset K → E}
    (hΦ : Continuous fun s : Sym K n => Φ s) {U : Set X} (hU : IsOpen U)
    {R : ι → X → Multiset K} {R₀ : X → Multiset K}
    (hcard : ∀ i, ∀ z ∈ U, Multiset.card (R i z) = n)
    (hcard₀ : ∀ z ∈ U, Multiset.card (R₀ z) = n)
    (hR : ∀ j ∈ Finset.Icc 1 n,
      TendstoLocallyUniformlyOn (fun i z => (R i z).esymm j) (fun z => (R₀ z).esymm j) l U)
    (hR₀ : ∀ j ∈ Finset.Icc 1 n, ContinuousOn (fun z => (R₀ z).esymm j) U) :
    TendstoLocallyUniformlyOn (fun i z => Φ (R i z)) (fun z => Φ (R₀ z)) l U := by
  -- Read both sides through the tuples of elementary symmetric functions.
  have hΦΨ (s : Multiset K) (hs : Multiset.card s = n) :
      Φ s = Φ (ofEsymm fun k : Fin n => s.esymm ((k : ℕ) + 1)) :=
    congrArg Φ (congrArg Subtype.val (ofEsymm_esymm ⟨s, hs⟩)).symm
  have hβ : TendstoLocallyUniformlyOn (fun i z (k : Fin n) => (R i z).esymm ((k : ℕ) + 1))
      (fun z k => (R₀ z).esymm ((k : ℕ) + 1)) l U :=
    TauCeti.tendstoLocallyUniformlyOn_pi fun k => hR _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hγ : ContinuousOn (fun z (k : Fin n) => (R₀ z).esymm ((k : ℕ) + 1)) U :=
    continuousOn_pi.2 fun k => hR₀ _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 fun C hCU hC => ?_
  exact ((hC.image_of_continuousOn (hγ.mono hCU)).comp_tendstoUniformlyOn
    (fun _ _ => (hΦ.comp continuous_ofEsymm).continuousAt)
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hβ C hCU hC)).congr
      (.of_forall fun i z hz => (hΦΨ _ (hcard i z (hCU hz))).symm) |>.congr_right
        fun z hz => (hΦΨ _ (hcard₀ z (hCU hz))).symm

end Chart

end Sym

namespace Polynomial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsAlgClosed 𝕜] {n : ℕ}

/-- **Applying a polynomial to a tuple is analytic in elementary symmetric coefficients.**
The coordinate representation is analytic everywhere, including at coefficient tuples whose
corresponding points collide. -/
theorem analyticOnNhd_coeffEquiv_map_eval_coeffEquiv_symm (q : 𝕜[X]) :
    AnalyticOnNhd 𝕜 (fun c => Sym.coeffEquiv 𝕜 n
      (Sym.map (fun z => eval z q) ((Sym.coeffEquiv 𝕜 n).symm c))) Set.univ := by
  obtain ⟨Q, hQ⟩ := exists_coeffEquiv_map_eval_coeffEquiv_symm_eq_eval
    (K := 𝕜) (n := n) q
  refine fun c _ => AnalyticAt.congr (f := fun c i => MvPolynomial.eval c (Q i))
    (AnalyticAt.pi fun i => ?_) ?_
  · have h := AnalyticOnNhd.eval_continuousLinearMap
      (ContinuousLinearMap.id 𝕜 (Fin n → 𝕜)) (Q i) c (Set.mem_univ c)
    simp only [ContinuousLinearMap.id_apply] at h
    exact h
  · filter_upwards with c using (hQ c).symm

end Polynomial
