/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
public import TauCeti.Analysis.Sobolev.Semiclassical.Localization
public import TauCeti.Analysis.Sobolev.Semiclassical.UniformlyLocal.Mixed
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp

/-!
# Localizing semiclassical Sobolev norms to the boxes of a lattice

Let `E` be a finite-dimensional real inner product space with an orthonormal basis
`b : OrthonormalBasis (Fin n) ℝ E`, and `h > 0` a length scale. The integer translates of the
smooth bump `χ = TauCeti.latticeBump n` form a partition of unity of `ℝⁿ`
(`TauCeti.hasSum_latticeBump_sub`) with overlap at most `3ⁿ`
(`TauCeti.card_filter_sub_latticePoint_mem_tsupport_le`). Read in the coordinates of `b` and at
scale `h`, they give the **box cutoffs**

`χₘ(y) = χ (b.repr (h⁻¹ • y) - m)`,  `m ∈ ℤⁿ`,

supported in the boxes of side `2h` centred at the points of the lattice `h b(ℤⁿ)`, summing to one
everywhere, with semiclassical derivative bounds `hⁱ ‖Dⁱ χₘ‖ ≤ ‖Dⁱ χ‖_∞` independent of `h` and
`m`. They are a concrete instance of the bounded-overlap covers by `h`-balls of
`TauCeti.Analysis.Sobolev.Semiclassical.Localization`, and this file records what the general
localization estimates give for them. With `B` a bound for the derivatives of `χ` through order
`k`, and uniformly in `h`:

* **Upper bound.** `∑ₘ ‖χₘ f‖²_{k,h} ≤ (k + 1)⁴ 4ᵏ B² 3ⁿ ‖f‖²_{k,h}` over every finite set of
  boxes (`TauCeti.sum_sq_semiclassicalSobolevNorm_latticeBump_smul_le`), so the localizations of
  `f` to all the boxes are square-summable
  (`TauCeti.summable_sq_semiclassicalSobolevNorm_latticeBump_smul`,
  `TauCeti.tsum_sq_semiclassicalSobolevNorm_latticeBump_smul_le`).
* **Lower bound.** `‖f‖²_{k,h} ≤ (k + 1)⁴ 4ᵏ 3ⁿ ∑ₘ ‖χₘ f‖²_{k,h}` over every finite set of boxes
  containing those that meet the support of `f`
  (`TauCeti.sq_semiclassicalSobolevNorm_le_sum_sq_latticeBump_smul`), in particular over all
  boxes when `f` has compact support
  (`TauCeti.sq_semiclassicalSobolevNorm_le_tsum_sq_latticeBump_smul`). No derivative bound for
  `χ` enters, since the partition of unity is `∑ₘ 1 · χₘ`.

So the squared semiclassical norm is the `ℓ²` sum of the squared norms of the localizations to the
boxes of the lattice at scale `h`, up to constants independent of `h`. The uniformly local norm
(`TauCeti.uniformlyLocalSemiclassicalSobolevNorm`) keeps only the largest of these localizations;
the boxes also discharge the cover hypotheses of its comparison with the global norm,
`TauCeti.sq_semiclassicalSobolevNorm_le_mul_card_mul_sq_uniformlyLocalSemiclassicalSobolevNorm`.

**Tubes.** For a subspace `V` of normal directions, the mixed semiclassical norm `‖f‖_{j,h,V}`
(`Submodule.mixedSemiclassicalSobolevNorm`) weights only the normal derivatives by `h`. Its boxes
have size comparable to `h` in the normal directions and to one along the tube: the normal
dilation `N_t = Submodule.normalDilation V t` replaces the isotropic scaling, and the box cutoffs
are

`χₘ(y) = χ (b.repr (N_{h⁻¹} y) - m)`,

supported in the images under `N_h` of the boxes of side `2` of the lattice `b(ℤⁿ)`. When `b` is
adapted to the splitting `E = V ⊕ Vᗮ`, these are boxes of side `2h` in the normal directions and
`2` along the tube.

After the change of variables `y ↦ N_h y`, these are the box cutoffs at scale one of `f ∘ N_h`,
and at scale one the mixed and isotropic norms are equivalent
(`Submodule.mixedSemiclassicalSobolevNorm_localization_le_mul`,
`Submodule.semiclassicalSobolevNorm_localization_le_mul`). So the same two bounds hold for the
mixed norms, with constants `(j + 1)⁶ 16ʲ B² 3ⁿ` and `(j + 1)⁶ 16ʲ 3ⁿ` independent of `h`
(`Submodule.sum_sq_mixedSemiclassicalSobolevNorm_latticeBump_smul_le`,
`Submodule.sq_mixedSemiclassicalSobolevNorm_le_sum_sq_latticeBump_smul`).

In Taubes's large-parameter analysis of the Seiberg–Witten equations near a pseudoholomorphic
curve, at the scale `h = (2r)^(-1/2)`, these are the bounded-overlap covers by `h`-boxes in a tube
from which the coarse recovery norms are patched.

## References

* T. Kato, *The Cauchy problem for quasi-linear symmetric hyperbolic systems*, Arch. Rational
  Mech. Anal. 58 (1975), 181–205 (uniformly local Sobolev spaces).
* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped Finset

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {k : ℕ} {h : ℝ} {f : E → F}

/-! ### The box cutoffs as rescaled translates of one cutoff -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Read in the coordinates of `b` at scale `h`, the translate of `y` by `-h • b.repr.symm z`
is the translate of the coordinates of `y` by `-z`. This identifies the box cutoff
`χ (b.repr (h⁻¹ • y) - m)` with the translate of the rescaled cutoff `χ ∘ b.repr` centred at
`h • b.repr.symm m`. -/
private theorem repr_inv_smul_sub_smul (hh : h ≠ 0) (z : EuclideanSpace ℝ (Fin n)) (y : E) :
    b.repr (h⁻¹ • (y - h • b.repr.symm z)) = b.repr (h⁻¹ • y) - z := by
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hh, one_smul, map_sub,
    LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cutoff `χ ∘ b.repr` is smooth. -/
private theorem contDiff_latticeBump_repr : ContDiff ℝ k fun z ↦ latticeBump n (b.repr z) :=
  contDiff_latticeBump.comp b.repr.contDiff

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cutoff `χ ∘ b.repr` has compact support. -/
private theorem hasCompactSupport_latticeBump_repr :
    HasCompactSupport fun z ↦ latticeBump n (b.repr z) :=
  hasCompactSupport_latticeBump.comp_homeomorph b.repr.toHomeomorph

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cutoff `χ ∘ b.repr` has the derivative bounds of `χ`. -/
private theorem norm_iteratedFDeriv_latticeBump_repr_le {B : ℝ}
    (hB : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i (latticeBump n) z‖ ≤ B) :
    ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i (fun z ↦ latticeBump n (b.repr z)) z‖ ≤ B :=
  fun i hi z ↦ (b.repr.norm_iteratedFDeriv_comp_right (latticeBump n) z i).trans_le (hB i hi _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open Classical in
/-- Every point lies in the closed supports of at most `3ⁿ` of the box cutoffs. -/
private theorem card_filter_inv_smul_sub_mem_tsupport_le (hh : h ≠ 0) (s : Finset (Fin n → ℤ))
    (y : E) :
    #{m ∈ s | h⁻¹ • (y - h • b.repr.symm (latticePoint m)) ∈
      tsupport fun z ↦ latticeBump n (b.repr z)} ≤ 3 ^ n := by
  have hts : tsupport (fun z ↦ latticeBump n (b.repr z)) = b.repr ⁻¹' tsupport (latticeBump n) :=
    tsupport_comp_eq_preimage (latticeBump n) b.repr.toHomeomorph
  have hmem (m : Fin n → ℤ) : h⁻¹ • (y - h • b.repr.symm (latticePoint m)) ∈
      tsupport (fun z ↦ latticeBump n (b.repr z)) ↔
        b.repr (h⁻¹ • y) - latticePoint m ∈ tsupport (latticeBump n) := by
    rw [hts, mem_preimage, repr_inv_smul_sub_smul b hh]
  simp only [hmem]
  exact card_filter_sub_latticePoint_mem_tsupport_le s _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ F] in
/-- A function whose support is covered by finitely many box cutoffs has compact support. -/
private theorem hasCompactSupport_of_forall_latticeBump_eq_zero {s : Finset (Fin n → ℤ)}
    (hh : h ≠ 0)
    (hs : ∀ y ∈ Function.support f, ∀ m ∉ s,
      latticeBump n (b.repr (h⁻¹ • y) - latticePoint m) = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (s.isCompact_biUnion fun m _ ↦
    (isCompact_closedBall (latticePoint m) √n).image (f := fun z ↦ h • b.repr.symm z)
      (by fun_prop)) fun y hy ↦ ?_
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := s)
    (f := fun m ↦ latticeBump n (b.repr (h⁻¹ • y) - latticePoint m))
    (by rw [sum_latticeBump_sub_eq_one_of_forall_notMem (hs y hy)]; exact one_ne_zero)
  refine mem_biUnion hm ⟨b.repr (h⁻¹ • y), mem_closedBall_of_latticeBump_sub_ne_zero hne, ?_⟩
  simp [smul_smul, mul_inv_cancel₀ hh]

/-! ### The lattice localization of the semiclassical norms -/

/-- **The localizations to the boxes of a lattice are square-summable.** Let `b` be an
orthonormal basis of `E`, `B` a bound for the derivatives of `χ = latticeBump n` through order
`k`, and `s` a finite set of lattice points. For `h > 0` and `f` of class `Cᵏ` with
square-integrable derivatives through order `k`,

`∑_{m ∈ s} ‖χ (b.repr (h⁻¹ • ·) - m) f‖²_{k,h} ≤ (k + 1)⁴ 4ᵏ B² 3ⁿ ‖f‖²_{k,h}`.

The constant is independent of `h` and of `s`. -/
theorem sum_sq_semiclassicalSobolevNorm_latticeBump_smul_le (s : Finset (Fin n → ℤ)) {B : ℝ}
    (hB : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i (latticeBump n) z‖ ≤ B) (hf : ContDiff ℝ k f)
    (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) (hh : 0 < h) :
    ∑ m ∈ s, semiclassicalSobolevNorm k h
        (fun y ↦ latticeBump n (b.repr (h⁻¹ • y) - latticePoint m) • f y) ^ 2 ≤
      (k + 1) ^ 4 * 4 ^ k * B ^ 2 * 3 ^ n * semiclassicalSobolevNorm k h f ^ 2 := by
  have := sum_sq_semiclassicalSobolevNorm_localization_le s
    (fun m ↦ h • b.repr.symm (latticePoint m)) (card_filter_inv_smul_sub_mem_tsupport_le b hh.ne' s)
    (contDiff_latticeBump_repr b) (norm_iteratedFDeriv_latticeBump_repr_le b hB) hf hfm hh
  simpa only [repr_inv_smul_sub_smul b hh.ne', Nat.cast_pow, Nat.cast_ofNat] using this

/-- **The localizations to all the boxes of a lattice are square-summable**, for `h > 0` and `f`
of class `Cᵏ` with square-integrable derivatives through order `k`. -/
theorem summable_sq_semiclassicalSobolevNorm_latticeBump_smul (hf : ContDiff ℝ k f)
    (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) (hh : 0 < h) :
    Summable fun m : Fin n → ℤ ↦ semiclassicalSobolevNorm k h
      (fun y ↦ latticeBump n (b.repr (h⁻¹ • y) - latticePoint m) • f y) ^ 2 := by
  obtain ⟨B, -, hB⟩ := HasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff
    (hasCompactSupport_latticeBump (n := n)) (contDiff_latticeBump (k := k))
  exact summable_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦
    sum_sq_semiclassicalSobolevNorm_latticeBump_smul_le b s hB hf hfm hh

/-- **The `ℓ²` sum of the localizations to all the boxes of a lattice is bounded by the norm**:
`∑ₘ ‖χ (b.repr (h⁻¹ • ·) - m) f‖²_{k,h} ≤ (k + 1)⁴ 4ᵏ B² 3ⁿ ‖f‖²_{k,h}`, under the hypotheses of
`TauCeti.sum_sq_semiclassicalSobolevNorm_latticeBump_smul_le`. -/
theorem tsum_sq_semiclassicalSobolevNorm_latticeBump_smul_le {B : ℝ}
    (hB : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i (latticeBump n) z‖ ≤ B) (hf : ContDiff ℝ k f)
    (hfm : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2) (hh : 0 < h) :
    ∑' m : Fin n → ℤ, semiclassicalSobolevNorm k h
        (fun y ↦ latticeBump n (b.repr (h⁻¹ • y) - latticePoint m) • f y) ^ 2 ≤
      (k + 1) ^ 4 * 4 ^ k * B ^ 2 * 3 ^ n * semiclassicalSobolevNorm k h f ^ 2 :=
  Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦
    sum_sq_semiclassicalSobolevNorm_latticeBump_smul_le b s hB hf hfm hh

/-- **The localizations to the boxes of a lattice control the norm.** Let `b` be an orthonormal
basis of `E` and `s` a finite set of lattice points containing every box that meets the support
of `f`: `χ (b.repr (h⁻¹ • y) - m) = 0` whenever `f y ≠ 0` and `m ∉ s`. For `h > 0` and `f` of
class `Cᵏ`,

`‖f‖²_{k,h} ≤ (k + 1)⁴ 4ᵏ 3ⁿ ∑_{m ∈ s} ‖χ (b.repr (h⁻¹ • ·) - m) f‖²_{k,h}`.

The constant is independent of `h` and of `s`. -/
theorem sq_semiclassicalSobolevNorm_le_sum_sq_latticeBump_smul (s : Finset (Fin n → ℤ))
    (hf : ContDiff ℝ k f)
    (hs : ∀ y ∈ Function.support f, ∀ m ∉ s, latticeBump n (b.repr (h⁻¹ • y) - latticePoint m) = 0)
    (hh : 0 < h) :
    semiclassicalSobolevNorm k h f ^ 2 ≤ (k + 1) ^ 4 * 4 ^ k * 3 ^ n *
      ∑ m ∈ s, semiclassicalSobolevNorm k h
        (fun y ↦ latticeBump n (b.repr (h⁻¹ • y) - latticePoint m) • f y) ^ 2 := by
  have := sq_semiclassicalSobolevNorm_le_sum_sq_localization s
    (fun m ↦ h • b.repr.symm (latticePoint m)) (card_filter_inv_smul_sub_mem_tsupport_le b hh.ne' s)
    (contDiff_latticeBump_repr b) (hasCompactSupport_latticeBump_repr b) (ψ := fun _ ↦ 1)
    contDiff_const (fun i _ z ↦ (norm_iteratedFDeriv_const_le i (1 : ℝ) z).trans_eq norm_one) hf
    (fun y hy ↦ by
      simp only [one_mul, repr_inv_smul_sub_smul b hh.ne']
      exact sum_latticeBump_sub_eq_one_of_forall_notMem (hs y hy)) hh
  simpa only [repr_inv_smul_sub_smul b hh.ne', one_pow, mul_one, Nat.cast_pow,
    Nat.cast_ofNat] using this

/-- **The localizations to all the boxes of a lattice control the norm of a compactly supported
function**: for `h > 0` and `f` of class `Cᵏ` with compact support,
`‖f‖²_{k,h} ≤ (k + 1)⁴ 4ᵏ 3ⁿ ∑ₘ ‖χ (b.repr (h⁻¹ • ·) - m) f‖²_{k,h}`. -/
theorem sq_semiclassicalSobolevNorm_le_tsum_sq_latticeBump_smul (hf : ContDiff ℝ k f)
    (hfc : HasCompactSupport f) (hh : 0 < h) :
    semiclassicalSobolevNorm k h f ^ 2 ≤ (k + 1) ^ 4 * 4 ^ k * 3 ^ n *
      ∑' m : Fin n → ℤ, semiclassicalSobolevNorm k h
        (fun y ↦ latticeBump n (b.repr (h⁻¹ • y) - latticePoint m) • f y) ^ 2 := by
  obtain ⟨s, hs⟩ := exists_finset_forall_latticeBump_sub_eq_zero
    (hfc.image (f := fun y ↦ b.repr (h⁻¹ • y)) (by fun_prop)).isBounded
  refine (sq_semiclassicalSobolevNorm_le_sum_sq_latticeBump_smul b s hf
    (fun y hy m hm ↦ hs _ (mem_image_of_mem _ (subset_tsupport f hy)) m hm) hh).trans ?_
  gcongr
  exact (summable_sq_semiclassicalSobolevNorm_latticeBump_smul b hf
    (fun i hi ↦ hf.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hi) hfc)
    hh).sum_le_tsum s fun _ _ ↦ sq_nonneg _

end TauCeti

/-! ### The lattice localization of the mixed norms in a tube -/

namespace Submodule

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : Submodule ℝ E) [V.HasOrthogonalProjection] {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
  {j : ℕ} {h : ℝ} {f : E → F}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The box cutoff of a tube, `χ (b.repr (N_{h⁻¹} y) - m)`, is the localization of the cutoff
`χ ∘ b.repr` about `N_h (b.repr.symm m)` along `V`. -/
private theorem latticeBump_repr_normalDilation_sub (hh : h ≠ 0) (m : Fin n → ℤ) (y : E) :
    latticeBump n (b.repr (V.normalDilation h⁻¹
        (y - V.normalDilation h (b.repr.symm (latticePoint m))))) =
      latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) := by
  rw [map_sub, V.normalDilation_inv_normalDilation hh, map_sub,
    LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Read in the rescaled normal coordinate, the localization of `χ ∘ b.repr` about
`N_h (b.repr.symm m)` is the box cutoff at scale one. -/
private theorem latticeBump_repr_one_smul_sub (hh : h ≠ 0) (m : Fin n → ℤ) (y : E) :
    latticeBump n (b.repr ((1 : ℝ)⁻¹ •
        (y - V.normalDilation h⁻¹ (V.normalDilation h (b.repr.symm (latticePoint m)))))) =
      latticeBump n (b.repr ((1 : ℝ)⁻¹ • y) - latticePoint m) := by
  rw [V.normalDilation_inv_normalDilation hh, inv_one, one_smul, one_smul, map_sub,
    LinearIsometryEquiv.apply_symm_apply]

/-- The constant `16ʲ` of the tube bounds splits as `4ʲ` from the isotropic bounds and `(2ʲ)²`
from the comparison of mixed and isotropic norms. -/
private theorem sixteen_pow_eq_four_pow_mul_sq_two_pow (j : ℕ) :
    (16 : ℝ) ^ j = 4 ^ j * (2 ^ j) ^ 2 := by
  rw [← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]
  norm_num

/-- The localization of `f` to the box `m` of a tube, read in the rescaled normal coordinate, is
bounded by `j + 1` times the localization of `f ∘ N_h` to the box `m` at scale one. -/
private theorem mixedSemiclassicalSobolevNorm_latticeBump_smul_le (hf : ContDiff ℝ j f)
    (hh : 0 < h) (m : Fin n → ℤ) :
    V.mixedSemiclassicalSobolevNorm j h
        (fun y ↦ latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) • f y) ≤
      (j + 1) * semiclassicalSobolevNorm j 1 fun y ↦
        latticeBump n (b.repr ((1 : ℝ)⁻¹ • y) - latticePoint m) • (f ∘ V.normalDilation h) y := by
  have := V.mixedSemiclassicalSobolevNorm_localization_le_mul
    (contDiff_latticeBump_repr b) (hasCompactSupport_latticeBump_repr b) hf hh
    (V.normalDilation h (b.repr.symm (latticePoint m)))
  simpa only [Function.comp_apply, latticeBump_repr_normalDilation_sub V b hh.ne',
    latticeBump_repr_one_smul_sub V b hh.ne'] using this

/-- The localization of `f ∘ N_h` to the box `m` at scale one is bounded by `2ʲ` times the
localization of `f` to the box `m` of the tube. -/
private theorem semiclassicalSobolevNorm_latticeBump_smul_le (hf : ContDiff ℝ j f) (hh : 0 < h)
    (m : Fin n → ℤ) :
    semiclassicalSobolevNorm j 1 (fun y ↦
        latticeBump n (b.repr ((1 : ℝ)⁻¹ • y) - latticePoint m) • (f ∘ V.normalDilation h) y) ≤
      2 ^ j * V.mixedSemiclassicalSobolevNorm j h
        (fun y ↦ latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) • f y) := by
  have := V.semiclassicalSobolevNorm_localization_le_mul
    (contDiff_latticeBump_repr b) (hasCompactSupport_latticeBump_repr b) hf hh
    (V.normalDilation h (b.repr.symm (latticePoint m)))
  simpa only [Function.comp_apply, latticeBump_repr_normalDilation_sub V b hh.ne',
    latticeBump_repr_one_smul_sub V b hh.ne'] using this

/-- **The localizations to the boxes of a tube are square-summable.** Let `V` be the normal
subspace of a tube, `b` an orthonormal basis of `E`, `B` a bound for the derivatives of
`χ = latticeBump n` through order `j`, and `s` a finite set of lattice points. For `h > 0` and `f`
of class `Cʲ` with square-integrable mixed derivatives through total order `j`,

`∑_{m ∈ s} ‖χ (b.repr (N_{h⁻¹} ·) - m) f‖²_{j,h,V} ≤ (j + 1)⁶ 16ʲ B² 3ⁿ ‖f‖²_{j,h,V}`,

where `N_t = normalDilation V t`. The boxes are the images under `N_h` of the boxes of side `2` of
the lattice `b(ℤⁿ)`; when `b` is adapted to `E = V ⊕ Vᗮ`, they have side `2h` in the normal
directions and `2` along the tube. The constant is independent of `h` and of `s`. -/
theorem sum_sq_mixedSemiclassicalSobolevNorm_latticeBump_smul_le (s : Finset (Fin n → ℤ)) {B : ℝ}
    (hB : ∀ i ≤ j, ∀ z, ‖iteratedFDeriv ℝ i (latticeBump n) z‖ ≤ B) (hf : ContDiff ℝ j f)
    (hfm : ∀ i ≤ j, ∀ a ≤ i, MemLp (V.mixedIteratedFDeriv i a f) 2) (hh : 0 < h) :
    ∑ m ∈ s, V.mixedSemiclassicalSobolevNorm j h
        (fun y ↦ latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) • f y) ^ 2 ≤
      (j + 1) ^ 6 * 16 ^ j * B ^ 2 * 3 ^ n * V.mixedSemiclassicalSobolevNorm j h f ^ 2 := by
  -- The dilated field `f ∘ N_h` at scale one.
  obtain ⟨hgm, hg⟩ := V.memLp_iteratedFDeriv_comp_normalDilation_and_semiclassicalSobolevNorm_le
    hf hfm hh
  have hiso := sum_sq_semiclassicalSobolevNorm_latticeBump_smul_le b s hB
    (hf.comp (V.normalDilation h).contDiff) hgm one_pos
  calc ∑ m ∈ s, V.mixedSemiclassicalSobolevNorm j h
          (fun y ↦ latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) • f y) ^ 2
      ≤ ∑ m ∈ s, ((j + 1) * semiclassicalSobolevNorm j 1 fun y ↦
          latticeBump n (b.repr ((1 : ℝ)⁻¹ • y) - latticePoint m) •
            (f ∘ V.normalDilation h) y) ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀
          (V.mixedSemiclassicalSobolevNorm_nonneg j hh.le _)
          (V.mixedSemiclassicalSobolevNorm_latticeBump_smul_le b hf hh m) 2
    _ = (j + 1) ^ 2 * ∑ m ∈ s, semiclassicalSobolevNorm j 1 (fun y ↦
          latticeBump n (b.repr ((1 : ℝ)⁻¹ • y) - latticePoint m) •
            (f ∘ V.normalDilation h) y) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ mul_pow _ _ 2
    _ ≤ (j + 1) ^ 2 * ((j + 1) ^ 4 * 4 ^ j * B ^ 2 * 3 ^ n *
          semiclassicalSobolevNorm j 1 (f ∘ V.normalDilation h) ^ 2) := by gcongr
    _ ≤ (j + 1) ^ 2 * ((j + 1) ^ 4 * 4 ^ j * B ^ 2 * 3 ^ n *
          (2 ^ j * V.mixedSemiclassicalSobolevNorm j h f) ^ 2) := by
        gcongr
        exact semiclassicalSobolevNorm_nonneg j zero_le_one _
    _ = _ := by
        rw [sixteen_pow_eq_four_pow_mul_sq_two_pow]
        ring

/-- **The localizations to the boxes of a tube control the norm.** Let `V` be the normal subspace
of a tube, `b` an orthonormal basis of `E` and `s` a finite set of lattice points containing every
box that meets the support of `f`: `χ (b.repr (N_{h⁻¹} y) - m) = 0` whenever `f y ≠ 0` and
`m ∉ s`, where `N_t = normalDilation V t`. For `h > 0` and `f` of class `Cʲ`,

`‖f‖²_{j,h,V} ≤ (j + 1)⁶ 16ʲ 3ⁿ ∑_{m ∈ s} ‖χ (b.repr (N_{h⁻¹} ·) - m) f‖²_{j,h,V}`.

The constant is independent of `h` and of `s`. -/
theorem sq_mixedSemiclassicalSobolevNorm_le_sum_sq_latticeBump_smul (s : Finset (Fin n → ℤ))
    (hf : ContDiff ℝ j f)
    (hs : ∀ y ∈ Function.support f, ∀ m ∉ s,
      latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) = 0)
    (hh : 0 < h) :
    V.mixedSemiclassicalSobolevNorm j h f ^ 2 ≤ (j + 1) ^ 6 * 16 ^ j * 3 ^ n *
      ∑ m ∈ s, V.mixedSemiclassicalSobolevNorm j h
        (fun y ↦ latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) • f y) ^ 2 := by
  -- The dilated field `f ∘ N_h` is covered by the boxes `s` at scale one.
  have hg : ContDiff ℝ j (f ∘ V.normalDilation h) := hf.comp (V.normalDilation h).contDiff
  have hgs : ∀ y ∈ Function.support (f ∘ V.normalDilation h), ∀ m ∉ s,
      latticeBump n (b.repr ((1 : ℝ)⁻¹ • y) - latticePoint m) = 0 := fun y hy m hm ↦ by
    simpa only [inv_one, one_smul, V.normalDilation_inv_normalDilation hh.ne'] using hs _ hy m hm
  have hgc := hasCompactSupport_of_forall_latticeBump_eq_zero b one_ne_zero hgs
  have hgm : ∀ i ≤ j, MemLp (iteratedFDeriv ℝ i (f ∘ V.normalDilation h)) 2 := fun i hi ↦
    hg.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hi) hgc
  have hiso := sq_semiclassicalSobolevNorm_le_sum_sq_latticeBump_smul b s hg hgs one_pos
  calc V.mixedSemiclassicalSobolevNorm j h f ^ 2
      ≤ ((j + 1) * semiclassicalSobolevNorm j 1 (f ∘ V.normalDilation h)) ^ 2 :=
        pow_le_pow_left₀ (V.mixedSemiclassicalSobolevNorm_nonneg j hh.le _)
          (V.memLp_mixedIteratedFDeriv_and_mixedSemiclassicalSobolevNorm_le_of_comp_normalDilation
            hh hgm).2 2
    _ = (j + 1) ^ 2 * semiclassicalSobolevNorm j 1 (f ∘ V.normalDilation h) ^ 2 := mul_pow _ _ 2
    _ ≤ (j + 1) ^ 2 * ((j + 1) ^ 4 * 4 ^ j * 3 ^ n * ∑ m ∈ s,
          semiclassicalSobolevNorm j 1 (fun y ↦
            latticeBump n (b.repr ((1 : ℝ)⁻¹ • y) - latticePoint m) •
              (f ∘ V.normalDilation h) y) ^ 2) := by gcongr
    _ ≤ (j + 1) ^ 2 * ((j + 1) ^ 4 * 4 ^ j * 3 ^ n * ∑ m ∈ s,
          (2 ^ j * V.mixedSemiclassicalSobolevNorm j h (fun y ↦
            latticeBump n (b.repr (V.normalDilation h⁻¹ y) - latticePoint m) • f y)) ^ 2) := by
        gcongr with m
        · exact semiclassicalSobolevNorm_nonneg j zero_le_one _
        · exact V.semiclassicalSobolevNorm_latticeBump_smul_le b hf hh m
    _ = _ := by
        simp only [mul_pow, ← Finset.mul_sum]
        rw [sixteen_pow_eq_four_pow_mul_sq_two_pow]
        ring

end Submodule
