/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import TauCeti.Analysis.Normed.Lp.Reindex
import Mathlib.Algebra.FiniteSupport.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Geometry.Convex.ConvexSpace.Topology

/-!
# Finitely supported functions and standard simplices in `ℓᵖ`

Embedding finitely supported functions `α →₀ E` and finitely supported probability distributions
`Convexity.StdSimplex ℝ α` into the sequence spaces `ℓᵖ(α, E)` brings Banach-space tools—norm
closures, continuous duals, and Hahn–Banach separation—to bear on algebraic and combinatorial
objects while keeping every norm and series sum equal to a finite sum over the support. In
particular, finitely supported probabilities land on the unit sphere of `ℓ¹(α, ℝ)` as the convex
hull of the unit coordinate vectors `lp.single 1 x 1`, which is the setting for Reiter's `ℓ¹`
criterion for amenability.

Every finitely supported function `f : α → E` lies in `ℓᵖ(α, E)` for every exponent `p : ℝ≥0∞`:
it lies in `ℓ⁰` by finiteness of its support and therefore in `ℓᵖ` by monotonicity of `Memℓp`.
Bundling this gives the additive inclusion `Finsupp.toLp p` of `α →₀ E` into
`lp (fun _ : α ↦ E) p`, sending `Finsupp.single a v` to `lp.single p a v` and turning the `ℓ¹`
norm and series sum into finite sums over the support.

Applied to the weight function of a finitely supported probability `s : Convexity.StdSimplex ℝ α`,
this embeds `StdSimplex ℝ α` into `lp (fun _ : α ↦ ℝ) p` (`Convexity.StdSimplex.toLp`). Point
masses `StdSimplex.single x` map to the unit coordinate vectors `lp.single p x 1`, every image in
`ℓ¹` has norm `1` and total sum `1`, and the range of `StdSimplex.toLp` is the convex hull of the
unit coordinate vectors (`Convexity.StdSimplex.range_toLp_eq_convexHull`), characterized among all
elements of `ℓᵖ` as the nonnegative finitely supported sequences of sum `1`
(`Convexity.StdSimplex.mem_range_toLp_iff`).

## Main definitions

* `Finsupp.toLp`: the additive inclusion of `α →₀ E` into `lp (fun _ : α ↦ E) p`.
* `lp.finiteSupport`: the submodule of finitely supported elements of `lp (fun _ : α ↦ E) p`, the
  range of `Finsupp.toLp` (`lp.coe_finiteSupport`), dense for `p ≠ ∞` (`lp.dense_finiteSupport`),
  and for `E = 𝕜` the span of the unit coordinate vectors (`lp.span_range_single_one`).
* `Convexity.StdSimplex.toLp`: inclusion of finitely supported probabilities `StdSimplex ℝ α` into
  `lp (fun _ : α ↦ ℝ) p`.

## Main results

* `Finsupp.mem_range_toLp_iff`: an element of `ℓᵖ(α, E)` lies in the range of `Finsupp.toLp` iff it
  has finite support.
* `Finsupp.norm_toLp_one`, `Finsupp.tsum_toLp`: the `ℓ¹` norm and series sum of `Finsupp.toLp`
  reduce to `Finsupp.sum`.
* `lp.ext_continuousLinearMap_toLp`: for `p ≠ ∞`, continuous linear maps out of `ℓᵖ(α, E)` are
  determined by their values on the finitely supported functions.
* `Convexity.StdSimplex.norm_toLp_one`, `Convexity.StdSimplex.tsum_toLp`: a finitely supported
  probability has `ℓ¹` norm `1` and series sum `1`.
* `Convexity.StdSimplex.range_toLp_eq_convexHull`: the finitely supported probabilities in `ℓᵖ`
  form the convex hull of `{lp.single p x 1 | x : α}`.
* `Convexity.StdSimplex.mem_range_toLp_iff`: an element of `ℓᵖ(α, ℝ)` comes from `StdSimplex ℝ α`
  iff it is nonnegative, finitely supported, and sums to `1`.
-/

public section

open scoped ENNReal

/-- Any finitely supported function into a normed group lies in `ℓᵖ` for every exponent `p`. -/
theorem Function.HasFiniteSupport.memℓp {α E : Type*} [NormedAddCommGroup E] {f : α → E}
    (hf : f.HasFiniteSupport) (p : ℝ≥0∞) : Memℓp f p :=
  (memℓp_zero hf).of_exponent_ge zero_le

namespace Finsupp

variable {α β E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- Every `f : α →₀ E` lies in `ℓᵖ(α, E)` for every exponent `p`. -/
theorem memℓp (f : α →₀ E) (p : ℝ≥0∞) : Memℓp f p :=
  f.hasFiniteSupport.memℓp p

/-- Inclusion of `α →₀ E` into `lp (fun _ : α ↦ E) p` as an additive monoid homomorphism. -/
def toLp (p : ℝ≥0∞) : (α →₀ E) →+ lp (fun _ : α ↦ E) p where
  toFun f := ⟨⇑f, f.memℓp p⟩
  map_zero' := lp.ext rfl
  map_add' _ _ := lp.ext rfl

variable (p)

@[simp]
theorem coeFn_toLp (f : α →₀ E) : ⇑(toLp p f) = ⇑f := by
  rfl

theorem toLp_apply (f : α →₀ E) (a : α) : toLp p f a = f a := by
  rfl

theorem toLp_injective : Function.Injective (toLp (α := α) (E := E) p) :=
  fun _ _ h ↦ ext fun a ↦ by simpa using congrArg (fun u : lp (fun _ : α ↦ E) p ↦ u a) h

variable {p}

@[simp]
theorem toLp_inj {f g : α →₀ E} : toLp p f = toLp p g ↔ f = g :=
  (toLp_injective p).eq_iff

@[simp]
theorem toLp_eq_zero {f : α →₀ E} : toLp p f = 0 ↔ f = 0 :=
  map_eq_zero_iff _ (toLp_injective p)

@[simp]
theorem toLp_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (c : 𝕜) (f : α →₀ E) : toLp p (c • f) = c • toLp p f :=
  lp.ext rfl

theorem hasFiniteSupport_toLp (f : α →₀ E) : (⇑(toLp p f)).HasFiniteSupport := by
  simpa using f.hasFiniteSupport

@[simp]
theorem toLp_ofSupportFinite {u : lp (fun _ : α ↦ E) p} (hu : (⇑u).HasFiniteSupport) :
    toLp p (Finsupp.ofSupportFinite ⇑u hu) = u :=
  lp.ext <| (coeFn_toLp p _).trans ofSupportFinite_coe

/-- An element of `lp (fun _ : α ↦ E) p` lies in the range of `Finsupp.toLp` if and only if it has
finite support. -/
theorem mem_range_toLp_iff {u : lp (fun _ : α ↦ E) p} :
    u ∈ Set.range (toLp (α := α) p) ↔ (⇑u).HasFiniteSupport :=
  ⟨by rintro ⟨f, rfl⟩; exact f.hasFiniteSupport_toLp,
    fun hu ↦ ⟨Finsupp.ofSupportFinite ⇑u hu, toLp_ofSupportFinite hu⟩⟩

@[simp]
theorem toLp_single [DecidableEq α] (a : α) (v : E) :
    toLp p (Finsupp.single a v) = lp.single p a v := by
  ext b
  simp [lp.single_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- Every `toLp p f` decomposes as a finite sum over `f.support` of coordinate vectors. -/
theorem toLp_eq_sum_single [DecidableEq α] (f : α →₀ E) :
    toLp p f = ∑ a ∈ f.support, lp.single p a (f a) := by
  conv_lhs => rw [← f.sum_single]
  simp [Finsupp.sum]

/-- The series sum of `toLp p f` equals the finite sum `f.sum`. -/
theorem tsum_toLp (f : α →₀ E) :
    ∑' a, toLp p f a = f.sum fun _ v ↦ v := by
  rw [Finsupp.sum]
  simp_rw [toLp_apply]
  exact tsum_eq_sum fun _ ha ↦ notMem_support_iff.mp ha

/-- The `ℓ¹` norm of `toLp 1 f` is the finite sum of the norms of its values. -/
theorem norm_toLp_one (f : α →₀ E) :
    ‖toLp 1 f‖ = f.sum fun _ v ↦ ‖v‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp), Finsupp.sum]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, coeFn_toLp]
  exact tsum_eq_sum fun _ ha ↦ by simp [notMem_support_iff.mp ha]

/-- Reindexing `f : α →₀ E` along `e : α ≃ β` via `equivMapDomain` corresponds to
`AddEquiv.lpCongrLeft`. -/
@[simp]
theorem toLp_equivMapDomain (e : α ≃ β) (f : α →₀ E) :
    toLp p (f.equivMapDomain e) = AddEquiv.lpCongrLeft p E e (toLp p f) := by
  ext b
  simp

/-- Pushing `f : α →₀ E` forward along `e : α ≃ β` via `mapDomain` corresponds to
`AddEquiv.lpCongrLeft`. -/
theorem toLp_mapDomain_equiv (e : α ≃ β) (f : α →₀ E) :
    toLp p (f.mapDomain e) = AddEquiv.lpCongrLeft p E e (toLp p f) := by
  rw [← equivMapDomain_eq_mapDomain, toLp_equivMapDomain]

end Finsupp

/-- Two continuous linear maps out of `ℓᵖ(α, E)`, `p ≠ ∞`, that agree on the finitely supported
functions are equal, since these are dense. -/
theorem lp.ext_continuousLinearMap_toLp {α E 𝕜 F : Type*} [NormedAddCommGroup E] [NormedRing 𝕜]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
    [T2Space F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    ⦃A B : lp (fun _ : α ↦ E) p →L[𝕜] F⦄
    (h : ∀ f : α →₀ E, A (Finsupp.toLp p f) = B (Finsupp.toLp p f)) : A = B := by
  classical
  refine lp.ext_continuousLinearMap hp fun a ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simpa using h (Finsupp.single a v)

namespace lp

variable (𝕜 α E : Type*) [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  (p : ℝ≥0∞)

/-- The submodule of finitely supported elements of `ℓᵖ(α, E)`, which is the range of
`Finsupp.toLp` (`lp.coe_finiteSupport`). -/
def finiteSupport : Submodule 𝕜 (lp (fun _ : α ↦ E) p) where
  carrier := {u | (⇑u).HasFiniteSupport}
  add_mem' {u v} hu hv := by simpa using Function.HasFiniteSupport.add hu hv
  zero_mem' := by simp [Function.HasFiniteSupport]
  smul_mem' c u hu := hu.subset (Function.support_const_smul_subset c _)

variable {𝕜 α E p}

@[simp]
theorem mem_finiteSupport {u : lp (fun _ : α ↦ E) p} :
    u ∈ finiteSupport 𝕜 α E p ↔ (⇑u).HasFiniteSupport :=
  Iff.rfl

/-- The finitely supported elements of `ℓᵖ(α, E)` are the range of `Finsupp.toLp`. -/
theorem coe_finiteSupport :
    (finiteSupport 𝕜 α E p : Set (lp (fun _ : α ↦ E) p)) = Set.range (Finsupp.toLp p) :=
  Set.ext fun _ ↦ Finsupp.mem_range_toLp_iff.symm

/-- The coordinate vector `lp.single p a v` is finitely supported. -/
theorem single_mem_finiteSupport [DecidableEq α] (a : α) (v : E) :
    lp.single p a v ∈ finiteSupport 𝕜 α E p :=
  mem_finiteSupport.mpr <| Finsupp.toLp_single (p := p) a v ▸ Finsupp.hasFiniteSupport_toLp _

/-- For `1 ≤ p < ∞`, the finitely supported elements are dense in `ℓᵖ(α, E)`. -/
theorem dense_finiteSupport [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense (finiteSupport 𝕜 α E p : Set (lp (fun _ : α ↦ E) p)) :=
  lp.dense_setOf_finite_support hp

/-- The finitely supported elements of `ℓᵖ(α, 𝕜)` are the span of the unit coordinate vectors
`lp.single p a 1`. -/
theorem span_range_single_one [DecidableEq α] :
    Submodule.span 𝕜 (Set.range fun a : α ↦ lp.single p a (1 : 𝕜)) = finiteSupport 𝕜 α 𝕜 p := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun u hu ↦ ?_
  · rintro _ ⟨a, rfl⟩
    rw [coe_finiteSupport]
    exact ⟨Finsupp.single a 1, Finsupp.toLp_single a 1⟩
  · rw [← SetLike.mem_coe, coe_finiteSupport] at hu
    obtain ⟨f, rfl⟩ := hu
    rw [Finsupp.toLp_eq_sum_single]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    rw [← mul_one (f a), ← smul_eq_mul, lp.single_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

end lp

namespace Convexity.StdSimplex

variable {α β : Type*} {p : ℝ≥0∞}

/-- View a finitely supported probability `s : StdSimplex ℝ α` as an element of
`lp (fun _ : α ↦ ℝ) p`. -/
def toLp (s : StdSimplex ℝ α) (p : ℝ≥0∞) : lp (fun _ : α ↦ ℝ) p :=
  Finsupp.toLp p s.weights

theorem toLp_def (s : StdSimplex ℝ α) (p : ℝ≥0∞) : s.toLp p = Finsupp.toLp p s.weights := by
  rfl

@[simp]
theorem coeFn_toLp (s : StdSimplex ℝ α) (p : ℝ≥0∞) : ⇑(s.toLp p) = ⇑s.weights := by
  rfl

theorem toLp_apply (s : StdSimplex ℝ α) (p : ℝ≥0∞) (a : α) : s.toLp p a = s.weights a := by
  rfl

theorem toLp_injective (p : ℝ≥0∞) : Function.Injective (fun s : StdSimplex ℝ α ↦ s.toLp p) :=
  fun _ _ h ↦ ext (Finsupp.toLp_injective p h)

@[simp]
theorem toLp_inj {s t : StdSimplex ℝ α} : s.toLp p = t.toLp p ↔ s = t :=
  (toLp_injective p).eq_iff

theorem coeFn_toLp_nonneg (s : StdSimplex ℝ α) (p : ℝ≥0∞) : 0 ≤ ⇑(s.toLp p) := by
  intro a
  simp

theorem hasFiniteSupport_toLp (s : StdSimplex ℝ α) (p : ℝ≥0∞) :
    (⇑(s.toLp p)).HasFiniteSupport := by
  simpa using s.weights.hasFiniteSupport

/-- The point mass `StdSimplex.single x` embeds as the unit coordinate vector `lp.single p x 1`. -/
@[simp]
theorem toLp_single [DecidableEq α] (x : α) (p : ℝ≥0∞) :
    (single x : StdSimplex ℝ α).toLp p = lp.single p x 1 := by
  simp [toLp]

/-- Every finitely supported probability in `ℓᵖ` is a weighted sum of unit coordinate vectors over
its support. -/
theorem toLp_eq_sum_single [DecidableEq α] (s : StdSimplex ℝ α) (p : ℝ≥0∞) :
    s.toLp p = ∑ x ∈ s.weights.support, s.weights x • lp.single p x 1 := by
  rw [toLp, Finsupp.toLp_eq_sum_single]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← lp.single_smul, smul_eq_mul, mul_one]

/-- Inclusion into `ℓᵖ` preserves binary convex combinations in `StdSimplex ℝ α`. -/
@[simp]
theorem toLp_convexCombPair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (s t : StdSimplex ℝ α) (p : ℝ≥0∞) :
    (convexCombPair a b ha hb hab s t).toLp p = a • s.toLp p + b • t.toLp p := by
  have hw := (isAffineMap_weights ℝ α).map_convexCombPair ha hb hab s t
  simp [toLp, hw]

/-- Inclusion into `ℓᵖ` preserves indexed convex combinations in `StdSimplex ℝ α`. -/
theorem toLp_iConvexComb {ι : Type*} (w : StdSimplex ℝ ι) (f : ι → StdSimplex ℝ α) (p : ℝ≥0∞) :
    (w.iConvexComb f).toLp p = w.weights.sum fun i r ↦ r • (f i).toLp p := by
  have hw := (isAffineMap_weights ℝ α).map_iConvexComb w f
  rw [toLp, hw, iConvexComb_eq_sum, map_finsuppSum]
  simp [toLp]

/-- The coordinates of a finitely supported probability sum to `1`. -/
theorem tsum_toLp (s : StdSimplex ℝ α) (p : ℝ≥0∞) : ∑' a, s.toLp p a = 1 := by
  simp

/-- Every finitely supported probability has `ℓ¹` norm equal to `1`. -/
@[simp]
theorem norm_toLp_one (s : StdSimplex ℝ α) : ‖s.toLp 1‖ = 1 := by
  rw [toLp, Finsupp.norm_toLp_one, Finsupp.sum]
  refine (Finset.sum_congr rfl fun a _ ↦ Real.norm_of_nonneg (s.nonneg a)).trans ?_
  exact s.total

/-- Pushing a finitely supported probability forward along `e : α ≃ β` corresponds to
`AddEquiv.lpCongrLeft`. -/
theorem toLp_map_equiv (e : α ≃ β) (s : StdSimplex ℝ α) (p : ℝ≥0∞) :
    (s.map e).toLp p = AddEquiv.lpCongrLeft p ℝ e (s.toLp p) := by
  simpa [toLp] using Finsupp.toLp_mapDomain_equiv e s.weights

/-- The image of `StdSimplex ℝ α` in `lp (fun _ : α ↦ ℝ) p` is convex. -/
theorem convex_range_toLp (p : ℝ≥0∞) : Convex ℝ (Set.range fun s : StdSimplex ℝ α ↦ s.toLp p) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ a b ha hb hab
  exact ⟨convexCombPair a b ha hb hab s t, toLp_convexCombPair ha hb hab s t p⟩

/-- In `lp (fun _ : α ↦ ℝ) p`, the finitely supported probabilities form the convex hull of the
unit coordinate vectors `lp.single p x 1`. -/
theorem range_toLp_eq_convexHull [DecidableEq α] (p : ℝ≥0∞) :
    (Set.range fun s : StdSimplex ℝ α ↦ s.toLp p) =
      convexHull ℝ (Set.range fun x : α ↦ lp.single p x (1 : ℝ)) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_range_toLp p))
  · rintro _ ⟨s, rfl⟩
    dsimp only
    rw [s.toLp_eq_sum_single p]
    exact (convex_convexHull ℝ _).sum_mem (fun x _ ↦ s.nonneg x) s.total
      fun x _ ↦ subset_convexHull ℝ _ ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨single x, toLp_single x p⟩

/-- An element of `lp (fun _ : α ↦ ℝ) p` comes from `StdSimplex ℝ α` if and only if it is
nonnegative, finitely supported, and sums to `1`. -/
theorem mem_range_toLp_iff {u : lp (fun _ : α ↦ ℝ) p} :
    u ∈ (Set.range fun s : StdSimplex ℝ α ↦ s.toLp p) ↔
      0 ≤ ⇑u ∧ (⇑u).HasFiniteSupport ∧ ∑' x, u x = 1 := by
  refine ⟨?_, fun ⟨h0, hfin, hsum⟩ ↦ ?_⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.coeFn_toLp_nonneg p, s.hasFiniteSupport_toLp p, s.tsum_toLp p⟩
  · refine ⟨{
      weights := Finsupp.ofSupportFinite ⇑u hfin
      nonneg := fun x ↦ (h0 x).trans_eq (congrFun Finsupp.ofSupportFinite_coe x).symm
      total := by
        rw [← Finsupp.tsum_toLp (p := p)]
        simpa using hsum },
      by simp [toLp]⟩

end Convexity.StdSimplex
