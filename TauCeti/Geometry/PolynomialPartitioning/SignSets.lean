/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Sign sets and zero sets of multivariate polynomials

For a multivariate polynomial `f` over an ordered commutative ring `R` we define the three sets
into which `f` cuts the space `σ → R`: the set `MvPolynomial.posSet f` where `f` is positive, the
set `MvPolynomial.negSet f` where it is negative and its zero set `MvPolynomial.zeroSet f`.

Polynomial partitioning cuts space along the zero set of a polynomial and controls how much of a
measure or of a finite set each open side carries. This file records the basic topology and
algebra of the three sets:

* `MvPolynomial.isOpen_posSet`, `MvPolynomial.isOpen_negSet`, `MvPolynomial.isClosed_zeroSet`:
  over a topological ring with the order topology the two sign sets are open and the zero set is
  closed;
* the three sets are pairwise disjoint and cover `σ → R`
  (`MvPolynomial.posSet_union_negSet_union_zeroSet`), so the complement of the zero set is the
  union of the two sign sets (`MvPolynomial.compl_zeroSet`);
* negation swaps the sign sets, a positive scalar preserves them and a negative one swaps them;
  the zero set of a product is the union of the zero sets;
* over an infinite domain the zero set is everything exactly for the zero polynomial
  (`MvPolynomial.zeroSet_eq_univ_iff`);
* `MvPolynomial.tendstoUniformlyOn_eval_of_tendsto_coeff`: polynomials in finitely many variables
  of bounded total degree that converge coefficientwise converge uniformly on compact sets. This
  is the compactness step in the proof of the polynomial ham sandwich theorem for arbitrary finite
  measures.

## References

* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. 181 (2015), §4.
* Haim Kaplan, Jiří Matoušek and Micha Sharir, *Simple proofs of classical theorems in discrete
  geometry via the Guth–Katz polynomial partitioning technique*, Discrete Comput. Geom. 48 (2012),
  §2.
-/

public section

open Filter Set Topology Uniformity

namespace MvPolynomial

variable {σ R : Type*}

section Defs

variable [CommSemiring R]

/-- The set of points where the polynomial `f` is positive. -/
def posSet [LT R] (f : MvPolynomial σ R) : Set (σ → R) :=
  {x | 0 < eval x f}

/-- The set of points where the polynomial `f` is negative. -/
def negSet [LT R] (f : MvPolynomial σ R) : Set (σ → R) :=
  {x | eval x f < 0}

/-- The zero set of the polynomial `f`, the set of points where it vanishes. -/
def zeroSet (f : MvPolynomial σ R) : Set (σ → R) :=
  {x | eval x f = 0}

@[simp]
theorem mem_posSet [LT R] {f : MvPolynomial σ R} {x : σ → R} : x ∈ posSet f ↔ 0 < eval x f :=
  Iff.rfl

@[simp]
theorem mem_negSet [LT R] {f : MvPolynomial σ R} {x : σ → R} : x ∈ negSet f ↔ eval x f < 0 :=
  Iff.rfl

@[simp]
theorem mem_zeroSet {f : MvPolynomial σ R} {x : σ → R} : x ∈ zeroSet f ↔ eval x f = 0 :=
  Iff.rfl

@[simp]
theorem posSet_zero [Preorder R] : posSet (0 : MvPolynomial σ R) = ∅ := by
  ext; simp

@[simp]
theorem negSet_zero [Preorder R] : negSet (0 : MvPolynomial σ R) = ∅ := by
  ext; simp

@[simp]
theorem zeroSet_zero : zeroSet (0 : MvPolynomial σ R) = univ := by
  ext; simp

@[simp]
theorem zeroSet_mul [NoZeroDivisors R] (f g : MvPolynomial σ R) :
    zeroSet (f * g) = zeroSet f ∪ zeroSet g := by
  ext; simp

@[simp]
theorem zeroSet_prod [Nontrivial R] [NoZeroDivisors R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) : zeroSet (∏ j ∈ s, f j) = ⋃ j ∈ s, zeroSet (f j) := by
  ext; simp [Finset.prod_eq_zero_iff]

end Defs

section Order

variable [CommSemiring R]

theorem disjoint_posSet_negSet [Preorder R] (f : MvPolynomial σ R) :
    Disjoint (posSet f) (negSet f) :=
  Set.disjoint_left.2 fun _ hpos hneg => lt_asymm hpos hneg

theorem disjoint_posSet_zeroSet [Preorder R] (f : MvPolynomial σ R) :
    Disjoint (posSet f) (zeroSet f) :=
  Set.disjoint_left.2 fun _ hpos hzero => hpos.ne' hzero

theorem disjoint_negSet_zeroSet [Preorder R] (f : MvPolynomial σ R) :
    Disjoint (negSet f) (zeroSet f) :=
  Set.disjoint_left.2 fun _ hneg hzero => hneg.ne hzero

theorem posSet_union_negSet_union_zeroSet [LinearOrder R] (f : MvPolynomial σ R) :
    posSet f ∪ negSet f ∪ zeroSet f = univ := by
  ext x
  simp only [mem_union, mem_posSet, mem_negSet, mem_zeroSet, mem_univ, iff_true]
  rcases lt_trichotomy (eval x f) 0 with h | h | h <;> simp [h]

/-- Off its zero set a polynomial is positive or negative. -/
theorem compl_zeroSet [LinearOrder R] (f : MvPolynomial σ R) :
    (zeroSet f)ᶜ = posSet f ∪ negSet f := by
  ext x
  simp only [mem_compl_iff, mem_zeroSet, mem_union, mem_posSet, mem_negSet]
  exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩

end Order

section Ring

variable [CommRing R]

@[simp]
theorem zeroSet_neg (f : MvPolynomial σ R) : zeroSet (-f) = zeroSet f := by
  ext; simp

variable [PartialOrder R] [IsOrderedRing R]

@[simp]
theorem posSet_neg (f : MvPolynomial σ R) : posSet (-f) = negSet f := by
  ext; simp

@[simp]
theorem negSet_neg (f : MvPolynomial σ R) : negSet (-f) = posSet f := by
  ext; simp

end Ring

section Smul

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {c : R}

theorem posSet_smul_of_pos (hc : 0 < c) (f : MvPolynomial σ R) : posSet (c • f) = posSet f := by
  ext; simp [smul_eval, mul_pos_iff_of_pos_left hc]

theorem negSet_smul_of_pos (hc : 0 < c) (f : MvPolynomial σ R) : negSet (c • f) = negSet f := by
  ext; simp [smul_eval, mul_neg_iff, hc, hc.not_gt]

theorem posSet_smul_of_neg (hc : c < 0) (f : MvPolynomial σ R) : posSet (c • f) = negSet f := by
  ext; simp [smul_eval, mul_pos_iff, hc, hc.not_gt]

theorem negSet_smul_of_neg (hc : c < 0) (f : MvPolynomial σ R) : negSet (c • f) = posSet f := by
  ext; simp [smul_eval, mul_neg_iff, hc, hc.not_gt]

theorem zeroSet_smul (hc : c ≠ 0) (f : MvPolynomial σ R) : zeroSet (c • f) = zeroSet f := by
  ext; simp [smul_eval, hc]

end Smul

/-- Over an infinite integral domain, the zero set of a polynomial is the whole space exactly when
the polynomial is zero. -/
theorem zeroSet_eq_univ_iff [CommRing R] [IsDomain R] [Infinite R] {f : MvPolynomial σ R} :
    zeroSet f = univ ↔ f = 0 := by
  refine ⟨fun h => funext fun x => ?_, fun h => h ▸ zeroSet_zero⟩
  simpa using h.ge (mem_univ x)

section Topology

variable [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]

theorem isOpen_posSet [LinearOrder R] [OrderClosedTopology R] (f : MvPolynomial σ R) :
    IsOpen (posSet f) :=
  isOpen_lt continuous_const (continuous_eval f)

theorem isOpen_negSet [LinearOrder R] [OrderClosedTopology R] (f : MvPolynomial σ R) :
    IsOpen (negSet f) :=
  isOpen_lt (continuous_eval f) continuous_const

theorem isClosed_zeroSet [T1Space R] (f : MvPolynomial σ R) : IsClosed (zeroSet f) := by
  have : zeroSet f = (fun x => eval x f) ⁻¹' {0} := by ext; simp
  exact this ▸ isClosed_singleton.preimage (continuous_eval f)

end Topology

section UniformConvergence

variable [CommSemiring R] [UniformSpace R] [IsTopologicalSemiring R]

/-- Polynomials in finitely many variables whose total degrees are eventually bounded by a fixed
`D`, and whose coefficients converge to those of `f`, converge to `f` uniformly on every compact
set. -/
theorem tendstoUniformlyOn_eval_of_tendsto_coeff [Finite σ] {ι : Type*} {l : Filter ι}
    {F : ι → MvPolynomial σ R} {f : MvPolynomial σ R} {D : ℕ}
    (hdeg : ∀ᶠ j in l, (F j).totalDegree ≤ D)
    (hcoeff : ∀ m, Tendsto (fun j => (F j).coeff m) l (𝓝 (f.coeff m)))
    {K : Set (σ → R)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j x => eval x (F j)) (fun x => eval x f) l K := by
  classical
  cases nonempty_fintype σ
  -- All the polynomials involved are supported in the finite set `S` of exponents, so they are
  -- the values of one continuous function `Φ` of the coefficient vector and the point.
  let S : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le D).toFinset ∪ f.support
  let Φ : ((σ →₀ ℕ) → R) → (σ → R) → R := fun c x => ∑ m ∈ S, c m * ∏ i, x i ^ m i
  have hΦ : Continuous (Function.uncurry Φ) := by
    simp only [Φ, Function.uncurry_def]
    fun_prop
  have hΦeval (p : MvPolynomial σ R) (hp : p.support ⊆ S) (x : σ → R) :
      Φ (fun m => p.coeff m) x = eval x p := by
    rw [eval_eq']
    exact (Finset.sum_subset hp fun m _ hm => by simp [notMem_support_iff.mp hm]).symm
  have hF : ∀ᶠ j in l, ∀ x, Φ (fun m => (F j).coeff m) x = eval x (F j) := by
    filter_upwards [hdeg] with j hj x
    refine hΦeval _ (fun m hm => Finset.mem_union_left _ ?_) x
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_apply]
    exact (le_totalDegree hm).trans hj
  have hc : Tendsto (fun j m => (F j).coeff m) l (𝓝 fun m => f.coeff m) :=
    tendsto_pi_nhds.2 hcoeff
  intro u hu
  obtain ⟨v, hv, hvu⟩ := hK.mem_uniformity_of_prod hΦ.continuousOn
    (mem_univ fun m => f.coeff m) (symm_le_uniformity hu)
  rw [nhdsWithin_univ] at hv
  filter_upwards [hc hv, hF] with j hj hFj x hx
  rw [← hFj x, ← hΦeval f Finset.subset_union_right x]
  exact hvu _ hj x hx

end UniformConvergence

end MvPolynomial
