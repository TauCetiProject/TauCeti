/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Sobolev.Wkp.Kernel
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.Topology.Connected.Basic

/-!
# Polynomial classes in `W^{k,p}(Ω)` and the quotient by them

For an open set `Ω ⊆ EuclideanSpace ℝ ι`, the **polynomial classes of degree at most `m`**
`TauCeti.Wkp.polynomialClasses k m` form the subspace of `W^{k,p}(Ω)` whose values agree almost
everywhere on `Ω` with a polynomial function in `TauCeti.polynomialsDegLE ι m`. They are the
functions that polynomial approximation estimates of Bramble–Hilbert type subtract. Every seminorm
`|·|_{j,p}` with `m < j ≤ k` vanishes on them
(`TauCeti.Wkp.seminorm_eq_zero_of_mem_polynomialClasses`) and is unchanged by subtracting them
(`TauCeti.Wkp.seminorm_sub_of_mem_polynomialClasses`). On a preconnected domain the polynomial
classes of degree at most `m` are precisely the kernel of the top weak derivative on
`W^{m+1,p}(Ω)` (`TauCeti.Wkp.ker_iteratedGradientL`), so they are also exactly where the top
seminorm `|·|_{m+1,p}` vanishes (`TauCeti.Wkp.seminorm_top_eq_zero_iff`). Preconnectedness is
needed there for every `m`: on an open set of finite measure that is not preconnected, a function
equal to `0` on one piece and `1` on the other has vanishing top seminorm without being a
polynomial class
(`TauCeti.Wkp.exists_seminorm_top_eq_zero_and_notMem_polynomialClasses_of_not_isPreconnected`).

On every open set the polynomial classes form a finite-dimensional, hence closed, subspace: they
are the Sobolev classes of the polynomials of degree at most `m` that represent one.

On a bounded domain every polynomial function lies in `W^{k,p}(Ω)`, which gives the continuous
linear map `TauCeti.Wkp.polynomialL hΩ k m : polynomialsDegLE ι m →L[ℝ] W^{k,p}(Ω)` sending a
polynomial to its Sobolev class. Its range is the subspace of polynomial classes. For nonempty
`Ω` the map is injective, so the subspace has dimension `(m + n).choose n` with
`n = Fintype.card ι`. Boundedness cannot be dropped for the
map: the constant `1` is not in `Lᵖ(ℝⁿ)` for `p < ∞`. Nonemptiness cannot be dropped for
injectivity, since `W^{k,p}(∅)` is the zero space. The map is continuous for the pointwise
topology on the finite-dimensional space of bounded-degree polynomial functions; its value and
highest weak derivative are the polynomial and its classical iterated gradient almost everywhere.
The subspace of polynomial classes itself needs neither boundedness nor connectedness.

The quotient `W^{m+1,p}(Ω) ⧸ polynomialClasses (m + 1) m` carries Mathlib's quotient norm
`‖[u]‖ = inf_q ‖u - q‖` and is complete. The polynomial classes are closed, as an instance
(`TauCeti.Wkp.isClosed_polynomialClasses`, with `TauCeti.Wkp.isClosed_polynomialClasses_succ` for
successor orders), so Mathlib's `Submodule.Quotient.normedAddCommGroup` makes the quotient a Banach
space automatically. The top seminorm `|·|_{m+1,p}` descends to the quotient as
`TauCeti.Wkp.quotientSeminorm m`, is bounded there by the quotient norm, and on a preconnected
domain it vanishes only at zero (`TauCeti.Wkp.quotientSeminorm_eq_zero_iff`). The Deny–Lions
lemma compares these two quantities on the quotient.

## Main declarations

* `TauCeti.Wkp.polynomialClasses`: the subspace of polynomial classes of degree at most `m`.
* `TauCeti.Wkp.mem_polynomialClasses_one_iff`: the scalar affine formula in one dimension.
* `TauCeti.Wkp.ker_iteratedGradientL`: on a preconnected domain, the kernel of the top weak
  derivative on `W^{m+1,p}(Ω)` is `polynomialClasses (m + 1) m`.
* `TauCeti.Wkp.seminorm_top_eq_zero_iff`: on a preconnected domain, the top seminorm
  `|u|_{m+1,p}` vanishes exactly when `u` is almost everywhere a polynomial of degree at most `m`.
* `TauCeti.Wkp.exists_seminorm_top_eq_zero_and_notMem_polynomialClasses_of_not_isPreconnected`:
  on an open set of finite measure that is not preconnected, the top seminorm vanishes on some
  function that is not almost everywhere a polynomial of degree at most `m`.
* `TauCeti.Wkp.finiteDimensional_polynomialClasses`, `TauCeti.Wkp.isClosed_polynomialClasses`:
  instances saying that, on every open set, the polynomial classes form a finite-dimensional
  closed subspace; `TauCeti.Wkp.finiteDimensional_polynomialClasses_succ` and
  `TauCeti.Wkp.isClosed_polynomialClasses_succ` restate them at successor orders for instance
  search.
* `TauCeti.Wkp.polynomialL`: the Sobolev class of a polynomial on a bounded domain.
* `TauCeti.Wkp.seminorm_polynomialL`, `TauCeti.Wkp.seminorm_sub_polynomialL`: seminorms of
  order exceeding the degree vanish on, and are unchanged by subtracting, Sobolev classes of
  polynomials.
* `TauCeti.Wkp.range_polynomialL`, `TauCeti.Wkp.polynomialL_injective`,
  `TauCeti.Wkp.finrank_polynomialClasses`.
* `TauCeti.Wkp.quotientIteratedGradientL`, `TauCeti.Wkp.quotientSeminorm`: the top weak derivative
  and the top seminorm on the quotient by polynomial classes.

## References

* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer (2008), §4.3 and §4.4.
* P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, North-Holland (1978), §3.1.
* J. Deny, J.-L. Lions, *Les espaces du type de Beppo Levi*, Ann. Inst. Fourier 5 (1954),
  305–370.
-/

public section

noncomputable section

namespace TauCeti.Wkp

open MeasureTheory TopologicalSpace
open scoped ENNReal

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The subspace of polynomial classes -/

/-- The **polynomial classes of degree at most `m`** in `W^{k,p}(Ω)`: the Sobolev functions whose
value agrees almost everywhere on `Ω` with a polynomial function of total degree at most `m`. -/
def polynomialClasses (k m : ℕ) : Submodule ℝ (Wkp mu Omega p k) where
  carrier := {u | ∃ q ∈ polynomialsDegLE ι m,
    (value k u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] q}
  add_mem' := by
    rintro u v ⟨q, hq, hu⟩ ⟨r, hr, hv⟩
    refine ⟨q + r, add_mem hq hr, ?_⟩
    rw [value_add]
    exact (Lp.coeFn_add _ _).trans (hu.add hv)
  zero_mem' := ⟨0, zero_mem _, by
    rw [← valueL_apply, map_zero]
    exact Lp.coeFn_zero _ _ _⟩
  smul_mem' := by
    rintro c u ⟨q, hq, hu⟩
    refine ⟨c • q, Submodule.smul_mem _ c hq, ?_⟩
    rw [value_smul]
    exact (Lp.coeFn_smul _ _).trans (hu.const_smul c)

/-- A Sobolev function is a polynomial class of degree at most `m` exactly when its value agrees
almost everywhere on `Ω` with a polynomial function of total degree at most `m`. -/
theorem mem_polynomialClasses_iff {k m : ℕ} {u : Wkp mu Omega p k} :
    u ∈ polynomialClasses k m ↔ ∃ q ∈ polynomialsDegLE ι m,
      (value k u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] q :=
  Iff.rfl

/-- In one dimension the polynomial classes of degree at most one are exactly the functions
whose values agree almost everywhere with an affine function of the single coordinate. -/
theorem mem_polynomialClasses_one_iff [Subsingleton ι] (i : ι) {k : ℕ} {u : Wkp mu Omega p k} :
    u ∈ polynomialClasses k 1 ↔ ∃ a b : ℝ,
      (value k u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => a * x i + b := by
  rw [mem_polynomialClasses_iff]
  constructor
  · rintro ⟨q, hq, hu⟩
    obtain ⟨g, rfl⟩ := mem_polynomialsDegLE_one_iff.mp hq
    let : Unique ι := uniqueOfSubsingleton i
    let e := PiLp.equivOfUnique 2 ℝ (fun _ : ι => ℝ)
    let F := g.comp e.symm.toLinearEquiv.toLinearMap.toAffineMap
    refine ⟨F 1 - F 0, F 0, hu.trans (Filter.Eventually.of_forall fun x => ?_)⟩
    calc
      g x = F (x i) := congrArg g (e.symm_apply_apply x).symm
      _ = (F 1 - F 0) * x i + F 0 := by rw [F.apply_eq_add_mul_sub (x i), add_comm, mul_comm]
  · rintro ⟨a, b, hu⟩
    refine ⟨_, ?_, hu⟩
    exact add_mem ((polynomialsDegLE ι 1).smul_mem a
      ((coordinate_mem_polynomialsDegLE_iff ι 1 i).2 le_rfl)) (const_mem_polynomialsDegLE ι 1 b)

/-- Increasing the degree bound enlarges the subspace of polynomial classes. -/
theorem polynomialClasses_mono (k : ℕ) :
    Monotone (polynomialClasses (mu := mu) (Omega := Omega) (p := p) k) :=
  fun _ _ h _ ⟨q, hq, hu⟩ ↦ ⟨q, polynomialsDegLE_mono ι h hq, hu⟩

/-- Order truncation maps polynomial classes to polynomial classes of the same degree. -/
theorem toOrderL_mem_polynomialClasses {m j k : ℕ} (h : j ≤ k) {u : Wkp mu Omega p k}
    (hu : u ∈ polynomialClasses k m) : toOrderL h u ∈ polynomialClasses j m := by
  obtain ⟨q, hq, hu⟩ := hu
  exact ⟨q, hq, by rwa [value_toOrderL]⟩

/-- Forgetting the top derivative maps polynomial classes to polynomial classes of the same
degree. -/
theorem lowerOrder_mem_polynomialClasses {m k : ℕ} {u : Wkp mu Omega p (k + 1)}
    (hu : u ∈ polynomialClasses (k + 1) m) : lowerOrder k u ∈ polynomialClasses k m := by
  obtain ⟨q, hq, hu⟩ := hu
  exact ⟨q, hq, by rwa [← value_succ]⟩

/-- A polynomial class of degree at most `m` in `W^{k+1,p}(Ω)`, with `m ≤ k`, has vanishing
`(k + 1)`-st weak derivative. -/
theorem iteratedGradient_eq_zero_of_mem_polynomialClasses {m k : ℕ} (hmk : m ≤ k)
    {u : Wkp mu Omega p (k + 1)} (hu : u ∈ polynomialClasses (k + 1) m) :
    iteratedGradient k u = 0 := by
  obtain ⟨q, hq, hu⟩ := hu
  exact iteratedGradient_eq_zero_of_ae_eq_mem_polynomialsDegLE hmk hq hu

/-- Every Sobolev seminorm of order exceeding `m` vanishes on the polynomial classes of degree at
most `m`. -/
theorem seminorm_eq_zero_of_mem_polynomialClasses {m j k : ℕ} (hmj : m < j) (hj : j ≤ k)
    {u : Wkp mu Omega p k} (hu : u ∈ polynomialClasses k m) : seminorm k j hj u = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := Nat.exists_eq_add_one_of_ne_zero (by omega)
  rw [seminorm_succ_apply, iteratedGradient_eq_zero_of_mem_polynomialClasses (by omega)
    (toOrderL_mem_polynomialClasses hj hu), norm_zero]

/-- Subtracting a polynomial class of degree at most `m` does not change any Sobolev seminorm of
order exceeding `m`. -/
theorem seminorm_sub_of_mem_polynomialClasses {m j k : ℕ} (hmj : m < j) (hj : j ≤ k)
    (u : Wkp mu Omega p k) {q : Wkp mu Omega p k} (hq : q ∈ polynomialClasses k m) :
    seminorm k j hj (u - q) = seminorm k j hj u := by
  have hq0 := seminorm_eq_zero_of_mem_polynomialClasses hmj hj hq
  refine le_antisymm ((map_sub_le_add _ u q).trans_eq (by rw [hq0, add_zero])) ?_
  calc seminorm k j hj u = seminorm k j hj (u - q + q) := by rw [sub_add_cancel]
    _ ≤ seminorm k j hj (u - q) + seminorm k j hj q := map_add_le_add _ _ _
    _ = seminorm k j hj (u - q) := by rw [hq0, add_zero]

/-- The polynomial classes of degree at most `k` lie in the kernel of the top weak derivative on
`W^{k+1,p}(Ω)`. -/
theorem polynomialClasses_le_ker_iteratedGradientL (k : ℕ) :
    polynomialClasses (k + 1) k ≤
      (iteratedGradientL (mu := mu) (Omega := Omega) (p := p) k).ker :=
  fun _ hu ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, iteratedGradientL_apply]
    exact iteratedGradient_eq_zero_of_mem_polynomialClasses le_rfl hu

/-- **Kernel of the top weak derivative.** On a preconnected domain, the kernel of the top weak
derivative `iteratedGradientL m` on `W^{m+1,p}(Ω)` is exactly the subspace of polynomial classes
of degree at most `m`. -/
theorem ker_iteratedGradientL (hOmega : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (m : ℕ) :
    (iteratedGradientL (mu := mu) (Omega := Omega) (p := p) m).ker =
      polynomialClasses (m + 1) m := by
  ext u
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, iteratedGradientL_apply,
    iteratedGradient_eq_zero_iff hOmega, mem_polynomialClasses_iff]

/-- **Kernel of the top seminorm.** On a preconnected domain, the top seminorm `|u|_{m+1,p}` of
`u ∈ W^{m+1,p}(Ω)` vanishes if and only if the value of `u` agrees almost everywhere on `Ω` with a
polynomial function of total degree at most `m`. -/
theorem seminorm_top_eq_zero_iff (hOmega : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    {m : ℕ} (u : Wkp mu Omega p (m + 1)) :
    seminorm (m + 1) (m + 1) le_rfl u = 0 ↔
      ∃ q ∈ polynomialsDegLE ι m,
        (value (m + 1) u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] q := by
  rw [seminorm_succ_self_apply, norm_eq_zero, iteratedGradient_eq_zero_iff hOmega]

open Filter Set Topology in
/-- **Preconnectedness is needed for the kernel of the top seminorm.** If the open set `Ω` has
finite measure and is not preconnected, then for every `m` some `u ∈ W^{m+1,p}(Ω)` has vanishing
top seminorm `|u|_{m+1,p}` but does not agree almost everywhere with any polynomial of degree at
most `m`. For a splitting of `Ω` into disjoint nonempty open pieces, the function equal to `0` on
one piece and to `1` on the other is one. So `TauCeti.Wkp.seminorm_top_eq_zero_iff` and
`TauCeti.Wkp.ker_iteratedGradientL` need preconnectedness for every `m`. -/
theorem exists_seminorm_top_eq_zero_and_notMem_polynomialClasses_of_not_isPreconnected
    [IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))]
    (hc : ¬IsPreconnected (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ) :
    ∃ u : Wkp mu Omega p (m + 1), seminorm (m + 1) (m + 1) le_rfl u = 0 ∧
      u ∉ polynomialClasses (m + 1) m := by
  obtain ⟨U, V, hU, hV, hUne, hVne, hd, hUV⟩ := Omega.isOpen.not_isPreconnected_iff.1 hc
  let f : EuclideanSpace ℝ ι → ℝ := V.indicator fun _ => 1
  -- `f` is `0` near each point of `U` and `1` near each point of `V`.
  have hU0 : ∀ x ∈ U, f =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact indicator_of_notMem (hd.notMem_of_mem_left hy) _
  have hV1 : ∀ x ∈ V, f =ᶠ[𝓝 x] fun _ => 1 := fun x hx => by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have hloc : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∃ c : ℝ, f =ᶠ[𝓝 x] fun _ => c := by
    rw [hUV]
    rintro x (hx | hx)
    exacts [⟨0, hU0 x hx⟩, ⟨1, hV1 x hx⟩]
  have hsmooth : ContDiffOn ℝ (m + 1 : ℕ) f Omega := fun x hx => by
    obtain ⟨c, hc⟩ := hloc x hx
    exact (contDiffAt_const.congr_of_eventuallyEq hc).contDiffWithinAt
  have hderiv : ∀ i ≠ 0, iteratedFDeriv ℝ i f =ᵐ[mu.restrict Omega] 0 := fun i hi =>
    ae_restrict_of_forall_mem Omega.isOpen.measurableSet fun x hx => by
      obtain ⟨c, hc⟩ := hloc x hx
      rw [(hc.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hi, Pi.zero_apply]
  obtain ⟨u, hu⟩ := exists_value_ae_eq_of_contDiffOn (mu := mu) (p := p) (m + 1) hsmooth
    fun i _ => by
      rcases eq_or_ne i 0 with rfl | hi
      · exact memLp_iteratedFDeriv_zero_iff.2
          ((memLp_const 1).indicator hV.measurableSet.nullMeasurableSet)
      · exact MemLp.zero.ae_eq (hderiv i hi).symm
  refine ⟨u, ?_, fun hmem => ?_⟩
  · rw [seminorm_eq_lpNorm_of_contDiffOn le_rfl u hsmooth hu, ← toReal_eLpNorm,
      eLpNorm_congr_ae (hderiv _ m.succ_ne_zero), eLpNorm_zero, ENNReal.toReal_zero]
  obtain ⟨q, hq, huq⟩ := mem_polynomialClasses_iff.1 hmem
  -- On each piece, `q` is the constant value of `f` there.
  have key {W : Set (EuclideanSpace ℝ ι)} {a : ℝ} (hW : IsOpen W) (hWne : W.Nonempty)
      (hWΩ : W ⊆ Omega) (hWa : ∀ x ∈ W, f x = a) : (fun _ => a) = q := by
    have ha : (fun _ => a) =ᵐ[mu.restrict W] f :=
      ae_restrict_of_forall_mem hW.measurableSet fun x hx => (hWa x hx).symm
    exact eq_of_mem_polynomialsDegLE_of_ae_eq_isOpen (const_mem_polynomialsDegLE ι 0 a) hq hW hWne
      (ha.trans (ae_restrict_of_ae_restrict_of_subset hWΩ (hu.symm.trans huq)))
  have h0 := key hU hUne (hUV ▸ subset_union_left) fun x hx => (hU0 x hx).self_of_nhds
  have h1 := key hV hVne (hUV ▸ subset_union_right) fun x hx => (hV1 x hx).self_of_nhds
  exact zero_ne_one (congrFun (h0.trans h1.symm) 0)

/-! ### Finite dimensionality -/

/-- The polynomials of degree at most `m` whose restriction to `Ω` is the value of an element of
`W^{k,p}(Ω)`. -/
private def representedPolynomials (k m : ℕ) : Submodule ℝ (EuclideanSpace ℝ ι → ℝ) where
  carrier := {q | q ∈ polynomialsDegLE ι m ∧ ∃ u : Wkp mu Omega p k,
    (value k u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] q}
  add_mem' := by
    rintro q r ⟨hq, u, hu⟩ ⟨hr, v, hv⟩
    refine ⟨add_mem hq hr, u + v, ?_⟩
    rw [value_add]
    exact (Lp.coeFn_add _ _).trans (hu.add hv)
  zero_mem' := ⟨zero_mem _, 0, by
    rw [← valueL_apply, map_zero]
    exact Lp.coeFn_zero _ _ _⟩
  smul_mem' := by
    rintro c q ⟨hq, u, hu⟩
    refine ⟨Submodule.smul_mem _ c hq, c • u, ?_⟩
    rw [value_smul]
    exact (Lp.coeFn_smul _ _).trans (hu.const_smul c)

/-- A choice of the Sobolev class of each represented polynomial, which is linear because a
Sobolev class is determined by its value. -/
private def representedPolynomialsClass (k m : ℕ) :
    representedPolynomials (mu := mu) (Omega := Omega) (p := p) k m →ₗ[ℝ] Wkp mu Omega p k where
  toFun q := q.property.2.choose
  map_add' q r := ext k <| Lp.ext <| (q + r).property.2.choose_spec.trans <| by
    rw [value_add]
    exact (q.property.2.choose_spec.add r.property.2.choose_spec).symm.trans
      (Lp.coeFn_add _ _).symm
  map_smul' c q := ext k <| Lp.ext <| (c • q).property.2.choose_spec.trans <| by
    rw [RingHom.id_apply, value_smul]
    exact (q.property.2.choose_spec.const_smul c).symm.trans (Lp.coeFn_smul _ _).symm

/-- The chosen Sobolev classes of the represented polynomials are the polynomial classes. -/
private theorem range_representedPolynomialsClass (k m : ℕ) :
    LinearMap.range (representedPolynomialsClass (mu := mu) (Omega := Omega) (p := p) k m) =
      polynomialClasses k m := by
  ext u
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q, q.property.1, q.property.2.choose_spec⟩
  · rintro ⟨q, hq, hu⟩
    let r : representedPolynomials (mu := mu) (Omega := Omega) (p := p) k m := ⟨q, hq, u, hu⟩
    exact ⟨r, ext k <| Lp.ext <| r.property.2.choose_spec.trans hu.symm⟩

/-- The polynomial classes of degree at most `m` form a finite-dimensional subspace of
`W^{k,p}(Ω)`, on every open set `Ω`. -/
instance finiteDimensional_polynomialClasses {k m : ℕ} :
    FiniteDimensional ℝ (polynomialClasses (mu := mu) (Omega := Omega) (p := p) k m) := by
  have : FiniteDimensional ℝ (representedPolynomials (mu := mu) (Omega := Omega) (p := p) k m) :=
    Submodule.finiteDimensional_of_le fun _ hq => hq.1
  rw [← range_representedPolynomialsClass]
  exact LinearMap.finiteDimensional_range _

/-- The polynomial classes of degree at most `m` form a closed subspace of `W^{k,p}(Ω)`, on every
open set `Ω`, so the quotient by them is a Hausdorff normed space. -/
instance isClosed_polynomialClasses {k m : ℕ} :
    IsClosed
      ((polynomialClasses k m : Submodule ℝ (Wkp mu Omega p k)) : Set (Wkp mu Omega p k)) :=
  Submodule.isClosed_of_finiteDimensional _

/-- `TauCeti.Wkp.finiteDimensional_polynomialClasses` at a successor order, where instance search
sees `W^{k+1,p}(Ω)` unfolded to its iterated-graph stage and so does not find the instance for a
variable order. -/
instance finiteDimensional_polynomialClasses_succ {k m : ℕ} :
    FiniteDimensional ℝ (polynomialClasses (mu := mu) (Omega := Omega) (p := p) (k + 1) m) :=
  finiteDimensional_polynomialClasses

/-- `TauCeti.Wkp.isClosed_polynomialClasses` at a successor order, where instance search sees
`W^{k+1,p}(Ω)` unfolded to its iterated-graph stage. With it, the quotient
`W^{m+1,p}(Ω) ⧸ polynomialClasses (m + 1) m` receives Mathlib's Hausdorff normed structure
`Submodule.Quotient.normedAddCommGroup` automatically. -/
instance isClosed_polynomialClasses_succ {k m : ℕ} :
    IsClosed ((polynomialClasses (k + 1) m : Submodule ℝ (Wkp mu Omega p (k + 1))) :
      Set (Wkp mu Omega p (k + 1))) :=
  isClosed_polynomialClasses

/-! ### Sobolev classes of polynomials on bounded domains -/

section Bounded

variable (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
include hOmega

/-- On a bounded domain, every polynomial function represents an element of `W^{k,p}(Ω)`. -/
private theorem exists_value_ae_eq_of_mem_polynomialsDegLE (k : ℕ) {m : ℕ}
    {q : EuclideanSpace ℝ ι → ℝ} (hq : q ∈ polynomialsDegLE ι m) :
    ∃ u : Wkp mu Omega p k,
      (value k u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] q :=
  exists_value_ae_eq_of_contDiffOn_of_isCompact k isOpen_univ
    (contDiff_of_mem_polynomialsDegLE hq).contDiffOn hOmega.isCompact_closure subset_closure
    (Set.subset_univ _)

/-- The value of the chosen representative of a polynomial agrees with it almost everywhere. -/
private theorem value_choose_ae (k : ℕ) {m : ℕ} (q : polynomialsDegLE ι m) :
    (value k (exists_value_ae_eq_of_mem_polynomialsDegLE (mu := mu) (p := p) hOmega k
      q.property).choose : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] q :=
  (exists_value_ae_eq_of_mem_polynomialsDegLE hOmega k q.property).choose_spec

/-- On a bounded domain, the **Sobolev class of a polynomial**: the continuous linear map
`polynomialsDegLE ι m →L[ℝ] W^{k,p}(Ω)` sending a polynomial function to the element of
`W^{k,p}(Ω)` it represents (`TauCeti.Wkp.value_polynomialL_ae`). The domain has the topology
induced by pointwise convergence of functions. -/
def polynomialL (k m : ℕ) : polynomialsDegLE ι m →L[ℝ] Wkp mu Omega p k :=
  LinearMap.toContinuousLinearMap
    { toFun q := (exists_value_ae_eq_of_mem_polynomialsDegLE hOmega k q.property).choose
      map_add' q r := ext k <| Lp.ext <| (value_choose_ae hOmega k (q + r)).trans <| by
        rw [value_add]
        exact ((value_choose_ae hOmega k q).add (value_choose_ae hOmega k r)).symm.trans
          (Lp.coeFn_add _ _).symm
      map_smul' c q := ext k <| Lp.ext <| (value_choose_ae hOmega k (c • q)).trans <| by
        rw [RingHom.id_apply, value_smul]
        exact ((value_choose_ae hOmega k q).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm }

/-- The value of the Sobolev class of a polynomial agrees almost everywhere on `Ω` with the
polynomial. -/
theorem value_polynomialL_ae (k m : ℕ) (q : polynomialsDegLE ι m) :
    (value k (polynomialL (mu := mu) (p := p) hOmega k m q) : EuclideanSpace ℝ ι → ℝ)
      =ᵐ[mu.restrict Omega] q :=
  value_choose_ae hOmega k q

/-- A Sobolev function is the class of `q` exactly when its value is `q` almost everywhere. -/
theorem eq_polynomialL_iff {k m : ℕ} {u : Wkp mu Omega p k} {q : polynomialsDegLE ι m} :
    u = polynomialL hOmega k m q ↔
      (value k u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] q := by
  refine ⟨fun h ↦ h ▸ value_polynomialL_ae hOmega k m q, fun h ↦ ext k (Lp.ext ?_)⟩
  exact h.trans (value_polynomialL_ae hOmega k m q).symm

/-- Truncating the Sobolev class of a polynomial gives its Sobolev class of lower order. -/
@[simp]
theorem toOrderL_polynomialL {m j k : ℕ} (h : j ≤ k) (q : polynomialsDegLE ι m) :
    toOrderL h (polynomialL (mu := mu) (p := p) hOmega k m q) = polynomialL hOmega j m q := by
  rw [eq_polynomialL_iff, value_toOrderL]
  exact value_polynomialL_ae hOmega k m q

/-- Forgetting the highest weak derivative preserves a polynomial's Sobolev class. -/
-- Avoid indexing through the reducible Sobolev type inside the class map, and rewrite
-- polynomial classes before `lowerOrder_zero` unfolds the projection.
@[simp high]
theorem lowerOrder_polynomialL (k m : ℕ) (q : polynomialsDegLE ι m) :
    lowerOrder k (no_index (polynomialL (mu := mu) (p := p) hOmega (k + 1) m q)) =
      polynomialL hOmega k m q := by
  rw [eq_polynomialL_iff, ← value_succ]
  exact value_polynomialL_ae hOmega (k + 1) m q

/-- The highest weak derivative of a polynomial class is its classical iterated gradient
almost everywhere on the domain. -/
theorem iteratedGradient_polynomialL_ae (k m : ℕ) (q : polynomialsDegLE ι m) :
    (iteratedGradient k (polynomialL (mu := mu) (p := p) hOmega (k + 1) m q) :
      EuclideanSpace ℝ ι → IteratedGradient (EuclideanSpace ℝ ι) k)
      =ᵐ[mu.restrict Omega] iteratedGradientChain q k :=
  iteratedGradient_ae_eq_of_contDiffOn k _
    (contDiff_of_mem_polynomialsDegLE q.property).contDiffOn
    (value_polynomialL_ae hOmega (k + 1) m q)

/-- The highest weak derivative of a polynomial class has the classical derivative's
`Lᵖ` seminorm. -/
theorem norm_iteratedGradient_polynomialL (k m : ℕ) (q : polynomialsDegLE ι m) :
    ‖iteratedGradient k (polynomialL (mu := mu) (p := p) hOmega (k + 1) m q)‖ =
      lpNorm (iteratedFDeriv ℝ (k + 1) (q : EuclideanSpace ℝ ι → ℝ)) p (mu.restrict Omega) :=
  norm_iteratedGradient_eq_lpNorm_of_contDiffOn k _
    (contDiff_of_mem_polynomialsDegLE q.property).contDiffOn
    (value_polynomialL_ae hOmega (k + 1) m q)

/-- The Sobolev class of a polynomial of degree at most `m` is a polynomial class of degree at
most `m`. -/
@[simp]
theorem polynomialL_mem_polynomialClasses {k m : ℕ} (q : polynomialsDegLE ι m) :
    polynomialL (mu := mu) (p := p) hOmega k m q ∈ polynomialClasses k m :=
  ⟨q, q.property, value_polynomialL_ae hOmega k m q⟩

/-- Every Sobolev seminorm of order exceeding `m` vanishes on the Sobolev class of a polynomial of
degree at most `m`. -/
theorem seminorm_polynomialL {m j k : ℕ} (hmj : m < j) (hj : j ≤ k) (q : polynomialsDegLE ι m) :
    seminorm k j hj (polynomialL (mu := mu) (p := p) hOmega k m q) = 0 :=
  seminorm_eq_zero_of_mem_polynomialClasses hmj hj (polynomialL_mem_polynomialClasses hOmega q)

/-- Subtracting the Sobolev class of a polynomial of degree at most `m` does not change any Sobolev
seminorm of order exceeding `m`. -/
theorem seminorm_sub_polynomialL {m j k : ℕ} (hmj : m < j) (hj : j ≤ k)
    (u : Wkp mu Omega p k) (q : polynomialsDegLE ι m) :
    seminorm k j hj (u - polynomialL hOmega k m q) = seminorm k j hj u :=
  seminorm_sub_of_mem_polynomialClasses hmj hj u (polynomialL_mem_polynomialClasses hOmega q)

/-- The Sobolev classes of polynomials of degree at most `m` are exactly the polynomial classes of
degree at most `m`. -/
theorem range_polynomialL (k m : ℕ) :
    (polynomialL (mu := mu) (p := p) hOmega k m).range = polynomialClasses k m := by
  ext u
  refine ⟨?_, fun ⟨q, hq, hu⟩ ↦ ⟨⟨q, hq⟩, (eq_polynomialL_iff hOmega).2 hu |>.symm⟩⟩
  rintro ⟨q, rfl⟩
  exact polynomialL_mem_polynomialClasses hOmega q

/-- On a nonempty open set, taking a polynomial's Sobolev class loses no information. -/
theorem polynomialL_injective (hne : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) (k m : ℕ) :
    Function.Injective (polynomialL (mu := mu) (p := p) hOmega k m) := by
  intro q r h
  have hqr : (q : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] r :=
    (value_polynomialL_ae hOmega k m q).symm.trans
      (h ▸ value_polynomialL_ae (mu := mu) (p := p) hOmega k m r)
  exact Subtype.ext <|
    eq_of_mem_polynomialsDegLE_of_ae_eq_isOpen q.property r.property Omega.isOpen hne hqr

/-- On a nonempty bounded domain, the polynomial classes of degree at most `m` in `n = card ι`
variables form a subspace of `W^{k,p}(Ω)` of dimension `(m + n).choose n`, the number of
monomials of total degree at most `m`. -/
@[simp]
theorem finrank_polynomialClasses (hne : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
    (k m : ℕ) :
    Module.finrank ℝ (polynomialClasses (mu := mu) (Omega := Omega) (p := p) k m) =
      (m + Fintype.card ι).choose (Fintype.card ι) := by
  rw [← range_polynomialL hOmega, LinearMap.finrank_range_of_inj
    (polynomialL_injective hOmega hne k m), finrank_polynomialsDegLE]

end Bounded

/-! ### The top seminorm on the quotient by polynomial classes -/

/-- The top weak derivative `iteratedGradientL m`, which vanishes on the polynomial classes of
degree at most `m`, descended to the quotient `W^{m+1,p}(Ω) ⧸ polynomialClasses (m + 1) m`. -/
def quotientIteratedGradientL (m : ℕ) :
    Wkp mu Omega p (m + 1) ⧸ polynomialClasses (m + 1) m →L[ℝ]
      Lp (IteratedGradient (EuclideanSpace ℝ ι) m) p (mu.restrict Omega) :=
  (polynomialClasses (m + 1) m).liftQL (iteratedGradientL m)
    (polynomialClasses_le_ker_iteratedGradientL m)

/-- The descended top weak derivative of a class is the top weak derivative of any
representative. -/
theorem quotientIteratedGradientL_mk (m : ℕ) (u : Wkp mu Omega p (m + 1)) :
    quotientIteratedGradientL m (Submodule.Quotient.mk u) = iteratedGradient m u := by
  rw [quotientIteratedGradientL, Submodule.liftQL_apply, Submodule.liftQ_apply,
    ContinuousLinearMap.coe_coe, iteratedGradientL_apply]

/-- The **top seminorm on the quotient by polynomials**: the seminorm `|·|_{m+1,p}` on
`W^{m+1,p}(Ω)`, which is invariant under adding polynomial classes of degree at most `m`, descended
to `W^{m+1,p}(Ω) ⧸ polynomialClasses (m + 1) m`. -/
def quotientSeminorm (m : ℕ) :
    Seminorm ℝ (Wkp mu Omega p (m + 1) ⧸ polynomialClasses (m + 1) m) :=
  (normSeminorm ℝ (Lp (IteratedGradient (EuclideanSpace ℝ ι) m) p (mu.restrict Omega))).comp
    (quotientIteratedGradientL m).toLinearMap

/-- The top seminorm on the quotient evaluates on a class to the top seminorm of any
representative. -/
theorem quotientSeminorm_mk (m : ℕ) (u : Wkp mu Omega p (m + 1)) :
    quotientSeminorm m (Submodule.Quotient.mk u) = seminorm (m + 1) (m + 1) le_rfl u := by
  rw [quotientSeminorm, Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe,
    quotientIteratedGradientL_mk, seminorm_succ_self_apply]

/-- The top seminorm on the quotient is continuous for the quotient norm. -/
theorem continuous_quotientSeminorm (m : ℕ) :
    Continuous (quotientSeminorm (mu := mu) (Omega := Omega) (p := p) m) :=
  continuous_norm.comp (quotientIteratedGradientL (mu := mu) (Omega := Omega) (p := p) m).continuous

/-- The top seminorm on the quotient is bounded by the quotient norm
`‖[u]‖ = inf_q ‖u - q‖`. -/
theorem quotientSeminorm_le_norm {m : ℕ}
    (x : Wkp mu Omega p (m + 1) ⧸ polynomialClasses (m + 1) m) :
    quotientSeminorm m x ≤ ‖x‖ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨u, rfl, hu⟩ := Submodule.Quotient.norm_mk_lt x hε
  rw [quotientSeminorm_mk]
  exact (seminorm_le_norm le_rfl u).trans_lt hu

/-- On a preconnected domain, the top seminorm on the quotient by polynomial classes vanishes only
at zero, so it is a norm on the quotient. -/
theorem quotientSeminorm_eq_zero_iff (hOmega : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    {m : ℕ} (x : Wkp mu Omega p (m + 1) ⧸ polynomialClasses (m + 1) m) :
    quotientSeminorm m x = 0 ↔ x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    rw [quotientSeminorm_mk, seminorm_top_eq_zero_iff hOmega, Submodule.Quotient.mk_eq_zero,
      mem_polynomialClasses_iff]

end TauCeti.Wkp
