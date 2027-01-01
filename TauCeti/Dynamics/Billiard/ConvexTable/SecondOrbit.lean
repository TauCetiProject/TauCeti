/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.PeriodicConfiguration
public import TauCeti.Dynamics.Billiard.ConvexTable.Perimeter
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.ConvexMountainPass
import TauCeti.Dynamics.Billiard.Configuration.Quotient
import TauCeti.Dynamics.Billiard.ConvexTable.MaximalOrbit
import TauCeti.Dynamics.Billiard.ConvexTable.FirstVariation

/-!
# Birkhoff's second periodic orbit

Let `γ` be a convex table of perimeter `ℓ`, of class `C¹` or better, and let `0 < p < q`. The
perimeter `W` has a maximum on the space `cl D_{p,q}` of possibly degenerate configurations, and
every maximiser is a periodic configuration of type `(p, q)`
(`TauCeti.ConvexTable.isPeriodicConfiguration_of_isMaxOn`). This file finds a second one:
**every convex table has two geometrically distinct periodic configurations of each type**
(`TauCeti.ConvexTable.exists_two_periodic_orbits`), that is, two which are not related by shifts of
the index and translations by multiples of `ℓ`. In particular there is one which is not related to a
given maximiser of `W`
(`TauCeti.ConvexTable.exists_isPeriodicConfiguration_forall_ne_configurationShift`). For coprime `p`
and `q` the two configurations give two disjoint billiard orbits of least period `q`
(`TauCeti.ConvexTable.exists_two_minimalPeriod_billiardMap_eq`).

For coprime `p` and `q`, to which the general case reduces, the second configuration is a minimax
point of `W`. Let `s` be a maximiser and let `σ s` be its shift by one index, which is another
maximiser. If all periodic configurations were shifts and translates of `s`, then the maximisers
would form a discrete set, and the periodic configurations, which are the stationary points of `W`
on the convex set `cl D_{p,q}`
(`TauCeti.ConvexTable.isPeriodicConfiguration_iff_forall_perimeterVariation_nonpos`), would all be
maximisers. But a path in `cl D_{p,q}` from `s` to `σ s` has to leave the discrete set of
maximisers, so the largest possible minimum of `W` along such a path is less than the maximum, and
there is a stationary point at most that high (`TauCeti.exists_lt_forall_le_zero_of_isMaxOn`).

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.3.
-/

public section

noncomputable section

open Function Set Filter Topology
open scoped RealInnerProductSpace

namespace TauCeti

namespace ConvexTable

variable {ℓ : ℝ} {p q : ℕ} {s : ℤ → ℝ}

/-! ### Coordinates in a Euclidean space

The minimax principle is applied in the Euclidean space of the vertices `s₀, …, s_{q-1}`. -/

section Coordinates

/-- The vertices `s₀, …, s_{q-1}` of a sequence. -/
private def toCoords (q : ℕ) (s : ℤ → ℝ) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun i => s (i : ℕ)

private theorem continuous_toCoords : Continuous (toCoords q) :=
  (PiLp.continuous_toLp 2 _).comp (by fun_prop)

variable [NeZero q]

/-- The configuration of type `(p, q)` with the vertices `s₀, …, s_{q-1}` given by `x`. -/
private def ofCoords (ℓ : ℝ) (p : ℕ) (x : EuclideanSpace ℝ (Fin q)) : ℤ → ℝ :=
  quasiPeriodicExtend ℓ p x.ofLp

private theorem ofCoords_toCoords (hs : s ∈ quasiPeriodicSequences ℓ p q) :
    ofCoords ℓ p (toCoords q s) = s :=
  quasiPeriodicExtend_restrict hs

private theorem toCoords_ofCoords (x : EuclideanSpace ℝ (Fin q)) :
    toCoords q (ofCoords ℓ p x) = x := by
  ext i
  simp [toCoords, ofCoords]

private theorem continuous_ofCoords :
    Continuous (ofCoords ℓ p : EuclideanSpace ℝ (Fin q) → ℤ → ℝ) :=
  continuous_quasiPeriodicExtend.comp (PiLp.continuous_ofLp 2 _)

/-- The `j`-th vertex as a linear function of the coordinates, up to a constant. -/
private def vertexDual (q : ℕ) [NeZero q] (j : ℤ) : StrongDual ℝ (EuclideanSpace ℝ (Fin q)) :=
  EuclideanSpace.proj (Fin.ofNat q (j % q).toNat)

private theorem ofCoords_apply (x : EuclideanSpace ℝ (Fin q)) (j : ℤ) :
    ofCoords ℓ p x j = vertexDual q j x + (j / q : ℤ) * (p * ℓ) :=
  quasiPeriodicExtend_apply _ _

/-- Translating all coordinates by `n ℓ` translates the configuration by `n ℓ`. -/
private theorem ofCoords_add_zsmul (x : EuclideanSpace ℝ (Fin q)) (n : ℤ) :
    ofCoords ℓ p (x + n • toCoords q fun _ => ℓ) = configurationShift ℓ 0 n (ofCoords ℓ p x) := by
  ext j
  have h : vertexDual q j (toCoords q fun _ => ℓ) = ℓ := by simp [vertexDual, toCoords]
  rw [configurationShift_apply, add_zero, ofCoords_apply, ofCoords_apply, map_add, map_zsmul, h,
    zsmul_eq_mul]
  ring

/-- The set `cl D_{p,q}` in coordinates. -/
private def closedSet (ℓ : ℝ) (p q : ℕ) [NeZero q] : Set (EuclideanSpace ℝ (Fin q)) :=
  ofCoords ℓ p ⁻¹' closedBirkhoffConfigurations ℓ p q

private theorem isClosed_closedSet : IsClosed (closedSet ℓ p q) :=
  isClosed_closedBirkhoffConfigurations.preimage continuous_ofCoords

private theorem convex_closedSet : Convex ℝ (closedSet ℓ p q) := by
  intro x hx y hy a b ha hb hab
  have h : ofCoords ℓ p (a • x + b • y) = a • ofCoords ℓ p x + b • ofCoords ℓ p y := by
    ext j
    simp only [ofCoords_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -((j / q : ℤ) * (p * ℓ)) * hab
  rw [closedSet, mem_preimage, h]
  exact convex_closedBirkhoffConfigurations hx hy ha hb hab

private theorem isCompact_closedSet_inter :
    IsCompact (closedSet ℓ p q ∩ {x | ofCoords ℓ p x 0 ∈ Icc 0 ℓ}) := by
  refine ((isCompact_closedBirkhoffConfigurations_inter (ℓ := ℓ) (p := p) (q := q)).image
    continuous_toCoords).of_isClosed_subset
      (isClosed_closedSet.inter (isClosed_Icc.preimage
        ((continuous_apply 0).comp continuous_ofCoords))) fun x hx => ?_
  exact ⟨ofCoords ℓ p x, ⟨hx.1, hx.2⟩, toCoords_ofCoords x⟩

variable {k : ℕ∞} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- The derivative of the perimeter in coordinates, on `cl D_{p,q}`. -/
private def perimeterDeriv (p q : ℕ) [NeZero q] (x : EuclideanSpace ℝ (Fin q)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin q)) :=
  let s := ofCoords ℓ p x
  ∑ j ∈ Finset.range q,
    (⟪deriv T (s (j + 1)), T.closedChordDir (s j) (s (j + 1))⟫ • vertexDual q (j + 1) -
      ⟪deriv T (s j), T.closedChordDir (s j) (s (j + 1))⟫ • vertexDual q j)

private theorem perimeterDeriv_sub (x y : EuclideanSpace ℝ (Fin q)) :
    T.perimeterDeriv p q x (y - x) =
      T.perimeterVariation q (ofCoords ℓ p x) (ofCoords ℓ p y - ofCoords ℓ p x) := by
  simp [perimeterDeriv, perimeterVariation_def, ofCoords_apply]

private theorem hasFDerivWithinAt_perimeter {x : EuclideanSpace ℝ (Fin q)}
    (hx : x ∈ closedSet ℓ p q) :
    HasFDerivWithinAt (fun y => T.configurationPerimeter q (ofCoords ℓ p y))
      (T.perimeterDeriv p q x) (closedSet ℓ p q) x := by
  refine T.hasFDerivWithinAt_configurationPerimeter_comp (S := ofCoords ℓ p)
    (S' := vertexDual q) (fun j => ?_) hx
  simp only [ofCoords_apply]
  exact (vertexDual q j).hasFDerivAt.add_const _

private theorem continuousOn_perimeterDeriv :
    ContinuousOn (T.perimeterDeriv p q) (closedSet ℓ p q) := by
  have hv (j : ℤ) : Continuous fun x : EuclideanSpace ℝ (Fin q) => ofCoords ℓ p x j :=
    (continuous_apply j).comp continuous_ofCoords
  -- The tangential components of the sides at their two ends are continuous.
  have hin (i j : ℤ) : ContinuousOn (fun x : EuclideanSpace ℝ (Fin q) =>
      ⟪deriv T (ofCoords ℓ p x i),
        T.closedChordDir (ofCoords ℓ p x j) (ofCoords ℓ p x (j + 1))⟫) (closedSet ℓ p q) :=
    (T.continuous_deriv.comp (hv i)).continuousOn.inner
      (T.continuousOn_closedChordDir.comp
        (f := fun x : EuclideanSpace ℝ (Fin q) => (ofCoords ℓ p x j, ofCoords ℓ p x (j + 1)))
        ((hv j).prodMk (hv (j + 1))).continuousOn
        fun x hx => (mem_closedBirkhoffConfigurations.1 hx).2 j)
  unfold perimeterDeriv
  refine continuousOn_finsetSum _ fun j _ => ContinuousOn.sub ?_ ?_
  · exact (hin (j + 1) j).smul continuousOn_const
  · exact (hin j j).smul continuousOn_const

private theorem perimeterDeriv_add_zsmul (x : EuclideanSpace ℝ (Fin q)) (n : ℤ) :
    T.perimeterDeriv p q (x + n • toCoords q fun _ => ℓ) = T.perimeterDeriv p q x := by
  simp only [perimeterDeriv, ofCoords_add_zsmul, configurationShift_apply, add_zero,
    closedChordDir_add_int_mul, T.periodic_deriv.int_mul n _]

end Coordinates

/-! ### The second orbit -/

variable {k : ℕ∞} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- For coprime `p` and `q`, a configuration of type `(p, q)` is isolated among its shifts and
translates: one of them with nearly the same mean is the configuration itself. -/
private theorem configurationShift_eq_self_of_abs_sub_lt (hq : 0 < q) (hc : p.Coprime q)
    (hs : s ∈ quasiPeriodicSequences ℓ p q) {m n : ℤ}
    (h : |configurationMean q (configurationShift ℓ m n s) - configurationMean q s| < ℓ / q) :
    configurationShift ℓ m n s = s := by
  have hℓ : 0 < ℓ := Fact.out
  have hℓq : 0 < ℓ / q := div_pos hℓ (by exact_mod_cast hq)
  rw [configurationMean_configurationShift hs, add_sub_cancel_left, abs_mul, abs_of_pos hℓq,
    mul_lt_iff_lt_one_left hℓq] at h
  have h₀ : m * p + n * q = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h)
  obtain ⟨a, rfl⟩ : (q : ℤ) ∣ m :=
    IsCoprime.dvd_of_dvd_mul_right (Nat.isCoprime_iff_coprime.2 hc.symm) ⟨-n, by linarith⟩
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  exact (configurationShift_eq_self_iff hℓ.ne' hq hc hs).2
    ⟨a, mul_comm _ _, mul_right_cancel₀ hq' (by linarith)⟩

/-- A maximiser `s` of the perimeter is isolated among the maximisers if they are all shifts and
translates of `s`. -/
private theorem eventually_eq_toCoords_of_isMaxOn [NeZero q] (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s)
    (hcon : ∀ s', T.IsPeriodicConfiguration p q s' → ∃ m n : ℤ, s' = configurationShift ℓ m n s) :
    ∀ᶠ x in 𝓝[closedSet ℓ p q] (toCoords q s),
      T.configurationPerimeter q (ofCoords ℓ p x) = T.configurationPerimeter q s →
        x = toCoords q s := by
  have hℓ : 0 < ℓ := Fact.out
  have hper := (mem_closedBirkhoffConfigurations.1 hs).1
  have hmean : Continuous fun x : EuclideanSpace ℝ (Fin q) =>
      |configurationMean q (ofCoords ℓ p x) - configurationMean q s| :=
    ((continuous_configurationMean.comp continuous_ofCoords).sub continuous_const).abs
  have hlt : ∀ᶠ x in 𝓝 (toCoords q s),
      |configurationMean q (ofCoords ℓ p x) - configurationMean q s| < ℓ / q := by
    refine hmean.continuousAt.eventually_lt continuousAt_const ?_
    rw [ofCoords_toCoords hper, sub_self, abs_zero]
    exact div_pos hℓ (by exact_mod_cast hp.trans hpq)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt] with x hx hxs hWx
  have hxmax : IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q)
      (ofCoords ℓ p x) := fun y hy => by
    simpa only [mem_ofPred_eq, hWx] using hmax hy
  obtain ⟨m, n, hmn⟩ := hcon _ (T.isPeriodicConfiguration_of_isMaxOn hp hpq hx hxmax)
  rw [hmn] at hxs
  rw [← toCoords_ofCoords (ℓ := ℓ) (p := p) x, hmn,
    configurationShift_eq_self_of_abs_sub_lt (hp.trans hpq) hc hper hxs]

/-- If `W` has two maximisers on `cl D_{p,q}`, one of which is isolated, then it has a periodic
configuration which is not a maximiser. -/
private theorem exists_isPeriodicConfiguration_lt [NeZero q] (hp : 0 < p) (hpq : p < q)
    {s' : ℤ → ℝ} (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hs' : s' ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s)
    (hiso : ∀ᶠ x in 𝓝[closedSet ℓ p q] (toCoords q s),
      T.configurationPerimeter q (ofCoords ℓ p x) = T.configurationPerimeter q s →
        x = toCoords q s)
    (hW : T.configurationPerimeter q s' = T.configurationPerimeter q s) (hne : s' ≠ s) :
    ∃ r, T.IsPeriodicConfiguration p q r ∧
      T.configurationPerimeter q r < T.configurationPerimeter q s := by
  have hcoe {r : ℤ → ℝ} (hr : r ∈ closedBirkhoffConfigurations ℓ p q) :
      ofCoords ℓ p (toCoords q r) = r :=
    ofCoords_toCoords (mem_closedBirkhoffConfigurations.1 hr).1
  have hmem {r : ℤ → ℝ} (hr : r ∈ closedBirkhoffConfigurations ℓ p q) :
      toCoords q r ∈ closedSet ℓ p q := by
    rwa [closedSet, mem_preimage, hcoe hr]
  have hshift (n : ℤ) {x : EuclideanSpace ℝ (Fin q)} (hx : x ∈ closedSet ℓ p q) :
      x + n • toCoords q (fun _ => ℓ) ∈ closedSet ℓ p q := by
    rw [closedSet, mem_preimage, ofCoords_add_zsmul]
    exact configurationShift_mem_closedBirkhoffConfigurations 0 n hx
  obtain ⟨x, hx, hxlt, hxst⟩ := exists_lt_forall_le_zero_of_isMaxOn
    (Λ := AddSubgroup.zmultiples (toCoords q fun _ => ℓ)) (a := toCoords q s) (b := toCoords q s')
    (W := fun x => T.configurationPerimeter q (ofCoords ℓ p x)) (W' := T.perimeterDeriv p q)
    isClosed_closedSet convex_closedSet (fun x hx => T.hasFDerivWithinAt_perimeter hx)
    T.continuousOn_perimeterDeriv
    (by
      rintro _ ⟨n, rfl⟩ x hx
      exact hshift n hx)
    (by
      rintro _ ⟨n, rfl⟩ x hx
      simp only [ofCoords_add_zsmul]
      exact T.configurationPerimeter_configurationShift
        (mem_closedBirkhoffConfigurations.1 hx).1 0 n)
    (by
      rintro _ ⟨n, rfl⟩ x -
      exact T.perimeterDeriv_add_zsmul x n)
    isCompact_closedSet_inter
    (fun x hx => by
      obtain ⟨n, hn⟩ :=
        exists_configurationShift_zero_mem_Icc (Fact.out : 0 < ℓ) (ofCoords ℓ p x)
      exact ⟨n • toCoords q fun _ => ℓ, ⟨n, rfl⟩, hshift n hx,
        by rwa [mem_ofPred_eq, ofCoords_add_zsmul]⟩)
    (hmem hs) (fun x hx => by simpa only [mem_ofPred_eq, hcoe hs] using hmax hx)
    (by simpa only [hcoe hs] using hiso) (hmem hs') (by simpa only [hcoe hs, hcoe hs'] using hW)
    fun h => hne (by rw [← hcoe hs', h, hcoe hs])
  refine ⟨ofCoords ℓ p x, ?_, by simpa only [hcoe hs] using hxlt⟩
  refine (T.isPeriodicConfiguration_iff_forall_perimeterVariation_nonpos hp hpq hx).2
    fun r hr => ?_
  have h := hxst (toCoords q r) (hmem hr)
  rwa [perimeterDeriv_sub, hcoe hr] at h

/-- **The second periodic configuration**, for coprime `p` and `q`: besides a configuration `s` of
maximal perimeter there is a periodic configuration which is not obtained from `s` by a shift of the
index and a translation by a multiple of `ℓ`. -/
private theorem exists_forall_ne_configurationShift_of_isMaxOn (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
    (hmax : IsMaxOn (T.configurationPerimeter q) (closedBirkhoffConfigurations ℓ p q) s) :
    ∃ s', T.IsPeriodicConfiguration p q s' ∧ ∀ m n : ℤ, s' ≠ configurationShift ℓ m n s := by
  by_contra! hcon
  have : NeZero q := ⟨(hp.trans hpq).ne'⟩
  have hper := (mem_closedBirkhoffConfigurations.1 hs).1
  have hW (m n : ℤ) : T.configurationPerimeter q (configurationShift ℓ m n s) =
      T.configurationPerimeter q s := T.configurationPerimeter_configurationShift hper m n
  -- The shift of `s` by one index is another maximiser.
  have hne : configurationShift ℓ 1 0 s ≠ s := fun h => by
    have h₀ := (mem_birkhoffConfigurations.1
      (T.mem_birkhoffConfigurations_of_isMaxOn hp hpq hs hmax)).2 0
    have h' := congrFun h 0
    rw [configurationShift_apply, Int.cast_zero, zero_mul, add_zero] at h'
    exact h₀.1.ne' h'
  obtain ⟨r, hr, hlt⟩ := T.exists_isPeriodicConfiguration_lt hp hpq hs
    (configurationShift_mem_closedBirkhoffConfigurations 1 0 hs) hmax
    (T.eventually_eq_toCoords_of_isMaxOn hp hpq hc hs hmax hcon) (hW 1 0) hne
  obtain ⟨m, n, rfl⟩ := hcon r hr
  exact hlt.ne (hW m n)

/-- **Birkhoff's theorem: two periodic orbits of every type.** For integers `0 < p < q`, not
necessarily coprime, every convex table has two periodic configurations of type `(p, q)` which are
not related by a shift of the index and a translation by a multiple of `ℓ`. -/
theorem exists_two_periodic_orbits (hp : 0 < p) (hpq : p < q) :
    ∃ s s' : ℤ → ℝ, T.IsPeriodicConfiguration p q s ∧ T.IsPeriodicConfiguration p q s' ∧
      ∀ m n : ℤ, ∃ j : ℤ, s' j ≠ s (j + m) + n * ℓ := by
  have hd : 0 < p.gcd q := Nat.gcd_pos_of_pos_left q hp
  have hp' : p.gcd q * (p / p.gcd q) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hq' : p.gcd q * (q / p.gcd q) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have h₀ : 0 < p / p.gcd q := Nat.div_pos (Nat.gcd_le_left q hp) hd
  have hlt : p / p.gcd q < q / p.gcd q :=
    Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right p q) hpq
  obtain ⟨s, hs, hmax⟩ := T.exists_isMaxOn_configurationPerimeter h₀ hlt
  obtain ⟨s', hs', hne⟩ := T.exists_forall_ne_configurationShift_of_isMaxOn h₀ hlt
    (Nat.coprime_div_gcd_div_gcd hd) hs hmax
  have hs := T.isPeriodicConfiguration_of_isMaxOn h₀ hlt hs hmax
  refine ⟨s, s', ?_, ?_, fun m n => ?_⟩
  · simpa only [hp', hq'] using hs.mul hd
  · simpa only [hp', hq'] using hs'.mul hd
  · by_contra! h
    exact hne m n (funext fun j => (h j).trans (configurationShift_apply m n s j).symm)

/-- For `0 < p < q` and every sequence `s`, for instance a periodic configuration of maximal
perimeter, every convex table has a periodic configuration of type `(p, q)` which is not obtained
from `s` by a shift of the index and a translation by a multiple of `ℓ`. -/
theorem exists_isPeriodicConfiguration_forall_ne_configurationShift (hp : 0 < p) (hpq : p < q)
    (s : ℤ → ℝ) :
    ∃ s', T.IsPeriodicConfiguration p q s' ∧ ∀ m n : ℤ, s' ≠ configurationShift ℓ m n s := by
  by_contra! hcon
  obtain ⟨r, r', hr, hr', hne⟩ := T.exists_two_periodic_orbits hp hpq
  obtain ⟨a, b, rfl⟩ := hcon r hr
  obtain ⟨a', b', rfl⟩ := hcon r' hr'
  obtain ⟨j, hj⟩ := hne (a' - a) (b' - b)
  refine hj ?_
  simp only [configurationShift_apply]
  push_cast
  rw [show j + (a' - a) + a = j + a' by ring]
  ring

/-- **Two periodic billiard orbits of every coprime type.** For coprime `0 < p < q`, the billiard
map of every convex table has two points of least period `q` in the open phase cylinder, with
disjoint orbits, both winding `p` times around the table: `F^q(x) = x + (p ℓ, 0)` for lifts `x`. -/
theorem exists_two_minimalPeriod_billiardMap_eq (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) :
    ∃ x x' : ℝ × ℝ, (x.2 ∈ Ioo 0 Real.pi ∧ x'.2 ∈ Ioo 0 Real.pi) ∧
      (T.billiardLift^[q] x = x + (p * ℓ, 0) ∧ T.billiardLift^[q] x' = x' + (p * ℓ, 0)) ∧
      (minimalPeriod T.billiardMap ((x.1 : AddCircle ℓ), x.2) = q ∧
        minimalPeriod T.billiardMap ((x'.1 : AddCircle ℓ), x'.2) = q) ∧
      ∀ m n : ℕ, T.billiardMap^[m] ((x.1 : AddCircle ℓ), x.2) ≠
        T.billiardMap^[n] ((x'.1 : AddCircle ℓ), x'.2) := by
  obtain ⟨s, s', hs, hs', hne⟩ := T.exists_two_periodic_orbits hp hpq
  have hphase (s : ℤ → ℝ) : (((T.configurationState s 0).1 : AddCircle ℓ),
      (T.configurationState s 0).2) = T.configurationPhase s 0 := by
    rw [configurationState_def, configurationPhase_def]
  refine ⟨T.configurationState s 0, T.configurationState s' 0, ?_,
    ⟨hs.iterate_billiardLift_configurationState_period 0,
      hs'.iterate_billiardLift_configurationState_period 0⟩, ?_, fun m n h => ?_⟩
  · simp only [configurationState_def]
    exact ⟨T.chordAngle_mem_Ioo _ _, T.chordAngle_mem_Ioo _ _⟩
  · rw [hphase, hphase]
    exact ⟨hs.minimalPeriod_billiardMap hc 0, hs'.minimalPeriod_billiardMap hc 0⟩
  · -- Two orbits with a common point are related by a shift and a translation.
    rw [hphase, hphase, hs.iterate_billiardMap_configurationPhase,
      hs'.iterate_billiardMap_configurationPhase, zero_add, zero_add] at h
    obtain ⟨b, hb⟩ := hs.exists_configurationShift_eq (hs'.configurationShift n 0) (m := m) (by
      rw [h, configurationPhase_configurationShift, zero_add])
    obtain ⟨j, hj⟩ := hne (m - n) b
    refine hj ?_
    have h' := congrFun hb (j - n)
    simp only [configurationShift_apply, Int.cast_zero, zero_mul, add_zero, sub_add_cancel] at h'
    rw [← h', sub_add_eq_add_sub, add_sub_assoc]

end ConvexTable

end TauCeti
