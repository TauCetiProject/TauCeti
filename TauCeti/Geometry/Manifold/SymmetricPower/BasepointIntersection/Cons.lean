/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Number
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.MovingPoints
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence

/-!
# The basepoint multiplicity of a curve with one moving point

Let `α` be a Hausdorff complex curve, `s` an unordered `n`-tuple of points of `α` and
`g : ℂ → α` a holomorphic curve. The curve `t ↦ g t ::ₛ s` in `Sym α (n + 1)` moves one point
and keeps the others fixed at `s`. This is the shape of the holomorphic disc of an embedded bigon
in a Heegaard diagram (`TauCeti.exists_contMDiffOn_bijOn_cons_image_strip`), whose constant
coordinates are intersection points of the remaining attaching curves. More generally, the curve
`t ↦ (replicate k (g t)).append s` in `Sym α (k + n)` moves `k` coinciding points together. On the
symmetric powers of the Riemann sphere these curves, with `g` the inclusion of `ℂ`, are the spheres
whose classes generate `π₂` (`Sym.pi2MulEquivInt_symm_ofAdd_one`) and, in positive total degree
`k + n ≠ 0`, represent `k` times the generator
(`Sym.pi2MulEquivInt_map_riemannSphereSquare_of_append_replicate`).

For a point `z` outside `s`, such as a basepoint off the attaching curves, the curve meets the
basepoint divisor `V_z` exactly when `g` passes through `z`, and, where `g` is not constant, it
does so to the local multiplicity of `g` (`TauCeti.basepointIntersectionOrder_cons_left`): the
order to which `g` meets `z`, read in any holomorphic chart of `α` at `z`. With `k` coinciding
points the order is `k` times as large (`TauCeti.basepointIntersectionOrder_replicate_append`).
Summing, the multiplicity `n_z` of `t ↦ g t ::ₛ s` on a parameter domain `U` counts the preimages
of `z` under `g` in `U` with their multiplicities (`TauCeti.basepointIntersectionNumber_cons_left`).
For an injective `g` it is `1` if `z ∈ g '' U` and `0` otherwise
(`TauCeti.basepointIntersectionNumber_cons_left_eq_one`,
`TauCeti.basepointIntersectionNumber_cons_left_eq_zero`), and `k` and `0` for `k` coinciding
points. So the domain of such a disc, read through its basepoint multiplicities, is the image of
`g` with multiplicity one, or `k`.

## Main declarations

* `TauCeti.basepointIntersectionOrder_cons_left`: the intersection order of `t ↦ g t ::ₛ s` with
  `V_z` at a parameter `w` with `g w = z ∉ s`, for `g` not constant near `w`, is the local
  multiplicity of `g` at `w`.
* `TauCeti.basepointIntersectionNumber_cons_left`: the intersection number on `U` is the sum of
  the local multiplicities of `g` over the preimages of `z` in `U`.
* `TauCeti.basepointIntersectionNumber_cons_left_eq_one` and
  `TauCeti.basepointIntersectionNumber_cons_left_eq_zero`: for `g` injective on `U`, it is the
  indicator of `g '' U` at `z`; the vanishing for `z ∉ g '' U` needs no injectivity.
* `TauCeti.basepointIntersectionOrder_replicate_append`,
  `TauCeti.basepointIntersectionNumber_replicate_append`,
  `TauCeti.basepointIntersectionNumber_replicate_append_eq` and
  `TauCeti.basepointIntersectionNumber_replicate_append_eq_zero`: the same for the curve
  `t ↦ (replicate k (g t)).append s`, with every intersection order multiplied by `k`.

## Implementation notes

Both curves are tuples of moving points, of which `k` move along `g` and the others stay at the
points of `s`, so the order is a case of the formula for such tuples
(`TauCeti.basepointIntersectionOrder_eq_sum_localMultiplicity`). They have the form `t ↦ F (g t)`
for a map `F : α → Sym α N` with `F a = replicate k a + s` as multisets, and the computation is
done once in that form.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2 (the multiplicity `n_z` and the
  domain of a Whitney disc).
* S. Sarkar and J. Wang, *An algorithmic way to compute Heegaard Floer homologies*,
  Ann. of Math. **171** (2010), 1213–1236, §3 (empty embedded bigons and rectangles).
-/

public section

open Filter IsManifold Set
open scoped Manifold Topology

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] {n : ℕ}
  {z : α} {s : Sym α n} {g : ℂ → α} {w : ℂ}

/-! ### Curves `t ↦ F (g t)` with `F a = replicate k a + s` -/

section Moving

variable {N k : ℕ} {F : α → Sym α N}

omit [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] in
/-- A tuple `F a` consisting of `k` copies of `a` and the points of a tuple `s` not containing `z`
contains `z` only if `a = z`. -/
private theorem eq_of_mem_basepointDivisor_of_coe_eq
    (hF : ∀ a, (F a : Multiset α) = Multiset.replicate k a + s) (hzs : z ∉ s) {a : α}
    (h : F a ∈ Sym.basepointDivisor z) : a = z := by
  rw [Sym.mem_basepointDivisor, ← Sym.mem_coe, hF, Multiset.mem_add, Sym.mem_coe] at h
  exact (Multiset.eq_of_mem_replicate (h.resolve_right hzs)).symm

variable [IsManifold 𝓘(ℂ) 1 α]

/-- The intersection order of `t ↦ F (g t)` with `V_z` at a parameter `w` with `g w = z ∉ s`, for
`g` holomorphic and not constant near `w`, is `k` times the local multiplicity of `g` at `w`. -/
private theorem basepointIntersectionOrder_comp_eq
    (hF : ∀ a, (F a : Multiset α) = Multiset.replicate k a + s)
    (hzs : z ∉ s) (hgw : g w = z) (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t)
    (hne : ¬EventuallyConst g (𝓝 w)) :
    basepointIntersectionOrder z (fun t => F (g t)) w =
      k * RiemannSurface.localMultiplicity g w := by
  classical
  obtain rfl : N = k + n := by simpa using congrArg Multiset.card (hF z)
  obtain ⟨p, rfl⟩ := Sym.ofFn_surjective s
  -- `F (g t)` is the tuple of `k` points moving along `g` and of the fixed points `p i`
  have hFg (t : ℂ) : F (g t) = Sym.ofFn fun i =>
      Fin.append (fun _ : Fin k => g) (fun i _ => p i) i t := by
    have happ : (fun i => Fin.append (fun _ : Fin k => g) (fun i _ => p i) i t) =
        Fin.append (fun _ : Fin k => g t) p := by
      ext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    apply Sym.coe_injective
    rw [happ, hF, Sym.coe_ofFn, Sym.coe_ofFn, List.ofFn_fin_append, List.ofFn_const,
      ← Multiset.coe_add, Multiset.coe_replicate]
  have hp (i : Fin n) : p i ≠ z := fun h => hzs (Sym.mem_ofFn.2 ⟨i, h⟩)
  rw [basepointIntersectionOrder_eq_sum_localMultiplicity (.of_forall hFg)
    (fun i => Fin.addCases (fun i => by simpa using hg)
      (fun i => by simpa using .of_forall fun _ => mdifferentiableAt_const) i)
    (fun i => Fin.addCases (fun i _ => by simpa using hne)
      (fun i h => absurd (by simpa using h) (hp i)) i),
    Finset.sum_filter, Fin.sum_univ_add]
  simp [hgw, hp]

/-- The basepoint intersection number of `t ↦ F (g t)` on an open set `U`, for `g` holomorphic on
`U` and constant near none of the preimages of `z ∉ s` in `U`, is the sum of `k` times the local
multiplicities of `g` over the preimages of `z` in `U`. -/
private theorem basepointIntersectionNumber_comp_eq
    (hF : ∀ a, (F a : Multiset α) = Multiset.replicate k a + s)
    {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s) (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U)
    (hne : ∀ t ∈ U, g t = z → ¬EventuallyConst g (𝓝 t)) :
    basepointIntersectionNumber z (fun t => F (g t)) U =
      ∑ᶠ t ∈ U ∩ g ⁻¹' {z}, (k * RiemannSurface.localMultiplicity g t : ℕ∞) := by
  rw [basepointIntersectionNumber_eq_of_subset (W := U ∩ g ⁻¹' {z}) inter_subset_left
      fun t ht hmem => ⟨ht, eq_of_mem_basepointDivisor_of_coe_eq hF hzs hmem⟩,
    basepointIntersectionNumber_def]
  exact finsum_mem_congr rfl fun t ht => basepointIntersectionOrder_comp_eq hF hzs ht.2
    (hg.eventually_mdifferentiableAt (hU.mem_nhds ht.1)) (hne t ht.1 ht.2)

/-- If `g` is holomorphic and injective on an open set `U` and passes through `z ∉ s` there, the
basepoint intersection number of `t ↦ F (g t)` on `U` is `k`. -/
private theorem basepointIntersectionNumber_comp_eq_of_injOn
    (hF : ∀ a, (F a : Multiset α) = Multiset.replicate k a + s)
    {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s) (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U)
    (hinj : InjOn g U) (hz : z ∈ g '' U) :
    basepointIntersectionNumber z (fun t => F (g t)) U = k := by
  obtain ⟨t₀, ht₀, rfl⟩ := hz
  have hg₀ : ∀ᶠ t in 𝓝 t₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t :=
    hg.eventually_mdifferentiableAt (hU.mem_nhds ht₀)
  have hmult : RiemannSurface.localMultiplicity g t₀ = 1 :=
    (RiemannSurface.localMultiplicity_eq_one_iff hg₀).2 ⟨U, hU.mem_nhds ht₀, hinj⟩
  have hne : ¬EventuallyConst g (𝓝 t₀) := fun h => by
    rw [← RiemannSurface.localMultiplicity_eq_zero_iff hg₀, hmult] at h
    exact one_ne_zero h
  rw [basepointIntersectionNumber_eq_of_subset (singleton_subset_iff.2 ht₀) fun t ht hmem =>
      hinj ht ht₀ (eq_of_mem_basepointDivisor_of_coe_eq hF hzs hmem),
    basepointIntersectionNumber_singleton,
    basepointIntersectionOrder_comp_eq hF hzs rfl hg₀ hne, hmult, Nat.cast_one, mul_one]

end Moving

/-! ### One moving point -/

section Cons

omit [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] in
/-- The tuple `a ::ₛ s` is one copy of `a` together with the points of `s`. -/
private theorem coe_cons_eq_replicate_one_add (a : α) :
    ((a ::ₛ s : Sym α (n + 1)) : Multiset α) = Multiset.replicate 1 a + s := by
  rw [Sym.coe_cons, Multiset.replicate_one, Multiset.singleton_add]

variable [IsManifold 𝓘(ℂ) 1 α]

/-- **The intersection order of a curve with one moving point.** Let `g : ℂ → α` be holomorphic
near `w` and not constant near `w`, with `g w = z`, and let `s` be an unordered tuple not
containing `z`. Then the curve `t ↦ g t ::ₛ s` meets the basepoint divisor `V_z` at `w` to the
local multiplicity of `g` at `w`. -/
theorem basepointIntersectionOrder_cons_left (hzs : z ∉ s) (hgw : g w = z)
    (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) (hne : ¬EventuallyConst g (𝓝 w)) :
    basepointIntersectionOrder z (fun t => g t ::ₛ s) w = RiemannSurface.localMultiplicity g w := by
  simpa using basepointIntersectionOrder_comp_eq coe_cons_eq_replicate_one_add hzs hgw hg hne

/-- **The basepoint multiplicity of a curve with one moving point.** Let `g` be holomorphic on an
open set `U ⊆ ℂ` and constant near none of the preimages of `z` in `U`, and let `s` be an
unordered tuple not containing `z`. Then the basepoint intersection number of
`t ↦ g t ::ₛ s` on `U` is the sum of the local multiplicities of `g` over the preimages of `z` in
`U`. -/
theorem basepointIntersectionNumber_cons_left {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U)
    (hne : ∀ t ∈ U, g t = z → ¬EventuallyConst g (𝓝 t)) :
    basepointIntersectionNumber z (fun t => g t ::ₛ s) U =
      ∑ᶠ t ∈ U ∩ g ⁻¹' {z}, (RiemannSurface.localMultiplicity g t : ℕ∞) := by
  simpa using basepointIntersectionNumber_comp_eq coe_cons_eq_replicate_one_add hU hzs hg hne

/-- **An injective curve with one moving point meets `V_z` once.** If `g` is holomorphic and
injective on an open set `U ⊆ ℂ` and passes through `z` there, and `s` is an unordered tuple not
containing `z`, then the basepoint intersection number of `t ↦ g t ::ₛ s` on `U` is `1`. -/
theorem basepointIntersectionNumber_cons_left_eq_one {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U) (hinj : InjOn g U) (hz : z ∈ g '' U) :
    basepointIntersectionNumber z (fun t => g t ::ₛ s) U = 1 := by
  simpa using
    basepointIntersectionNumber_comp_eq_of_injOn coe_cons_eq_replicate_one_add hU hzs hg hinj hz

omit [IsManifold 𝓘(ℂ) 1 α] in
/-- A curve with one moving point that misses `z`, and a fixed tuple not containing `z`, give a
curve which misses the basepoint divisor `V_z`: its basepoint intersection number on `U` is `0`
when `z ∉ g '' U`. -/
theorem basepointIntersectionNumber_cons_left_eq_zero {U : Set ℂ} (hzs : z ∉ s)
    (hz : z ∉ g '' U) :
    basepointIntersectionNumber z (fun t => g t ::ₛ s) U = 0 :=
  basepointIntersectionNumber_eq_zero_of_forall_notMem fun t ht hmem =>
    hz ⟨t, ht, Sym.eq_of_cons_mem_basepointDivisor hzs hmem⟩

end Cons

/-! ### Several coinciding moving points -/

section ReplicateAppend

variable {k : ℕ}

omit [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] in
/-- The tuple `(replicate k a).append s` is `k` copies of `a` together with the points of `s`. -/
private theorem coe_replicate_append (a : α) :
    (((Sym.replicate k a).append s : Sym α (k + n)) : Multiset α) =
      Multiset.replicate k a + s := by
  rw [Sym.coe_append, Sym.coe_replicate]

variable [IsManifold 𝓘(ℂ) 1 α]

/-- **The intersection order of a curve with `k` coinciding moving points.** Let `g : ℂ → α` be
holomorphic near `w` and not constant near `w`, with `g w = z`, and let `s` be an unordered tuple
not containing `z`. Then the curve `t ↦ (replicate k (g t)).append s`, which moves the point `g t`
with multiplicity `k`, meets the basepoint divisor `V_z` at `w` to `k` times the local multiplicity
of `g` at `w`. -/
theorem basepointIntersectionOrder_replicate_append (hzs : z ∉ s) (hgw : g w = z)
    (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) (hne : ¬EventuallyConst g (𝓝 w)) :
    basepointIntersectionOrder z (fun t => (Sym.replicate k (g t)).append s) w =
      k * RiemannSurface.localMultiplicity g w :=
  basepointIntersectionOrder_comp_eq coe_replicate_append hzs hgw hg hne

/-- **The basepoint multiplicity of a curve with `k` coinciding moving points.** Let `g` be
holomorphic on an open set `U ⊆ ℂ` and constant near none of the preimages of `z` in `U`, and let
`s` be an unordered tuple not containing `z`. Then the basepoint intersection number of
`t ↦ (replicate k (g t)).append s` on `U` is the sum of `k` times the local multiplicities of `g`
over the preimages of `z` in `U`. -/
theorem basepointIntersectionNumber_replicate_append {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U)
    (hne : ∀ t ∈ U, g t = z → ¬EventuallyConst g (𝓝 t)) :
    basepointIntersectionNumber z (fun t => (Sym.replicate k (g t)).append s) U =
      ∑ᶠ t ∈ U ∩ g ⁻¹' {z}, (k * RiemannSurface.localMultiplicity g t : ℕ∞) :=
  basepointIntersectionNumber_comp_eq coe_replicate_append hU hzs hg hne

/-- **An injective curve with `k` coinciding moving points meets `V_z` with multiplicity `k`.** If
`g` is holomorphic and injective on an open set `U ⊆ ℂ` and passes through `z` there, and `s` is an
unordered tuple not containing `z`, then the basepoint intersection number of
`t ↦ (replicate k (g t)).append s` on `U` is `k`. -/
theorem basepointIntersectionNumber_replicate_append_eq {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U) (hinj : InjOn g U) (hz : z ∈ g '' U) :
    basepointIntersectionNumber z (fun t => (Sym.replicate k (g t)).append s) U = k :=
  basepointIntersectionNumber_comp_eq_of_injOn coe_replicate_append hU hzs hg hinj hz

omit [IsManifold 𝓘(ℂ) 1 α] in
/-- A curve with `k` coinciding moving points that misses `z`, and a fixed tuple not containing
`z`, give a curve which misses the basepoint divisor `V_z`: its basepoint intersection number on
`U` is `0` when `z ∉ g '' U`. -/
theorem basepointIntersectionNumber_replicate_append_eq_zero {U : Set ℂ} (hzs : z ∉ s)
    (hz : z ∉ g '' U) :
    basepointIntersectionNumber z (fun t => (Sym.replicate k (g t)).append s) U = 0 :=
  basepointIntersectionNumber_eq_zero_of_forall_notMem fun t ht hmem =>
    hz ⟨t, ht, Sym.eq_of_replicate_append_mem_basepointDivisor hzs hmem⟩

end ReplicateAppend

end TauCeti

end
