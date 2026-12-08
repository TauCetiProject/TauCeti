/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CobordismDegree
public import TauCeti.LowDimTopology.Heegaard.Triple.Grading
public import TauCeti.LowDimTopology.Heegaard.Triple.Torus
import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Algebra.Group.AffineSequence

/-!
# The genus-one triple of a two-handle

Fix `p ≥ 1`. On the torus `ℝ² / ℤ²` let `α` be the line `y = 0` oriented by increasing `x`, `β`
the line `x = -1 / (2p)` oriented by decreasing `y`, and `γ` the closed curve `t ↦ (t, -p t)`
oriented by increasing `t`. Then `α` meets `β` once, at `x = (-1 / (2p), 0)`, `β` meets `γ` once,
at `y = (-1 / (2p), 1 / 2)`, and `α` meets `γ` in the `p` points `w_m = (m / p, 0)`. So `(α, β)` and
`(β, γ)` are diagrams of `S³`, and `(α, γ)` is a genus-one diagram of a lens space with `p`
generators, one in each of its spin^c structures. The triple diagram `(T², α, β, γ)` presents the
cobordism obtained by attaching a two-handle to `S³ × [0, 1]` along an unknot; its four-manifold
`X_{αβγ}` with the `S³` end `(β, γ)` filled in is the two-handle cobordism `W` from the first `S³`
to the lens space. This file computes the triangle domains, the triply periodic domains, Sarkar's
Maslov indices and the grading shifts of this triple, and compares the shifts with the degree
`(c₁(𝔰)² - 2 χ(W) - 3 σ(W)) / 4` of the cobordism maps (`LinearMap.cobordismDegree`). This is the
two-handle model from which Ozsváth and Szabó normalize the absolute grading.

**The incidence data.** Along `α` the points are `x, w_0, …, w_{p-1}`, and along `γ` they are
`y, w_0, …, w_{p-1}`. The three curves cut the torus into `p + 2` discs, labelled `0, …, p + 1`
so that the `α`-arc starting at the `s`-th point of `α` has the region `s` on its left and the
region `s + 1` on its right. The regions `0` and `p + 1` are the small triangles with corners
`x, w_0, y` and `w_{p-1}, x, y` that `β` cuts off the strips between consecutive arcs of `γ`, and
the regions `1, …, p` are these strips, the regions `1` and `p` without the triangles. The
basepoint lies in the region `1`.
`TauCeti.HeegaardTripleRegionSystem.twoHandleTriple p` records this data; for `p = 1` the three
curves are, up to translation, the three lines of `TauCeti.HeegaardTripleRegionSystem.torusTriple`,
with `β` and `γ` oriented the other way and the regions labelled differently.
As for the other region systems, the identification of the labels with the complementary regions
of the three curves is geometric and is not formalized here.

**Triangle domains.** A domain `D : Fin (p + 2) → ℤ` is a triangle domain with corners `x`, `y`,
`w_i` exactly when its second differences `D(t) - 2 D(t + 1) + D(t + 2)`, `t < p`, vanish except
for the value `1` at `t = i`; equivalently
`D(t) = D(0) + σ t + max(0, t - i - 1)` with `σ = D(1) - D(0)`
(`TauCeti.HeegaardTripleRegionSystem.isTriangleDomain_twoHandleTriple_iff`). So the triangle
classes at `w_i` are the translates of one of them by the whole torus and by the triply periodic
domain `P₀(t) = t - 1`, which generates all triply periodic domains
(`TauCeti.HeegaardTripleRegionSystem.triplyPeriodicDomains_twoHandleTriple`); `∂P₀ = α + p β - γ`
caps off to the core of the two-handle. The nonnegative ones avoiding the basepoint are
`T_i(t) = max(0, t - i - 1)`, the region `p + 1` for `i = p - 1`, and for `i = 0` also the region
`0` (`TauCeti.HeegaardTripleRegionSystem.isTriangleDomain_twoHandleTriple_and_nonneg_iff`).

**Maslov index and grading shift.** With all regions discs, Sarkar's Maslov index of a triangle
domain at `w_i` is `2 D(0) - p σ² + (2 i + 2 - p) σ`
(`TauCeti.HeegaardTripleRegionSystem.maslovIndex_twoHandleTriple`); in particular the nonnegative
triangle domains avoiding the basepoint have Maslov index zero
(`TauCeti.HeegaardTripleRegionSystem.maslovIndex_twoHandleTriple_eq_zero`). The basepoint
multiplicity of `D` is `D(1)`, so the grading shift for gradings `gr` of the three diagrams is
`gr(w_i) - gr(x) - gr(y) - p σ² + (2 i - p) σ`. Completing the square, with
`k = 2 p σ + p - 2 i`, this is

`gr(w_i) - gr(x) - gr(y) - (p - (p - 2 i)²) / (4 p) + (p - k²) / (4 p)`,

and `(p - k²) / (4 p)` is the degree `(c² - 2 χ - 3 σ) / 4` of a cobordism with Euler characteristic
`1` and intersection form `⟨-p⟩`, whose first Chern class takes the value `k` on the generator of
`H₂` (`LinearMap.cobordismDegree_neg_mul_smul_one`): the two-handle cobordism along an unknot of
framing `-p`. The value `k` is odd exactly when `p` is, as the value of a characteristic class must
be, and adding `P₀` changes it by `2 p` and the shift by `-k - p`, as twisting by the core class
changes the degree (`LinearMap.cobordismDegree_add_two_smul`). That `k` is, up to the sign fixed by
an orientation of the core, the value of the first Chern class of the spin^c structure of the
triangle class is the geometric content of this identification and is not formalized here. Hence
every grading shift at `w_i` is the cobordism degree of its class exactly when
`gr(w_i) = gr(x) + gr(y) + (p - (p - 2 i)²) / (4 p)`
(`TauCeti.HeegaardTripleRegionSystem.forall_gradingShift_twoHandleTriple_eq_cobordismDegree_iff`).
With the two copies of `S³` in degree `0`, this assigns `w_i` the degree `(p - (p - 2 i)²) / (4 p)`.
These are the correction terms of the lens space bounding the two-handle of framing `-p` given by
Ozsváth and Szabó's recursion (Proposition 4.8 with `q = 1`), and the lattice correction terms
`(p - k₀²) / (4 p)` of the one-vertex plumbing of weight `-p` at `k₀ = p - 2 i`
(`TauCeti.oneVertexPlumbing_latticeCorrectionTerm`).

## Main definitions

In the namespace `TauCeti.HeegaardTripleRegionSystem`:

* `twoHandleTriple p`: the incidence data of the triple.
* `twoHandleGenerator p i`: the generator of `(α, γ)` at the point `w_i`.

## Main results

In the namespace `TauCeti.HeegaardTripleRegionSystem`:

* `isTriangleDomain_twoHandleTriple_iff`: the triangle domains with corners `x`, `y`, `w_i`.
* `triplyPeriodicDomains_twoHandleTriple`: the triply periodic domains are the multiples of `P₀`.
* `isTriangleDomain_twoHandleTriple_and_nonneg_iff`: the nonnegative
  triangle domains at `w_i` avoiding the basepoint.
* `maslovIndex_twoHandleTriple`: Sarkar's Maslov index of the triangle domains, and
  `maslovIndex_twoHandleTriple_eq_zero`: it vanishes on the nonnegative ones avoiding the basepoint.
* `gradingShift_twoHandleTriple`: the grading shift, and
  `gradingShift_twoHandleTriple_eq_cobordismDegree_add`: the grading shift as a cobordism degree.
* `forall_gradingShift_twoHandleTriple_eq_cobordismDegree_iff`: the grading of `w_i` for which all
  shifts at `w_i` are cobordism degrees.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic triangles and invariants for smooth four-manifolds*,
  Adv. Math. **202** (2006), [arXiv:math/0110169](https://arxiv.org/abs/math/0110169), §7
  (absolute gradings fixed by the degree of the maps of two-handle cobordisms, Theorem 7.1).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. **173** (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), Proposition 4.8 (the correction terms
  of lens spaces, computed from the two-handle cobordisms between them).
* S. Sarkar, *Maslov index formulas for Whitney n-gons*, J. Symplectic Geom. **9** (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673) (the Maslov index of triangle domains).
-/

public section

open Finset

namespace TauCeti

namespace HeegaardTripleRegionSystem

variable (p : ℕ)

/-- The intersection data of two closed curves meeting in `p` points. -/
private def twoHandleIntersection : HeegaardIntersectionSystem 1 (Fin p) where
  pointFintype := inferInstance
  alpha _ := 0
  beta _ := 0

/-- The points of `α` (or of `γ`) of the two-handle triple in their order along the curve: the
point of `α ∩ β` (or of `β ∩ γ`) first, then the points `w_0, …, w_{p-1}` of `α ∩ γ`. -/
private def twoHandlePointEquiv : Fin (p + 1) ≃ Unit ⊕ Fin p where
  toFun := Fin.cases (.inl ()) .inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv s := by cases s using Fin.cases <;> rfl
  right_inv := by rintro (⟨⟩ | m) <;> rfl

/-- The next point along `α` (or along `γ`). -/
private def twoHandleNext : Equiv.Perm (Unit ⊕ Fin p) :=
  (twoHandlePointEquiv p).permCongr (finRotate (p + 1))

/-- All points of `α` (or of `γ`) lie in one cycle of the successor map. -/
private theorem sameCycle_twoHandleNext (a b : Unit ⊕ Fin p) :
    (twoHandleNext p).SameCycle a b := by
  obtain ⟨i, hi⟩ : (finRotate (p + 1)).SameCycle ((twoHandlePointEquiv p).symm a)
      ((twoHandlePointEquiv p).symm b) := by
    rcases p with _ | n
    · exact ⟨0, Fin.ext (by omega)⟩
    · exact isCycle_finRotate.sameCycle
        (Equiv.Perm.mem_support.mp (by simp [support_finRotate]))
        (Equiv.Perm.mem_support.mp (by simp [support_finRotate]))
  refine ⟨i, ?_⟩
  rw [twoHandleNext, ← Equiv.permCongrHom_coe, ← map_zpow, Equiv.permCongrHom_coe,
    Equiv.permCongr_apply, hi, Equiv.apply_symm_apply]

@[simp]
private theorem twoHandlePointEquiv_symm_inl :
    (twoHandlePointEquiv p).symm (.inl ()) = 0 :=
  rfl

@[simp]
private theorem twoHandlePointEquiv_symm_inr (m : Fin p) :
    (twoHandlePointEquiv p).symm (.inr m) = m.succ :=
  rfl

@[simp]
private theorem twoHandleNext_symm_inl :
    (twoHandleNext p).symm (.inl ()) = twoHandlePointEquiv p (Fin.last p) := by
  rw [Equiv.symm_apply_eq, twoHandleNext, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    finRotate_last]
  rfl

@[simp]
private theorem twoHandleNext_symm_inr (m : Fin p) :
    (twoHandleNext p).symm (.inr m) = twoHandlePointEquiv p m.castSucc := by
  have h : finRotate (p + 1) m.castSucc = m.succ :=
    Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last m).ne]; simp)
  rw [Equiv.symm_apply_eq, twoHandleNext, Equiv.permCongr_apply, Equiv.symm_apply_apply, h]
  rfl

/-- The incidence data of the lines `α : y = 0` and `β : x = -1 / (2p)` and the curve
`γ : t ↦ (t, -p t)` on the torus, with the regions labelled `0, …, p + 1` so that the `α`-arc
starting at the `s`-th point of `α` (in the order `x, w_0, …, w_{p-1}`) has the region `s` on its
left and the region `s + 1` on its right, and the `γ`-arc starting at the `s`-th point of `γ` (in
the order `y, w_0, …, w_{p-1}`) has the region `s + 1` on its left and the region `s` on its right.
The `β`-arc from `x` to `y` separates the regions `1` and `p + 1`, the one from `y` to `x` the
regions `0` and `p`. The basepoint lies in the region `1`. -/
def twoHandleTriple : HeegaardTripleRegionSystem 1 Unit Unit (Fin p) (Fin (p + 2)) Unit where
  alphaBeta := torusIntersection
  betaGamma := torusIntersection
  alphaGamma := twoHandleIntersection p
  alphaNext := twoHandleNext p
  alphaNext_isCycleOn := isCycleOn_fiber_of_forall_sameCycle (sameCycle_twoHandleNext p) _
  betaNext := Equiv.swap (.inl ()) (.inr ())
  betaNext_isCycleOn := isCycleOn_swap_fiber (by rintro (⟨⟩ | ⟨⟩) <;> simp) _
  gammaNext := twoHandleNext p
  gammaNext_isCycleOn := isCycleOn_fiber_of_forall_sameCycle (sameCycle_twoHandleNext p) _
  alphaLeft a := ((twoHandlePointEquiv p).symm a).castSucc
  alphaRight a := ((twoHandlePointEquiv p).symm a).succ
  betaLeft := Sum.elim (fun _ => 1) (fun _ => 0)
  betaRight := Sum.elim (fun _ => Fin.last (p + 1)) (fun _ => (Fin.last p).castSucc)
  gammaLeft a := ((twoHandlePointEquiv p).symm a).succ
  gammaRight a := ((twoHandlePointEquiv p).symm a).castSucc
  crossing_alphaBeta := fun ⟨⟩ => HeegaardRegionSystem.isCrossingCompatible_iff.mpr <|
    .inr ⟨by simp, by simp, by simp, by simp⟩
  crossing_betaGamma := fun ⟨⟩ => HeegaardRegionSystem.isCrossingCompatible_iff.mpr <|
    .inl ⟨by simp, by simp, by simp, by simp⟩
  crossing_alphaGamma m := HeegaardRegionSystem.isCrossingCompatible_iff.mpr <|
    .inr ⟨by simp, by simp only [twoHandleNext_symm_inr, Equiv.symm_apply_apply,
      twoHandlePointEquiv_symm_inr]; exact Fin.succ_castSucc m, by simp, by simp⟩
  basepoint _ := 1

/-- The basepoint of `twoHandleTriple p` lies in the region `1`. -/
@[simp]
theorem twoHandleTriple_basepoint (z : Unit) : (twoHandleTriple p).basepoint z = 1 := by
  simp [twoHandleTriple]

/-- The generator of the diagram `(α, γ)` of `twoHandleTriple p` at the point `w_i`. -/
def twoHandleGenerator (i : Fin p) : (twoHandleTriple p).alphaGamma.Generator :=
  (twoHandleIntersection p).generatorOf 1 (fun _ => i) (fun _ => Subsingleton.elim _ _)
    (fun _ => Subsingleton.elim _ _)

/-- The generator at `w_i` chooses the point `w_i`. -/
@[simp]
theorem coe_twoHandleGenerator_snd (i : Fin p) (j : Fin 1) :
    ((twoHandleGenerator p i).2 j : Fin p) = i := by
  simp [twoHandleGenerator]

/-- The `0`-chain of the generator at `w_i` is the point `w_i`. -/
@[simp]
theorem generatorChain_twoHandleGenerator (i : Fin p) :
    (twoHandleTriple p).alphaGamma.generatorChain (twoHandleGenerator p i) = Pi.single i 1 := by
  funext j
  simp [HeegaardIntersectionSystem.generatorChain_apply, Pi.single_apply, eq_comm]

/-- The generators of the diagram `(α, γ)` of `twoHandleTriple p` are indexed by the points of
`α ∩ γ`. -/
theorem twoHandleGenerator_bijective : Function.Bijective (twoHandleGenerator p) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun w => w.2 0, fun _ => by simp, fun w => ?_⟩
  refine HeegaardIntersectionSystem.point_injective _ (funext fun i => ?_)
  simp [Subsingleton.elim i 0]

variable {p}

section Boundary

variable (D : Fin (p + 2) → ℤ)

private theorem alphaArcBoundary_inl (u : Unit) :
    (twoHandleTriple p).alphaArcBoundary ((twoHandleTriple p).alphaBoundary D) (.inl u) =
      D (Fin.last p).castSucc - D (Fin.last (p + 1)) - (D 0 - D 1) := by
  cases u
  simp [twoHandleTriple]

private theorem alphaArcBoundary_inr (m : Fin p) :
    (twoHandleTriple p).alphaArcBoundary ((twoHandleTriple p).alphaBoundary D) (.inr m) =
      D m.castSucc.castSucc - 2 * D m.castSucc.succ + D m.succ.succ := by
  simp [twoHandleTriple]
  ring

private theorem betaArcBoundary_inl (u : Unit) :
    (twoHandleTriple p).betaArcBoundary ((twoHandleTriple p).betaBoundary D) (.inl u) =
      D 0 - D (Fin.last p).castSucc - (D 1 - D (Fin.last (p + 1))) := by
  cases u
  simp [twoHandleTriple]

private theorem betaArcBoundary_inr (u : Unit) :
    (twoHandleTriple p).betaArcBoundary ((twoHandleTriple p).betaBoundary D) (.inr u) =
      D 1 - D (Fin.last (p + 1)) - (D 0 - D (Fin.last p).castSucc) := by
  cases u
  simp [twoHandleTriple]

private theorem gammaArcBoundary_inl (u : Unit) :
    (twoHandleTriple p).gammaArcBoundary ((twoHandleTriple p).gammaBoundary D) (.inl u) =
      D (Fin.last (p + 1)) - D (Fin.last p).castSucc - (D 1 - D 0) := by
  cases u
  simp [twoHandleTriple]

private theorem gammaArcBoundary_inr (m : Fin p) :
    (twoHandleTriple p).gammaArcBoundary ((twoHandleTriple p).gammaBoundary D) (.inr m) =
      -(D m.castSucc.castSucc - 2 * D m.castSucc.succ + D m.succ.succ) := by
  simp [twoHandleTriple]
  ring

end Boundary

section Domain

variable (x : (twoHandleTriple p).alphaBeta.Generator) (y : (twoHandleTriple p).betaGamma.Generator)

@[simp] private theorem generatorChain_alphaBeta :
    (twoHandleTriple p).alphaBeta.generatorChain x = 1 :=
  generatorChain_torusIntersection x

@[simp] private theorem generatorChain_betaGamma :
    (twoHandleTriple p).betaGamma.generatorChain y = 1 :=
  generatorChain_torusIntersection y

/-- The second difference `D(t) - 2 D(t + 1) + D(t + 2)` of a domain at `t < p`. -/
private def secondDiff (D : Fin (p + 2) → ℤ) (m : Fin p) : ℤ :=
  D m.castSucc.castSucc - 2 * D m.castSucc.succ + D m.succ.succ

/-- A domain is determined by its multiplicities in the regions `0` and `1` and its second
differences: their difference has vanishing second differences, so it is affine
(`TauCeti.eq_add_nsmul_sub_of_add_eq_two_nsmul`), and it vanishes at `0` and `1`. -/
private theorem eq_of_secondDiff_eq {D E : Fin (p + 2) → ℤ} (h0 : D 0 = E 0) (h1 : D 1 = E 1)
    (h : ∀ m, secondDiff D m = secondDiff E m) : D = E := by
  let f : ℕ → ℤ := fun t => if ht : t < p + 2 then D ⟨t, ht⟩ - E ⟨t, ht⟩ else 0
  have hf (t : ℕ) (ht : t < p + 2) : f t = D ⟨t, ht⟩ - E ⟨t, ht⟩ := dite_eq_left ht
  have hf₀ : f 0 = 0 := by rw [hf 0 (by omega), Fin.zero_eta, h0, sub_self]
  have hf₁ : f 1 = 0 := by rw [hf 1 (by omega), Fin.mk_one, h1, sub_self]
  have key := eq_add_nsmul_sub_of_add_eq_two_nsmul (f := f) (N := p + 2) fun t ht => by
    have := h ⟨t, by omega⟩
    simp only [secondDiff, Fin.castSucc_mk, Fin.succ_mk] at this
    rw [hf t (by omega), hf (t + 2) ht, hf (t + 1) (by omega), nsmul_eq_mul]
    push_cast
    linarith
  funext ⟨t, ht⟩
  have := key t ht
  rw [hf₀, hf₁, hf t ht] at this
  simpa [sub_eq_zero] using this

private theorem isTriangleDomain_twoHandleTriple_iff_secondDiff (i : Fin p)
    (D : Fin (p + 2) → ℤ) :
    (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D ↔
      D 0 + D (Fin.last (p + 1)) - D 1 - D (Fin.last p).castSucc = 1 ∧
        ∀ m, secondDiff D m = if m = i then 1 else 0 := by
  simp only [isTriangleDomain_iff, funext_iff, Sum.forall, alphaArcBoundary_inl,
    alphaArcBoundary_inr, betaArcBoundary_inl, betaArcBoundary_inr, gammaArcBoundary_inl,
    gammaArcBoundary_inr, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.one_apply,
    generatorChain_twoHandleGenerator, generatorChain_alphaBeta, generatorChain_betaGamma,
    Pi.single_apply, secondDiff, forall_const, neg_inj]
  constructor
  · rintro ⟨⟨-, h⟩, ⟨h₀, -⟩, -⟩
    exact ⟨by linarith, h⟩
  · rintro ⟨h₀, h⟩
    exact ⟨⟨by linarith, h⟩, ⟨by linarith, by linarith⟩, by linarith, h⟩

/-- The second differences of `t ↦ a + σ t + max(0, t - i - 1)` vanish except for `1` at `t = i`. -/
private theorem secondDiff_closedForm (a σ : ℤ) (i m : Fin p) :
    secondDiff (fun t : Fin (p + 2) => a + σ * (t : ℕ) + max 0 ((t : ℕ) - (i : ℤ) - 1)) m =
      if m = i then 1 else 0 := by
  have key : max 0 ((m : ℤ) - i - 1) - 2 * max 0 ((m : ℤ) + 1 - i - 1) +
      max 0 ((m : ℤ) + 1 + 1 - i - 1) = if m = i then 1 else 0 := by
    split_ifs with h
    · subst h; omega
    · have : (m : ℕ) ≠ i := fun h' => h (Fin.ext h')
      omega
  simp only [secondDiff, Fin.val_castSucc, Fin.val_succ]
  push_cast
  linear_combination key

/-- **Triangle domains.** A domain of `twoHandleTriple p` is a triangle domain with corners `x`,
`y`, `w_i` exactly when `D(t) = D(0) + σ t + max(0, t - i - 1)` for every region `t`, where
`σ = D(1) - D(0)`. -/
theorem isTriangleDomain_twoHandleTriple_iff (i : Fin p) (D : Fin (p + 2) → ℤ) :
    (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D ↔
      ∀ t : Fin (p + 2), D t = D 0 + (D 1 - D 0) * (t : ℕ) + max 0 ((t : ℕ) - (i : ℤ) - 1) := by
  rw [isTriangleDomain_twoHandleTriple_iff_secondDiff]
  set E : Fin (p + 2) → ℤ := fun t => D 0 + (D 1 - D 0) * (t : ℕ) + max 0 ((t : ℕ) - (i : ℤ) - 1)
  constructor
  · rintro ⟨-, h⟩
    have hE := eq_of_secondDiff_eq (D := D) (E := E) (by simp [E]) (by simp [E])
      fun m => by rw [h, secondDiff_closedForm]
    exact fun t => congrFun hE t
  · intro h
    have hD : D = E := funext h
    refine ⟨?_, fun m => by rw [hD, secondDiff_closedForm]⟩
    have hi := i.isLt
    rw [hD]
    simp only [E, Fin.val_zero, Fin.val_one, Fin.val_last, Fin.val_castSucc]
    push_cast
    have h₀ : max 0 (0 - (i : ℤ) - 1) = 0 := by omega
    have h₁ : max 0 (1 - (i : ℤ) - 1) = 0 := by omega
    have h₂ : max 0 ((p : ℤ) - i - 1) = p - i - 1 := by omega
    have h₃ : max 0 ((p : ℤ) + 1 - i - 1) = p - i := by omega
    rw [h₀, h₁, h₂, h₃]
    ring

/-- The nonnegative triangle domains with corners `x`, `y`, `w_i` avoiding the basepoint, which lies
in the region `1`, so that `D(1) = 0`: the domain `T_i(t) = max(0, t - i - 1)`, and for `i = 0`
also the small triangle with corners `x`, `w_0`, `y`, the region `0`. -/
theorem isTriangleDomain_twoHandleTriple_and_nonneg_iff (i : Fin p) {D : Fin (p + 2) → ℤ}
    (h₁ : D 1 = 0) :
    (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D ∧ 0 ≤ D ↔
      D = (fun t : Fin (p + 2) => max 0 ((t : ℕ) - (i : ℤ) - 1)) ∨
        ((i : ℕ) = 0 ∧ D = Pi.single 0 1) := by
  rw [isTriangleDomain_twoHandleTriple_iff]
  have hi := i.isLt
  constructor
  · rintro ⟨h, hD⟩
    have hlast := h (Fin.last (p + 1))
    have h₀ := hD 0
    have hl := hD (Fin.last (p + 1))
    simp only [Fin.val_last, h₁, Pi.zero_apply] at hlast h₀ hl
    push_cast at hlast
    rw [show max 0 ((p : ℤ) + 1 - i - 1) = p - i by omega] at hlast
    -- `D 0 * p ≤ p - i`, so `D 0` is `0` or `1`, and `1` only for `i = 0`.
    obtain hD₀ | hD₀ : D 0 = 0 ∨ D 0 = 1 := by
      rcases lt_trichotomy (D 0) 1 with h' | h' | h'
      · left; omega
      · right; exact h'
      · nlinarith
    · left
      funext t
      rw [h t, hD₀, h₁]
      ring
    · right
      have hi₀ : (i : ℕ) = 0 := by nlinarith
      refine ⟨hi₀, funext fun t => ?_⟩
      rw [h t, hD₀, h₁, hi₀, Pi.single_apply]
      split_ifs with ht
      · subst ht; simp
      · have : (t : ℕ) ≠ 0 := fun h' => ht (Fin.ext h')
        push_cast
        omega
  · rintro (rfl | ⟨hi₀, rfl⟩)
    · exact ⟨fun t => by simp, fun t => le_max_left _ _⟩
    · refine ⟨fun t => ?_, fun t => ?_⟩
      · have h₁₀ : (1 : Fin (p + 2)) ≠ 0 := Fin.zero_lt_one.ne'
        by_cases ht : t = 0
        · subst ht; simp
        · have : (t : ℕ) ≠ 0 := fun h' => ht (Fin.ext h')
          simp only [Pi.single_apply, ht, h₁₀, ite_true, ite_false, hi₀]
          push_cast
          omega
      · rw [Pi.single_apply]; split_ifs <;> simp

private theorem mem_triplyPeriodicDomains_twoHandleTriple_iff (P : Fin (p + 2) → ℤ) :
    P ∈ (twoHandleTriple p).triplyPeriodicDomains ↔
      P 1 = 0 ∧ P 0 + P (Fin.last (p + 1)) - P 1 - P (Fin.last p).castSucc = 0 ∧
        ∀ m, secondDiff P m = 0 := by
  simp only [mem_triplyPeriodicDomains_iff, twoHandleTriple_basepoint, funext_iff, Sum.forall,
    alphaArcBoundary_inl, alphaArcBoundary_inr, betaArcBoundary_inl, betaArcBoundary_inr,
    gammaArcBoundary_inl, gammaArcBoundary_inr, Pi.zero_apply, secondDiff, forall_const,
    neg_eq_zero]
  constructor
  · rintro ⟨h₁, ⟨h₀, h⟩, -, -⟩
    exact ⟨h₁, by linarith, h⟩
  · rintro ⟨h₁, h₀, h⟩
    exact ⟨h₁, ⟨by linarith, h⟩, ⟨by linarith, by linarith⟩, by linarith, h⟩

/-- **Triply periodic domains.** The triply periodic domains of `twoHandleTriple p` are the
multiples of `P₀(t) = t - 1`, whose boundary is `α + p β - γ`. -/
theorem triplyPeriodicDomains_twoHandleTriple :
    (twoHandleTriple p).triplyPeriodicDomains =
      AddSubgroup.zmultiples (fun t : Fin (p + 2) => ((t : ℕ) : ℤ) - 1) := by
  ext P
  rw [mem_triplyPeriodicDomains_twoHandleTriple_iff, AddSubgroup.mem_zmultiples_iff]
  have hsd (k : ℤ) (m : Fin p) :
      secondDiff (k • fun t : Fin (p + 2) => ((t : ℕ) : ℤ) - 1) m = 0 := by
    simp only [secondDiff, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ, smul_eq_mul]
    push_cast
    ring
  constructor
  · rintro ⟨h₁, -, h⟩
    refine ⟨-P 0, (eq_of_secondDiff_eq (by simp) (by simp [h₁]) fun m => ?_).symm⟩
    rw [h, hsd]
  · rintro ⟨k, rfl⟩
    refine ⟨by simp, ?_, hsd k⟩
    simp only [Pi.smul_apply, Fin.val_zero, Fin.val_one, Fin.val_last, Fin.val_castSucc,
      smul_eq_mul]
    push_cast
    ring

end Domain

section MaslovIndex

variable {x : (twoHandleTriple p).alphaBeta.Generator} {y : (twoHandleTriple p).betaGamma.Generator}
  (D : Fin (p + 2) → ℤ)

private theorem sum_castSucc_castSucc :
    ∑ m : Fin p, D m.castSucc.castSucc =
      ∑ t, D t - D (Fin.last p).castSucc - D (Fin.last (p + 1)) := by
  rw [Fin.sum_univ_castSucc (f := D), Fin.sum_univ_castSucc (f := fun s => D s.castSucc)]
  ring

private theorem sum_castSucc_succ :
    ∑ m : Fin p, D m.castSucc.succ = ∑ t, D t - D 0 - D (Fin.last (p + 1)) := by
  rw [Fin.sum_univ_succ (f := D), Fin.sum_univ_castSucc (f := fun s => D s.succ), Fin.succ_last]
  ring

private theorem sum_succ_succ : ∑ m : Fin p, D m.succ.succ = ∑ t, D t - D 0 - D 1 := by
  rw [Fin.sum_univ_succ (f := D), Fin.sum_univ_succ (f := fun s => D s.succ),
    Fin.succ_zero_eq_one]
  ring

private theorem alphaBetaPointMeasure_twoHandleTriple (u : Unit) :
    (twoHandleTriple p).alphaBetaPointMeasure D u =
      ((D (Fin.last p).castSucc + D (Fin.last (p + 1)) + (D 0 + D 1) : ℤ) : ℚ) / 4 := by
  cases u
  simp [twoHandleTriple]

private theorem betaGammaPointMeasure_twoHandleTriple (u : Unit) :
    (twoHandleTriple p).betaGammaPointMeasure D u =
      ((D (Fin.last p).castSucc + D (Fin.last (p + 1)) + (D 0 + D 1) : ℤ) : ℚ) / 4 := by
  cases u
  simp [twoHandleTriple]
  ring

private theorem alphaGammaPointMeasure_twoHandleTriple (m : Fin p) :
    (twoHandleTriple p).alphaGammaPointMeasure D m =
      ((D m.castSucc.castSucc + 2 * D m.castSucc.succ + D m.succ.succ : ℤ) : ℚ) / 4 := by
  simp [twoHandleTriple]
  ring

private theorem betaGammaIntersection_twoHandleTriple :
    (twoHandleTriple p).betaGammaIntersection D D =
      (((D (Fin.last (p + 1)) - D (Fin.last p).castSucc + (D 1 - D 0)) *
        (D 1 + D 0 - (D (Fin.last (p + 1)) + D (Fin.last p).castSucc)) : ℤ) : ℚ) / 4 := by
  simp [betaGammaIntersection_apply, twoHandleTriple]

/-- The Euler measure of a domain of `twoHandleTriple p`, all of whose regions are discs. -/
private theorem eulerMeasure_twoHandleTriple :
    (twoHandleTriple p).eulerMeasure 1 D =
      ((D 0 - D 1 - D (Fin.last p).castSucc + D (Fin.last (p + 1)) : ℤ) : ℚ) / 4 := by
  have hw : ∑ m : Fin p, (twoHandleTriple p).alphaGammaPointMeasure D m =
      ((4 * ∑ t, D t - 3 * D 0 - D 1 - D (Fin.last p).castSucc - 3 * D (Fin.last (p + 1)) :
        ℤ) : ℚ) / 4 := by
    have hz : ∑ m : Fin p, (D m.castSucc.castSucc + 2 * D m.castSucc.succ + D m.succ.succ) =
        4 * ∑ t, D t - 3 * D 0 - D 1 - D (Fin.last p).castSucc - 3 * D (Fin.last (p + 1)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_castSucc_castSucc,
        sum_castSucc_succ, sum_succ_succ]
      ring
    rw [← hz, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ => alphaGammaPointMeasure_twoHandleTriple D m
  rw [eulerMeasure_apply, hw]
  simp only [Pi.one_apply, Int.cast_one, one_mul, Fintype.sum_unique,
    alphaBetaPointMeasure_twoHandleTriple, betaGammaPointMeasure_twoHandleTriple, ← Int.cast_sum]
  push_cast
  ring

variable {D}

/-- **The Maslov index.** With all regions discs, Sarkar's Maslov index of a triangle domain `D`
with corners `x`, `y`, `w_i` is `2 D(0) - p σ² + (2 i + 2 - p) σ`, where `σ = D(1) - D(0)`. -/
theorem maslovIndex_twoHandleTriple {i : Fin p}
    (hD : (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D) :
    (twoHandleTriple p).maslovIndex 1 x (twoHandleGenerator p i) D =
      2 * D 0 - p * (D 1 - D 0) ^ 2 + (2 * i + 2 - p) * (D 1 - D 0) := by
  have h := (isTriangleDomain_twoHandleTriple_iff x y i D).mp hD
  have hi := i.isLt
  have hp : D (Fin.last p).castSucc = D 0 + (D 1 - D 0) * p + (p - i - 1) := by
    rw [h (Fin.last p).castSucc, Fin.val_castSucc, Fin.val_last,
      show max 0 ((p : ℤ) - i - 1) = p - i - 1 by omega]
  have hl : D (Fin.last (p + 1)) = D 0 + (D 1 - D 0) * (p + 1) + (p - i) := by
    rw [h (Fin.last (p + 1)), Fin.val_last]
    push_cast
    rw [show max 0 ((p : ℤ) + 1 - i - 1) = p - i by omega]
  have h₀ : D i.castSucc.castSucc = D 0 + (D 1 - D 0) * i := by
    rw [h i.castSucc.castSucc, Fin.val_castSucc, Fin.val_castSucc,
      show max 0 ((i : ℤ) - i - 1) = 0 by omega, add_zero]
  have h₁ : D i.castSucc.succ = D 0 + (D 1 - D 0) * (i + 1) := by
    rw [h i.castSucc.succ, Fin.val_succ, Fin.val_castSucc]
    push_cast
    rw [show max 0 ((i : ℤ) + 1 - i - 1) = 0 by omega, add_zero]
  have h₂ : D i.succ.succ = D 0 + (D 1 - D 0) * (i + 2) + 1 := by
    rw [h i.succ.succ, Fin.val_succ, Fin.val_succ]
    push_cast
    rw [show max 0 ((i : ℤ) + 1 + 1 - i - 1) = 1 by omega]
    ring
  rw [maslovIndex_apply, eulerMeasure_twoHandleTriple, betaGammaIntersection_twoHandleTriple]
  simp only [alphaBetaGeneratorPointMeasure_apply, alphaGammaGeneratorPointMeasure_apply,
    Fintype.sum_unique, alphaBetaPointMeasure_twoHandleTriple,
    HeegaardIntersectionSystem.point_apply, coe_twoHandleGenerator_snd,
    alphaGammaPointMeasure_twoHandleTriple]
  rw [hp, hl, h₀, h₁, h₂]
  push_cast
  ring

/-- The nonnegative triangle domains with corners `x`, `y`, `w_i` avoiding the basepoint
(`TauCeti.HeegaardTripleRegionSystem.isTriangleDomain_twoHandleTriple_and_nonneg_iff`) have Maslov
index zero: they are the classes that a triangle map counting Maslov index zero triangles avoiding
the basepoint sees at `x ⊗ y ↦ w_i`. -/
theorem maslovIndex_twoHandleTriple_eq_zero {i : Fin p}
    (hD : (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D) (hD₀ : 0 ≤ D)
    (hz : D 1 = 0) : (twoHandleTriple p).maslovIndex 1 x (twoHandleGenerator p i) D = 0 := by
  rw [maslovIndex_twoHandleTriple hD, hz]
  rcases (isTriangleDomain_twoHandleTriple_and_nonneg_iff x y i hz).mp ⟨hD, hD₀⟩ with
    h | ⟨hi, h⟩
  · have h₀ : D 0 = 0 := by simp only [h, Fin.val_zero]; omega
    rw [h₀]
    ring
  · have h₀ : D 0 = 1 := by rw [h]; simp
    rw [h₀, hi]
    push_cast
    ring

end MaslovIndex

section GradingShift

variable {x : (twoHandleTriple p).alphaBeta.Generator} {y : (twoHandleTriple p).betaGamma.Generator}
  {i : Fin p} {D : Fin (p + 2) → ℤ} (grAB : (twoHandleTriple p).alphaBeta.Generator → ℚ)
  (grBC : (twoHandleTriple p).betaGamma.Generator → ℚ)
  (grAC : (twoHandleTriple p).alphaGamma.Generator → ℚ)

/-- **The grading shift.** For gradings `gr` of the three diagrams, the grading shift of a triangle
domain `D` with corners `x`, `y`, `w_i` is `gr(w_i) - gr(x) - gr(y) - p σ² + (2 i - p) σ`, where
`σ = D(1) - D(0)`. -/
theorem gradingShift_twoHandleTriple
    (hD : (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D) :
    (twoHandleTriple p).gradingShift 1 grAB grBC grAC x y (twoHandleGenerator p i) D =
      grAC (twoHandleGenerator p i) - grAB x - grBC y - p * (D 1 - D 0) ^ 2 +
        (2 * i - p) * (D 1 - D 0) := by
  rw [gradingShift_def, maslovIndex_twoHandleTriple hD]
  simp only [twoHandleTriple_basepoint, Fintype.sum_unique]
  ring

/-- **The grading shift is a cobordism degree.** The grading shift of a triangle domain `D` with
corners `x`, `y`, `w_i` is the degree `(p - k²) / (4 p)` of the two-handle cobordism along an unknot
of framing `-p` (`LinearMap.cobordismDegree_neg_mul_smul_one`) at `k = 2 p σ + p - 2 i`, where
`σ = D(1) - D(0)`, plus `gr(w_i) - gr(x) - gr(y) - (p - (p - 2 i)²) / (4 p)`, which depends only on
the corners. On the geometric triple, `k` is the value of the first Chern class of the spin^c
structure of the triangle class on the core of the two-handle; this identification is not
formalized here. -/
theorem gradingShift_twoHandleTriple_eq_cobordismDegree_add
    (hD : (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D) :
    (twoHandleTriple p).gradingShift 1 grAB grBC grAC x y (twoHandleGenerator p i) D =
      (-(LinearMap.mul ℚ ℚ)).cobordismDegree ((p : ℚ) • LinearMap.id)
          (2 * p * (D 1 - D 0) + p - 2 * i) 1 +
        (grAC (twoHandleGenerator p i) - grAB x - grBC y - (p - (p - 2 * i) ^ 2) / (4 * p)) := by
  have hp : (0 : ℚ) < p := by exact_mod_cast i.pos
  rw [gradingShift_twoHandleTriple grAB grBC grAC hD,
    LinearMap.cobordismDegree_neg_mul_smul_one hp]
  field_simp
  ring

/-- **The normalization from the two-handle.** Every triangle domain with corners `x`, `y`, `w_i`
has grading shift equal to the cobordism degree `(p - k²) / (4 p)` of its class, with
`k = 2 p σ + p - 2 i` as in
`TauCeti.HeegaardTripleRegionSystem.gradingShift_twoHandleTriple_eq_cobordismDegree_add`,
exactly when `gr(w_i) = gr(x) + gr(y) + (p - (p - 2 i)²) / (4 p)`. With `x` and `y` in degree `0`,
as the generators of the two diagrams of `S³`, this is the correction term of the lens space in the
spin^c structure of `w_i`. -/
theorem forall_gradingShift_twoHandleTriple_eq_cobordismDegree_iff
    (x : (twoHandleTriple p).alphaBeta.Generator) (y : (twoHandleTriple p).betaGamma.Generator)
    (i : Fin p) :
    (∀ D, (twoHandleTriple p).IsTriangleDomain x y (twoHandleGenerator p i) D →
      (twoHandleTriple p).gradingShift 1 grAB grBC grAC x y (twoHandleGenerator p i) D =
        (-(LinearMap.mul ℚ ℚ)).cobordismDegree ((p : ℚ) • LinearMap.id)
          (2 * p * (D 1 - D 0) + p - 2 * i) 1) ↔
      grAC (twoHandleGenerator p i) = grAB x + grBC y + (p - (p - 2 * i) ^ 2) / (4 * p) := by
  constructor
  · intro h
    have hT := ((isTriangleDomain_twoHandleTriple_and_nonneg_iff x y i (D := fun t : Fin (p + 2) =>
      max 0 ((t : ℕ) - (i : ℤ) - 1)) (by simp)).mpr (.inl rfl)).1
    have := h _ hT
    rw [gradingShift_twoHandleTriple_eq_cobordismDegree_add grAB grBC grAC hT] at this
    linarith
  · intro h D hD
    rw [gradingShift_twoHandleTriple_eq_cobordismDegree_add grAB grBC grAC hD, h]
    ring

end GradingShift

end HeegaardTripleRegionSystem

end TauCeti
