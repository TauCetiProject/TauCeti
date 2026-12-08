/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.DefiningFunctions
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.ContMDiff.Division
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The line bundle of a hypersurface and the normal bundle

Let `S` be a hypersurface of an analytic manifold `M` modelled without boundary over `𝕜 = ℝ` or
`ℂ`, given by local equations: `L : TauCeti.LocalEquations I S` chooses for every `x : M` an open
neighbourhood `L.baseSet x` of `x` and a `C^ω` function `L x` on it, whose zero set there is `S`
and whose differential is nonzero along `S`; outside its base set `L x` is `0`. Over `ℂ` these are
holomorphic local equations, and every closed embedded complex hypersurface has them
(`TauCeti.SmoothEmbedding.nonempty_localEquations`, in
`TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.NormalBundle`).

Two local equations `L a` and `L b` differ on their common domain by an analytic unit: away from
`S` it is the quotient `L b / L a`, and along `S` it extends by the ratio of the differentials, the
factor `c` with `d(L b) = c • d(L a)` (`TauCeti.LocalEquations.ratio`). That it is `C^ω` across `S`
is division by a regular equation (`ContMDiffAt.exists_eventuallyEq_smul`). These ratios form a
cocycle, so they glue the *line bundle of the hypersurface* `L.core`, written `𝒪(S)`, with fibre
`𝕜` and transition from the chart at `a` to the chart at `b` multiplication by `L b / L a`. It is
a `C^ω` line bundle (`TauCeti.LocalEquations.isContMDiff_core`), holomorphic over `ℂ`. Its
*canonical section* `L.canonicalSection` reads `L a` in the chart at `a`; it is `C^ω` and vanishes
exactly on `S`.

When `S` is the image of an embedding `i : Z → M`, the local equations restrict to local defining
functions of `i` (`TauCeti.LocalEquations.definingFunctions`), and the transitions of the
transition-cocycle model of the normal bundle of `i` are the restrictions to `Z` of the transitions
of `𝒪(S)` (`TauCeti.LocalEquations.coordChange_definingFunctions`). Hence the normal bundle of `Z`
is the restriction of `𝒪(S)` to `Z`: the intrinsic normal bundle `i* TM / TZ` is `C^m`
diffeomorphic over the identity of `Z` to the pullback of `𝒪(S)` along `i`
(`TauCeti.LocalEquations.normalBundleDiffeomorph`), a normal vector at `z` going to its image under
the differential of a local equation, that is, under the differential of the canonical section
along `S` (`TauCeti.LocalEquations.localTriv_normalBundleDiffeomorph_normalClass`). For a closed
complex hypersurface of a complex manifold, with `m = n = ∞`, this is a biholomorphism.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, version of 21 June 2012,
  Chapter V, (13.5) (the line bundle of a divisor), and Chapter VII, proof of Proposition (12.4)
  (its restriction to a smooth hypersurface is the normal bundle).
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1,
  Section 1 (line bundles of divisors and the adjunction formula).
-/

public noncomputable section

open Set Filter Function Topology Bundle Module
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 E H M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- A point-indexed atlas of analytic local equations of a hypersurface `S` of `M`: for every
`x : M`, a function `L x : M → 𝕜` which is `C^ω` on an open neighbourhood `L.baseSet x` of `x`,
vanishes there exactly on `S`, and has nonzero differential along `S`. Outside its base set `L x` is
`0`, so the atlas is determined by its base sets and the values of the equations on them
(`TauCeti.LocalEquations.ext`). Over `ℂ` the local equations are holomorphic. -/
structure LocalEquations (S : Set M) where
  /-- The open set of `M` on which the equation chosen at `x` cuts out `S`. -/
  baseSet : M → Set M
  /-- Each base set is open. -/
  isOpen_baseSet (x : M) : IsOpen (baseSet x)
  /-- Each point lies in its own base set. -/
  mem_baseSet (x : M) : x ∈ baseSet x
  /-- The local equation chosen at `x`. -/
  toFun : M → M → 𝕜
  /-- The local equation chosen at `x` is `C^ω` on its base set. -/
  contMDiffOn (x : M) : ContMDiffOn I 𝓘(𝕜) ω (toFun x) (baseSet x)
  /-- On its base set, the local equation chosen at `x` vanishes exactly on `S`. -/
  eq_zero_iff (x : M) {y : M} (hy : y ∈ baseSet x) : toFun x y = 0 ↔ y ∈ S
  /-- The differential of the local equation chosen at `x` is onto at every point of `S` in its
  base set. -/
  isRegularPoint (x : M) {y : M} (hy : y ∈ baseSet x) (hyS : y ∈ S) :
    IsRegularPoint I 𝓘(𝕜) (toFun x) y
  /-- Outside its base set, the local equation chosen at `x` is `0`. -/
  eq_zero_of_notMem_baseSet (x : M) {y : M} (hy : y ∉ baseSet x) : toFun x y = 0

namespace LocalEquations

variable {S : Set M} (L : LocalEquations I S)

attribute [coe] LocalEquations.toFun

instance : CoeFun (LocalEquations I S) (fun _ ↦ M → M → 𝕜) :=
  ⟨LocalEquations.toFun⟩

/-- Two atlases of local equations are equal when they have the same base sets and their
equations agree on the base sets. -/
@[ext]
theorem ext {L₁ L₂ : LocalEquations I S} (hbase : L₁.baseSet = L₂.baseSet)
    (h : ∀ x, ∀ y ∈ L₁.baseSet x, L₁ x y = L₂ x y) : L₁ = L₂ := by
  obtain ⟨b, _, _, f, _, _, _, hf⟩ := L₁
  obtain ⟨b', _, _, f', _, _, _, hf'⟩ := L₂
  obtain rfl : b = b' := hbase
  obtain rfl : f = f' := funext₂ fun x y ↦ by
    by_cases hy : y ∈ b x
    · exact h x y hy
    · rw [hf x hy, hf' x hy]
  rfl

/-- The local equation chosen at `x` is `C^ω` at every point of its base set. -/
theorem contMDiffAt {x y : M} (hy : y ∈ L.baseSet x) : ContMDiffAt I 𝓘(𝕜) ω (L x) y :=
  (L.contMDiffOn x).contMDiffAt ((L.isOpen_baseSet x).mem_nhds hy)

/-- The differential of the local equation chosen at `x` does not vanish along `S`. -/
theorem mvfderiv_ne_zero {x y : M} (hy : y ∈ L.baseSet x) (hyS : y ∈ S) :
    mvfderiv I (L x) y ≠ 0 :=
  isRegularPoint_iff_mvfderiv_ne_zero.1 (L.isRegularPoint x hy hyS)

/-- The ratio of the local equations chosen at `a` and at `b`: at a point `y` where the equation
at `a` does not vanish it is `L b y / L a y`, and at a zero of the equation at `a` it is the
factor `c` with `d(L b) = c • d(L a)` at `y`. On the common base set it is the `C^ω` function
equal to `L b / L a` off `S` (`TauCeti.LocalEquations.contMDiffOn_ratio`). -/
def ratio (a b y : M) : 𝕜 :=
  open scoped Classical in
  if L a y = 0 then Classical.epsilon fun c : 𝕜 ↦ mvfderiv I (L b) y = c • mvfderiv I (L a) y
  else L b y / L a y

/-- Away from the zeros of the equation at `a`, the ratio is the quotient of the equations. -/
theorem ratio_of_ne_zero {a b y : M} (h : L a y ≠ 0) : L.ratio a b y = L b y / L a y := by
  simp [ratio, h]

/-- Along `S`, the ratio is the factor by which the differential of the equation at `b` is a
multiple of the differential of the equation at `a`. -/
theorem ratio_eq_of_mvfderiv_eq_smul {a b y : M} (ha : y ∈ L.baseSet a) (hyS : y ∈ S) {c : 𝕜}
    (hc : mvfderiv I (L b) y = c • mvfderiv I (L a) y) : L.ratio a b y = c := by
  have h0 : L a y = 0 := (L.eq_zero_iff a ha).2 hyS
  simp only [ratio, h0, ↓reduceIte]
  exact smul_left_injective 𝕜 (L.mvfderiv_ne_zero ha hyS)
    ((Classical.epsilon_spec (p := fun c : 𝕜 ↦ mvfderiv I (L b) y =
      c • mvfderiv I (L a) y) ⟨c, hc⟩).symm.trans hc)

/-- The ratio of an equation to itself is `1` on its base set. -/
theorem ratio_self {a y : M} (ha : y ∈ L.baseSet a) : L.ratio a a y = 1 := by
  by_cases hyS : y ∈ S
  · exact L.ratio_eq_of_mvfderiv_eq_smul ha hyS (one_smul 𝕜 _).symm
  · have h0 : L a y ≠ 0 := fun h0 ↦ hyS ((L.eq_zero_iff a ha).1 h0)
    rw [L.ratio_of_ne_zero h0, div_self h0]

variable [CompleteSpace E] [I.Boundaryless] [IsManifold I ω M]

/-- Near a point of the common base set of the equations at `a` and `b`, the ratio is a function
of class `C^ω` at that point, and along `S` it relates the differentials of the two equations.
Along `S` the equation at `b` is a `C^ω` multiple of the equation at `a`
(`ContMDiffAt.exists_eventuallyEq_smul`), and the product rule identifies the factor. -/
private theorem exists_eventually_ratio {a b y₀ : M} (ha : y₀ ∈ L.baseSet a)
    (hb : y₀ ∈ L.baseSet b) :
    ∃ h : M → 𝕜, ContMDiffAt I 𝓘(𝕜) ω h y₀ ∧ ∀ᶠ y in 𝓝 y₀, L.ratio a b y = h y ∧
      (y ∈ S → mvfderiv I (L b) y = L.ratio a b y • mvfderiv I (L a) y) := by
  have hO : ∀ᶠ y in 𝓝 y₀, y ∈ L.baseSet a ∩ L.baseSet b :=
    ((L.isOpen_baseSet a).inter (L.isOpen_baseSet b)).mem_nhds ⟨ha, hb⟩
  by_cases hS : y₀ ∈ S
  swap
  · have h0 : L a y₀ ≠ 0 := fun h ↦ hS ((L.eq_zero_iff a ha).1 h)
    refine ⟨fun y ↦ L b y / L a y, (L.contMDiffAt hb).div₀ (L.contMDiffAt ha) h0, ?_⟩
    filter_upwards [hO, (L.contMDiffAt ha).continuousAt.eventually_ne h0] with y hy hy0
    exact ⟨L.ratio_of_ne_zero hy0, fun hyS ↦ (hy0 ((L.eq_zero_iff a hy.1).2 hyS)).elim⟩
  -- near a point of `S`, the equation at `b` is a multiple of the equation at `a`
  obtain ⟨h, hh, hfac⟩ := (L.contMDiffAt hb).exists_eventuallyEq_smul
    (L.contMDiffAt ha) (L.mvfderiv_ne_zero ha hS) (by
      filter_upwards [hO] with y hy h0
      exact (L.eq_zero_iff b hy.2).2 ((L.eq_zero_iff a hy.1).1 h0))
  refine ⟨h, hh, ?_⟩
  filter_upwards [hO, hfac.eventually_nhds,
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hh] with y hy hyfac hyh
  by_cases hyS : y ∈ S
  · -- at a zero of the equation at `a`, the product rule gives the differential of the other
    have h0 : L a y = 0 := (L.eq_zero_iff a hy.1).2 hyS
    have hd : mvfderiv I (L b) y = h y • mvfderiv I (L a) y := by
      have hEq : L b =ᶠ[𝓝 y] L a * h := hyfac.mono fun z hz ↦ by simpa using hz
      rw [hEq.mvfderiv_eq, mvfderiv_mul ((L.contMDiffAt hy.1).mdifferentiableAt (by simp))
        (hyh.mdifferentiableAt (by simp)), h0, zero_smul, zero_add]
    rw [L.ratio_eq_of_mvfderiv_eq_smul hy.1 hyS hd]
    exact ⟨rfl, fun _ ↦ hd⟩
  · have h0 : L a y ≠ 0 := fun h0 ↦ hyS ((L.eq_zero_iff a hy.1).1 h0)
    refine ⟨?_, fun h ↦ (hyS h).elim⟩
    rw [L.ratio_of_ne_zero h0, hyfac.self_of_nhds, smul_eq_mul, mul_div_cancel_left₀ _ h0]

/-- The ratio of two local equations is `C^ω` on their common base set. -/
theorem contMDiffOn_ratio (a b : M) :
    ContMDiffOn I 𝓘(𝕜) ω (L.ratio a b) (L.baseSet a ∩ L.baseSet b) := fun _ hy ↦
  let ⟨_, hh, he⟩ := L.exists_eventually_ratio hy.1 hy.2
  (hh.congr_of_eventuallyEq (he.mono fun _ h ↦ h.1)).contMDiffWithinAt

/-- Along `S`, the differential of the equation at `b` is the ratio times the differential of the
equation at `a`. -/
theorem mvfderiv_eq_ratio_smul {a b y : M} (ha : y ∈ L.baseSet a) (hb : y ∈ L.baseSet b)
    (hyS : y ∈ S) : mvfderiv I (L b) y = L.ratio a b y • mvfderiv I (L a) y :=
  let ⟨_, _, he⟩ := L.exists_eventually_ratio ha hb
  he.self_of_nhds.2 hyS

/-- **The cocycle condition.** The ratios of the local equations at `a`, `b` and `c` multiply on
their common base set. -/
theorem ratio_mul_ratio {a b c y : M} (ha : y ∈ L.baseSet a) (hb : y ∈ L.baseSet b)
    (hc : y ∈ L.baseSet c) : L.ratio b c y * L.ratio a b y = L.ratio a c y := by
  by_cases hyS : y ∈ S
  · refine (L.ratio_eq_of_mvfderiv_eq_smul ha hyS ?_).symm
    rw [mul_smul, ← L.mvfderiv_eq_ratio_smul ha hb hyS, ← L.mvfderiv_eq_ratio_smul hb hc hyS]
  · have h0 {x : M} (hx : y ∈ L.baseSet x) : L x y ≠ 0 := fun h0 ↦
      hyS ((L.eq_zero_iff x hx).1 h0)
    rw [L.ratio_of_ne_zero (h0 ha), L.ratio_of_ne_zero (h0 hb), L.ratio_of_ne_zero (h0 ha),
      div_mul_div_cancel₀ (h0 hb)]

/-- **The line bundle `𝒪(S)` of the hypersurface.** The vector-bundle core over `M` with fibre `𝕜`
whose chart at `x` has base set `L.baseSet x` and whose transition from the chart at `a` to the
chart at `b` is multiplication by the ratio `L b / L a` of the local equations. Its charts are
indexed by the points of `M`, the chart at `x` being labelled by `x`. -/
def core : VectorBundleCore 𝕜 M 𝕜 M where
  baseSet := L.baseSet
  isOpen_baseSet := L.isOpen_baseSet
  indexAt x := x
  mem_baseSet_at := L.mem_baseSet
  coordChange a b y := L.ratio a b y • ContinuousLinearMap.id 𝕜 𝕜
  coordChange_self a y hy w := by simp [L.ratio_self hy]
  continuousOn_coordChange a b :=
    (L.contMDiffOn_ratio a b).continuousOn.smul continuousOn_const
  coordChange_comp a b c y hy w := by
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq,
      smul_eq_mul, ← mul_assoc, L.ratio_mul_ratio hy.1.1 hy.1.2 hy.2]

@[simp]
theorem core_baseSet : L.core.baseSet = L.baseSet := (rfl)

@[simp]
theorem core_indexAt (x : M) : L.core.indexAt x = x := (rfl)

@[simp]
theorem core_coordChange_apply (a b y : M) (w : 𝕜) :
    L.core.coordChange a b y w = L.ratio a b y * w := (rfl)

/-- The chart of the line bundle of a hypersurface at `x` is the one labelled by `x`. -/
@[simp]
theorem core_trivializationAt (x : M) : trivializationAt 𝕜 L.core.Fiber x = L.core.localTriv x :=
  (rfl)

/-- The line bundle of a hypersurface is a `C^ω` line bundle; over `ℂ` it is holomorphic. -/
instance isContMDiff_core : L.core.IsContMDiff I ω :=
  ⟨fun a b ↦ ((ContinuousLinearMap.toSpanSingleton 𝕜
    (ContinuousLinearMap.id 𝕜 𝕜)).contMDiff.comp_contMDiffOn (L.contMDiffOn_ratio a b)).congr
    fun y _ ↦ by simp [core]⟩

/-- The canonical section of the line bundle of a hypersurface: over `y` it is the value at `y` of
the local equation chosen at `y`, and in the chart at `a` it reads `L a`
(`TauCeti.LocalEquations.localTriv_canonicalSection`). -/
def canonicalSection (y : M) : L.core.Fiber y := L y y

theorem canonicalSection_apply (y : M) : L.canonicalSection y = L y y := (rfl)

/-- In the chart at `a`, the canonical section is the local equation chosen at `a`. -/
theorem localTriv_canonicalSection {a y : M} (ha : y ∈ L.baseSet a) :
    L.core.localTriv a ⟨y, L.canonicalSection y⟩ = (y, L a y) := by
  have key : L.ratio y a y * L y y = L a y := by
    by_cases hyS : y ∈ S
    · rw [(L.eq_zero_iff y (L.mem_baseSet y)).2 hyS, (L.eq_zero_iff a ha).2 hyS, mul_zero]
    · have h0 : L y y ≠ 0 := fun h0 ↦ hyS ((L.eq_zero_iff y (L.mem_baseSet y)).1 h0)
      rw [L.ratio_of_ne_zero h0, div_mul_cancel₀ _ h0]
  simp only [VectorBundleCore.localTriv_apply, core_indexAt, core_coordChange_apply,
    canonicalSection_apply, key]

/-- The canonical section vanishes exactly on the hypersurface. -/
@[simp]
theorem canonicalSection_eq_zero_iff (y : M) : L.canonicalSection y = 0 ↔ y ∈ S :=
  L.eq_zero_iff y (L.mem_baseSet y)

/-- The canonical section is a `C^ω` section of the line bundle of the hypersurface; over `ℂ` it is
holomorphic. -/
theorem contMDiff_canonicalSection :
    ContMDiff I (I.prod 𝓘(𝕜)) ω fun y ↦ TotalSpace.mk' 𝕜 y (L.canonicalSection y) := by
  intro y₀
  rw [contMDiffAt_section_iff]
  refine (L.contMDiffAt (L.mem_baseSet y₀)).congr_of_eventuallyEq ?_
  filter_upwards [(L.isOpen_baseSet y₀).mem_nhds (L.mem_baseSet y₀)] with y hy
  exact congrArg Prod.snd (L.localTriv_canonicalSection hy)

end LocalEquations

namespace LocalEquations

section Embedding

variable {EZ HZ Z : Type*} [NormedAddCommGroup EZ] [NormedSpace 𝕜 EZ] [TopologicalSpace HZ]
  {IZ : ModelWithCorners 𝕜 EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z] {n : ℕ∞ω}
  {i : SmoothEmbedding IZ I n Z M} (L : LocalEquations I (range i))

/-- **Local equations restrict to defining functions.** Local equations of the image of an
embedding `i` give local defining functions of `i`: at `x : Z`, the local equation chosen at
`i x`, on the preimage of its base set. -/
def definingFunctions : i.DefiningFunctions 𝕜 where
  baseSet x := i ⁻¹' L.baseSet (i x)
  isOpen_baseSet x := (L.isOpen_baseSet (i x)).preimage (map_continuous i)
  mem_baseSet x := L.mem_baseSet (i x)
  toFun x := L (i x)
  contMDiffAt _ _ hy := (L.contMDiffAt hy).of_le le_top
  eventually_eq x y hy := by
    filter_upwards [((L.isOpen_baseSet (i x)).preimage (map_continuous i)).mem_nhds hy] with z hz
    rw [(L.eq_zero_iff _ hz).2 (mem_range_self z), (L.eq_zero_iff _ hy).2 (mem_range_self y)]
  isRegularPoint x _ hy := L.isRegularPoint (i x) hy (mem_range_self _)

@[simp]
theorem definingFunctions_baseSet (x : Z) :
    L.definingFunctions.baseSet x = i ⁻¹' L.baseSet (i x) := (rfl)

@[simp]
theorem definingFunctions_apply (x : Z) : L.definingFunctions x = L (i x) := (rfl)

variable [CompleteSpace E] [I.Boundaryless] [IsManifold I ω M] [FiniteDimensional 𝕜 E]
  (hn : n ≠ 0) (hdim : finrank 𝕜 EZ + finrank 𝕜 𝕜 = finrank 𝕜 E)

/-- **The normal cocycle is the restriction of the cocycle of `𝒪(S)`.** The transitions of the
transition-cocycle model of the normal bundle of `i`, built from the restricted local equations,
are the transitions of the line bundle of the hypersurface `range i` at the image points. -/
theorem coordChange_definingFunctions {x₀ x₁ y : Z} (h₀ : i y ∈ L.baseSet (i x₀))
    (h₁ : i y ∈ L.baseSet (i x₁)) :
    L.definingFunctions.coordChange hn hdim x₀ x₁ y = L.core.coordChange (i x₀) (i x₁) (i y) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  obtain ⟨v, rfl⟩ := isRegularPoint_iff.1 (L.isRegularPoint (i x₀) h₀ (mem_range_self y)) w
  have hd := congrArg (· v) (L.mvfderiv_eq_ratio_smul h₀ h₁ (mem_range_self y))
  have hc := L.definingFunctions.coordChange_mfderiv hn hdim h₀ h₁ v
  -- the defining function chosen at `x` is the local equation chosen at `i x`
  simp only [smul_apply, smul_eq_mul] at hd
  simp only [definingFunctions_apply, ← mvfderiv_apply_eq_mfderiv_apply, hd] at hc
  rw [← mvfderiv_apply_eq_mfderiv_apply, hc, core_coordChange_apply]

/-- In the chart of the line bundle of `range i` at `i x₀`, the image under the differential of
the local equation at `i x` of a normal vector at `x` is read as its image under the differential
of the local equation at `i x₀`. -/
theorem localTriv_normalEquiv {x₀ x : Z} (hx : x ∈ L.definingFunctions.baseSet x₀)
    (ν : i.isImmersion.NormalSpace x hn) :
    (L.core.localTriv (i x₀) ⟨i x, L.definingFunctions.normalEquiv hn hdim x
      (L.definingFunctions.mem_baseSet x) ν⟩).2 =
      L.definingFunctions.normalEquiv hn hdim x₀ hx ν := by
  rw [VectorBundleCore.localTriv_apply, core_indexAt,
    ← L.coordChange_definingFunctions hn hdim (L.mem_baseSet (i x)) hx]
  exact L.definingFunctions.coordChange_normalEquiv hn hdim _ hx ν

variable [FiniteDimensional 𝕜 EZ] [IsManifold IZ 1 Z] {m : ℕ∞ω} [IsManifold IZ (m + 1) Z]
  (hm : m + 1 ≤ n)

/-- **The normal bundle of a hypersurface is the restriction of its line bundle.** For an
embedding `i` whose image `S` has local equations `L`, and `m + 1 ≤ n`, the intrinsic normal
bundle `i* TM / TZ` is `C^m`-diffeomorphic over the identity of `Z` to the pullback along `i` of
the line bundle `𝒪(S)` of the hypersurface. A normal vector at `x` goes to its image under the
differential of the local equation chosen at `i x`. For a closed complex hypersurface of a complex
manifold, with `m = n = ∞`, this is a biholomorphism of holomorphic line bundles. -/
def normalBundleDiffeomorph :
    letI := i.normalSpaceFiberBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
    TotalSpace 𝕜 (fun x ↦ i.isImmersion.NormalSpace x hn) ≃ₘ^m⟮IZ.prod 𝓘(𝕜), IZ.prod 𝓘(𝕜)⟯
      TotalSpace 𝕜 ((i : Z → M) *ᵖ L.core.Fiber) :=
  letI := i.normalSpaceFiberBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
  letI := i.normalSpaceVectorBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
  TauCeti.bundleDiffeomorph (E₂ := (i : Z → M) *ᵖ L.core.Fiber)
    (fun x ↦ L.definingFunctions.normalEquiv hn hdim x (L.definingFunctions.mem_baseSet x)) <| by
    have : IsManifold I (m + 1) M := IsManifold.of_le le_top
    have hi : ContMDiff IZ I m i := i.contMDiff.of_le (le_self_add.trans hm)
    have := L.definingFunctions.isContMDiff_core hn hdim hm
    intro p₀
    rw [Bundle.Pullback.contMDiffAt_iff i hi.contMDiffAt]
    refine ⟨contMDiffAt_proj _, ?_⟩
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨hi.contMDiffAt.comp p₀ (contMDiffAt_proj _), ?_⟩
    -- in the chart at `i x₀`, the map reads as the chart at `x₀` of the cocycle model
    have hφ := (L.definingFunctions.normalBundleDiffeomorph hn hdim hm).contMDiff p₀
    refine (contMDiffAt_snd.comp p₀ (((trivializationAt 𝕜 (L.definingFunctions.core hn hdim).Fiber
      p₀.proj).contMDiffOn.contMDiffAt ?_).comp p₀ hφ)).congr_of_eventuallyEq ?_
    · refine (trivializationAt _ _ p₀.proj).open_source.mem_nhds
        ((Trivialization.mem_source _).2 ?_)
      rw [L.definingFunctions.normalBundleDiffeomorph_apply]
      exact FiberBundle.mem_baseSet_trivializationAt' p₀.proj
    · filter_upwards [((L.definingFunctions.isOpen_baseSet p₀.proj).preimage
        (FiberBundle.continuous_proj 𝕜 _)).mem_nhds (L.definingFunctions.mem_baseSet p₀.proj)]
        with p hp
      -- both bundles are cores whose chart at a point is labelled by that point
      simp only [Function.comp_apply, core_trivializationAt,
        SmoothEmbedding.DefiningFunctions.core_trivializationAt,
        SmoothEmbedding.DefiningFunctions.localTriv_core_normalBundleDiffeomorph _ _ _ _ _
          (mem_preimage.1 hp)]
      exact L.localTriv_normalEquiv hn hdim hp p.snd

/-- The diffeomorphism sends a normal vector at `x` to its image under the differential of the
local equation chosen at `i x`. -/
@[simp]
theorem normalBundleDiffeomorph_apply
    (p : TotalSpace 𝕜 (fun x ↦ i.isImmersion.NormalSpace x hn)) :
    letI := i.normalSpaceFiberBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
    L.normalBundleDiffeomorph hn hdim hm p =
      ⟨p.proj, L.definingFunctions.normalEquiv hn hdim p.proj
        (L.definingFunctions.mem_baseSet p.proj) p.snd⟩ :=
  letI := i.normalSpaceFiberBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
  letI := i.normalSpaceVectorBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
  TauCeti.bundleDiffeomorph_apply _ _ p

/-- The inverse diffeomorphism sends a vector over `x` of the pullback of the line bundle to the
normal vector whose image under the differential of the local equation chosen at `i x` it is. -/
@[simp]
theorem normalBundleDiffeomorph_symm_apply
    (q : TotalSpace 𝕜 ((i : Z → M) *ᵖ L.core.Fiber)) :
    letI := i.normalSpaceFiberBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
    (L.normalBundleDiffeomorph hn hdim hm).symm q =
      ⟨q.proj, (L.definingFunctions.normalEquiv hn hdim q.proj
        (L.definingFunctions.mem_baseSet q.proj)).symm q.snd⟩ :=
  letI := i.normalSpaceFiberBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
  letI := i.normalSpaceVectorBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
  TauCeti.bundleDiffeomorph_symm_apply _ _ q

/-- **The differential of the canonical section identifies the normal bundle.** In the chart of
the line bundle `𝒪(S)` at any point `a`, the diffeomorphism sends the normal class of an ambient
tangent vector `v` at `i x` to the differential at `i x` of the canonical section, read in that
chart, applied to `v`. -/
theorem localTriv_normalBundleDiffeomorph_normalClass {a : M} {x : Z} (hx : i x ∈ L.baseSet a)
    (v : TangentSpace I (i x)) :
    letI := i.normalSpaceFiberBundle hn (P := 𝕜) (Nat.eq_sub_of_add_eq' hdim)
    (L.core.localTriv a
      ⟨i x, (L.normalBundleDiffeomorph hn hdim hm ⟨x, i.isImmersion.normalClass x hn v⟩).snd⟩).2 =
      mvfderiv I (fun y ↦ (L.core.localTriv a ⟨y, L.canonicalSection y⟩).2) (i x) v := by
  -- in the chart at `a`, the canonical section reads as the local equation at `a`
  have hS : (fun y ↦ (L.core.localTriv a ⟨y, L.canonicalSection y⟩).2) =ᶠ[𝓝 (i x)] L a := by
    filter_upwards [(L.isOpen_baseSet a).mem_nhds hx] with y hy
    exact congrArg Prod.snd (L.localTriv_canonicalSection hy)
  have hd := congrArg (· v)
    (L.mvfderiv_eq_ratio_smul (L.mem_baseSet (i x)) hx (mem_range_self x))
  simp only [smul_apply, smul_eq_mul] at hd
  rw [hS.mvfderiv_eq, hd, normalBundleDiffeomorph_apply]
  simp only [VectorBundleCore.localTriv_apply, core_indexAt,
    SmoothEmbedding.DefiningFunctions.normalEquiv_normalClass, definingFunctions_apply,
    ← mvfderiv_apply_eq_mfderiv_apply, core_coordChange_apply]

end Embedding

end LocalEquations

end TauCeti
