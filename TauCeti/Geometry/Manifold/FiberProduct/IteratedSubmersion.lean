/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberProduct.Identity
public import TauCeti.Geometry.Manifold.FiberProduct.Submersion
public import TauCeti.Geometry.Manifold.IsManifold.Pi
import TauCeti.Geometry.Manifold.Diffeomorph.Pi
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.Diffeomorph
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Geometry.Manifold.Submersion.Composition
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Iterated fibre products of submersions

For a `C^n` submersion `π : Y → M` (`1 ≤ n`) between finite-dimensional boundaryless real
manifolds, the `k`-fold fibre product `Y^[k]` (`k = m + 1 ≥ 1`) is the subtype
`TauCeti.IteratedFiberProduct π k = {y : Fin k → Y // ∀ i j, π (y i) = π (y j)}` equipped with
its subspace topology in `Fin k → Y`.

`TauCeti.iteratedFiberProductChartedSpace` constructs a `C^n` manifold structure on
`IteratedFiberProduct π (m + 1)` of dimension `(m + 1) * dim Y - m * dim M` by iterating the
binary transverse fibre-product atlas `TauCeti.transverseFiberProductChartedSpace`: the base case
`k = 1` pulls back the identity base change `{p : M × Y // id p.1 = π p.2}`, and the step from
`k` to `k + 1` forms the transverse fibre product of `IteratedFiberProduct.baseProj` with `π`.
Because `π` is a submersion, transversality holds unconditionally at every step, even when `Y` or
`M` is empty, and no separation or countability assumption is required for the manifold,
embedding, normal-form, or submersion assertions.

With this atlas:
* the subtype inclusion into `Fin (m + 1) → Y` is a `C^n` smooth embedding whose tangent image
  consists of tuples of tangent vectors with equal images under `mfderiv IY IM π`
  (`TauCeti.isSmoothEmbedding_coe_iteratedFiberProduct`,
  `TauCeti.mem_range_mfderiv_coe_iteratedFiberProduct_iff`), and for `r ≤ n` a map into
  `IteratedFiberProduct π (m + 1)` is `C^r` on a set (or within a set at a point) iff each
  coordinate map is (`TauCeti.contMDiffOn_iteratedFiberProduct_iff`,
  `TauCeti.contMDiffWithinAt_iteratedFiberProduct_iff`);
* when `M` is Hausdorff, the multidiagonal `{z : Fin k → M | ∀ i j, z i = z j}` is closed and
  `IteratedFiberProduct π k` is a closed embedded submanifold of `Fin k → Y`, as the preimage of
  that multidiagonal under `Pi.map fun _ ↦ π`
  (`TauCeti.isClosedEmbedding_coe_iteratedFiberProduct`);
* around every point of `IteratedFiberProduct π (m + 1)` there is a product of maximal-atlas
  submersion charts of `Y` over the preferred target chart of `M` in which the submanifold is cut
  out by equality of the base-projection coordinates
  (`TauCeti.exists_submersionCharts_iteratedFiberProduct`), yielding a local product normal form
  over maximal-atlas factor charts `φ i` and linear splittings `L i` identifying `baseProj` with
  `extChartAt IM (baseProj y₀)` on the first coordinate and reading the factor coordinates via
  `Prod.snd ∘ L i ∘ (φ i).extend IY ∘ eval i`
  (`TauCeti.exists_localNormalForm_iteratedFiberProduct`);
* the smooth structure is independent of the order of iteration: splitting `k₁ + k₂` factors
  (`k₁ = m₁ + 1`, `k₂ = m₂ + 1`) gives a canonical `C^n` diffeomorphism with the transverse fibre
  product of `Y^[k₁]` and `Y^[k₂]` over `M`
  (`TauCeti.iteratedFiberProductSplitDiffeomorph`), and peeling off the last or first coordinate
  gives `TauCeti.iteratedFiberProductSuccRightDiffeomorph` and
  `TauCeti.iteratedFiberProductSuccLeftDiffeomorph`;
* the diagonal inclusion `IteratedFiberProduct.const (m + 1) : Y → Y^[m + 1]` is a `C^n` smooth
  embedding (`TauCeti.contMDiff_const`, `TauCeti.isSmoothEmbedding_const`);
* the common projection `IteratedFiberProduct.baseProj` to `M` is a `C^n` submersion (surjective
  if and only if `π` is surjective), and every factor projection `IteratedFiberProduct.eval i` to
  `Y` is a surjective `C^n` submersion (`TauCeti.isSubmersion_baseProj`,
  `TauCeti.isSubmersion_eval`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Theorem 4.12 (rank theorem for submersions), Theorem 4.26 (local sections of submersions),
  and Theorem 6.30 (transverse preimages).
-/

public section

open Function Set Module Topology
open scoped Manifold ContDiff

namespace TauCeti

section Set

variable {Y M : Type*} {π : Y → M}

/-- The `k`-fold fibre product `Y^[k]` of a map `π : Y → M` over `M`: the subtype of tuples
`y : Fin k → Y` whose coordinates share a common image under `π`. It is an abbreviation so that it
inherits the subspace topology and `Subtype.val` coercion from `Fin k → Y` directly. -/
abbrev IteratedFiberProduct (π : Y → M) (k : ℕ) : Type _ :=
  {y : Fin k → Y // ∀ i j, π (y i) = π (y j)}

/-- The underlying set of `IteratedFiberProduct π k` in `Fin k → Y` is the set of tuples whose
entries have equal images under `π`. -/
theorem range_coe_iteratedFiberProduct (π : Y → M) (k : ℕ) :
    range (Subtype.val : IteratedFiberProduct π k → (Fin k → Y)) =
      {y : Fin k → Y | ∀ i j, π (y i) = π (y j)} :=
  Subtype.range_coe_subtype

/-- A tuple in `Fin k → Y` belongs to the image of `IteratedFiberProduct π k` if and only if all
its coordinates have the same image under `π`. -/
theorem mem_range_coe_iteratedFiberProduct_iff {k : ℕ} {y : Fin k → Y} :
    y ∈ range (Subtype.val : IteratedFiberProduct π k → (Fin k → Y)) ↔
      ∀ i j, π (y i) = π (y j) := by
  rw [range_coe_iteratedFiberProduct]; rfl

namespace IteratedFiberProduct

/-- The zero-fold fibre product consists of the unique empty tuple. -/
instance instUniqueZero : Unique (IteratedFiberProduct π 0) where
  default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  uniq _ := Subtype.ext (funext fun i ↦ i.elim0)

/-- The `i`-th factor projection `Y^[k] → Y`. -/
def eval {k : ℕ} (i : Fin k) (y : IteratedFiberProduct π k) : Y := y.val i

/-- Evaluation at `i` reads the `i`-th coordinate of the underlying tuple. -/
@[simp]
theorem eval_apply {k : ℕ} (i : Fin k) (y : IteratedFiberProduct π k) :
    eval i y = y.val i := (rfl)

/-- Two points of `IteratedFiberProduct π k` are equal when all their factor projections agree. -/
theorem ext {k : ℕ} {y₁ y₂ : IteratedFiberProduct π k} (h : ∀ i, eval i y₁ = eval i y₂) :
    y₁ = y₂ :=
  Subtype.ext (funext h)

/-- Any two factor projections of `y : IteratedFiberProduct π k` have equal images under `π`. -/
theorem map_eval_eq {k : ℕ} (y : IteratedFiberProduct π k) (i j : Fin k) :
    π (eval i y) = π (eval j y) :=
  y.property i j

/-- The diagonal inclusion `Y → Y^[k]` sending `z` to the constant tuple `(z, …, z)`. -/
def const (k : ℕ) (z : Y) : IteratedFiberProduct π k := ⟨fun _ ↦ z, fun _ _ ↦ rfl⟩

/-- The underlying tuple of `const k z` is the constant function `Function.const (Fin k) z`. -/
@[simp]
theorem coe_const (k : ℕ) (z : Y) :
    (const (π := π) k z : Fin k → Y) = Function.const (Fin k) z := (rfl)

/-- Evaluating the diagonal tuple `const k z` at any index returns `z`. -/
theorem eval_const {k : ℕ} (i : Fin k) (z : Y) : eval i (const (π := π) k z) = z := (rfl)

/-- Every factor projection `eval i : Y^[k] → Y` is surjective, split by the diagonal `const k`. -/
theorem surjective_eval {k : ℕ} (i : Fin k) :
    Surjective (eval i : IteratedFiberProduct π k → Y) := fun z ↦ ⟨const k z, rfl⟩

/-- The common projection `Y^[m + 1] → M` to the base, defined via the `0`-th factor and equal to
`π ∘ eval i` for every `i : Fin (m + 1)`. -/
def baseProj {m : ℕ} (y : IteratedFiberProduct π (m + 1)) : M := π (y.val 0)

/-- The base projection agrees with `π (y.1 i)` at every coordinate `i : Fin (m + 1)`. -/
theorem baseProj_eq_apply {m : ℕ} (y : IteratedFiberProduct π (m + 1)) (i : Fin (m + 1)) :
    baseProj y = π (y.val i) := y.property 0 i

/-- Composing `π` with any factor projection `eval i` yields `baseProj`. -/
theorem map_eval_eq_baseProj {m : ℕ} (y : IteratedFiberProduct π (m + 1)) (i : Fin (m + 1)) :
    π (eval i y) = baseProj y := (y.property 0 i).symm

/-- On a diagonal tuple `const (m + 1) z`, the base projection is `π z`. -/
@[simp]
theorem baseProj_const (m : ℕ) (z : Y) :
    baseProj (const (π := π) (m + 1) z) = π z := (rfl)

/-- The base projection `Y^[m + 1] → M` is surjective if and only if `π` is surjective. -/
theorem surjective_baseProj_iff {m : ℕ} :
    Surjective (baseProj : IteratedFiberProduct π (m + 1) → M) ↔ Surjective π :=
  ⟨fun h b ↦ by obtain ⟨y, rfl⟩ := h b; exact ⟨y.val 0, rfl⟩,
    fun h b ↦ by obtain ⟨z, rfl⟩ := h b; exact ⟨const (m + 1) z, rfl⟩⟩

end IteratedFiberProduct

end Set

section Topology

variable {Y M : Type*} [TopologicalSpace Y] {π : Y → M}

namespace IteratedFiberProduct

/-- Every factor projection `eval i : Y^[k] → Y` is continuous. -/
theorem continuous_eval {k : ℕ} (i : Fin k) :
    Continuous (eval i : IteratedFiberProduct π k → Y) :=
  (continuous_apply i).comp continuous_subtypeVal

/-- The diagonal map `const k : Y → Y^[k]` is continuous. -/
theorem continuous_const (k : ℕ) :
    Continuous (const (π := π) k) :=
  (continuous_pi fun _ ↦ continuous_id).subtype_mk _

/-- When `π` is continuous, the base projection `baseProj : Y^[m + 1] → M` is continuous. -/
theorem continuous_baseProj [TopologicalSpace M] (hπ : Continuous π) (m : ℕ) :
    Continuous (baseProj : IteratedFiberProduct π (m + 1) → M) :=
  hπ.comp (continuous_eval 0)

end IteratedFiberProduct

/-- When the base `M` is Hausdorff and `π` is continuous, the equal-fibre locus in `Fin k → Y` is
closed as the preimage of the closed multidiagonal of `Fin k → M` under `Pi.map fun _ ↦ π`. -/
theorem isClosed_setOf_map_eq [TopologicalSpace M] [T2Space M] (hπ : Continuous π) (k : ℕ) :
    IsClosed {y : Fin k → Y | ∀ i j, π (y i) = π (y j)} := by
  have hEq : {z : Fin k → M | ∀ i j, z i = z j} = ⋂ i, ⋂ j, {z | z i = z j} := by ext; simp
  have hdiag : IsClosed {z : Fin k → M | ∀ i j, z i = z j} :=
    hEq ▸ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (continuous_apply i) (continuous_apply j)
  exact hdiag.preimage (continuous_pi fun i ↦ hπ.comp (continuous_apply i))

/-- When `M` is Hausdorff and `π` is continuous, the image of `IteratedFiberProduct π k` in
`Fin k → Y` is closed. -/
theorem isClosed_range_coe_iteratedFiberProduct [TopologicalSpace M] [T2Space M]
    (hπ : Continuous π) (k : ℕ) :
    IsClosed (range (Subtype.val : IteratedFiberProduct π k → (Fin k → Y))) := by
  rw [range_coe_iteratedFiberProduct]; exact isClosed_setOf_map_eq hπ k

/-- When `M` is Hausdorff and `π` is continuous, the subtype inclusion of
`IteratedFiberProduct π k` into `Fin k → Y` is a closed topological embedding. -/
theorem isClosedEmbedding_coe_iteratedFiberProduct [TopologicalSpace M] [T2Space M]
    (hπ : Continuous π) (k : ℕ) :
    IsClosedEmbedding (Subtype.val : IteratedFiberProduct π k → (Fin k → Y)) :=
  .subtypeVal (isClosed_setOf_map_eq hπ k)

end Topology

section Manifold

variable {EY HY Y EM HM M : Type*}
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IY : ModelWithCorners ℝ EY HY} {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace Y] [ChartedSpace HY Y]
  [TopologicalSpace M] [ChartedSpace HM M]
  {n : ℕ∞ω}

private def iteratedOneHomeomorph {π : Y → M} (hπ : Continuous π) :
    IteratedFiberProduct π 1 ≃ₜ {p : M × Y // id p.1 = π p.2} where
  toFun y := ⟨(π (y.val 0), y.val 0), rfl⟩
  invFun p := ⟨fun _ ↦ p.val.2, fun _ _ ↦ rfl⟩
  left_inv y := Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
  right_inv p := Subtype.ext (Prod.ext p.property.symm rfl)
  continuous_toFun := ((hπ.comp (IteratedFiberProduct.continuous_eval 0)).prodMk
    (IteratedFiberProduct.continuous_eval 0)).subtype_mk _
  continuous_invFun := (continuous_pi fun _ ↦ continuous_subtypeVal.snd).subtype_mk _

private def iteratedStepHomeomorph {π : Y → M} (m : ℕ) :
    IteratedFiberProduct π (m + 2) ≃ₜ
      {p : IteratedFiberProduct π (m + 1) × Y // IteratedFiberProduct.baseProj p.1 = π p.2} where
  toFun y := ⟨(⟨Fin.init y.val, fun i j ↦ y.property i.castSucc j.castSucc⟩,
    y.val (Fin.last (m + 1))), y.property 0 (Fin.last (m + 1))⟩
  invFun p := ⟨Fin.snoc (α := fun _ ↦ Y) p.val.1.val p.val.2, by
    have hbase (i : Fin (m + 2)) :
        π (Fin.snoc (α := fun _ ↦ Y) p.val.1.val p.val.2 i) =
          IteratedFiberProduct.baseProj p.val.1 :=
      i.lastCases (by simp only [Fin.snoc_last]; exact p.property.symm)
        fun k ↦ by simp only [Fin.snoc_castSucc]; exact (p.val.1.property 0 k).symm
    exact fun i j ↦ (hbase i).trans (hbase j).symm⟩
  left_inv y := Subtype.ext (Fin.snoc_init_self y.val)
  right_inv p := by ext <;> simp
  continuous_toFun := (((continuous_pi fun k : Fin (m + 1) ↦
    IteratedFiberProduct.continuous_eval k.castSucc).subtype_mk _).prodMk
    (IteratedFiberProduct.continuous_eval (Fin.last (m + 1)))).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    induction i using Fin.lastCases with
    | last =>
      exact continuous_subtypeVal.snd.congr fun _ ↦ (Fin.snoc_last (α := fun _ ↦ Y) _ _).symm
    | cast k =>
      exact ((continuous_apply k).comp
        (continuous_subtypeVal.comp continuous_subtypeVal.fst)).congr
        fun _ ↦ (Fin.snoc_castSucc (α := fun _ ↦ Y) _ _ _).symm

omit [TopologicalSpace M] in
private theorem coe_iteratedStepHomeomorph_symm_apply {π : Y → M} (m : ℕ)
    (p : {p : IteratedFiberProduct π (m + 1) × Y // IteratedFiberProduct.baseProj p.1 = π p.2}) :
    ((iteratedStepHomeomorph (π := π) m).symm p : Fin (m + 2) → Y) =
      Fin.snoc (α := fun _ ↦ Y) p.val.1.val p.val.2 := (rfl)

variable [IsManifold IY n Y] [IsManifold IM n M]
  [IY.Boundaryless]
  [FiniteDimensional ℝ EY] [FiniteDimensional ℝ EM]

/-- **Local projection normal form for `IteratedFiberProduct`.** Around every point
`y : IteratedFiberProduct π (m + 1)`, there exist maximal-atlas charts `φ i` of `Y` around `y.1 i`
(whose product `OpenPartialHomeomorph.pi φ` belongs to the maximal atlas of `Fin (m + 1) → Y`) and
linear splittings `L i : EY ≃L[ℝ] EM × (Fin (dim Y - dim M) → ℝ)` over `extChartAt IM (baseProj y)`
such that, on `(OpenPartialHomeomorph.pi φ).source`, a tuple `z : Fin (m + 1) → Y` belongs to
`IteratedFiberProduct π (m + 1)` if and only if all its base-projection coordinates
`(L i ((φ i).extend IY (z i))).1` agree. The base `M` is not required to be boundaryless. -/
theorem exists_submersionCharts_iteratedFiberProduct {π : Y → M} (hn : 1 ≤ n)
    (hπ : Manifold.IsSubmersion IY IM n π) {m : ℕ}
    (y : IteratedFiberProduct π (m + 1)) :
    ∃ (φ : ∀ _ : Fin (m + 1), OpenPartialHomeomorph Y HY)
      (L : ∀ _ : Fin (m + 1), EY ≃L[ℝ] EM × (Fin (finrank ℝ EY - finrank ℝ EM) → ℝ)),
      y.val ∈ (OpenPartialHomeomorph.pi φ).source ∧
      OpenPartialHomeomorph.pi φ ∈
        IsManifold.maximalAtlas (ModelWithCorners.pi fun _ : Fin (m + 1) ↦ IY) n
          (Fin (m + 1) → Y) ∧
      (∀ i (w : Y), w ∈ (φ i).source →
        extChartAt IM (IteratedFiberProduct.baseProj y) (π w) =
          (L i ((φ i).extend IY w)).1) ∧
      ∀ z ∈ (OpenPartialHomeomorph.pi φ).source,
        (z ∈ range (Subtype.val : IteratedFiberProduct π (m + 1) → (Fin (m + 1) → Y)) ↔
          ∀ i j : Fin (m + 1),
            (L i ((φ i).extend IY (z i))).1 = (L j ((φ j).extend IY (z j))).1) := by
  choose φ L hyφ hφmax hφsub hφeq using fun i : Fin (m + 1) ↦ by
    simpa only [← IteratedFiberProduct.baseProj_eq_apply y i] using
      hπ.exists_domChart_mem_maximalAtlas_chartAt hn (y.val i)
  refine ⟨φ, L, fun i _ ↦ hyφ i, TauCeti.pi_mem_maximalAtlas hφmax, hφeq, fun z hz ↦ ?_⟩
  rw [mem_range_coe_iteratedFiberProduct_iff]
  have hzeq : ∀ i, (L i ((φ i).extend IY (z i))).1 =
      extChartAt IM (IteratedFiberProduct.baseProj y) (π (z i)) :=
    fun i ↦ (hφeq i (z i) (hz i trivial)).symm
  refine ⟨fun h i j ↦ by rw [hzeq i, hzeq j, h i j], fun h i j ↦ ?_⟩
  have hinj := h i j
  rw [hzeq i, hzeq j] at hinj
  exact (extChartAt IM (IteratedFiberProduct.baseProj y)).injOn
    ((extChartAt_source IM (IteratedFiberProduct.baseProj y)).symm ▸ hφsub i (hz i trivial))
    ((extChartAt_source IM (IteratedFiberProduct.baseProj y)).symm ▸ hφsub j (hz j trivial)) hinj

variable [IM.Boundaryless]

/-- **Manifold structure and smooth embedding of iterated submersion fibre products.** For a `C^n`
submersion `π : Y → M` (`1 ≤ n`) between finite-dimensional boundaryless real manifolds, the
`(m + 1)`-fold fibre product `IteratedFiberProduct π (m + 1)` carries a `C^n` manifold structure
of dimension `(m + 1) * dim Y - m * dim M` with its subspace topology, smoothly embedded into
`Fin (m + 1) → Y`, whose tangent image consists of tuples of tangent vectors with equal images
under `mfderiv IY IM π`. -/
theorem exists_isManifold_iteratedFiberProduct_isSmoothEmbedding {π : Y → M}
    (hn : 1 ≤ n) (hπ : Manifold.IsSubmersion IY IM n π) (m : ℕ) :
    ∃ cs : ChartedSpace (Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ)
        (IteratedFiberProduct π (m + 1)),
      letI := cs
      IsManifold 𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) n
        (IteratedFiberProduct π (m + 1)) ∧
      Manifold.IsSmoothEmbedding
        𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ)
        (ModelWithCorners.pi fun _ : Fin (m + 1) ↦ IY) n
        (Subtype.val : IteratedFiberProduct π (m + 1) → (Fin (m + 1) → Y)) ∧
      ∀ (y : IteratedFiberProduct π (m + 1))
        (v : TangentSpace (ModelWithCorners.pi fun _ : Fin (m + 1) ↦ IY) y.val),
        v ∈ (mfderiv
          𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ)
          (ModelWithCorners.pi fun _ : Fin (m + 1) ↦ IY)
          (Subtype.val : IteratedFiberProduct π (m + 1) → (Fin (m + 1) → Y)) y).range ↔
        ∀ i j : Fin (m + 1),
          mfderiv IY IM π (y.val i) (v i) =
            tangentSpaceCast IM (π (y.val j)) (π (y.val i)) (mfderiv IY IM π (y.val j) (v j)) := by
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have : IsManifold IY 1 Y := .of_le hn
  induction m with
  | zero =>
    let d₀ := finrank ℝ EM + finrank ℝ EY - finrank ℝ EM
    have hd₀ : d₀ = (0 + 1) * finrank ℝ EY - 0 * finrank ℝ EM := by omega
    rw [← hd₀]
    let := transverseFiberProductChartedSpace hn (contMDiff_id (I := IM)) hπ.contMDiff
      (fun p _ ↦ transverse_id_left π p)
    have := isManifold_transverseFiberProduct hn (contMDiff_id (I := IM)) hπ.contMDiff
      (fun p _ ↦ transverse_id_left π p)
    let e₀ := iteratedOneHomeomorph hπ.contMDiff.continuous
    let := e₀.pullbackChartedSpace (H := Fin d₀ → ℝ)
    have := e₀.pullback_isManifold 𝓘(ℝ, Fin d₀ → ℝ) n
    let Φ : IteratedFiberProduct π 1 ≃ₘ^n⟮𝓘(ℝ, Fin d₀ → ℝ),
        ModelWithCorners.pi (fun _ : Fin 1 ↦ IY)⟯ (Fin 1 → Y) :=
      ((e₀.pullbackDiffeomorph 𝓘(ℝ, Fin d₀ → ℝ) n).trans
        (transverseFiberProductIdLeftDiffeomorph hn hπ.contMDiff)).trans
        (Diffeomorph.piUnique (fun _ : Fin 1 ↦ IY) (fun _ : Fin 1 ↦ Y) n).symm
    have hΦcoe : (Φ : IteratedFiberProduct π 1 → (Fin 1 → Y)) = Subtype.val := by
      funext y i; rw [Fin.eq_zero i]
      simp only [Φ, Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.piUnique_symm_apply,
        uniqueElim_const, Homeomorph.coe_pullbackDiffeomorph]
      exact transverseFiberProductIdLeftDiffeomorph_apply hn hπ.contMDiff (e₀ y)
    have himm : Manifold.IsImmersion 𝓘(ℝ, Fin d₀ → ℝ)
        (ModelWithCorners.pi fun _ : Fin 1 ↦ IY) n
        (Subtype.val : IteratedFiberProduct π 1 → (Fin 1 → Y)) := by
      rw [← hΦcoe, ← comp_id (f := (Φ : IteratedFiberProduct π 1 → (Fin 1 → Y)))]
      exact Φ.isImmersion_comp hn Manifold.IsImmersion.id
    refine ⟨inferInstance, inferInstance, ⟨himm, IsEmbedding.subtypeVal⟩, fun y v ↦ ?_⟩
    rw [← hΦcoe]
    exact ⟨fun _ i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]; rfl,
      fun _ ↦ (Φ.isInvertible_mfderiv hn0).surjective v⟩
  | succ m ih =>
    obtain ⟨cs_m, hman_m, hemb_m, hrange_m⟩ := ih
    let := cs_m
    let d_m := (m + 1) * finrank ℝ EY - m * finrank ℝ EM
    let K_m := 𝓘(ℝ, Fin d_m → ℝ)
    let PI_m := ModelWithCorners.pi fun _ : Fin (m + 1) ↦ IY
    let PI_succ := ModelWithCorners.pi fun _ : Fin (m + 2) ↦ IY
    have hf : ContMDiff K_m IM n
        (IteratedFiberProduct.baseProj : IteratedFiberProduct π (m + 1) → M) :=
      hπ.contMDiff.comp ((contMDiff_apply (i := (0 : Fin (m + 1)))).comp hemb_m.contMDiff)
    have htrans := fun (p : IteratedFiberProduct π (m + 1) × Y)
      (_ : IteratedFiberProduct.baseProj p.1 = π p.2) ↦
        transverse_of_isSubmersion_right (IX := K_m) (f := IteratedFiberProduct.baseProj) hn hπ p
    let Q := {p : IteratedFiberProduct π (m + 1) × Y // IteratedFiberProduct.baseProj p.1 = π p.2}
    let d' := finrank ℝ (Fin d_m → ℝ) + finrank ℝ EY - finrank ℝ EM
    have hd' : d' = (m + 2) * finrank ℝ EY - (m + 1) * finrank ℝ EM := by
      dsimp only [d', d_m]
      rw [Module.finrank_fin_fun]
      rcases le_or_gt (m * finrank ℝ EM) ((m + 1) * finrank ℝ EY) with h | h
      · rw [← Nat.sub_add_comm h, Nat.sub_sub, Nat.succ_mul (m + 1) (finrank ℝ EY),
          Nat.succ_mul m (finrank ℝ EM)]
      · have h1 : (m + 1) * finrank ℝ EY - m * finrank ℝ EM = 0 := Nat.sub_eq_zero_of_le h.le
        have hlt : finrank ℝ EY < finrank ℝ EM := lt_of_not_ge fun hge ↦ by
          have := Nat.mul_le_mul_left m hge; rw [Nat.succ_mul m] at h; omega
        rw [h1, Nat.zero_add, Nat.sub_eq_zero_of_le hlt.le, eq_comm, Nat.sub_eq_zero_iff_le,
          Nat.succ_mul (m + 1) (finrank ℝ EY), Nat.succ_mul m (finrank ℝ EM)]
        omega
    rw [← hd']
    let := transverseFiberProductChartedSpace hn hf hπ.contMDiff htrans
    have := isManifold_transverseFiberProduct hn hf hπ.contMDiff htrans
    have hemb_Q := isSmoothEmbedding_coe_transverseFiberProduct hn hf hπ.contMDiff htrans
    have hrange_Q := mem_range_mfderiv_coe_transverseFiberProduct_iff hn hf hπ.contMDiff htrans
    let e_step := iteratedStepHomeomorph (π := π) m
    let := e_step.pullbackChartedSpace (H := Fin d' → ℝ)
    have := e_step.pullback_isManifold 𝓘(ℝ, Fin d' → ℝ) n
    let ψ := e_step.pullbackDiffeomorph 𝓘(ℝ, Fin d' → ℝ) n
    have hψ_coe : (ψ : IteratedFiberProduct π (m + 2) → Q) = e_step :=
      Homeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, Fin d' → ℝ) n e_step
    have he_step_cont : ContMDiff 𝓘(ℝ, Fin d' → ℝ) 𝓘(ℝ, Fin d' → ℝ) n e_step :=
      hψ_coe ▸ ψ.contMDiff
    have he_step_inv : ∀ y : IteratedFiberProduct π (m + 2),
        (mfderiv 𝓘(ℝ, Fin d' → ℝ) 𝓘(ℝ, Fin d' → ℝ) e_step y).IsInvertible :=
      fun y ↦ hψ_coe ▸ ψ.isInvertible_mfderiv hn0
    let snocD := Diffeomorph.piSnoc (fun _ : Fin (m + 2) ↦ IY) (fun _ : Fin (m + 2) ↦ Y) n
    have hfactor : (Subtype.val : IteratedFiberProduct π (m + 2) → (Fin (m + 2) → Y)) =
        snocD ∘ Prod.map Subtype.val id ∘ (Subtype.val : Q → _) ∘ e_step := by
      funext y; simp only [Function.comp_apply, snocD, Diffeomorph.piSnoc_apply]
      exact (Fin.snoc_init_self y.val).symm
    have hcont_coe : ContMDiff 𝓘(ℝ, Fin d' → ℝ) PI_succ n
        (Subtype.val : IteratedFiberProduct π (m + 2) → (Fin (m + 2) → Y)) := by
      rw [hfactor]
      exact snocD.contMDiff.comp
        ((hemb_m.contMDiff.prodMap contMDiff_id).comp (hemb_Q.contMDiff.comp he_step_cont))
    -- Compute the differential of `Subtype.val` along the four-step factorization.
    have hmf_coe : ∀ (y : IteratedFiberProduct π (m + 2)) (ξ : TangentSpace 𝓘(ℝ, Fin d' → ℝ) y),
        mfderiv 𝓘(ℝ, Fin d' → ℝ) PI_succ Subtype.val y ξ = Fin.snoc (α := fun _ ↦ EY)
          (mfderiv K_m PI_m Subtype.val (e_step y).val.1
            (mfderiv 𝓘(ℝ, Fin d' → ℝ) (K_m.prod IY) Subtype.val (e_step y)
              (mfderiv 𝓘(ℝ, Fin d' → ℝ) 𝓘(ℝ, Fin d' → ℝ) e_step y ξ)).1)
          (mfderiv 𝓘(ℝ, Fin d' → ℝ) (K_m.prod IY) Subtype.val (e_step y)
            (mfderiv 𝓘(ℝ, Fin d' → ℝ) 𝓘(ℝ, Fin d' → ℝ) e_step y ξ)).2 := by
      intro y ξ
      have : IsManifold K_m 1 (IteratedFiberProduct π (m + 1)) := .of_le hn
      let q : Q := e_step y
      have hed := (he_step_cont y).mdifferentiableAt hn0
      have hQd := (hemb_Q.contMDiff q).mdifferentiableAt hn0
      have hmd := ((hemb_m.contMDiff.prodMap (contMDiff_id (I := IY))) q.val).mdifferentiableAt hn0
      have hsnocd := (snocD.contMDiff (q.val.1.val, q.val.2)).mdifferentiableAt hn0
      rw [hfactor, mfderiv_comp_apply y hsnocd (hmd.comp y (hQd.comp y hed)),
        mfderiv_comp_apply y hmd (hQd.comp y hed), mfderiv_comp_apply y hQd hed]
      let v := mfderiv 𝓘(ℝ, Fin d' → ℝ) (K_m.prod IY) Subtype.val q
        ((mfderiv 𝓘(ℝ, Fin d' → ℝ) 𝓘(ℝ, Fin d' → ℝ) e_step y) ξ)
      have hprod' : mfderiv (K_m.prod IY) (PI_m.prod IY) (Prod.map Subtype.val id) q.val v =
          (mfderiv K_m PI_m Subtype.val q.val.1 v.1, v.2) := by
        have h1 := mfderiv_prodMap (p := q.val)
          ((hemb_m.contMDiff q.val.1).mdifferentiableAt hn0) (mdifferentiableAt_id (I := IY))
        rw [mfderiv_id] at h1; let w : TangentSpace K_m q.val.1 × TangentSpace IY q.val.2 := v
        exact (DFunLike.congr_fun h1 v).trans <| (congrFun (ContinuousLinearMap.coe_prodMap' _ _)
          w).trans ((Prod.map_apply' _ _ w).trans (congrArg _ (ContinuousLinearMap.id_apply w.2)))
      exact (congrArg (mfderiv (PI_m.prod IY) PI_succ snocD (q.val.1.val, q.val.2)) hprod').trans
        (Diffeomorph.mfderiv_piSnoc_apply (fun _ : Fin (m + 2) ↦ IY) (fun _ : Fin (m + 2) ↦ Y)
          n (q.val.1.val, q.val.2) _ _)
    have himm : Manifold.IsImmersion 𝓘(ℝ, Fin d' → ℝ) PI_succ n
        (Subtype.val : IteratedFiberProduct π (m + 2) → (Fin (m + 2) → Y)) := by
      refine hcont_coe.isImmersion_of_injective_mfderiv hn fun y ξ₁ ξ₂ hξ ↦ ?_
      have hsnoc := (hmf_coe y ξ₁).symm.trans (hξ.trans (hmf_coe y ξ₂))
      have hinit := (Fin.init_snoc (α := fun _ ↦ EY) _ _).symm.trans
        ((congrArg Fin.init hsnoc).trans (Fin.init_snoc (α := fun _ ↦ EY) _ _))
      have hlast := (Fin.snoc_last (α := fun _ ↦ EY) _ _).symm.trans
        ((congrFun hsnoc (Fin.last (m + 1))).trans (Fin.snoc_last (α := fun _ ↦ EY) _ _))
      have hpair := Prod.ext
        ((hemb_m.isImmersion.isImmersionAt (e_step y).val.1).mfderiv_injective hn0 hinit) hlast
      exact (he_step_inv y).injective
        ((hemb_Q.isImmersion.isImmersionAt (e_step y)).mfderiv_injective hn0 hpair)
    refine ⟨inferInstance, inferInstance, ⟨himm, IsEmbedding.subtypeVal⟩, fun y v ↦ ?_⟩
    -- Identify the differential of `baseProj` at `p₁ = (e_step y).1.1` through the `0`-th factor.
    let p₁ : IteratedFiberProduct π (m + 1) := (e_step y).val.1
    have hmf_base : ∀ ζ : TangentSpace K_m p₁,
        mfderiv K_m IM IteratedFiberProduct.baseProj p₁ ζ = mfderiv IY IM π (y.val 0)
          ((mfderiv K_m PI_m Subtype.val p₁ ζ : Fin (m + 1) → EY) 0) := fun ζ ↦ by
      have he0 := (TauCeti.hasMFDerivAt_apply (I := fun _ : Fin (m + 1) ↦ IY)
        (0 : Fin (m + 1)) p₁.val).mdifferentiableAt
      have hπd := (hπ.contMDiff (p₁.val 0)).mdifferentiableAt hn0
      have hc1 := mfderiv_comp p₁ (hπd.comp p₁.val he0)
        ((hemb_m.contMDiff p₁).mdifferentiableAt hn0)
      have hc2 := mfderiv_comp p₁.val hπd he0; rw [TauCeti.mfderiv_apply] at hc2
      exact DFunLike.congr_fun
        (hc1.trans (congrArg (·.comp (mfderiv K_m PI_m Subtype.val p₁)) hc2)) ζ
    constructor
    · rintro ⟨ξ, hξ⟩
      let η := mfderiv 𝓘(ℝ, Fin d' → ℝ) 𝓘(ℝ, Fin d' → ℝ) e_step y ξ
      let pair := mfderiv 𝓘(ℝ, Fin d' → ℝ) (K_m.prod IY) Subtype.val (e_step y) η
      let u : Fin (m + 1) → EY := mfderiv K_m PI_m Subtype.val p₁ pair.1
      have hv_eq : v = Fin.snoc (α := fun _ ↦ EY) u pair.2 := hξ.symm.trans (hmf_coe y ξ)
      have hQmem := (hmf_base pair.1).symm.trans ((hrange_Q (e_step y) pair).1 ⟨η, rfl⟩)
      have humem := (hrange_m p₁ u).1 ⟨pair.1, rfl⟩
      -- Every coordinate agrees with coordinate `0` after transporting to `π (y.1 0)`.
      have h0 : ∀ i : Fin (m + 2),
          tangentSpaceCast IM (π (y.val i)) (π (y.val 0)) (mfderiv IY IM π (y.val i) (v i)) =
            mfderiv IY IM π (y.val 0) (u 0) := fun i ↦ by
        rw [hv_eq]
        induction i using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact hQmem.symm
        | cast k => simp only [Fin.snoc_castSucc]; exact (humem 0 k).symm
      exact fun i j ↦ (eq_tangentSpaceCast_iff_tangentSpaceCast_eq (y.property i 0)
        (y.property j 0)).2 ((h0 i).trans (h0 j).symm)
    · intro hv
      obtain ⟨ζ, hζ⟩ := (hrange_m p₁ (Fin.init v)).2 fun i j ↦ hv i.castSucc j.castSucc
      rw [ContinuousLinearMap.coe_coe] at hζ
      have hQcond := (hmf_base ζ).trans
        ((congrArg (mfderiv IY IM π (y.val 0)) (congrFun hζ 0)).trans (hv 0 (Fin.last (m + 1))))
      obtain ⟨η, hη⟩ := (hrange_Q (e_step y) (ζ, v (Fin.last (m + 1)))).2 hQcond
      rw [ContinuousLinearMap.coe_coe] at hη
      obtain ⟨ξ, hξ⟩ := (he_step_inv y).surjective η
      refine ⟨ξ, (hmf_coe y ξ).trans ?_⟩
      rw [hξ, hη, hζ]; exact Fin.snoc_init_self v

section ChosenAtlas

variable {π : Y → M} (hn : 1 ≤ n) (hπ : Manifold.IsSubmersion IY IM n π)

/-- The canonical `C^n` atlas on `IteratedFiberProduct π (m + 1)`, constructed by iterating
`TauCeti.transverseFiberProductChartedSpace` along `IteratedFiberProduct.baseProj` and `π`. It uses
the subspace topology inherited from `Fin (m + 1) → Y` and is a named definition rather than a
global instance. -/
@[instance_reducible]
noncomputable def iteratedFiberProductChartedSpace (m : ℕ) :
    ChartedSpace (Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ)
      (IteratedFiberProduct π (m + 1)) :=
  (exists_isManifold_iteratedFiberProduct_isSmoothEmbedding hn hπ m).choose

/-- With its chosen atlas, `IteratedFiberProduct π (m + 1)` is a `C^n` manifold of dimension
`(m + 1) * dim Y - m * dim M`. -/
theorem isManifold_iteratedFiberProduct (m : ℕ) :
    letI := iteratedFiberProductChartedSpace hn hπ m
    IsManifold 𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) n
      (IteratedFiberProduct π (m + 1)) :=
  (exists_isManifold_iteratedFiberProduct_isSmoothEmbedding hn hπ m).choose_spec.1

/-- With its chosen atlas, the inclusion of `IteratedFiberProduct π (m + 1)` into `Fin (m + 1) → Y`
is a `C^n` smooth embedding. -/
theorem isSmoothEmbedding_coe_iteratedFiberProduct (m : ℕ) :
    letI := iteratedFiberProductChartedSpace hn hπ m
    Manifold.IsSmoothEmbedding
      𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ)
      (ModelWithCorners.pi fun _ : Fin (m + 1) ↦ IY) n
      (Subtype.val : IteratedFiberProduct π (m + 1) → (Fin (m + 1) → Y)) :=
  (exists_isManifold_iteratedFiberProduct_isSmoothEmbedding hn hπ m).choose_spec.2.1

/-- A tangent tuple in `Fin (m + 1) → Y` lies in the tangent image of
`IteratedFiberProduct π (m + 1)` if and only if all its coordinates have equal images under
`mfderiv IY IM π`. -/
theorem mem_range_mfderiv_coe_iteratedFiberProduct_iff (m : ℕ) :
    letI := iteratedFiberProductChartedSpace hn hπ m
    ∀ (y : IteratedFiberProduct π (m + 1))
      (v : TangentSpace (ModelWithCorners.pi fun _ : Fin (m + 1) ↦ IY) y.val),
      v ∈ (mfderiv
        𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ)
        (ModelWithCorners.pi fun _ : Fin (m + 1) ↦ IY)
        (Subtype.val : IteratedFiberProduct π (m + 1) → (Fin (m + 1) → Y)) y).range ↔
      ∀ i j : Fin (m + 1),
        mfderiv IY IM π (y.val i) (v i) =
          tangentSpaceCast IM (π (y.val j)) (π (y.val i)) (mfderiv IY IM π (y.val j) (v j)) :=
  (exists_isManifold_iteratedFiberProduct_isSmoothEmbedding hn hπ m).choose_spec.2.2

/-- **Pointwise smooth universal property of `IteratedFiberProduct`.** For `m' ≤ n`, a map into
`IteratedFiberProduct π (m + 1)` is `C^{m'}` at `x` if and only if each coordinate map into `Y` is
`C^{m'}` at `x`. No separate continuity assumption is required. -/
theorem contMDiffAt_iteratedFiberProduct_iff {EX HX X : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    {m : ℕ} {m' : ℕ∞ω} (hm' : m' ≤ n) {f : X → IteratedFiberProduct π (m + 1)} {x : X} :
    letI := iteratedFiberProductChartedSpace hn hπ m
    ContMDiffAt IX 𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) m' f x ↔
      ∀ i : Fin (m + 1), ContMDiffAt IX IY m' (fun x ↦ IteratedFiberProduct.eval i (f x)) x := by
  let := iteratedFiberProductChartedSpace hn hπ m
  rw [((isSmoothEmbedding_coe_iteratedFiberProduct hn hπ m).of_le hm').contMDiffAt_iff_comp,
    contMDiffAt_pi_iff]
  simp only [Function.comp_apply, IteratedFiberProduct.eval_apply]

/-- **Smooth universal property of `IteratedFiberProduct`.** For `m' ≤ n`, a map into
`IteratedFiberProduct π (m + 1)` is `C^{m'}` if and only if each coordinate map into `Y` is
`C^{m'}`. No separate continuity assumption is required. -/
theorem contMDiff_iteratedFiberProduct_iff {EX HX X : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    {m : ℕ} {m' : ℕ∞ω} (hm' : m' ≤ n) {f : X → IteratedFiberProduct π (m + 1)} :
    letI := iteratedFiberProductChartedSpace hn hπ m
    ContMDiff IX 𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) m' f ↔
      ∀ i : Fin (m + 1), ContMDiff IX IY m' (fun x ↦ IteratedFiberProduct.eval i (f x)) :=
  (forall_congr' fun _ ↦ contMDiffAt_iteratedFiberProduct_iff hn hπ hm').trans forall_comm

/-- **Smooth universal property on subsets of `IteratedFiberProduct`.** For `m' ≤ n`, a map into
`IteratedFiberProduct π (m + 1)` is `C^{m'}` on a subset `s` if and only if each coordinate map
into `Y` is `C^{m'}` on `s`. No separate continuity assumption is required. -/
theorem contMDiffOn_iteratedFiberProduct_iff {EX HX X : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    {m : ℕ} {m' : ℕ∞ω} (hm' : m' ≤ n) {f : X → IteratedFiberProduct π (m + 1)} {s : Set X} :
    letI := iteratedFiberProductChartedSpace hn hπ m
    ContMDiffOn IX 𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) m' f s ↔
      ∀ i : Fin (m + 1),
        ContMDiffOn IX IY m' (fun x ↦ IteratedFiberProduct.eval i (f x)) s := by
  let := iteratedFiberProductChartedSpace hn hπ m
  rw [((isSmoothEmbedding_coe_iteratedFiberProduct hn hπ m).of_le hm').contMDiffOn_iff_comp,
    contMDiffOn_pi_iff]; simp only [Function.comp_apply, IteratedFiberProduct.eval_apply]

/-- **Within-set pointwise smooth universal property of `IteratedFiberProduct`.** For `m' ≤ n`,
a map into `IteratedFiberProduct π (m + 1)` is `C^{m'}` within `s` at `x` if and only if each
coordinate map into `Y` is `C^{m'}` within `s` at `x`. No separate continuity assumption is
required. -/
theorem contMDiffWithinAt_iteratedFiberProduct_iff {EX HX X : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    {m : ℕ} {m' : ℕ∞ω} (hm' : m' ≤ n) {f : X → IteratedFiberProduct π (m + 1)}
    {s : Set X} {x : X} :
    letI := iteratedFiberProductChartedSpace hn hπ m
    ContMDiffWithinAt IX 𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) m' f s x ↔
      ∀ i : Fin (m + 1),
        ContMDiffWithinAt IX IY m' (fun x ↦ IteratedFiberProduct.eval i (f x)) s x := by
  let := iteratedFiberProductChartedSpace hn hπ m
  rw [((isSmoothEmbedding_coe_iteratedFiberProduct hn hπ m).of_le hm').contMDiffWithinAt_iff_comp,
    contMDiffWithinAt_pi_iff]; simp only [Function.comp_apply, IteratedFiberProduct.eval_apply]

/-- Every factor projection `eval i : Y^[m + 1] → Y` is `C^{m'}` for `m' ≤ n`. -/
theorem contMDiff_eval {m : ℕ} {m' : ℕ∞ω} (hm' : m' ≤ n) (i : Fin (m + 1)) :
    letI := iteratedFiberProductChartedSpace hn hπ m
    ContMDiff 𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) IY m'
      (IteratedFiberProduct.eval i : IteratedFiberProduct π (m + 1) → Y) := by
  let := iteratedFiberProductChartedSpace hn hπ m
  exact (contMDiff_apply (i := i)).comp
    ((isSmoothEmbedding_coe_iteratedFiberProduct hn hπ m).contMDiff.of_le hm')

/-- The diagonal map `const (m + 1) : Y → Y^[m + 1]` is `C^{m'}` for `m' ≤ n`. -/
theorem contMDiff_const {m : ℕ} {m' : ℕ∞ω} (hm' : m' ≤ n) :
    letI := iteratedFiberProductChartedSpace hn hπ m
    ContMDiff IY 𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) m'
      (IteratedFiberProduct.const (π := π) (m + 1)) :=
  (contMDiff_iteratedFiberProduct_iff hn hπ hm').2 fun _ ↦ contMDiff_id

/-- For `m : ℕ`, the constant-tuple map `IteratedFiberProduct.const (m + 1)` is a `C^n` smooth
embedding into `IteratedFiberProduct π (m + 1)`, with `eval 0` as a `C^n` left inverse. -/
theorem isSmoothEmbedding_const (m : ℕ) :
    letI := iteratedFiberProductChartedSpace hn hπ m
    Manifold.IsSmoothEmbedding IY
      𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) n
      (IteratedFiberProduct.const (π := π) (m + 1)) := by
  let := iteratedFiberProductChartedSpace hn hπ m; have := isManifold_iteratedFiberProduct hn hπ m
  exact (contMDiff_const hn hπ le_rfl).isSmoothEmbedding_of_leftInverse hn
    (contMDiff_eval hn hπ hn 0) fun y ↦ IteratedFiberProduct.eval_const 0 y

/-- The base projection `baseProj : Y^[m + 1] → M` is `C^{m'}` for `m' ≤ n`. -/
theorem contMDiff_baseProj {m : ℕ} {m' : ℕ∞ω} (hm' : m' ≤ n) :
    letI := iteratedFiberProductChartedSpace hn hπ m
    ContMDiff 𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) IM m'
      (IteratedFiberProduct.baseProj : IteratedFiberProduct π (m + 1) → M) := by
  let := iteratedFiberProductChartedSpace hn hπ m
  exact (hπ.contMDiff.of_le hm').comp (contMDiff_eval hn hπ hm' 0)

/-- The differential of `eval i` at `y` is the `i`-th coordinate of the differential of
`Subtype.val`. -/
theorem mfderiv_eval_apply {m : ℕ} (y : IteratedFiberProduct π (m + 1)) (i : Fin (m + 1))
    (ξ : letI := iteratedFiberProductChartedSpace hn hπ m
      TangentSpace 𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) y) :
    letI := iteratedFiberProductChartedSpace hn hπ m
    mfderiv 𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) IY
      (IteratedFiberProduct.eval i) y ξ =
      mfderiv 𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ)
        (ModelWithCorners.pi fun _ : Fin (m + 1) ↦ IY) Subtype.val y ξ i := by
  let := iteratedFiberProductChartedSpace hn hπ m
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have hcomp := mfderiv_comp y (TauCeti.hasMFDerivAt_apply i y.val).mdifferentiableAt
    (((isSmoothEmbedding_coe_iteratedFiberProduct hn hπ m).contMDiff y).mdifferentiableAt hn0)
  rw [TauCeti.mfderiv_apply] at hcomp; exact DFunLike.congr_fun hcomp ξ

/-- Every family of tangent vectors `(v i)` along `y : IteratedFiberProduct π (m + 1)` with equal
images under `mfderiv IY IM π` arises from a tangent vector `ξ` of `IteratedFiberProduct π (m + 1)`
under the differentials of `eval i`. -/
theorem exists_mfderiv_eval_eq_of_iteratedFiberProduct {m : ℕ}
    (y : IteratedFiberProduct π (m + 1)) (v : ∀ i : Fin (m + 1), TangentSpace IY (y.val i))
    (hv : ∀ i j : Fin (m + 1),
      mfderiv IY IM π (y.val i) (v i) =
        tangentSpaceCast IM (π (y.val j)) (π (y.val i)) (mfderiv IY IM π (y.val j) (v j))) :
    letI := iteratedFiberProductChartedSpace hn hπ m
    ∃ ξ, ∀ i : Fin (m + 1),
      mfderiv 𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) IY
        (IteratedFiberProduct.eval i) y ξ = v i := by
  let := iteratedFiberProductChartedSpace hn hπ m
  obtain ⟨ξ, hξ⟩ := (mem_range_mfderiv_coe_iteratedFiberProduct_iff hn hπ m y v).2 hv
  exact ⟨ξ, fun i ↦ (mfderiv_eval_apply hn hπ y i ξ).trans (congrFun hξ i)⟩

/-- A tangent vector of `IteratedFiberProduct π (m + 1)` is zero when the differentials of all
factor projections `eval i` vanish on it. -/
theorem eq_zero_of_mfderiv_eval_iteratedFiberProduct {m : ℕ}
    (y : IteratedFiberProduct π (m + 1)) :
    letI := iteratedFiberProductChartedSpace hn hπ m
    ∀ ξ : TangentSpace 𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) y,
      (∀ i : Fin (m + 1),
        mfderiv 𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) IY
          (IteratedFiberProduct.eval i) y ξ = 0) →
      ξ = 0 := by
  let := iteratedFiberProductChartedSpace hn hπ m
  intro ξ hξ
  have hi := isSmoothEmbedding_coe_iteratedFiberProduct hn hπ m
  refine (injective_iff_map_eq_zero _).1
    ((hi.isImmersion.isImmersionAt y).mfderiv_injective (ne_of_gt (zero_lt_one.trans_le hn)))
    ξ (funext fun i ↦ (mfderiv_eval_apply hn hπ y i ξ).symm.trans (hξ i))

/-- **Every factor projection is a surjective submersion.** On `IteratedFiberProduct π (m + 1)`,
each coordinate projection `eval i : Y^[m + 1] → Y` is a `C^n` submersion. -/
theorem isSubmersion_eval {m : ℕ} (i : Fin (m + 1)) :
    letI := iteratedFiberProductChartedSpace hn hπ m
    Manifold.IsSubmersion
      𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) IY n
      (IteratedFiberProduct.eval i : IteratedFiberProduct π (m + 1) → Y) := by
  let := iteratedFiberProductChartedSpace hn hπ m
  have := isManifold_iteratedFiberProduct hn hπ m
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  refine ((contMDiff_eval hn hπ le_rfl i).isSubmersionOfComplement_of_surjective_mfderiv hn
    fun y u ↦ ?_).isSubmersion
  let w₀ : TangentSpace IM (π (y.val i)) := mfderiv IY IM π (y.val i) u
  have hsurj : ∀ j : Fin (m + 1),
      ∃ v_j : TangentSpace IY (y.val j),
        (j = i → tangentSpaceCast IY (y.val j) (y.val i) v_j = u) ∧
          tangentSpaceCast IM (π (y.val j)) (π (y.val i)) (mfderiv IY IM π (y.val j) v_j) = w₀ := by
    intro j
    by_cases hji : j = i
    · subst hji; exact ⟨u, fun _ ↦ rfl, rfl⟩
    · obtain ⟨v_j, hv_j⟩ := ((tangentSpaceCast IM (π (y.val j)) (π (y.val i))).surjective.comp
        (hπ.surjective_mfderiv hn0 (y.val j))) w₀
      exact ⟨v_j, fun h ↦ (hji h).elim, hv_j⟩
  choose v hv_eq hv_map using hsurj
  have hcompat : ∀ j₁ j₂ : Fin (m + 1),
      mfderiv IY IM π (y.val j₁) (v j₁) =
        tangentSpaceCast IM (π (y.val j₂)) (π (y.val j₁)) (mfderiv IY IM π (y.val j₂) (v j₂)) :=
    fun j₁ j₂ ↦ (eq_tangentSpaceCast_iff_tangentSpaceCast_eq (y.property j₁ i) (y.property j₂ i)).2
      ((hv_map j₁).trans (hv_map j₂).symm)
  obtain ⟨ξ, hξ⟩ := exists_mfderiv_eval_eq_of_iteratedFiberProduct hn hπ y v hcompat
  exact ⟨ξ, (hξ i).trans (hv_eq i rfl)⟩

/-- **The composite base projection is a submersion.** On `IteratedFiberProduct π (m + 1)`,
`IteratedFiberProduct.baseProj : Y^[m + 1] → M` is a `C^n` submersion, obtained as `π ∘ eval 0`.
-/
theorem isSubmersion_baseProj (m : ℕ) :
    letI := iteratedFiberProductChartedSpace hn hπ m
    Manifold.IsSubmersion
      𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) IM n
      (IteratedFiberProduct.baseProj : IteratedFiberProduct π (m + 1) → M) := by
  let := iteratedFiberProductChartedSpace hn hπ m; have := isManifold_iteratedFiberProduct hn hπ m
  have hcomp : (IteratedFiberProduct.baseProj : IteratedFiberProduct π (m + 1) → M) =
      π ∘ IteratedFiberProduct.eval 0 :=
    funext fun y ↦ (IteratedFiberProduct.map_eval_eq_baseProj y 0).symm
  rw [hcomp]; exact hπ.comp (isSubmersion_eval hn hπ 0)

/-! ### Canonical diffeomorphisms for `k = 1`, `k = 2`, and arbitrary splittings -/

/-- The one-fold fibre product `IteratedFiberProduct π 1` is `C^n` diffeomorphic to `Y` via
evaluation at `0`, with inverse `const 1`. -/
noncomputable def iteratedFiberProductOneDiffeomorph :
    letI := iteratedFiberProductChartedSpace hn hπ 0
    IteratedFiberProduct π 1 ≃ₘ^n⟮
      𝓘(ℝ, Fin ((0 + 1) * finrank ℝ EY - 0 * finrank ℝ EM) → ℝ), IY⟯ Y := by
  letI := iteratedFiberProductChartedSpace hn hπ 0; exact {
    toFun := IteratedFiberProduct.eval 0, invFun := IteratedFiberProduct.const 1
    left_inv := fun y ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)
    right_inv := fun _ ↦ rfl
    contMDiff_toFun := contMDiff_eval hn hπ le_rfl 0
    contMDiff_invFun := contMDiff_const hn hπ le_rfl }

/-- `iteratedFiberProductOneDiffeomorph` evaluates at coordinate `0`. -/
@[simp]
theorem iteratedFiberProductOneDiffeomorph_apply (y : IteratedFiberProduct π 1) :
    letI := iteratedFiberProductChartedSpace hn hπ 0
    iteratedFiberProductOneDiffeomorph hn hπ y = IteratedFiberProduct.eval 0 y := (rfl)

/-- The inverse of `iteratedFiberProductOneDiffeomorph` is the diagonal `const 1`. -/
@[simp]
theorem iteratedFiberProductOneDiffeomorph_symm_apply (z : Y) :
    letI := iteratedFiberProductChartedSpace hn hπ 0
    (iteratedFiberProductOneDiffeomorph hn hπ).symm z = IteratedFiberProduct.const 1 z := (rfl)

/-- The two-fold fibre product `IteratedFiberProduct π 2` is `C^n` diffeomorphic to the binary
transverse fibre product `{p : Y × Y // π p.1 = π p.2}` via `y ↦ (y₀, y₁)`. -/
noncomputable def iteratedFiberProductTwoDiffeomorph :
    letI := iteratedFiberProductChartedSpace hn hπ 1
    letI := transverseFiberProductChartedSpace hn hπ.contMDiff hπ.contMDiff
      (fun p _ ↦ transverse_of_isSubmersion_right hn hπ p)
    IteratedFiberProduct π 2 ≃ₘ^n⟮
      𝓘(ℝ, Fin ((1 + 1) * finrank ℝ EY - 1 * finrank ℝ EM) → ℝ),
      𝓘(ℝ, Fin (finrank ℝ EY + finrank ℝ EY - finrank ℝ EM) → ℝ)⟯
      {p : Y × Y // π p.1 = π p.2} := by
  letI := iteratedFiberProductChartedSpace hn hπ 1
  letI := transverseFiberProductChartedSpace hn hπ.contMDiff hπ.contMDiff
    (fun p _ ↦ transverse_of_isSubmersion_right hn hπ p)
  have hemb := isSmoothEmbedding_coe_transverseFiberProduct hn hπ.contMDiff hπ.contMDiff
    (fun p _ ↦ transverse_of_isSubmersion_right hn hπ p)
  refine {
    toFun := fun y ↦
      ⟨(IteratedFiberProduct.eval 0 y, IteratedFiberProduct.eval 1 y), y.property 0 1⟩
    invFun := fun p ↦ ⟨![p.val.1, p.val.2], fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [p.property]⟩
    left_inv := fun y ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
    right_inv := fun _ ↦ rfl
    contMDiff_toFun := hemb.contMDiff_iff_comp.2
      ((contMDiff_eval hn hπ le_rfl 0).prodMk (contMDiff_eval hn hπ le_rfl 1))
    contMDiff_invFun := (contMDiff_iteratedFiberProduct_iff hn hπ le_rfl).2 fun i ↦ by
      fin_cases i; exacts [hemb.contMDiff.fst, hemb.contMDiff.snd] }

/-- `iteratedFiberProductTwoDiffeomorph` sends `y` to the pair `(eval 0 y, eval 1 y)`. -/
@[simp]
theorem coe_iteratedFiberProductTwoDiffeomorph_apply (y : IteratedFiberProduct π 2) :
    letI := iteratedFiberProductChartedSpace hn hπ 1
    letI := transverseFiberProductChartedSpace hn hπ.contMDiff hπ.contMDiff
      (fun p _ ↦ transverse_of_isSubmersion_right hn hπ p)
    (iteratedFiberProductTwoDiffeomorph hn hπ y : Y × Y) =
      (IteratedFiberProduct.eval 0 y, IteratedFiberProduct.eval 1 y) := (rfl)

/-- The inverse of `iteratedFiberProductTwoDiffeomorph` sends `p` to the two-tuple
`![p.1.1, p.1.2]`. -/
@[simp]
theorem coe_iteratedFiberProductTwoDiffeomorph_symm_apply
    (p : {p : Y × Y // π p.1 = π p.2}) :
    letI := iteratedFiberProductChartedSpace hn hπ 1
    letI := transverseFiberProductChartedSpace hn hπ.contMDiff hπ.contMDiff
      (fun p _ ↦ transverse_of_isSubmersion_right hn hπ p)
    ((iteratedFiberProductTwoDiffeomorph hn hπ).symm p : Fin 2 → Y) = ![p.val.1, p.val.2] := (rfl)

-- Bundled `ChartedSpace` setup for splitting `IteratedFiberProduct π (m₁ + m₂ + 2)`.
local macro "splitCS" m₁:term:max m₂:term:max : term =>
  `(letI := iteratedFiberProductChartedSpace hn hπ $m₁
    letI := iteratedFiberProductChartedSpace hn hπ $m₂
    haveI := isManifold_iteratedFiberProduct hn hπ $m₁
    haveI := isManifold_iteratedFiberProduct hn hπ $m₂
    transverseFiberProductChartedSpace hn
      (contMDiff_baseProj hn hπ (m := $m₁) le_rfl) (contMDiff_baseProj hn hπ (m := $m₂) le_rfl)
      (fun p _ ↦ transverse_of_isSubmersion_right hn (isSubmersion_baseProj hn hπ $m₂) p))

/-- **Independence of the order of iteration.** Splitting an `(m₁ + m₂ + 2)`-tuple into its first
`m₁ + 1` and last `m₂ + 1` coordinates defines a `C^n` diffeomorphism from
`IteratedFiberProduct π (m₁ + m₂ + 2)` onto the binary transverse fibre product of
`IteratedFiberProduct π (m₁ + 1)` and `IteratedFiberProduct π (m₂ + 1)` over `M`. In particular,
left iteration (`m₁ = 0`), right iteration (`m₂ = 0`), and arbitrary parenthesizations produce
canonically diffeomorphic manifolds. -/
noncomputable def iteratedFiberProductSplitDiffeomorph (m₁ m₂ : ℕ) :
    letI := iteratedFiberProductChartedSpace hn hπ (m₁ + m₂ + 1); letI := splitCS m₁ m₂
    IteratedFiberProduct π (m₁ + m₂ + 2) ≃ₘ^n⟮
      𝓘(ℝ, Fin ((m₁ + m₂ + 2) * finrank ℝ EY - (m₁ + m₂ + 1) * finrank ℝ EM) → ℝ),
      𝓘(ℝ, Fin (finrank ℝ (Fin ((m₁ + 1) * finrank ℝ EY - m₁ * finrank ℝ EM) → ℝ) +
        finrank ℝ (Fin ((m₂ + 1) * finrank ℝ EY - m₂ * finrank ℝ EM) → ℝ) -
        finrank ℝ EM) → ℝ)⟯
      {p : IteratedFiberProduct π (m₁ + 1) × IteratedFiberProduct π (m₂ + 1) //
        IteratedFiberProduct.baseProj p.1 = IteratedFiberProduct.baseProj p.2} := by
  letI := iteratedFiberProductChartedSpace hn hπ m₁
  letI := iteratedFiberProductChartedSpace hn hπ m₂
  letI := iteratedFiberProductChartedSpace hn hπ (m₁ + m₂ + 1); letI := splitCS m₁ m₂
  haveI := isManifold_iteratedFiberProduct hn hπ m₁
  haveI := isManifold_iteratedFiberProduct hn hπ m₂
  have hemb := isSmoothEmbedding_coe_transverseFiberProduct hn
    (contMDiff_baseProj hn hπ (m := m₁) le_rfl) (contMDiff_baseProj hn hπ (m := m₂) le_rfl)
    (fun p _ ↦ transverse_of_isSubmersion_right hn (isSubmersion_baseProj hn hπ m₂) p)
  let castEquiv : Fin ((m₁ + 1) + (m₂ + 1)) ≃ Fin (m₁ + m₂ + 2) := finCongr (by omega)
  refine {
    toFun := fun y ↦
      ⟨(⟨fun i ↦ y.val (castEquiv (Fin.castAdd (m₂ + 1) i)), fun _ _ ↦ y.property _ _⟩,
        ⟨fun j ↦ y.val (castEquiv (Fin.natAdd (m₁ + 1) j)), fun _ _ ↦ y.property _ _⟩),
        y.property _ _⟩
    invFun := fun p ↦ ⟨fun k ↦ Fin.append p.val.1.val p.val.2.val (castEquiv.symm k), by
      have hbase (r : Fin ((m₁ + 1) + (m₂ + 1))) :
          π (Fin.append p.val.1.val p.val.2.val r) = IteratedFiberProduct.baseProj p.val.1 := by
        induction r using Fin.addCases with
        | left i => rw [Fin.append_left]; exact (IteratedFiberProduct.baseProj_eq_apply _ i).symm
        | right j =>
          rw [Fin.append_right]
          exact (IteratedFiberProduct.baseProj_eq_apply _ j).symm.trans p.property.symm
      exact fun _ _ ↦ (hbase _).trans (hbase _).symm⟩
    left_inv := fun y ↦ Subtype.ext (funext fun k ↦ by
      obtain ⟨r, rfl⟩ := castEquiv.surjective k; induction r using Fin.addCases <;> simp)
    right_inv := fun p ↦ Subtype.ext <| Prod.ext
      (Subtype.ext (funext fun _ ↦ by simp)) (Subtype.ext (funext fun _ ↦ by simp))
    contMDiff_toFun := hemb.contMDiff_iff_comp.2 <|
      ((contMDiff_iteratedFiberProduct_iff hn hπ le_rfl).2 fun i ↦
        contMDiff_eval hn hπ le_rfl (castEquiv (Fin.castAdd (m₂ + 1) i))).prodMk
      ((contMDiff_iteratedFiberProduct_iff hn hπ le_rfl).2 fun j ↦
        contMDiff_eval hn hπ le_rfl (castEquiv (Fin.natAdd (m₁ + 1) j)))
    contMDiff_invFun := (contMDiff_iteratedFiberProduct_iff hn hπ le_rfl).2 fun k ↦ by
      obtain ⟨r, rfl⟩ := castEquiv.surjective k
      simp only [IteratedFiberProduct.eval_apply, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]
      induction r using Fin.addCases with
      | left i =>
        simp only [Fin.append_left]; exact (contMDiff_eval hn hπ le_rfl i).comp hemb.contMDiff.fst
      | right j =>
        simp only [Fin.append_right]
        exact (contMDiff_eval hn hπ le_rfl j).comp hemb.contMDiff.snd }

/-- The underlying tuple of the first factor of `iteratedFiberProductSplitDiffeomorph` reads the
left block of indices. -/
@[simp]
theorem coe_fst_iteratedFiberProductSplitDiffeomorph (m₁ m₂ : ℕ)
    (y : IteratedFiberProduct π (m₁ + m₂ + 2)) :
    letI := iteratedFiberProductChartedSpace hn hπ (m₁ + m₂ + 1); letI := splitCS m₁ m₂
    ((iteratedFiberProductSplitDiffeomorph hn hπ m₁ m₂ y).val.1 : Fin (m₁ + 1) → Y) =
      fun i ↦ y.val (finCongr (by omega) (Fin.castAdd (m₂ + 1) i)) := (rfl)

/-- The first factor of `iteratedFiberProductSplitDiffeomorph` evaluates at the left block of
indices. -/
theorem eval_fst_iteratedFiberProductSplitDiffeomorph (m₁ m₂ : ℕ)
    (y : IteratedFiberProduct π (m₁ + m₂ + 2)) (i : Fin (m₁ + 1)) :
    letI := iteratedFiberProductChartedSpace hn hπ (m₁ + m₂ + 1); letI := splitCS m₁ m₂
    IteratedFiberProduct.eval i (iteratedFiberProductSplitDiffeomorph hn hπ m₁ m₂ y).val.1 =
      IteratedFiberProduct.eval (finCongr (by omega) (Fin.castAdd (m₂ + 1) i)) y := (rfl)

/-- The underlying tuple of the second factor of `iteratedFiberProductSplitDiffeomorph` reads the
right block of indices. -/
@[simp]
theorem coe_snd_iteratedFiberProductSplitDiffeomorph (m₁ m₂ : ℕ)
    (y : IteratedFiberProduct π (m₁ + m₂ + 2)) :
    letI := iteratedFiberProductChartedSpace hn hπ (m₁ + m₂ + 1); letI := splitCS m₁ m₂
    ((iteratedFiberProductSplitDiffeomorph hn hπ m₁ m₂ y).val.2 : Fin (m₂ + 1) → Y) =
      fun j ↦ y.val (finCongr (by omega) (Fin.natAdd (m₁ + 1) j)) := (rfl)

/-- The second factor of `iteratedFiberProductSplitDiffeomorph` evaluates at the right block of
indices. -/
theorem eval_snd_iteratedFiberProductSplitDiffeomorph (m₁ m₂ : ℕ)
    (y : IteratedFiberProduct π (m₁ + m₂ + 2)) (j : Fin (m₂ + 1)) :
    letI := iteratedFiberProductChartedSpace hn hπ (m₁ + m₂ + 1); letI := splitCS m₁ m₂
    IteratedFiberProduct.eval j (iteratedFiberProductSplitDiffeomorph hn hπ m₁ m₂ y).val.2 =
      IteratedFiberProduct.eval (finCongr (by omega) (Fin.natAdd (m₁ + 1) j)) y := (rfl)

/-- The underlying tuple of `(iteratedFiberProductSplitDiffeomorph hn hπ m₁ m₂).symm p`
concatenates the two tuples via `Fin.append`. -/
@[simp]
theorem coe_iteratedFiberProductSplitDiffeomorph_symm (m₁ m₂ : ℕ)
    (p : {p : IteratedFiberProduct π (m₁ + 1) × IteratedFiberProduct π (m₂ + 1) //
      IteratedFiberProduct.baseProj p.1 = IteratedFiberProduct.baseProj p.2}) :
    letI := iteratedFiberProductChartedSpace hn hπ (m₁ + m₂ + 1); letI := splitCS m₁ m₂
    ((iteratedFiberProductSplitDiffeomorph hn hπ m₁ m₂).symm p : Fin (m₁ + m₂ + 2) → Y) =
      fun k ↦ Fin.append p.val.1.val p.val.2.val ((finCongr (by omega)).symm k) := (rfl)

/-- The inverse of `iteratedFiberProductSplitDiffeomorph` concatenates the two tuples via
`Fin.append`. -/
theorem eval_iteratedFiberProductSplitDiffeomorph_symm (m₁ m₂ : ℕ)
    (p : {p : IteratedFiberProduct π (m₁ + 1) × IteratedFiberProduct π (m₂ + 1) //
      IteratedFiberProduct.baseProj p.1 = IteratedFiberProduct.baseProj p.2})
    (k : Fin (m₁ + m₂ + 2)) :
    letI := iteratedFiberProductChartedSpace hn hπ (m₁ + m₂ + 1); letI := splitCS m₁ m₂
    IteratedFiberProduct.eval k ((iteratedFiberProductSplitDiffeomorph hn hπ m₁ m₂).symm p) =
      Fin.append p.val.1.val p.val.2.val ((finCongr (by omega)).symm k) := (rfl)

/-- The first factor of `iteratedFiberProductSplitDiffeomorph` has the same `baseProj` as the
input. -/
@[simp]
theorem baseProj_fst_iteratedFiberProductSplitDiffeomorph (m₁ m₂ : ℕ)
    (y : IteratedFiberProduct π (m₁ + m₂ + 2)) :
    letI := iteratedFiberProductChartedSpace hn hπ (m₁ + m₂ + 1); letI := splitCS m₁ m₂
    IteratedFiberProduct.baseProj (iteratedFiberProductSplitDiffeomorph hn hπ m₁ m₂ y).val.1 =
      IteratedFiberProduct.baseProj y := by
  rw [← IteratedFiberProduct.map_eval_eq_baseProj _ 0,
    eval_fst_iteratedFiberProductSplitDiffeomorph]
  exact IteratedFiberProduct.map_eval_eq_baseProj y _

/-- The second factor of `iteratedFiberProductSplitDiffeomorph` has the same `baseProj` as the
input. -/
@[simp]
theorem baseProj_snd_iteratedFiberProductSplitDiffeomorph (m₁ m₂ : ℕ)
    (y : IteratedFiberProduct π (m₁ + m₂ + 2)) :
    letI := iteratedFiberProductChartedSpace hn hπ (m₁ + m₂ + 1); letI := splitCS m₁ m₂
    IteratedFiberProduct.baseProj (iteratedFiberProductSplitDiffeomorph hn hπ m₁ m₂ y).val.2 =
      IteratedFiberProduct.baseProj y := by
  rw [← IteratedFiberProduct.map_eval_eq_baseProj _ 0,
    eval_snd_iteratedFiberProductSplitDiffeomorph]
  exact IteratedFiberProduct.map_eval_eq_baseProj y _

/-- The inverse of `iteratedFiberProductSplitDiffeomorph` preserves `baseProj`. -/
@[simp]
theorem baseProj_iteratedFiberProductSplitDiffeomorph_symm (m₁ m₂ : ℕ)
    (p : {p : IteratedFiberProduct π (m₁ + 1) × IteratedFiberProduct π (m₂ + 1) //
      IteratedFiberProduct.baseProj p.1 = IteratedFiberProduct.baseProj p.2}) :
    letI := iteratedFiberProductChartedSpace hn hπ (m₁ + m₂ + 1); letI := splitCS m₁ m₂
    IteratedFiberProduct.baseProj ((iteratedFiberProductSplitDiffeomorph hn hπ m₁ m₂).symm p) =
      IteratedFiberProduct.baseProj p.val.1 := by
  let := iteratedFiberProductChartedSpace hn hπ (m₁ + m₂ + 1); let := splitCS m₁ m₂
  rw [← baseProj_fst_iteratedFiberProductSplitDiffeomorph hn hπ m₁ m₂ _,
    Diffeomorph.apply_symm_apply]

section SuccGroupings

-- Bundled `ChartedSpace` setups for right-grouped, zero-split, and left-grouped products.
local macro "succRightCS" m:term:max : term =>
  `(letI := iteratedFiberProductChartedSpace hn hπ $m
    haveI := isManifold_iteratedFiberProduct hn hπ $m
    transverseFiberProductChartedSpace hn (contMDiff_baseProj hn hπ (m := $m) le_rfl) hπ.contMDiff
      (fun p _ ↦ transverse_of_isSubmersion_right hn hπ p))

local macro "splitZeroCS" m:term:max : term =>
  `(letI := iteratedFiberProductChartedSpace hn hπ 0
    letI := iteratedFiberProductChartedSpace hn hπ $m
    haveI := isManifold_iteratedFiberProduct hn hπ 0
    haveI := isManifold_iteratedFiberProduct hn hπ $m
    transverseFiberProductChartedSpace hn
      (contMDiff_baseProj hn hπ (m := 0) le_rfl) (contMDiff_baseProj hn hπ (m := $m) le_rfl)
      (fun p _ ↦ transverse_of_isSubmersion_right hn (isSubmersion_baseProj hn hπ $m) p))

local macro "succLeftCS" m:term:max : term =>
  `(letI := iteratedFiberProductChartedSpace hn hπ $m
    haveI := isManifold_iteratedFiberProduct hn hπ $m
    transverseFiberProductChartedSpace hn hπ.contMDiff (contMDiff_baseProj hn hπ (m := $m) le_rfl)
      (fun p _ ↦ transverse_of_isSubmersion_left hn hπ p))

section SuccRight

/-- Right-grouped iteration: `IteratedFiberProduct π (m + 2)` is `C^n` diffeomorphic to
`{p : IteratedFiberProduct π (m + 1) × Y // baseProj p.fst = π p.snd}`. -/
noncomputable def iteratedFiberProductSuccRightDiffeomorph (m : ℕ) :
    letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := succRightCS m
    IteratedFiberProduct π (m + 2) ≃ₘ^n⟮
      𝓘(ℝ, Fin ((m + 2) * finrank ℝ EY - (m + 1) * finrank ℝ EM) → ℝ),
      𝓘(ℝ, Fin (finrank ℝ (Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) +
        finrank ℝ EY - finrank ℝ EM) → ℝ)⟯
      {p : IteratedFiberProduct π (m + 1) × Y //
        IteratedFiberProduct.baseProj p.fst = π p.snd} := by
  letI := iteratedFiberProductChartedSpace hn hπ m; haveI := isManifold_iteratedFiberProduct hn hπ m
  letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := succRightCS m
  have hemb := isSmoothEmbedding_coe_transverseFiberProduct hn
    (contMDiff_baseProj hn hπ (m := m) le_rfl) hπ.contMDiff
    (fun p _ ↦ transverse_of_isSubmersion_right hn hπ p)
  exact {
    toEquiv := (iteratedStepHomeomorph (π := π) m).toEquiv
    contMDiff_toFun := hemb.contMDiff_iff_comp.2 <|
      ((contMDiff_iteratedFiberProduct_iff hn hπ le_rfl).2 fun k ↦
        contMDiff_eval hn hπ le_rfl k.castSucc).prodMk
        (contMDiff_eval hn hπ le_rfl (Fin.last (m + 1)))
    contMDiff_invFun := (contMDiff_iteratedFiberProduct_iff hn hπ le_rfl).2 fun i ↦ by
      induction i using Fin.lastCases with
      | last =>
        exact hemb.contMDiff.snd.congr fun p ↦
          (congrFun (coe_iteratedStepHomeomorph_symm_apply m p) _).trans
            (Fin.snoc_last (α := fun _ ↦ Y) _ _)
      | cast k =>
        exact ((contMDiff_eval hn hπ le_rfl k).comp hemb.contMDiff.fst).congr fun p ↦
          (congrFun (coe_iteratedStepHomeomorph_symm_apply m p) _).trans
            (Fin.snoc_castSucc (α := fun _ ↦ Y) _ _ _) }

/-- The first factor of `iteratedFiberProductSuccRightDiffeomorph` is `Fin.init y.val`. -/
@[simp]
theorem coe_fst_iteratedFiberProductSuccRightDiffeomorph_apply (m : ℕ)
    (y : IteratedFiberProduct π (m + 2)) :
    letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := succRightCS m
    ((iteratedFiberProductSuccRightDiffeomorph hn hπ m y).val.fst.val : Fin (m + 1) → Y) =
      Fin.init y.val := (rfl)

/-- The second component of `iteratedFiberProductSuccRightDiffeomorph` is the last coordinate. -/
@[simp]
theorem snd_iteratedFiberProductSuccRightDiffeomorph_apply (m : ℕ)
    (y : IteratedFiberProduct π (m + 2)) :
    letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := succRightCS m
    (iteratedFiberProductSuccRightDiffeomorph hn hπ m y).val.snd =
      y.val (Fin.last (m + 1)) := (rfl)

/-- The inverse of `iteratedFiberProductSuccRightDiffeomorph` acts by `Fin.snoc`. -/
@[simp]
theorem coe_iteratedFiberProductSuccRightDiffeomorph_symm_apply (m : ℕ)
    (p : {p : IteratedFiberProduct π (m + 1) × Y //
      IteratedFiberProduct.baseProj p.fst = π p.snd}) :
    letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := succRightCS m
    ((iteratedFiberProductSuccRightDiffeomorph hn hπ m).symm p : Fin (m + 2) → Y) =
      Fin.snoc (α := fun _ ↦ Y) p.val.fst.val p.val.snd :=
  coe_iteratedStepHomeomorph_symm_apply m p

/-- The first factor of `iteratedFiberProductSuccRightDiffeomorph` has the same `baseProj` as the
input. -/
@[simp]
theorem baseProj_fst_iteratedFiberProductSuccRightDiffeomorph_apply (m : ℕ)
    (y : IteratedFiberProduct π (m + 2)) :
    letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := succRightCS m
    IteratedFiberProduct.baseProj (iteratedFiberProductSuccRightDiffeomorph hn hπ m y).val.fst =
      IteratedFiberProduct.baseProj y := by
  rw [IteratedFiberProduct.baseProj_eq_apply _ 0,
    coe_fst_iteratedFiberProductSuccRightDiffeomorph_apply, Fin.init_def]
  exact IteratedFiberProduct.map_eval_eq_baseProj y (0 : Fin (m + 1)).castSucc

/-- The second component of `iteratedFiberProductSuccRightDiffeomorph` projects under `π` to
`baseProj` of the input. -/
theorem map_snd_iteratedFiberProductSuccRightDiffeomorph_apply (m : ℕ)
    (y : IteratedFiberProduct π (m + 2)) :
    letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := succRightCS m
    π (iteratedFiberProductSuccRightDiffeomorph hn hπ m y).val.snd =
      IteratedFiberProduct.baseProj y := by
  rw [snd_iteratedFiberProductSuccRightDiffeomorph_apply,
    ← IteratedFiberProduct.eval_apply (Fin.last (m + 1)) y]
  exact IteratedFiberProduct.map_eval_eq_baseProj y (Fin.last (m + 1))

/-- The inverse of `iteratedFiberProductSuccRightDiffeomorph` preserves `baseProj`. -/
@[simp]
theorem baseProj_iteratedFiberProductSuccRightDiffeomorph_symm_apply (m : ℕ)
    (p : {p : IteratedFiberProduct π (m + 1) × Y //
      IteratedFiberProduct.baseProj p.fst = π p.snd}) :
    letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := succRightCS m
    IteratedFiberProduct.baseProj ((iteratedFiberProductSuccRightDiffeomorph hn hπ m).symm p) =
      IteratedFiberProduct.baseProj p.val.fst := by
  let := iteratedFiberProductChartedSpace hn hπ (m + 1); let := succRightCS m
  rw [← baseProj_fst_iteratedFiberProductSuccRightDiffeomorph_apply hn hπ m _,
    Diffeomorph.apply_symm_apply]

end SuccRight

section SuccLeft

-- `Nat.add` recurses on its second argument, so `0 + m` is not definitionally equal to `m`.
-- We transport `iteratedFiberProductSplitDiffeomorph hn hπ 0 m` along `Nat.zero_add` once here.
private noncomputable def splitZeroLeftAux (m k : ℕ) (hk : 0 + m = k) :
    letI := iteratedFiberProductChartedSpace hn hπ (k + 1); letI := splitZeroCS m
    IteratedFiberProduct π (k + 2) ≃ₘ^n⟮
      𝓘(ℝ, Fin ((k + 2) * finrank ℝ EY - (k + 1) * finrank ℝ EM) → ℝ),
      𝓘(ℝ, Fin (finrank ℝ (Fin ((0 + 1) * finrank ℝ EY - 0 * finrank ℝ EM) → ℝ) +
        finrank ℝ (Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) - finrank ℝ EM) → ℝ)⟯
      {p : IteratedFiberProduct π 1 × IteratedFiberProduct π (m + 1) //
        IteratedFiberProduct.baseProj p.1 = IteratedFiberProduct.baseProj p.2} := by
  subst hk; exact iteratedFiberProductSplitDiffeomorph hn hπ 0 m

private theorem splitZeroLeftAux_rfl (m : ℕ) :
    splitZeroLeftAux hn hπ m (0 + m) rfl = iteratedFiberProductSplitDiffeomorph hn hπ 0 m := rfl

private noncomputable abbrev splitZeroLeft (m : ℕ) :=
  splitZeroLeftAux hn hπ m m (Nat.zero_add m)

private theorem splitZeroLeft_spec (m : ℕ) :
    letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := splitZeroCS m
    (∀ y, IteratedFiberProduct.eval 0 (splitZeroLeft hn hπ m y).val.1 = y.val 0) ∧
    (∀ y, ((splitZeroLeft hn hπ m y).val.2.val : Fin (m + 1) → Y) = Fin.tail y.val) ∧
    (∀ q : {p : IteratedFiberProduct π 1 × IteratedFiberProduct π (m + 1) //
        IteratedFiberProduct.baseProj p.1 = IteratedFiberProduct.baseProj p.2},
      ((splitZeroLeft hn hπ m).symm q : Fin (m + 2) → Y) =
        Fin.cons (α := fun _ ↦ Y) (q.val.1.val 0) q.val.2.val) := by
  have h : ∀ (k : ℕ) (hk : 0 + m = k),
      letI := iteratedFiberProductChartedSpace hn hπ (k + 1); letI := splitZeroCS m
      (∀ z, IteratedFiberProduct.eval 0 (splitZeroLeftAux hn hπ m k hk z).val.1 = z.val 0) ∧
      (∀ z j, (splitZeroLeftAux hn hπ m k hk z).val.2.val j =
        z.val (finCongr (by omega) (Fin.natAdd 1 j))) ∧
      (∀ q j, ((splitZeroLeftAux hn hπ m k hk).symm q).val j =
        Fin.cons (α := fun _ ↦ Y) (q.val.1.val 0) q.val.2.val (finCongr (by omega) j)) := by
    rintro _ rfl
    refine ⟨fun z ↦ eval_fst_iteratedFiberProductSplitDiffeomorph hn hπ 0 m z 0,
      fun z j ↦ congrFun (coe_snd_iteratedFiberProductSplitDiffeomorph hn hπ 0 m z) j, fun q j ↦ ?_⟩
    rw [splitZeroLeftAux_rfl, coe_iteratedFiberProductSplitDiffeomorph_symm,
      Fin.append_left_eq_cons]; rfl
  rcases h m (Nat.zero_add m) with ⟨h1, h2, h3⟩
  refine ⟨h1, fun y ↦ funext fun j ↦ (h2 y j).trans (congrArg y.val (Fin.ext (Nat.add_comm 1 _))),
    fun q ↦ funext fun j ↦ (h3 q j).trans (by simp)⟩

private noncomputable def succLeftCongr (m : ℕ) :
    letI := splitZeroCS m; letI := succLeftCS m
    {p : IteratedFiberProduct π 1 × IteratedFiberProduct π (m + 1) //
      IteratedFiberProduct.baseProj p.1 = IteratedFiberProduct.baseProj p.2} ≃ₘ^n⟮
      𝓘(ℝ, Fin (finrank ℝ (Fin ((0 + 1) * finrank ℝ EY - 0 * finrank ℝ EM) → ℝ) +
        finrank ℝ (Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) - finrank ℝ EM) → ℝ),
      𝓘(ℝ, Fin (finrank ℝ EY +
        finrank ℝ (Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) - finrank ℝ EM) → ℝ)⟯
      {p : Y × IteratedFiberProduct π (m + 1) //
        π p.fst = IteratedFiberProduct.baseProj p.snd} := by
  letI := iteratedFiberProductChartedSpace hn hπ 0; letI := iteratedFiberProductChartedSpace hn hπ m
  haveI := isManifold_iteratedFiberProduct hn hπ 0; haveI := isManifold_iteratedFiberProduct hn hπ m
  exact transverseFiberProductCongr hn
    (contMDiff_baseProj hn hπ (m := 0) le_rfl) (contMDiff_baseProj hn hπ (m := m) le_rfl)
    (fun p _ ↦ transverse_of_isSubmersion_right hn (isSubmersion_baseProj hn hπ m) p)
    hπ.contMDiff (contMDiff_baseProj hn hπ (m := m) le_rfl)
    (fun p _ ↦ transverse_of_isSubmersion_left hn hπ p) (iteratedFiberProductOneDiffeomorph hn hπ)
    (Diffeomorph.refl _ (IteratedFiberProduct π (m + 1)) n) fun p ↦ by
      rw [iteratedFiberProductOneDiffeomorph_apply, IteratedFiberProduct.eval_apply,
        IteratedFiberProduct.baseProj_eq_apply p.1 0]; rfl

private theorem coe_succLeftCongr_apply (m : ℕ)
    (q : {p : IteratedFiberProduct π 1 × IteratedFiberProduct π (m + 1) //
      IteratedFiberProduct.baseProj p.1 = IteratedFiberProduct.baseProj p.2}) :
    letI := splitZeroCS m; letI := succLeftCS m
    (succLeftCongr hn hπ m q : Y × IteratedFiberProduct π (m + 1)) =
      (iteratedFiberProductOneDiffeomorph hn hπ q.val.1, q.val.2) := by
  let := iteratedFiberProductChartedSpace hn hπ 0; let := iteratedFiberProductChartedSpace hn hπ m
  have := isManifold_iteratedFiberProduct hn hπ 0; have := isManifold_iteratedFiberProduct hn hπ m
  exact coe_transverseFiberProductCongr_apply hn _ _ _ _ _ _ _ _ _ q

/-- Left-grouped iteration: `IteratedFiberProduct π (m + 2)` is `C^n` diffeomorphic to
`{p : Y × IteratedFiberProduct π (m + 1) // π p.fst = baseProj p.snd}`. -/
noncomputable def iteratedFiberProductSuccLeftDiffeomorph (m : ℕ) :
    letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := succLeftCS m
    IteratedFiberProduct π (m + 2) ≃ₘ^n⟮
      𝓘(ℝ, Fin ((m + 2) * finrank ℝ EY - (m + 1) * finrank ℝ EM) → ℝ),
      𝓘(ℝ, Fin (finrank ℝ EY +
        finrank ℝ (Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ) - finrank ℝ EM) → ℝ)⟯
      {p : Y × IteratedFiberProduct π (m + 1) //
        π p.fst = IteratedFiberProduct.baseProj p.snd} := by
  letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := splitZeroCS m
  letI := succLeftCS m; exact (splitZeroLeft hn hπ m).trans (succLeftCongr hn hπ m)

/-- The first component of `iteratedFiberProductSuccLeftDiffeomorph` is coordinate `0`. -/
@[simp]
theorem fst_iteratedFiberProductSuccLeftDiffeomorph_apply (m : ℕ)
    (y : IteratedFiberProduct π (m + 2)) :
    letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := succLeftCS m
    (iteratedFiberProductSuccLeftDiffeomorph hn hπ m y).val.fst = y.val 0 := by
  let := iteratedFiberProductChartedSpace hn hπ (m + 1); let := splitZeroCS m; let := succLeftCS m
  rw [iteratedFiberProductSuccLeftDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    congrArg Prod.fst (coe_succLeftCongr_apply hn hπ m _),
    iteratedFiberProductOneDiffeomorph_apply, (splitZeroLeft_spec hn hπ m).1]

/-- The first component of `iteratedFiberProductSuccLeftDiffeomorph` projects under `π` to
`baseProj` of the input. -/
theorem map_fst_iteratedFiberProductSuccLeftDiffeomorph_apply (m : ℕ)
    (y : IteratedFiberProduct π (m + 2)) :
    letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := succLeftCS m
    π (iteratedFiberProductSuccLeftDiffeomorph hn hπ m y).val.fst =
      IteratedFiberProduct.baseProj y := by
  rw [fst_iteratedFiberProductSuccLeftDiffeomorph_apply, ← IteratedFiberProduct.eval_apply 0 y]
  exact IteratedFiberProduct.map_eval_eq_baseProj y 0

/-- The second component of `iteratedFiberProductSuccLeftDiffeomorph` is `Fin.tail y.val`. -/
@[simp]
theorem coe_snd_iteratedFiberProductSuccLeftDiffeomorph_apply (m : ℕ)
    (y : IteratedFiberProduct π (m + 2)) :
    letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := succLeftCS m
    ((iteratedFiberProductSuccLeftDiffeomorph hn hπ m y).val.snd.val : Fin (m + 1) → Y) =
      Fin.tail y.val := by
  let := iteratedFiberProductChartedSpace hn hπ (m + 1); let := splitZeroCS m; let := succLeftCS m
  rw [iteratedFiberProductSuccLeftDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    congrArg Prod.snd (coe_succLeftCongr_apply hn hπ m _), (splitZeroLeft_spec hn hπ m).2.1]

/-- The second factor of `iteratedFiberProductSuccLeftDiffeomorph` has the same `baseProj` as the
input. -/
@[simp]
theorem baseProj_snd_iteratedFiberProductSuccLeftDiffeomorph_apply (m : ℕ)
    (y : IteratedFiberProduct π (m + 2)) :
    letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := succLeftCS m
    IteratedFiberProduct.baseProj (iteratedFiberProductSuccLeftDiffeomorph hn hπ m y).val.snd =
      IteratedFiberProduct.baseProj y := by
  rw [IteratedFiberProduct.baseProj_eq_apply _ 0,
    coe_snd_iteratedFiberProductSuccLeftDiffeomorph_apply, Fin.tail_def]
  exact IteratedFiberProduct.map_eval_eq_baseProj y (0 : Fin (m + 1)).succ

/-- The inverse of `iteratedFiberProductSuccLeftDiffeomorph` acts by `Fin.cons`. -/
@[simp]
theorem coe_iteratedFiberProductSuccLeftDiffeomorph_symm_apply (m : ℕ)
    (p : {p : Y × IteratedFiberProduct π (m + 1) //
      π p.fst = IteratedFiberProduct.baseProj p.snd}) :
    letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := succLeftCS m
    ((iteratedFiberProductSuccLeftDiffeomorph hn hπ m).symm p : Fin (m + 2) → Y) =
      Fin.cons (α := fun _ ↦ Y) p.val.fst p.val.snd.val := by
  let := iteratedFiberProductChartedSpace hn hπ 0; let := iteratedFiberProductChartedSpace hn hπ m
  have := isManifold_iteratedFiberProduct hn hπ 0; have := isManifold_iteratedFiberProduct hn hπ m
  let := iteratedFiberProductChartedSpace hn hπ (m + 1); let := splitZeroCS m; let := succLeftCS m
  have hcongr : (succLeftCongr hn hπ m).symm p = ⟨(IteratedFiberProduct.const 1 p.val.fst,
      p.val.snd), (IteratedFiberProduct.baseProj_const 0 p.val.fst).trans p.property⟩ :=
    Subtype.ext (coe_transverseFiberProductCongr_symm_apply hn _ _ _ _ _ _ _ _ _ p)
  rw [iteratedFiberProductSuccLeftDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans,
    Function.comp_apply, hcongr, (splitZeroLeft_spec hn hπ m).2.2]; simp

/-- The inverse of `iteratedFiberProductSuccLeftDiffeomorph` preserves `baseProj`. -/
@[simp]
theorem baseProj_iteratedFiberProductSuccLeftDiffeomorph_symm_apply (m : ℕ)
    (p : {p : Y × IteratedFiberProduct π (m + 1) //
      π p.fst = IteratedFiberProduct.baseProj p.snd}) :
    letI := iteratedFiberProductChartedSpace hn hπ (m + 1); letI := succLeftCS m
    IteratedFiberProduct.baseProj ((iteratedFiberProductSuccLeftDiffeomorph hn hπ m).symm p) =
      IteratedFiberProduct.baseProj p.val.snd := by
  let := iteratedFiberProductChartedSpace hn hπ (m + 1); let := succLeftCS m
  rw [← baseProj_snd_iteratedFiberProductSuccLeftDiffeomorph_apply hn hπ m _,
    Diffeomorph.apply_symm_apply]

end SuccLeft

end SuccGroupings

include hn hπ in
/-- Around any `y₀ : IteratedFiberProduct π (m + 1)`, align submersion charts `φ i` over the base
chart `ψ := chartAt HM (baseProj y₀)` and shrink to an open product rectangle `U ×ˢ Set.pi univ V`
whose fibrewise preimages under `L i` land inside the extended chart targets `(φ i).extend IY`. -/
private theorem exists_aligned_submersion_product_rect {m : ℕ}
    (y₀ : IteratedFiberProduct π (m + 1)) :
    let F := Fin (finrank ℝ EY - finrank ℝ EM) → ℝ
    let ψ := chartAt HM (IteratedFiberProduct.baseProj y₀)
    ∃ (φ : Fin (m + 1) → OpenPartialHomeomorph Y HY) (L : Fin (m + 1) → (EY ≃L[ℝ] EM × F))
      (U : Set EM) (V : Fin (m + 1) → Set F),
      (∀ i, y₀.val i ∈ (φ i).source) ∧ (∀ i, φ i ∈ IsManifold.maximalAtlas IY n Y) ∧
      (∀ i, ∀ w ∈ ((φ i).extend IY).target,
        π (((φ i).extend IY).symm w) = (ψ.extend IM).symm (L i w).fst ∧
        ψ.extend IM (π (((φ i).extend IY).symm w)) = (L i w).fst) ∧
      IsOpen U ∧ (∀ i, IsOpen (V i)) ∧ U ⊆ (ψ.extend IM).target ∧
      ψ.extend IM (IteratedFiberProduct.baseProj y₀) ∈ U ∧
      (∀ i, (L i ((φ i).extend IY (y₀.val i))).snd ∈ V i) ∧
      ∀ {p : EM × (Fin (m + 1) → F)}, p ∈ U ×ˢ Set.pi univ V → ∀ i,
        (L i).symm (p.fst, p.snd i) ∈ ((φ i).extend IY).target := by
  let F := Fin (finrank ℝ EY - finrank ℝ EM) → ℝ
  let x₀ := IteratedFiberProduct.baseProj y₀; let ψ := chartAt HM x₀
  choose φ L hy₀_src hφ_max hφ_sub hφ_eq using fun i : Fin (m + 1) ↦ by
    simpa only [← IteratedFiberProduct.baseProj_eq_apply y₀ i] using
      hπ.exists_domChart_mem_maximalAtlas_chartAt hn (y₀.val i)
  have hφ_tgt (i : Fin (m + 1)) (w : EY) (hw : w ∈ ((φ i).extend IY).target) :
      π (((φ i).extend IY).symm w) = (ψ.extend IM).symm (L i w).fst ∧
      ψ.extend IM (π (((φ i).extend IY).symm w)) = (L i w).fst := by
    have hz_src := (φ i).extend_source (I := IY) ▸ ((φ i).extend IY).map_target hw
    have heq : ψ.extend IM (π (((φ i).extend IY).symm w)) = (L i w).fst := by
      have h := hφ_eq i _ hz_src; rwa [((φ i).extend IY).right_inv hw] at h
    exact ⟨by rw [← heq, (ψ.extend IM).left_inv (by simpa using hφ_sub i hz_src)], heq⟩
  let u₀ : EM := ψ.extend IM x₀; let v₀ i : F := (L i ((φ i).extend IY (y₀.val i))).snd
  have hmem_W (i : Fin (m + 1)) : (L i).symm (u₀, v₀ i) ∈ ((φ i).extend IY).target := by
    have hsrc := (φ i).extend_source (I := IY) ▸ hy₀_src i
    have hw₀ := ((φ i).extend IY).map_source hsrc
    have hfst : (L i ((φ i).extend IY (y₀.val i))).fst = u₀ := by
      have h := (hφ_tgt i _ hw₀).2.symm
      rwa [((φ i).extend IY).left_inv hsrc, ← IteratedFiberProduct.baseProj_eq_apply y₀ i] at h
    dsimp only [v₀]; rw [← hfst, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]; exact hw₀
  choose Ui V hUi_open hV_open hu₀_Ui hv₀_V hUiV_sub using fun i : Fin (m + 1) ↦
    isOpen_prod_iff.mp ((φ i).isOpen_extend_target.preimage (L i).symm.continuous)
      u₀ (v₀ i) (hmem_W i)
  refine ⟨φ, L, (ψ.extend IM).target ∩ ⋂ i : Fin (m + 1), Ui i, V, hy₀_src, hφ_max, hφ_tgt,
    ψ.isOpen_extend_target.inter (isOpen_iInter_of_finite hUi_open), hV_open, inter_subset_left,
    ⟨(ψ.extend IM).map_source (ψ.extend_source (I := IM) ▸ mem_chart_source HM x₀),
      mem_iInter.mpr hu₀_Ui⟩, hv₀_V,
    fun hp i ↦ hUiV_sub i ⟨mem_iInter.mp hp.left.right i, hp.right i (mem_univ i)⟩⟩

omit [ChartedSpace HY Y] [ChartedSpace HM M] [IY.Boundaryless] [FiniteDimensional ℝ EY]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] in
/-- Local inverse construction for `exists_localNormalForm_iteratedFiberProduct`. -/
private theorem exists_localNormalForm_inv {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (y₀ : IteratedFiberProduct π (m + 1)) (ψ : OpenPartialHomeomorph M HM)
    (φ : Fin (m + 1) → OpenPartialHomeomorph Y HY) (L : Fin (m + 1) → (EY ≃L[ℝ] EM × F))
    (U : Set EM) (V : Fin (m + 1) → Set F)
    (hφ_eq : ∀ i, ∀ w ∈ ((φ i).extend IY).target,
      π (((φ i).extend IY).symm w) = (ψ.extend IM).symm (L i w).fst ∧
      ψ.extend IM (π (((φ i).extend IY).symm w)) = (L i w).fst)
    (hU_sub : U ⊆ (ψ.extend IM).target)
    (hp_mem_tgt : ∀ {p : EM × (Fin (m + 1) → F)}, p ∈ U ×ˢ Set.pi univ V →
      ∀ i, (L i).symm (p.fst, p.snd i) ∈ ((φ i).extend IY).target) :
    let Ω : Set (IteratedFiberProduct π (m + 1)) :=
      {y | IteratedFiberProduct.baseProj y ∈ ψ.source ∧
        ψ.extend IM (IteratedFiberProduct.baseProj y) ∈ U ∧
        ∀ i : Fin (m + 1), y.val i ∈ (φ i).source ∧ (L i ((φ i).extend IY (y.val i))).snd ∈ V i}
    let toFun : IteratedFiberProduct π (m + 1) → EM × (Fin (m + 1) → F) := fun y ↦
      (ψ.extend IM (IteratedFiberProduct.baseProj y),
        fun i ↦ (L i ((φ i).extend IY (y.val i))).snd)
    ∃ invFun : EM × (Fin (m + 1) → F) → IteratedFiberProduct π (m + 1),
      (∀ {p}, p ∈ U ×ˢ Set.pi univ V → ∀ i : Fin (m + 1),
        (invFun p).val i = ((φ i).extend IY).symm ((L i).symm (p.fst, p.snd i))) ∧
      (∀ {p}, p ∈ U ×ˢ Set.pi univ V → (invFun p).baseProj = (ψ.extend IM).symm p.fst) ∧
      (∀ p ∈ U ×ˢ Set.pi univ V, invFun p ∈ Ω) ∧ (∀ y ∈ Ω, invFun (toFun y) = y) ∧
      (∀ p ∈ U ×ˢ Set.pi univ V, toFun (invFun p) = p) := by
  classical
  let raw (p : EM × (Fin (m + 1) → F)) (i : Fin (m + 1)) : Y :=
    ((φ i).extend IY).symm ((L i).symm (p.fst, p.snd i))
  have hraw_mem {p} (hp : p ∈ U ×ˢ Set.pi univ V) (i j : Fin (m + 1)) : π (raw p i) = π (raw p j) :=
    by simp only [raw, (hφ_eq _ _ (hp_mem_tgt hp _)).left, ContinuousLinearEquiv.apply_symm_apply]
  let invFun : EM × (Fin (m + 1) → F) → IteratedFiberProduct π (m + 1) := fun p ↦
    if hp : p ∈ U ×ˢ Set.pi univ V then ⟨raw p, hraw_mem hp⟩ else y₀
  have hinv_val {p} (hp : p ∈ U ×ˢ Set.pi univ V) (i : Fin (m + 1)) :
      (invFun p).val i = raw p i := by dsimp [invFun]; rw [dite_eq_left_of_eq_true (eq_true hp)]
  have hinv_base {p} (hp : p ∈ U ×ˢ Set.pi univ V) :
      IteratedFiberProduct.baseProj (invFun p) = (ψ.extend IM).symm p.fst := by
    rw [IteratedFiberProduct.baseProj_eq_apply (invFun p) 0, hinv_val hp 0]
    simpa [raw] using (hφ_eq 0 _ (hp_mem_tgt hp 0)).left
  refine ⟨invFun, hinv_val, hinv_base, fun p hp ↦ ?_, fun y hy ↦ ?_, fun p hp ↦ ?_⟩
  · refine ⟨by rw [hinv_base hp]; simpa using (ψ.extend IM).map_target (hU_sub hp.left),
      by rw [hinv_base hp, (ψ.extend IM).right_inv (hU_sub hp.left)]; exact hp.left, fun i ↦
        ⟨by rw [hinv_val hp i]; simpa [raw] using ((φ i).extend IY).map_target (hp_mem_tgt hp i),
          by rw [hinv_val hp i]; dsimp only [raw]; rw [((φ i).extend IY).right_inv
            (hp_mem_tgt hp i)]; simpa using hp.right i (mem_univ i)⟩⟩
  · refine Subtype.ext <| funext fun i ↦ ?_
    rw [hinv_val ⟨hy.right.left, fun j _ ↦ (hy.right.right j).right⟩ i]
    have hsrc : y.val i ∈ ((φ i).extend IY).source := by simpa using (hy.right.right i).left
    have hfst : (L i ((φ i).extend IY (y.val i))).fst = ψ.extend IM y.baseProj := by
      rw [← (hφ_eq i _ (((φ i).extend IY).map_source hsrc)).right, ((φ i).extend IY).left_inv hsrc]
      exact congrArg (ψ.extend IM) (IteratedFiberProduct.baseProj_eq_apply y i).symm
    dsimp only [raw]; rw [← hfst, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply,
      ((φ i).extend IY).left_inv hsrc]
  · refine Prod.ext (by dsimp only; rw [hinv_base hp, (ψ.extend IM).right_inv (hU_sub hp.left)])
      (funext fun i ↦ by
        dsimp only; rw [hinv_val hp i]; dsimp only [raw]
        rw [((φ i).extend IY).right_inv (hp_mem_tgt hp i), ContinuousLinearEquiv.apply_symm_apply])

/-- **Local product normal form of `IteratedFiberProduct`.** Around every point
`y₀ : IteratedFiberProduct π (m + 1)`, there exist maximal-atlas factor charts `φ i` of `Y` around
`eval i y₀`, linear splittings `L i : EY ≃L[ℝ] EM × (Fin (dim Y - dim M) → ℝ)` over
`extChartAt IM (baseProj y₀)`, open sets `U` and `V i`, and a `PartialDiffeomorph` `Φ` onto the
open coordinate rectangle `U ×ˢ Set.pi univ V` in
`EM × (Fin (m + 1) → Fin (dim Y - dim M) → ℝ)`. On `Φ.source`, `Φ` reads `baseProj` in
`extChartAt IM (baseProj y₀)` on the first coordinate and the fibre components of
`L i ((φ i).extend IY (eval i y))` on the second; on `Φ.target`, `Φ.symm` recovers `baseProj` via
`(extChartAt IM (baseProj y₀)).symm` and each factor `eval i (Φ.symm p)` via
`((φ i).extend IY).symm ((L i).symm (p.fst, p.snd i))`. -/
theorem exists_localNormalForm_iteratedFiberProduct (m : ℕ)
    (y₀ : IteratedFiberProduct π (m + 1)) :
    letI := iteratedFiberProductChartedSpace hn hπ m
    ∃ (φ : Fin (m + 1) → OpenPartialHomeomorph Y HY)
      (L : Fin (m + 1) → (EY ≃L[ℝ] EM × (Fin (finrank ℝ EY - finrank ℝ EM) → ℝ)))
      (U : Set EM) (V : Fin (m + 1) → Set (Fin (finrank ℝ EY - finrank ℝ EM) → ℝ))
      (Φ : PartialDiffeomorph
        𝓘(ℝ, Fin ((m + 1) * finrank ℝ EY - m * finrank ℝ EM) → ℝ)
        𝓘(ℝ, EM × (Fin (m + 1) → Fin (finrank ℝ EY - finrank ℝ EM) → ℝ))
        (IteratedFiberProduct π (m + 1))
        (EM × (Fin (m + 1) → Fin (finrank ℝ EY - finrank ℝ EM) → ℝ)) n),
      (∀ i, φ i ∈ IsManifold.maximalAtlas IY n Y) ∧
      IsOpen U ∧ (∀ i, IsOpen (V i)) ∧
      U ⊆ (extChartAt IM (IteratedFiberProduct.baseProj y₀)).target ∧
      y₀ ∈ Φ.source ∧ Φ.target = U ×ˢ Set.pi univ V ∧
      (∀ y ∈ Φ.source,
        IteratedFiberProduct.baseProj y ∈ (chartAt HM (IteratedFiberProduct.baseProj y₀)).source ∧
        (Φ y).fst = extChartAt IM (IteratedFiberProduct.baseProj y₀)
          (IteratedFiberProduct.baseProj y) ∧
        ∀ i : Fin (m + 1),
          IteratedFiberProduct.eval i y ∈ (φ i).source ∧
          (Φ y).snd i = (L i ((φ i).extend IY (IteratedFiberProduct.eval i y))).snd) ∧
      (∀ p ∈ Φ.target,
        IteratedFiberProduct.baseProj (Φ.symm p) =
          (extChartAt IM (IteratedFiberProduct.baseProj y₀)).symm p.fst ∧
        ∀ i : Fin (m + 1),
          (L i).symm (p.fst, p.snd i) ∈ ((φ i).extend IY).target ∧
          IteratedFiberProduct.eval i (Φ.symm p) =
            ((φ i).extend IY).symm ((L i).symm (p.fst, p.snd i))) := by
  let := iteratedFiberProductChartedSpace hn hπ m; have := isManifold_iteratedFiberProduct hn hπ m
  let F := Fin (finrank ℝ EY - finrank ℝ EM) → ℝ
  let x₀ := IteratedFiberProduct.baseProj y₀; let ψ := chartAt HM x₀
  have hψ_max : ψ ∈ IsManifold.maximalAtlas IM n M := IsManifold.chart_mem_maximalAtlas x₀
  obtain ⟨φ, L, U, V, hy₀_src, hφ_max, hφ_eq, hU_open, hV_open, hU_sub, hu₀_U, hv₀_V,
    hp_mem_tgt⟩ := exists_aligned_submersion_product_rect hn hπ y₀
  let Ω : Set (IteratedFiberProduct π (m + 1)) :=
    {y | IteratedFiberProduct.baseProj y ∈ ψ.source ∧
      ψ.extend IM (IteratedFiberProduct.baseProj y) ∈ U ∧
      ∀ i : Fin (m + 1), y.val i ∈ (φ i).source ∧ (L i ((φ i).extend IY (y.val i))).snd ∈ V i}
  have hΩ_open : IsOpen Ω := by
    have hS₀ := ((by simpa using ψ.continuousOn_extend (I := IM) :
      ContinuousOn (ψ.extend IM) ψ.source).isOpen_inter_preimage ψ.open_source hU_open).preimage
        (IteratedFiberProduct.continuous_baseProj hπ.contMDiff.continuous m)
    have hS₁ (i : Fin (m + 1)) : IsOpen {y : IteratedFiberProduct π (m + 1) |
        y.val i ∈ (φ i).source ∧ (L i ((φ i).extend IY (y.val i))).snd ∈ V i} :=
      (((continuous_snd.comp (L i).continuous).comp_continuousOn
        (by simpa using (φ i).continuousOn_extend (I := IY))).isOpen_inter_preimage
          (φ i).open_source (hV_open i)).preimage
        ((IteratedFiberProduct.continuous_eval i).congr fun _ ↦ rfl)
    convert hS₀.inter (isOpen_iInter_of_finite hS₁) using 1; ext y; simp [Ω, and_assoc]
  obtain ⟨invFun, hinv_val, hinv_base, hmap_target, hleft_inv, hright_inv⟩ :=
    exists_localNormalForm_inv y₀ ψ φ L U V hφ_eq hU_sub hp_mem_tgt
  refine ⟨φ, L, U, V, {
    toFun := fun y ↦ (ψ.extend IM (IteratedFiberProduct.baseProj y),
      fun i ↦ (L i ((φ i).extend IY (y.val i))).snd)
    invFun := invFun, source := Ω, target := U ×ˢ Set.pi univ V
    map_source' := fun _ hy ↦ ⟨hy.2.1, fun i _ ↦ (hy.2.2 i).2⟩, map_target' := hmap_target
    left_inv' := hleft_inv, right_inv' := hright_inv, open_source := hΩ_open
    open_target := hU_open.prod (isOpen_set_pi finite_univ fun i _ ↦ hV_open i)
    contMDiffOn_toFun :=
      ((ψ.contMDiffOn_extend hψ_max).comp (contMDiff_baseProj hn hπ le_rfl).contMDiffOn
        (s := Ω) fun _ hy ↦ hy.left) |>.prodMk_space <| contMDiffOn_pi_module_iff.mpr fun i ↦
          (((ContinuousLinearMap.snd ℝ EM F).comp
            (L i).toContinuousLinearMap).contDiff.contMDiff).comp_contMDiffOn <|
            ((φ i).contMDiffOn_extend (hφ_max i)).comp (contMDiff_eval hn hπ le_rfl i).contMDiffOn
              (s := Ω) fun _ hy ↦ (hy.right.right i).left
    contMDiffOn_invFun := (contMDiffOn_iteratedFiberProduct_iff hn hπ le_rfl).mpr fun i ↦
      ((((φ i).extend_target' (I := IY)).symm ▸ contMDiffOn_extend_symm (hφ_max i)).comp
        (((L i).symm.toContinuousLinearMap.comp <|
          (ContinuousLinearMap.fst ℝ EM (Fin (m + 1) → F)).prod ((ContinuousLinearMap.proj i).comp
            (ContinuousLinearMap.snd ℝ EM (Fin (m + 1) → F)))).contDiff.contMDiff.contMDiffOn)
        fun _ hp ↦ hp_mem_tgt hp i).congr fun _ hp ↦ hinv_val hp i },
    hφ_max, hU_open, hV_open, hU_sub, ⟨mem_chart_source HM x₀, hu₀_U, fun i ↦ ⟨hy₀_src i, hv₀_V i⟩⟩,
    rfl, fun _ hy ↦ ⟨hy.left, rfl, fun i ↦ ⟨(hy.right.right i).left, rfl⟩⟩,
    fun _ hp ↦ ⟨hinv_base hp, fun i ↦ ⟨hp_mem_tgt hp i, hinv_val hp i⟩⟩⟩

end ChosenAtlas

/-- For the identity submersion `id : M → M`, every iterated fibre product
`IteratedFiberProduct id (m + 1)` is `C^n` diffeomorphic to `M` of dimension
`(m + 1) * dim M - m * dim M = dim M`. -/
noncomputable def iteratedFiberProductIdDiffeomorph (hn : 1 ≤ n) (m : ℕ) :
    letI := iteratedFiberProductChartedSpace hn
      (Manifold.IsSubmersion.id (I := IM) (n := n) (M := M)) m
    IteratedFiberProduct (id : M → M) (m + 1) ≃ₘ^n⟮
      𝓘(ℝ, Fin ((m + 1) * finrank ℝ EM - m * finrank ℝ EM) → ℝ), IM⟯ M := by
  let h_id := Manifold.IsSubmersion.id (I := IM) (n := n) (M := M)
  letI := iteratedFiberProductChartedSpace hn h_id m; exact {
    toFun := IteratedFiberProduct.baseProj, invFun := IteratedFiberProduct.const (m + 1)
    left_inv := fun y ↦ Subtype.ext (funext fun i ↦ y.property 0 i), right_inv := fun _ ↦ rfl
    contMDiff_toFun := contMDiff_baseProj hn h_id le_rfl
    contMDiff_invFun := contMDiff_const hn h_id le_rfl }

/-- `iteratedFiberProductIdDiffeomorph` acts by `IteratedFiberProduct.baseProj`. -/
@[simp]
theorem iteratedFiberProductIdDiffeomorph_apply (hn : 1 ≤ n) (m : ℕ)
    (y : IteratedFiberProduct (id : M → M) (m + 1)) :
    letI := iteratedFiberProductChartedSpace hn
      (Manifold.IsSubmersion.id (I := IM) (n := n) (M := M)) m
    iteratedFiberProductIdDiffeomorph (IM := IM) hn m y = IteratedFiberProduct.baseProj y := (rfl)

/-- The inverse of `iteratedFiberProductIdDiffeomorph` is the constant diagonal `const (m + 1)`. -/
@[simp]
theorem iteratedFiberProductIdDiffeomorph_symm_apply (hn : 1 ≤ n) (m : ℕ) (x : M) :
    letI := iteratedFiberProductChartedSpace hn
      (Manifold.IsSubmersion.id (I := IM) (n := n) (M := M)) m
    (iteratedFiberProductIdDiffeomorph (IM := IM) hn m).symm x =
      IteratedFiberProduct.const (m + 1) x := (rfl)

end Manifold

end TauCeti
