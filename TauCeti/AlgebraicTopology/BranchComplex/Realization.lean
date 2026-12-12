/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import TauCeti.AlgebraicTopology.BranchComplex.Coend
public import TauCeti.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.Geometry.Convex.ConvexSpace.Topology

/-!
# Cone complex, integral points, and dual complex of a branch complex

From a branch complex `B : TauCeti.BranchComplex`, this file constructs the three topological and
integral realizations of `B` as specializations of `TauCeti.BranchComplex.Coend`:

* `TauCeti.BranchComplex.ConeComplex B` (`WeightedQuot B NNReal`): the cone complex `Σ(B)`,
  carrying a continuous `NNReal`-action (`SMul`, `MulAction`, `ContinuousSMul` inherited from
  `WeightedQuot`), its continuous total weight map `ConeComplex.totalWeight`, and its cone vertices
  `ConeComplex.vertex`.
* `TauCeti.BranchComplex.IntegralPoints B` (`WeightedQuot B ℕ`): the integral points `Σ(B)(ℤ)`,
  carrying a `ℕ`-action (`SMul`, `MulAction` inherited from `WeightedQuot`), integral vertices
  `IntegralPoints.vertex`, and the injective `ℕ`-equivariant inclusion
  `IntegralPoints.toConeComplex`.
* `TauCeti.BranchComplex.DualComplex B`: the coend `∫^n B.cell n × Δ^{Fin n}` over standard
  simplices `Convexity.StdSimplex ℝ (Fin n)` (empty for `n = 0`), equipped with the quotient
  topology from the disjoint union of simplices indexed by all cells. It is compact whenever
  `Σ n, B.cell n` is finite, embeds into `ConeComplex B` via `DualComplex.toConeComplex`, and
  satisfies the open-cone homeomorphism `ConeComplex.posHomeomorph`, the unit-weight link
  homeomorphism `ConeComplex.unitWeightHomeomorph`, and (when `B.cell 0` has a unique element)
  the full cone homeomorphism `ConeComplex.coneHomeomorph` from `DualComplex.Cone B` (including
  the apex at weight zero).

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.4).
* T. de Fernex, J. Kollár, C. Xu, *The dual complex of singularities*, arXiv:1212.1675, Def. 8.
* P. Hacking, S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, Def. 3-8.
* M. Chan, S. Galatius, S. Payne, *Tropical curves, graph complexes, and top weight cohomology of
  ℳ_g*, J. Amer. Math. Soc. 34 (2021), 565–594, §3.2.
-/

public section

open CategoryTheory Convexity TopologicalSpace Topology

namespace TauCeti.BranchComplex

/-- The **cone complex** `Σ(B)` of a branch complex `B`: the coend `∫^n B.cell n × NNReal^n`. -/
abbrev ConeComplex (B : BranchComplex.{u}) : Type u := WeightedQuot B NNReal

/-- The **integral points** `Σ(B)(ℤ)` of the cone complex of `B`: `∫^n B.cell n × ℕ^n`. -/
abbrev IntegralPoints (B : BranchComplex.{u}) : Type u := WeightedQuot B ℕ

namespace ConeComplex

variable (B : BranchComplex.{u})

variable (B : BranchComplex.{u})

/-- The vertex of `Σ(B)` attached to a `0`-cell `c : B.cell 0`. -/
noncomputable abbrev vertex (c : B.cell 0) : ConeComplex B := WeightedQuot.vertex B NNReal c

/-- Every point of `Σ(B)` has a representative with strictly positive weights. -/
theorem exists_pos_rep (p : ConeComplex B) :
    ∃ n c w, (∀ i, 0 < w i) ∧ WeightedQuot.ι B NNReal n c w = p := by
  simpa only [pos_iff_ne_zero] using WeightedQuot.exists_ne_zero_rep B NNReal p

/-- Normal form for `ConeComplex B`: strictly positive representatives agree iff related by a
coordinate bijection. -/
@[simp]
theorem ι_eq_iff_of_pos {n₁ n₂ : ℕ} {c₁ : B.cell n₁} {c₂ : B.cell n₂}
    {w₁ : Fin n₁ → NNReal} {w₂ : Fin n₂ → NNReal} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ j, 0 < w₂ j) :
    WeightedQuot.ι B NNReal n₁ c₁ w₁ = WeightedQuot.ι B NNReal n₂ c₂ w₂ ↔
      ∃ e : Fin n₁ ≃ Fin n₂, B.map e.toEmbedding c₂ = c₁ ∧ w₂ ∘ e = w₁ :=
  WeightedQuot.ι_eq_iff_of_ne_zero B NNReal (fun i ↦ (hw₁ i).ne') (fun j ↦ (hw₂ j).ne')

/-- Sum of weights `∑ i, w i`, well-defined and continuous on `Σ(B)`. -/
noncomputable def totalWeight : C(ConeComplex B, NNReal) :=
  Coend.desc B (weightFunctor NNReal)
    (fun n _ ↦ ⟨fun w : Fin n → NNReal ↦ ∑ i : Fin n, w i, by fun_prop⟩)
    fun _ _ f _ w ↦
      (Finset.sum_extend_zero_of_injective w f.injective fun _ ↦ Finset.mem_univ _).symm

/-- `totalWeight` on a representative is the sum of its weights. -/
@[simp] theorem totalWeight_ι (n : ℕ) (c : B.cell n) (w : Fin n → NNReal) :
    totalWeight B (WeightedQuot.ι B NNReal n c w) = ∑ i, w i := by rfl

/-- Every vertex of `Σ(B)` has total weight `0`. -/
@[simp] theorem totalWeight_vertex (c : B.cell 0) : totalWeight B (vertex B c) = 0 := by
  simp [vertex, WeightedQuot.vertex]

/-- `totalWeight` is homogeneous with respect to the `NNReal`-action on `Σ(B)`. -/
@[simp] theorem totalWeight_smul (r : NNReal) (p : ConeComplex B) :
    totalWeight B (r • p) = r * totalWeight B p := by
  obtain ⟨n, c, w, rfl⟩ := WeightedQuot.ι_jointly_surjective B NNReal p
  simp [Finset.mul_sum]

/-- Pushforward along a morphism of branch complexes preserves `totalWeight`. -/
@[simp] theorem totalWeight_map {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} (φ : Hom B₁ B₂)
    (p : ConeComplex B₁) : totalWeight B₂ (Coend.map φ p) = totalWeight B₁ p := by
  obtain ⟨n, c, w, rfl⟩ := WeightedQuot.ι_jointly_surjective B₁ NNReal p
  simp

/-- A point of `Σ(B)` has total weight `0` iff it is a vertex `ConeComplex.vertex B c`. -/
theorem totalWeight_eq_zero_iff (p : ConeComplex B) :
    totalWeight B p = 0 ↔ p ∈ Set.range (vertex B) := by
  refine ⟨fun hp ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ totalWeight_vertex B c⟩
  obtain ⟨n, c, w, hw, rfl⟩ := exists_pos_rep B p
  rw [totalWeight_ι, Finset.sum_eq_zero_iff] at hp
  cases n with
  | zero => exact ⟨c, congrArg (WeightedQuot.ι B NNReal 0 c) (Subsingleton.elim _ _)⟩
  | succ k => exact absurd (hp 0 (Finset.mem_univ 0)) (hw 0).ne'

/-- When `B.cell 0` has a unique element, a point has total weight `0` iff it is the unique
vertex. -/
theorem totalWeight_eq_zero_iff_eq_vertex [Unique (B.cell 0)] (p : ConeComplex B) :
    totalWeight B p = 0 ↔ p = vertex B default := by
  rw [totalWeight_eq_zero_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ congrArg (vertex B) (Subsingleton.elim c default),
    fun h ↦ ⟨default, h.symm⟩⟩

end ConeComplex

namespace IntegralPoints

variable (B : BranchComplex.{u})

/-- The vertex of `Σ(B)(ℤ)` attached to a `0`-cell `c : B.cell 0` (corresponding to the trivial
valuation). -/
noncomputable abbrev vertex (c : B.cell 0) : IntegralPoints B := WeightedQuot.vertex B ℕ c

/-- Every integral point of `Σ(B)(ℤ)` admits a representative with strictly positive integer
weights. -/
theorem exists_pos_rep (p : IntegralPoints B) :
    ∃ n c w, (∀ i, 0 < w i) ∧ WeightedQuot.ι B ℕ n c w = p := by
  simpa only [Nat.pos_iff_ne_zero] using WeightedQuot.exists_ne_zero_rep B ℕ p

/-- Normal form for `IntegralPoints B`: two representatives with strictly positive integer weights
agree iff a coordinate bijection preserves the cell and weights. -/
@[simp]
theorem ι_eq_iff_of_pos {n₁ n₂ : ℕ} {c₁ : B.cell n₁} {c₂ : B.cell n₂}
    {w₁ : Fin n₁ → ℕ} {w₂ : Fin n₂ → ℕ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ j, 0 < w₂ j) :
    WeightedQuot.ι B ℕ n₁ c₁ w₁ = WeightedQuot.ι B ℕ n₂ c₂ w₂ ↔
      ∃ e : Fin n₁ ≃ Fin n₂, B.map e.toEmbedding c₂ = c₁ ∧ w₂ ∘ e = w₁ :=
  WeightedQuot.ι_eq_iff_of_ne_zero B ℕ (fun i ↦ (hw₁ i).ne') (fun j ↦ (hw₂ j).ne')

/-- Natural inclusion of integral points `Σ(B)(ℤ)` into `Σ(B)`. -/
noncomputable def toConeComplex : IntegralPoints B → ConeComplex B :=
  WeightedQuot.mapCoeff B Nat.cast Nat.cast_zero

/-- Evaluating `IntegralPoints.toConeComplex` on a generator. -/
@[simp] theorem toConeComplex_ι (n : ℕ) (c : B.cell n) (w : Fin n → ℕ) :
    toConeComplex B (WeightedQuot.ι B ℕ n c w) =
      WeightedQuot.ι B NNReal n c (fun i ↦ (w i : NNReal)) := by rfl

/-- `IntegralPoints.toConeComplex` sends integral vertices to cone vertices. -/
@[simp] theorem toConeComplex_vertex (c : B.cell 0) :
    toConeComplex B (vertex B c) = ConeComplex.vertex B c :=
  WeightedQuot.mapCoeff_vertex B Nat.cast Nat.cast_zero c

/-- `IntegralPoints.toConeComplex` is injective. -/
theorem toConeComplex_injective : Function.Injective (toConeComplex B) :=
  WeightedQuot.mapCoeff_injective B Nat.cast_injective Nat.cast_zero

/-- `IntegralPoints.toConeComplex` is equivariant with respect to `ℕ`-scaling. -/
@[simp] theorem toConeComplex_smul (k : ℕ) (p : IntegralPoints B) :
    toConeComplex B (k • p) = (k : NNReal) • toConeComplex B p := by
  obtain ⟨n, c, w, rfl⟩ := WeightedQuot.ι_jointly_surjective B ℕ p
  rw [WeightedQuot.smul_ι, toConeComplex_ι, toConeComplex_ι, WeightedQuot.smul_ι]
  simp [Nat.cast_mul]

end IntegralPoints

/-- The covariant functor `Fin n ↦ StdSimplex ℝ (Fin n)` pushing simplices forward along
injections. -/
noncomputable abbrev simplexFunctor : FinInj ⥤ Type where
  obj m := StdSimplex ℝ (Fin m.len)
  map {X Y} (f : Fin X.len ↪ Fin Y.len) := TypeCat.ofHom (StdSimplex.map (R := ℝ) (f : _ → _))
  map_id _ := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun w ↦ StdSimplex.map_id w))
  map_comp {X Y Z} (f : Fin X.len ↪ Fin Y.len) (g : Fin Y.len ↪ Fin Z.len) :=
    TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun w ↦
      show StdSimplex.map (R := ℝ) (g ∘ f) w =
          StdSimplex.map (R := ℝ) g (StdSimplex.map (R := ℝ) f w) from
        (StdSimplex.map_map w (f : _ → _) (g : _ → _)).symm))

/-- The **dual complex** `𝒟(B)` of a branch complex `B`: the coend `∫^n B.cell n × Δ^{Fin n}`
over standard simplices `Convexity.StdSimplex ℝ (Fin n)`. -/
abbrev DualComplex (B : BranchComplex.{u}) : Type u := Coend B simplexFunctor

namespace DualComplex

variable (B : BranchComplex.{u})

/-- The canonical map `B.cell n × Δ^{Fin n} → 𝒟(B)`. -/
noncomputable abbrev ι (n : ℕ) (c : B.cell n) (w : StdSimplex ℝ (Fin n)) : DualComplex B :=
  Coend.ι B simplexFunctor n c w

/-- Identifying a restricted cell and a mapped simplex along `Fin m ↪ Fin n`. -/
theorem ι_map {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) (w : StdSimplex ℝ (Fin m)) :
    ι B m (B.map f c) w = ι B n c (w.map f) :=
  Coend.ι_map B simplexFunctor f c w

/-- Every point of `𝒟(B)` lies in the image of some simplex chart `ι B n c w`. -/
theorem ι_jointly_surjective (q : DualComplex B) : ∃ n c w, ι B n c w = q :=
  Coend.ι_jointly_surjective B simplexFunctor q

/-- `𝒟(B)` is empty iff `B` has no cells of positive rank (rank-zero cells contribute only
vertices of the cone complex). -/
theorem isEmpty_iff : IsEmpty (DualComplex B) ↔ ∀ n, IsEmpty (B.cell (n + 1)) := by
  refine ⟨fun h n ↦ ⟨fun c ↦ ?_⟩, fun h ↦ ⟨fun q ↦ ?_⟩⟩
  · exact h.false (ι B (n + 1) c (StdSimplex.single (R := ℝ) (0 : Fin (n + 1))))
  · obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B q
    cases n with
    | zero => exact (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa using w.total_of_fintype)
    | succ k => exact (h k).false c

/-- A dual complex with finitely many cells is compact. -/
instance compactSpace [Finite (Σ n, B.cell n)] : CompactSpace (DualComplex B) := by
  let π : (Σ p : (Σ n, B.cell n), StdSimplex ℝ (Fin p.1)) → DualComplex B :=
    fun ⟨⟨n, c⟩, w⟩ ↦ ι B n c w
  have hsurj : Function.Surjective π := fun q ↦ by
    obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B q
    exact ⟨⟨⟨n, c⟩, w⟩, rfl⟩
  rw [← isCompact_univ_iff, ← hsurj.range_eq]
  exact isCompact_range (continuous_sigma fun ⟨n, c⟩ ↦ Coend.continuous_ι B simplexFunctor n c)

/-- Canonical continuous embedding of `𝒟(B)` into `Σ(B)` as the locus of total weight `1`. -/
noncomputable def toConeComplex : C(DualComplex B, ConeComplex B) where
  toFun := Coend.mapCoeff B (fun _ (w : StdSimplex ℝ (Fin _)) i ↦ Real.toNNReal (w.weights i))
    fun _ _ f w ↦ by
      funext j
      have hmap : (simplexFunctor.map f w).weights j =
          Function.extend (⇑f) (fun i ↦ w.weights i) 0 j :=
        StdSimplex.weights_map_eq_extend f.injective w j
      rw [hmap]
      simpa [weightFunctor, Function.comp_def, Pi.zero_def] using
        Function.apply_extend Real.toNNReal (⇑f) (0 : Fin _ → ℝ) (g := fun i ↦ w.weights i) j
  continuous_toFun := Coend.continuous_mapCoeff B _
    (fun _ ↦ continuous_pi fun i ↦
      continuous_real_toNNReal.comp (StdSimplex.continuous_weights_apply ℝ i)) _

/-- Evaluating `DualComplex.toConeComplex` on a simplex chart. -/
@[simp] theorem toConeComplex_ι (n : ℕ) (c : B.cell n) (w : StdSimplex ℝ (Fin n)) :
    toConeComplex B (ι B n c w) =
      WeightedQuot.ι B NNReal n c (fun i ↦ Real.toNNReal (w.weights i)) := by rfl

/-- The image of `𝒟(B)` in `Σ(B)` has constant total weight `1`. -/
@[simp] theorem totalWeight_toConeComplex (q : DualComplex B) :
    ConeComplex.totalWeight B (toConeComplex B q) = 1 := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B q
  apply NNReal.eq
  simp [Real.coe_toNNReal _ (w.nonneg _), w.total_of_fintype]

/-- `DualComplex.toConeComplex` is natural with respect to morphisms of branch complexes. -/
@[simp] theorem map_toConeComplex {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}}
    (φ : Hom B₁ B₂) (q : DualComplex B₁) :
    Coend.map φ (toConeComplex B₁ q) = toConeComplex B₂ (Coend.map φ q) := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B₁ q
  rfl

/-- Every point of `𝒟(B)` has a representative in the open interior of some simplex. -/
theorem exists_pos_rep (q : DualComplex B) :
    ∃ n c w, (∀ i, 0 < w.weights i) ∧ ι B n c w = q := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B q
  obtain ⟨k, f, w₀, hf, hw₀, rfl⟩ := StdSimplex.exists_strictMono_map_eq w
  refine ⟨k + 1, B.map ⟨f, hf.injective⟩ c, w₀,
    fun j ↦ lt_of_le_of_ne (w₀.nonneg j) (hw₀ j).symm, ι_map B ⟨f, hf.injective⟩ c w₀⟩

/-- `DualComplex.toConeComplex` is injective. -/
theorem toConeComplex_injective : Function.Injective (toConeComplex B) := by
  intro q₁ q₂ hq
  obtain ⟨n₁, c₁, w₁, hw₁, rfl⟩ := exists_pos_rep B q₁
  obtain ⟨n₂, c₂, w₂, hw₂, rfl⟩ := exists_pos_rep B q₂
  simp only [toConeComplex_ι] at hq
  obtain ⟨e, hc, hw⟩ := (ConeComplex.ι_eq_iff_of_pos B (fun i ↦ Real.toNNReal_pos.mpr (hw₁ i))
    (fun j ↦ Real.toNNReal_pos.mpr (hw₂ j))).mp hq
  have hmap : w₁.map e = w₂ := (StdSimplex.map_equiv_eq_iff e w₁ w₂).mpr fun i ↦ by
    simpa [Real.coe_toNNReal _ (w₁.nonneg _), Real.coe_toNNReal _ (w₂.nonneg _)] using
      congrArg NNReal.toReal (congrFun hw i)
  rw [← hmap, ← hc, ι_map]
  rfl

/-- **Normal form theorem for `DualComplex`.** Two open-interior representatives define the same
point in `𝒟(B)` iff they are related by a coordinate bijection intertwining cells and weights. -/
@[simp]
theorem ι_eq_iff_of_pos {n₁ n₂ : ℕ} {c₁ : B.cell n₁} {c₂ : B.cell n₂}
    {w₁ : StdSimplex ℝ (Fin n₁)} {w₂ : StdSimplex ℝ (Fin n₂)}
    (hw₁ : ∀ i, 0 < w₁.weights i) (hw₂ : ∀ j, 0 < w₂.weights j) :
    ι B n₁ c₁ w₁ = ι B n₂ c₂ w₂ ↔
      ∃ e : Fin n₁ ≃ Fin n₂, B.map e.toEmbedding c₂ = c₁ ∧ w₁.map e = w₂ := by
  rw [← (toConeComplex_injective B).eq_iff, toConeComplex_ι, toConeComplex_ι,
    ConeComplex.ι_eq_iff_of_pos B (fun i ↦ Real.toNNReal_pos.mpr (hw₁ i))
      (fun j ↦ Real.toNNReal_pos.mpr (hw₂ j))]
  refine ⟨fun ⟨e, hc, hw⟩ ↦ ⟨e, hc, (StdSimplex.map_equiv_eq_iff e w₁ w₂).mpr fun i ↦ by
    simpa [Real.coe_toNNReal _ (w₁.nonneg _), Real.coe_toNNReal _ (w₂.nonneg _)] using
      congrArg NNReal.toReal (congrFun hw i)⟩, ?_⟩
  rintro ⟨e, hc, rfl⟩
  refine ⟨e, hc, ?_⟩
  ext i
  exact congrArg (fun r ↦ (Real.toNNReal r : ℝ))
    (StdSimplex.weights_map_apply_of_injective e.injective w₁ i)

/-- On a fixed `n`-cell `c`, open-interior points are identified precisely by `B.stabilizer c`. -/
theorem ι_eq_iff_exists_mem_stabilizer_of_pos {n : ℕ} (c : B.cell n)
    {w₁ w₂ : StdSimplex ℝ (Fin n)} (hw₁ : ∀ i, 0 < w₁.weights i) (hw₂ : ∀ i, 0 < w₂.weights i) :
    ι B n c w₁ = ι B n c w₂ ↔ ∃ σ ∈ B.stabilizer c, w₁.map σ = w₂ :=
  (ι_eq_iff_of_pos B hw₁ hw₂).trans (exists_congr fun σ ↦ by simp [mem_stabilizer_iff])

private inductive ConeRel :
    PUnit.{u + 1} ⊕ (DualComplex B × NNReal) → PUnit.{u + 1} ⊕ (DualComplex B × NNReal) → Prop
  | zero (q : DualComplex B) : ConeRel (Sum.inr (q, 0)) (Sum.inl PUnit.unit)

/-- The topological **cone** over `𝒟(B)`, obtained from `PUnit ⊕ (𝒟(B) × NNReal)` by
collapsing all height-zero points `(q, 0)` to the explicit apex. (When `𝒟(B)` is empty, the
cone consists of the apex alone.) -/
def Cone : Type u := Quot (ConeRel B)

namespace Cone

/-- The apex of the topological cone `DualComplex.Cone B`. -/
def apex : Cone B := Quot.mk _ (Sum.inl PUnit.unit)

/-- The point of `DualComplex.Cone B` at base `q : 𝒟(B)` and height `r : NNReal`. -/
def mk (q : DualComplex B) (r : NNReal) : Cone B := Quot.mk _ (Sum.inr (q, r))

/-- Every height-zero point in `DualComplex.Cone B` equals the apex. -/
@[simp] theorem mk_zero (q : DualComplex B) : mk B q 0 = apex B :=
  Quot.sound (ConeRel.zero q)

/-- Every point of `DualComplex.Cone B` is either `apex` or `mk q r` with `0 < r`. -/
theorem eq_apex_or_exists_pos (x : Cone B) :
    x = apex B ∨ ∃ (q : DualComplex B) (r : NNReal), 0 < r ∧ x = mk B q r := by
  induction x using Quot.ind with
  | mk y =>
    cases y with
    | inl u => exact Or.inl rfl
    | inr qr =>
      rcases eq_zero_or_pos qr.2 with h0 | hpos
      · rw [show qr = (qr.1, 0) from Prod.ext rfl h0]
        exact Or.inl (mk_zero B qr.1)
      · exact Or.inr ⟨qr.1, qr.2, hpos, rfl⟩

/-- Universal property of `DualComplex.Cone B` on sets. -/
def lift {Z : Sort*} (z₀ : Z) (g : DualComplex B → NNReal → Z) (hg : ∀ q, g q 0 = z₀) :
    Cone B → Z :=
  Quot.lift (Sum.elim (fun _ ↦ z₀) (fun qr ↦ g qr.1 qr.2)) fun _ _ h ↦ by
    cases h with
    | zero q => exact hg q

/-- Evaluating `Cone.lift` at the apex. -/
@[simp] theorem lift_apex {Z : Sort*} (z₀ : Z) (g : DualComplex B → NNReal → Z)
    (hg : ∀ q, g q 0 = z₀) : lift B z₀ g hg (apex B) = z₀ := by rfl

/-- Evaluating `Cone.lift` on a cone ray `mk q r`. -/
@[simp] theorem lift_mk {Z : Sort*} (z₀ : Z) (g : DualComplex B → NNReal → Z)
    (hg : ∀ q, g q 0 = z₀) (q : DualComplex B) (r : NNReal) :
    lift B z₀ g hg (mk B q r) = g q r := by rfl

/-- Extensionality for functions out of `DualComplex.Cone B`. -/
theorem hom_ext {Z : Sort*} {f g : Cone B → Z}
    (ha : f (apex B) = g (apex B)) (hm : ∀ q r, f (mk B q r) = g (mk B q r)) : f = g := by
  funext x
  induction x using Quot.ind with
  | mk y =>
    cases y with
    | inl _ => exact ha
    | inr qr => exact hm qr.1 qr.2

/-- Quotient topology on `DualComplex.Cone B` coinduced from `PUnit ⊕ (𝒟(B) × NNReal)`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (Cone B) :=
  coinduced (Sum.elim (fun _ : PUnit.{u + 1} ↦ apex B)
    (fun qr : DualComplex B × NNReal ↦ mk B qr.1 qr.2)) inferInstance

/-- The quotient map `PUnit ⊕ (𝒟(B) × NNReal) → DualComplex.Cone B`. -/
theorem isQuotientMap_mk :
    IsQuotientMap (Sum.elim (fun _ : PUnit.{u + 1} ↦ apex B)
      (fun qr : DualComplex B × NNReal ↦ mk B qr.1 qr.2)) :=
  { isCoinducing := ⟨rfl⟩
    surjective := fun x ↦ by
      induction x using Quot.ind with
      | mk y =>
        cases y with
        | inl u => exact ⟨Sum.inl u, rfl⟩
        | inr qr => exact ⟨Sum.inr qr, rfl⟩ }

/-- A map out of `DualComplex.Cone B` is continuous iff `q, r ↦ f (mk q r)` is continuous. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Cone B → Z} :
    Continuous f ↔ Continuous (fun qr : DualComplex B × NNReal ↦ f (mk B qr.1 qr.2)) := by
  rw [(isQuotientMap_mk B).continuous_iff, continuous_sum_dom]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨continuous_of_discreteTopology, h⟩⟩

/-- The cone ray map `(q, r) ↦ mk B q r` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk : Continuous (fun qr : DualComplex B × NNReal ↦ mk B qr.1 qr.2) :=
  (continuous_iff B).mp continuous_id

/-- Universal property of `DualComplex.Cone B` for continuous maps. -/
noncomputable def desc {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(DualComplex B × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) : C(Cone B, Z) where
  toFun := lift B z₀ (fun q r ↦ g (q, r)) hg
  continuous_toFun := (continuous_iff B).mpr g.continuous

/-- Evaluating `Cone.desc` at the apex. -/
@[simp] theorem desc_apex {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(DualComplex B × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) :
    desc B z₀ g hg (apex B) = z₀ := by rfl

/-- Evaluating `Cone.desc` on a cone ray `mk q r`. -/
@[simp] theorem desc_mk {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(DualComplex B × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) (q : DualComplex B)
    (r : NNReal) : desc B z₀ g hg (mk B q r) = g (q, r) := by rfl

/-- Extensionality for bundled continuous maps out of `DualComplex.Cone B`. -/
theorem continuousMap_ext {Z : Type*} [TopologicalSpace Z] {f g : C(Cone B, Z)}
    (ha : f (apex B) = g (apex B)) (hm : ∀ q r, f (mk B q r) = g (mk B q r)) : f = g :=
  DFunLike.coe_injective (hom_ext B ha hm)

end Cone

end DualComplex

namespace ConeComplex

variable (B : BranchComplex.{u})

private noncomputable def normalize {n : ℕ} (w : Fin n → NNReal) (hs : ∑ i, w i ≠ 0) :
    StdSimplex ℝ (Fin n) :=
  StdSimplex.normalize (fun i ↦ (w i : ℝ)) (fun _ ↦ NNReal.coe_nonneg _) (by exact_mod_cast hs)

private theorem normalize_weights {n : ℕ} (w : Fin n → NNReal) (hs : ∑ i, w i ≠ 0) (i : Fin n) :
    (normalize w hs).weights i = (w i : ℝ) / (∑ j, (w j : ℝ)) :=
  StdSimplex.weights_normalize _ _ _ i

private theorem continuous_normalize {n : ℕ} :
    Continuous (fun x : {w : Fin n → NNReal // ∑ i, w i ≠ 0} ↦ normalize x.val x.property) := by
  let g : {w : Fin n → NNReal // ∑ i, w i ≠ 0} →
      {v : Fin n → ℝ // (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≠ 0} :=
    fun x ↦ ⟨fun i ↦ (x.val i : ℝ), fun _ ↦ NNReal.coe_nonneg _,
      by simpa [← NNReal.coe_sum] using NNReal.coe_ne_zero.mpr x.property⟩
  have hg : Continuous g := Continuous.subtype_mk
    (continuous_pi fun i ↦
      NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtypeVal)) _
  exact StdSimplex.continuous_normalize.comp hg

private theorem normalize_extend {m n : ℕ} (f : Fin m ↪ Fin n) (w : Fin m → NNReal)
    (hs₁ : ∑ i, w i ≠ 0) (hs₂ : ∑ j, Function.extend f w 0 j ≠ 0) :
    (normalize w hs₁).map f = normalize (Function.extend f w 0) hs₂ := by
  have hext : (fun j ↦ NNReal.toReal (Function.extend f w 0 j)) =
      Function.extend f (fun i ↦ (w i : ℝ)) 0 := by
    funext j
    simpa [Function.comp_def, Pi.zero_def] using
      Function.apply_extend NNReal.toReal (⇑f) (0 : Fin n → NNReal) (g := w) j
  have h1 := StdSimplex.map_normalize_extend f.injective (fun i ↦ (w i : ℝ))
    (fun _ ↦ NNReal.coe_nonneg _) (by exact_mod_cast hs₁)
    (fun j ↦ by rw [← hext]; exact NNReal.coe_nonneg _)
    (by rw [← hext]; simpa [← NNReal.coe_sum] using NNReal.coe_ne_zero.mpr hs₂)
  refine h1.trans ?_
  congr 1
  exact hext.symm

private noncomputable def toOptionDual : ConeComplex B → Option (DualComplex B) :=
  Coend.lift B (weightFunctor NNReal)
    (fun n c w ↦ if hs : ∑ i, w i = 0 then none else some (DualComplex.ι B n c (normalize w hs)))
    fun m n f c w ↦ by
      have hsum : ∑ j, Function.extend f w 0 j = ∑ i, w i :=
        Finset.sum_extend_zero_of_injective w f.injective fun _ ↦ Finset.mem_univ _
      by_cases hs : ∑ i, w i = 0
      · simp [weightFunctor, hs, hsum]
      · have hs' : ∑ j, Function.extend f w 0 j ≠ 0 := hsum ▸ hs
        simp [weightFunctor, simplexFunctor, hs, hs', normalize_extend]

private theorem isSome_toOptionDual {p : ConeComplex B} (hp : totalWeight B p ≠ 0) :
    (toOptionDual B p).isSome := by
  obtain ⟨n, c, w, rfl⟩ := WeightedQuot.ι_jointly_surjective B NNReal p
  simpa [toOptionDual] using (by simpa using hp : ∑ i, w i ≠ 0)

private noncomputable def posConeToDual (p : {p : ConeComplex B // totalWeight B p ≠ 0}) :
    DualComplex B := (toOptionDual B p.val).get (isSome_toOptionDual B p.property)

private theorem posConeToDual_ι {n : ℕ} (c : B.cell n) (w : Fin n → NNReal) (hs : ∑ i, w i ≠ 0) :
    posConeToDual B ⟨WeightedQuot.ι B NNReal n c w, by simpa using hs⟩ =
      DualComplex.ι B n c (normalize w hs) := by simp [posConeToDual, toOptionDual]

private theorem smul_toNNReal_normalize {k : ℕ} (c' : B.cell k) (u : Fin k → NNReal)
    (hu : ∑ i, u i ≠ 0) :
    (∑ i, u i) • WeightedQuot.ι B NNReal k c' (fun i ↦ Real.toNNReal ((normalize u hu).weights i)) =
      WeightedQuot.ι B NNReal k c' u := by
  rw [WeightedQuot.smul_ι]
  congr 1
  ext i
  have hsum' : ∑ j, (u j : ℝ) ≠ 0 := by exact_mod_cast hu
  rw [smul_eq_mul, NNReal.coe_mul, NNReal.coe_sum, Real.coe_toNNReal _ ((normalize u hu).nonneg i),
    normalize_weights, mul_div_cancel₀ _ hsum']

private theorem continuous_posConeToDual : Continuous (posConeToDual B) := by
  let U : Set (ConeComplex B) := {p | totalWeight B p ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage (totalWeight B).continuous
  let π : (Σ (n : ℕ) (_ : B.cell n), (Fin n → NNReal)) → ConeComplex B :=
    fun x ↦ WeightedQuot.ι B NNReal x.1 x.2.1 x.2.2
  rw [((Coend.isQuotientMap_sigma B
    (weightFunctor NNReal)).restrictPreimage_isOpen hU).continuous_iff, continuous_def]
  intro W hW
  have hV : IsOpen (π ⁻¹' U) :=
    hU.preimage (Coend.isQuotientMap_sigma B (weightFunctor NNReal)).continuous
  rw [hV.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, isOpen_sigma_iff]
  intro n; rw [isOpen_sigma_iff]; intro c
  let S : Set (Fin n → NNReal) := {w | ∑ i, w i ≠ 0}
  have hS : IsOpen S := isOpen_ne.preimage (by fun_prop)
  convert hS.isOpenMap_subtypeVal _ (((Coend.continuous_ι B simplexFunctor n c).comp
    (continuous_normalize (n := n))).isOpen_preimage W hW)
  ext w; simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨⟨x, hmem⟩, hw, rfl⟩
    have hs : ∑ i, w i ≠ 0 := by simpa [U, π] using hmem
    refine ⟨⟨w, hs⟩, ?_, rfl⟩
    dsimp only [Function.comp_apply]
    change DualComplex.ι B n c (normalize w hs) ∈ W
    rwa [← posConeToDual_ι B c w hs]
  · rintro ⟨⟨w', hs⟩, hw, rfl⟩
    have hs' : ∑ i, w' i ≠ 0 := hs
    refine ⟨⟨⟨n, c, w'⟩, by simpa [U, π] using hs'⟩, ?_, rfl⟩
    dsimp only [Function.comp_apply, Set.restrictPreimage_mk]; rwa [posConeToDual_ι B c w' hs']

private theorem totalWeight_smul_toConeComplex_ne_zero (q : DualComplex B) {r : NNReal}
    (hr : 0 < r) : totalWeight B (r • DualComplex.toConeComplex B q) ≠ 0 := by simp [hr.ne']

private theorem posHomeomorph_left_inv (p : {p : ConeComplex B // totalWeight B p ≠ 0}) :
    (totalWeight B p.val) • DualComplex.toConeComplex B (posConeToDual B p) = p.val := by
  obtain ⟨p', hp'⟩ := p; obtain ⟨n, c, w, rfl⟩ := WeightedQuot.ι_jointly_surjective B NNReal p'
  have hs : ∑ i, w i ≠ 0 := by simpa using hp'
  rw [posConeToDual_ι B c w hs, DualComplex.toConeComplex_ι]
  simpa [totalWeight_ι] using smul_toNNReal_normalize B c w hs

private theorem posHomeomorph_right_inv (qr : DualComplex B × {r : NNReal // 0 < r}) :
    posConeToDual B ⟨qr.2.val • DualComplex.toConeComplex B qr.1,
      totalWeight_smul_toConeComplex_ne_zero B qr.1 qr.2.property⟩ = qr.1 := by
  rcases qr with ⟨q, ⟨r, hr⟩⟩
  have h := posHomeomorph_left_inv B ⟨r • DualComplex.toConeComplex B q,
    totalWeight_smul_toConeComplex_ne_zero B q hr⟩
  simp only [totalWeight_smul, DualComplex.totalWeight_toConeComplex, mul_one] at h
  have h' := congrArg (r⁻¹ • ·) h
  simp only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h'
  exact DualComplex.toConeComplex_injective B h'

/-- **Open-cone homeomorphism.** Removing the vertices from `Σ(B)` identifies
`{p // p.totalWeight ≠ 0}` with the open cone `𝒟(B) × (0, ∞)`. -/
noncomputable def posHomeomorph :
    {p : ConeComplex B // totalWeight B p ≠ 0} ≃ₜ DualComplex B × {r : NNReal // 0 < r} where
  toFun p := (posConeToDual B p, ⟨totalWeight B p.val, pos_iff_ne_zero.mpr p.property⟩)
  invFun qr := ⟨qr.2.val • DualComplex.toConeComplex B qr.1,
    totalWeight_smul_toConeComplex_ne_zero B qr.1 qr.2.property⟩
  left_inv p := Subtype.ext (posHomeomorph_left_inv B p)
  right_inv qr := Prod.ext (posHomeomorph_right_inv B qr)
    (Subtype.ext (by simp only [totalWeight_smul, DualComplex.totalWeight_toConeComplex, mul_one]))
  continuous_toFun :=
    (continuous_posConeToDual B).prodMk
      (((totalWeight B).continuous.comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun := Continuous.subtype_mk
    ((continuous_subtypeVal.comp continuous_snd).smul
      ((DualComplex.toConeComplex B).continuous.comp continuous_fst)) _

/-- **Unit-weight link homeomorphism.** `𝒟(B)` is homeomorphic to the unit-weight slice
`{p : ConeComplex B // p.totalWeight = 1}`. -/
noncomputable def unitWeightHomeomorph :
    DualComplex B ≃ₜ {p : ConeComplex B // totalWeight B p = 1} where
  toFun q := ⟨DualComplex.toConeComplex B q, DualComplex.totalWeight_toConeComplex B q⟩
  invFun p := (posHomeomorph B ⟨p.val, ne_of_eq_of_ne p.property one_ne_zero⟩).1
  left_inv q := by
    simpa [posHomeomorph, one_smul] using posHomeomorph_right_inv B (q, ⟨1, one_pos⟩)
  right_inv p := by
    apply Subtype.ext
    have h := posHomeomorph_left_inv B ⟨p.val, ne_of_eq_of_ne p.property one_ne_zero⟩
    simpa [posHomeomorph, p.property, one_smul] using h
  continuous_toFun := (DualComplex.toConeComplex B).continuous.subtype_mk _
  continuous_invFun := continuous_fst.comp
    ((posHomeomorph B).continuous.comp (continuous_subtypeVal.subtype_mk _))

/-- Second coordinate of `posHomeomorph` is the total weight. -/
@[simp] theorem posHomeomorph_apply_snd (p : {p : ConeComplex B // totalWeight B p ≠ 0}) :
    (posHomeomorph B p).2.val = totalWeight B p.val := by rfl

/-- Inverse of `posHomeomorph` scales the embedded dual complex by the positive radial height. -/
@[simp] theorem posHomeomorph_symm_apply (qr : DualComplex B × {r : NNReal // 0 < r}) :
    ((posHomeomorph B).symm qr).val = qr.2.val • DualComplex.toConeComplex B qr.1 := by rfl

/-- `unitWeightHomeomorph` acts via `DualComplex.toConeComplex`. -/
@[simp] theorem unitWeightHomeomorph_apply (q : DualComplex B) :
    (unitWeightHomeomorph B q).val = DualComplex.toConeComplex B q := by rfl

/-- When `B.cell 0` has a unique element, the complement of the cone vertex is homeomorphic to
`𝒟(B) × (0, ∞)`. -/
noncomputable def posHomeomorphOfUniqueZero [Unique (B.cell 0)] :
    {p : ConeComplex B // p ≠ vertex B default} ≃ₜ DualComplex B × {r : NNReal // 0 < r} :=
  ((Homeomorph.refl (ConeComplex B)).subtype (q := fun p ↦ totalWeight B p ≠ 0) fun p ↦
    (totalWeight_eq_zero_iff_eq_vertex B p).not.symm).trans (posHomeomorph B)

private theorem isQuotientMap_smul_weights {k : ℕ} :
    IsQuotientMap (fun wr : StdSimplex ℝ (Fin (k + 1)) × NNReal ↦
      fun i ↦ wr.2 * Real.toNNReal (wr.1.weights i)) := by
  let g : StdSimplex ℝ (Fin (k + 1)) × NNReal → (Fin (k + 1) → NNReal) :=
    fun wr i ↦ wr.2 * Real.toNNReal (wr.1.weights i)
  have hg_cont : Continuous g := continuous_pi fun i ↦ continuous_snd.mul
    (continuous_real_toNNReal.comp ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst))
  have hg_surj : Function.Surjective g := fun v ↦ by
    by_cases hs : ∑ i, v i = 0
    · refine ⟨(StdSimplex.single 0, 0), ?_⟩
      ext i
      have hv0 : v i = 0 := (Finset.sum_eq_zero_iff.mp hs) i (Finset.mem_univ i)
      simp [g, hv0]
    · refine ⟨(normalize v hs, ∑ i, v i), ?_⟩
      ext i
      have hsum : ∑ j, (v j : ℝ) ≠ 0 := by exact_mod_cast hs
      dsimp only [g]
      rw [NNReal.coe_mul, NNReal.coe_sum, Real.coe_toNNReal _ ((normalize v hs).nonneg i),
        normalize_weights, mul_div_cancel₀ _ hsum]
  have hg_proper : IsProperMap g := isProperMap_iff_isCompact_preimage.mpr ⟨hg_cont, fun K hK ↦ by
    have hK_sum : IsCompact ((fun v : Fin (k + 1) → NNReal ↦ ∑ i, v i) '' K) :=
      hK.image (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
    refine (isCompact_univ.prod hK_sum).of_isClosed_subset (hK.isClosed.preimage hg_cont) ?_
    rintro ⟨w, r⟩ hmem
    refine ⟨Set.mem_univ _, g (w, r), hmem, ?_⟩
    apply NNReal.eq
    simp [g, ← Finset.mul_sum, Real.coe_toNNReal _ (w.nonneg _), w.total_of_fintype]⟩
  exact hg_proper.isClosedMap.isQuotientMap hg_cont hg_surj

private theorem continuous_coneHomeomorph_invFun :
    Continuous (fun p : ConeComplex B ↦
      if hp : totalWeight B p = 0 then DualComplex.Cone.apex B
      else DualComplex.Cone.mk B (posConeToDual B ⟨p, hp⟩) (totalWeight B p)) := by
  rw [Coend.continuous_iff]
  intro n c
  cases n with
  | zero => exact continuous_of_discreteTopology
  | succ k =>
    rw [(isQuotientMap_smul_weights (k := k)).continuous_iff]
    have hcomp : (fun wr : StdSimplex ℝ (Fin (k + 1)) × NNReal ↦
        DualComplex.Cone.mk B (DualComplex.ι B (k + 1) c wr.1) wr.2) =
        ((fun p ↦ if hp : totalWeight B p = 0 then DualComplex.Cone.apex B
          else DualComplex.Cone.mk B (posConeToDual B ⟨p, hp⟩) (totalWeight B p)) ∘
          Coend.ι B (weightFunctor NNReal) (k + 1) c) ∘
          (fun wr : StdSimplex ℝ (Fin (k + 1)) × NNReal ↦
            fun i ↦ wr.2 * Real.toNNReal (wr.1.weights i)) := by
      funext ⟨w, r⟩
      dsimp only [Function.comp_apply]
      have hι : Coend.ι B (weightFunctor NNReal) (k + 1) c
            (fun i ↦ r * Real.toNNReal (w.weights i)) =
          r • DualComplex.toConeComplex B (DualComplex.ι B (k + 1) c w) := rfl
      simp only [hι]
      rcases eq_zero_or_pos r with rfl | hr
      · simp
      · simp only [totalWeight_smul, DualComplex.totalWeight_toConeComplex, mul_one, hr.ne',
          ↓reduceDIte]
        exact congrArg (fun q' ↦ DualComplex.Cone.mk B q' r)
          (posHomeomorph_right_inv B (DualComplex.ι B (k + 1) c w, ⟨r, hr⟩)).symm
    rw [← hcomp]
    exact (DualComplex.Cone.continuous_mk B).comp
      ((Coend.continuous_ι B simplexFunctor (k + 1) c).prodMap continuous_id)

/-- **Full cone homeomorphism (including the apex).** When `B.cell 0` has a unique element, the
radial map from the topological cone `DualComplex.Cone B` (collapsing height zero to the apex)
is a homeomorphism onto `ConeComplex B`. -/
noncomputable def coneHomeomorph [Unique (B.cell 0)] :
    DualComplex.Cone B ≃ₜ ConeComplex B where
  toFun := DualComplex.Cone.lift B (vertex B default)
    (fun q r ↦ r • DualComplex.toConeComplex B q)
    (fun q ↦ WeightedQuot.zero_smul_eq_vertex B NNReal (DualComplex.toConeComplex B q))
  invFun p := if hp : totalWeight B p = 0 then DualComplex.Cone.apex B
    else DualComplex.Cone.mk B (posConeToDual B ⟨p, hp⟩) (totalWeight B p)
  left_inv x := by
    rcases DualComplex.Cone.eq_apex_or_exists_pos B x with rfl | ⟨q, r, hr, rfl⟩
    · simp
    · simp only [DualComplex.Cone.lift_mk, totalWeight_smul, DualComplex.totalWeight_toConeComplex,
        mul_one, hr.ne', ↓reduceDIte]
      exact congrArg (fun q' ↦ DualComplex.Cone.mk B q' r)
        (posHomeomorph_right_inv B (q, ⟨r, hr⟩))
  right_inv p := by
    by_cases hp : totalWeight B p = 0
    · simp only [hp, ↓reduceDIte, DualComplex.Cone.lift_apex]
      exact ((totalWeight_eq_zero_iff_eq_vertex B p).mp hp).symm
    · simp only [hp, ↓reduceDIte, DualComplex.Cone.lift_mk]
      exact posHomeomorph_left_inv B ⟨p, hp⟩
  continuous_toFun := (DualComplex.Cone.continuous_iff B).mpr
    (continuous_snd.smul ((DualComplex.toConeComplex B).continuous.comp continuous_fst))
  continuous_invFun := continuous_coneHomeomorph_invFun B

/-- `coneHomeomorph` sends the cone apex to the unique vertex of `Σ(B)`. -/
@[simp] theorem coneHomeomorph_apex [Unique (B.cell 0)] :
    coneHomeomorph B (DualComplex.Cone.apex B) = vertex B default := by rfl

/-- `coneHomeomorph` acts on each ray `(q, r)` by radial scaling
`r • DualComplex.toConeComplex B q`. -/
@[simp] theorem coneHomeomorph_mk [Unique (B.cell 0)] (q : DualComplex B) (r : NNReal) :
    coneHomeomorph B (DualComplex.Cone.mk B q r) = r • DualComplex.toConeComplex B q := by rfl

/-- The inverse of `coneHomeomorph` sends the unique vertex to the cone apex. -/
@[simp] theorem coneHomeomorph_symm_vertex [Unique (B.cell 0)] :
    (coneHomeomorph B).symm (vertex B default) = DualComplex.Cone.apex B := by
  simp [coneHomeomorph]

end ConeComplex

/-- `DualComplex.toConeComplex` is a topological embedding. -/
theorem DualComplex.isEmbedding_toConeComplex (B : BranchComplex.{u}) :
    IsEmbedding (DualComplex.toConeComplex B) :=
  IsEmbedding.subtypeVal.comp (ConeComplex.unitWeightHomeomorph B).isEmbedding

end TauCeti.BranchComplex
