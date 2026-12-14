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
public import TauCeti.Geometry.Convex.ConvexSpace.NonnegativeWeights
public import TauCeti.Topology.ClosedCone
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.Logic.Function.Extend

/-!
# Cone complex, integral points, and dual complex of a branch complex

From a branch complex `B : TauCeti.BranchComplex`, this file constructs the three topological and
integral realizations of `B` as specializations of `TauCeti.BranchComplex.Coend`:

* `TauCeti.BranchComplex.ConeComplex B` (`WeightedQuot B NNReal`): the cone complex `Σ(B)`,
  carrying a continuous `NNReal`-action (`SMul`, `MulAction`, `ContinuousSMul` inherited from
  `WeightedQuot`), its continuous total weight map `ConeComplex.totalWeight`, and its cone vertices
  `WeightedQuot.vertex B NNReal`.
* `TauCeti.BranchComplex.IntegralPoints B` (`WeightedQuot B ℕ`): the integral points `Σ(B)(ℤ)`,
  carrying a `ℕ`-action (`SMul`, `MulAction` inherited from `WeightedQuot`), integral vertices
  `WeightedQuot.vertex B ℕ`, and the injective `ℕ`-equivariant inclusion
  `IntegralPoints.toConeComplex`.
* `TauCeti.BranchComplex.DualComplex B`: the coend `∫^n B.cell n × Δ^{Fin n}` over standard
  simplices `Convexity.StdSimplex ℝ (Fin n)` (empty for `n = 0`), equipped with the quotient
  topology from the disjoint union of simplices indexed by all cells. It is compact whenever
  `Σ n, B.cell (n + 1)` is finite (and in particular whenever `Σ n, B.cell n` is finite), embeds
  into `ConeComplex B` via `DualComplex.toConeComplex`, and
  satisfies the open-cone homeomorphism `ConeComplex.posHomeomorph`, the unit-weight link
  homeomorphism `ConeComplex.unitWeightHomeomorph`, and (when `B.cell 0` has a unique element)
  the full cone homeomorphism `ConeComplex.coneHomeomorph` from `ClosedCone (DualComplex B)`,
  including the apex at weight zero.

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

/-- Sum of weights `∑ i, w i`, well-defined and continuous on `Σ(B)`. -/
noncomputable def totalWeight : C(ConeComplex B, NNReal) :=
  Coend.desc B (weightFunctor NNReal)
    (fun n _ ↦ ⟨fun w : Fin n → NNReal ↦ ∑ i : Fin n, w i, by fun_prop⟩)
    fun _ _ f _ w ↦
      (Finset.sum_extend_zero_of_injective w f.injective fun _ ↦ Finset.mem_univ _).symm

/-- `totalWeight` on a representative is the sum of its weights. -/
@[simp] theorem totalWeight_ι (n : ℕ) (c : B.cell n) (w : Fin n → NNReal) :
    totalWeight B (WeightedQuot.ι B NNReal n c w) = ∑ i, w i :=
  Coend.desc_ι B (weightFunctor NNReal) _ _ n c w

/-- Every vertex of `Σ(B)` has total weight `0`. -/
@[simp] theorem totalWeight_vertex (c : B.cell 0) :
    totalWeight B (WeightedQuot.vertex B NNReal c) = 0 := by
  rw [WeightedQuot.vertex_def, totalWeight_ι]
  simp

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

/-- A point of `Σ(B)` has total weight `0` iff it is a vertex `WeightedQuot.vertex B NNReal c`. -/
theorem totalWeight_eq_zero_iff (p : ConeComplex B) :
    totalWeight B p = 0 ↔ p ∈ Set.range (WeightedQuot.vertex B NNReal) := by
  refine ⟨fun hp ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ totalWeight_vertex B c⟩
  obtain ⟨n, c, w, hw, rfl⟩ := WeightedQuot.exists_pos_rep B NNReal p
  rw [totalWeight_ι, Finset.sum_eq_zero_iff] at hp
  cases n with
  | zero =>
    exact ⟨c, (WeightedQuot.vertex_def B NNReal c).trans
      (congrArg (WeightedQuot.ι B NNReal 0 c) (Subsingleton.elim _ _))⟩
  | succ k => exact absurd (hp 0 (Finset.mem_univ 0)) (hw 0).ne'

/-- When `B.cell 0` has a unique element, a point has total weight `0` iff it is the unique
vertex. -/
theorem totalWeight_eq_zero_iff_eq_vertex [Unique (B.cell 0)] (p : ConeComplex B) :
    totalWeight B p = 0 ↔ p = WeightedQuot.vertex B NNReal default := by
  rw [totalWeight_eq_zero_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ congrArg (WeightedQuot.vertex B NNReal) (Subsingleton.elim c default),
    fun h ↦ ⟨default, h.symm⟩⟩

end ConeComplex

namespace IntegralPoints

variable (B : BranchComplex.{u})

/-- Natural inclusion of integral points `Σ(B)(ℤ)` into `Σ(B)`. -/
noncomputable def toConeComplex : IntegralPoints B → ConeComplex B :=
  WeightedQuot.mapCoeff B Nat.cast Nat.cast_zero

/-- Evaluating `IntegralPoints.toConeComplex` on a generator. -/
@[simp] theorem toConeComplex_ι (n : ℕ) (c : B.cell n) (w : Fin n → ℕ) :
    toConeComplex B (WeightedQuot.ι B ℕ n c w) =
      WeightedQuot.ι B NNReal n c (fun i ↦ (w i : NNReal)) :=
  WeightedQuot.mapCoeff_ι B Nat.cast Nat.cast_zero n c w

/-- `IntegralPoints.toConeComplex` sends integral vertices to cone vertices. -/
@[simp] theorem toConeComplex_vertex (c : B.cell 0) :
    toConeComplex B (WeightedQuot.vertex B ℕ c) = WeightedQuot.vertex B NNReal c :=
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

/-- `IntegralPoints.toConeComplex` is natural with respect to morphisms of branch complexes. -/
@[simp] theorem map_toConeComplex {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}}
    (φ : Hom B₁ B₂) (p : IntegralPoints B₁) :
    Coend.map φ (toConeComplex B₁ p) = toConeComplex B₂ (Coend.map φ p) :=
  WeightedQuot.map_mapCoeff φ Nat.cast Nat.cast_zero p

end IntegralPoints

/-- The covariant functor `Fin n ↦ StdSimplex ℝ (Fin n)` pushing simplices forward along
injections. -/
noncomputable abbrev simplexFunctor : FinInj ⥤ Type where
  obj m := StdSimplex ℝ (Fin m.len)
  map {X Y} (f : Fin X.len ↪ Fin Y.len) := TypeCat.ofHom (StdSimplex.map (R := ℝ) (f : _ → _))
  map_id _ := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun w ↦ StdSimplex.map_id w))
  map_comp {X Y Z} (f : Fin X.len ↪ Fin Y.len) (g : Fin Y.len ↪ Fin Z.len) :=
    TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun w ↦ by
      -- The category composition is embedding composition, with underlying map `g ∘ f`.
      change StdSimplex.map (R := ℝ) (⇑(f.trans g)) w = _
      rw [Function.Embedding.coe_trans]
      exact (StdSimplex.map_map w (f : _ → _) (g : _ → _)).symm))

/-- The simplex functor pushes a simplex forward along the underlying injection. -/
@[simp↓]
theorem simplexFunctor_map_apply {m n : ℕ} (f : Fin m ↪ Fin n)
    (w : StdSimplex ℝ (Fin m)) :
    simplexFunctor.map (X := ⟨m⟩) (Y := ⟨n⟩) f w = w.map f := (rfl)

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
    ι B m (B.restrict f c) w = ι B n c (w.map f) :=
  Coend.ι_map B simplexFunctor f c w

/-- Every point of `𝒟(B)` lies in the image of some simplex chart `ι B n c w`. -/
theorem ι_jointly_surjective (q : DualComplex B) : ∃ n c w, ι B n c w = q :=
  Coend.ι_jointly_surjective B simplexFunctor q

/-- The positive-rank simplex charts cover the dual complex. -/
theorem ι_jointly_surjective_pos (q : DualComplex B) : ∃ n c w, ι B (n + 1) c w = q := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B q
  cases n with
  | zero => exact absurd (by simpa using w.total_of_fintype) (zero_ne_one : (0 : ℝ) ≠ 1)
  | succ k => exact ⟨k, c, w, rfl⟩

/-- `𝒟(B)` is empty iff `B` has no cells of positive rank (rank-zero cells contribute only
vertices of the cone complex). -/
theorem isEmpty_iff : IsEmpty (DualComplex B) ↔ ∀ n, IsEmpty (B.cell (n + 1)) := by
  refine ⟨fun h n ↦ ⟨fun c ↦ ?_⟩, fun h ↦ ⟨fun q ↦ ?_⟩⟩
  · exact h.false (ι B (n + 1) c (StdSimplex.single (R := ℝ) (0 : Fin (n + 1))))
  · obtain ⟨n, c, _, _⟩ := ι_jointly_surjective_pos B q
    exact (h n).false c

/-- A dual complex with finitely many positive-rank cells is compact. -/
instance compactSpace_of_finite_pos [Finite (Σ n, B.cell (n + 1))] :
    CompactSpace (DualComplex B) := by
  let π : (Σ p : (Σ n, B.cell (n + 1)), StdSimplex ℝ (Fin (p.1 + 1))) → DualComplex B :=
    fun ⟨⟨n, c⟩, w⟩ ↦ ι B (n + 1) c w
  have hsurj : Function.Surjective π := fun q ↦ by
    obtain ⟨n, c, w, hw⟩ := ι_jointly_surjective_pos B q
    exact ⟨⟨⟨n, c⟩, w⟩, hw⟩
  rw [← isCompact_univ_iff, ← hsurj.range_eq]
  exact isCompact_range
    (continuous_sigma fun ⟨n, c⟩ ↦ Coend.continuous_ι B simplexFunctor (n + 1) c)

/-- A dual complex with finitely many cells is compact. -/
instance compactSpace [Finite (Σ n, B.cell n)] : CompactSpace (DualComplex B) :=
  haveI : Finite (Σ n, B.cell (n + 1)) :=
    Finite.of_injective (fun x : Σ n, B.cell (n + 1) ↦ (⟨x.1 + 1, x.2⟩ : Σ n, B.cell n))
      fun ⟨n₁, c₁⟩ ⟨n₂, c₂⟩ h ↦ by cases h; rfl
  compactSpace_of_finite_pos B

private theorem toNNReal_weights_natural ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n)
    (w : StdSimplex ℝ (Fin m)) :
    (fun i ↦ Real.toNNReal ((simplexFunctor.map (X := ⟨m⟩) (Y := ⟨n⟩) f w).weights i)) =
      (weightFunctor NNReal).map (X := ⟨m⟩) (Y := ⟨n⟩) f (fun i ↦ Real.toNNReal (w.weights i)) := by
  rw [simplexFunctor_map_apply, weightFunctor_map_apply]
  simp_rw [StdSimplex.weights_map_eq_extend f.injective]
  exact Function.comp_extend_zero Real.toNNReal Real.toNNReal_zero f (fun i ↦ w.weights i)

/-- Canonical continuous embedding of `𝒟(B)` into `Σ(B)` as the locus of total weight `1`. -/
noncomputable def toConeComplex : C(DualComplex B, ConeComplex B) where
  toFun := Coend.mapCoeff B (fun _ (w : StdSimplex ℝ (Fin _)) i ↦ Real.toNNReal (w.weights i))
    toNNReal_weights_natural
  continuous_toFun := Coend.continuous_mapCoeff B _
    (fun _ ↦ continuous_pi fun i ↦
      continuous_real_toNNReal.comp (StdSimplex.continuous_weights_apply ℝ i)) _

/-- Evaluating `DualComplex.toConeComplex` on a simplex chart. -/
@[simp] theorem toConeComplex_ι (n : ℕ) (c : B.cell n) (w : StdSimplex ℝ (Fin n)) :
    toConeComplex B (ι B n c w) =
      WeightedQuot.ι B NNReal n c (fun i ↦ Real.toNNReal (w.weights i)) :=
  Coend.mapCoeff_ι B (W₁ := simplexFunctor) (W₂ := weightFunctor NNReal) _ _ n c w

/-- The image of `𝒟(B)` in `Σ(B)` has constant total weight `1`. -/
@[simp] theorem totalWeight_toConeComplex (q : DualComplex B) :
    ConeComplex.totalWeight B (toConeComplex B q) = 1 := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B q
  apply NNReal.eq
  simp [Real.coe_toNNReal _ (w.nonneg _), w.total_of_fintype]

/-- `DualComplex.toConeComplex` is natural with respect to morphisms of branch complexes. -/
@[simp] theorem map_toConeComplex {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}}
    (φ : Hom B₁ B₂) (q : DualComplex B₁) :
    Coend.map φ (toConeComplex B₁ q) = toConeComplex B₂ (Coend.map φ q) :=
  Coend.map_mapCoeff φ (W₁ := simplexFunctor) (W₂ := weightFunctor NNReal)
    (fun _ w i ↦ Real.toNNReal (w.weights i)) toNNReal_weights_natural q

/-- Every point of `𝒟(B)` has a representative in the open interior of some simplex. -/
theorem exists_pos_rep (q : DualComplex B) :
    ∃ n c w, (∀ i, 0 < w.weights i) ∧ ι B n c w = q := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B q
  obtain ⟨k, f, w₀, hf, hw₀, rfl⟩ := StdSimplex.exists_strictMono_map_eq w
  refine ⟨k + 1, B.restrict ⟨f, hf.injective⟩ c, w₀,
    fun j ↦ lt_of_le_of_ne (w₀.nonneg j) (hw₀ j).symm, ι_map B ⟨f, hf.injective⟩ c w₀⟩

/-- `DualComplex.toConeComplex` is injective. -/
theorem toConeComplex_injective : Function.Injective (toConeComplex B) := by
  intro q₁ q₂ hq
  obtain ⟨n₁, c₁, w₁, hw₁, rfl⟩ := exists_pos_rep B q₁
  obtain ⟨n₂, c₂, w₂, hw₂, rfl⟩ := exists_pos_rep B q₂
  simp only [toConeComplex_ι] at hq
  obtain ⟨e, hc, hw⟩ := (WeightedQuot.ι_eq_iff_of_pos B NNReal
    (fun i ↦ Real.toNNReal_pos.mpr (hw₁ i)) (fun j ↦ Real.toNNReal_pos.mpr (hw₂ j))).mp hq
  rw [← (StdSimplex.map_equiv_eq_iff_toNNReal_weights e w₁ w₂).mpr hw, ← hc]
  exact ι_map B e.toEmbedding c₂ w₁

/-- **Normal form theorem for `DualComplex`.** Two open-interior representatives define the same
point in `𝒟(B)` iff they are related by a coordinate bijection intertwining cells and weights. -/
theorem ι_eq_iff_of_pos {n₁ n₂ : ℕ} {c₁ : B.cell n₁} {c₂ : B.cell n₂}
    {w₁ : StdSimplex ℝ (Fin n₁)} {w₂ : StdSimplex ℝ (Fin n₂)}
    (hw₁ : ∀ i, 0 < w₁.weights i) (hw₂ : ∀ j, 0 < w₂.weights j) :
    ι B n₁ c₁ w₁ = ι B n₂ c₂ w₂ ↔
      ∃ e : Fin n₁ ≃ Fin n₂, B.restrict e.toEmbedding c₂ = c₁ ∧ w₁.map e = w₂ := by
  rw [← (toConeComplex_injective B).eq_iff, toConeComplex_ι, toConeComplex_ι,
    WeightedQuot.ι_eq_iff_of_pos B NNReal (fun i ↦ Real.toNNReal_pos.mpr (hw₁ i))
      (fun j ↦ Real.toNNReal_pos.mpr (hw₂ j))]
  exact exists_congr fun e ↦ and_congr_right fun _ ↦
    (StdSimplex.map_equiv_eq_iff_toNNReal_weights e w₁ w₂).symm

/-- On a fixed `n`-cell `c`, open-interior points are identified precisely by `B.stabilizer c`. -/
theorem ι_eq_iff_exists_mem_stabilizer_of_pos {n : ℕ} (c : B.cell n)
    {w₁ w₂ : StdSimplex ℝ (Fin n)} (hw₁ : ∀ i, 0 < w₁.weights i) (hw₂ : ∀ i, 0 < w₂.weights i) :
    ι B n c w₁ = ι B n c w₂ ↔ ∃ σ ∈ B.stabilizer c, w₁.map σ = w₂ :=
  (ι_eq_iff_of_pos B hw₁ hw₂).trans (exists_congr fun σ ↦ by simp [mem_stabilizer_iff])


end DualComplex

namespace ConeComplex

variable (B : BranchComplex.{u})

private noncomputable def toOptionDual : ConeComplex B → Option (DualComplex B) :=
  Coend.lift B (weightFunctor NNReal)
    (fun n c w ↦ if hs : ∑ i, w i = 0 then none
      else some (DualComplex.ι B n c (StdSimplex.normalizeNNReal w hs)))
    fun m n f c w ↦ by
      have hsum : ∑ j, Function.extend f w 0 j = ∑ i, w i :=
        Finset.sum_extend_zero_of_injective w f.injective fun _ ↦ Finset.mem_univ _
      -- Expose the chart's zero extension so both branches can use the same total weight.
      dsimp only [weightFunctor, TypeCat.ofHom_apply]
      by_cases hs : ∑ i, w i = 0
      · simp only [hs, hsum, dite_true]
      · have hs' : ∑ j, Function.extend f w 0 j ≠ 0 := hsum ▸ hs
        rw [dite_eq_right hs, dite_eq_right hs', DualComplex.ι_map,
          StdSimplex.map_normalizeNNReal_extend f.injective]

private theorem toOptionDual_ι (n : ℕ) (c : B.cell n) (w : Fin n → NNReal) :
    toOptionDual B (WeightedQuot.ι B NNReal n c w) =
      if hs : ∑ i, w i = 0 then none
      else some (DualComplex.ι B n c (StdSimplex.normalizeNNReal w hs)) := by
  simp only [toOptionDual, Coend.lift_ι]

private theorem isSome_toOptionDual {p : ConeComplex B} (hp : totalWeight B p ≠ 0) :
    (toOptionDual B p).isSome := by
  obtain ⟨n, c, w, rfl⟩ := WeightedQuot.ι_jointly_surjective B NNReal p
  rw [totalWeight_ι] at hp
  simp only [toOptionDual_ι, dite_eq_right hp, Option.isSome_some]

private noncomputable def posConeToDual (p : {p : ConeComplex B // totalWeight B p ≠ 0}) :
    DualComplex B := (toOptionDual B p.val).get (isSome_toOptionDual B p.property)

private theorem posConeToDual_ι {n : ℕ} (c : B.cell n) (w : Fin n → NNReal) (hs : ∑ i, w i ≠ 0) :
    posConeToDual B ⟨WeightedQuot.ι B NNReal n c w, by simpa using hs⟩ =
      DualComplex.ι B n c (StdSimplex.normalizeNNReal w hs) := by
  simp only [posConeToDual, toOptionDual_ι, dite_eq_right hs, Option.get_some]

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
    StdSimplex.continuous_normalizeNNReal).isOpen_preimage W hW)
  ext w; simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨⟨x, hmem⟩, hw, rfl⟩
    have hs : ∑ i, w i ≠ 0 := by simpa [U, π] using hmem
    refine ⟨⟨w, hs⟩, ?_, rfl⟩
    -- The chart of the restricted quotient evaluates at the same underlying weight vector.
    dsimp only [Function.comp_apply]
    change DualComplex.ι B n c (StdSimplex.normalizeNNReal w hs) ∈ W
    rwa [← posConeToDual_ι B c w hs]
  · rintro ⟨⟨w', hs⟩, hw, rfl⟩
    have hs' : ∑ i, w' i ≠ 0 := hs
    refine ⟨⟨⟨n, c, w'⟩, by simpa [U, π] using hs'⟩, ?_, rfl⟩
    -- Unpack the sigma point in the restricted quotient chart to apply its evaluation lemma.
    dsimp only [Function.comp_apply, Set.restrictPreimage_mk]
    rwa [posConeToDual_ι B c w' hs']

private theorem totalWeight_smul_toConeComplex_ne_zero (q : DualComplex B) {r : NNReal}
    (hr : 0 < r) : totalWeight B (r • DualComplex.toConeComplex B q) ≠ 0 := by simp [hr.ne']

private theorem posHomeomorph_left_inv (p : {p : ConeComplex B // totalWeight B p ≠ 0}) :
    (totalWeight B p.val) • DualComplex.toConeComplex B (posConeToDual B p) = p.val := by
  obtain ⟨p', hp'⟩ := p; obtain ⟨n, c, w, rfl⟩ := WeightedQuot.ι_jointly_surjective B NNReal p'
  have hs : ∑ i, w i ≠ 0 := by simpa using hp'
  rw [posConeToDual_ι B c w hs, DualComplex.toConeComplex_ι]
  rw [totalWeight_ι, WeightedQuot.smul_ι]
  congr 1
  exact funext (StdSimplex.sum_mul_toNNReal_normalizeNNReal_weights w hs)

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

/-- Second coordinate of `posHomeomorph` is the total weight. -/
@[simp] theorem posHomeomorph_apply_snd (p : {p : ConeComplex B // totalWeight B p ≠ 0}) :
    (posHomeomorph B p).2.val = totalWeight B p.val := by rfl

/-- The first coordinate of the open-cone homeomorphism normalizes the chart weights. -/
@[simp] theorem posHomeomorph_apply_fst_ι {n : ℕ} (c : B.cell n) (w : Fin n → NNReal)
    (hs : ∑ i, w i ≠ 0) :
    (posHomeomorph B ⟨WeightedQuot.ι B NNReal n c w, by simpa using hs⟩).1 =
      DualComplex.ι B n c (StdSimplex.normalizeNNReal w hs) :=
  posConeToDual_ι B c w hs

/-- Inverse of `posHomeomorph` scales the embedded dual complex by the positive radial height. -/
@[simp] theorem posHomeomorph_symm_apply (qr : DualComplex B × {r : NNReal // 0 < r}) :
    ((posHomeomorph B).symm qr).val = qr.2.val • DualComplex.toConeComplex B qr.1 := by rfl

/-- **Unit-weight link homeomorphism.** `𝒟(B)` is homeomorphic to the unit-weight slice
`{p : ConeComplex B // p.totalWeight = 1}`. -/
noncomputable def unitWeightHomeomorph :
    DualComplex B ≃ₜ {p : ConeComplex B // totalWeight B p = 1} where
  toFun q := ⟨DualComplex.toConeComplex B q, DualComplex.totalWeight_toConeComplex B q⟩
  invFun p := (posHomeomorph B ⟨p.val, ne_of_eq_of_ne p.property one_ne_zero⟩).1
  left_inv q := by
    have h : (posHomeomorph B).symm (q, ⟨1, one_pos⟩) =
        ⟨DualComplex.toConeComplex B q,
          ne_of_eq_of_ne (DualComplex.totalWeight_toConeComplex B q) one_ne_zero⟩ :=
      Subtype.ext (by rw [posHomeomorph_symm_apply, one_smul])
    simpa only [h] using congrArg Prod.fst ((posHomeomorph B).apply_symm_apply (q, ⟨1, one_pos⟩))
  right_inv p := by
    apply Subtype.ext
    let p' : {p : ConeComplex B // totalWeight B p ≠ 0} :=
      ⟨p.val, ne_of_eq_of_ne p.property one_ne_zero⟩
    have h := congrArg Subtype.val ((posHomeomorph B).symm_apply_apply p')
    simpa only [posHomeomorph_symm_apply, posHomeomorph_apply_snd, p', p.property, one_smul] using h
  continuous_toFun := (DualComplex.toConeComplex B).continuous.subtype_mk _
  continuous_invFun := continuous_fst.comp
    ((posHomeomorph B).continuous.comp (continuous_subtypeVal.subtype_mk _))

/-- `unitWeightHomeomorph` acts via `DualComplex.toConeComplex`. -/
@[simp] theorem unitWeightHomeomorph_apply (q : DualComplex B) :
    (unitWeightHomeomorph B q).val = DualComplex.toConeComplex B q := by rfl

/-- On the unit-weight slice, the inverse takes the base of the open-cone homeomorphism. -/
theorem unitWeightHomeomorph_symm_apply (p : {p : ConeComplex B // totalWeight B p = 1}) :
    (unitWeightHomeomorph B).symm p =
      (posHomeomorph B ⟨p.val, ne_of_eq_of_ne p.property one_ne_zero⟩).1 := (rfl)

/-- When `B.cell 0` has a unique element, the complement of the cone vertex is homeomorphic to
`𝒟(B) × (0, ∞)`. -/
noncomputable def posHomeomorphOfUniqueZero [Unique (B.cell 0)] :
    {p : ConeComplex B // p ≠ WeightedQuot.vertex B NNReal default} ≃ₜ
      DualComplex B × {r : NNReal // 0 < r} :=
  ((Homeomorph.refl (ConeComplex B)).subtype (q := fun p ↦ totalWeight B p ≠ 0) fun p ↦
    (totalWeight_eq_zero_iff_eq_vertex B p).not.symm).trans (posHomeomorph B)

/-- `posHomeomorphOfUniqueZero` agrees with `posHomeomorph` after converting the nonzero-weight
condition. -/
theorem posHomeomorphOfUniqueZero_apply [Unique (B.cell 0)]
    (p : {p : ConeComplex B // p ≠ WeightedQuot.vertex B NNReal default}) :
    posHomeomorphOfUniqueZero B p =
      posHomeomorph B ⟨p.val, (totalWeight_eq_zero_iff_eq_vertex B p.val).not.mpr p.property⟩ := by
  simp only [posHomeomorphOfUniqueZero, Homeomorph.trans_apply]
  exact congrArg (posHomeomorph B) (Subtype.ext rfl)

/-- Second coordinate of `posHomeomorphOfUniqueZero` is the total weight. -/
@[simp] theorem posHomeomorphOfUniqueZero_apply_snd [Unique (B.cell 0)]
    (p : {p : ConeComplex B // p ≠ WeightedQuot.vertex B NNReal default}) :
    (posHomeomorphOfUniqueZero B p).2.val = totalWeight B p.val := by
  rw [posHomeomorphOfUniqueZero_apply, posHomeomorph_apply_snd]

/-- The inverse of `posHomeomorphOfUniqueZero` agrees with the inverse of `posHomeomorph` after
converting the subtype condition. -/
theorem posHomeomorphOfUniqueZero_symm_eq [Unique (B.cell 0)]
    (qr : DualComplex B × {r : NNReal // 0 < r}) :
    (posHomeomorphOfUniqueZero B).symm qr =
      ⟨((posHomeomorph B).symm qr).val,
        (totalWeight_eq_zero_iff_eq_vertex B _).not.mp ((posHomeomorph B).symm qr).property⟩ := by
  simp only [posHomeomorphOfUniqueZero, Homeomorph.symm_trans_apply]
  exact Subtype.ext rfl

/-- Inverse of `posHomeomorphOfUniqueZero` scales the embedded dual complex by the positive radial
height. -/
@[simp] theorem posHomeomorphOfUniqueZero_symm_apply [Unique (B.cell 0)]
    (qr : DualComplex B × {r : NNReal // 0 < r}) :
    ((posHomeomorphOfUniqueZero B).symm qr).val =
      qr.2.val • DualComplex.toConeComplex B qr.1 := by
  rw [posHomeomorphOfUniqueZero_symm_eq, posHomeomorph_symm_apply]

private noncomputable def coneInv (p : ConeComplex B) : ClosedCone (DualComplex B) :=
  if hp : totalWeight B p = 0 then ClosedCone.apex (DualComplex B)
  else ClosedCone.mk (DualComplex B) (posConeToDual B ⟨p, hp⟩) (totalWeight B p)

private theorem coneInv_of_eq_zero {p : ConeComplex B} (hp : totalWeight B p = 0) :
    coneInv B p = ClosedCone.apex (DualComplex B) := by
  simp [coneInv, hp]

private theorem coneInv_of_ne_zero {p : ConeComplex B} (hp : totalWeight B p ≠ 0) :
    coneInv B p = ClosedCone.mk (DualComplex B) (posConeToDual B ⟨p, hp⟩) (totalWeight B p) := by
  simp [coneInv, hp]

private theorem coneInv_smul (q : DualComplex B) (r : NNReal) :
    coneInv B (r • DualComplex.toConeComplex B q) = ClosedCone.mk (DualComplex B) q r := by
  rcases eq_zero_or_pos r with rfl | hr
  · rw [coneInv_of_eq_zero B (by simp), ClosedCone.mk_zero]
  · have h := totalWeight_smul_toConeComplex_ne_zero B q hr
    rw [coneInv_of_ne_zero B h]
    simp only [totalWeight_smul, DualComplex.totalWeight_toConeComplex, mul_one]
    exact congrArg (fun q' ↦ ClosedCone.mk (DualComplex B) q' r)
      (posHomeomorph_right_inv B (q, ⟨r, hr⟩))

private theorem continuous_coneInv : Continuous (coneInv B) := by
  rw [Coend.continuous_iff]
  intro n c
  cases n with
  | zero => exact continuous_of_discreteTopology
  | succ k =>
    rw [(StdSimplex.isQuotientMap_smul_weights (ι := Fin (k + 1))).continuous_iff]
    have hcomp : (fun wr : StdSimplex ℝ (Fin (k + 1)) × NNReal ↦
        ClosedCone.mk (DualComplex B) (DualComplex.ι B (k + 1) c wr.1) wr.2) =
        (coneInv B ∘ Coend.ι B (weightFunctor NNReal) (k + 1) c) ∘
          (fun wr : StdSimplex ℝ (Fin (k + 1)) × NNReal ↦
            fun i ↦ wr.2 * Real.toNNReal (wr.1.weights i)) := by
      funext ⟨w, r⟩
      simp only [Function.comp_apply]
      have hι : Coend.ι B (weightFunctor NNReal) (k + 1) c
            (fun i ↦ r * Real.toNNReal (w.weights i)) =
          r • DualComplex.toConeComplex B (DualComplex.ι B (k + 1) c w) := by
        simp only [DualComplex.toConeComplex_ι, WeightedQuot.smul_ι, smul_eq_mul]
      rw [hι, coneInv_smul]
    rw [← hcomp]
    exact (ClosedCone.continuous_mk (DualComplex B)).comp
      ((Coend.continuous_ι B simplexFunctor (k + 1) c).prodMap continuous_id)

/-- **Full cone homeomorphism (including the apex).** When `B.cell 0` has a unique element, the
radial map from the topological cone `ClosedCone (DualComplex B)` is a homeomorphism onto
`ConeComplex B` and sends the apex to the unique vertex. -/
noncomputable def coneHomeomorph [Unique (B.cell 0)] :
    ClosedCone (DualComplex B) ≃ₜ ConeComplex B where
  toFun := ClosedCone.lift (DualComplex B) (WeightedQuot.vertex B NNReal default)
    (fun q r ↦ r • DualComplex.toConeComplex B q)
    (fun q ↦ WeightedQuot.zero_smul_eq_vertex B NNReal (DualComplex.toConeComplex B q))
  invFun := coneInv B
  left_inv x := by
    rcases ClosedCone.eq_apex_or_exists_pos (DualComplex B) x with rfl | ⟨q, r, _, rfl⟩
    · rw [ClosedCone.lift_apex, coneInv_of_eq_zero B (totalWeight_vertex B default)]
    · rw [ClosedCone.lift_mk, coneInv_smul]
  right_inv p := by
    by_cases hp : totalWeight B p = 0
    · rw [coneInv_of_eq_zero B hp, ClosedCone.lift_apex]
      exact ((totalWeight_eq_zero_iff_eq_vertex B p).mp hp).symm
    · rw [coneInv_of_ne_zero B hp, ClosedCone.lift_mk]
      exact posHomeomorph_left_inv B ⟨p, hp⟩
  continuous_toFun := by
    refine (ClosedCone.continuous_iff (DualComplex B)).mpr ?_
    simp only [ClosedCone.lift_mk]
    exact continuous_snd.smul ((DualComplex.toConeComplex B).continuous.comp continuous_fst)
  continuous_invFun := continuous_coneInv B

/-- `coneHomeomorph` sends the cone apex to the unique vertex of `Σ(B)`. -/
@[simp] theorem coneHomeomorph_apex [Unique (B.cell 0)] :
    coneHomeomorph B (ClosedCone.apex (DualComplex B)) = WeightedQuot.vertex B NNReal default :=
  ClosedCone.lift_apex _ _ _ _

/-- `coneHomeomorph` acts on each ray `(q, r)` by radial scaling
`r • DualComplex.toConeComplex B q`. -/
@[simp] theorem coneHomeomorph_mk [Unique (B.cell 0)] (q : DualComplex B) (r : NNReal) :
    coneHomeomorph B (ClosedCone.mk (DualComplex B) q r) = r • DualComplex.toConeComplex B q :=
  ClosedCone.lift_mk _ _ _ _ q r

/-- The inverse of `coneHomeomorph` sends the unique vertex to the cone apex. -/
@[simp] theorem coneHomeomorph_symm_vertex [Unique (B.cell 0)] :
    (coneHomeomorph B).symm (WeightedQuot.vertex B NNReal default) =
      ClosedCone.apex (DualComplex B) :=
  coneInv_of_eq_zero B (totalWeight_vertex B default)

/-- At nonzero weight, the inverse takes the base from the open-cone homeomorphism and uses
the total weight as its height. -/
theorem coneHomeomorph_symm_apply_of_ne_zero [Unique (B.cell 0)] {p : ConeComplex B}
    (hp : totalWeight B p ≠ 0) :
    (coneHomeomorph B).symm p =
      ClosedCone.mk (DualComplex B) ((posHomeomorph B ⟨p, hp⟩).1) (totalWeight B p) :=
  coneInv_of_ne_zero B hp

end ConeComplex

/-- `DualComplex.toConeComplex` is a topological embedding. -/
theorem DualComplex.isEmbedding_toConeComplex (B : BranchComplex.{u}) :
    IsEmbedding (DualComplex.toConeComplex B) :=
  IsEmbedding.subtypeVal.comp (ConeComplex.unitWeightHomeomorph B).isEmbedding

end TauCeti.BranchComplex
