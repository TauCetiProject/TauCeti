/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import TauCeti.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Branch complexes, dual complexes, and cone complexes

A **branch complex** `TauCeti.BranchComplex` is a contravariant functor from the category of finite
sets and injections (`Fin m ↪ Fin n`) to types: it assigns to each `n : ℕ` a type of `n`-tuples
of branches and to each injection `Fin m ↪ Fin n` the map forgetting the remaining branches. In
particular, `Equiv.Perm (Fin n)` acts on `n`-cells, with stabilizer `BranchComplex.stabilizer c`.

From a branch complex `B`, we construct the coend in three realizations:

* `TauCeti.BranchComplex.WeightedQuot B M`: `∫^n B.cell n × (Fin n → M)` for `[Zero M]`, modulo
  extending weights by `0` along injections, with its **normal form theorem**
  (`exists_ne_zero_rep`, `ι_eq_iff_of_ne_zero`).
* `TauCeti.BranchComplex.ConeComplex B` (`M = NNReal`) and `TauCeti.BranchComplex.IntegralPoints B`
  (`M = ℕ`), carrying a continuous `NNReal`-action (resp. `ℕ`-action), continuous `totalWeight`,
  and cone vertices `ConeComplex.vertex`.
* `TauCeti.BranchComplex.DualComplex B`: `∫^n B.cell n × Δ^{Fin n}` over standard simplices
  `Convexity.StdSimplex ℝ (Fin n)` (empty for `n = 0`), compact whenever `Σ n, B.cell n` is
  finite, with injective embedding `DualComplex.toConeComplex`, open-cone homeomorphism
  `ConeComplex.posHomeomorph`, and link homeomorphism `ConeComplex.unitWeightHomeomorph`.

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.4).
* T. de Fernex, J. Kollár, C. Xu, *The dual complex of singularities*, arXiv:1212.1675, Def. 8.
* P. Hacking, S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, Def. 3-8.
-/

public section

open Convexity TopologicalSpace Topology

namespace TauCeti

/-- A **branch complex**: a contravariant functor from finite sets and injections `Fin m ↪ Fin n`
to types. -/
structure BranchComplex.{u} where
  /-- The type of `n`-tuples of branches. -/
  cell : ℕ → Type u
  /-- Restriction along an injection `Fin m ↪ Fin n`. -/
  map : ∀ {m n : ℕ}, (Fin m ↪ Fin n) → cell n → cell m
  /-- Functoriality on identity embeddings. -/
  map_id : ∀ {n : ℕ} (c : cell n), map (Function.Embedding.refl (Fin n)) c = c
  /-- Functoriality on composition of embeddings. -/
  map_comp : ∀ {k m n : ℕ} (f : Fin k ↪ Fin m) (g : Fin m ↪ Fin n) (c : cell n),
    map (f.trans g) c = map f (map g c)

attribute [simp] BranchComplex.map_id BranchComplex.map_comp

namespace BranchComplex

variable {B : BranchComplex.{u}}

/-- Restricting along an equivalence and its inverse recovers the original cell. -/
@[simp]
theorem map_equiv_symm_map_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (c : B.cell n) :
    B.map e.symm.toEmbedding (B.map e.toEmbedding c) = c := by
  rw [← B.map_comp]
  have h : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl (Fin n) := by
    ext i; simp
  rw [h, B.map_id]

/-- Restricting along an inverse equivalence and the equivalence recovers the original cell. -/
@[simp]
theorem map_equiv_map_equiv_symm {m n : ℕ} (e : Fin m ≃ Fin n) (c : B.cell m) :
    B.map e.toEmbedding (B.map e.symm.toEmbedding c) = c :=
  map_equiv_symm_map_equiv e.symm c

/-- The stabilizer subgroup in `Equiv.Perm (Fin n)` of an `n`-cell `c`. -/
def stabilizer (B : BranchComplex.{u}) {n : ℕ} (c : B.cell n) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | B.map σ.toEmbedding c = c}
  one_mem' := B.map_id c
  mul_mem' {σ τ} hσ hτ := by
    have hmul : (σ * τ).toEmbedding = τ.toEmbedding.trans σ.toEmbedding := by ext i; rfl
    rw [Set.mem_ofPred_eq, hmul, B.map_comp, hσ, hτ]
  inv_mem' {σ} hσ := by
    rw [Set.mem_ofPred_eq]
    conv_lhs => rw [← hσ]
    exact map_equiv_symm_map_equiv σ c

@[simp]
theorem mem_stabilizer_iff {n : ℕ} (c : B.cell n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ B.stabilizer c ↔ B.map σ.toEmbedding c = c :=
  Iff.rfl

/-- A morphism of branch complexes is a natural transformation of contravariant functors. -/
@[ext]
structure Hom (B₁ : BranchComplex.{u}) (B₂ : BranchComplex.{v}) where
  /-- The component map on `n`-cells. -/
  toFun : ∀ {n : ℕ}, B₁.cell n → B₂.cell n
  /-- Naturality with respect to injections `Fin m ↪ Fin n`. -/
  map_toFun : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (c : B₁.cell n),
    toFun (B₁.map f c) = B₂.map f (toFun c)

attribute [simp] Hom.map_toFun

namespace Hom

/-- The identity morphism of a branch complex. -/
def id (B : BranchComplex.{u}) : Hom B B where toFun c := c; map_toFun _ _ := rfl

/-- Composition of morphisms of branch complexes. -/
def comp {B₁ : BranchComplex.{u}} {B₂ : BranchComplex.{v}} {B₃ : BranchComplex.{w}}
    (ψ : Hom B₂ B₃) (φ : Hom B₁ B₂) : Hom B₁ B₃ where
  toFun c := ψ.toFun (φ.toFun c)
  map_toFun f c := by rw [φ.map_toFun, ψ.map_toFun]

@[simp] theorem id_toFun {n : ℕ} (c : B.cell n) : (Hom.id B).toFun c = c := by rfl
@[simp] theorem comp_toFun {B₁ : BranchComplex.{u}} {B₂ : BranchComplex.{v}}
    {B₃ : BranchComplex.{w}} (ψ : Hom B₂ B₃) (φ : Hom B₁ B₂) {n : ℕ} (c : B₁.cell n) :
    (ψ.comp φ).toFun c = ψ.toFun (φ.toFun c) := by rfl
@[simp] theorem id_comp {B₁ : BranchComplex.{u}} {B₂ : BranchComplex.{v}} (φ : Hom B₁ B₂) :
    (Hom.id B₂).comp φ = φ := by ext; rfl
@[simp] theorem comp_id {B₁ : BranchComplex.{u}} {B₂ : BranchComplex.{v}} (φ : Hom B₁ B₂) :
    φ.comp (Hom.id B₁) = φ := by ext; rfl
@[simp] theorem comp_assoc {B₁ : BranchComplex.{u}} {B₂ : BranchComplex.{v}}
    {B₃ : BranchComplex.{w}} {B₄ : BranchComplex.{u'}}
    (χ : Hom B₃ B₄) (ψ : Hom B₂ B₃) (φ : Hom B₁ B₂) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext; rfl

end Hom

private theorem iSup_natCast_eq_bot_iff (p : ℕ → Prop) :
    (⨆ (n : ℕ) (_ : p n), (n : WithBot ℕ∞)) = ⊥ ↔ ∀ n, ¬ p n := by
  refine ⟨fun h n hn ↦ ?_, fun h ↦ le_bot_iff.mp (iSup₂_le fun n hn ↦ absurd hn (h n))⟩
  have hle := le_iSup₂ (f := fun (k : ℕ) (_ : p k) ↦ (k : WithBot ℕ∞)) n hn
  rw [h] at hle
  exact WithBot.natCast_ne_bot n (le_bot_iff.mp hle)

/-- The dimension of `Σ(B)`: supremum of `n` over nonempty `B.cell n`, or `⊥`. -/
noncomputable def coneDim (B : BranchComplex.{u}) : WithBot ℕ∞ :=
  ⨆ (n : ℕ) (_ : Nonempty (B.cell n)), (n : WithBot ℕ∞)

/-- The dimension of `𝒟(B)`: supremum of `n` over nonempty `B.cell (n + 1)`, or `⊥`. -/
noncomputable def dualDim (B : BranchComplex.{u}) : WithBot ℕ∞ :=
  ⨆ (n : ℕ) (_ : Nonempty (B.cell (n + 1))), (n : WithBot ℕ∞)

theorem le_coneDim {n : ℕ} (h : Nonempty (B.cell n)) : (n : WithBot ℕ∞) ≤ B.coneDim :=
  le_iSup₂ (f := fun (n : ℕ) (_ : Nonempty (B.cell n)) ↦ (n : WithBot ℕ∞)) n h
theorem coneDim_le_iff {d : WithBot ℕ∞} :
    B.coneDim ≤ d ↔ ∀ n, Nonempty (B.cell n) → (n : WithBot ℕ∞) ≤ d := by
  simp only [coneDim, iSup_le_iff]
theorem coneDim_eq_bot_iff : B.coneDim = ⊥ ↔ ∀ n, IsEmpty (B.cell n) := by
  simpa only [coneDim, not_nonempty_iff] using
    iSup_natCast_eq_bot_iff (fun n ↦ Nonempty (B.cell n))
theorem le_dualDim {n : ℕ} (h : Nonempty (B.cell (n + 1))) : (n : WithBot ℕ∞) ≤ B.dualDim :=
  le_iSup₂ (f := fun (n : ℕ) (_ : Nonempty (B.cell (n + 1))) ↦ (n : WithBot ℕ∞)) n h
theorem dualDim_le_iff {d : WithBot ℕ∞} :
    B.dualDim ≤ d ↔ ∀ n, Nonempty (B.cell (n + 1)) → (n : WithBot ℕ∞) ≤ d := by
  simp only [dualDim, iSup_le_iff]
theorem dualDim_eq_bot_iff : B.dualDim = ⊥ ↔ ∀ n, IsEmpty (B.cell (n + 1)) := by
  simpa only [dualDim, not_nonempty_iff] using
    iSup_natCast_eq_bot_iff (fun n ↦ Nonempty (B.cell (n + 1)))

/-- When `B` has a cell of positive rank, `dim 𝒟(B) + 1 = dim Σ(B)`. -/
theorem dualDim_add_one_eq_coneDim (h : ∃ n, Nonempty (B.cell (n + 1))) :
    B.dualDim + 1 = B.coneDim := by
  refine le_antisymm ?_ ?_
  · obtain ⟨n₀, hn₀⟩ := h
    cases hc : B.coneDim with
    | bot => exact absurd (coneDim_eq_bot_iff.mp hc (n₀ + 1)) (not_isEmpty_iff.mpr hn₀)
    | coe d =>
      induction d using ENat.recTopCoe with
      | top => simp
      | coe m =>
        cases m with
        | zero =>
          have hle := le_coneDim hn₀; rw [hc] at hle
          exact absurd (WithBot.coe_le_coe.mp hle) (by simp)
        | succ m' =>
          have hd : B.dualDim ≤ (m' : WithBot ℕ∞) := dualDim_le_iff.mpr fun k hk ↦ by
            have hle := le_coneDim hk; rw [hc] at hle
            exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.succ_le_succ_iff.mp
              (Nat.cast_le.mp (WithBot.coe_le_coe.mp hle))))
          have : B.dualDim + 1 ≤ (m' : WithBot ℕ∞) + 1 := by gcongr
          simpa using this
  · refine coneDim_le_iff.mpr fun m hm ↦ ?_
    cases m with
    | zero =>
      obtain ⟨n₀, hn₀⟩ := h
      exact le_trans (WithBot.coe_le_coe.mpr (by simp : (0 : ℕ∞) ≤ n₀ + 1))
        (by simpa using add_le_add (le_dualDim hn₀) (le_rfl : (1 : WithBot ℕ∞) ≤ 1))
    | succ k =>
      simpa using add_le_add (le_dualDim hm) (le_rfl : (1 : WithBot ℕ∞) ≤ 1)

section WeightedQuot

variable (B : BranchComplex.{u}) (M : Type v) [Zero M]

private inductive WeightedRel :
    (Σ (n : ℕ) (_ : B.cell n), (Fin n → M)) → (Σ (n : ℕ) (_ : B.cell n), (Fin n → M)) → Prop
  | mk {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) (w : Fin m → M) :
      WeightedRel ⟨m, B.map f c, w⟩ ⟨n, c, Function.extend f w 0⟩

/-- The weighted coend `∫^n B.cell n × (Fin n → M)` modulo extending weights by `0` along
injections `Fin m ↪ Fin n`. -/
def WeightedQuot : Type (max u v) := Quot (WeightedRel B M)

namespace WeightedQuot

/-- The canonical map from `B.cell n × (Fin n → M)` into `WeightedQuot B M`. -/
def ι (n : ℕ) (c : B.cell n) (w : Fin n → M) : WeightedQuot B M := Quot.mk _ ⟨n, c, w⟩

@[simp] theorem ι_map {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) (w : Fin m → M) :
    ι B M m (B.map f c) w = ι B M n c (Function.extend f w 0) :=
  Quot.sound (WeightedRel.mk f c w)

theorem ι_jointly_surjective (p : WeightedQuot B M) : ∃ n c w, ι B M n c w = p := by
  induction p using Quot.ind with
  | mk x => exact ⟨x.1, x.2.1, x.2.2, rfl⟩

/-- Universal property of `WeightedQuot B M` on sets. -/
def lift {Z : Sort*} (g : ∀ n, B.cell n → (Fin n → M) → Z)
    (hg : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (c : B.cell n) (w : Fin m → M),
      g m (B.map f c) w = g n c (Function.extend f w 0)) : WeightedQuot B M → Z :=
  Quot.lift (fun x ↦ g x.1 x.2.1 x.2.2) (by rintro _ _ ⟨f, c, w⟩; exact hg f c w)

@[simp] theorem lift_ι {Z : Sort*} (g : ∀ n, B.cell n → (Fin n → M) → Z)
    (hg : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (c : B.cell n) (w : Fin m → M),
      g m (B.map f c) w = g n c (Function.extend f w 0)) (n : ℕ) (c : B.cell n) (w : Fin n → M) :
    lift B M g hg (ι B M n c w) = g n c w := by rfl

private def supportSetoid :
    Setoid (Σ (n : ℕ) (_ : B.cell n), {w : Fin n → M // ∀ i, w i ≠ 0}) where
  r x y := ∃ e : Fin x.1 ≃ Fin y.1,
    B.map e.toEmbedding y.2.1 = x.2.1 ∧ y.2.2.val ∘ e = x.2.2.val
  iseqv :=
    ⟨fun x ↦ ⟨Equiv.refl _, B.map_id _, rfl⟩,
     by
      rintro x y ⟨e, hc, hw⟩
      refine ⟨e.symm, hc ▸ map_equiv_symm_map_equiv e y.2.1, ?_⟩
      ext j; simpa using (congrFun hw (e.symm j)).symm,
     by
      rintro x y z ⟨e₁, hc₁, hw₁⟩ ⟨e₂, hc₂, hw₂⟩
      refine ⟨e₁.trans e₂, ?_, ?_⟩
      · have ht : (e₁.trans e₂).toEmbedding = e₁.toEmbedding.trans e₂.toEmbedding := by ext i; rfl
        rw [ht, B.map_comp, hc₂, hc₁]
      · ext i; simp [← hw₁, ← hw₂]⟩

private noncomputable def supportFinset {n : ℕ} (w : Fin n → M) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i ↦ w i ≠ 0)

private theorem mem_supportFinset {n : ℕ} (w : Fin n → M) (i : Fin n) :
    i ∈ supportFinset M w ↔ w i ≠ 0 := by
  classical
  simp [supportFinset]

private noncomputable def supportEmb {n : ℕ} (w : Fin n → M) :
    Fin (supportFinset M w).card ↪ Fin n :=
  ((supportFinset M w).orderEmbOfFin rfl).toEmbedding

private noncomputable def supportEquiv {n : ℕ} (w : Fin n → M) :
    Fin (supportFinset M w).card ≃ supportFinset M w :=
  (Equiv.ofInjective (supportEmb M w) (supportEmb M w).injective).trans
    (Set.equivOfEq ((supportFinset M w).range_orderEmbOfFin rfl))

private theorem supportEmb_apply_supportEquiv_symm {n : ℕ} (w : Fin n → M)
    (x : supportFinset M w) :
    supportEmb M w ((supportEquiv M w).symm x) = x.val :=
  Equiv.apply_ofInjective_symm (supportEmb M w).injective _

private noncomputable def supportReduce (x : Σ (n : ℕ) (_ : B.cell n), (Fin n → M)) :
    Quot (supportSetoid B M) :=
  Quot.mk _ ⟨(supportFinset M x.2.2).card, B.map (supportEmb M x.2.2) x.2.1,
    ⟨x.2.2 ∘ supportEmb M x.2.2, fun i ↦
      (mem_supportFinset M x.2.2 _).mp ((supportFinset M x.2.2).orderEmbOfFin_mem rfl i)⟩⟩

private theorem supportReduce_rel {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) (w : Fin m → M) :
    supportReduce B M ⟨m, B.map f c, w⟩ = supportReduce B M ⟨n, c, Function.extend f w 0⟩ := by
  classical
  have hS₂ : supportFinset M (Function.extend f w 0) = (supportFinset M w).image f := by
    ext j; simp only [mem_supportFinset, Finset.mem_image]
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj; rw [f.injective.extend_apply]
      exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨i', hi', h⟩ ↦ f.injective h ▸ hi'⟩
    · rw [Function.extend_apply' _ _ _ hj]
      exact ⟨fun h ↦ absurd rfl h, fun ⟨i, _, hi⟩ ↦ absurd hi (fun h ↦ hj ⟨i, h⟩)⟩
  have hmem : ∀ y ∈ supportFinset M (Function.extend f w 0), ∃ x ∈ supportFinset M w, f x = y :=
    fun y hy ↦ by rwa [hS₂, Finset.mem_image] at hy
  let φ : supportFinset M w ≃ supportFinset M (Function.extend f w 0) :=
    { toFun x := ⟨f x.val, hS₂ ▸ Finset.mem_image_of_mem f x.property⟩
      invFun y := ⟨(hmem y.val y.property).choose, (hmem y.val y.property).choose_spec.1⟩
      left_inv x := Subtype.ext <| f.injective
        (hmem (f x.val) (hS₂ ▸ Finset.mem_image_of_mem f x.property)).choose_spec.2
      right_inv y := Subtype.ext (hmem y.val y.property).choose_spec.2 }
  let σ : Fin (supportFinset M w).card ≃ Fin (supportFinset M (Function.extend f w 0)).card :=
    ((supportEquiv M w).trans φ).trans (supportEquiv M (Function.extend f w 0)).symm
  have hσ : σ.toEmbedding.trans (supportEmb M (Function.extend f w 0)) =
      (supportEmb M w).trans f := by
    refine DFunLike.ext _ _ fun k ↦ ?_
    have hval : (supportEquiv M w k).val = supportEmb M w k := rfl
    exact (supportEmb_apply_supportEquiv_symm M _ (φ (supportEquiv M w k))).trans
      (by simp [φ, hval])
  refine Quot.sound ⟨σ, by dsimp only [supportReduce]; rw [← B.map_comp, hσ, B.map_comp], ?_⟩
  ext k
  have hk : supportEmb M (Function.extend f w 0) (σ k) = f (supportEmb M w k) :=
    congrFun (congrArg DFunLike.coe hσ) k
  simp [Function.comp_apply, hk, f.injective.extend_apply]

private noncomputable def toSupportQuot : WeightedQuot B M → Quot (supportSetoid B M) :=
  Quot.lift (supportReduce B M) (by rintro _ _ ⟨f, c, w⟩; exact supportReduce_rel B M f c w)

/-- Every point of `WeightedQuot B M` has a representative whose weights are all nonzero. -/
theorem exists_ne_zero_rep (p : WeightedQuot B M) :
    ∃ n c w, (∀ i, w i ≠ 0) ∧ ι B M n c w = p := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B M p
  let S := supportFinset M w; let e := supportEmb M w
  refine ⟨S.card, B.map e c, w ∘ e,
    fun i ↦ (mem_supportFinset M w _).mp (S.orderEmbOfFin_mem rfl i), ?_⟩
  rw [ι_map]; congr 1; ext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj; simp [e.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hj]
    by_contra hwj
    have hjS : j ∈ S := (mem_supportFinset M w j).mpr fun h ↦ hwj h.symm
    exact hj ⟨(supportEquiv M w).symm ⟨j, hjS⟩, supportEmb_apply_supportEquiv_symm M w ⟨j, hjS⟩⟩

private theorem toSupportQuot_ι_of_ne_zero {n : ℕ} (c : B.cell n) {w : Fin n → M}
    (hw : ∀ i, w i ≠ 0) : toSupportQuot B M (ι B M n c w) = Quot.mk _ ⟨n, c, ⟨w, hw⟩⟩ := by
  have hS : supportFinset M w = Finset.univ := by ext i; simp [mem_supportFinset, hw i]
  let φ : Fin (supportFinset M w).card ≃ Fin n := Equiv.ofBijective (supportEmb M w)
    ((Fintype.bijective_iff_injective_and_card (supportEmb M w)).mpr
      ⟨(supportEmb M w).injective, by simp [hS]⟩)
  have hφ : φ.toEmbedding = supportEmb M w := rfl
  exact Quot.sound ⟨φ, by rw [hφ], rfl⟩

/-- **Normal form theorem for `WeightedQuot`.** Two strictly nonzero representatives define the
same point iff they are related by a coordinate bijection intertwining cells and weights. -/
theorem ι_eq_iff_of_ne_zero {n₁ n₂ : ℕ} {c₁ : B.cell n₁} {c₂ : B.cell n₂}
    {w₁ : Fin n₁ → M} {w₂ : Fin n₂ → M} (hw₁ : ∀ i, w₁ i ≠ 0) (hw₂ : ∀ j, w₂ j ≠ 0) :
    ι B M n₁ c₁ w₁ = ι B M n₂ c₂ w₂ ↔
      ∃ e : Fin n₁ ≃ Fin n₂, B.map e.toEmbedding c₂ = c₁ ∧ w₂ ∘ e = w₁ := by
  constructor
  · intro h
    have hq := congrArg (toSupportQuot B M) h
    rw [toSupportQuot_ι_of_ne_zero B M c₁ hw₁, toSupportQuot_ι_of_ne_zero B M c₂ hw₂] at hq
    exact Quotient.exact (s := supportSetoid B M) hq
  · rintro ⟨e, rfl, rfl⟩; rw [ι_map]; congr 1; ext j; simp

/-- Two strictly nonzero representatives of the same dimension define the same point iff they lie in
the same `Equiv.Perm (Fin n)`-orbit. -/
theorem ι_eq_iff_of_ne_zero_same {n : ℕ} {c₁ c₂ : B.cell n} {w₁ w₂ : Fin n → M}
    (hw₁ : ∀ i, w₁ i ≠ 0) (hw₂ : ∀ i, w₂ i ≠ 0) :
    ι B M n c₁ w₁ = ι B M n c₂ w₂ ↔
      ∃ σ : Equiv.Perm (Fin n), B.map σ.toEmbedding c₂ = c₁ ∧ w₂ ∘ σ = w₁ :=
  ι_eq_iff_of_ne_zero B M hw₁ hw₂

/-- Pushforward of `WeightedQuot` along a morphism of branch complexes. -/
def map {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} {M : Type v} [Zero M]
    (φ : Hom B₁ B₂) : WeightedQuot B₁ M → WeightedQuot B₂ M :=
  lift B₁ M (fun n c w ↦ ι B₂ M n (φ.toFun c) w) (fun _ _ f c w ↦ by simp)

@[simp] theorem map_ι {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} {M : Type v} [Zero M]
    (φ : Hom B₁ B₂) (n : ℕ) (c : B₁.cell n) (w : Fin n → M) :
    map φ (ι B₁ M n c w) = ι B₂ M n (φ.toFun c) w := by rfl
@[simp] theorem map_id (B : BranchComplex.{u₁}) (M : Type v) [Zero M] :
    map (M := M) (Hom.id B) = id := by
  ext p; obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B M p; rfl
@[simp] theorem map_comp {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}}
    {B₃ : BranchComplex.{u₃}} {M : Type v} [Zero M] (ψ : Hom B₂ B₃) (φ : Hom B₁ B₂)
    (p : WeightedQuot B₁ M) : map (ψ.comp φ) p = map ψ (map φ p) := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B₁ M p; rfl

/-- Change of coefficient type along a zero-preserving map `ψ : M₁ → M₂`. -/
def mapCoeff (B : BranchComplex.{u}) {M₁ : Type v} {M₂ : Type w} [Zero M₁] [Zero M₂]
    (ψ : M₁ → M₂) (h0 : ψ 0 = 0) : WeightedQuot B M₁ → WeightedQuot B M₂ :=
  lift B M₁ (fun n c w ↦ ι B M₂ n c (ψ ∘ w)) fun m n f c w ↦ by
    rw [ι_map]; congr 1; ext j
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj; simp [f.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hj, h0]

@[simp] theorem mapCoeff_ι (B : BranchComplex.{u}) {M₁ : Type v} {M₂ : Type w} [Zero M₁] [Zero M₂]
    (ψ : M₁ → M₂) (h0 : ψ 0 = 0) (n : ℕ) (c : B.cell n) (w : Fin n → M₁) :
    mapCoeff B ψ h0 (ι B M₁ n c w) = ι B M₂ n c (ψ ∘ w) := by rfl

/-- An injective zero-preserving map on coefficients induces an injective map on `WeightedQuot`. -/
theorem mapCoeff_injective (B : BranchComplex.{u}) {M₁ : Type v} {M₂ : Type w} [Zero M₁] [Zero M₂]
    {ψ : M₁ → M₂} (hψ : Function.Injective ψ) (h0 : ψ 0 = 0) :
    Function.Injective (mapCoeff B ψ h0) := by
  intro p₁ p₂ hp
  obtain ⟨n₁, c₁, w₁, hw₁, rfl⟩ := exists_ne_zero_rep B M₁ p₁
  obtain ⟨n₂, c₂, w₂, hw₂, rfl⟩ := exists_ne_zero_rep B M₁ p₂
  obtain ⟨e, hc, hw⟩ := (ι_eq_iff_of_ne_zero B M₂
    (fun i h ↦ hw₁ i (hψ (h.trans h0.symm))) (fun j h ↦ hw₂ j (hψ (h.trans h0.symm)))).mp hp
  exact (ι_eq_iff_of_ne_zero B M₁ hw₁ hw₂).mpr ⟨e, hc, funext fun i ↦ hψ (congrFun hw i)⟩

theorem map_mapCoeff {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} (φ : Hom B₁ B₂)
    {M₁ : Type v} {M₂ : Type w} [Zero M₁] [Zero M₂] (ψ : M₁ → M₂) (h0 : ψ 0 = 0)
    (p : WeightedQuot B₁ M₁) : map φ (mapCoeff B₁ ψ h0 p) = mapCoeff B₂ ψ h0 (map φ p) := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B₁ M₁ p; rfl

instance [TopologicalSpace M] : TopologicalSpace (WeightedQuot B M) :=
  coinduced (fun x : Σ (n : ℕ) (_ : B.cell n), (Fin n → M) ↦ ι B M x.1 x.2.1 x.2.2) inferInstance
theorem isQuotientMap_sigma [TopologicalSpace M] :
    IsQuotientMap (fun x : Σ (n : ℕ) (_ : B.cell n), (Fin n → M) ↦ ι B M x.1 x.2.1 x.2.2) :=
  { isCoinducing := ⟨rfl⟩, surjective := Quot.exists_rep }
theorem isOpen_iff [TopologicalSpace M] {s : Set (WeightedQuot B M)} :
    IsOpen s ↔ ∀ n (c : B.cell n), IsOpen (ι B M n c ⁻¹' s) := by
  rw [← (isQuotientMap_sigma B M).isOpen_preimage, isOpen_sigma_iff]
  exact ⟨fun h n c ↦ (isOpen_sigma_iff.mp (h n)) c, fun h n ↦ isOpen_sigma_iff.mpr fun c ↦ h n c⟩
theorem continuous_iff [TopologicalSpace M] {Z : Type*} [TopologicalSpace Z]
    {g : WeightedQuot B M → Z} :
    Continuous g ↔ ∀ n (c : B.cell n), Continuous (g ∘ ι B M n c) := by
  rw [(isQuotientMap_sigma B M).continuous_iff, continuous_sigma_iff]
  exact ⟨fun h n c ↦ (continuous_sigma_iff.mp (h n)) c,
    fun h n ↦ continuous_sigma_iff.mpr fun c ↦ h n c⟩
@[continuity, fun_prop] theorem continuous_ι [TopologicalSpace M] (n : ℕ) (c : B.cell n) :
    Continuous (ι B M n c) := (continuous_iff B M).mp continuous_id n c

/-- Universal property of `WeightedQuot B M` for continuous maps. -/
def desc [TopologicalSpace M] {Z : Type*} [TopologicalSpace Z]
    (g : ∀ n (_ : B.cell n), C(Fin n → M, Z))
    (hg : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (c : B.cell n) (w : Fin m → M),
      g m (B.map f c) w = g n c (Function.extend f w 0)) : C(WeightedQuot B M, Z) where
  toFun := lift B M (fun n c w ↦ g n c w) hg
  continuous_toFun := (continuous_iff B M).mpr fun n c ↦ (g n c).continuous

@[simp] theorem desc_ι [TopologicalSpace M] {Z : Type*} [TopologicalSpace Z]
    (g : ∀ n (_ : B.cell n), C(Fin n → M, Z))
    (hg : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (c : B.cell n) (w : Fin m → M),
      g m (B.map f c) w = g n c (Function.extend f w 0)) (n : ℕ) (c : B.cell n) (w : Fin n → M) :
    desc B M g hg (ι B M n c w) = g n c w := by rfl

@[continuity, fun_prop] theorem continuous_map [TopologicalSpace M]
    {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} (φ : Hom B₁ B₂) :
    Continuous (map (M := M) φ) :=
  (continuous_iff B₁ M).mpr fun n c ↦ continuous_ι B₂ M n (φ.toFun c)

@[continuity, fun_prop] theorem continuous_mapCoeff {M₁ : Type v} {M₂ : Type w}
    [Zero M₁] [Zero M₂] [TopologicalSpace M₁] [TopologicalSpace M₂]
    {ψ : M₁ → M₂} (hψ : Continuous ψ) (h0 : ψ 0 = 0) : Continuous (mapCoeff B ψ h0) :=
  (continuous_iff B M₁).mpr fun n c ↦
    (continuous_ι B M₂ n c).comp (continuous_pi fun i ↦ hψ.comp (continuous_apply i))

end WeightedQuot

end WeightedQuot

/-- The **cone complex** `Σ(B)` of a branch complex `B`: the coend `∫^n B.cell n × NNReal^n`. -/
abbrev ConeComplex (B : BranchComplex.{u}) : Type u := WeightedQuot B NNReal

/-- The **integral points** `Σ(B)(ℤ)` of the cone complex of `B`: `∫^n B.cell n × ℕ^n`. -/
abbrev IntegralPoints (B : BranchComplex.{u}) : Type u := WeightedQuot B ℕ

private theorem sum_extend_eq {M : Type*} [AddCommMonoid M] {m n : ℕ}
    (f : Fin m ↪ Fin n) (w : Fin m → M) : ∑ j, Function.extend f w 0 j = ∑ i, w i := by
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image f.injective.injOn]
    exact Finset.sum_congr rfl fun i _ ↦ (f.injective.extend_apply w 0 i).symm
  · exact fun j _ hj ↦ Function.extend_apply' w (0 : Fin n → M) j (by simpa using hj)

namespace ConeComplex

variable (B : BranchComplex.{u})

/-- The vertex of `Σ(B)` attached to a `0`-cell `c : B.cell 0`. -/
def vertex (c : B.cell 0) : ConeComplex B := WeightedQuot.ι B NNReal 0 c Fin.elim0

/-- Every point of `Σ(B)` has a representative with strictly positive weights. -/
theorem exists_pos_rep (p : ConeComplex B) :
    ∃ n c w, (∀ i, 0 < w i) ∧ WeightedQuot.ι B NNReal n c w = p := by
  simpa only [pos_iff_ne_zero] using WeightedQuot.exists_ne_zero_rep B NNReal p

/-- Normal form for `ConeComplex B`: strictly positive representatives agree iff related by a
coordinate bijection. -/
theorem ι_eq_iff_of_pos {n₁ n₂ : ℕ} {c₁ : B.cell n₁} {c₂ : B.cell n₂}
    {w₁ : Fin n₁ → NNReal} {w₂ : Fin n₂ → NNReal} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ j, 0 < w₂ j) :
    WeightedQuot.ι B NNReal n₁ c₁ w₁ = WeightedQuot.ι B NNReal n₂ c₂ w₂ ↔
      ∃ e : Fin n₁ ≃ Fin n₂, B.map e.toEmbedding c₂ = c₁ ∧ w₂ ∘ e = w₁ :=
  WeightedQuot.ι_eq_iff_of_ne_zero B NNReal (fun i ↦ (hw₁ i).ne') (fun j ↦ (hw₂ j).ne')

instance : SMul NNReal (ConeComplex B) where
  smul r p := WeightedQuot.mapCoeff B (r * ·) (mul_zero r) p
@[simp] theorem smul_ι (r : NNReal) (n : ℕ) (c : B.cell n) (w : Fin n → NNReal) :
    r • WeightedQuot.ι B NNReal n c w = WeightedQuot.ι B NNReal n c (fun i ↦ r * w i) := by rfl
instance : MulAction NNReal (ConeComplex B) where
  one_smul p := by obtain ⟨n, c, w, rfl⟩ := WeightedQuot.ι_jointly_surjective B NNReal p; simp
  mul_smul r s p := by
    obtain ⟨n, c, w, rfl⟩ := WeightedQuot.ι_jointly_surjective B NNReal p; simp [mul_assoc]
@[simp] theorem map_smul {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} (φ : Hom B₁ B₂)
    (r : NNReal) (p : ConeComplex B₁) : WeightedQuot.map φ (r • p) = r • WeightedQuot.map φ p := by
  obtain ⟨n, c, w, rfl⟩ := WeightedQuot.ι_jointly_surjective B₁ NNReal p; rfl

instance : ContinuousSMul NNReal (ConeComplex B) where
  continuous_smul := by
    refine (WeightedQuot.isQuotientMap_sigma B NNReal).continuous_lift_prod_right ?_
    let e₁ : (Σ (n : ℕ) (_ : B.cell n), (Fin n → NNReal)) × NNReal ≃ₜ
        Σ (n : ℕ), (Σ (_ : B.cell n), (Fin n → NNReal)) × NNReal := Homeomorph.sigmaProdDistrib
    let F : (Σ (n : ℕ) (_ : B.cell n), (Fin n → NNReal)) × NNReal → ConeComplex B :=
      fun q ↦ WeightedQuot.ι B NNReal q.1.1 q.1.2.1 (fun i ↦ q.2 * q.1.2.2 i)
    have hF : Continuous (F ∘ e₁.symm) := by
      rw [continuous_sigma_iff]; intro n
      let e₂ : (Σ (_ : B.cell n), (Fin n → NNReal)) × NNReal ≃ₜ
          Σ (_ : B.cell n), (Fin n → NNReal) × NNReal := Homeomorph.sigmaProdDistrib
      have hFn : Continuous ((fun x : (Σ _ : B.cell n, (Fin n → NNReal)) × NNReal ↦
          WeightedQuot.ι B NNReal n x.1.1 (fun i ↦ x.2 * x.1.2 i)) ∘ e₂.symm) := by
        rw [continuous_sigma_iff]; intro c
        exact (WeightedQuot.continuous_ι B NNReal n c).comp
          (continuous_pi fun i ↦ continuous_snd.mul ((continuous_apply i).comp continuous_fst))
      exact hFn.comp e₂.continuous
    exact (hF.comp e₁.continuous).comp continuous_swap

/-- Sum of weights `∑ i, w i`, well-defined and continuous on `Σ(B)`. -/
def totalWeight : C(ConeComplex B, NNReal) :=
  WeightedQuot.desc B NNReal (fun n _ ↦ ⟨fun w : Fin n → NNReal ↦ ∑ i : Fin n, w i, by fun_prop⟩)
    fun _ _ f _ w ↦ (sum_extend_eq f w).symm

@[simp] theorem totalWeight_ι (n : ℕ) (c : B.cell n) (w : Fin n → NNReal) :
    totalWeight B (WeightedQuot.ι B NNReal n c w) = ∑ i, w i := by rfl
@[simp] theorem totalWeight_vertex (c : B.cell 0) : totalWeight B (vertex B c) = 0 := by
  simp [vertex]
@[simp] theorem totalWeight_smul (r : NNReal) (p : ConeComplex B) :
    totalWeight B (r • p) = r * totalWeight B p := by
  obtain ⟨n, c, w, rfl⟩ := WeightedQuot.ι_jointly_surjective B NNReal p; simp [Finset.mul_sum]
@[simp] theorem totalWeight_map {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} (φ : Hom B₁ B₂)
    (p : ConeComplex B₁) : totalWeight B₂ (WeightedQuot.map φ p) = totalWeight B₁ p := by
  obtain ⟨n, c, w, rfl⟩ := WeightedQuot.ι_jointly_surjective B₁ NNReal p; simp

/-- A point of `Σ(B)` has total weight `0` iff it is a vertex `ConeComplex.vertex B c`. -/
theorem totalWeight_eq_zero_iff (p : ConeComplex B) :
    totalWeight B p = 0 ↔ p ∈ Set.range (vertex B) := by
  refine ⟨fun hp ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ totalWeight_vertex B c⟩
  obtain ⟨n, c, w, hw, rfl⟩ := exists_pos_rep B p
  rw [totalWeight_ι, Finset.sum_eq_zero_iff] at hp
  cases n with
  | zero => exact ⟨c, congrArg (WeightedQuot.ι B NNReal 0 c) (Subsingleton.elim _ _)⟩
  | succ k => exact absurd (hp 0 (Finset.mem_univ 0)) (hw 0).ne'

theorem totalWeight_eq_zero_iff_eq_vertex [Unique (B.cell 0)] (p : ConeComplex B) :
    totalWeight B p = 0 ↔ p = vertex B default := by
  rw [totalWeight_eq_zero_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ congrArg (vertex B) (Subsingleton.elim c default),
    fun h ↦ ⟨default, h.symm⟩⟩

end ConeComplex

namespace IntegralPoints

variable (B : BranchComplex.{u})

theorem exists_pos_rep (p : IntegralPoints B) :
    ∃ n c w, (∀ i, 0 < w i) ∧ WeightedQuot.ι B ℕ n c w = p := by
  simpa only [Nat.pos_iff_ne_zero] using WeightedQuot.exists_ne_zero_rep B ℕ p

theorem ι_eq_iff_of_pos {n₁ n₂ : ℕ} {c₁ : B.cell n₁} {c₂ : B.cell n₂}
    {w₁ : Fin n₁ → ℕ} {w₂ : Fin n₂ → ℕ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ j, 0 < w₂ j) :
    WeightedQuot.ι B ℕ n₁ c₁ w₁ = WeightedQuot.ι B ℕ n₂ c₂ w₂ ↔
      ∃ e : Fin n₁ ≃ Fin n₂, B.map e.toEmbedding c₂ = c₁ ∧ w₂ ∘ e = w₁ :=
  WeightedQuot.ι_eq_iff_of_ne_zero B ℕ (fun i ↦ (hw₁ i).ne') (fun j ↦ (hw₂ j).ne')

/-- Natural inclusion of integral points `Σ(B)(ℤ)` into `Σ(B)`. -/
def toConeComplex : IntegralPoints B → ConeComplex B :=
  WeightedQuot.mapCoeff B Nat.cast Nat.cast_zero
@[simp] theorem toConeComplex_ι (n : ℕ) (c : B.cell n) (w : Fin n → ℕ) :
    toConeComplex B (WeightedQuot.ι B ℕ n c w) =
      WeightedQuot.ι B NNReal n c (fun i ↦ (w i : NNReal)) := by rfl
theorem toConeComplex_injective : Function.Injective (toConeComplex B) :=
  WeightedQuot.mapCoeff_injective B Nat.cast_injective Nat.cast_zero
instance : SMul ℕ (IntegralPoints B) where
  smul k p := WeightedQuot.mapCoeff B (k * ·) (mul_zero k) p
@[simp] theorem smul_ι (k : ℕ) (n : ℕ) (c : B.cell n) (w : Fin n → ℕ) :
    k • WeightedQuot.ι B ℕ n c w = WeightedQuot.ι B ℕ n c (fun i ↦ k * w i) := by rfl
instance : MulAction ℕ (IntegralPoints B) where
  one_smul p := by obtain ⟨n, c, w, rfl⟩ := WeightedQuot.ι_jointly_surjective B ℕ p; simp
  mul_smul k l p := by
    obtain ⟨n, c, w, rfl⟩ := WeightedQuot.ι_jointly_surjective B ℕ p; simp [mul_assoc]
@[simp] theorem toConeComplex_smul (k : ℕ) (p : IntegralPoints B) :
    toConeComplex B (k • p) = (k : NNReal) • toConeComplex B p := by
  obtain ⟨n, c, w, rfl⟩ := WeightedQuot.ι_jointly_surjective B ℕ p; simp

end IntegralPoints

variable (B : BranchComplex.{u})

private inductive DualComplexRel :
    (Σ (n : ℕ) (_ : B.cell n), StdSimplex ℝ (Fin n)) →
      (Σ (n : ℕ) (_ : B.cell n), StdSimplex ℝ (Fin n)) → Prop
  | mk {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) (w : StdSimplex ℝ (Fin m)) :
      DualComplexRel ⟨m, B.map f c, w⟩ ⟨n, c, w.map f⟩

/-- The **dual complex** `𝒟(B)` of a branch complex `B`: the coend `∫^n B.cell n × Δ^{Fin n}`
over standard simplices `Convexity.StdSimplex ℝ (Fin n)`. -/
def DualComplex : Type u := Quot (DualComplexRel B)

namespace DualComplex

/-- The canonical map `B.cell n × Δ^{Fin n} → 𝒟(B)`. -/
def ι (n : ℕ) (c : B.cell n) (w : StdSimplex ℝ (Fin n)) : DualComplex B := Quot.mk _ ⟨n, c, w⟩

@[simp] theorem ι_map {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) (w : StdSimplex ℝ (Fin m)) :
    ι B m (B.map f c) w = ι B n c (w.map f) := Quot.sound (DualComplexRel.mk f c w)

theorem ι_jointly_surjective (q : DualComplex B) : ∃ n c w, ι B n c w = q := by
  induction q using Quot.ind with
  | mk x => exact ⟨x.1, x.2.1, x.2.2, rfl⟩

/-- `𝒟(B)` is empty iff `B` has no cells of positive rank (`0`-cells only give the cone vertex). -/
theorem isEmpty_iff : IsEmpty (DualComplex B) ↔ ∀ n, IsEmpty (B.cell (n + 1)) := by
  refine ⟨fun h n ↦ ⟨fun c ↦ ?_⟩, fun h ↦ ⟨fun q ↦ ?_⟩⟩
  · let w0 : StdSimplex ℝ (Fin (n + 1)) :=
      ⟨Finsupp.single (0 : Fin (n + 1)) (1 : ℝ),
        fun i ↦ by by_cases hi : (0 : Fin (n + 1)) = i <;> simp [hi], by simp⟩
    exact h.false (ι B (n + 1) c w0)
  · obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B q
    cases n with
    | zero => exact (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa using w.total_of_fintype)
    | succ k => exact (h k).false c

/-- Universal property of `DualComplex B` on sets. -/
def lift {Z : Sort*} (g : ∀ n, B.cell n → StdSimplex ℝ (Fin n) → Z)
    (hg : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (c : B.cell n) (w : StdSimplex ℝ (Fin m)),
      g m (B.map f c) w = g n c (w.map f)) : DualComplex B → Z :=
  Quot.lift (fun x ↦ g x.1 x.2.1 x.2.2) (by rintro _ _ ⟨f, c, w⟩; exact hg f c w)

@[simp] theorem lift_ι {Z : Sort*} (g : ∀ n, B.cell n → StdSimplex ℝ (Fin n) → Z)
    (hg : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (c : B.cell n) (w : StdSimplex ℝ (Fin m)),
      g m (B.map f c) w = g n c (w.map f)) (n : ℕ) (c : B.cell n) (w : StdSimplex ℝ (Fin n)) :
    lift B g hg (ι B n c w) = g n c w := by rfl

noncomputable instance : TopologicalSpace (DualComplex B) :=
  coinduced (fun x : Σ (n : ℕ) (_ : B.cell n), StdSimplex ℝ (Fin n) ↦ ι B x.1 x.2.1 x.2.2)
    inferInstance
theorem isQuotientMap_sigma :
    IsQuotientMap
      (fun x : Σ (n : ℕ) (_ : B.cell n), StdSimplex ℝ (Fin n) ↦ ι B x.1 x.2.1 x.2.2) :=
  { isCoinducing := ⟨rfl⟩, surjective := Quot.exists_rep }
theorem isOpen_iff {s : Set (DualComplex B)} :
    IsOpen s ↔ ∀ n (c : B.cell n), IsOpen (ι B n c ⁻¹' s) := by
  rw [← (isQuotientMap_sigma B).isOpen_preimage, isOpen_sigma_iff]
  exact ⟨fun h n c ↦ (isOpen_sigma_iff.mp (h n)) c, fun h n ↦ isOpen_sigma_iff.mpr fun c ↦ h n c⟩
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {g : DualComplex B → Z} :
    Continuous g ↔ ∀ n (c : B.cell n), Continuous (g ∘ ι B n c) := by
  rw [(isQuotientMap_sigma B).continuous_iff, continuous_sigma_iff]
  exact ⟨fun h n c ↦ (continuous_sigma_iff.mp (h n)) c,
    fun h n ↦ continuous_sigma_iff.mpr fun c ↦ h n c⟩
@[continuity, fun_prop] theorem continuous_ι (n : ℕ) (c : B.cell n) : Continuous (ι B n c) :=
  (continuous_iff B).mp continuous_id n c

/-- Universal property of `DualComplex B` for continuous maps. -/
noncomputable def desc {Z : Type*} [TopologicalSpace Z]
    (g : ∀ n (_ : B.cell n), C(StdSimplex ℝ (Fin n), Z))
    (hg : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (c : B.cell n) (w : StdSimplex ℝ (Fin m)),
      g m (B.map f c) w = g n c (w.map f)) : C(DualComplex B, Z) where
  toFun := lift B (fun n c w ↦ g n c w) hg
  continuous_toFun := (continuous_iff B).mpr fun n c ↦ (g n c).continuous

@[simp] theorem desc_ι {Z : Type*} [TopologicalSpace Z]
    (g : ∀ n (_ : B.cell n), C(StdSimplex ℝ (Fin n), Z))
    (hg : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (c : B.cell n) (w : StdSimplex ℝ (Fin m)),
      g m (B.map f c) w = g n c (w.map f)) (n : ℕ) (c : B.cell n) (w : StdSimplex ℝ (Fin n)) :
    desc B g hg (ι B n c w) = g n c w := by rfl

/-- Functoriality of `DualComplex` on morphisms of branch complexes. -/
noncomputable def map {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} (φ : Hom B₁ B₂) :
    C(DualComplex B₁, DualComplex B₂) :=
  desc B₁ (fun n c ↦ ⟨ι B₂ n (φ.toFun c), continuous_ι B₂ n (φ.toFun c)⟩)
    (fun _ _ f c w ↦ by simp)

@[simp] theorem map_ι {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} (φ : Hom B₁ B₂)
    (n : ℕ) (c : B₁.cell n) (w : StdSimplex ℝ (Fin n)) :
    map φ (ι B₁ n c w) = ι B₂ n (φ.toFun c) w := by rfl
@[simp] theorem map_id : map (Hom.id B) = ContinuousMap.id _ := by
  ext q; obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B q; rfl
@[simp] theorem map_comp {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}}
    {B₃ : BranchComplex.{u₃}} (ψ : Hom B₂ B₃) (φ : Hom B₁ B₂) (q : DualComplex B₁) :
    map (ψ.comp φ) q = map ψ (map φ q) := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B₁ q; rfl

instance compactSpace [Finite (Σ n, B.cell n)] : CompactSpace (DualComplex B) := by
  let π : (Σ p : (Σ n, B.cell n), StdSimplex ℝ (Fin p.1)) → DualComplex B :=
    fun ⟨⟨n, c⟩, w⟩ ↦ ι B n c w
  have hsurj : Function.Surjective π := fun q ↦ by
    obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B q; exact ⟨⟨⟨n, c⟩, w⟩, rfl⟩
  rw [← isCompact_univ_iff, ← hsurj.range_eq]
  exact isCompact_range (continuous_sigma fun ⟨n, c⟩ ↦ continuous_ι B n c)

private theorem weights_map_eq_extend {m n : ℕ} (f : Fin m ↪ Fin n)
    (w : StdSimplex ℝ (Fin m)) (j : Fin n) :
    (w.map f).weights j = Function.extend f (fun i ↦ w.weights i) 0 j := by
  classical
  by_cases hj : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [StdSimplex.weights_map_apply_of_injective f.injective, f.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hj, StdSimplex.weights_map_apply]
    exact Finset.sum_eq_zero fun i hi ↦ False.elim (hj ⟨i, (Finset.mem_filter.mp hi).2⟩)

/-- Canonical continuous embedding of `𝒟(B)` into `Σ(B)` as the locus of total weight `1`. -/
noncomputable def toConeComplex : C(DualComplex B, ConeComplex B) :=
  desc B (fun n c ↦ ⟨fun w ↦ WeightedQuot.ι B NNReal n c (fun i ↦ Real.toNNReal (w.weights i)),
      (WeightedQuot.continuous_ι B NNReal n c).comp (continuous_pi fun i ↦
        continuous_real_toNNReal.comp (StdSimplex.continuous_weights_apply ℝ i))⟩)
    fun m n f c w ↦ by
      dsimp only [ContinuousMap.coe_mk]; rw [WeightedQuot.ι_map]; congr 1; ext j
      rw [Real.coe_toNNReal _ ((w.map f).nonneg j), weights_map_eq_extend f w j]
      by_cases hj : ∃ i, f i = j
      · obtain ⟨i, rfl⟩ := hj; simp [f.injective.extend_apply, Real.coe_toNNReal _ (w.nonneg i)]
      · simp [Function.extend_apply' _ _ _ hj]

@[simp] theorem toConeComplex_ι (n : ℕ) (c : B.cell n) (w : StdSimplex ℝ (Fin n)) :
    toConeComplex B (ι B n c w) =
      WeightedQuot.ι B NNReal n c (fun i ↦ Real.toNNReal (w.weights i)) := by rfl
@[simp] theorem totalWeight_toConeComplex (q : DualComplex B) :
    ConeComplex.totalWeight B (toConeComplex B q) = 1 := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B q
  apply NNReal.eq; simp [Real.coe_toNNReal _ (w.nonneg _), w.total_of_fintype]
@[simp] theorem map_toConeComplex {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}}
    (φ : Hom B₁ B₂) (q : DualComplex B₁) :
    WeightedQuot.map φ (toConeComplex B₁ q) = toConeComplex B₂ (map φ q) := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B₁ q; rfl

/-- Every point of `𝒟(B)` has a representative in the open interior of some simplex. -/
theorem exists_pos_rep (q : DualComplex B) :
    ∃ n c w, (∀ i, 0 < w.weights i) ∧ ι B n c w = q := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B q
  obtain ⟨k, f, w₀, hf, hw₀, rfl⟩ := StdSimplex.exists_strictMono_map_eq w
  refine ⟨k + 1, B.map ⟨f, hf.injective⟩ c, w₀,
    fun j ↦ lt_of_le_of_ne (w₀.nonneg j) (hw₀ j).symm, ι_map B ⟨f, hf.injective⟩ c w₀⟩

private theorem map_eq_of_toNNReal_eq {n₁ n₂ : ℕ} {w₁ : StdSimplex ℝ (Fin n₁)}
    {w₂ : StdSimplex ℝ (Fin n₂)} (e : Fin n₁ ≃ Fin n₂)
    (hw : (fun j ↦ Real.toNNReal (w₂.weights j)) ∘ e = fun i ↦ Real.toNNReal (w₁.weights i)) :
    w₁.map e = w₂ := by
  ext j
  have hej : (w₁.map e).weights (e (e.symm j)) = w₁.weights (e.symm j) :=
    StdSimplex.weights_map_apply_of_injective e.injective w₁ (e.symm j)
  rw [e.apply_symm_apply] at hej
  rw [hej]
  have hcoeff := congrArg NNReal.toReal (congrFun hw (e.symm j))
  simpa [Real.coe_toNNReal _ (w₁.nonneg _), Real.coe_toNNReal _ (w₂.nonneg _)] using hcoeff.symm

/-- `DualComplex.toConeComplex` is injective. -/
theorem toConeComplex_injective : Function.Injective (toConeComplex B) := by
  intro q₁ q₂ hq
  obtain ⟨n₁, c₁, w₁, hw₁, rfl⟩ := exists_pos_rep B q₁
  obtain ⟨n₂, c₂, w₂, hw₂, rfl⟩ := exists_pos_rep B q₂
  simp only [toConeComplex_ι] at hq
  obtain ⟨e, hc, hw⟩ := (ConeComplex.ι_eq_iff_of_pos B (fun i ↦ Real.toNNReal_pos.mpr (hw₁ i))
    (fun j ↦ Real.toNNReal_pos.mpr (hw₂ j))).mp hq
  rw [← map_eq_of_toNNReal_eq e hw, ← hc, ι_map]; rfl

/-- **Normal form theorem for `DualComplex`.** Two open-interior representatives define the same
point in `𝒟(B)` iff they are related by a coordinate bijection intertwining cells and weights. -/
theorem ι_eq_iff_of_pos {n₁ n₂ : ℕ} {c₁ : B.cell n₁} {c₂ : B.cell n₂}
    {w₁ : StdSimplex ℝ (Fin n₁)} {w₂ : StdSimplex ℝ (Fin n₂)}
    (hw₁ : ∀ i, 0 < w₁.weights i) (hw₂ : ∀ j, 0 < w₂.weights j) :
    ι B n₁ c₁ w₁ = ι B n₂ c₂ w₂ ↔
      ∃ e : Fin n₁ ≃ Fin n₂, B.map e.toEmbedding c₂ = c₁ ∧ w₁.map e = w₂ := by
  rw [← (toConeComplex_injective B).eq_iff, toConeComplex_ι, toConeComplex_ι,
    ConeComplex.ι_eq_iff_of_pos B (fun i ↦ Real.toNNReal_pos.mpr (hw₁ i))
      (fun j ↦ Real.toNNReal_pos.mpr (hw₂ j))]
  refine ⟨fun ⟨e, hc, hw⟩ ↦ ⟨e, hc, map_eq_of_toNNReal_eq e hw⟩, ?_⟩
  rintro ⟨e, hc, rfl⟩
  refine ⟨e, hc, ?_⟩
  ext i; exact congrArg (fun r ↦ (Real.toNNReal r : ℝ))
    (StdSimplex.weights_map_apply_of_injective e.injective w₁ i)

/-- On a fixed `n`-cell `c`, open-interior points are identified precisely by `B.stabilizer c`. -/
theorem openCell_eq_iff {n : ℕ} (c : B.cell n) {w₁ w₂ : StdSimplex ℝ (Fin n)}
    (hw₁ : ∀ i, 0 < w₁.weights i) (hw₂ : ∀ i, 0 < w₂.weights i) :
    ι B n c w₁ = ι B n c w₂ ↔ ∃ σ ∈ B.stabilizer c, w₁.map σ = w₂ :=
  ι_eq_iff_of_pos B hw₁ hw₂

end DualComplex

namespace ConeComplex

private noncomputable def normalize {n : ℕ} (w : Fin n → NNReal) (hs : ∑ i, w i ≠ 0) :
    StdSimplex ℝ (Fin n) where
  weights := Finsupp.equivFunOnFinite.symm (fun i ↦ (w i : ℝ) / (∑ j, (w j : ℝ)))
  nonneg i := div_nonneg (w i).coe_nonneg (Finset.sum_nonneg fun j _ ↦ (w j).coe_nonneg)
  total := by
    have hsum : ∑ j, (w j : ℝ) ≠ 0 := by exact_mod_cast hs
    simp [Finsupp.sum_fintype, ← Finset.sum_div, div_self hsum]

private theorem normalize_weights {n : ℕ} (w : Fin n → NNReal) (hs : ∑ i, w i ≠ 0) (i : Fin n) :
    (normalize w hs).weights i = (w i : ℝ) / (∑ j, (w j : ℝ)) := by simp [normalize]

private theorem continuous_normalize {n : ℕ} :
    Continuous (fun x : {w : Fin n → NNReal // ∑ i, w i ≠ 0} ↦ normalize x.val x.property) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous_iff]
  refine continuous_pi fun i ↦ ?_
  have hcont_sum : Continuous fun x : {w : Fin n → NNReal // ∑ i, w i ≠ 0} ↦
      ((∑ j, x.val j : NNReal) : ℝ) :=
    NNReal.continuous_coe.comp ((by fun_prop : Continuous fun w : Fin n → NNReal ↦ ∑ j, w j).comp
      continuous_subtypeVal)
  convert (NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtypeVal)).div
    hcont_sum (fun x ↦ by exact_mod_cast x.property) using 1
  ext x; simp [normalize_weights]

private theorem normalize_extend {m n : ℕ} (f : Fin m ↪ Fin n) (w : Fin m → NNReal)
    (hs₁ : ∑ i, w i ≠ 0) (hs₂ : ∑ j, Function.extend f w 0 j ≠ 0) :
    (normalize w hs₁).map f = normalize (Function.extend f w 0) hs₂ := by
  have hsum : ∑ j, ((Function.extend f w 0 j : NNReal) : ℝ) = ∑ i, (w i : ℝ) := by
    exact_mod_cast sum_extend_eq f w
  ext j; rw [DualComplex.weights_map_eq_extend, normalize_weights, hsum]
  by_cases hj : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := hj; simp [f.injective.extend_apply, normalize_weights]
  · simp [Function.extend_apply' _ _ _ hj, normalize_weights]

private noncomputable def toOptionDual : ConeComplex B → Option (DualComplex B) :=
  WeightedQuot.lift B NNReal
    (fun n c w ↦ if hs : ∑ i, w i = 0 then none else some (DualComplex.ι B n c (normalize w hs)))
    fun m n f c w ↦ by
      have hsum := sum_extend_eq f w
      by_cases hs : ∑ i, w i = 0
      · simp [hs, hsum]
      · have hs' : ∑ j, Function.extend f w 0 j ≠ 0 := hsum ▸ hs
        simp [hs, hs', normalize_extend]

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
  rw [smul_ι]; congr 1; ext i
  have hsum' : ∑ j, (u j : ℝ) ≠ 0 := by exact_mod_cast hu
  rw [NNReal.coe_mul, NNReal.coe_sum, Real.coe_toNNReal _ ((normalize u hu).nonneg i),
    normalize_weights, mul_div_cancel₀ _ hsum']

private theorem continuous_posConeToDual : Continuous (posConeToDual B) := by
  let U : Set (ConeComplex B) := {p | totalWeight B p ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage (totalWeight B).continuous
  let π : (Σ (n : ℕ) (_ : B.cell n), (Fin n → NNReal)) → ConeComplex B :=
    fun x ↦ WeightedQuot.ι B NNReal x.1 x.2.1 x.2.2
  rw [((WeightedQuot.isQuotientMap_sigma B NNReal).restrictPreimage_isOpen hU).continuous_iff,
    continuous_def]
  intro W hW
  have hV : IsOpen (π ⁻¹' U) := hU.preimage (WeightedQuot.isQuotientMap_sigma B NNReal).continuous
  rw [hV.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, isOpen_sigma_iff]
  intro n; rw [isOpen_sigma_iff]; intro c
  let S : Set (Fin n → NNReal) := {w | ∑ i, w i ≠ 0}
  have hS : IsOpen S := isOpen_ne.preimage (by fun_prop)
  convert hS.isOpenMap_subtypeVal _ (((DualComplex.continuous_ι B n c).comp
    (continuous_normalize (n := n))).isOpen_preimage W hW)
  ext w; simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨⟨x, hmem⟩, hw, rfl⟩
    have hs : ∑ i, w i ≠ 0 := by simpa [U, π] using hmem
    refine ⟨⟨w, hs⟩, ?_, rfl⟩
    dsimp only [Function.comp_apply]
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
  rcases qr with ⟨q, ⟨r, hr⟩⟩; obtain ⟨n, c, w, rfl⟩ := DualComplex.ι_jointly_surjective B q
  have h1 : ∑ i, Real.toNNReal (w.weights i) = 1 := by
    apply NNReal.eq; simp [Real.coe_toNNReal _ (w.nonneg _), w.total_of_fintype]
  have hs : ∑ i, r * Real.toNNReal (w.weights i) ≠ 0 := by
    rw [← Finset.mul_sum, h1, mul_one]; exact hr.ne'
  have hsub : (⟨r • DualComplex.toConeComplex B (DualComplex.ι B n c w),
      totalWeight_smul_toConeComplex_ne_zero B (DualComplex.ι B n c w) hr⟩ :
        {p : ConeComplex B // totalWeight B p ≠ 0}) =
      ⟨WeightedQuot.ι B NNReal n c (fun i ↦ r * Real.toNNReal (w.weights i)),
      by simpa [totalWeight_ι] using hs⟩ :=
    Subtype.ext ((congrArg (r • ·) (DualComplex.toConeComplex_ι B n c w)).trans (smul_ι B r n c _))
  rw [hsub, posConeToDual_ι B c _ hs]; congr 1; ext i
  have hsum : ∑ j, ((r * Real.toNNReal (w.weights j) : NNReal) : ℝ) = (r : ℝ) := by
    simp [← Finset.mul_sum, Real.coe_toNNReal _ (w.nonneg _), w.total_of_fintype]
  rw [normalize_weights, hsum, NNReal.coe_mul, Real.coe_toNNReal _ (w.nonneg i),
    mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')]

/-- **Cone homeomorphism.** Removing the vertices from `Σ(B)` identifies `{p // p.totalWeight ≠ 0}`
with the open cone `𝒟(B) × (0, ∞)`. -/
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

@[simp] theorem posHomeomorph_apply_snd (p : {p : ConeComplex B // totalWeight B p ≠ 0}) :
    (posHomeomorph B p).2.val = totalWeight B p.val := by rfl
@[simp] theorem posHomeomorph_symm_apply (qr : DualComplex B × {r : NNReal // 0 < r}) :
    ((posHomeomorph B).symm qr).val = qr.2.val • DualComplex.toConeComplex B qr.1 := by rfl
@[simp] theorem unitWeightHomeomorph_apply (q : DualComplex B) :
    (unitWeightHomeomorph B q).val = DualComplex.toConeComplex B q := by rfl

/-- When `B.cell 0` has a unique element, the complement of the cone vertex is homeomorphic to
`𝒟(B) × (0, ∞)`. -/
noncomputable def posHomeomorphOfUniqueZero [Unique (B.cell 0)] :
    {p : ConeComplex B // p ≠ vertex B default} ≃ₜ DualComplex B × {r : NNReal // 0 < r} :=
  ((Homeomorph.refl (ConeComplex B)).subtype (q := fun p ↦ totalWeight B p ≠ 0) fun p ↦
    (totalWeight_eq_zero_iff_eq_vertex B p).not.symm).trans (posHomeomorph B)

end ConeComplex

/-- `DualComplex.toConeComplex` is a topological embedding. -/
theorem DualComplex.isEmbedding_toConeComplex (B : BranchComplex.{u}) :
    IsEmbedding (DualComplex.toConeComplex B) :=
  IsEmbedding.subtypeVal.comp (ConeComplex.unitWeightHomeomorph B).isEmbedding

end BranchComplex

end TauCeti
