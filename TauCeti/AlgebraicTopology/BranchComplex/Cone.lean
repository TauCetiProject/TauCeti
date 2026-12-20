/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.CategoryTheory.Limits.Types.End
public import TauCeti.AlgebraicTopology.BranchComplex.Basic
import Mathlib.CategoryTheory.Profunctor.Comp
public import TauCeti.AlgebraicTopology.BranchComplex.Examples
import TauCeti.Logic.Function.Extend
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.CategoryTheory.FiniteInjection

/-!
# Cone complexes and integral points of a branch complex

For a branch complex `B : TauCeti.BranchComplex` and a pointed type `M` (with `0`), the
**weighted cone** `B.Cone M` is the coend of `J ↦ B(J) × M^J` over the category of finite sets
and injections (`TauCeti.FinInj`), realized as the quotient of
`Σ (n : ℕ) (_ : B.cell n), (Fin n → M)` by identifying `(B.restrict f c, w)` with
`(c, Function.extend f w 0)` for every injection `f : Fin m ↪ Fin n`.

Specializing `M` yields:
* the **cone complex** `B.ConeComplex := B.Cone ℝ≥0`, carrying the coinduced quotient topology
  and continuous `ℝ≥0`-scaling;
* the **integral points** `B.IntegralPoints := B.Cone ℕ`, embedding injectively into
  `B.ConeComplex` via `B.integralPointsToConeComplex`.

Every point of `B.Cone M` admits a representative `(c, w)` with all weights nonzero, unique up to
reindexing by an equivalence of `Fin m` and `Fin n` (hence up to `Equiv.Perm (Fin n)` and, for a
fixed cell `c`, up to `B.stabilizer c`). In particular, `B.Cone M` is empty precisely when
`B.cell 0` is empty, and `B.integralPointsToConeComplex` is injective.

The final section verifies three concrete examples: an empty divisor (unique cone point), a smooth
connected divisor (`ConeComplex ≃ₜ ℝ≥0`, `IntegralPoints ≃ ℕ`), and a folded edge where
`Equiv.Perm (Fin 2)` stabilizes the unique `2`-cell without collapsing distinct orbits.

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.4).
* T. de Fernex, J. Kollár, C. Xu, *The dual complex of singularities*, arXiv:1212.1675, Def. 8.
* P. Hacking, S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, Def. 3-8.
* M. Chan, S. Galatius, S. Payne, *Tropical curves, graph complexes, and top weight cohomology of
  ℳ_g*, J. Amer. Math. Soc. 34 (2021), 565–594, §3.2.
-/

public noncomputable section

open CategoryTheory Opposite Topology
open scoped NNReal

namespace TauCeti.BranchComplex

private def coendBifunctor (B : BranchComplex.{u}) (W : FinInj ⥤ Type v) :
    FinInjᵒᵖ ⥤ FinInj ⥤ Type (max u v) :=
  Profunctor.compDiagram ((Functor.const (Discrete Unit)).obj B)
    (W ⋙ Functor.const (Discrete Unit)ᵒᵖ) ⟨()⟩ ⟨()⟩

/-- The coend `∫^n B.cell n × W.obj ⟨n⟩` of a branch complex `B` with coefficients in a covariant
functor `W : FinInj ⥤ Type v`. -/
def Coend (B : BranchComplex.{u}) (W : FinInj ⥤ Type v) : Type (max u v) :=
  CategoryTheory.Limits.Types.coend (B.coendBifunctor W)

namespace Coend

variable (B : BranchComplex.{u}) (W : FinInj ⥤ Type v)

/-- The canonical map from `B.cell n × W.obj ⟨n⟩` into `Coend B W`. -/
def ι (n : ℕ) (c : B.cell n) (w : W.obj ⟨n⟩) : Coend B W :=
  CategoryTheory.Limits.Types.coend.ι (B.coendBifunctor W) ⟨n⟩ (c, w)

/-- Identifying a restricted cell and its coefficient along an injection `Fin m ↪ Fin n`. -/
@[simp]
theorem ι_map {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) (w : W.obj ⟨m⟩) :
    ι B W m (B.restrict f c) w = ι B W n c (W.map (FinInj.homMk f) w) := by
  have h := CategoryTheory.Limits.Types.coend.condition (F := B.coendBifunctor W)
    (j := ⟨m⟩) (j' := ⟨n⟩) (FinInj.homMk f)
  exact types_congr_hom h (c, w)

/-- Every element of `Coend B W` is in the image of some `ι B W n c w`. -/
theorem ι_jointly_surjective (p : Coend B W) : ∃ n c w, ι B W n c w = p := by
  induction p using Quot.ind with
  | mk x => exact ⟨x.1.len, x.2.1, x.2.2, rfl⟩

/-- Universal property of `Coend B W` on sets. -/
def lift {Z : Sort*} (g : ∀ n, B.cell n → W.obj ⟨n⟩ → Z)
    (hg : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (c : B.cell n) (w : W.obj ⟨m⟩),
      g m (B.restrict f c) w = g n c (W.map (FinInj.homMk f) w)) :
    Coend B W → Z :=
  Quot.lift (fun x ↦ g x.1.len x.2.1 x.2.2) fun _ _ h ↦ by
    cases h with
    | @mk a b f x =>
      have h := hg (FinInj.toEmbedding f) x.1 x.2
      rw [restrict, FinInj.homMk_toEmbedding] at h
      exact h

/-- Evaluating `Coend.lift` on a generator `ι B W n c w`. -/
@[simp]
theorem lift_ι {Z : Sort*} (g : ∀ n, B.cell n → W.obj ⟨n⟩ → Z)
    (hg : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (c : B.cell n) (w : W.obj ⟨m⟩),
      g m (B.restrict f c) w = g n c (W.map (FinInj.homMk f) w))
    (n : ℕ) (c : B.cell n) (w : W.obj ⟨n⟩) :
    lift B W g hg (ι B W n c w) = g n c w := by
  rfl

/-- Extensionality for functions out of `Coend B W`. -/
theorem hom_ext {Z : Sort*} {f g : Coend B W → Z}
    (h : ∀ n (c : B.cell n) (w : W.obj ⟨n⟩), f (ι B W n c w) = g (ι B W n c w)) :
    f = g := by
  funext p
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B W p
  exact h n c w

variable {B W}

/-- Pushforward of `Coend` along a morphism of branch complexes. -/
def map {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₁}} (φ : B₁ ⟶ B₂) :
    Coend B₁ W → Coend B₂ W :=
  lift B₁ W (fun n c w ↦ ι B₂ W n (φ.app (op ⟨n⟩) c) w) fun _ _ f c w ↦ by simp

/-- `Coend.map` acts on generators by pushing forward the cell. -/
@[simp]
theorem map_ι {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₁}} (φ : B₁ ⟶ B₂)
    (n : ℕ) (c : B₁.cell n) (w : W.obj ⟨n⟩) :
    map φ (ι B₁ W n c w) = ι B₂ W n (φ.app (op ⟨n⟩) c) w := by
  rfl

end Coend

/-- The covariant functor `Fin n ↦ (Fin n → M)` extending weight vectors by `0` along
injections. -/
noncomputable abbrev weightFunctor (M : Type v) [Zero M] : FinInj ⥤ Type v where
  obj m := Fin m.len → M
  map f := TypeCat.ofHom fun w ↦ Function.extend (FinInj.toEmbedding f) w 0
  map_id X := by
    have h : ⇑(FinInj.toEmbedding (𝟙 X)) = id := funext (FinInj.id_apply X)
    apply TypeCat.homEquiv.injective
    change (fun w : Fin X.len → M ↦ Function.extend (FinInj.toEmbedding (𝟙 X)) w 0) = id
    rw [h]
    exact funext fun w ↦ Function.extend_id w 0
  map_comp {X Y Z} f g := by
    have h : ⇑(FinInj.toEmbedding (f ≫ g)) =
        FinInj.toEmbedding g ∘ FinInj.toEmbedding f := funext (FinInj.comp_apply f g)
    refine TypeCat.homEquiv.injective (funext fun w ↦ ?_)
    change Function.extend (FinInj.toEmbedding (f ≫ g)) w 0 = _
    rw [h]
    exact Function.Injective.extend_comp (FinInj.toEmbedding f).injective
      (FinInj.toEmbedding g).injective w (0 : Fin Z.len → M)

/-- The weight functor extends a weight vector by zero along an injection. -/
@[simp↓]
theorem weightFunctor_map_apply {M : Type v} [Zero M] {m n : ℕ} (f : Fin m ↪ Fin n)
    (w : Fin m → M) :
    (weightFunctor M).map (FinInj.homMk f) w = Function.extend f w 0 := by
  change Function.extend (FinInj.toEmbedding (FinInj.homMk f)) w 0 = _
  rw [FinInj.toEmbedding_homMk]

universe u v w

/-- The weighted cone over a branch complex `B` with weights in a pointed type `M`, defined as
the quotient (coend) over finite sets and injections of `Σ n, B.cell n × (Fin n → M)`. -/
def Cone (B : BranchComplex.{u}) (M : Type v) [Zero M] : Type (max u v) :=
  Coend B (weightFunctor M)

namespace Cone

section Basic

variable {B : BranchComplex.{u}} {M : Type v} [Zero M]

/-- The class in `B.Cone M` represented by a cell `c` and weight vector `w`. -/
def mk {n : ℕ} (c : B.cell n) (w : Fin n → M) : B.Cone M :=
  Coend.ι B (weightFunctor M) n c w

/-- Identifying a face weight vector with its extension by zero on the ambient cell. -/
theorem mk_restrict {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) (w : Fin m → M) :
    mk (B.restrict f c) w = mk c (Function.extend f w 0) :=
  by
    have h := Coend.ι_map B (weightFunctor M) f c w
    rw [weightFunctor_map_apply] at h
    exact h

/-- Reindexing a cell and its weight vector by an equivalence leaves the cone point unchanged. -/
theorem mk_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (c : B.cell n) (w : Fin n → M) :
    mk (B.restrict e.toEmbedding c) (w ∘ e) = mk c w := by
  rw [mk_restrict]
  congr 1
  funext j
  have h := e.toEmbedding.injective.extend_apply (w ∘ e) (0 : Fin n → M) (e.symm j)
  simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply, Function.comp_apply] using h

/-- Permuting a cell and its weight vector leaves the cone point unchanged. -/
theorem mk_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : B.cell n) (w : Fin n → M) :
    mk (B.restrict σ.toEmbedding c) (w ∘ σ) = mk c w :=
  mk_equiv σ c w

/-- A cell with all weights zero represents the same point as its restriction to rank zero. -/
theorem mk_zero_weights {n : ℕ} (c : B.cell n) :
    mk c (0 : Fin n → M) = mk (B.restrict (Fin.castLEEmb (Nat.zero_le n)) c) Fin.elim0 := by
  rw [mk_restrict]
  congr 1
  funext j
  rw [Function.extend_apply' _ _ _ (by rintro ⟨i, -⟩; exact Fin.elim0 i)]

/-- Eliminate a cone point by checking every representative `(c, w)`. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
protected theorem induction {P : B.Cone M → Prop}
    (h : ∀ {n : ℕ} (c : B.cell n) (w : Fin n → M), P (mk c w)) (x : B.Cone M) : P x :=
  by
    obtain ⟨n, c, w, rfl⟩ := Coend.ι_jointly_surjective B (weightFunctor M) x
    exact h c w

/-- Universal property of `B.Cone M`. -/
def lift {Z : Sort*} (g : ∀ {n : ℕ}, B.cell n → (Fin n → M) → Z)
    (hg : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) (w : Fin m → M),
      g (B.restrict f c) w = g c (Function.extend f w 0)) : B.Cone M → Z :=
  Coend.lift B (weightFunctor M) (fun _ c w ↦ g c w) fun _ _ f c w ↦ by
    rw [weightFunctor_map_apply]
    exact hg f c w

/-- Evaluating `Cone.lift` on a representative `mk c w`. -/
@[simp]
theorem lift_mk {Z : Sort*} (g : ∀ {n : ℕ}, B.cell n → (Fin n → M) → Z)
    (hg : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) (w : Fin m → M),
      g (B.restrict f c) w = g c (Function.extend f w 0))
    {n : ℕ} (c : B.cell n) (w : Fin n → M) :
    lift g hg (mk c w) = g c w :=
  (rfl)

/-- Extensionality for functions out of `B.Cone M`. -/
protected theorem funext {Z : Sort*} {f g : B.Cone M → Z}
    (h : ∀ {n : ℕ} (c : B.cell n) (w : Fin n → M), f (mk c w) = g (mk c w)) : f = g :=
  funext (Cone.induction h)

/-- Uniqueness of the map induced by `Cone.lift`. -/
theorem lift_unique {Z : Sort*} (g : ∀ {n : ℕ}, B.cell n → (Fin n → M) → Z)
    (hg : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) (w : Fin m → M),
      g (B.restrict f c) w = g c (Function.extend f w 0))
    {f : B.Cone M → Z} (hf : ∀ {n : ℕ} (c : B.cell n) (w : Fin n → M), f (mk c w) = g c w) :
    f = lift g hg :=
  Cone.funext fun c w ↦ by rw [hf, lift_mk]

end Basic

section NormalForm

open Classical in
private noncomputable def supp {M : Type v} [Zero M] {n : ℕ} (w : Fin n → M) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ w i ≠ 0

private theorem mem_supp_iff {M : Type v} [Zero M] {n : ℕ} {w : Fin n → M} {i : Fin n} :
    i ∈ supp w ↔ w i ≠ 0 := by
  simp [supp]

private theorem supp_extend {M : Type v} [Zero M] {m n : ℕ} (f : Fin m ↪ Fin n) (w : Fin m → M) :
    supp (Function.extend f w 0) = (supp w).map f := by
  ext j
  simpa only [mem_supp_iff, Finset.mem_map, Set.mem_image, Function.mem_support] using
    Set.ext_iff.mp (Function.support_extend_zero (g := w) f.injective) j

private noncomputable def reduce {B : BranchComplex.{u}} {M : Type v} [Zero M]
    (p : Σ (n : ℕ) (_ : B.cell n), (Fin n → M)) :
    Σ (n : ℕ) (_ : B.cell n), (Fin n → M) :=
  let s := supp p.2.2
  let e : Fin s.card ↪ Fin p.1 := (s.orderEmbOfFin rfl).toEmbedding
  ⟨s.card, B.restrict e p.2.1, p.2.2 ∘ e⟩

private theorem reduce_weight_ne_zero {B : BranchComplex.{u}} {M : Type v} [Zero M]
    (p : Σ (n : ℕ) (_ : B.cell n), (Fin n → M)) (i : Fin (reduce p).1) :
    (reduce p).2.2 i ≠ 0 := by
  dsimp only [reduce]
  exact (mem_supp_iff (w := p.2.2)).mp ((supp p.2.2).orderEmbOfFin_mem rfl i)

private theorem mk_reduce {B : BranchComplex.{u}} {M : Type v} [Zero M]
    (p : Σ (n : ℕ) (_ : B.cell n), (Fin n → M)) :
    mk (reduce p).2.1 (reduce p).2.2 = mk p.2.1 p.2.2 := by
  let s := supp p.2.2
  let e : Fin s.card ↪ Fin p.1 := (s.orderEmbOfFin rfl).toEmbedding
  dsimp only [reduce]
  rw [mk_restrict]
  congr 1
  funext j
  by_cases hj : j ∈ s
  · have hrange : j ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hj
    obtain ⟨i, rfl⟩ := hrange
    exact e.injective.extend_apply (p.2.2 ∘ e) 0 i
  · have hnot : ¬ ∃ i, e i = j := by
      rintro ⟨i, rfl⟩
      exact hj (s.orderEmbOfFin_mem rfl i)
    rw [Function.extend_apply' _ _ _ hnot]
    exact (not_not.mp (mt mem_supp_iff.mpr hj)).symm

private def PermEquiv {B : BranchComplex.{u}} {M : Type v}
    (p q : Σ (n : ℕ) (_ : B.cell n), (Fin n → M)) : Prop :=
  ∃ e : Fin p.1 ≃ Fin q.1, p.2.1 = B.restrict e.toEmbedding q.2.1 ∧ ∀ i, p.2.2 i = q.2.2 (e i)

private theorem permEquiv_equivalence (B : BranchComplex.{u}) (M : Type v) :
    Equivalence (PermEquiv (B := B) (M := M)) where
  refl p := ⟨Equiv.refl _, (B.restrict_id p.2.1).symm, fun _ ↦ rfl⟩
  symm := fun ⟨e, hc, hw⟩ ↦ ⟨e.symm, by
    rw [hc, ← B.restrict_comp, Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding,
      B.restrict_id], fun j ↦ by simpa using (hw (e.symm j)).symm⟩
  trans := fun ⟨e₁, hc₁, hw₁⟩ ⟨e₂, hc₂, hw₂⟩ ↦ ⟨e₁.trans e₂, by
    rw [hc₁, hc₂, ← B.restrict_comp, Equiv.trans_toEmbedding], fun i ↦ (hw₁ i).trans (hw₂ (e₁ i))⟩

private theorem permEquiv_reduce_of_face {B : BranchComplex.{u}} {M : Type v} [Zero M]
    {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) (w : Fin m → M) :
    PermEquiv (reduce ⟨m, B.restrict f c, w⟩) (reduce ⟨n, c, Function.extend f w 0⟩) := by
  let s₁ := supp w
  let s₂ := supp (Function.extend f w 0)
  have hs : s₂ = s₁.map f := supp_extend f w
  let fEquiv : s₁ ≃ s₂ :=
    Equiv.ofBijective
      (fun x : s₁ ↦ (⟨f x.val, by rw [hs]; exact Finset.mem_map_of_mem f x.property⟩ : s₂))
      ⟨fun x y h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)),
        fun y ↦ by
          have hy : y.val ∈ s₁.map f := hs ▸ y.property
          obtain ⟨x, hx, hfx⟩ := Finset.mem_map.mp hy
          exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
  let e : Fin s₁.card ≃ Fin s₂.card :=
    (s₁.orderIsoOfFin rfl).toEquiv.trans (fEquiv.trans (s₂.orderIsoOfFin rfl).symm.toEquiv)
  have he_val (i : Fin s₁.card) :
      (s₂.orderEmbOfFin rfl).toEmbedding (e i) = f ((s₁.orderEmbOfFin rfl).toEmbedding i) :=
    congrArg Subtype.val ((s₂.orderIsoOfFin rfl).apply_symm_apply
      (fEquiv (s₁.orderIsoOfFin rfl i)))
  have he_emb : e.toEmbedding.trans (s₂.orderEmbOfFin rfl).toEmbedding =
      (s₁.orderEmbOfFin rfl).toEmbedding.trans f :=
    Function.Embedding.ext he_val
  dsimp only [PermEquiv, reduce]
  refine ⟨e, ?_, fun i ↦ ?_⟩
  · rw [← B.restrict_comp, ← B.restrict_comp, he_emb]
  · dsimp only [Function.comp_apply]
    rw [he_val, f.injective.extend_apply]

private theorem permEquiv_reduce_of_eq {B : BranchComplex.{u}} {M : Type v} [Zero M]
    {p q : Σ (n : ℕ) (_ : B.cell n), (Fin n → M)} (h : mk p.2.1 p.2.2 = mk q.2.1 q.2.2) :
    PermEquiv (reduce p) (reduce q) := by
  let S : Setoid _ := ⟨PermEquiv, permEquiv_equivalence B M⟩
  let hmap : B.Cone M → Quotient S :=
    lift (fun c w ↦ Quotient.mk S (reduce ⟨_, c, w⟩))
      fun f c w ↦ Quotient.sound (permEquiv_reduce_of_face f c w)
  exact Quotient.exact (congrArg hmap h)

private theorem permEquiv_self_reduce {B : BranchComplex.{u}} {M : Type v} [Zero M]
    {p : Σ (n : ℕ) (_ : B.cell n), (Fin n → M)} (hp : ∀ i, p.2.2 i ≠ 0) :
    PermEquiv p (reduce p) := by
  let s := supp p.2.2
  have hs : s = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦ mem_supp_iff.mpr (hp i)
  let e : Fin p.1 ≃ Fin s.card :=
    { toFun := fun i ↦ (s.orderIsoOfFin rfl).symm ⟨i, hs ▸ Finset.mem_univ i⟩
      invFun := fun j ↦ (s.orderEmbOfFin rfl) j
      left_inv := fun i ↦
        congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨i, hs ▸ Finset.mem_univ i⟩)
      right_inv := fun j ↦ (s.orderIsoOfFin rfl).symm_apply_apply j }
  have he_emb : e.toEmbedding.trans (s.orderEmbOfFin rfl).toEmbedding =
      Function.Embedding.refl (Fin p.1) :=
    Function.Embedding.ext e.left_inv
  dsimp only [PermEquiv, reduce]
  refine ⟨e, ?_, fun i ↦ ?_⟩
  · rw [← B.restrict_comp, he_emb, B.restrict_id]
  · dsimp only [Function.comp_apply]
    exact congrArg p.2.2 (e.left_inv i).symm

variable {B : BranchComplex.{u}} {M : Type v} [Zero M]

/-- Every point of `B.Cone M` has a representative with all weights nonzero. -/
theorem exists_ne_zero (x : B.Cone M) :
    ∃ (n : ℕ) (c : B.cell n) (w : Fin n → M), (∀ i, w i ≠ 0) ∧ x = mk c w := by
  induction x using Cone.induction with
  | h c w =>
    let p : Σ (n : ℕ) (_ : B.cell n), (Fin n → M) := ⟨_, c, w⟩
    exact ⟨(reduce p).1, (reduce p).2.1, (reduce p).2.2,
      reduce_weight_ne_zero p, (mk_reduce p).symm⟩

/-- Two representatives with all weights nonzero define the same point of `B.Cone M` precisely
when they differ by reindexing along an equivalence. -/
theorem mk_eq_mk_iff_of_ne_zero {m n : ℕ} {c₁ : B.cell m} {w₁ : Fin m → M}
    {c₂ : B.cell n} {w₂ : Fin n → M} (hw₁ : ∀ i, w₁ i ≠ 0) (hw₂ : ∀ j, w₂ j ≠ 0) :
    mk c₁ w₁ = mk c₂ w₂ ↔
      ∃ e : Fin m ≃ Fin n, c₁ = B.restrict e.toEmbedding c₂ ∧ ∀ i, w₁ i = w₂ (e i) := by
  constructor
  · intro h
    have hE := permEquiv_equivalence B M
    exact hE.trans (permEquiv_self_reduce (p := ⟨m, c₁, w₁⟩) hw₁)
      (hE.trans (permEquiv_reduce_of_eq h)
        (hE.symm (permEquiv_self_reduce (p := ⟨n, c₂, w₂⟩) hw₂)))
  · rintro ⟨e, rfl, hw⟩
    have hw' : w₁ = w₂ ∘ e := funext hw
    rw [hw', mk_equiv]

/-- Nonzero representatives of the same cone point have the same rank. -/
theorem rank_eq_of_mk_eq_mk_of_ne_zero {m n : ℕ} {c₁ : B.cell m} {w₁ : Fin m → M}
    {c₂ : B.cell n} {w₂ : Fin n → M} (hw₁ : ∀ i, w₁ i ≠ 0) (hw₂ : ∀ j, w₂ j ≠ 0)
    (h : mk c₁ w₁ = mk c₂ w₂) : m = n := by
  obtain ⟨e, -, -⟩ := (mk_eq_mk_iff_of_ne_zero hw₁ hw₂).mp h
  simpa using Fintype.card_congr e

/-- Two nonzero representatives of the same rank define the same cone point precisely when they
lie in the same permutation orbit. -/
theorem mk_eq_mk_iff_exists_perm {n : ℕ} {c₁ c₂ : B.cell n} {w₁ w₂ : Fin n → M}
    (hw₁ : ∀ i, w₁ i ≠ 0) (hw₂ : ∀ i, w₂ i ≠ 0) :
    mk c₁ w₁ = mk c₂ w₂ ↔
      ∃ σ : Equiv.Perm (Fin n), c₁ = B.restrict σ.toEmbedding c₂ ∧ ∀ i, w₁ i = w₂ (σ i) :=
  mk_eq_mk_iff_of_ne_zero hw₁ hw₂

/-- Two nonzero weight vectors on the same cell define the same cone point precisely when they
differ by an element of `B.stabilizer c`. -/
theorem mk_eq_mk_self_iff_mem_stabilizer {n : ℕ} {c : B.cell n} {w₁ w₂ : Fin n → M}
    (hw₁ : ∀ i, w₁ i ≠ 0) (hw₂ : ∀ i, w₂ i ≠ 0) :
    mk c w₁ = mk c w₂ ↔ ∃ σ ∈ B.stabilizer c, ∀ i, w₁ i = w₂ (σ i) := by
  rw [mk_eq_mk_iff_exists_perm hw₁ hw₂]
  simp_rw [BranchComplex.mem_stabilizer_iff, eq_comm (a := c)]

/-- Distinct rank-zero cells yield distinct vertices of `B.Cone M`. -/
theorem mk_zero_injective : Function.Injective (fun c₀ : B.cell 0 ↦ mk (M := M) c₀ Fin.elim0) := by
  intro c₁ c₂ h
  obtain ⟨e, hc, -⟩ := (mk_eq_mk_iff_of_ne_zero (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)).mp h
  have he : e.toEmbedding = Function.Embedding.refl (Fin 0) :=
    Function.Embedding.ext fun i ↦ Fin.elim0 i
  rwa [he, B.restrict_id] at hc

/-- `B.Cone M` is empty precisely when `B.cell 0` is empty. -/
theorem isEmpty_iff : IsEmpty (B.Cone M) ↔ IsEmpty (B.cell 0) :=
  ⟨fun h ↦ ⟨fun c₀ ↦ h.false (mk c₀ Fin.elim0)⟩, fun h ↦ ⟨Cone.induction fun c _ ↦
    h.false (B.restrict (Fin.castLEEmb (Nat.zero_le _)) c)⟩⟩

/-- When `B` has at most one rank-zero cell and no positive-rank cells, `B.Cone M` is a
subsingleton. -/
theorem subsingleton_of_isEmpty_succ [Subsingleton (B.cell 0)]
    (h : ∀ n, IsEmpty (B.cell (n + 1))) : Subsingleton (B.Cone M) where
  allEq x y := by
    have hzero (z : B.Cone M) : ∃ c₀ : B.cell 0, z = mk c₀ Fin.elim0 := by
      obtain ⟨n, c, w, -, rfl⟩ := exists_ne_zero z
      cases n with
      | zero => exact ⟨c, by congr; funext i; exact Fin.elim0 i⟩
      | succ k => exact ((h k).false c).elim
    obtain ⟨c₁, rfl⟩ := hzero x
    obtain ⟨c₂, rfl⟩ := hzero y
    rw [Subsingleton.elim c₁ c₂]

end NormalForm

section Functoriality

/-- A morphism of branch complexes induces a map on weighted cones. -/
def map {B₁ B₂ : BranchComplex.{u}} {M : Type v} [Zero M] (φ : B₁ ⟶ B₂) :
    B₁.Cone M → B₂.Cone M :=
  Coend.map φ

@[simp]
theorem map_mk {B₁ B₂ : BranchComplex.{u}} {M : Type v} [Zero M] (φ : B₁ ⟶ B₂)
    {n : ℕ} (c : B₁.cell n) (w : Fin n → M) :
    map φ (mk c w) = mk (φ.app (op ⟨n⟩) c) w :=
  (rfl)

@[simp]
theorem map_id (B : BranchComplex.{u}) {M : Type v} [Zero M] :
    map (𝟙 B) = (id : B.Cone M → B.Cone M) :=
  Cone.funext fun _ _ ↦ rfl

theorem map_comp {B₁ B₂ B₃ : BranchComplex.{u}} {M : Type v} [Zero M]
    (φ : B₁ ⟶ B₂) (ψ : B₂ ⟶ B₃) :
    map (φ ≫ ψ) = map ψ ∘ map (M := M) φ :=
  Cone.funext fun _ _ ↦ rfl

@[simp]
theorem map_map {B₁ B₂ B₃ : BranchComplex.{u}} {M : Type v} [Zero M]
    (φ : B₁ ⟶ B₂) (ψ : B₂ ⟶ B₃) (x : B₁.Cone M) :
    map ψ (map φ x) = map (φ ≫ ψ) x :=
  (congrFun (map_comp φ ψ) x).symm

/-- A zero-preserving map on weights induces a map on weighted cones. -/
def mapWeight {B : BranchComplex.{u}} {M₁ : Type v} {M₂ : Type w} [Zero M₁] [Zero M₂]
    (g : M₁ → M₂) (hg : g 0 = 0) : B.Cone M₁ → B.Cone M₂ :=
  lift (fun c w ↦ mk c (g ∘ w)) fun f c w ↦ by
    rw [mk_restrict]
    congr 1
    exact (Function.comp_extend_zero g hg f w).symm

@[simp]
theorem mapWeight_mk {B : BranchComplex.{u}} {M₁ : Type v} {M₂ : Type w} [Zero M₁] [Zero M₂]
    (g : M₁ → M₂) (hg : g 0 = 0) {n : ℕ} (c : B.cell n) (w : Fin n → M₁) :
    mapWeight g hg (mk c w) = mk c (g ∘ w) :=
  (rfl)

@[simp]
theorem mapWeight_id (B : BranchComplex.{u}) {M : Type v} [Zero M] :
    mapWeight (B := B) (id : M → M) rfl = id :=
  Cone.funext fun _ _ ↦ rfl

theorem mapWeight_comp {B : BranchComplex.{u}} {M₁ : Type v} {M₂ : Type w} {M₃ : Type*}
    [Zero M₁] [Zero M₂] [Zero M₃] (g₁ : M₁ → M₂) (hg₁ : g₁ 0 = 0)
    (g₂ : M₂ → M₃) (hg₂ : g₂ 0 = 0) :
    mapWeight (B := B) (g₂ ∘ g₁) (by simp [hg₁, hg₂]) =
      mapWeight g₂ hg₂ ∘ mapWeight g₁ hg₁ :=
  Cone.funext fun _ _ ↦ rfl

@[simp]
theorem mapWeight_mapWeight {B : BranchComplex.{u}} {M₁ : Type v} {M₂ : Type w} {M₃ : Type*}
    [Zero M₁] [Zero M₂] [Zero M₃] (g₁ : M₁ → M₂) (hg₁ : g₁ 0 = 0)
    (g₂ : M₂ → M₃) (hg₂ : g₂ 0 = 0) (x : B.Cone M₁) :
    mapWeight g₂ hg₂ (mapWeight g₁ hg₁ x) = mapWeight (g₂ ∘ g₁) (by simp [hg₁, hg₂]) x :=
  congrFun (mapWeight_comp g₁ hg₁ g₂ hg₂).symm x

theorem mapWeight_map {B₁ B₂ : BranchComplex.{u}} {M₁ : Type v} {M₂ : Type w}
    [Zero M₁] [Zero M₂] (φ : B₁ ⟶ B₂) (g : M₁ → M₂) (hg : g 0 = 0) (x : B₁.Cone M₁) :
    mapWeight g hg (map φ x) = map φ (mapWeight g hg x) := by
  induction x using Cone.induction
  rfl

/-- An injective zero-preserving map on weights induces an injective map on weighted cones. -/
theorem mapWeight_injective {B : BranchComplex.{u}} {M₁ : Type v} {M₂ : Type w}
    [Zero M₁] [Zero M₂] {g : M₁ → M₂} (hg0 : g 0 = 0) (hg : Function.Injective g) :
    Function.Injective (mapWeight (B := B) g hg0) := by
  intro x y h
  obtain ⟨m, c₁, w₁, hw₁, rfl⟩ := exists_ne_zero x
  obtain ⟨n, c₂, w₂, hw₂, rfl⟩ := exists_ne_zero y
  have hgw₁ : ∀ i, (g ∘ w₁) i ≠ 0 := fun i hi ↦ hw₁ i (hg (hi.trans hg0.symm))
  have hgw₂ : ∀ j, (g ∘ w₂) j ≠ 0 := fun j hj ↦ hw₂ j (hg (hj.trans hg0.symm))
  rw [mapWeight_mk, mapWeight_mk, mk_eq_mk_iff_of_ne_zero hgw₁ hgw₂] at h
  obtain ⟨e, hc, hw⟩ := h
  exact (mk_eq_mk_iff_of_ne_zero hw₁ hw₂).mpr ⟨e, hc, fun i ↦ hg (hw i)⟩

end Functoriality

section Scaling

variable {B : BranchComplex.{u}} {R : Type*} {M : Type v} [Zero M] [SMulZeroClass R M]

/-- Scale every weight vector in `B.Cone M` by `r : R`. -/
instance instSMul : SMul R (B.Cone M) where
  smul r := mapWeight (r • ·) (smul_zero r)

@[simp]
theorem smul_mk (r : R) {n : ℕ} (c : B.cell n) (w : Fin n → M) :
    r • mk c w = mk c (r • w) :=
  (rfl)

@[simp]
theorem map_smul {B₁ B₂ : BranchComplex.{u}} (φ : B₁ ⟶ B₂) (r : R) (x : B₁.Cone M) :
    map φ (r • x) = r • map φ x := by
  induction x using Cone.induction
  rfl

theorem mapWeight_smul {M₂ : Type w} [Zero M₂] [SMulZeroClass R M₂]
    (g : M → M₂) (hg0 : g 0 = 0) (hgs : ∀ (r : R) (m : M), g (r • m) = r • g m)
    (r : R) (x : B.Cone M) :
    mapWeight g hg0 (r • x) = r • mapWeight g hg0 x := by
  induction x using Cone.induction with
  | h c w =>
    simp only [smul_mk, mapWeight_mk]
    congr 1
    exact funext fun i ↦ hgs r (w i)

end Scaling

instance instMulAction {B : BranchComplex.{u}} {R : Type*} {M : Type v}
    [Monoid R] [AddMonoid M] [DistribMulAction R M] : MulAction R (B.Cone M) where
  one_smul x := by induction x using Cone.induction with | h c w => simp
  mul_smul r s x := by induction x using Cone.induction with | h c w => simp [mul_smul]

section TotalWeight

variable {B : BranchComplex.{u}} {M : Type v} [AddCommMonoid M]

/-- The sum of the weights of a cone point, independent of the representative. -/
def totalWeight : B.Cone M → M :=
  lift (fun _ w ↦ ∑ i, w i) fun f _ w ↦
    (Finset.sum_extend_zero_of_injective w f.injective fun _ ↦ Finset.mem_univ _).symm

@[simp]
theorem totalWeight_mk {n : ℕ} (c : B.cell n) (w : Fin n → M) :
    totalWeight (mk c w) = ∑ i, w i :=
  (rfl)

@[simp]
theorem totalWeight_map {B₁ B₂ : BranchComplex.{u}} (φ : B₁ ⟶ B₂) (x : B₁.Cone M) :
    totalWeight (map φ x) = totalWeight x := by
  induction x using Cone.induction
  rfl

@[simp]
theorem totalWeight_smul {R : Type*} [Monoid R] [DistribMulAction R M] (r : R) (x : B.Cone M) :
    totalWeight (r • x) = r • totalWeight x := by
  induction x using Cone.induction with
  | h c w => simp [Finset.smul_sum]

theorem totalWeight_mapWeight {M₂ : Type w} [AddCommMonoid M₂] (g : M →+ M₂) (x : B.Cone M) :
    totalWeight (mapWeight g g.map_zero x) = g (totalWeight x) := by
  induction x using Cone.induction with
  | h c w => simp [map_sum]

/-- When `M` is canonically ordered, a point of `B.Cone M` has total weight zero precisely when
it is a rank-zero vertex. -/
theorem totalWeight_eq_zero_iff [PartialOrder M] [CanonicallyOrderedAdd M]
    (x : B.Cone M) : totalWeight x = 0 ↔ ∃ c₀ : B.cell 0, x = mk c₀ Fin.elim0 := by
  constructor
  · intro hx
    induction x using Cone.induction with
    | h c w =>
      rw [totalWeight_mk] at hx
      have hw : w = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.mp hx) i (Finset.mem_univ i)
      exact ⟨B.restrict (Fin.castLEEmb (Nat.zero_le _)) c, by rw [hw, mk_zero_weights]⟩
  · rintro ⟨c₀, rfl⟩
    simp

end TotalWeight

section Topology

variable {B : BranchComplex.{u}} {M : Type v} [Zero M] [TopologicalSpace M]

/-- The quotient projection presenting `B.Cone M`. -/
def proj : (Σ (n : ℕ) (_ : B.cell n), (Fin n → M)) → B.Cone M :=
  fun p ↦ mk p.2.1 p.2.2

omit [TopologicalSpace M] in
@[simp]
theorem proj_apply (p : Σ (n : ℕ) (_ : B.cell n), (Fin n → M)) :
    proj p = mk p.2.1 p.2.2 := (rfl)

/-- The coinduced quotient topology on `B.Cone M`. -/
instance instTopologicalSpace : TopologicalSpace (B.Cone M) :=
  TopologicalSpace.coinduced (proj (B := B) (M := M)) inferInstance

theorem isQuotientMap_proj : IsQuotientMap (proj (B := B) (M := M)) where
  isCoinducing := ⟨rfl⟩
  surjective := Cone.induction fun c w ↦ ⟨⟨_, c, w⟩, rfl⟩

theorem isOpen_iff {s : Set (B.Cone M)} :
    IsOpen s ↔ ∀ {n : ℕ} (c : B.cell n), IsOpen ((mk c) ⁻¹' s) := by
  rw [← (isQuotientMap_proj (B := B) (M := M)).isCoinducing.isOpen_preimage, isOpen_sigma_iff]
  simp only [isOpen_sigma_iff]
  exact ⟨fun h _ c ↦ h _ c, fun h _ c ↦ h c⟩

theorem isClosed_iff {s : Set (B.Cone M)} :
    IsClosed s ↔ ∀ {n : ℕ} (c : B.cell n), IsClosed ((mk c) ⁻¹' s) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  simp_rw [Set.preimage_compl, isOpen_compl_iff]

theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : B.Cone M → Z} :
    Continuous f ↔ ∀ {n : ℕ} (c : B.cell n), Continuous (fun w ↦ f (mk c w)) := by
  rw [(isQuotientMap_proj (B := B) (M := M)).continuous_iff, continuous_sigma_iff]
  simp only [continuous_sigma_iff]
  exact ⟨fun h _ c ↦ h _ c, fun h _ c ↦ h c⟩

@[continuity, fun_prop]
theorem continuous_mk {n : ℕ} (c : B.cell n) : Continuous (mk (M := M) c) :=
  continuous_iff.mp continuous_id c

@[continuity, fun_prop]
theorem continuous_map {B₁ B₂ : BranchComplex.{u}} (φ : B₁ ⟶ B₂) :
    Continuous (map (M := M) φ) :=
  continuous_iff.mpr fun c ↦ continuous_mk (φ.app (op ⟨_⟩) c)

@[continuity, fun_prop]
theorem continuous_mapWeight {M₂ : Type w} [Zero M₂] [TopologicalSpace M₂]
    {g : M → M₂} (hg0 : g 0 = 0) (hg : Continuous g) :
    Continuous (mapWeight (B := B) g hg0) :=
  continuous_iff.mpr fun c ↦
    (continuous_mk c).comp (continuous_pi fun i ↦ hg.comp (continuous_apply i))

instance instContinuousSMul {R : Type*} [TopologicalSpace R] [LocallyCompactSpace R]
    [SMulZeroClass R M] [ContinuousSMul R M] : ContinuousSMul R (B.Cone M) where
  continuous_smul := by
    apply (isQuotientMap_proj (B := B) (M := M)).continuous_lift_prod_right
    let hAssoc : (Σ (n : ℕ) (_ : B.cell n), (Fin n → M)) ≃ₜ
        Σ (p : Σ n : ℕ, B.cell n), (Fin p.1 → M) :=
      { toEquiv := (Equiv.sigmaAssoc (fun (n : ℕ) (_ : B.cell n) ↦ Fin n → M)).symm
        continuous_toFun := continuous_sigma_iff.mpr fun n ↦
          continuous_sigma_iff.mpr fun c ↦
            continuous_sigmaMk (σ := fun p : Σ n : ℕ, B.cell n ↦ Fin p.1 → M) (i := ⟨n, c⟩)
        continuous_invFun := continuous_sigma_iff.mpr fun ⟨n, c⟩ ↦
          (continuous_sigmaMk (σ := fun n : ℕ ↦ Σ _ : B.cell n, Fin n → M) (i := n)).comp
            (continuous_sigmaMk (σ := fun _ : B.cell n ↦ Fin n → M) (i := c)) }
    let hq : ((Σ (n : ℕ) (_ : B.cell n), (Fin n → M)) × R) ≃ₜ
        Σ (p : Σ n : ℕ, B.cell n), (Fin p.1 → M) × R :=
      (hAssoc.prodCongr (Homeomorph.refl R)).trans Homeomorph.sigmaProdDistrib
    have hswap : Continuous ((fun p : (Σ (n : ℕ) (_ : B.cell n), (Fin n → M)) × R ↦
        p.2 • proj p.1) ∘ hq.symm) := by
      rw [continuous_sigma_iff]
      intro ⟨n, c⟩
      exact (continuous_mk c).comp (continuous_snd.smul continuous_fst)
    exact (hq.symm.isQuotientMap.continuous_iff.mpr hswap).comp continuous_swap

end Topology

@[continuity, fun_prop]
theorem continuous_totalWeight {B : BranchComplex.{u}} {M : Type v}
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] :
    Continuous (totalWeight (B := B) (M := M)) :=
  continuous_iff.mpr fun _ ↦ by
    simpa only [totalWeight_mk] using continuous_finsetSum _ fun i _ ↦ continuous_apply i

end Cone

/-- The **cone complex** `Σ(B)` of a branch complex `B`, defined as the coend of
`J ↦ B(J) × ℝ≥0^J`. -/
abbrev ConeComplex (B : BranchComplex.{u}) : Type u := B.Cone ℝ≥0

/-- The **integral points** `Σ(B)(ℤ)` of a branch complex `B`, defined as the coend of
`J ↦ B(J) × ℕ^J`. -/
abbrev IntegralPoints (B : BranchComplex.{u}) : Type u := B.Cone ℕ

/-- The canonical inclusion `Σ(B)(ℤ) ↪ Σ(B)` of integral points into the cone complex. -/
noncomputable def integralPointsToConeComplex (B : BranchComplex.{u}) :
    B.IntegralPoints → B.ConeComplex :=
  Cone.mapWeight Nat.cast Nat.cast_zero

@[simp]
theorem integralPointsToConeComplex_mk (B : BranchComplex.{u}) {n : ℕ} (c : B.cell n)
    (w : Fin n → ℕ) :
    B.integralPointsToConeComplex (Cone.mk c w) = Cone.mk c (Nat.cast ∘ w) :=
  (rfl)

/-- The inclusion of integral points is injective. -/
theorem integralPointsToConeComplex_injective (B : BranchComplex.{u}) :
    Function.Injective B.integralPointsToConeComplex :=
  Cone.mapWeight_injective Nat.cast_zero Nat.cast_injective

/-- The inclusion commutes with maps of branch complexes. -/
theorem integralPointsToConeComplex_map {B₁ B₂ : BranchComplex.{u}} (φ : B₁ ⟶ B₂)
    (x : B₁.IntegralPoints) :
    B₂.integralPointsToConeComplex (Cone.map φ x) = Cone.map φ (B₁.integralPointsToConeComplex x) :=
  Cone.mapWeight_map φ Nat.cast Nat.cast_zero x

/-- The inclusion respects natural-number scaling. -/
theorem integralPointsToConeComplex_smul (B : BranchComplex.{u}) (k : ℕ) (x : B.IntegralPoints) :
    B.integralPointsToConeComplex (k • x) = (k : ℝ≥0) • B.integralPointsToConeComplex x := by
  induction x using Cone.induction with
  | h c w =>
    simp only [Cone.smul_mk, integralPointsToConeComplex_mk]
    congr 1
    exact funext fun i ↦ Nat.cast_mul k (w i)

/-- Each point has a representative with strictly positive weights. -/
theorem Cone.exists_pos {B : BranchComplex.{u}} {M : Type v} [PartialOrder M] [Zero M]
    [IsBotZeroClass M] (x : B.Cone M) :
    ∃ (n : ℕ) (c : B.cell n) (w : Fin n → M), (∀ i, 0 < w i) ∧ x = Cone.mk c w := by
  obtain ⟨n, c, w, hw, rfl⟩ := Cone.exists_ne_zero x
  exact ⟨n, c, w, fun i ↦ pos_iff_ne_zero.mpr (hw i), rfl⟩

section Examples

/-- Every weighted cone of the empty-divisor model consists of one point. -/
theorem nonempty_unique_cone_emptyDivisor (M : Type v) [Zero M] :
    Nonempty (Unique (emptyDivisor.{u}.Cone M)) :=
  haveI : Subsingleton (emptyDivisor.{u}.Cone M) :=
    Cone.subsingleton_of_isEmpty_succ fun n ↦ isEmpty_truncatedUnit_cell 0 (n + 1) (Nat.succ_pos n)
  ⟨⟨⟨Cone.mk (truncatedUnitCell 0 0 le_rfl) Fin.elim0⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩
private theorem smoothConnectedDivisor_eq_mk_one {M : Type v} [AddCommMonoid M]
    (x : smoothConnectedDivisor.{u}.Cone M) :
    x = Cone.mk (truncatedUnitCell 1 1 le_rfl) (fun _ ↦ x.totalWeight) := by
  induction x using Cone.induction with
  | @h n c w =>
    match n with
    | 0 =>
      have hc0 := Subsingleton.elim c
        (smoothConnectedDivisor.{u}.restrict (Fin.castLEEmb (Nat.zero_le 1))
          (truncatedUnitCell 1 1 le_rfl))
      have hw0 : w = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      have hz := Cone.mk_zero_weights (B := smoothConnectedDivisor.{u}) (M := M)
        (truncatedUnitCell 1 1 le_rfl)
      subst hw0
      rw [hc0, ← hz]
      simp [Pi.zero_def]
    | 1 =>
      rw [Subsingleton.elim c (truncatedUnitCell 1 1 le_rfl)]
      congr 1
      funext i
      fin_cases i
      simp
    | k + 2 => exact ((isEmpty_truncatedUnit_cell 1 (k + 2) (by omega)).false c).elim

/-- Total weight identifies the cone of the smooth connected divisor model with its weights. -/
noncomputable def smoothConnectedDivisorConeEquiv (M : Type v) [AddCommMonoid M] :
    smoothConnectedDivisor.{u}.Cone M ≃ M where
  toFun := Cone.totalWeight
  invFun r := Cone.mk (truncatedUnitCell 1 1 le_rfl) (fun _ ↦ r)
  left_inv x := (smoothConnectedDivisor_eq_mk_one x).symm
  right_inv r := by simp

/-- The total weight equivalence is a homeomorphism for continuous addition. -/
noncomputable def smoothConnectedDivisorConeHomeomorph (M : Type v) [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] : smoothConnectedDivisor.{u}.Cone M ≃ₜ M where
  toEquiv := smoothConnectedDivisorConeEquiv M
  continuous_toFun := Cone.continuous_totalWeight
  continuous_invFun :=
    (Cone.continuous_mk (truncatedUnitCell 1 1 le_rfl)).comp (continuous_pi fun _ ↦ continuous_id)
theorem mk_foldedEdge_swap {M : Type v} [Zero M] (w : Fin 2 → M) :
    Cone.mk (truncatedUnitCell.{u} 2 2 le_rfl) (w ∘ Equiv.swap 0 1) =
      Cone.mk (truncatedUnitCell.{u} 2 2 le_rfl) w := by
  have h := Cone.mk_perm (Equiv.swap 0 1) (truncatedUnitCell.{u} 2 2 le_rfl) w
  have hc : (foldedEdge.{u}.restrict (Equiv.swap (0 : Fin 2) 1).toEmbedding
      (truncatedUnitCell.{u} 2 2 le_rfl)) = truncatedUnitCell.{u} 2 2 le_rfl :=
    Subsingleton.elim _ _
  rwa [hc] at h

/-- The folded quadrant is not collapsed to a ray: `(1, 3)` and `(2, 2)` are distinct integral
points of `foldedEdge`. -/
theorem foldedEdge_integralPoints_ne :
    Cone.mk (B := foldedEdge.{u}) (M := ℕ) (truncatedUnitCell 2 2 le_rfl) ![1, 3] ≠
      Cone.mk (B := foldedEdge.{u}) (M := ℕ) (truncatedUnitCell 2 2 le_rfl) ![2, 2] := by
  intro h
  have hw₁ : ∀ i : Fin 2, (![1, 3] : Fin 2 → ℕ) i ≠ 0 := by intro i; fin_cases i <;> decide
  have hw₂ : ∀ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i ≠ 0 := by intro i; fin_cases i <;> decide
  obtain ⟨σ, -, hσ⟩ := (Cone.mk_eq_mk_self_iff_mem_stabilizer hw₁ hw₂).mp h
  have h0 := hσ 0
  have hval : (![2, 2] : Fin 2 → ℕ) (σ 0) = 2 := by
    generalize σ 0 = j
    fin_cases j <;> rfl
  rw [hval] at h0
  simp at h0

end Examples

end TauCeti.BranchComplex
