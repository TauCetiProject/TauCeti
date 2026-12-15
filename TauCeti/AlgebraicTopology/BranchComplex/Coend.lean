/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Order.IsBotOne
public import Mathlib.CategoryTheory.Limits.Types.End
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.CompactOpen
public import TauCeti.AlgebraicTopology.BranchComplex.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Constructions
import TauCeti.Logic.Function.Extend

/-!
# Coends and weighted realizations of branch complexes

Given a branch complex `B : TauCeti.BranchComplex` and a covariant coefficient functor
`W : TauCeti.BranchComplex.FinInj ⥤ Type v` on the category of finite sets `Fin n` and injections,
`TauCeti.BranchComplex.Coend B W` constructs the coend `∫^n B.cell n × W.obj ⟨n⟩` using
`CategoryTheory.Limits.Types.coend`. When each `W.obj ⟨n⟩` carries a topology, `Coend B W` carries
the quotient topology coinduced from the disjoint union `Σ (n : ℕ) (_ : B.cell n), W.obj ⟨n⟩`
indexed by all cells (`Coend.instTopologicalSpace`), with continuous descent (`Coend.desc`) and
extensionality (`Coend.hom_ext`, `Coend.continuousMap_ext`).

Specializing `W` to `weightFunctor M` (`n ↦ (Fin n → M)` with zero extension along injections)
gives `TauCeti.BranchComplex.WeightedQuot B M` for any `[Zero M]`, together with:

* its **normal form theorem** (`WeightedQuot.exists_ne_zero_rep`,
  `WeightedQuot.ι_eq_iff_of_ne_zero`);
* its **vertex API** (`WeightedQuot.vertex`, `WeightedQuot.vertex_inj`, `WeightedQuot.ι_zero`);
* **coefficient maps** (`WeightedQuot.mapCoeff`) along zero-preserving maps `M₁ → M₂`;
* **scalar actions** (`SMul`, `MulAction`, `ContinuousSMul`, `WeightedQuot.smul_ι`,
  `WeightedQuot.map_smul`, `WeightedQuot.zero_smul_ι`) shared across both `ConeComplex`
  (`M = NNReal`) and `IntegralPoints` (`M = ℕ`).

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.4).
* T. de Fernex, J. Kollár, C. Xu, *The dual complex of singularities*, arXiv:1212.1675, Def. 8.
* P. Hacking, S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, Def. 3-8.
* M. Chan, S. Galatius, S. Payne, *Tropical curves, graph complexes, and top weight cohomology of
  ℳ_g*, J. Amer. Math. Soc. 34 (2021), 565–594, §3.2.
-/

public section

open CategoryTheory Opposite TopologicalSpace Topology

namespace TauCeti.BranchComplex

private def coendBifunctor (B : BranchComplex.{u}) (W : FinInj ⥤ Type v) :
    FinInjᵒᵖ ⥤ FinInj ⥤ Type (max u v) :=
  CategoryTheory.Functor.curryObj
    { obj := fun p ↦ B.obj p.1 × W.obj p.2
      map := fun f ↦ TypeCat.ofHom (Prod.map (B.map f.1) (W.map f.2))
      map_id := fun x ↦ TypeCat.homEquiv.injective (funext fun p ↦ by
        -- Evaluate the bundled product map so functoriality applies to its two components.
        change (B.map (𝟙 x.1) p.1, W.map (𝟙 x.2) p.2) = p
        simp)
      map_comp := fun f g ↦ TypeCat.homEquiv.injective (funext fun p ↦ by
        -- Evaluate composition componentwise in the product category and in types.
        change (B.map (f.1 ≫ g.1) p.1, W.map (f.2 ≫ g.2) p.2) =
          (B.map g.1 (B.map f.1 p.1), W.map g.2 (W.map f.2 p.2))
        simp) }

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
    ι B W m (B.restrict f c) w = ι B W n c (W.map (X := ⟨m⟩) (Y := ⟨n⟩) f w) := by
  have h := CategoryTheory.Limits.Types.coend.condition (F := B.coendBifunctor W)
    (j := ⟨m⟩) (j' := ⟨n⟩) f
  have h' := types_congr_hom h (c, w)
  -- Currying inserts an identity in the coefficient and cell factors, respectively.
  change ι B W m (B.restrict f c) (W.map (𝟙 (⟨m⟩ : FinInj)) w) =
    ι B W n (B.map (𝟙 (op (⟨n⟩ : FinInj))) c) (W.map (X := ⟨m⟩) (Y := ⟨n⟩) f w) at h'
  simpa only [CategoryTheory.Functor.map_id, types_id_apply] using h'

/-- Every element of `Coend B W` is in the image of some `ι B W n c w`. -/
theorem ι_jointly_surjective (p : Coend B W) : ∃ n c w, ι B W n c w = p := by
  induction p using Quot.ind with
  | mk x => exact ⟨x.1.len, x.2.1, x.2.2, rfl⟩

/-- Universal property of `Coend B W` on sets. -/
def lift {Z : Sort*} (g : ∀ n, B.cell n → W.obj ⟨n⟩ → Z)
    (hg : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (c : B.cell n) (w : W.obj ⟨m⟩),
      g m (B.restrict f c) w = g n c (W.map (X := ⟨m⟩) (Y := ⟨n⟩) f w)) :
    Coend B W → Z :=
  Quot.lift (fun x ↦ g x.1.len x.2.1 x.2.2) fun _ _ h ↦ by
    cases h with
    | @mk a b f x =>
      -- Each coend leg keeps one factor via the identity of the corresponding functor.
      change g a.len (B.restrict f x.1) (W.map (𝟙 a) x.2) =
        g b.len (B.map (𝟙 (op b)) x.1) (W.map f x.2)
      simpa only [CategoryTheory.Functor.map_id, types_id_apply] using hg f x.1 x.2

/-- Evaluating `Coend.lift` on a generator `ι B W n c w`. -/
@[simp]
theorem lift_ι {Z : Sort*} (g : ∀ n, B.cell n → W.obj ⟨n⟩ → Z)
    (hg : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (c : B.cell n) (w : W.obj ⟨m⟩),
      g m (B.restrict f c) w = g n c (W.map (X := ⟨m⟩) (Y := ⟨n⟩) f w))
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
def map {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} (φ : Hom B₁ B₂) :
    Coend B₁ W → Coend B₂ W :=
  lift B₁ W (fun n c w ↦ ι B₂ W n (φ.toFun c) w) fun _ _ f c w ↦ by simp

/-- `Coend.map` acts on generators by pushing forward the cell. -/
@[simp]
theorem map_ι {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} (φ : Hom B₁ B₂)
    (n : ℕ) (c : B₁.cell n) (w : W.obj ⟨n⟩) :
    map φ (ι B₁ W n c w) = ι B₂ W n (φ.toFun c) w := by
  rfl

/-- `Coend.map` preserves the identity morphism. -/
@[simp]
theorem map_id (B : BranchComplex.{u₁}) (W : FinInj ⥤ Type v) :
    map (W := W) (Hom.id B) = id :=
  hom_ext B W fun _ _ _ ↦ by simp

/-- `Coend.map` respects composition of morphisms. -/
@[simp]
theorem map_comp {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} {B₃ : BranchComplex.{u₃}}
    (ψ : Hom B₂ B₃) (φ : Hom B₁ B₂) (p : Coend B₁ W) :
    map (W := W) (ψ.comp φ) p = map (W := W) ψ (map (W := W) φ p) := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B₁ W p
  simp

/-- Map of coends induced by a natural family of coefficient maps `W₁ → W₂`. -/
def mapCoeff (B : BranchComplex.{u}) {W₁ : FinInj ⥤ Type v} {W₂ : FinInj ⥤ Type w}
    (η : ∀ n, W₁.obj ⟨n⟩ → W₂.obj ⟨n⟩)
    (hη : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (x : W₁.obj ⟨m⟩),
      η n (W₁.map (X := ⟨m⟩) (Y := ⟨n⟩) f x) = W₂.map (X := ⟨m⟩) (Y := ⟨n⟩) f (η m x)) :
    Coend B W₁ → Coend B W₂ :=
  lift B W₁ (fun n c x ↦ ι B W₂ n c (η n x)) fun _ _ f c x ↦ by
    rw [ι_map, hη]

/-- Evaluating `Coend.mapCoeff` on a generator. -/
@[simp]
theorem mapCoeff_ι (B : BranchComplex.{u}) {W₁ : FinInj ⥤ Type v} {W₂ : FinInj ⥤ Type w}
    (η : ∀ n, W₁.obj ⟨n⟩ → W₂.obj ⟨n⟩)
    (hη : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (x : W₁.obj ⟨m⟩),
      η n (W₁.map (X := ⟨m⟩) (Y := ⟨n⟩) f x) = W₂.map (X := ⟨m⟩) (Y := ⟨n⟩) f (η m x))
    (n : ℕ) (c : B.cell n) (x : W₁.obj ⟨n⟩) :
    mapCoeff B η hη (ι B W₁ n c x) = ι B W₂ n c (η n x) := by
  rfl

/-- `Coend.map` commutes with `Coend.mapCoeff`. -/
theorem map_mapCoeff {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} (φ : Hom B₁ B₂)
    {W₁ : FinInj ⥤ Type v} {W₂ : FinInj ⥤ Type w}
    (η : ∀ n, W₁.obj ⟨n⟩ → W₂.obj ⟨n⟩)
    (hη : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (x : W₁.obj ⟨m⟩),
      η n (W₁.map (X := ⟨m⟩) (Y := ⟨n⟩) f x) = W₂.map (X := ⟨m⟩) (Y := ⟨n⟩) f (η m x))
    (p : Coend B₁ W₁) :
    map φ (mapCoeff B₁ η hη p) = mapCoeff B₂ η hη (map φ p) := by
  obtain ⟨n, c, x, rfl⟩ := ι_jointly_surjective B₁ W₁ p
  simp only [mapCoeff_ι, map_ι]

variable (B W)

/-- Quotient topology on `Coend B W` coinduced from the disjoint union
`Σ (n : ℕ) (_ : B.cell n), W.obj ⟨n⟩` of coefficient spaces indexed by all cells. -/
instance instTopologicalSpace [∀ m : FinInj, TopologicalSpace (W.obj m)] :
    TopologicalSpace (Coend B W) :=
  coinduced (fun x : Σ (n : ℕ) (_ : B.cell n), W.obj ⟨n⟩ ↦ ι B W x.1 x.2.1 x.2.2) inferInstance

/-- The canonical map from the disjoint union of coefficient spaces indexed by cells to
`Coend B W` is a quotient map. -/
theorem isQuotientMap_sigma [∀ m : FinInj, TopologicalSpace (W.obj m)] :
    IsQuotientMap (fun x : Σ (n : ℕ) (_ : B.cell n), W.obj ⟨n⟩ ↦ ι B W x.1 x.2.1 x.2.2) :=
  { isCoinducing := ⟨rfl⟩
    surjective := fun p ↦ by
      obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B W p
      exact ⟨⟨n, c, w⟩, rfl⟩ }

/-- A subset of `Coend B W` is open iff its preimage on every cell chart is open. -/
theorem isOpen_iff [∀ m : FinInj, TopologicalSpace (W.obj m)] {s : Set (Coend B W)} :
    IsOpen s ↔ ∀ n (c : B.cell n), IsOpen (ι B W n c ⁻¹' s) := by
  rw [← (isQuotientMap_sigma B W).isOpen_preimage, isOpen_sigma_iff]
  exact ⟨fun h n c ↦ (isOpen_sigma_iff.mp (h n)) c, fun h n ↦ isOpen_sigma_iff.mpr fun c ↦ h n c⟩

/-- A map out of `Coend B W` is continuous iff its restriction to every cell chart is
continuous. -/
theorem continuous_iff [∀ m : FinInj, TopologicalSpace (W.obj m)] {Z : Type*}
    [TopologicalSpace Z] {g : Coend B W → Z} :
    Continuous g ↔ ∀ n (c : B.cell n), Continuous (g ∘ ι B W n c) := by
  rw [(isQuotientMap_sigma B W).continuous_iff, continuous_sigma_iff]
  exact ⟨fun h n c ↦ (continuous_sigma_iff.mp (h n)) c,
    fun h n ↦ continuous_sigma_iff.mpr fun c ↦ h n c⟩

/-- Each cell chart `ι B W n c` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ι [∀ m : FinInj, TopologicalSpace (W.obj m)] (n : ℕ) (c : B.cell n) :
    Continuous (ι B W n c) :=
  (continuous_iff B W).mp continuous_id n c

/-- A map out of an open subset of a coend is continuous iff it is continuous on the
preimage of that subset in every cell chart. -/
theorem continuous_restrictPreimage_iff [∀ m : FinInj, TopologicalSpace (W.obj m)]
    {Z : Type*} [TopologicalSpace Z] {s : Set (Coend B W)} (hs : IsOpen s) {g : s → Z} :
    Continuous g ↔ ∀ n (c : B.cell n), Continuous (g ∘ s.restrictPreimage (ι B W n c)) := by
  refine ⟨fun h n c ↦ h.comp (continuous_ι B W n c).restrictPreimage, ?_⟩
  intro h
  rw [continuous_def]
  intro t ht
  rw [hs.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, isOpen_iff B W]
  intro n c
  rw [← Set.image_val_preimage_restrictPreimage, ← Set.preimage_comp]
  exact (hs.preimage (continuous_ι B W n c)).isOpenMap_subtypeVal _
    ((h n c).isOpen_preimage t ht)

/-- Universal property of `Coend B W` for continuous maps. -/
def desc [∀ m : FinInj, TopologicalSpace (W.obj m)] {Z : Type*} [TopologicalSpace Z]
    (g : ∀ n (_ : B.cell n), C(W.obj ⟨n⟩, Z))
    (hg : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (c : B.cell n) (w : W.obj ⟨m⟩),
      g m (B.restrict f c) w = g n c (W.map (X := ⟨m⟩) (Y := ⟨n⟩) f w)) :
    C(Coend B W, Z) where
  toFun := lift B W (fun n c w ↦ g n c w) hg
  continuous_toFun := (continuous_iff B W).mpr fun n c ↦ (g n c).continuous

/-- Evaluating `Coend.desc` on a generator `ι B W n c w`. -/
@[simp]
theorem desc_ι [∀ m : FinInj, TopologicalSpace (W.obj m)] {Z : Type*} [TopologicalSpace Z]
    (g : ∀ n (_ : B.cell n), C(W.obj ⟨n⟩, Z))
    (hg : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (c : B.cell n) (w : W.obj ⟨m⟩),
      g m (B.restrict f c) w = g n c (W.map (X := ⟨m⟩) (Y := ⟨n⟩) f w))
    (n : ℕ) (c : B.cell n) (w : W.obj ⟨n⟩) :
    desc B W g hg (ι B W n c w) = g n c w := by
  rfl

/-- Extensionality for bundled continuous maps out of `Coend B W`. -/
theorem continuousMap_ext [∀ m : FinInj, TopologicalSpace (W.obj m)] {Z : Type*}
    [TopologicalSpace Z] {f g : C(Coend B W, Z)}
    (h : ∀ n (c : B.cell n) (w : W.obj ⟨n⟩), f (ι B W n c w) = g (ι B W n c w)) :
    f = g :=
  DFunLike.coe_injective (hom_ext B W h)

/-- Functoriality `Coend.map φ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_map [∀ m : FinInj, TopologicalSpace (W.obj m)]
    {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} (φ : Hom B₁ B₂) :
    Continuous (map (W := W) φ) :=
  (continuous_iff B₁ W).mpr fun n c ↦ continuous_ι B₂ W n (φ.toFun c)

/-- `Coend.mapCoeff` is continuous whenever each component `η n` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mapCoeff {W₁ : FinInj ⥤ Type v} {W₂ : FinInj ⥤ Type w}
    [∀ m : FinInj, TopologicalSpace (W₁.obj m)] [∀ m : FinInj, TopologicalSpace (W₂.obj m)]
    (η : ∀ n, W₁.obj ⟨n⟩ → W₂.obj ⟨n⟩)
    (hη_cont : ∀ n, Continuous (η n))
    (hη : ∀ ⦃m n : ℕ⦄ (f : Fin m ↪ Fin n) (x : W₁.obj ⟨m⟩),
      η n (W₁.map (X := ⟨m⟩) (Y := ⟨n⟩) f x) = W₂.map (X := ⟨m⟩) (Y := ⟨n⟩) f (η m x)) :
    Continuous (mapCoeff B η hη) :=
  (continuous_iff B W₁).mpr fun n c ↦ (continuous_ι B W₂ n c).comp (hη_cont n)

end Coend

/-- The covariant functor `Fin n ↦ (Fin n → M)` extending weight vectors by `0` along
injections. -/
noncomputable abbrev weightFunctor (M : Type v) [Zero M] : FinInj ⥤ Type v where
  obj m := Fin m.len → M
  map {X Y} (f : Fin X.len ↪ Fin Y.len) := TypeCat.ofHom fun w ↦ Function.extend (f : _ → _) w 0
  map_id _ := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun w ↦ funext fun j ↦
    Function.injective_id.extend_apply w 0 j))
  map_comp {X Y Z} (f : Fin X.len ↪ Fin Y.len) (g : Fin Y.len ↪ Fin Z.len) :=
    TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun w ↦ funext fun j ↦
      congrFun (Function.Injective.extend_comp f.injective g.injective w (0 : Fin Z.len → M)) j))

/-- The weight functor extends a weight vector by zero along an injection. -/
@[simp↓]
theorem weightFunctor_map_apply {M : Type v} [Zero M] {m n : ℕ} (f : Fin m ↪ Fin n)
    (w : Fin m → M) :
    (weightFunctor M).map (X := ⟨m⟩) (Y := ⟨n⟩) f w = Function.extend f w 0 := (rfl)

/-- The weighted coend `∫^n B.cell n × (Fin n → M)` modulo extending weights by `0` along
injections `Fin m ↪ Fin n`. -/
abbrev WeightedQuot (B : BranchComplex.{u}) (M : Type v) [Zero M] : Type (max u v) :=
  Coend B (weightFunctor M)

namespace WeightedQuot

variable (B : BranchComplex.{u}) (M : Type v) [Zero M]

/-- The canonical map from `B.cell n × (Fin n → M)` into `WeightedQuot B M`. -/
noncomputable abbrev ι (n : ℕ) (c : B.cell n) (w : Fin n → M) : WeightedQuot B M :=
  Coend.ι B (weightFunctor M) n c w

/-- The `0`-cell point in `WeightedQuot B M` attached to `c : B.cell 0`. -/
noncomputable def vertex (c : B.cell 0) : WeightedQuot B M := ι B M 0 c Fin.elim0

/-- Identifying a restricted cell and its zero-extended weight along `Fin m ↪ Fin n`. -/
theorem ι_map {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) (w : Fin m → M) :
    ι B M m (B.restrict f c) w = ι B M n c (Function.extend f w 0) :=
  Coend.ι_map B (weightFunctor M) f c w

/-- Every point of `WeightedQuot B M` lies in the image of some `ι B M n c w`. -/
theorem ι_jointly_surjective (p : WeightedQuot B M) : ∃ n c w, ι B M n c w = p :=
  Coend.ι_jointly_surjective B (weightFunctor M) p

private def supportSetoid :
    Setoid (Σ (n : ℕ) (_ : B.cell n), {w : Fin n → M // ∀ i, w i ≠ 0}) where
  r x y := ∃ e : Fin x.1 ≃ Fin y.1,
    B.restrict e.toEmbedding y.2.1 = x.2.1 ∧ y.2.2.val ∘ e = x.2.2.val
  iseqv :=
    ⟨fun x ↦ ⟨Equiv.refl _, B.restrict_id _, rfl⟩,
     by
      rintro x y ⟨e, hc, hw⟩
      refine ⟨e.symm, hc ▸ restrict_equiv_symm_restrict_equiv e y.2.1, ?_⟩
      ext j; simpa using (congrFun hw (e.symm j)).symm,
     by
      rintro x y z ⟨e₁, hc₁, hw₁⟩ ⟨e₂, hc₂, hw₂⟩
      refine ⟨e₁.trans e₂, ?_, ?_⟩
      · rw [Equiv.trans_toEmbedding, B.restrict_comp, hc₂, hc₁]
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
  ((supportFinset M w).orderIsoOfFin rfl).toEquiv

private theorem supportEmb_apply_supportEquiv_symm {n : ℕ} (w : Fin n → M)
    (x : supportFinset M w) :
    supportEmb M w ((supportEquiv M w).symm x) = x.val := by
  -- The order embedding is the order isomorphism followed by subtype inclusion.
  change ((supportFinset M w).orderIsoOfFin rfl
    ((supportFinset M w).orderIsoOfFin rfl |>.symm x)).val = _
  simp

private noncomputable def supportReduce (x : Σ (n : ℕ) (_ : B.cell n), (Fin n → M)) :
    Quot (supportSetoid B M) :=
  Quot.mk _ ⟨(supportFinset M x.2.2).card, B.restrict (supportEmb M x.2.2) x.2.1,
    ⟨x.2.2 ∘ supportEmb M x.2.2, fun i ↦
      (mem_supportFinset M x.2.2 _).mp ((supportFinset M x.2.2).orderEmbOfFin_mem rfl i)⟩⟩

private theorem supportReduce_rel {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) (w : Fin m → M) :
    supportReduce B M ⟨m, B.restrict f c, w⟩ = supportReduce B M ⟨n, c, Function.extend f w 0⟩ := by
  have hS₂ : (↑(supportFinset M (Function.extend f w 0)) : Set (Fin n)) =
      f '' ↑(supportFinset M w) := by
    simpa only [supportFinset, Finset.coe_filter_univ, Function.support] using
      (Function.support_extend_zero (g := w) f.injective)
  let φ : supportFinset M w ≃ supportFinset M (Function.extend f w 0) :=
    (Equiv.Set.image f (↑(supportFinset M w)) f.injective).trans (Set.equivOfEq hS₂.symm)
  let σ : Fin (supportFinset M w).card ≃ Fin (supportFinset M (Function.extend f w 0)).card :=
    ((supportEquiv M w).trans φ).trans (supportEquiv M (Function.extend f w 0)).symm
  have hσ : σ.toEmbedding.trans (supportEmb M (Function.extend f w 0)) =
      (supportEmb M w).trans f := by
    refine DFunLike.ext _ _ fun k ↦ ?_
    have hφ : ∀ x : supportFinset M w, (φ x).val = f x.val := fun _ ↦ rfl
    exact (supportEmb_apply_supportEquiv_symm M _ (φ (supportEquiv M w k))).trans
      ((hφ _).trans (congrArg f (Finset.coe_orderIsoOfFin_apply _ _ k)))
  refine Quot.sound ⟨σ, ?_, ?_⟩
  · dsimp only [supportReduce]
    rw [← B.restrict_comp, hσ, B.restrict_comp]
  · ext k
    have hk : supportEmb M (Function.extend f w 0) (σ k) = f (supportEmb M w k) :=
      congrFun (congrArg DFunLike.coe hσ) k
    simp [Function.comp_apply, hk, f.injective.extend_apply]

private noncomputable def toSupportQuot : WeightedQuot B M → Quot (supportSetoid B M) :=
  Coend.lift B (weightFunctor M) (fun n c w ↦ supportReduce B M ⟨n, c, w⟩)
    fun _ _ f c w ↦ supportReduce_rel B M f c w

private theorem toSupportQuot_ι (n : ℕ) (c : B.cell n) (w : Fin n → M) :
    toSupportQuot B M (ι B M n c w) = supportReduce B M ⟨n, c, w⟩ := by
  simp only [toSupportQuot, Coend.lift_ι]

/-- Every point of `WeightedQuot B M` has a representative whose weights are all nonzero. -/
theorem exists_ne_zero_rep (p : WeightedQuot B M) :
    ∃ n c w, (∀ i, w i ≠ 0) ∧ ι B M n c w = p := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B M p
  let S := supportFinset M w; let e := supportEmb M w
  refine ⟨S.card, B.restrict e c, w ∘ e,
    fun i ↦ (mem_supportFinset M w _).mp (S.orderEmbOfFin_mem rfl i), ?_⟩
  rw [ι_map]
  congr 1
  refine Function.extend_comp_eq_of_forall_notMem_range fun j hj ↦ ?_
  have hr : Set.range e = (S : Set (Fin n)) := S.range_orderEmbOfFin rfl
  rw [hr] at hj
  exact not_not.mp (fun h ↦ hj ((mem_supportFinset M w j).mpr h))

private theorem toSupportQuot_ι_of_ne_zero {n : ℕ} (c : B.cell n) {w : Fin n → M}
    (hw : ∀ i, w i ≠ 0) : toSupportQuot B M (ι B M n c w) = Quot.mk _ ⟨n, c, ⟨w, hw⟩⟩ := by
  rw [toSupportQuot_ι]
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
      ∃ e : Fin n₁ ≃ Fin n₂, B.restrict e.toEmbedding c₂ = c₁ ∧ w₂ ∘ e = w₁ := by
  constructor
  · intro h
    have hq := congrArg (toSupportQuot B M) h
    rw [toSupportQuot_ι_of_ne_zero B M c₁ hw₁, toSupportQuot_ι_of_ne_zero B M c₂ hw₂] at hq
    exact Quotient.exact (s := supportSetoid B M) hq
  · rintro ⟨e, rfl, rfl⟩; rw [ι_map]; congr 1; ext j; simp

/-- Every point has a representative whose weights are all strictly positive. -/
theorem exists_pos_rep [PartialOrder M] [IsBotZeroClass M] (p : WeightedQuot B M) :
    ∃ n c w, (∀ i, 0 < w i) ∧ ι B M n c w = p := by
  simpa only [pos_iff_ne_zero] using exists_ne_zero_rep B M p

/-- Two strictly positive representatives agree iff a coordinate bijection preserves the cell and
weights. -/
theorem ι_eq_iff_of_pos [Preorder M] {n₁ n₂ : ℕ} {c₁ : B.cell n₁} {c₂ : B.cell n₂}
    {w₁ : Fin n₁ → M} {w₂ : Fin n₂ → M} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ j, 0 < w₂ j) :
    ι B M n₁ c₁ w₁ = ι B M n₂ c₂ w₂ ↔
      ∃ e : Fin n₁ ≃ Fin n₂, B.restrict e.toEmbedding c₂ = c₁ ∧ w₂ ∘ e = w₁ :=
  ι_eq_iff_of_ne_zero B M (fun i ↦ (hw₁ i).ne') (fun j ↦ (hw₂ j).ne')

/-- A vertex is the chart representative at rank zero. -/
theorem vertex_def (c : B.cell 0) : vertex B M c = ι B M 0 c Fin.elim0 := (rfl)

/-- Distinct `0`-cells determine distinct vertices in `WeightedQuot B M`. -/
theorem vertex_injective : Function.Injective (vertex B M) := by
  intro c₁ c₂ h
  obtain ⟨e, hc, _⟩ := (ι_eq_iff_of_ne_zero B M
    (w₁ := Fin.elim0) (w₂ := Fin.elim0) (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j)).mp h
  have he : e = Equiv.refl (Fin 0) := Subsingleton.elim _ _
  subst he
  simpa using hc.symm

/-- Two vertices of `WeightedQuot B M` agree iff their underlying `0`-cells agree. -/
@[simp]
theorem vertex_inj {c₁ c₂ : B.cell 0} : vertex B M c₁ = vertex B M c₂ ↔ c₁ = c₂ :=
  (vertex_injective B M).eq_iff

/-- Pushing forward a vertex along a morphism of branch complexes gives the vertex of the pushed
`0`-cell. -/
@[simp]
theorem map_vertex {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} (φ : Hom B₁ B₂)
    (c : B₁.cell 0) :
    Coend.map φ (vertex B₁ M c) = vertex B₂ M (φ.toFun c) := by
  simp only [vertex_def, Coend.map_ι]

/-- An `n`-cell with all weights zero represents the vertex of its restricted `0`-cell. -/
@[simp]
theorem ι_zero (n : ℕ) (c : B.cell n) :
    ι B M n c 0 = vertex B M (B.restrict Function.Embedding.ofIsEmpty c) := by
  symm
  rw [vertex, ι_map]
  congr 1
  ext j
  exact Function.extend_apply' _ _ _ (by simp)

/-- Change of coefficient type along a zero-preserving map `ψ : M₁ → M₂`. -/
noncomputable def mapCoeff (B : BranchComplex.{u}) {M₁ : Type v} {M₂ : Type w}
    [Zero M₁] [Zero M₂] (ψ : M₁ → M₂) (h0 : ψ 0 = 0) : WeightedQuot B M₁ → WeightedQuot B M₂ :=
  Coend.mapCoeff B (fun _ (w : Fin _ → M₁) ↦ ψ ∘ w) fun _ _ f (w : Fin _ → M₁) ↦ by
    exact Function.comp_extend_zero ψ h0 f w

/-- Evaluating `WeightedQuot.mapCoeff` on a generator. -/
@[simp]
theorem mapCoeff_ι (B : BranchComplex.{u}) {M₁ : Type v} {M₂ : Type w} [Zero M₁] [Zero M₂]
    (ψ : M₁ → M₂) (h0 : ψ 0 = 0) (n : ℕ) (c : B.cell n) (w : Fin n → M₁) :
    mapCoeff B ψ h0 (ι B M₁ n c w) = ι B M₂ n c (ψ ∘ w) := by
  rfl

/-- `WeightedQuot.mapCoeff` sends each vertex to the corresponding vertex. -/
@[simp]
theorem mapCoeff_vertex (B : BranchComplex.{u}) {M₁ : Type v} {M₂ : Type w} [Zero M₁] [Zero M₂]
    (ψ : M₁ → M₂) (h0 : ψ 0 = 0) (c : B.cell 0) :
    mapCoeff B ψ h0 (vertex B M₁ c) = vertex B M₂ c := by
  rw [vertex_def, vertex_def, mapCoeff_ι, Subsingleton.elim (ψ ∘ Fin.elim0) Fin.elim0]

/-- An injective zero-preserving map on coefficients induces an injective map on `WeightedQuot`. -/
theorem mapCoeff_injective (B : BranchComplex.{u}) {M₁ : Type v} {M₂ : Type w} [Zero M₁] [Zero M₂]
    {ψ : M₁ → M₂} (hψ : Function.Injective ψ) (h0 : ψ 0 = 0) :
    Function.Injective (mapCoeff B ψ h0) := by
  intro p₁ p₂ hp
  obtain ⟨n₁, c₁, w₁, hw₁, rfl⟩ := exists_ne_zero_rep B M₁ p₁
  obtain ⟨n₂, c₂, w₂, hw₂, rfl⟩ := exists_ne_zero_rep B M₁ p₂
  simp only [mapCoeff_ι] at hp
  obtain ⟨e, hc, hw⟩ := (ι_eq_iff_of_ne_zero B M₂
    (fun i h ↦ hw₁ i (hψ (h.trans h0.symm))) (fun j h ↦ hw₂ j (hψ (h.trans h0.symm)))).mp hp
  exact (ι_eq_iff_of_ne_zero B M₁ hw₁ hw₂).mpr ⟨e, hc, funext fun i ↦ hψ (congrFun hw i)⟩

/-- `Coend.map` commutes with `WeightedQuot.mapCoeff`. -/
theorem map_mapCoeff {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} (φ : Hom B₁ B₂)
    {M₁ : Type v} {M₂ : Type w} [Zero M₁] [Zero M₂] (ψ : M₁ → M₂) (h0 : ψ 0 = 0)
    (p : WeightedQuot B₁ M₁) :
    Coend.map φ (mapCoeff B₁ ψ h0 p) = mapCoeff B₂ ψ h0 (Coend.map φ p) :=
  Coend.map_mapCoeff φ _ _ p

/-- `WeightedQuot.mapCoeff` is continuous whenever `ψ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mapCoeff {M₁ : Type v} {M₂ : Type w}
    [Zero M₁] [Zero M₂] [TopologicalSpace M₁] [TopologicalSpace M₂]
    {ψ : M₁ → M₂} (hψ : Continuous ψ) (h0 : ψ 0 = 0) : Continuous (mapCoeff B ψ h0) :=
  Coend.continuous_mapCoeff B _ (fun _ ↦ continuous_pi fun i ↦ hψ.comp (continuous_apply i)) _

section SMul

variable {R : Type*}

/-- Scalar multiplication on `WeightedQuot B M` induced by a zero-preserving action on `M`. -/
noncomputable instance [SMulZeroClass R M] : SMul R (WeightedQuot B M) where
  smul r p := mapCoeff B (r • ·) (smul_zero r) p

/-- Scalar multiplication acts coordinatewise on generators `ι B M n c w`. -/
@[simp]
theorem smul_ι [SMulZeroClass R M] (r : R) (n : ℕ) (c : B.cell n) (w : Fin n → M) :
    r • ι B M n c w = ι B M n c (fun i ↦ r • w i) := by
  rfl

/-- Scalar multiplication fixes each vertex of the weighted quotient. -/
@[simp]
theorem smul_vertex [SMulZeroClass R M] (r : R) (c : B.cell 0) :
    r • vertex B M c = vertex B M c :=
  mapCoeff_vertex B (r • ·) (smul_zero r) c

/-- `Coend.map` is equivariant with respect to the scalar action on `WeightedQuot`. -/
@[simp]
theorem map_smul {B₁ : BranchComplex.{u₁}} {B₂ : BranchComplex.{u₂}} [SMulZeroClass R M]
    (φ : Hom B₁ B₂) (r : R) (p : WeightedQuot B₁ M) :
    Coend.map φ (r • p) = r • Coend.map φ p :=
  map_mapCoeff φ (r • ·) (smul_zero r) p

/-- Scaling a representative by `0` collapses it to the vertex of its restricted `0`-cell. -/
theorem zero_smul_ι [Zero R] [SMulWithZero R M] (n : ℕ) (c : B.cell n) (w : Fin n → M) :
    (0 : R) • ι B M n c w = vertex B M (B.restrict Function.Embedding.ofIsEmpty c) := by
  rw [smul_ι]
  have h : (fun i ↦ (0 : R) • w i) = 0 := funext fun i ↦ zero_smul R (w i)
  rw [h, ι_zero]

/-- When `B.cell 0` has a unique element, scaling any point by `0` gives the unique vertex. -/
@[simp]
theorem zero_smul_eq_vertex [Zero R] [SMulWithZero R M] [Unique (B.cell 0)]
    (p : WeightedQuot B M) :
    (0 : R) • p = vertex B M default := by
  obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B M p
  rw [zero_smul_ι]
  exact congrArg (vertex B M) (Subsingleton.elim _ default)

/-- A monoid-with-zero action on `M` induces a `MulAction` on `WeightedQuot B M`. -/
noncomputable instance [MonoidWithZero R] [MulActionWithZero R M] :
    MulAction R (WeightedQuot B M) where
  one_smul p := by
    obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B M p
    rw [smul_ι]
    simp [one_smul]
  mul_smul r s p := by
    obtain ⟨n, c, w, rfl⟩ := ι_jointly_surjective B M p
    rw [smul_ι, smul_ι, smul_ι]
    simp [mul_smul]

/-- Joint continuity of scalar multiplication on `WeightedQuot B M` for locally compact scalars. -/
instance [TopologicalSpace R] [LocallyCompactSpace R] [TopologicalSpace M]
    [SMulZeroClass R M] [ContinuousSMul R M] : ContinuousSMul R (WeightedQuot B M) where
  continuous_smul := by
    refine (Coend.isQuotientMap_sigma B (weightFunctor M)).continuous_lift_prod_right ?_
    let e₁ : (Σ (n : ℕ) (_ : B.cell n), (Fin n → M)) × R ≃ₜ
        Σ (n : ℕ), (Σ (_ : B.cell n), (Fin n → M)) × R := Homeomorph.sigmaProdDistrib
    let F : (Σ (n : ℕ) (_ : B.cell n), (Fin n → M)) × R → WeightedQuot B M :=
      fun q ↦ ι B M q.1.1 q.1.2.1 (fun i ↦ q.2 • q.1.2.2 i)
    have hF : Continuous (F ∘ e₁.symm) := by
      rw [continuous_sigma_iff]
      intro n
      let e₂ : (Σ (_ : B.cell n), (Fin n → M)) × R ≃ₜ
          Σ (_ : B.cell n), (Fin n → M) × R := Homeomorph.sigmaProdDistrib
      have hFn : Continuous ((fun x : (Σ _ : B.cell n, (Fin n → M)) × R ↦
          ι B M n x.1.1 (fun i ↦ x.2 • x.1.2 i)) ∘ e₂.symm) := by
        rw [continuous_sigma_iff]
        intro c
        exact (Coend.continuous_ι B (weightFunctor M) n c).comp
          (continuous_pi fun i ↦ continuous_snd.smul ((continuous_apply i).comp continuous_fst))
      exact hFn.comp e₂.continuous
    exact (hF.comp e₁.continuous).comp continuous_swap

end SMul

end WeightedQuot

end TauCeti.BranchComplex
