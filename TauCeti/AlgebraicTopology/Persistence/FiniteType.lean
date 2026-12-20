/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Uniqueness
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Idempotents.FunctorCategories
import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
import Mathlib.Data.Finset.Max
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.CategoryTheory.Idempotents.Split
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.LinearAlgebra.LinearMap.Factorization

/-!
# Finite-type persistence modules

A finite set of critical parameters cuts the real line into cells, each containing its
left endpoint when it has one. Over a division ring, a persistence module of finite type
has finite-dimensional fibers and is constant up to isomorphism on each such cell.

We prove the finite interval decomposition theorem (S. Oudot, *Persistence Theory*, 2015,
Theorem 1.9) directly. Sample each cell once. From the first nonzero sample,
find the last sample to which the structure map is nonzero. Factoring the identity of a
line through this map (`LinearMap.exists_comp_eq_id_of_ne_zero`) splits off a bar.
The complement has smaller total dimension on the samples and the same set of allowed
critical parameters. This keeps track of the endpoints even for unbounded bars.
-/

noncomputable section

open CategoryTheory Limits

/-- A nonempty bar of a finite-type persistence module with finite endpoints in `A`.
It includes its left endpoint and excludes its right endpoint whenever they exist. -/
public def Set.IsFiniteTypeBar (I : Set ℝ) (A : Finset ℝ) : Prop :=
  (∃ a ∈ A, ∃ b ∈ A, a < b ∧ I = Set.Ico a b) ∨ (∃ a ∈ A, I = Set.Ici a) ∨
    (∃ b ∈ A, I = Set.Iio b) ∨ I = Set.univ

/-- The four possible shapes of a finite-type bar with finite endpoints in `A`. -/
public theorem Set.isFiniteTypeBar_iff {I : Set ℝ} {A : Finset ℝ} :
    I.IsFiniteTypeBar A ↔
      (∃ a ∈ A, ∃ b ∈ A, a < b ∧ I = Set.Ico a b) ∨ (∃ a ∈ A, I = Set.Ici a) ∨
        (∃ b ∈ A, I = Set.Iio b) ∨ I = Set.univ := Iff.rfl

namespace Set.IsFiniteTypeBar

variable {I : Set ℝ} {A B : Finset ℝ}

/-- A finite-type bar contains at least one parameter. -/
public theorem nonempty (h : I.IsFiniteTypeBar A) : I.Nonempty := by
  rcases h with ⟨a, _, b, _, hab, rfl⟩ | ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩ | rfl
  · exact nonempty_Ico.mpr hab
  · exact nonempty_Ici
  · exact nonempty_Iio
  · exact univ_nonempty

/-- A finite-type bar is order-connected. -/
public theorem ordConnected (h : I.IsFiniteTypeBar A) : I.OrdConnected := by
  rcases h with ⟨a, _, b, _, _, rfl⟩ | ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩ | rfl <;> infer_instance

/-- Enlarging the set of allowed endpoints preserves finite-type bars. -/
public theorem mono (h : I.IsFiniteTypeBar A) (hAB : A ⊆ B) : I.IsFiniteTypeBar B := by
  rcases h with ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, he⟩ | ⟨b, hb, he⟩ | he
  · exact .inl ⟨a, hAB ha, b, hAB hb, hab⟩
  · exact .inr (.inl ⟨a, hAB ha, he⟩)
  · exact .inr (.inr (.inl ⟨b, hAB hb, he⟩))
  · exact .inr (.inr (.inr he))

end Set.IsFiniteTypeBar

namespace TauCeti

variable {R : Type*} [Ring R]

/-- A finite set `A` is a critical set for `V` if the structure map from `s` to `t` is an
isomorphism whenever `(s, t]` avoids `A`. The set need not be minimal. -/
public def PersistenceModule.IsCriticalSet (V : PersistenceModule R) (A : Finset ℝ) : Prop :=
  ∀ s t (h : s ≤ t), (∀ a ∈ A, a ∉ Set.Ioc s t) → IsIso (V.map (homOfLE h))

/-- The structure map condition characterizing a critical set. -/
public theorem PersistenceModule.isCriticalSet_iff {V : PersistenceModule R} {A : Finset ℝ} :
    V.IsCriticalSet A ↔ ∀ s t (h : s ≤ t), (∀ a ∈ A, a ∉ Set.Ioc s t) →
      IsIso (V.map (homOfLE h)) := Iff.rfl

/-- A persistence module is of **finite type** if each fiber is finitely generated and
the structure maps are isomorphisms across every interval `(s, t]` avoiding some fixed
finite set of critical parameters. -/
public def PersistenceModule.IsFiniteType (V : PersistenceModule R) : Prop :=
  IsPFD V ∧ ∃ A, V.IsCriticalSet A

/-- The pointwise finiteness and critical set conditions for finite type. -/
public theorem PersistenceModule.isFiniteType_iff {V : PersistenceModule R} :
    V.IsFiniteType ↔ IsPFD V ∧ ∃ A, V.IsCriticalSet A := Iff.rfl

namespace PersistenceModule

variable {V W : PersistenceModule R} {A B : Finset ℝ}

/-- Every finite superset of a critical set is also a critical set. -/
public theorem IsCriticalSet.mono (h : V.IsCriticalSet A) (hAB : A ⊆ B) :
    V.IsCriticalSet B :=
  fun s t hst hgap ↦ h s t hst fun a ha ↦ hgap a (hAB ha)

/-- A critical set for a persistence module works for any isomorphic module. -/
public theorem IsCriticalSet.of_iso (h : V.IsCriticalSet A) (e : V ≅ W) :
    W.IsCriticalSet A :=
  fun s t hst hgap ↦ (NatIso.isIso_map_iff e _).mp (h s t hst hgap)

/-- Finite type is preserved by isomorphisms of persistence modules. -/
public theorem IsFiniteType.of_iso (h : V.IsFiniteType) (e : V ≅ W) : W.IsFiniteType := by
  obtain ⟨hV, A, hA⟩ := h
  exact ⟨e.isPFD_congr.mp hV, A, hA.of_iso e⟩

/-- Representatives for the cells cut out by `A`, including one before all cuts. -/
private structure Grid where
  A : Finset ℝ
  base : ℝ
  lt : ∀ a ∈ A, base < a

namespace Grid

variable (G : Grid)

private def points : Finset ℝ := insert G.base G.A

private def sample (x : ℝ) : ℝ :=
  (insert G.base (G.A.filter (· ≤ x))).max' (Finset.insert_nonempty _ _)

private theorem sample_spec (x : ℝ) :
    G.sample x = G.base ∨ G.sample x ∈ G.A ∧ G.sample x ≤ x := by
  simpa only [sample, Finset.mem_insert, Finset.mem_filter] using
    (insert G.base (G.A.filter (· ≤ x))).max'_mem (Finset.insert_nonempty _ _)

private theorem sample_mem (x : ℝ) : G.sample x ∈ G.points :=
  Finset.mem_insert.mpr ((G.sample_spec x).imp_right And.left)

private theorem base_le_sample (x : ℝ) : G.base ≤ G.sample x :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

private theorem le_sample_iff {a : ℝ} (ha : a ∈ G.A) (x : ℝ) :
    a ≤ G.sample x ↔ a ≤ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨ha, h⟩))⟩
  rcases G.sample_spec x with he | ⟨_, hx⟩
  · exact ((G.lt a ha).not_ge (he ▸ h)).elim
  · exact h.trans hx

private theorem sample_mono : Monotone G.sample := by
  intro x y h
  rcases G.sample_spec x with he | ⟨ha, hx⟩
  · rw [he]
    exact G.base_le_sample y
  · exact (G.le_sample_iff ha y).mpr (hx.trans h)

private theorem sample_eq {a : ℝ} (ha : a ∈ G.points) : G.sample a = a := by
  have hb : G.base ≤ a := (Finset.mem_insert.mp ha).elim
    (fun e ↦ e.ge) (fun h ↦ (G.lt a h).le)
  apply le_antisymm
  · exact (G.sample_spec a).elim (fun e ↦ e.le.trans hb) And.right
  rcases Finset.mem_insert.mp ha with rfl | h
  · exact G.base_le_sample _
  · exact (G.le_sample_iff h a).mpr le_rfl

/-- The support of the bar running from sample `s` through sample `t`. -/
private def bar (s t : ℝ) := G.sample ⁻¹' Set.Icc s t

private theorem left_mem_bar {s t : ℝ} (hs : s ∈ G.points) (hst : s ≤ t) :
    s ∈ G.bar s t :=
  ⟨(G.sample_eq hs).ge, (G.sample_eq hs).le.trans hst⟩

private theorem connected (s t : ℝ) : (G.bar s t).OrdConnected :=
  Set.ordConnected_Icc.preimage_mono G.sample_mono

/-- Pulling back a closed interval of samples includes the whole last cell. -/
private theorem isFiniteTypeBar_bar {s t : ℝ} (hs : s ∈ G.points) (hst : s ≤ t) :
    (G.bar s t).IsFiniteTypeBar G.A := by
  have hbase := (G.base_le_sample s).trans (G.left_mem_bar hs hst).2
  let B := G.A.filter (t < ·)
  by_cases h : B.Nonempty
  · let b := B.min' h
    obtain ⟨hb, htb⟩ := Finset.mem_filter.mp (B.min'_mem h)
    have right (x : ℝ) : G.sample x ≤ t ↔ x < b := by
      rw [← not_le, ← G.le_sample_iff hb]
      refine ⟨fun hx he ↦ htb.not_ge (he.trans hx), fun hx ↦ le_of_not_gt fun ht ↦ ?_⟩
      rcases G.sample_spec x with he | ⟨ha, _⟩
      · exact ht.not_ge (he.le.trans hbase)
      · exact hx (B.min'_le _ (Finset.mem_filter.mpr ⟨ha, ht⟩))
    rcases Finset.mem_insert.mp hs with rfl | ha
    · exact .inr (.inr (.inl ⟨b, hb, Set.ext fun x ↦
        (and_iff_right (G.base_le_sample x)).trans (right x)⟩))
    · exact .inl ⟨s, ha, b, hb, hst.trans_lt htb, Set.ext fun x ↦
        and_congr (G.le_sample_iff ha x) (right x)⟩
  · have right (x : ℝ) : G.sample x ≤ t := by
      rcases G.sample_spec x with he | ⟨ha, _⟩
      · rw [he]
        exact hbase
      · exact le_of_not_gt fun ht ↦ h ⟨_, Finset.mem_filter.mpr ⟨ha, ht⟩⟩
    rcases Finset.mem_insert.mp hs with rfl | ha
    · exact .inr (.inr (.inr (Set.eq_univ_of_forall fun x ↦ ⟨G.base_le_sample x, right x⟩)))
    · exact .inr (.inl ⟨s, ha, Set.ext fun x ↦
        (and_iff_left (right x)).trans (G.le_sample_iff ha x)⟩)

variable {V : PersistenceModule R}

/-- Both the parameter and its sample map isomorphically to their maximum. -/
private def sampleIso (h : V.IsCriticalSet G.A) : V ≅ G.sample_mono.functor ⋙ V := by
  let q : ℝ → ℝ := fun x ↦ max x (G.sample x)
  have hq : Monotone q := monotone_id.max G.sample_mono
  let α : V ⟶ hq.functor ⋙ V :=
    { app x := V.map (homOfLE (le_max_left x (G.sample x)))
      naturality := by intros; simp only [Functor.comp_map, ← V.map_comp]; congr 1 }
  let β : G.sample_mono.functor ⋙ V ⟶ hq.functor ⋙ V :=
    { app x := V.map (homOfLE (le_max_right x (G.sample x)))
      naturality := by intros; simp only [Functor.comp_map, ← V.map_comp]; congr 1 }
  have hα (x : ℝ) : IsIso (α.app x) := by
    refine h x _ (le_max_left _ _) fun a ha hx ↦ hx.1.not_ge ?_
    exact (le_max_iff.mp hx.2).elim id (G.le_sample_iff ha x).mp
  have hβ (x : ℝ) : IsIso (β.app x) := by
    refine h _ _ (le_max_right _ _) fun a ha hx ↦ hx.1.not_ge ?_
    exact (le_max_iff.mp hx.2).elim (G.le_sample_iff ha x).mpr id
  have := NatIso.isIso_of_isIso_app α
  have := NatIso.isIso_of_isIso_app β
  exact asIso α ≪≫ (asIso β).symm

section

variable {𝕜 : Type} [Ring 𝕜] {W : PersistenceModule 𝕜} {s t : ℝ}

private abbrev summand (𝕜 : Type) [Ring 𝕜] (s t : ℝ) :=
  intervalModule 𝕜 (G.bar s t) (G.connected s t)

private def coord {x : ℝ} (hx : x ∈ G.bar s t) :
    (G.summand 𝕜 s t).obj x ≅ ModuleCat.of 𝕜 𝕜 :=
  (intervalModuleObjEquiv (R := 𝕜) (hI := G.connected s t) hx).toModuleIso

private theorem map_coord {x y : ℝ} (f : x ⟶ y) (hx : x ∈ G.bar s t) (hy : y ∈ G.bar s t) :
    (G.summand 𝕜 s t).map f ≫ (G.coord hy).hom = (G.coord hx).hom := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext (intervalModuleObjEquiv_map_hom_apply f hx hy)

/-- Propagate a vector until its last surviving sample. -/
private def inclusion (i : ModuleCat.of 𝕜 𝕜 ⟶ W.obj s)
    (dead : ∀ u ∈ G.points, t < u → ∀ h : s ≤ u, i ≫ W.map (homOfLE h) = 0) :
    G.summand 𝕜 s t ⟶ G.sample_mono.functor ⋙ W := by
  classical
  refine { app := fun x ↦ if hx : x ∈ G.bar s t then
              (G.coord hx).hom ≫ i ≫ W.map (homOfLE hx.1) else 0
           naturality := ?_ }
  intro x y f
  have hxy := G.sample_mono (leOfHom f)
  by_cases hx : x ∈ G.bar s t
  · have h := hx.1.trans hxy
    have comp : homOfLE hx.1 ≫ G.sample_mono.functor.map f = homOfLE h := Subsingleton.elim _ _
    simp only [dite_eq_left hx, Functor.comp_map, Category.assoc, ← W.map_comp, comp]
    by_cases hy : y ∈ G.bar s t
    · rw [dite_eq_left hy, ← Category.assoc, G.map_coord f hx hy]
    · have ht : t < G.sample y := lt_of_not_ge fun he ↦ hy ⟨h, he⟩
      simp only [dite_eq_right hy, dead _ (G.sample_mem y) ht h, comp_zero]
  · simp only [dite_eq_right hx, intervalModule_map_of_notMem_left f hx, zero_comp]

/-- Pull a functional back from the last sample. Naturality across the left boundary
uses that all earlier samples vanish. -/
private def projection (r : W.obj t ⟶ ModuleCat.of 𝕜 𝕜)
    (early : ∀ u ∈ G.points, u < s → IsZero (W.obj u)) :
    G.sample_mono.functor ⋙ W ⟶ G.summand 𝕜 s t := by
  classical
  refine { app := fun x ↦ if hx : x ∈ G.bar s t then
              W.map (homOfLE hx.2) ≫ r ≫ (G.coord hx).inv else 0
           naturality := ?_ }
  intro x y f
  by_cases hy : y ∈ G.bar s t
  · by_cases hx : x ∈ G.bar s t
    · apply (cancel_mono (G.coord (𝕜 := 𝕜) hy).hom).mp
      simp only [dite_eq_left hx, dite_eq_left hy, Category.assoc, G.map_coord f hx hy,
        Iso.inv_hom_id, Category.comp_id, Functor.comp_map]
      rw [← Category.assoc, ← W.map_comp]
      congr 2
    · have h : G.sample x < s := lt_of_not_ge fun he ↦
        hx ⟨he, (G.sample_mono (leOfHom f)).trans hy.2⟩
      exact (early _ (G.sample_mem x) h).eq_of_src _ _
  · simp only [dite_eq_right hy, intervalModule_map_of_notMem_right f hy, comp_zero]

private theorem inclusion_projection (hst : s ≤ t)
    (i : ModuleCat.of 𝕜 𝕜 ⟶ W.obj s) (r : W.obj t ⟶ ModuleCat.of 𝕜 𝕜)
    (dead : ∀ u ∈ G.points, t < u → ∀ h : s ≤ u, i ≫ W.map (homOfLE h) = 0)
    (early : ∀ u ∈ G.points, u < s → IsZero (W.obj u))
    (hr : i ≫ W.map (homOfLE hst) ≫ r = 𝟙 _) :
    G.inclusion i dead ≫ G.projection r early = 𝟙 _ := by
  apply NatTrans.ext
  funext x
  by_cases hx : x ∈ G.bar s t
  · simp only [NatTrans.comp_app, NatTrans.id_app, inclusion, projection, dite_eq_left hx,
      Category.assoc]
    rw [← Category.assoc (W.map _) (W.map _), ← W.map_comp, homOfLE_comp,
      reassoc_of% hr, Iso.hom_inv_id]
  · have := subsingleton_intervalModule_obj (R := 𝕜) (hI := G.connected s t) hx
    exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _

/-- A nonzero module has a first nonzero sample. -/
private theorem first_sample (h : W.IsCriticalSet G.A) (hn : ¬ IsZero W) :
    ∃ s ∈ G.points, ¬ IsZero (W.obj s) ∧ ∀ u ∈ G.points, u < s → IsZero (W.obj u) := by
  classical
  let S := G.points.filter fun s ↦ ¬ IsZero (W.obj s)
  have hS : S.Nonempty := by
    by_contra he
    apply hn
    apply (G.sampleIso h).isZero_iff.mpr
    apply Functor.isZero
    intro x
    exact of_not_not fun hx ↦ he ⟨_, Finset.mem_filter.mpr ⟨G.sample_mem x, hx⟩⟩
  obtain ⟨hs, hnz⟩ := Finset.mem_filter.mp (S.min'_mem hS)
  refine ⟨_, hs, hnz, ?_⟩
  intro u hu hus
  exact of_not_not fun hnu ↦ hus.not_ge (S.min'_le u (Finset.mem_filter.mpr ⟨hu, hnu⟩))

end

variable {𝕜 : Type} [DivisionRing 𝕜] {W : PersistenceModule 𝕜} {s t : ℝ}

/-- Split off a bar spanning the longest nonzero map out of the first nonzero sample. -/
private theorem exists_retract (hs : s ∈ G.points) (hn : ¬ IsZero (W.obj s))
    (early : ∀ u ∈ G.points, u < s → IsZero (W.obj u)) :
    ∃ t, s ≤ t ∧ Nonempty (Retract (G.summand 𝕜 s t) (G.sample_mono.functor ⋙ W)) := by
  classical
  let T := G.points.filter fun u ↦ ∃ h : s ≤ u, W.map (homOfLE h) ≠ 0
  have hT : T.Nonempty := by
    refine ⟨s, Finset.mem_filter.mpr ⟨hs, le_rfl, ?_⟩⟩
    simpa using (IsZero.iff_id_eq_zero _).not.mp hn
  let t := T.max' hT
  obtain ⟨_, hst, ht⟩ := Finset.mem_filter.mp (T.max'_mem hT)
  obtain ⟨i, r, hir⟩ := (W.map (homOfLE hst)).hom.exists_comp_eq_id_of_ne_zero
    (fun h ↦ ht (ModuleCat.hom_ext h))
  have dead (u) (hu : u ∈ G.points) (htu : t < u) (h : s ≤ u) :
      ModuleCat.ofHom i ≫ W.map (homOfLE h) = 0 := by
    have hu' : W.map (homOfLE h) = 0 := by
      by_contra hne
      exact htu.not_ge (T.le_max' u (Finset.mem_filter.mpr ⟨hu, h, hne⟩))
    rw [hu', comp_zero]
  have hr : ModuleCat.ofHom i ≫ W.map (homOfLE hst) ≫ ModuleCat.ofHom r = 𝟙 _ := by
    rw [← Category.assoc]
    exact ModuleCat.hom_ext hir
  exact ⟨t, hst, ⟨⟨_, _, G.inclusion_projection hst _ _ dead early hr⟩⟩⟩

private def weight (W : PersistenceModule 𝕜) : ℕ :=
  ∑ x ∈ G.points, Module.finrank 𝕜 (W.obj x)

/-- The complement stays constant on the cells, and its dimension drops at least at `s`. -/
private theorem complement {U : PersistenceModule 𝕜} (hs : s ∈ G.points) (hst : s ≤ t)
    (hW : IsPFD W) (h : W.IsCriticalSet G.A) (e : W ≅ G.summand 𝕜 s t ⊞ U) :
    IsPFD U ∧ U.IsCriticalSet G.A ∧ G.weight U < G.weight W := by
  let B := G.summand 𝕜 s t
  let c := pointwiseBinaryBicone B U
  let e' : W ≅ c.pt :=
    e ≪≫ (biprod.uniqueUpToIso _ _ (pointwiseBinaryBicone.isBilimit B U)).symm
  have hU : IsPFD U := by
    apply isPFD_iff.mpr
    intro x
    have := isPFD_iff.mp hW x
    exact ((c.retract_right.trans e'.symm.retract).app x).moduleFinite
  refine ⟨hU, ?_, ?_⟩
  · intro x y hxy hgap
    have : IsIso (biprod.map (B.map (homOfLE hxy)) (U.map (homOfLE hxy))) := by
      have hmap := h.of_iso e' x y hxy hgap
      rw [pointwiseBinaryBicone_pt_map] at hmap
      exact hmap
    exact isIso_right_of_isIso_biprod_map (B.map (homOfLE hxy)) _
  · have dim (x : ℝ) : Module.finrank 𝕜 (W.obj x) =
        Module.finrank 𝕜 (B.obj x) + Module.finrank 𝕜 (U.obj x) := by
      have := isPFD_iff.mp hU x
      have : Module.Finite 𝕜 (B.obj x) :=
        isPFD_iff.mp (isPFD_intervalModule (R := 𝕜) (hI := G.connected s t)) x
      exact (e'.app x).toLinearEquiv.finrank_eq.trans (ModuleCat.finrank_biprod _ _)
    refine Finset.sum_lt_sum (fun x _ ↦ (Nat.le_add_left _ _).trans_eq (dim x).symm)
      ⟨s, hs, ?_⟩
    have hmem := G.left_mem_bar hs hst
    have hone : Module.finrank 𝕜 (B.obj s) = 1 :=
      (G.coord hmem).toLinearEquiv.finrank_eq.trans (Module.finrank_self 𝕜)
    rw [dim, hone]
    exact Nat.lt_add_of_pos_left Nat.one_pos

/-- Adjoin the split summand to a finite barcode for the complement. -/
private theorem prepend {U : PersistenceModule 𝕜} (hs : s ∈ G.points) (hst : s ≤ t)
    (e : W ≅ G.summand 𝕜 s t ⊞ U) (D : IntervalDecomposition 𝕜 U)
    (hf : Finite D.ι) (hD : ∀ j, (D.I j).IsFiniteTypeBar G.A) :
    ∃ E : IntervalDecomposition 𝕜 W, Finite E.ι ∧ ∀ j, (E.I j).IsFiniteTypeBar G.A := by
  have : HasFiniteBiproducts (PersistenceModule 𝕜) := .of_hasFiniteCoproducts
  let J : Option D.ι → Set ℝ := fun j ↦ j.elim (G.bar s t) D.I
  have hJ : ∀ j, (J j).IsFiniteTypeBar G.A := by
    rintro (_ | j)
    · exact G.isFiniteTypeBar_bar hs hst
    · exact hD j
  let F (j) := intervalModule 𝕜 (J j) (hJ j).ordConnected
  let d : U ≅ ⨁ fun j ↦ F (some j) :=
    D.iso ≪≫ (biproduct.isoCoproduct (fun j ↦ F (some j))).symm
  let a := e ≪≫ biprod.mapIso (Iso.refl _) d ≪≫ (biproductOptionIso F).symm ≪≫
    biproduct.isoCoproduct F
  exact ⟨⟨Option D.ι, J, fun j ↦ (hJ j).nonempty, fun j ↦ (hJ j).ordConnected, a⟩,
    inferInstanceAs (Finite (Option D.ι)), hJ⟩

/-- Induction on the sum of the fiber dimensions over the grid. -/
private theorem decompose (W : PersistenceModule 𝕜) (hW : IsPFD W) (h : W.IsCriticalSet G.A) :
    ∃ D : IntervalDecomposition 𝕜 W, Finite D.ι ∧ ∀ j, (D.I j).IsFiniteTypeBar G.A := by
  have : HasFiniteBiproducts (PersistenceModule 𝕜) := .of_hasFiniteCoproducts
  induction hnwt : G.weight W using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    by_cases hz : IsZero W
    · let J : Empty → Set ℝ := Empty.elim
      have hJ : ∀ j, (J j).OrdConnected := fun j ↦ j.elim
      let F (j) := intervalModule 𝕜 (J j) (hJ j)
      let e := hz.iso (isZero_biproduct_of_isEmpty F) ≪≫ biproduct.isoCoproduct F
      exact ⟨⟨Empty, J, fun j ↦ j.elim, hJ, e⟩, inferInstanceAs (Finite Empty),
        fun j ↦ Empty.elim j⟩
    obtain ⟨s, hs, hn, early⟩ := G.first_sample h hz
    obtain ⟨t, hst, ⟨a⟩⟩ := G.exists_retract hs hn early
    let b := a.trans (G.sampleIso h).symm.retract
    obtain ⟨U, i, hi⟩ := exists_isIso_biprod_desc_of_isSplitMono b.i
    let e := (asIso (biprod.desc b.i i)).symm
    obtain ⟨hU, hu, hlt⟩ := G.complement hs hst hW h e
    obtain ⟨D, hf, hD⟩ := ih _ (hlt.trans_eq hnwt) U hU hu rfl
    exact G.prepend hs hst e D hf hD

end Grid

end PersistenceModule

variable {𝕜 : Type} [DivisionRing 𝕜]

/-- **Finite-type decomposition theorem** (Oudot, Theorem 1.9). Given a finite set `A`
of allowed critical parameters, a pointwise finite-dimensional module constant up to
isomorphism between them splits as a finite coproduct of interval modules. The bars are
`[a, b)`, `[a, ∞)`, `(-∞, b)` or the whole line, with all finite endpoints in `A`. -/
public theorem exists_intervalDecomposition_of_isFiniteType (V : PersistenceModule 𝕜)
    (hV : IsPFD V) (A : Finset ℝ) (hA : V.IsCriticalSet A) :
    ∃ D : IntervalDecomposition 𝕜 V, Finite D.ι ∧ ∀ j, (D.I j).IsFiniteTypeBar A := by
  obtain ⟨b, hb⟩ := A.bddBelow
  obtain ⟨u, hu⟩ := exists_lt b
  let G : PersistenceModule.Grid := ⟨A, u, fun _ ha ↦ hu.trans_le (hb ha)⟩
  exact G.decompose V hV hA

/-- Every interval decomposition of a finite-type persistence module over a division ring has
only finitely many summands. -/
public theorem IntervalDecomposition.finite_of_isFiniteType {V : PersistenceModule 𝕜}
    (D : IntervalDecomposition 𝕜 V) (h : V.IsFiniteType) : Finite D.ι := by
  obtain ⟨hV, A, hA⟩ := PersistenceModule.isFiniteType_iff.mp h
  obtain ⟨E, hf, _⟩ := exists_intervalDecomposition_of_isFiniteType V hV A hA
  obtain ⟨e, _⟩ := D.exists_equiv E (Iso.refl V)
  exact Finite.of_equiv _ e.symm

end TauCeti
