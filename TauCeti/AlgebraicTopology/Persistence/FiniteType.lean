/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Interval
import Mathlib.CategoryTheory.Idempotents.FunctorCategories
import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Algebra.Category.ModuleCat.FunctorCategory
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

namespace PersistenceModule

/-- Representatives for the cells cut out by `A`, including one before all cuts. -/
private structure Grid where
  A : Finset ℝ
  base : ℝ
  lt : ∀ a ∈ A, base < a

namespace Grid

private theorem exists_grid (A : Finset ℝ) : ∃ G : Grid, G.A = A := by
  obtain ⟨b, hb⟩ := A.bddBelow
  obtain ⟨u, hu⟩ := exists_lt b
  exact ⟨⟨A, u, fun _ ha ↦ hu.trans_le (hb ha)⟩, rfl⟩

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
  exact Finset.max'_subset _ (Finset.insert_subset_insert G.base
    (Finset.monotone_filter_right G.A fun _ _ ha ↦ ha.trans h))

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
  let left : 𝟭 ℝ ⟶ hq.functor := { app x := homOfLE (le_max_left x (G.sample x)) }
  let right : G.sample_mono.functor ⟶ hq.functor :=
    { app x := homOfLE (le_max_right x (G.sample x)) }
  let α := Functor.whiskerRight left V
  let β := Functor.whiskerRight right V
  rw [isCriticalSet_iff] at h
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

variable {𝕜 : Type} [Ring 𝕜] {W : PersistenceModule 𝕜}

private abbrev summand (𝕜 : Type) [Ring 𝕜] (s t : ℝ) :=
  intervalModule 𝕜 (G.bar s t) (G.connected s t)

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
  -- Propagate the vector from the first sample and pull the form back from the last.
  let x (a : ℝ) (ha : a ∈ G.bar s t) := W.map (homOfLE ha.1) (i 1)
  let p (a : ℝ) (ha : a ∈ G.bar s t) := r ∘ₗ (W.map (homOfLE ha.2)).hom
  refine ⟨t, hst, ⟨⟨_, _, intervalModuleDesc_comp_intervalModuleLift
    (V := G.sample_mono.functor ⋙ W) x ?_ ?_ p ?_ ?_ (G.left_mem_bar hs hst) ?_⟩⟩⟩
  · intro a b f ha hb
    simp only [x, Functor.comp_map, ← ModuleCat.comp_apply, ← W.map_comp]
    congr 2
  · intro a b f ha hb
    have h := ha.1.trans (G.sample_mono (leOfHom f))
    have hz : W.map (homOfLE h) = 0 := by
      by_contra hne
      exact hb ⟨h, T.le_max' _ (Finset.mem_filter.mpr ⟨G.sample_mem b, h, hne⟩)⟩
    have comp : homOfLE ha.1 ≫ G.sample_mono.functor.map f = homOfLE h := Subsingleton.elim _ _
    simp [x, ← ModuleCat.comp_apply, ← W.map_comp, comp, hz]
  · intro a b f ha hb
    simp only [p, Functor.comp_map, LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← W.map_comp]
    congr 3
  · intro a b f ha hb
    have h : G.sample a < s := lt_of_not_ge fun he ↦
      ha ⟨he, (G.sample_mono (leOfHom f)).trans hb.2⟩
    have hz := early _ (G.sample_mem a) h
    rw [Functor.comp_map, hz.eq_of_src (W.map _) 0, ModuleCat.hom_zero, LinearMap.comp_zero]
  · simp only [p, x, LinearMap.comp_apply, ← ModuleCat.comp_apply, ← W.map_comp, homOfLE_comp]
    exact DFunLike.congr_fun hir 1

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
  let r := c.retract_right.trans e'.symm.retract
  have hU := hW.of_retract r
  refine ⟨hU, h.of_retract r, ?_⟩
  have dim (x : ℝ) : Module.finrank 𝕜 (W.obj x) =
      Module.finrank 𝕜 (B.obj x) + Module.finrank 𝕜 (U.obj x) := by
    have := isPFD_iff.mp hU x
    have : Module.Finite 𝕜 (B.obj x) :=
      isPFD_iff.mp (isPFD_intervalModule (R := 𝕜) (hI := G.connected s t)) x
    exact (e'.app x).toLinearEquiv.finrank_eq.trans (ModuleCat.finrank_biprod _ _)
  refine Finset.sum_lt_sum (fun x _ ↦ (Nat.le_add_left _ _).trans_eq (dim x).symm)
    ⟨s, hs, ?_⟩
  have hmem := G.left_mem_bar hs hst
  have hone : Module.finrank 𝕜 (B.obj s) = 1 :=
    (intervalModuleObjEquiv (R := 𝕜) (hI := G.connected s t) hmem).finrank_eq.trans
      (Module.finrank_self 𝕜)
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

/-- A pointwise finite-dimensional persistence module with critical set `G.A` admits a
finite interval decomposition with all finite endpoints in `G.A`. -/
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
  obtain ⟨G, rfl⟩ := PersistenceModule.Grid.exists_grid A
  exact G.decompose V hV hA

/-- Every interval decomposition of a finite-type persistence module over a nontrivial ring
has only finitely many summands. -/
public theorem IntervalDecomposition.finite_of_isFiniteType {R : Type} [Ring R] [Nontrivial R]
    {V : PersistenceModule R} (D : IntervalDecomposition R V) (h : V.IsFiniteType) :
    Finite D.ι := by
  classical
  obtain ⟨hV, A, hA⟩ := PersistenceModule.isFiniteType_iff.mp h
  obtain ⟨G, rfl⟩ := PersistenceModule.Grid.exists_grid A
  let F (i : D.ι) := intervalModule R (D.I i) (D.ordConnected i)
  have fin (x : ℝ) : {i | ¬ IsZero ((F i).obj x)}.Finite := by
    have : Module.Finite R ((∐ F).obj x) := (isPFD_iff.mp hV x).equiv (D.iso.app x).toLinearEquiv
    exact Sigma.finite_setOf_not_isZero_app F x
  -- Each interval is a nonzero retract, hence has a nonzero sample.
  refine Finite.of_finite_univ ((G.points.finite_toSet.biUnion fun x _ ↦ fin x).subset ?_)
  intro i _
  let r : Retract (F i) (∐ F) := ⟨Sigma.ι F i, Sigma.π F i, by simp⟩
  have hc := (hA.of_iso D.iso).of_retract r
  have hn : ¬ IsZero (F i) := by
    obtain ⟨x, hx⟩ := D.nonempty i
    exact fun hz ↦ intervalModule_map_ne_zero (R := R) (hI := D.ordConnected i) (𝟙 x) hx hx
      ((hz.obj x).eq_of_src _ _)
  obtain ⟨x, hx, hne, _⟩ := G.first_sample hc hn
  exact Set.mem_biUnion hx hne

end TauCeti
