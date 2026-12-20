/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.BranchComplex.DualComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Branch complexes and dual complexes of abstract simplicial complexes

Every pre-abstract simplicial complex `K : PreAbstractSimplicialComplex ι` determines a branch
complex `K.branchComplex : TauCeti.BranchComplex`:
* its unique `0`-cell is `PUnit.unit`;
* its `(n + 1)`-cells are ordered injective tuples `a : Fin (n + 1) ↪ ι` whose image face
  `Finset.univ.map a` belongs to `K`;
* restriction along an injection forgets entries, staying in `K` because `K` is a relative lower
  set.

Every cell of `K.branchComplex` has trivial stabilizer under the symmetric-group action. For an
abstract simplicial complex `K : AbstractSimplicialComplex ι`, the canonical maps
`dualComplexToRealization` and `realizationToDualComplex` assemble into a homeomorphism
`K.dualComplexHomeomorphRealization` identifying the dual complex of `K.branchComplex` with the
geometric realization `K.Realization`.

## References

* P. Hacking, S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, Def. 3-8.
* T. de Fernex, J. Kollár, C. Xu, *The dual complex of singularities*, arXiv:1212.1675, Def. 8.
-/

public section

open CategoryTheory Convexity Opposite TauCeti TauCeti.BranchComplex TauCeti.SetLike

universe u

namespace PreAbstractSimplicialComplex

variable {ι : Type u} (K : PreAbstractSimplicialComplex ι)

/-- The type of rank-`n` cells of `K.branchComplex`: a singleton for `n = 0`, and ordered
injective tuples spanning a face of `K` for `n = k + 1`. -/
@[expose] def branchComplexObj (n : ℕ) : Type u :=
  match n with
  | 0 => PUnit.{u + 1}
  | n + 1 => {a : Fin (n + 1) ↪ ι // Finset.univ.map a ∈ K}

/-- Restriction of cells of `K.branchComplex` along an injection of finite sets. -/
@[expose] def branchComplexRestrict {m n : ℕ} (f : Fin m ↪ Fin n) :
    K.branchComplexObj n → K.branchComplexObj m :=
  match m, n with
  | 0, _ => fun _ ↦ PUnit.unit
  | _ + 1, 0 => fun _ ↦ Fin.elim0 (f 0)
  | _ + 1, _ + 1 => fun c ↦
      ⟨f.trans c.val, (K.isRelLowerSet_faces c.property).2
        (by
          intro x hx
          simp only [Finset.mem_map, Finset.mem_univ, true_and,
            Function.Embedding.trans_apply] at hx ⊢
          obtain ⟨i, rfl⟩ := hx
          exact ⟨f i, rfl⟩)
        (Finset.univ.map_nonempty.mpr ⟨0, Finset.mem_univ _⟩)⟩

/-- The branch complex associated to a pre-abstract simplicial complex `K`: its `0`-cells are a
singleton and its `(n + 1)`-cells are ordered injective tuples of vertices spanning a face of `K`.
-/
@[expose] def branchComplex : BranchComplex.{u} where
  obj n := K.branchComplexObj n.unop.len
  map f := TypeCat.ofHom (K.branchComplexRestrict (FinInj.toEmbedding f.unop))
  map_id n := by
    apply ConcreteCategory.hom_ext; intro c
    cases n with | op n => cases n with | mk len =>
      cases len with
      | zero => exact PUnit.ext _ _
      | succ _ =>
        refine Subtype.ext (Function.Embedding.ext fun i ↦ ?_)
        change c.val (FinInj.toEmbedding (𝟙 _) i) = c.val i
        rw [FinInj.id_apply]
  map_comp {X Y Z} f g := by
    apply ConcreteCategory.hom_ext; intro c
    cases X with | op X => cases Y with | op Y => cases Z with | op Z =>
      cases X with | mk lx => cases Y with | mk ly => cases Z with | mk lz =>
        cases lz with
        | zero => exact PUnit.ext _ _
        | succ _ =>
          cases ly with
          | zero => exact Fin.elim0 (FinInj.toEmbedding g.unop 0)
          | succ _ =>
            cases lx with
            | zero => exact Fin.elim0 (FinInj.toEmbedding f.unop 0)
            | succ _ =>
              refine Subtype.ext (Function.Embedding.ext fun i ↦ ?_)
              change c.val (FinInj.toEmbedding (g.unop ≫ f.unop) i) =
                c.val (FinInj.toEmbedding f.unop (FinInj.toEmbedding g.unop i))
              rw [FinInj.comp_apply]

/-- The `0`-cells of `K.branchComplex` form a singleton. -/
theorem branchComplex_cell_zero : K.branchComplex.cell 0 = PUnit.{u + 1} := (rfl)

/-- The `(n + 1)`-cells of `K.branchComplex` are ordered injective tuples spanning a face of `K`.
-/
theorem branchComplex_cell_succ (n : ℕ) :
    K.branchComplex.cell (n + 1) = {a : Fin (n + 1) ↪ ι // Finset.univ.map a ∈ K} := (rfl)

/-- `K.branchComplex` has a unique `0`-cell. -/
instance instUniqueBranchComplexCellZero : Unique (K.branchComplex.cell 0) :=
  inferInstanceAs (Unique PUnit.{u + 1})

/-- Restriction of a positive-rank cell of `K.branchComplex` precomposes its vertex embedding. -/
@[simp]
theorem branchComplex_restrict_succ_val {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1))
    (c : K.branchComplex.cell (n + 1)) :
    (K.branchComplex.restrict f c).val = f.trans c.val := by
  change (FinInj.toEmbedding (FinInj.homMk f)).trans c.val = f.trans c.val
  rw [FinInj.toEmbedding_homMk]

/-- Every cell of `K.branchComplex` has trivial stabilizer under the symmetric-group action. -/
theorem stabilizer_branchComplex_eq_bot {n : ℕ} (c : K.branchComplex.cell n) :
    K.branchComplex.stabilizer c = ⊥ := by
  ext σ
  simp only [BranchComplex.mem_stabilizer_iff, Subgroup.mem_bot]
  constructor
  · intro h
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ k =>
      ext i
      have hi := congrArg (fun d : K.branchComplex.cell (k + 1) ↦ d.val i) h
      rw [branchComplex_restrict_succ_val, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding] at hi
      exact congrArg Fin.val (c.val.injective hi)
  · rintro rfl
    exact K.branchComplex.restrict_id c

/-- `K.branchComplex` has a cell of rank `n + 1` iff `K` has a face of cardinality `n + 1`. -/
theorem nonempty_branchComplex_cell_succ_iff (n : ℕ) :
    Nonempty (K.branchComplex.cell (n + 1)) ↔ ∃ σ ∈ K, σ.card = n + 1 := by
  constructor
  · rintro ⟨⟨a, ha⟩⟩
    exact ⟨Finset.univ.map a, ha, by simp⟩
  · rintro ⟨σ, hσ, hcard⟩
    let e : Fin (n + 1) ≃ σ := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    let a : Fin (n + 1) ↪ ι := e.toEmbedding.trans (Function.Embedding.subtype _)
    have hmap : Finset.univ.map a = σ := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, a, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    exact ⟨⟨a, hmap.symm ▸ hσ⟩⟩

/-- The dual dimension of `K.branchComplex` is `⊥` iff `K` is the void precomplex. -/
theorem dualDim_branchComplex_eq_bot_iff : K.branchComplex.dualDim = ⊥ ↔ K = ⊥ := by
  rw [BranchComplex.dualDim_eq_bot_iff]
  constructor
  · intro h
    apply PreAbstractSimplicialComplex.ext; ext σ
    simp only [mem_faces, notMem_bot, iff_false]
    intro hσ
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (K.isRelLowerSet_faces hσ).1.card_ne_zero
    exact (h n).false (Classical.choice ((K.nonempty_branchComplex_cell_succ_iff n).mpr ⟨σ, hσ, hn⟩))
  · rintro rfl n
    exact not_nonempty_iff.mp fun hn ↦ by
      obtain ⟨σ, hσ, -⟩ := (nonempty_branchComplex_cell_succ_iff ⊥ n).mp hn
      exact notMem_bot hσ

/-- Action of an injective simplicial map on cells of `K.branchComplex`. -/
@[expose] def branchComplexMapObj {κ : Type u} {K : PreAbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex κ} (f : ι ↪ κ) (hf : ∀ σ ∈ K, σ.map f ∈ L) :
    ∀ n : ℕ, K.branchComplexObj n → L.branchComplexObj n
  | 0, _ => PUnit.unit
  | _ + 1, c => ⟨c.val.trans f, by
      simpa only [Finset.map_map] using hf (Finset.univ.map c.val) c.property⟩

/-- An injective vertex map sending faces of `K` to faces of `L` induces a morphism of branch
complexes `K.branchComplex ⟶ L.branchComplex`. -/
@[expose] def branchComplexMap {κ : Type u} {K : PreAbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex κ} (f : ι ↪ κ) (hf : ∀ σ ∈ K, σ.map f ∈ L) :
    K.branchComplex ⟶ L.branchComplex where
  app n := TypeCat.ofHom (branchComplexMapObj f hf n.unop.len)
  naturality {X Y} g := by
    apply ConcreteCategory.hom_ext; intro c
    cases X with | op X => cases Y with | op Y =>
      cases X with | mk lx => cases Y with | mk ly =>
        cases ly with
        | zero => exact PUnit.ext _ _
        | succ _ =>
          cases lx with
          | zero => exact Fin.elim0 (FinInj.toEmbedding g.unop 0)
          | succ _ => exact Subtype.ext (Function.Embedding.ext fun _ ↦ rfl)

/-- On positive-rank cells, `branchComplexMap f hf` postcomposes the vertex embedding with `f`. -/
@[simp]
theorem branchComplexMap_app_succ_val {κ : Type u} {K : PreAbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex κ} (f : ι ↪ κ) (hf : ∀ σ ∈ K, σ.map f ∈ L)
    (n : ℕ) (c : K.branchComplex.cell (n + 1)) :
    ((branchComplexMap f hf).app (op ⟨n + 1⟩) c).val = c.val.trans f := (rfl)

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type u} (K : AbstractSimplicialComplex ι)

attribute [local instance] Classical.decEq

private lemma isEmpty_stdSimplex_zero : IsEmpty (StdSimplex ℝ (Fin 0)) :=
  ⟨fun w ↦ by have h := w.total_of_fintype; simp at h⟩

private noncomputable def stdSimplexOfStandardSimplex {n : ℕ} (a : Fin (n + 1) ↪ ι)
    (y : StandardSimplex (Finset.univ.map a)) : StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦ y.val (a i)
  nonneg i := by
    rw [Finsupp.coe_equivFunOnFinite_symm]
    exact StandardSimplex.nonneg y (a i)
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    have hsum : ∑ i : Fin (n + 1), y.val (a i) = ∑ v ∈ Finset.univ.map a, y.val v :=
      (Finset.sum_map Finset.univ a y.val).symm
    rw [hsum, ← Finset.sum_subset (StandardSimplex.support_subset y)
      (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv)]
    exact StandardSimplex.sum_eq_one y

private lemma weights_stdSimplexOfStandardSimplex {n : ℕ} (a : Fin (n + 1) ↪ ι)
    (y : StandardSimplex (Finset.univ.map a)) (i : Fin (n + 1)) :
    (stdSimplexOfStandardSimplex a y).weights i = y.val (a i) := by
  simp [stdSimplexOfStandardSimplex]

private lemma weights_map_stdSimplexOfStandardSimplex {n : ℕ} (a : Fin (n + 1) ↪ ι)
    (y : StandardSimplex (Finset.univ.map a)) :
    ((stdSimplexOfStandardSimplex a y).map a).weights = y.val := by
  ext v
  rw [StdSimplex.weights_map]
  by_cases hv : v ∈ Finset.univ.map a
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
    rw [Finsupp.mapDomain_apply_of_injective a.injective, weights_stdSimplexOfStandardSimplex]
  · rw [Finsupp.mapDomain_of_notMem_range]
    · exact (Finsupp.notMem_support_iff.mp fun h ↦ hv (StandardSimplex.support_subset y h)).symm
    · rintro ⟨i, rfl⟩
      exact hv (Finset.mem_map_of_mem a (Finset.mem_univ i))

private lemma continuous_stdSimplexOfStandardSimplex {n : ℕ} (a : Fin (n + 1) ↪ ι) :
    Continuous (stdSimplexOfStandardSimplex a) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff,
    continuous_pi_iff]
  intro i
  exact ((continuous_apply (a i)).comp continuous_induced_dom).congr fun y ↦
    (weights_stdSimplexOfStandardSimplex a y i).symm

private lemma map_mem_standardSimplex {n : ℕ} (a : Fin (n + 1) ↪ ι)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (w.map a).weights ∈
      convexHull ℝ ((Finset.univ.map a).image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  rw [Finset.coe_image, mem_standardSimplex_iff]
  refine ⟨(w.map a).weights_nonneg, (w.map a).total, fun v hv ↦ ?_⟩
  rw [StdSimplex.support_weights_map] at hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_map_of_mem a (Finset.mem_univ i)

private noncomputable def dualComplexToRealizationAux :
    ∀ {n : ℕ}, K.toPreAbstractSimplicialComplex.branchComplex.cell n →
      StdSimplex ℝ (Fin n) → K.Realization
  | 0, _, w => isEmpty_stdSimplex_zero.elim w
  | _ + 1, c, w =>
      ⟨(w.map c.val).weights,
        mem_realization_iff.mpr ⟨Finset.univ.map c.val, c.property,
          map_mem_standardSimplex c.val w⟩⟩

private lemma dualComplexToRealizationAux_compat {m n : ℕ} (g : Fin m ↪ Fin n)
    (c : K.toPreAbstractSimplicialComplex.branchComplex.cell n) (w : StdSimplex ℝ (Fin m)) :
    dualComplexToRealizationAux K (K.toPreAbstractSimplicialComplex.branchComplex.restrict g c) w =
      dualComplexToRealizationAux K c (w.map g) := by
  cases m with
  | zero => exact isEmpty_stdSimplex_zero.elim w
  | succ _ =>
    cases n with
    | zero => exact Fin.elim0 (g 0)
    | succ _ =>
      apply Subtype.ext
      change ((w.map (K.toPreAbstractSimplicialComplex.branchComplex.restrict g c).val).weights) =
        ((w.map g).map c.val).weights
      rw [K.toPreAbstractSimplicialComplex.branchComplex_restrict_succ_val]
      exact congrArg StdSimplex.weights (StdSimplex.map_comp w g c.val)

/-- Canonical map from the dual complex of `K.branchComplex` to the geometric realization `|K|`.
-/
noncomputable def dualComplexToRealization :
    DualComplex K.toPreAbstractSimplicialComplex.branchComplex → K.Realization :=
  DualComplex.lift (dualComplexToRealizationAux K) (dualComplexToRealizationAux_compat K)

/-- On positive-rank generators, `dualComplexToRealization` maps `(c, w)` to the barycentric
weights of `w.map c.val`. -/
@[simp]
theorem dualComplexToRealization_mk_val {n : ℕ}
    (c : K.toPreAbstractSimplicialComplex.branchComplex.cell (n + 1))
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (K.dualComplexToRealization (DualComplex.mk c w) : ι →₀ ℝ) = (w.map c.val).weights := by
  rw [dualComplexToRealization, DualComplex.lift_mk]; rfl

/-- The canonical map `dualComplexToRealization` is continuous. -/
@[fun_prop]
theorem continuous_dualComplexToRealization : Continuous K.dualComplexToRealization := by
  refine DualComplex.continuous_lift _ _ fun {n} c ↦ ?_
  cases n with
  | zero => exact continuous_iff_continuousAt.mpr fun w ↦ isEmpty_stdSimplex_zero.elim w
  | succ _ =>
    let σ : Face K := ⟨Finset.univ.map c.val, c.property⟩
    let φ : StdSimplex ℝ (Fin _) → StandardSimplex σ.val :=
      fun w ↦ ⟨(w.map c.val).weights, map_mem_standardSimplex c.val w⟩
    have hφ : Continuous φ := continuous_induced_rng.mpr <| continuous_pi fun v ↦ by
      by_cases hv : v ∈ Finset.univ.map c.val
      · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
        exact (StdSimplex.continuous_weights_apply ℝ i).congr fun w ↦ by
          change w.weights i = (w.map c.val).weights (c.val i)
          rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective c.val.injective]
      · exact (continuous_const (y := (0 : ℝ))).congr fun w ↦ by
          change (0 : ℝ) = (w.map c.val).weights v
          rw [StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range]
          rintro ⟨i, rfl⟩
          exact hv (Finset.mem_map_of_mem c.val (Finset.mem_univ i))
    have hcomp : dualComplexToRealizationAux K c = K.faceInclusion σ ∘ φ :=
      funext fun w ↦ Subtype.ext (faceInclusion_val K σ (φ w)).symm
    rw [hcomp]
    exact (continuous_faceInclusion K σ).comp hφ

private lemma support_mem_and_nonempty (x : K.Realization) :
    x.val.support ∈ K ∧ x.val.support.Nonempty := by
  obtain ⟨σ, hσ, hx⟩ := mem_realization_iff.mp x.property
  rw [Finset.coe_image, mem_standardSimplex_iff] at hx
  have hne : x.val.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have := hx.2.1; simp [Finsupp.sum, hempty] at this
  exact ⟨(K.isRelLowerSet_faces hσ).2 hx.2.2 hne, hne⟩

private lemma mem_convexHull_support (x : K.Realization) :
    x.val ∈ convexHull ℝ
      (x.val.support.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  obtain ⟨σ, -, hσ⟩ := mem_realization_iff.mp x.property
  rw [Finset.coe_image, mem_standardSimplex_iff] at hσ
  rw [Finset.coe_image, mem_standardSimplex_iff]
  exact ⟨hσ.1, hσ.2.1, Finset.Subset.rfl⟩

private noncomputable def faceEmbedding (σ : Finset ι) (hne : σ.Nonempty) :
    Σ k : ℕ, {a : Fin (k + 1) ↪ ι // Finset.univ.map a = σ} :=
  let h := Nat.exists_eq_succ_of_ne_zero hne.card_ne_zero
  let e : Fin (h.choose + 1) ≃ σ :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe σ).trans h.choose_spec)).symm
  ⟨h.choose, e.toEmbedding.trans (Function.Embedding.subtype _), by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp⟩⟩⟩

/-- Canonical inverse map from the geometric realization `|K|` to the dual complex of
`K.branchComplex`. -/
noncomputable def realizationToDualComplex (x : K.Realization) :
    DualComplex K.toPreAbstractSimplicialComplex.branchComplex :=
  let h := K.support_mem_and_nonempty x
  let p := faceEmbedding x.val.support h.2
  let b := p.2.val
  let hb : Finset.univ.map b = x.val.support := p.2.property
  let hx : x.val ∈ convexHull ℝ
      ((Finset.univ.map b).image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) :=
    hb.symm ▸ K.mem_convexHull_support x
  let c : K.toPreAbstractSimplicialComplex.branchComplex.cell (p.1 + 1) := ⟨b, hb.symm ▸ h.1⟩
  DualComplex.mk c (stdSimplexOfStandardSimplex b ⟨x.val, hx⟩)

private lemma realizationToDualComplex_eq (x : K.Realization) :
    ∃ (m : ℕ) (c : K.toPreAbstractSimplicialComplex.branchComplex.cell (m + 1))
      (z : StandardSimplex (Finset.univ.map c.val)),
      z.val = x.val ∧ Finset.univ.map c.val = x.val.support ∧
        K.realizationToDualComplex x = DualComplex.mk c (stdSimplexOfStandardSimplex c.val z) := by
  let h := K.support_mem_and_nonempty x
  let p := faceEmbedding x.val.support h.2
  let c : K.toPreAbstractSimplicialComplex.branchComplex.cell (p.1 + 1) :=
    ⟨p.2.val, p.2.property.symm ▸ h.1⟩
  exact ⟨p.1, c, ⟨x.val, p.2.property.symm ▸ K.mem_convexHull_support x⟩, rfl, p.2.property, rfl⟩

private lemma realizationToDualComplex_faceInclusion_of_map {n : ℕ} (a : Fin (n + 1) ↪ ι)
    (ha : Finset.univ.map a ∈ K) (y : StandardSimplex (Finset.univ.map a)) :
    let ca : K.toPreAbstractSimplicialComplex.branchComplex.cell (n + 1) := ⟨a, ha⟩
    K.realizationToDualComplex (K.faceInclusion ⟨Finset.univ.map a, ha⟩ y) =
      DualComplex.mk ca (stdSimplexOfStandardSimplex a y) := by
  intro ca
  let x := K.faceInclusion ⟨Finset.univ.map a, ha⟩ y
  obtain ⟨m, cb, z, hzval, hsup, hlhs⟩ := K.realizationToDualComplex_eq x
  have hxval : x.val = y.val := faceInclusion_val K ⟨Finset.univ.map a, ha⟩ y
  have hmem_a (i : Fin (m + 1)) : ∃ j : Fin (n + 1), a j = cb.val i := by
    have hbi : cb.val i ∈ x.val.support := hsup ▸ Finset.mem_map_of_mem cb.val (Finset.mem_univ i)
    rw [hxval] at hbi
    exact (Finset.mem_map.mp (StandardSimplex.support_subset y hbi)).imp fun _ hj ↦ hj.2
  let g : Fin (m + 1) ↪ Fin (n + 1) :=
    ⟨fun i ↦ (hmem_a i).choose, fun i₁ i₂ heq ↦
      cb.val.injective (((hmem_a i₁).choose_spec.symm.trans (congrArg a heq)).trans
        (hmem_a i₂).choose_spec)⟩
  have hga (i : Fin (m + 1)) : a (g i) = cb.val i := (hmem_a i).choose_spec
  have hcell : K.toPreAbstractSimplicialComplex.branchComplex.restrict g ca = cb :=
    Subtype.ext <| (K.toPreAbstractSimplicialComplex.branchComplex_restrict_succ_val g ca).trans
      (Function.Embedding.ext hga)
  have hres := DualComplex.mk_restrict g ca (stdSimplexOfStandardSimplex cb.val z)
  rw [hcell] at hres
  have hw : (stdSimplexOfStandardSimplex cb.val z).map g = stdSimplexOfStandardSimplex a y := by
    apply StdSimplex.map_injective a.injective
    apply StdSimplex.ext
    rw [← StdSimplex.map_comp, show a ∘ g = cb.val from funext hga,
      weights_map_stdSimplexOfStandardSimplex, weights_map_stdSimplexOfStandardSimplex, hzval, hxval]
  exact hlhs.trans (hres.trans (congrArg (DualComplex.mk ca) hw))

/-- The canonical inverse map `realizationToDualComplex` is continuous. -/
@[fun_prop]
theorem continuous_realizationToDualComplex : Continuous K.realizationToDualComplex := by
  refine continuous_iff_faceInclusion.mpr fun σ ↦ ?_
  let p := faceEmbedding σ.val (K.isRelLowerSet_faces σ.property).1
  let a := p.2.val
  have ha_eq : Finset.univ.map a = σ.val := p.2.property
  have ha : Finset.univ.map a ∈ K := ha_eq.symm ▸ σ.property
  let ca : K.toPreAbstractSimplicialComplex.branchComplex.cell (p.1 + 1) := ⟨a, ha⟩
  let castSimplex : StandardSimplex σ.val → StandardSimplex (Finset.univ.map a) :=
    fun y ↦ ⟨y.val, ha_eq.symm ▸ y.property⟩
  have hcast : Continuous castSimplex := continuous_induced_rng.mpr continuous_induced_dom
  have hcomp : K.realizationToDualComplex ∘ K.faceInclusion σ =
      DualComplex.mk ca ∘ stdSimplexOfStandardSimplex a ∘ castSimplex := by
    funext y
    have hy : K.faceInclusion σ y = K.faceInclusion ⟨Finset.univ.map a, ha⟩ (castSimplex y) :=
      Subtype.ext (by simp [castSimplex])
    rw [Function.comp_apply, hy, K.realizationToDualComplex_faceInclusion_of_map a ha]
    rfl
  rw [hcomp]
  exact (DualComplex.continuous_mk ca).comp
    ((continuous_stdSimplexOfStandardSimplex a).comp hcast)

/-- `realizationToDualComplex` is a right inverse to `dualComplexToRealization`. -/
theorem dualComplexToRealization_realizationToDualComplex (x : K.Realization) :
    K.dualComplexToRealization (K.realizationToDualComplex x) = x := by
  obtain ⟨_, c, z, hzval, -, hEq⟩ := K.realizationToDualComplex_eq x
  apply Subtype.ext
  rw [hEq, dualComplexToRealization_mk_val, weights_map_stdSimplexOfStandardSimplex, hzval]

/-- `realizationToDualComplex` is a left inverse to `dualComplexToRealization`. -/
theorem realizationToDualComplex_dualComplexToRealization
    (z : DualComplex K.toPreAbstractSimplicialComplex.branchComplex) :
    K.realizationToDualComplex (K.dualComplexToRealization z) = z := by
  refine DualComplex.ind (fun {n} c w ↦ ?_) z
  cases n with
  | zero => exact isEmpty_stdSimplex_zero.elim w
  | succ _ =>
    let y : StandardSimplex (Finset.univ.map c.val) :=
      ⟨(w.map c.val).weights, map_mem_standardSimplex c.val w⟩
    have hpt : K.dualComplexToRealization (DualComplex.mk c w) =
        K.faceInclusion ⟨Finset.univ.map c.val, c.property⟩ y :=
      Subtype.ext (by rw [dualComplexToRealization_mk_val, faceInclusion_val])
    rw [hpt]
    refine (K.realizationToDualComplex_faceInclusion_of_map c.val c.property y).trans ?_
    refine congrArg (DualComplex.mk c) ?_
    apply StdSimplex.map_injective c.val.injective
    apply StdSimplex.ext
    exact weights_map_stdSimplexOfStandardSimplex c.val y

/-- **Simplicial-complex comparison.** For every abstract simplicial complex `K`, the dual complex
of `K.branchComplex` is canonically homeomorphic to the geometric realization `K.Realization`. -/
noncomputable def dualComplexHomeomorphRealization :
    DualComplex K.toPreAbstractSimplicialComplex.branchComplex ≃ₜ K.Realization where
  toFun := K.dualComplexToRealization
  invFun := K.realizationToDualComplex
  left_inv := K.realizationToDualComplex_dualComplexToRealization
  right_inv := K.dualComplexToRealization_realizationToDualComplex
  continuous_toFun := K.continuous_dualComplexToRealization
  continuous_invFun := K.continuous_realizationToDualComplex

@[simp]
theorem dualComplexHomeomorphRealization_apply
    (z : DualComplex K.toPreAbstractSimplicialComplex.branchComplex) :
    K.dualComplexHomeomorphRealization z = K.dualComplexToRealization z := (rfl)

@[simp]
theorem dualComplexHomeomorphRealization_symm_apply (x : K.Realization) :
    K.dualComplexHomeomorphRealization.symm x = K.realizationToDualComplex x := (rfl)

/-- The dual complex of an abstract simplicial complex is Hausdorff. -/
instance instT2SpaceDualComplexBranchComplex :
    T2Space (DualComplex K.toPreAbstractSimplicialComplex.branchComplex) :=
  K.dualComplexHomeomorphRealization.isEmbedding.t2Space

end AbstractSimplicialComplex
