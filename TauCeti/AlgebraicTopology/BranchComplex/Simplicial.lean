/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.BranchComplex.DualComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
import TauCeti.Data.Finset.Equiv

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
        -- Evaluate the restricted cell at `i` to expose the underlying identity embedding.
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
              -- Evaluate the restricted cell at `i` to expose the composite embedding.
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
  -- Restriction uses `f` via its image in the category of finite injections.
  change (FinInj.toEmbedding (FinInj.homMk f)).trans c.val = f.trans c.val
  rw [FinInj.toEmbedding_homMk]

/-- Every cell of `K.branchComplex` has trivial stabilizer under the symmetric-group action. -/
@[simp]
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
    exact ⟨⟨σ.embeddingOfCardEq hcard, (σ.map_univ_embeddingOfCardEq hcard).symm ▸ hσ⟩⟩

/-- The dual dimension of `K.branchComplex` is `⊥` iff `K` is the void precomplex. -/
theorem dualDim_branchComplex_eq_bot_iff : K.branchComplex.dualDim = ⊥ ↔ K = ⊥ := by
  rw [BranchComplex.dualDim_eq_bot_iff]
  constructor
  · intro h
    apply PreAbstractSimplicialComplex.ext; ext σ
    simp only [mem_faces, notMem_bot, iff_false]
    intro hσ
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (K.isRelLowerSet_faces hσ).1.card_ne_zero
    obtain ⟨c⟩ := (K.nonempty_branchComplex_cell_succ_iff n).mpr ⟨σ, hσ, hn⟩
    exact (h n).false c
  · rintro rfl n
    exact not_nonempty_iff.mp fun hn ↦ by
      obtain ⟨σ, hσ, -⟩ := (nonempty_branchComplex_cell_succ_iff ⊥ n).mp hn
      exact notMem_bot hσ

/-- The action on cells of a simplicial map that is injective on each face. -/
@[expose] def branchComplexMapObj {κ : Type u} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (f : SimplicialMap K L) (hf : ∀ σ ∈ K, Set.InjOn f σ) :
    ∀ n : ℕ, K.branchComplexObj n → L.branchComplexObj n
  | 0, _ => PUnit.unit
  | _ + 1, c =>
    let a := c.val
    let b := Finset.univ.map a
    let e : Fin _ ↪ κ := ⟨f ∘ a, fun i j h ↦ a.injective (hf b c.property
      (Finset.mem_map_of_mem a (Finset.mem_univ i))
      (Finset.mem_map_of_mem a (Finset.mem_univ j)) h)⟩
    ⟨e, by
      have hb : Finset.univ.map e = b.image f := by
        ext x
        simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and, b]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨a i, ⟨i, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, rfl⟩
      rw [hb]
      exact f.map_face c.property⟩

/-- A simplicial map that is injective on each face induces a morphism of branch complexes. -/
@[expose] def branchComplexMap {κ : Type u} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (f : SimplicialMap K L) (hf : ∀ σ ∈ K, Set.InjOn f σ) :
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
    [DecidableEq κ] {L : PreAbstractSimplicialComplex κ} (f : SimplicialMap K L)
    (hf : ∀ σ ∈ K, Set.InjOn f σ) (n : ℕ) (c : K.branchComplex.cell (n + 1))
    (i : Fin (n + 1)) :
    ((branchComplexMap f hf).app (op ⟨n + 1⟩) c).val i = f (c.val i) := (rfl)

/-- The identity simplicial map induces the identity on the associated branch complex. -/
@[simp]
theorem branchComplexMap_id [DecidableEq ι] :
    branchComplexMap (SimplicialMap.id K) (fun σ _ ↦ by
      simpa only [SimplicialMap.coe_id] using Set.injOn_id (σ : Set ι)) = 𝟙 K.branchComplex := by
  ext X c
  cases X with | op X => cases X with | mk n =>
    cases n with
    | zero => exact PUnit.ext _ _
    | succ _ =>
      refine Subtype.ext (Function.Embedding.ext fun i ↦ ?_)
      -- Evaluating the induced cell map gives the underlying identity simplicial map.
      change SimplicialMap.id K (c.val i) = c.val i
      exact SimplicialMap.id_apply _

/-- The branch-complex morphism of a composite is the composite of the induced morphisms. -/
@[simp]
theorem branchComplexMap_comp {κ υ : Type u} [DecidableEq κ] [DecidableEq υ]
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    {M : PreAbstractSimplicialComplex υ} (f : SimplicialMap K L) (g : SimplicialMap L M)
    (hf : ∀ σ ∈ K, Set.InjOn f σ) (hg : ∀ σ ∈ L, Set.InjOn g σ) :
    branchComplexMap (g.comp f) (fun σ hσ ↦ by
      rw [SimplicialMap.coe_comp]
      exact (hg _ (f.map_face hσ)).comp (hf _ hσ)
        (fun _ hx ↦ Finset.mem_image_of_mem f hx)) =
      branchComplexMap f hf ≫ branchComplexMap g hg := by
  ext X c
  cases X with | op X => cases X with | mk n =>
    cases n with
    | zero => exact PUnit.ext _ _
    | succ _ =>
      refine Subtype.ext (Function.Embedding.ext fun i ↦ ?_)
      -- Evaluating the induced cell maps reduces the equality to composition on vertices.
      change (g.comp f) (c.val i) = g (f (c.val i))
      exact SimplicialMap.comp_apply _ _ _

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type u} (K : AbstractSimplicialComplex ι)

attribute [local instance] Classical.decEq

private noncomputable def faceEquiv {n : ℕ} (a : Fin n ↪ ι) :
    Fin n ≃ (Finset.univ.map a : Finset ι) :=
  (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans (Finset.univ.equivMap a)

private noncomputable def standardSimplexOfStdSimplex {n : ℕ} (a : Fin n ↪ ι) :
    StdSimplex ℝ (Fin n) → StandardSimplex (Finset.univ.map a) :=
  (Finset.standardSimplexHomeomorph (Finset.univ.map a)).symm ∘ StdSimplex.map (faceEquiv a)

private lemma standardSimplexOfStdSimplex_val {n : ℕ} (a : Fin n ↪ ι)
    (w : StdSimplex ℝ (Fin n)) :
    (standardSimplexOfStdSimplex a w).val = (w.map a).weights := by
  rw [standardSimplexOfStdSimplex, Function.comp_apply, Finset.standardSimplexHomeomorph_symm_val,
    StdSimplex.weights_map, ← Finsupp.mapDomain_comp]
  rfl

private noncomputable def stdSimplexOfStandardSimplex {n : ℕ} (a : Fin n ↪ ι)
    (y : StandardSimplex (Finset.univ.map a)) : StdSimplex ℝ (Fin n) :=
  (Finset.standardSimplexHomeomorph (Finset.univ.map a) y).map (faceEquiv a).symm

private lemma weights_map_stdSimplexOfStandardSimplex {n : ℕ} (a : Fin n ↪ ι)
    (y : StandardSimplex (Finset.univ.map a)) :
    ((stdSimplexOfStandardSimplex a y).map a).weights = y.val := by
  have ha : a ∘ (faceEquiv a).symm = Subtype.val :=
    funext fun v ↦ congrArg Subtype.val ((faceEquiv a).apply_symm_apply v)
  rw [stdSimplexOfStandardSimplex, ← StdSimplex.map_comp, ha, StdSimplex.weights_map,
    ← Finset.standardSimplexHomeomorph_symm_val, Homeomorph.symm_apply_apply]

private lemma continuous_stdSimplexOfStandardSimplex {n : ℕ} (a : Fin n ↪ ι) :
    Continuous (stdSimplexOfStandardSimplex a) :=
  (StdSimplex.continuous_map ℝ _).comp (Finset.standardSimplexHomeomorph _).continuous

private noncomputable def dualComplexToRealizationAux :
    ∀ {n : ℕ}, K.toPreAbstractSimplicialComplex.branchComplex.cell n →
      StdSimplex ℝ (Fin n) → K.Realization
  | 0, _, w => isEmptyElim w
  | _ + 1, c, w =>
    K.faceInclusion ⟨Finset.univ.map c.val, c.property⟩ (standardSimplexOfStdSimplex c.val w)

private lemma dualComplexToRealizationAux_succ_val {n : ℕ}
    (c : K.toPreAbstractSimplicialComplex.branchComplex.cell (n + 1))
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (dualComplexToRealizationAux K c w).val = (w.map c.val).weights :=
  (faceInclusion_val K _ _).trans (standardSimplexOfStdSimplex_val c.val w)

private lemma dualComplexToRealizationAux_compat {m n : ℕ} (g : Fin m ↪ Fin n)
    (c : K.toPreAbstractSimplicialComplex.branchComplex.cell n) (w : StdSimplex ℝ (Fin m)) :
    dualComplexToRealizationAux K (K.toPreAbstractSimplicialComplex.branchComplex.restrict g c) w =
      dualComplexToRealizationAux K c (w.map g) := by
  cases m with
  | zero => exact isEmptyElim w
  | succ _ =>
    cases n with
    | zero => exact Fin.elim0 (g 0)
    | succ _ =>
      apply Subtype.ext
      rw [dualComplexToRealizationAux_succ_val, dualComplexToRealizationAux_succ_val,
        K.toPreAbstractSimplicialComplex.branchComplex_restrict_succ_val]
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
  rw [dualComplexToRealization, DualComplex.lift_mk, dualComplexToRealizationAux_succ_val]

/-- The canonical map `dualComplexToRealization` is continuous. -/
@[fun_prop]
theorem continuous_dualComplexToRealization : Continuous K.dualComplexToRealization := by
  refine DualComplex.continuous_lift _ _ fun {n} c ↦ ?_
  cases n with
  | zero => exact continuous_iff_continuousAt.mpr fun w ↦ isEmptyElim w
  | succ _ =>
    exact (continuous_faceInclusion K _).comp
      ((Finset.standardSimplexHomeomorph _).symm.continuous.comp (StdSimplex.continuous_map ℝ _))

private noncomputable def faceEmbedding (σ : Finset ι) (hne : σ.Nonempty) :
    Σ k : ℕ, {a : Fin (k + 1) ↪ ι // Finset.univ.map a = σ} :=
  let h := Nat.exists_eq_succ_of_ne_zero hne.card_ne_zero
  ⟨h.choose, σ.embeddingOfCardEq h.choose_spec, σ.map_univ_embeddingOfCardEq h.choose_spec⟩

/-- Canonical inverse map from the geometric realization `|K|` to the dual complex of
`K.branchComplex`. -/
noncomputable def realizationToDualComplex (x : K.Realization) :
    DualComplex K.toPreAbstractSimplicialComplex.branchComplex :=
  let p := faceEmbedding x.val.support (K.support_nonempty x)
  let b := p.2.val
  let hb : Finset.univ.map b = x.val.support := p.2.property
  let hx : x.val ∈ convexHull ℝ
      ((Finset.univ.map b).image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) :=
    hb.symm ▸ (by simpa only [carrier_val] using K.mem_convexHull_carrier x)
  let c : K.toPreAbstractSimplicialComplex.branchComplex.cell (p.1 + 1) :=
    ⟨b, hb.symm ▸ K.support_mem x⟩
  DualComplex.mk c (stdSimplexOfStandardSimplex b ⟨x.val, hx⟩)

private lemma realizationToDualComplex_eq (x : K.Realization) :
    ∃ (m : ℕ) (c : K.toPreAbstractSimplicialComplex.branchComplex.cell (m + 1))
      (z : StandardSimplex (Finset.univ.map c.val)),
      z.val = x.val ∧ Finset.univ.map c.val = x.val.support ∧
        K.realizationToDualComplex x = DualComplex.mk c (stdSimplexOfStandardSimplex c.val z) := by
  let p := faceEmbedding x.val.support (K.support_nonempty x)
  let c : K.toPreAbstractSimplicialComplex.branchComplex.cell (p.1 + 1) :=
    ⟨p.2.val, p.2.property.symm ▸ K.support_mem x⟩
  have hx : x.val ∈ convexHull ℝ
      ((Finset.univ.map c.val).image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) :=
    p.2.property.symm ▸ (by simpa only [carrier_val] using K.mem_convexHull_carrier x)
  exact ⟨p.1, c, ⟨x.val, hx⟩, rfl, p.2.property, rfl⟩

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
    rw [← StdSimplex.map_comp, show a ∘ g = cb.val from funext hga]
    simp only [weights_map_stdSimplexOfStandardSimplex, hzval, hxval]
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
    simp only [Function.comp_apply, ca]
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
  | zero => exact isEmptyElim w
  | succ _ =>
    let y := standardSimplexOfStdSimplex c.val w
    have hpt : K.dualComplexToRealization (DualComplex.mk c w) =
        K.faceInclusion ⟨Finset.univ.map c.val, c.property⟩ y :=
      Subtype.ext (by
        rw [dualComplexToRealization_mk_val, faceInclusion_val, standardSimplexOfStdSimplex_val])
    rw [hpt]
    refine (K.realizationToDualComplex_faceInclusion_of_map c.val c.property y).trans ?_
    refine congrArg (DualComplex.mk c) ?_
    apply StdSimplex.map_injective c.val.injective
    apply StdSimplex.ext
    rw [weights_map_stdSimplexOfStandardSimplex, standardSimplexOfStdSimplex_val]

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
