/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.BranchComplex.DualComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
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

* `dualDim_branchComplex` identifies `K.branchComplex.dualDim` with `K.dimension`.
* A simplicial map that is injective on each face induces `SimplicialMap.branchComplexMap`,
  which preserves identities and composition (`branchComplexMap_id`, `branchComplexMap_comp`).
  The homeomorphism `dualComplexHomeomorphRealization` intertwines the induced map of dual
  complexes with `realizationMap` (`dualComplexToRealization_map`).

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
private def branchComplexObj (n : ℕ) : Type u :=
  match n with
  | 0 => PUnit.{u + 1}
  | n + 1 => {a : Fin (n + 1) ↪ ι // Finset.univ.map a ∈ K}

/-- The branch complex associated to a pre-abstract simplicial complex `K`: its `0`-cells are a
singleton and its `(n + 1)`-cells are ordered injective tuples of vertices spanning a face of `K`.
-/
def branchComplex : BranchComplex.{u} where
  obj n := K.branchComplexObj n.unop.len
  map f := TypeCat.ofHom <|
    let restrict {m n : ℕ} (g : Fin m ↪ Fin n) : K.branchComplexObj n → K.branchComplexObj m :=
      match m, n with
      | 0, _ => fun _ ↦ PUnit.unit
      | _ + 1, 0 => fun _ ↦ Fin.elim0 (g 0)
      | _ + 1, _ + 1 => fun c ↦
        ⟨g.trans c.val, (K.isRelLowerSet_faces c.property).2
          (by rw [← Finset.map_map, Finset.map_subset_map]; exact Finset.subset_univ _)
          (Finset.univ.map_nonempty.mpr ⟨0, Finset.mem_univ _⟩)⟩
    restrict (FinInj.toEmbedding f.unop)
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

/-- A positive-rank cell of `K.branchComplex` is equivalent to an ordered vertex tuple
spanning a face of `K`. Use the inverse equivalence to construct a cell from such a tuple. -/
noncomputable def branchComplexCellSuccEquiv (n : ℕ) :
    K.branchComplex.cell (n + 1) ≃ {a : Fin (n + 1) ↪ ι // Finset.univ.map a ∈ K} :=
  Equiv.refl _

/-- Two positive-rank cells with the same vertex embedding coincide. -/
theorem branchComplex_cell_succ_ext {n : ℕ} {c d : K.branchComplex.cell (n + 1)}
    (h : (K.branchComplexCellSuccEquiv n c).val = (K.branchComplexCellSuccEquiv n d).val) :
    c = d :=
  (K.branchComplexCellSuccEquiv n).injective (Subtype.ext h)

/-- `K.branchComplex` has a unique `0`-cell. -/
noncomputable instance instUniqueBranchComplexCellZero : Unique (K.branchComplex.cell 0) :=
  inferInstanceAs (Unique PUnit.{u + 1})

/-- Restriction of a positive-rank cell of `K.branchComplex` precomposes its vertex embedding. -/
@[simp]
theorem branchComplex_restrict_succ_val {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1))
    (c : K.branchComplex.cell (n + 1)) :
    (K.branchComplexCellSuccEquiv m (K.branchComplex.restrict f c)).val =
      f.trans (K.branchComplexCellSuccEquiv n c).val := by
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
      have hi := congrArg (fun d ↦ (K.branchComplexCellSuccEquiv k d).val i) h
      rw [branchComplex_restrict_succ_val, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding] at hi
      exact congrArg Fin.val ((K.branchComplexCellSuccEquiv k c).val.injective hi)
  · rintro rfl
    rw [Equiv.Perm.one_def, Equiv.refl_toEmbedding, K.branchComplex.restrict_id]

/-- `K.branchComplex` has a cell of rank `n + 1` iff `K` has a face of cardinality `n + 1`. -/
theorem nonempty_branchComplex_cell_succ_iff (n : ℕ) :
    Nonempty (K.branchComplex.cell (n + 1)) ↔ ∃ σ ∈ K, σ.card = n + 1 := by
  constructor
  · rintro ⟨c⟩
    let a := K.branchComplexCellSuccEquiv n c
    exact ⟨Finset.univ.map a.val, a.property, by simp⟩
  · rintro ⟨σ, hσ, hcard⟩
    obtain ⟨a, ha⟩ :=
      Function.Embedding.exists_of_card_eq_finset ((Fintype.card_fin _).trans hcard.symm)
    exact ⟨(K.branchComplexCellSuccEquiv n).symm ⟨a, ha.symm ▸ hσ⟩⟩

/-- The dual dimension of `K.branchComplex` equals the dimension of `K` in `WithBot ℕ∞`.
Rank-`n + 1` cells correspond to `n`-dimensional faces, including when `K` is unbounded. -/
@[simp] theorem dualDim_branchComplex : K.branchComplex.dualDim = K.dimension := by
  apply le_antisymm
  · refine BranchComplex.dualDim_le_iff.mpr fun n hn ↦ ?_
    obtain ⟨σ, hσ, hcard⟩ := (K.nonempty_branchComplex_cell_succ_iff n).mp hn
    simpa only [hcard, Nat.add_sub_cancel] using le_dimension hσ
  · refine dimension_le_iff.mpr fun σ hσ ↦ ?_
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (K.isRelLowerSet_faces hσ).1.card_ne_zero
    rw [hn, Nat.succ_sub_one]
    exact BranchComplex.le_dualDim ((K.nonempty_branchComplex_cell_succ_iff n).mpr ⟨σ, hσ, hn⟩)

/-- The dual dimension of `K.branchComplex` is `⊥` iff `K` is the void precomplex. -/
theorem dualDim_branchComplex_eq_bot_iff : K.branchComplex.dualDim = ⊥ ↔ K = ⊥ := by
  rw [dualDim_branchComplex, dimension_eq_bot_iff]

end PreAbstractSimplicialComplex

namespace TauCeti.PreAbstractSimplicialComplex.SimplicialMap

open _root_.PreAbstractSimplicialComplex (SimplicialMap)

variable {ι : Type u} (K : _root_.PreAbstractSimplicialComplex ι)

/-- The action on cells of a simplicial map that is injective on each face. -/
private def branchComplexMapObj {κ : Type u} [DecidableEq κ]
    {K : _root_.PreAbstractSimplicialComplex ι} {L : _root_.PreAbstractSimplicialComplex κ}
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
        classical
        rw [Finset.map_eq_image, show b = Finset.univ.image a from Finset.map_eq_image a _,
          Finset.image_image]
        -- The new embedding has the composite as its underlying function.
        rfl
      rw [hb]
      exact f.map_face c.property⟩

/-- A simplicial map that is injective on each face induces a morphism of branch complexes. -/
def branchComplexMap {κ : Type u} [DecidableEq κ]
    {K : _root_.PreAbstractSimplicialComplex ι} {L : _root_.PreAbstractSimplicialComplex κ}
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
          | succ _ =>
            -- On positive ranks, the TypeCat maps compose the underlying vertex embeddings.
            exact Subtype.ext (Function.Embedding.ext fun _ ↦ rfl)

/-- On positive-rank cells, `branchComplexMap f hf` postcomposes the vertex embedding with `f`. -/
@[simp]
theorem branchComplexMap_app_succ_val {κ : Type u} {K : _root_.PreAbstractSimplicialComplex ι}
    [DecidableEq κ] {L : _root_.PreAbstractSimplicialComplex κ} (f : SimplicialMap K L)
    (hf : ∀ σ ∈ K, Set.InjOn f σ) (n : ℕ) (c : K.branchComplex.cell (n + 1))
    (i : Fin (n + 1)) :
    (L.branchComplexCellSuccEquiv n ((branchComplexMap f hf).app (op ⟨n + 1⟩) c)).val i =
      f ((K.branchComplexCellSuccEquiv n c).val i) := (rfl)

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
    {K : _root_.PreAbstractSimplicialComplex ι} {L : _root_.PreAbstractSimplicialComplex κ}
    {M : _root_.PreAbstractSimplicialComplex υ} (f : SimplicialMap K L) (g : SimplicialMap L M)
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

end TauCeti.PreAbstractSimplicialComplex.SimplicialMap

namespace AbstractSimplicialComplex

variable {ι : Type u} (K : AbstractSimplicialComplex ι)

attribute [local instance] Classical.decEq

private noncomputable abbrev enumeratedFaceHomeomorph {n : ℕ} (a : Fin (n + 1) ↪ ι)
    (ha : Finset.univ.map a ∈ K) :
    StdSimplex ℝ (Fin (n + 1)) ≃ₜ {x : K.Realization // x.val.support ⊆ Finset.univ.image a} :=
  realizationTopHomeomorphStdSimplex.symm.trans
    (realizationTopHomeomorphFace K a (Finset.map_eq_image a _ ▸ ha))

private lemma enumeratedFaceHomeomorph_val {n : ℕ} (a : Fin (n + 1) ↪ ι)
    (ha : Finset.univ.map a ∈ K) (w : StdSimplex ℝ (Fin (n + 1))) :
    (enumeratedFaceHomeomorph K a ha w).val.val = (w.map a).weights := by
  rw [enumeratedFaceHomeomorph, Homeomorph.trans_apply, realizationTopHomeomorphFace_val,
    StdSimplex.weights_map]
  exact congrArg (Finsupp.mapDomain a) (Finsupp.ext
    (realizationTopHomeomorphStdSimplex_symm_apply_val w))

private lemma weights_map_enumeratedFaceHomeomorph_symm {n : ℕ} (a : Fin (n + 1) ↪ ι)
    (ha : Finset.univ.map a ∈ K) (x : {x : K.Realization // x.val.support ⊆ Finset.univ.image a}) :
    (((enumeratedFaceHomeomorph K a ha).symm x).map a).weights = x.val.val := by
  have h := enumeratedFaceHomeomorph_val K a ha ((enumeratedFaceHomeomorph K a ha).symm x)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

private noncomputable def dualComplexToRealizationAux :
    ∀ {n : ℕ}, K.toPreAbstractSimplicialComplex.branchComplex.cell n →
      StdSimplex ℝ (Fin n) → K.Realization
  | 0, _, w => isEmptyElim w
  | _ + 1, c, w =>
    let a := K.toPreAbstractSimplicialComplex.branchComplexCellSuccEquiv _ c
    (enumeratedFaceHomeomorph K a.val a.property w).val

private lemma dualComplexToRealizationAux_succ_val {n : ℕ}
    (c : K.toPreAbstractSimplicialComplex.branchComplex.cell (n + 1))
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (dualComplexToRealizationAux K c w).val =
      (w.map (K.toPreAbstractSimplicialComplex.branchComplexCellSuccEquiv n c).val).weights :=
  enumeratedFaceHomeomorph_val K _ _ w

private lemma dualComplexToRealizationAux_compat {m n : ℕ} (g : Fin m ↪ Fin n)
    (c : K.toPreAbstractSimplicialComplex.branchComplex.cell n) (w : StdSimplex ℝ (Fin m)) :
    dualComplexToRealizationAux K (K.toPreAbstractSimplicialComplex.branchComplex.restrict g c) w =
      dualComplexToRealizationAux K c (w.map g) := by
  cases m with
  | zero => exact isEmptyElim w
  | succ _ =>
    cases n with
    | zero => exact Fin.elim0 (g 0)
    | succ n =>
      apply Subtype.ext
      rw [dualComplexToRealizationAux_succ_val, dualComplexToRealizationAux_succ_val,
        K.toPreAbstractSimplicialComplex.branchComplex_restrict_succ_val]
      let a := K.toPreAbstractSimplicialComplex.branchComplexCellSuccEquiv n c
      exact congrArg StdSimplex.weights (StdSimplex.map_comp w g a.val)

/-- Canonical map from the dual complex of `K.branchComplex` to the geometric realization `|K|`.
-/
noncomputable def dualComplexToRealization :
    DualComplex K.toPreAbstractSimplicialComplex.branchComplex → K.Realization :=
  DualComplex.lift (dualComplexToRealizationAux K) (dualComplexToRealizationAux_compat K)

/-- On positive-rank generators, `dualComplexToRealization` maps `(c, w)` to the barycentric
weights of `w` pushed forward along the cell's vertex embedding. -/
@[simp]
theorem dualComplexToRealization_mk_val {n : ℕ}
    (c : K.toPreAbstractSimplicialComplex.branchComplex.cell (n + 1))
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (K.dualComplexToRealization (DualComplex.mk c w) : ι →₀ ℝ) =
      (w.map (K.toPreAbstractSimplicialComplex.branchComplexCellSuccEquiv n c).val).weights := by
  rw [dualComplexToRealization, DualComplex.lift_mk, dualComplexToRealizationAux_succ_val]

/-- A simplicial map injective on each face acts on the dual complex by pushing forward
barycentric coordinates under the realization comparison. -/
theorem dualComplexToRealization_map {κ : Type u} [DecidableEq κ] {L : AbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex)
    (hf : ∀ σ ∈ K.toPreAbstractSimplicialComplex, Set.InjOn f σ)
    (x : DualComplex K.toPreAbstractSimplicialComplex.branchComplex) :
    L.dualComplexToRealization (DualComplex.map (f.branchComplexMap hf) x) =
      f.realizationMap (K.dualComplexToRealization x) := by
  refine DualComplex.induction (fun {n} c w ↦ ?_) x
  cases n with
  | zero => exact isEmptyElim w
  | succ n =>
    apply Subtype.ext
    rw [DualComplex.map_mk, dualComplexToRealization_mk_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      dualComplexToRealization_mk_val, StdSimplex.weights_map, StdSimplex.weights_map,
      ← Finsupp.mapDomain_comp]
    exact congrArg (fun g : Fin (n + 1) → κ ↦ Finsupp.mapDomain g w.weights)
      (funext (f.branchComplexMap_app_succ_val hf n c))

/-- The canonical map `dualComplexToRealization` is continuous. -/
@[fun_prop]
theorem continuous_dualComplexToRealization : Continuous K.dualComplexToRealization := by
  refine DualComplex.continuous_lift _ _ fun {n} c ↦ ?_
  cases n with
  | zero => exact continuous_iff_continuousAt.mpr fun w ↦ isEmptyElim w
  | succ _ =>
    let a := K.toPreAbstractSimplicialComplex.branchComplexCellSuccEquiv _ c
    exact continuous_subtypeVal.comp (enumeratedFaceHomeomorph K a.val a.property).continuous

private structure RealizationRepresentative (x : K.Realization) where
  rankPred : ℕ
  embedding : Fin (rankPred + 1) ↪ ι
  map_univ_embedding : Finset.univ.map embedding = x.val.support

private lemma RealizationRepresentative.face_mem {x : K.Realization}
    (p : RealizationRepresentative K x) : Finset.univ.map p.embedding ∈ K :=
  p.map_univ_embedding.symm ▸ K.support_mem x

private noncomputable def realizationRepresentative (x : K.Realization) :
    RealizationRepresentative K x :=
  let p := x.val.support.embeddingOfNonempty (K.support_nonempty x)
  ⟨p.1, p.2.val, p.2.property⟩

private def RealizationRepresentative.facePoint {x : K.Realization}
    (p : RealizationRepresentative K x) :
    {z : K.Realization // z.val.support ⊆ Finset.univ.image p.embedding} :=
  ⟨x, by rw [← Finset.map_eq_image, p.map_univ_embedding]⟩

/-- Canonical inverse map from the geometric realization `|K|` to the dual complex of
`K.branchComplex`. -/
noncomputable def realizationToDualComplex (x : K.Realization) :
    DualComplex K.toPreAbstractSimplicialComplex.branchComplex :=
  let p := K.realizationRepresentative x
  let c := (K.toPreAbstractSimplicialComplex.branchComplexCellSuccEquiv p.rankPred).symm
    ⟨p.embedding, p.face_mem⟩
  DualComplex.mk c ((enumeratedFaceHomeomorph K p.embedding p.face_mem).symm p.facePoint)

private lemma realizationToDualComplex_eq (x : K.Realization) :
    ∃ (m : ℕ) (b : Fin (m + 1) ↪ ι) (hb : Finset.univ.map b ∈ K)
      (z : {z : K.Realization // z.val.support ⊆ Finset.univ.image b}),
      z.val = x ∧ Finset.univ.map b = x.val.support ∧
        K.realizationToDualComplex x = DualComplex.mk
          ((K.toPreAbstractSimplicialComplex.branchComplexCellSuccEquiv m).symm ⟨b, hb⟩)
          ((enumeratedFaceHomeomorph K b hb).symm z) :=
  let p := K.realizationRepresentative x
  ⟨p.rankPred, p.embedding, p.face_mem, p.facePoint, rfl, p.map_univ_embedding, rfl⟩

private lemma realizationToDualComplex_eq_mk_of_support_subset {n : ℕ} (a : Fin (n + 1) ↪ ι)
    (ha : Finset.univ.map a ∈ K) (y : {y : K.Realization // y.val.support ⊆ Finset.univ.image a}) :
    K.realizationToDualComplex y.val =
      DualComplex.mk ((K.toPreAbstractSimplicialComplex.branchComplexCellSuccEquiv n).symm ⟨a, ha⟩)
        ((enumeratedFaceHomeomorph K a ha).symm y) := by
  let ca := (K.toPreAbstractSimplicialComplex.branchComplexCellSuccEquiv n).symm ⟨a, ha⟩
  obtain ⟨m, b, hb, z, hzval, hsup, hlhs⟩ := K.realizationToDualComplex_eq y.val
  let cb := (K.toPreAbstractSimplicialComplex.branchComplexCellSuccEquiv m).symm ⟨b, hb⟩
  have hmem_a (i : Fin (m + 1)) : b i ∈ Finset.univ.map a :=
    (Finset.map_eq_image a _).symm ▸ y.property
      (hsup ▸ Finset.mem_map_of_mem b (Finset.mem_univ i))
  let ea : Fin (n + 1) ≃ (Finset.univ.map a : Finset ι) :=
    (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans (Finset.univ.equivMap a)
  have hea (i) : (ea i).val = a i := by simp [ea]
  let g : Fin (m + 1) ↪ Fin (n + 1) :=
    (b.codRestrict _ hmem_a).trans ea.symm.toEmbedding
  have hga (i : Fin (m + 1)) : a (g i) = b i := by
    rw [← hea (g i)]
    exact congrArg Subtype.val (ea.apply_symm_apply ⟨b i, hmem_a i⟩)
  have hcell : K.toPreAbstractSimplicialComplex.branchComplex.restrict g ca = cb :=
    K.toPreAbstractSimplicialComplex.branchComplex_cell_succ_ext (by
      rw [K.toPreAbstractSimplicialComplex.branchComplex_restrict_succ_val g ca]
      simpa only [ca, cb, Equiv.apply_symm_apply] using Function.Embedding.ext hga)
  have hres := DualComplex.mk_restrict g ca ((enumeratedFaceHomeomorph K b hb).symm z)
  rw [hcell] at hres
  have hw : ((enumeratedFaceHomeomorph K b hb).symm z).map g =
      (enumeratedFaceHomeomorph K a ha).symm y := by
    apply StdSimplex.map_injective a.injective
    apply StdSimplex.ext
    rw [← StdSimplex.map_comp, show a ∘ g = b from funext hga]
    simp only [weights_map_enumeratedFaceHomeomorph_symm, hzval]
  exact hlhs.trans (hres.trans (congrArg (DualComplex.mk ca) hw))

/-- The canonical inverse map `realizationToDualComplex` is continuous. -/
@[fun_prop]
theorem continuous_realizationToDualComplex : Continuous K.realizationToDualComplex := by
  refine continuous_iff_faceInclusion.mpr fun σ ↦ ?_
  let p := σ.val.embeddingOfNonempty (K.isRelLowerSet_faces σ.property).1
  let a := p.2.val
  have ha_eq : Finset.univ.map a = σ.val := p.2.property
  have ha : Finset.univ.map a ∈ K := ha_eq.symm ▸ σ.property
  let ca := (K.toPreAbstractSimplicialComplex.branchComplexCellSuccEquiv p.1).symm ⟨a, ha⟩
  let castFace (y : StandardSimplex σ.val) :
      {x : K.Realization // x.val.support ⊆ Finset.univ.image a} :=
    ⟨K.faceInclusion σ y, by
      rw [faceInclusion_val, ← Finset.map_eq_image, ha_eq]
      exact y.support_subset⟩
  have hcast : Continuous castFace :=
    continuous_induced_rng.mpr (continuous_faceInclusion K σ)
  have hcomp : K.realizationToDualComplex ∘ K.faceInclusion σ =
      DualComplex.mk ca ∘ (enumeratedFaceHomeomorph K a ha).symm ∘ castFace :=
    funext fun y ↦ K.realizationToDualComplex_eq_mk_of_support_subset a ha (castFace y)
  rw [hcomp]
  exact (DualComplex.continuous_mk ca).comp
    ((enumeratedFaceHomeomorph K a ha).symm.continuous.comp hcast)

/-- `realizationToDualComplex` is a right inverse to `dualComplexToRealization`. -/
@[simp]
theorem dualComplexToRealization_realizationToDualComplex (x : K.Realization) :
    K.dualComplexToRealization (K.realizationToDualComplex x) = x := by
  obtain ⟨_, _, _, z, hzval, -, hEq⟩ := K.realizationToDualComplex_eq x
  apply Subtype.ext
  rw [hEq, dualComplexToRealization_mk_val, Equiv.apply_symm_apply,
    weights_map_enumeratedFaceHomeomorph_symm, hzval]

/-- `realizationToDualComplex` is a left inverse to `dualComplexToRealization`. -/
@[simp]
theorem realizationToDualComplex_dualComplexToRealization
    (z : DualComplex K.toPreAbstractSimplicialComplex.branchComplex) :
    K.realizationToDualComplex (K.dualComplexToRealization z) = z := by
  refine DualComplex.induction (fun {n} c w ↦ ?_) z
  cases n with
  | zero => exact isEmptyElim w
  | succ n =>
    let a := K.toPreAbstractSimplicialComplex.branchComplexCellSuccEquiv n c
    let e := enumeratedFaceHomeomorph K a.val a.property
    have hpt : K.dualComplexToRealization (DualComplex.mk c w) = (e w).val :=
      Subtype.ext (by rw [dualComplexToRealization_mk_val, enumeratedFaceHomeomorph_val])
    rw [hpt, K.realizationToDualComplex_eq_mk_of_support_subset a.val a.property (e w)]
    rw [Subtype.eta, Equiv.symm_apply_apply, show _ = w from e.symm_apply_apply w]

/-- The inverse comparison identifies pushed-forward simplex weights with their dual-complex
cell representative. -/
theorem realizationToDualComplex_eq_mk {n : ℕ} (a : Fin (n + 1) ↪ ι)
    (ha : Finset.univ.map a ∈ K) (w : StdSimplex ℝ (Fin (n + 1))) (x : K.Realization)
    (hx : (x : ι →₀ ℝ) = (w.map a).weights) :
    K.realizationToDualComplex x =
      DualComplex.mk ((K.toPreAbstractSimplicialComplex.branchComplexCellSuccEquiv n).symm ⟨a, ha⟩)
        w := by
  let c := (K.toPreAbstractSimplicialComplex.branchComplexCellSuccEquiv n).symm ⟨a, ha⟩
  have hc : K.dualComplexToRealization (DualComplex.mk c w) = x := Subtype.ext (by
    rw [dualComplexToRealization_mk_val]
    dsimp only [c]
    rw [Equiv.apply_symm_apply, hx])
  rw [← hc, realizationToDualComplex_dualComplexToRealization]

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
