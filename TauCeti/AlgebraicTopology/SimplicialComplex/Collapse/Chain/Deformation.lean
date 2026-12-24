/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Chain.Contraction
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction

/-!
# Chain deformation retractions along collapse strings

For abstract simplicial complexes `K` on `ι` and `L` on `κ`, and a simplicial map `f : L → K`,
an `OrderedChainDeformation R K L f` consists of a chain retraction `r` of the ordered chains of
`K` onto those of `L` and a degree-raising map `h` on the chains of `K` with `r ∘ i = id` and
`i ∘ r = id - ∂ h - h ∂`, where `i` is the chain map induced by `f`. The retraction preserves the
augmentation (`OrderedChainDeformation.augmentation_comp_retraction`).

An elementary collapse gives one, from the contraction of its free pair, along any increasing
simplicial embedding of the collapsed complex (`OrderedChainDeformation.ofIsFreePair`). For a
collapse keeping every vertex this is the inclusion of a subcomplex
(`OrderedChainDeformation.ofIsFreePairOfEq`); a collapse of a free pair `({v}, τ)` deletes the
vertex `v`, and the collapsed complex is the restriction of `K` to the other vertices
(`OrderedChainDeformation.ofIsFreePairSingleton`). Two deformations compose, with homotopy
`h₁ + i₁ h₂ r₁` (`OrderedChainDeformation.trans`). Hence every finite string of vertex-keeping
elementary collapses gives a chain deformation retraction
(`OrderedChainDeformation.nonempty_of_reflTransGen`), in every dimension and over every ring.
-/

public section

noncomputable section

open Finsupp _root_.AbstractSimplicialComplex

universe u v

namespace TauCeti

open OrderedSimplicialChain _root_.PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex (SimplicialMap)

variable {ι κ μ : Type u} [LinearOrder ι] [LinearOrder κ] [LinearOrder μ]
  {K : _root_.AbstractSimplicialComplex ι} {L : _root_.AbstractSimplicialComplex κ}
  {M : _root_.AbstractSimplicialComplex μ} (R : Type v) [Ring R]

section CellEmbedding

variable (f : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
  (hf : StrictMono f)

/-- A cell of `L`, as a cell of `K` along an increasing simplicial embedding `f`. -/
def cellEmbedding {n : ℕ} (c : RealizationCell L n) : RealizationCell K n :=
  c.map f hf.injective.injOn

@[simp]
theorem cellEmbedding_val {n : ℕ} (c : RealizationCell L n) :
    (cellEmbedding f hf c).val.val = c.val.val.image f := by
  rw [← Finset.coe_inj, cellEmbedding, RealizationCell.coe_map_face, Finset.coe_image]

theorem cellEmbedding_injective {n : ℕ} : Function.Injective (cellEmbedding f hf (n := n)) :=
  fun c d hcd => RealizationCell.ext (Finset.image_injective hf.injective
    (by rw [← cellEmbedding_val f hf c, hcd, cellEmbedding_val]))

/-- A cell of `K` whose vertex set is the image of a face of `L` comes from `L`. -/
theorem mem_range_cellEmbedding {n : ℕ} (d : RealizationCell K n)
    (hd : d.val.val ∈ L.toPreAbstractSimplicialComplex.map f) :
    d ∈ Set.range (cellEmbedding f hf) := by
  obtain ⟨σ, hσ, hσd⟩ := mem_map_iff.mp hd
  refine ⟨⟨⟨σ, hσ⟩, ?_⟩, RealizationCell.ext (by rw [cellEmbedding_val, hσd])⟩
  rw [← d.property, ← hσd, Finset.card_image_of_injective _ hf.injective]

/-- Along an increasing simplicial embedding, the induced map of ordered chains sends each cell
to its image cell, without a sign. -/
theorem map_eq_lmapDomain_cellEmbedding (n : ℕ) :
    map R f n = lmapDomain R R (cellEmbedding f hf (n := n)) := by
  refine lhom_ext' fun c => LinearMap.ext_ring ?_
  simp [map_single_of_strictMonoOn f c (hf.strictMonoOn _), cellEmbedding]

include hf in
theorem map_injective_of_strictMono (n : ℕ) : Function.Injective (map R f n) := by
  rw [map_eq_lmapDomain_cellEmbedding R f hf]
  exact mapDomain_injective (cellEmbedding_injective f hf)

end CellEmbedding

/-- A **chain deformation retraction** of the ordered chains of `K` onto those of `L`, along a
simplicial map `f : L → K` whose induced chain map `i` serves as the inclusion: a chain
retraction `r` with `r ∘ i = id`, and a degree-raising `h` with `i ∘ r = id - ∂ h - h ∂`. -/
structure OrderedChainDeformation (K : _root_.AbstractSimplicialComplex ι)
    (L : _root_.AbstractSimplicialComplex κ)
    (f : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex) where
  /-- The chain retraction. -/
  retraction : ∀ n, OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R n
  /-- The chain homotopy. -/
  homotopy : ∀ n, OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain K R (n + 1)
  retraction_comp_inclusion : ∀ n, retraction n ∘ₗ map R f n = LinearMap.id
  boundary_comp_retraction : ∀ n,
    boundary R n ∘ₗ retraction (n + 1) = retraction n ∘ₗ boundary R n
  inclusion_comp_retraction_zero :
    map R f 0 ∘ₗ retraction 0 = LinearMap.id - boundary R 0 ∘ₗ homotopy 0
  inclusion_comp_retraction_succ : ∀ n,
    map R f (n + 1) ∘ₗ retraction (n + 1) =
      LinearMap.id - boundary R (n + 1) ∘ₗ homotopy (n + 1) - homotopy n ∘ₗ boundary R n

namespace OrderedChainDeformation

/-- The identity deformation. -/
def refl (K : _root_.AbstractSimplicialComplex ι) :
    OrderedChainDeformation R K K (SimplicialMap.id K.toPreAbstractSimplicialComplex) where
  retraction _ := LinearMap.id
  homotopy _ := 0
  retraction_comp_inclusion n := by rw [OrderedSimplicialChain.map_id, LinearMap.id_comp]
  boundary_comp_retraction _ := by rw [LinearMap.comp_id, LinearMap.id_comp]
  inclusion_comp_retraction_zero := LinearMap.ext fun c => by simp
  inclusion_comp_retraction_succ _ := LinearMap.ext fun c => by simp

variable {R}

/-- Transport a chain deformation along an equality of simplicial maps. -/
def congr {f g : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex}
    (D : OrderedChainDeformation R K L f) (hfg : f = g) : OrderedChainDeformation R K L g :=
  hfg ▸ D

/-- **Composition of chain deformations**, with homotopy `h₁ + i₁ h₂ r₁`. -/
def trans
    {f : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex}
    {g : SimplicialMap M.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (D₁ : OrderedChainDeformation R K L f) (D₂ : OrderedChainDeformation R L M g) :
    OrderedChainDeformation R K M (f.comp g) where
  retraction n := D₂.retraction n ∘ₗ D₁.retraction n
  homotopy n := D₁.homotopy n + map R f (n + 1) ∘ₗ D₂.homotopy n ∘ₗ D₁.retraction n
  retraction_comp_inclusion n := by
    rw [map_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc (map R g n),
      D₁.retraction_comp_inclusion, LinearMap.id_comp, D₂.retraction_comp_inclusion]
  boundary_comp_retraction n := by
    rw [← LinearMap.comp_assoc, D₂.boundary_comp_retraction, LinearMap.comp_assoc,
      D₁.boundary_comp_retraction, LinearMap.comp_assoc]
  inclusion_comp_retraction_zero := by
    have h₁ := D₁.inclusion_comp_retraction_zero
    have h₂ := D₂.inclusion_comp_retraction_zero
    have hi := boundary_comp_map (R := R) f 0
    refine LinearMap.ext fun c => ?_
    have e₁ := LinearMap.congr_fun h₁ c
    have e₂ := LinearMap.congr_fun h₂ (D₁.retraction 0 c)
    have ei := LinearMap.congr_fun hi (D₂.homotopy 0 (D₁.retraction 0 c))
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.add_apply] at e₁ e₂ ei ⊢
    rw [map_comp, LinearMap.comp_apply, e₂, map_sub, e₁, map_add, ← ei]
    abel
  inclusion_comp_retraction_succ n := by
    have h₁ := D₁.inclusion_comp_retraction_succ n
    have h₂ := D₂.inclusion_comp_retraction_succ n
    have hi := boundary_comp_map (R := R) f (n + 1)
    have hr := D₁.boundary_comp_retraction n
    refine LinearMap.ext fun c => ?_
    have e₁ := LinearMap.congr_fun h₁ c
    have e₂ := LinearMap.congr_fun h₂ (D₁.retraction (n + 1) c)
    have ei := LinearMap.congr_fun hi (D₂.homotopy (n + 1) (D₁.retraction (n + 1) c))
    have er := LinearMap.congr_fun hr c
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.add_apply] at e₁ e₂ ei er ⊢
    rw [map_comp, LinearMap.comp_apply, e₂, map_sub, map_sub, e₁]
    simp only [map_add]
    rw [ei, er]
    abel

/-- **The retraction preserves the augmentation.** Hence a chain deformation is also one of the
augmented ordered chain complexes, with zero homotopy in degree `-1`. -/
theorem augmentation_comp_retraction
    {f : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex}
    (D : OrderedChainDeformation R K L f) :
    linearCombination R (fun _ : RealizationCell L 0 ↦ (1 : R)) ∘ₗ D.retraction 0 =
      linearCombination R fun _ : RealizationCell K 0 ↦ (1 : R) := by
  rw [← augmentation_comp_map_zero (R := R) f, LinearMap.comp_assoc,
    D.inclusion_comp_retraction_zero, LinearMap.comp_sub, LinearMap.comp_id,
    ← LinearMap.comp_assoc, augmentation_comp_boundary,
    LinearMap.zero_comp, sub_zero]

section FreePair

variable {σ τ : Finset ι} (h : IsFreePair K.toPreAbstractSimplicialComplex σ τ)
  {f : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex}
  (hf : StrictMono f)
  (hL : L.toPreAbstractSimplicialComplex.map f = deletion K.toPreAbstractSimplicialComplex σ)

include h

/-- The contraction of the free pair has no `[σ]` and no `[τ]` coefficient. -/
private theorem chainRetraction_apply_lower_or_upper {n : ℕ} (x : OrderedSimplicialChain K R n)
    (d : RealizationCell K n) (hd : d.val.val = σ ∨ d.val.val = τ) :
    h.chainRetraction R n x d = 0 := by
  rcases hd with hd | hd
  · exact h.chainRetraction_apply_lower R x d hd
  · cases n with
    | zero =>
      have hcard := (Nat.covBy_iff_add_one_eq.mp (CovBy.card_finset h.covBy))
      have hne : σ.Nonempty := (K.isRelLowerSet_faces h.lower_mem).1
      rw [← hd, d.property] at hcard
      have := hne.card_pos
      omega
    | succ m => exact h.chainRetraction_apply_upper R x d hd

include hL

/-- The cells `σ` and `τ` do not come from the collapsed complex. -/
private theorem notMem_range_cellEmbedding {n : ℕ} (d : RealizationCell K n)
    (hd : d.val.val = σ ∨ d.val.val = τ) : d ∉ Set.range (cellEmbedding f hf) := by
  rintro ⟨c, rfl⟩
  have hc : (cellEmbedding f hf c).val.val ∈ deletion K.toPreAbstractSimplicialComplex σ := by
    rw [cellEmbedding_val, ← hL]
    exact mem_map_iff.mpr ⟨_, c.val.property, rfl⟩
  rcases hd with hd | hd
  · exact (mem_deletion.mp hc).2 hd.ge
  · exact (mem_deletion.mp hc).2 (h.lower_ssubset_upper.subset.trans hd.ge)

/-- A chain of `K` without `[σ]` and `[τ]` is supported on cells of the collapsed complex. -/
private theorem support_subset_range_cellEmbedding {n : ℕ} (x : OrderedSimplicialChain K R n)
    (hx : ∀ d : RealizationCell K n, d.val.val = σ ∨ d.val.val = τ → x d = 0) :
    (x.support : Set (RealizationCell K n)) ⊆ Set.range (cellEmbedding f hf) := fun d hd => by
  refine mem_range_cellEmbedding f hf d ?_
  have hK : d.val.val ∈ K.toPreAbstractSimplicialComplex := d.val.property
  have hne : ¬ (d.val.val = σ ∨ d.val.val = τ) := fun h' =>
    (Finsupp.mem_support_iff.mp hd) (hx d h')
  rw [hL]
  exact mem_deletion.mpr ((mem_deletion_of_isFreePair _ h).mpr ⟨hK, fun e => hne (Or.inl e),
    fun e => hne (Or.inr e)⟩)

/-- Reading the contraction in the chains of the collapsed complex loses nothing. -/
private theorem map_lcomapDomain_chainRetraction {n : ℕ} (x : OrderedSimplicialChain K R n) :
    map R f n (lcomapDomain (M := R) (R := R) (cellEmbedding f hf)
        (cellEmbedding_injective f hf) (h.chainRetraction R n x)) =
      h.chainRetraction R n x := by
  rw [map_eq_lmapDomain_cellEmbedding R f hf]
  exact mapDomain_comapDomain _ (cellEmbedding_injective f hf) _
    (support_subset_range_cellEmbedding h hf hL _ (chainRetraction_apply_lower_or_upper h x))

/-- **The chain deformation of an elementary collapse.** If an increasing simplicial embedding
`f : L → K` identifies `L` with `K` with the free pair `(σ, τ)` deleted, the retraction is the
contraction `p` of the free pair read in the chains of `L`, and the homotopy is its `h`. The
collapse may delete a vertex: then `L` lives on fewer vertices than `K`. -/
def ofIsFreePair : OrderedChainDeformation R K L f where
  retraction n :=
    lcomapDomain (cellEmbedding f hf) (cellEmbedding_injective f hf) ∘ₗ h.chainRetraction R n
  homotopy := h.chainHomotopy R
  retraction_comp_inclusion n := LinearMap.ext fun c => by
    rw [map_eq_lmapDomain_cellEmbedding R f hf]
    have hfix : h.chainRetraction R n (lmapDomain R R (cellEmbedding f hf) c) =
        lmapDomain R R (cellEmbedding f hf) c :=
      h.chainRetraction_eq_self R fun d hd =>
        mapDomain_of_notMem_range _ _ (notMem_range_cellEmbedding h hf hL d hd)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hfix]
    exact comapDomain_mapDomain _ (cellEmbedding_injective f hf) c
  boundary_comp_retraction n := LinearMap.ext fun c => by
    apply map_injective_of_strictMono R f hf n
    have hi := LinearMap.congr_fun (boundary_comp_map (R := R) f n)
      (lcomapDomain (M := R) (R := R) (cellEmbedding f hf)
        (cellEmbedding_injective f hf) (h.chainRetraction R (n + 1) c))
    have hb := LinearMap.congr_fun (h.boundary_comp_chainRetraction R n) c
    simp only [LinearMap.comp_apply] at hi hb ⊢
    rw [← hi, map_lcomapDomain_chainRetraction h hf hL, hb,
      map_lcomapDomain_chainRetraction h hf hL]
  inclusion_comp_retraction_zero := LinearMap.ext fun c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      map_lcomapDomain_chainRetraction h hf hL, h.chainRetraction_zero R]
  inclusion_comp_retraction_succ n := LinearMap.ext fun c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      map_lcomapDomain_chainRetraction h hf hL, h.chainRetraction_succ R]

end FreePair

section VertexKeeping

variable {L K' : _root_.AbstractSimplicialComplex ι}

/-- The chain deformation of a **vertex-keeping** elementary collapse `K ↘ L`, where `L ≤ K` on
the same vertices, along the inclusion of `L` into `K`. -/
def ofIsFreePairOfEq {σ τ : Finset ι} (h : IsFreePair K.toPreAbstractSimplicialComplex σ τ)
    (hL : L.toPreAbstractSimplicialComplex = deletion K.toPreAbstractSimplicialComplex σ) :
    OrderedChainDeformation R K L (SimplicialMap.inclusion
      (hL ▸ deletion_le : L.toPreAbstractSimplicialComplex ≤ _)) :=
  ofIsFreePair h (by rw [SimplicialMap.coe_inclusion]; exact strictMono_id)
    (by rw [SimplicialMap.coe_inclusion, PreAbstractSimplicialComplex.map_id, hL])

/-- **Every finite string of vertex-keeping elementary collapses gives a chain deformation
retraction**, along the inclusion of the final complex. -/
theorem nonempty_of_reflTransGen
    (hKL : Relation.ReflTransGen
      (fun A B : _root_.AbstractSimplicialComplex ι =>
        ElementaryCollapsesTo A.toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex)
      K L) :
    ∃ hle : L.toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex,
      Nonempty (OrderedChainDeformation R K L (SimplicialMap.inclusion hle)) := by
  induction hKL with
  | refl => exact ⟨le_rfl, ⟨(refl R K).congr (DFunLike.coe_injective (by
    rw [SimplicialMap.coe_id, SimplicialMap.coe_inclusion]))⟩⟩
  | tail _ hstep ih =>
    obtain ⟨hle, ⟨D⟩⟩ := ih
    obtain ⟨σ, τ, hfree, -, hmem⟩ := hstep.exists_pair
    have hL : _ = deletion _ σ := SetLike.ext fun ω => by
      rw [hmem, mem_deletion]
      exact (mem_deletion_of_isFreePair _ hfree).symm
    exact ⟨(hL ▸ deletion_le : _ ≤ _).trans hle, ⟨(D.trans (ofIsFreePairOfEq hfree hL)).congr
      (DFunLike.coe_injective (by
        rw [SimplicialMap.coe_comp, SimplicialMap.coe_inclusion, SimplicialMap.coe_inclusion,
          SimplicialMap.coe_inclusion, Function.id_comp]))⟩⟩

end VertexKeeping

section VertexDeleting

/-- The inclusion of the restriction of `K` to a set of vertices `s`, as a simplicial map for the
decidable equality given by the order of `ι`. -/
@[expose] def restrictVal (K : _root_.AbstractSimplicialComplex ι) (s : Set ι) :
    SimplicialMap (K.restrict s).toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex
    where
  toFun := Subtype.val
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex] at hσ
    exact (PreAbstractSimplicialComplex.mem_restrict_iff _ _ _).mp hσ

@[simp]
theorem coe_restrictVal (K : _root_.AbstractSimplicialComplex ι) (s : Set ι) :
    ⇑(restrictVal K s) = Subtype.val :=
  rfl

/-- **The chain deformation of a vertex-deleting elementary collapse.** If `({v}, τ)` is a free
pair, deleting it removes the vertex `v`; the collapsed complex is the restriction of `K` to the
other vertices, and its chains include into those of `K` along `Subtype.val`. -/
def ofIsFreePairSingleton {v : ι} {τ : Finset ι}
    (h : IsFreePair K.toPreAbstractSimplicialComplex {v} τ) :
    OrderedChainDeformation R K (K.restrict {x | x ≠ v}) (restrictVal K {x | x ≠ v}) :=
  ofIsFreePair h (by rw [coe_restrictVal]; exact fun _ _ hab => hab) <|
    SetLike.ext fun ω => by
      rw [coe_restrictVal, AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex,
        PreAbstractSimplicialComplex.mem_map_restrict_iff, mem_deletion,
        Finset.singleton_subset_iff]
      refine and_congr_right fun _ => ⟨fun hω hv => hω hv rfl, fun hv x hx hxv => ?_⟩
      exact hv (hxv ▸ hx)

end VertexDeleting

end OrderedChainDeformation

end TauCeti
