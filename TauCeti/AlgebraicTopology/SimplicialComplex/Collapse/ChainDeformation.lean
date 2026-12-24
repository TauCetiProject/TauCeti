/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.ChainContraction
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Chain deformation retractions along collapse strings

For abstract simplicial complexes `L ≤ K` on one linearly ordered vertex type, an
`OrderedChainDeformation R K L` consists of a chain retraction `r` of the ordered chains of `K`
onto those of `L` and a degree-raising map `h` on the chains of `K` with `r ∘ i = id` and
`i ∘ r = id - ∂ h - h ∂`, where `i` is the inclusion of chains (`chainInclusion`).

An elementary collapse that keeps every vertex gives one, from the contraction of its free pair
(`OrderedChainDeformation.ofIsFreePair`); two compose, with homotopy `h₁ + i₁ h₂ r₁`
(`OrderedChainDeformation.trans`). Hence every finite string of vertex-keeping elementary
collapses gives a chain deformation retraction
(`OrderedChainDeformation.nonempty_of_reflTransGen`), in every dimension and over every ring.
-/

public section

noncomputable section

open Finsupp _root_.AbstractSimplicialComplex

universe u v

namespace TauCeti

open OrderedSimplicialChain _root_.PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex (SimplicialMap)

variable {ι : Type u} [LinearOrder ι] {K L M : _root_.AbstractSimplicialComplex ι}
  (R : Type v) [Ring R]

/-- A cell of a subcomplex, as a cell of the larger complex. -/
def cellInclusion (hLK : L.toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex)
    {n : ℕ} (c : RealizationCell L n) : RealizationCell K n :=
  c.map (SimplicialMap.inclusion hLK) (SimplicialMap.inclusion_injective hLK).injOn

@[simp]
theorem cellInclusion_val
    (hLK : L.toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex) {n : ℕ}
    (c : RealizationCell L n) : (cellInclusion hLK c).val.val = c.val.val := by
  rw [← Finset.coe_inj, cellInclusion, RealizationCell.coe_map_face,
    SimplicialMap.coe_inclusion, Set.image_id]

theorem cellInclusion_injective
    (hLK : L.toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex) {n : ℕ} :
    Function.Injective (cellInclusion hLK (n := n)) := fun c d hcd =>
  RealizationCell.ext (by rw [← cellInclusion_val hLK c, hcd, cellInclusion_val])

/-- A cell of `K` whose vertex set is a face of `L` comes from `L`. -/
theorem mem_range_cellInclusion
    (hLK : L.toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex) {n : ℕ}
    (d : RealizationCell K n) (hd : d.val.val ∈ L) : d ∈ Set.range (cellInclusion hLK) :=
  ⟨⟨⟨d.val.val, hd⟩, d.property⟩, RealizationCell.ext (cellInclusion_val hLK _)⟩

/-- The inclusion of the ordered chains of a subcomplex. -/
def chainInclusion (hLK : L.toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex)
    (n : ℕ) : OrderedSimplicialChain L R n →ₗ[R] OrderedSimplicialChain K R n :=
  lmapDomain R R (cellInclusion hLK)

/-- The inclusion of chains is a chain map. -/
theorem boundary_comp_chainInclusion
    (hLK : L.toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex) (n : ℕ) :
    boundary R n ∘ₗ chainInclusion R hLK (n + 1) = chainInclusion R hLK n ∘ₗ boundary R n := by
  have := boundary_comp_map (R := R) (SimplicialMap.inclusion hLK) n
  rwa [map_inclusion_eq_lmapDomain, map_inclusion_eq_lmapDomain] at this

theorem chainInclusion_injective
    (hLK : L.toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex) (n : ℕ) :
    Function.Injective (chainInclusion R hLK n) :=
  mapDomain_injective (cellInclusion_injective hLK)

theorem chainInclusion_refl (n : ℕ) :
    chainInclusion R (le_refl K.toPreAbstractSimplicialComplex) n = LinearMap.id := by
  have : (cellInclusion (le_refl K.toPreAbstractSimplicialComplex) (n := n)) = id :=
    funext fun c => RealizationCell.ext (cellInclusion_val _ c)
  rw [chainInclusion, this, lmapDomain_id]

theorem chainInclusion_trans
    (hLK : L.toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex)
    (hML : M.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex) (n : ℕ) :
    chainInclusion R (hML.trans hLK) n = chainInclusion R hLK n ∘ₗ chainInclusion R hML n := by
  have : (cellInclusion (hML.trans hLK) (n := n)) = cellInclusion hLK ∘ cellInclusion hML :=
    funext fun c => RealizationCell.ext (by
      rw [Function.comp_apply, cellInclusion_val, cellInclusion_val, cellInclusion_val])
  rw [chainInclusion, this, lmapDomain_comp]
  rfl

/-- A **chain deformation retraction** of the ordered chains of `K` onto those of `L ≤ K`: a chain
retraction `r` with `r ∘ i = id`, and a degree-raising `h` with `i ∘ r = id - ∂ h - h ∂`. -/
structure OrderedChainDeformation (K L : _root_.AbstractSimplicialComplex ι) where
  /-- `L` is a subcomplex of `K`. -/
  le : L.toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex
  /-- The chain retraction. -/
  retraction : ∀ n, OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R n
  /-- The chain homotopy. -/
  homotopy : ∀ n, OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain K R (n + 1)
  retraction_comp_inclusion : ∀ n, retraction n ∘ₗ chainInclusion R le n = LinearMap.id
  boundary_comp_retraction : ∀ n,
    boundary R n ∘ₗ retraction (n + 1) = retraction n ∘ₗ boundary R n
  inclusion_comp_retraction_zero :
    chainInclusion R le 0 ∘ₗ retraction 0 = LinearMap.id - boundary R 0 ∘ₗ homotopy 0
  inclusion_comp_retraction_succ : ∀ n,
    chainInclusion R le (n + 1) ∘ₗ retraction (n + 1) =
      LinearMap.id - boundary R (n + 1) ∘ₗ homotopy (n + 1) - homotopy n ∘ₗ boundary R n

namespace OrderedChainDeformation

/-- The identity deformation. -/
def refl (K : _root_.AbstractSimplicialComplex ι) : OrderedChainDeformation R K K where
  le := le_rfl
  retraction _ := LinearMap.id
  homotopy _ := 0
  retraction_comp_inclusion n := by rw [chainInclusion_refl, LinearMap.id_comp]
  boundary_comp_retraction _ := by rw [LinearMap.comp_id, LinearMap.id_comp]
  inclusion_comp_retraction_zero := LinearMap.ext fun c => by simp [chainInclusion_refl]
  inclusion_comp_retraction_succ _ := LinearMap.ext fun c => by simp [chainInclusion_refl]

variable {R}

/-- **Composition of chain deformations**, with homotopy `h₁ + i₁ h₂ r₁`. -/
def trans (D₁ : OrderedChainDeformation R K L) (D₂ : OrderedChainDeformation R L M) :
    OrderedChainDeformation R K M where
  le := D₂.le.trans D₁.le
  retraction n := D₂.retraction n ∘ₗ D₁.retraction n
  homotopy n := D₁.homotopy n + chainInclusion R D₁.le (n + 1) ∘ₗ D₂.homotopy n ∘ₗ D₁.retraction n
  retraction_comp_inclusion n := by
    rw [chainInclusion_trans R D₁.le D₂.le, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc (chainInclusion R _ n),
      D₁.retraction_comp_inclusion, LinearMap.id_comp, D₂.retraction_comp_inclusion]
  boundary_comp_retraction n := by
    rw [← LinearMap.comp_assoc, D₂.boundary_comp_retraction, LinearMap.comp_assoc,
      D₁.boundary_comp_retraction, LinearMap.comp_assoc]
  inclusion_comp_retraction_zero := by
    have h₁ := D₁.inclusion_comp_retraction_zero
    have h₂ := D₂.inclusion_comp_retraction_zero
    have hi := boundary_comp_chainInclusion R D₁.le 0
    refine LinearMap.ext fun c => ?_
    have e₁ := LinearMap.congr_fun h₁ c
    have e₂ := LinearMap.congr_fun h₂ (D₁.retraction 0 c)
    have ei := LinearMap.congr_fun hi (D₂.homotopy 0 (D₁.retraction 0 c))
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.add_apply] at e₁ e₂ ei ⊢
    rw [chainInclusion_trans R D₁.le D₂.le, LinearMap.comp_apply, e₂, map_sub, e₁, map_add, ← ei]
    abel
  inclusion_comp_retraction_succ n := by
    have h₁ := D₁.inclusion_comp_retraction_succ n
    have h₂ := D₂.inclusion_comp_retraction_succ n
    have hi := boundary_comp_chainInclusion R D₁.le (n + 1)
    have hr := D₁.boundary_comp_retraction n
    refine LinearMap.ext fun c => ?_
    have e₁ := LinearMap.congr_fun h₁ c
    have e₂ := LinearMap.congr_fun h₂ (D₁.retraction (n + 1) c)
    have ei := LinearMap.congr_fun hi (D₂.homotopy (n + 1) (D₁.retraction (n + 1) c))
    have er := LinearMap.congr_fun hr c
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.add_apply] at e₁ e₂ ei er ⊢
    rw [chainInclusion_trans R D₁.le D₂.le, LinearMap.comp_apply, e₂, map_sub, map_sub, e₁]
    simp only [map_add]
    rw [ei, er]
    abel

omit [LinearOrder ι] in
private theorem le_of_eq_deletion {σ : Finset ι}
    (hL : L.toPreAbstractSimplicialComplex = deletion K.toPreAbstractSimplicialComplex σ) :
    L.toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex :=
  hL ▸ deletion_le

section FreePair

variable {σ τ : Finset ι} (h : IsFreePair K.toPreAbstractSimplicialComplex σ τ)
  (hL : L.toPreAbstractSimplicialComplex = deletion K.toPreAbstractSimplicialComplex σ)

include h

/-- The cells `σ` and `τ` do not come from the collapsed complex. -/
private theorem notMem_range_cellInclusion {n : ℕ} (d : RealizationCell K n)
    (hd : d.val.val = σ ∨ d.val.val = τ) :
    d ∉ Set.range (cellInclusion (le_of_eq_deletion hL)) := by
  rintro ⟨c, rfl⟩
  have hc : (cellInclusion (le_of_eq_deletion hL) c).val.val ∈
      deletion K.toPreAbstractSimplicialComplex σ := by
    rw [cellInclusion_val, ← hL]
    exact c.val.property
  rcases hd with hd | hd
  · exact (mem_deletion.mp hc).2 hd.ge
  · exact (mem_deletion.mp hc).2 (h.lower_ssubset_upper.subset.trans hd.ge)

/-- A chain of `K` without `[σ]` and `[τ]` is supported on cells of the collapsed complex. -/
private theorem support_subset_range_cellInclusion {n : ℕ} (x : OrderedSimplicialChain K R n)
    (hx : ∀ d : RealizationCell K n, d.val.val = σ ∨ d.val.val = τ → x d = 0) :
    (x.support : Set (RealizationCell K n)) ⊆
      Set.range (cellInclusion (le_of_eq_deletion hL)) := fun d hd => by
  refine mem_range_cellInclusion _ d ?_
  have hK : d.val.val ∈ K.toPreAbstractSimplicialComplex := d.val.property
  have hne : ¬ (d.val.val = σ ∨ d.val.val = τ) := fun h' =>
    (Finsupp.mem_support_iff.mp hd) (hx d h')
  have : d.val.val ∈ deletion K.toPreAbstractSimplicialComplex σ :=
    mem_deletion.mpr ((mem_deletion_of_isFreePair _ h).mpr ⟨hK, fun e => hne (Or.inl e),
      fun e => hne (Or.inr e)⟩)
  rw [← hL] at this
  exact this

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

/-- Reading the contraction in the chains of the collapsed complex loses nothing. -/
private theorem chainInclusion_lcomapDomain_chainRetraction {n : ℕ}
    (x : OrderedSimplicialChain K R n) :
    chainInclusion R (le_of_eq_deletion hL) n
      (lcomapDomain (M := R) (R := R) (cellInclusion (le_of_eq_deletion hL))
        (cellInclusion_injective (le_of_eq_deletion hL)) (h.chainRetraction R n x)) =
      h.chainRetraction R n x :=
  mapDomain_comapDomain _ (cellInclusion_injective _) _
    (support_subset_range_cellInclusion h hL _
      (chainRetraction_apply_lower_or_upper h x))

/-- **The chain deformation of a vertex-keeping elementary collapse.** If `L` is `K` with the
free pair `(σ, τ)` deleted, the retraction is the contraction `p` of the free pair read in the
chains of `L`, and the homotopy is its `h`. -/
def ofIsFreePair : OrderedChainDeformation R K L where
  le := le_of_eq_deletion hL
  retraction n :=
    lcomapDomain (cellInclusion (le_of_eq_deletion hL))
      (cellInclusion_injective (le_of_eq_deletion hL)) ∘ₗ h.chainRetraction R n
  homotopy := h.chainHomotopy R
  retraction_comp_inclusion n := LinearMap.ext fun c => by
    have hfix : h.chainRetraction R n (chainInclusion R (le_of_eq_deletion hL) n c) =
        chainInclusion R (le_of_eq_deletion hL) n c :=
      h.chainRetraction_eq_self R fun d hd =>
        mapDomain_of_notMem_range _ _ (notMem_range_cellInclusion h hL d hd)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hfix]
    exact comapDomain_mapDomain _ (cellInclusion_injective _) c
  boundary_comp_retraction n := LinearMap.ext fun c => by
    apply chainInclusion_injective R (le_of_eq_deletion hL) n
    have hi := LinearMap.congr_fun (boundary_comp_chainInclusion R (le_of_eq_deletion hL) n)
      (lcomapDomain (M := R) (R := R) (cellInclusion (le_of_eq_deletion hL))
        (cellInclusion_injective _) (h.chainRetraction R (n + 1) c))
    have hb := LinearMap.congr_fun (h.boundary_comp_chainRetraction R n) c
    simp only [LinearMap.comp_apply] at hi hb ⊢
    rw [← hi, chainInclusion_lcomapDomain_chainRetraction h hL, hb,
      chainInclusion_lcomapDomain_chainRetraction h hL]
  inclusion_comp_retraction_zero := LinearMap.ext fun c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      chainInclusion_lcomapDomain_chainRetraction h hL, h.chainRetraction_zero R]
  inclusion_comp_retraction_succ n := LinearMap.ext fun c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      chainInclusion_lcomapDomain_chainRetraction h hL, h.chainRetraction_succ R]

end FreePair

/-- **Every finite string of vertex-keeping elementary collapses gives a chain deformation
retraction.** -/
theorem nonempty_of_reflTransGen
    (hKL : Relation.ReflTransGen
      (fun A B : _root_.AbstractSimplicialComplex ι =>
        ElementaryCollapsesTo A.toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex)
      K L) :
    Nonempty (OrderedChainDeformation R K L) := by
  induction hKL with
  | refl => exact ⟨refl R K⟩
  | tail _ hstep ih =>
    obtain ⟨D⟩ := ih
    obtain ⟨σ, τ, hfree, -, hmem⟩ := hstep.exists_pair
    refine ⟨D.trans (ofIsFreePair hfree (SetLike.ext fun ω => ?_))⟩
    rw [hmem, mem_deletion]
    exact (mem_deletion_of_isFreePair _ hfree).symm

end OrderedChainDeformation

end TauCeti
