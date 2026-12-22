/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.Bump
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder.Basic
import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# The cells of the join cylinder

Let `i : A ⟶ B` be a map of simplicial sets. For a map `σ : K ⟶ B`, the *link* of `σ` is
`A ×_B B_{σ/}`, the simplicial set of extensions of `σ` to a join `K ⋆ Y ⟶ B` with a lift to `A` of
the restriction to `Y`. It comes with a universal map `K ⋆ link σ ⟶ joinCylinder i` over `Δ[1]`,
the *cell* of `σ`.

The cells of the simplices of `B` of dimension less than `k`, together with `A`, form the part
`skel i k` of the join cylinder. These parts exhaust the join cylinder, and `skel i (k + 1)` is
obtained from `skel i k` by gluing the cells `Δ[k] ⋆ link σ` for all the `k`-simplices `σ` of `B`,
degenerate ones included. The part of `Δ[k] ⋆ link σ` which is glued is `∂Δ[k] ⋆ link σ` if no
operator `SimplexCategory.bump j` fixes `σ`. Otherwise it is the union of `∂Δ[k] ⋆ link σ` and
`Δ[k] ⋆ degeneratePart σ`, where `degeneratePart σ` is the union of the images of the idempotent
endomorphisms of `link σ` induced by the operators `bump j` fixing `σ`.

## Main definitions

* `SSet.joinCylinder.link i σ`: the link of `σ : K ⟶ B`.
* `SSet.joinCylinder.cell i σ`: the universal map from `K ⋆ link i σ` to the join cylinder.
* `SSet.joinCylinder.link.toComma`: the restriction of the link of `σ` to the comma simplicial set
  of a vertex of `σ`.
* `SSet.joinCylinder.skel i k`: the union of `A` and the cells of dimension less than `k`.
* `SSet.joinCylinder.degeneratePart σ`: the union of the retracts of the link of `σ` arising from
  degeneracies of `σ`.

## Main results

* `SSet.joinCylinder.exists_map_comp_cell_eq`, `SSet.joinCylinder.map_comp_cell_injective`: the
  universal property of the cells.
* `SSet.joinCylinder.mem_range_or_of_cell_app_mem_skel`: the part of a cell lying in the previous
  skeleton.
* `SSet.joinCylinder.eq_of_cell_app_eq`: the cells are disjoint and injective outside the previous
  skeleton.
* `SSet.joinCylinder.skel_zero`, `SSet.joinCylinder.iSup_skel`: the skeleta start at `A` and
  exhaust the join cylinder.
* `SSet.joinCylinder.exists_skel_extension`: a map on `skel i k` extends to `skel i (k + 1)` as soon
  as it extends compatibly to the cells of dimension `k`.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 4.3.2.13, where limit cones are extended along the
  inclusion of a full subcategory by the same kind of induction on simplices.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.joinCylinder

variable {A B K K' K'' L Y : SSet.{u}} (i : A ⟶ B)

/-- The link `A ×_B B_{σ/}` of a map `σ : K ⟶ B`, with respect to `i : A ⟶ B`. For the constant map
`Δ[0] ⟶ B` at a vertex `b`, this is the comma simplicial set `comma i b`. -/
noncomputable def link (σ : K ⟶ B) : SSet.{u} := pullback i (coslice.π σ)

namespace link

variable (σ : K ⟶ B)

/-- The projection of the link to `A`. -/
noncomputable def π : link i σ ⟶ A := pullback.fst _ _

/-- The projection of the link to the coslice. -/
noncomputable def toCoslice : link i σ ⟶ coslice σ := pullback.snd _ _

/-- The defining square of the link. -/
lemma isPullback : IsPullback (π i σ) (toCoslice i σ) i (coslice.π σ) :=
  IsPullback.of_hasPullback _ _

/-- The tautological extension of `σ : K ⟶ B` to the join of `K` with the link of `σ`. -/
noncomputable def coneMap : join K (link i σ) ⟶ B :=
  (coslice.homEquiv (toCoslice i σ)).val

/-- The tautological map `K ⋆ link i σ ⟶ B` extends `σ`. -/
@[reassoc (attr := simp)]
lemma inl_coneMap : join.inl _ _ ≫ coneMap i σ = σ :=
  (coslice.homEquiv (toCoslice i σ)).property

/-- The restriction of the tautological map `K ⋆ link i σ ⟶ B` to the link lifts to `A`. -/
@[reassoc (attr := simp)]
lemma inr_coneMap : join.inr _ _ ≫ coneMap i σ = π i σ ≫ i := by
  rw [coneMap, ← coslice.comp_π, (isPullback i σ).w]

end link

/-- The cell of `σ : K ⟶ B`: the universal map over `Δ[1]` from a join with left factor `K` to the
join cylinder of `i : A ⟶ B` which restricts to `σ` on `K`. -/
noncomputable def cell (σ : K ⟶ B) : join K (link i σ) ⟶ joinCylinder i :=
  ofJoin (link.coneMap i σ) (link.π i σ) (link.inr_coneMap i σ)

@[reassoc (attr := simp)]
lemma cell_toBase (σ : K ⟶ B) : cell i σ ≫ toBase i = link.coneMap i σ := by simp [cell]

@[reassoc (attr := simp)]
lemma cell_π (σ : K ⟶ B) : cell i σ ≫ π i = join.π _ _ := by simp [cell]

@[reassoc (attr := simp)]
lemma inr_cell (σ : K ⟶ B) : join.inr _ _ ≫ cell i σ = link.π i σ ≫ inr i := by simp [cell]

variable {i} {σ : K ⟶ B}

/-- A map `K ⋆ Y ⟶ joinCylinder i` over `Δ[1]` restricting to `σ` on `K` factors through the cell of
`σ`, by a map from `Y` to the link of `σ`. -/
lemma exists_map_comp_cell_eq {F : join K Y ⟶ joinCylinder i} (hF : F ≫ π i = join.π K Y)
    (hσ : join.inl _ _ ≫ F ≫ toBase i = σ) :
    ∃ ρ : Y ⟶ link i σ, join.map (𝟙 K) ρ ≫ cell i σ = F := by
  obtain ⟨a, ha⟩ := exists_comp_inr_eq (F := join.inr _ _ ≫ F) (by simp [hF])
  refine ⟨(link.isPullback i σ).lift a (coslice.homEquiv.symm ⟨F ≫ toBase i, hσ⟩) ?_, ?_⟩
  · simpa using congr($ha ≫ toBase i)
  · refine hom_ext_of_comp_π (by simp) hF ?_ (by simp [ha])
    rw [Category.assoc, cell_toBase, link.coneMap, ← coslice.homEquiv_comp_coe, IsPullback.lift_snd,
      Equiv.apply_symm_apply]

/-- The factorization of a map through the cell of `σ` is unique. -/
lemma map_comp_cell_injective {ρ ρ' : Y ⟶ link i σ}
    (h : join.map (𝟙 K) ρ ≫ cell i σ = join.map (𝟙 K) ρ' ≫ cell i σ) : ρ = ρ' := by
  refine (link.isPullback i σ).hom_ext ?_ (coslice.hom_ext ?_)
  · have := congr(join.inr _ _ ≫ $h)
    rw [← cancel_mono (inr i)]
    simpa only [Category.assoc, join.inr_map_assoc, inr_cell] using this
  · simpa [coslice.homEquiv_comp_coe, link.coneMap] using congr($h ≫ toBase i)

variable {σ' : K' ⟶ B} {σ'' : K'' ⟶ B}

/-- The restriction map from the link of `σ : K ⟶ B` to the link of `θ ≫ σ`, for `θ : K' ⟶ K`. -/
noncomputable def link.map (θ : K' ⟶ K) (h : θ ≫ σ = σ') : link i σ ⟶ link i σ' :=
  (exists_map_comp_cell_eq (F := join.map θ (𝟙 _) ≫ cell i σ) (by simp) (by simpa using h)).choose

/-- The restriction map of links is characterized by its compatibility with the cells. -/
@[reassoc (attr := simp)]
lemma map_linkMap_cell (θ : K' ⟶ K) (h : θ ≫ σ = σ') :
    join.map (𝟙 _) (link.map θ h) ≫ cell i σ' = join.map θ (𝟙 _) ≫ cell i σ :=
  (exists_map_comp_cell_eq (F := join.map θ (𝟙 _) ≫ cell i σ) (by simp)
    (by simpa using h)).choose_spec

/-- Restricting a link along the identity gives the identity. -/
@[simp]
lemma link.map_id : link.map (i := i) (σ := σ) (𝟙 K) (Category.id_comp _) = 𝟙 _ := by
  apply map_comp_cell_injective
  simp

/-- The restriction maps of links are functorial. -/
@[reassoc (attr := simp)]
lemma link.map_comp_map (θ : K' ⟶ K) (h : θ ≫ σ = σ') (θ' : K'' ⟶ K') (h' : θ' ≫ σ' = σ'') :
    link.map (i := i) θ h ≫ link.map θ' h' = link.map (θ' ≫ θ) (by simp [h, h']) := by
  apply map_comp_cell_injective
  have h₁ := congr(join.map θ' (𝟙 _) ≫ $(map_linkMap_cell (i := i) θ h))
  have h₂ := congr(join.map (𝟙 _) (link.map (i := i) θ h) ≫ $(map_linkMap_cell (i := i) θ' h'))
  simp only [← join.map_comp_assoc, Category.comp_id, Category.id_comp] at h₁ h₂
  rw [map_linkMap_cell, h₂, h₁]

/-- The restriction map from the link of `σ : K ⟶ B` to the comma simplicial set of the vertex of
`B` which is the image under `σ` of a vertex of `K`. -/
noncomputable def link.toComma (θ : Δ[0] ⟶ K) {b : B _⦋0⦌} (h : θ ≫ σ = const b) :
    link i σ ⟶ comma i b :=
  comma.lift (link.π i σ) (join.map θ (𝟙 _) ≫ link.coneMap i σ) (by simp [h])
    (by simp)

@[reassoc (attr := simp)]
lemma link.toComma_π (θ : Δ[0] ⟶ K) {b : B _⦋0⦌} (h : θ ≫ σ = const b) :
    link.toComma (i := i) θ h ≫ comma.π i b = link.π i σ :=
  comma.lift_π _ _ _ _

/-- The restriction of the link to a comma simplicial set is characterized by its compatibility with
the cell and the comma cone. -/
@[reassoc]
lemma map_toComma_commaCone (θ : Δ[0] ⟶ K) {b : B _⦋0⦌} (h : θ ≫ σ = const b) :
    join.map (𝟙 _) (link.toComma θ h) ≫ commaCone i b = join.map θ (𝟙 _) ≫ cell i σ :=
  hom_ext_of_comp_π (by simp) (by simp) (by simp [link.toComma]) (by simp [link.toComma])

/-- The restrictions of links to comma simplicial sets are compatible with the restriction maps. -/
@[reassoc (attr := simp)]
lemma link.map_comp_toComma (θ : Δ[0] ⟶ K') (φ : K' ⟶ K) (h : φ ≫ σ = σ') {b : B _⦋0⦌}
    (h' : θ ≫ σ' = const b) :
    link.map (i := i) φ h ≫ link.toComma θ h' =
      link.toComma (θ ≫ φ) (by rw [Category.assoc, h, h']) := by
  apply map_comp_commaCone_injective
  have h₁ := congr(join.map θ (𝟙 _) ≫ $(map_linkMap_cell (i := i) φ h))
  have h₂ := congr(join.map (𝟙 _) (link.map (i := i) φ h) ≫ $(map_toComma_commaCone θ h'))
  simp only [← join.map_comp_assoc, Category.comp_id, Category.id_comp] at h₁ h₂
  rw [h₂, h₁, map_toComma_commaCone]

/-- The restriction of the link of `σ` to the comma simplicial set of a vertex of `σ` is a base
change of the restriction of coslices. -/
lemma link.isPullback_toComma (θ : Δ[0] ⟶ K) {b : B _⦋0⦌} (h : θ ≫ σ = const b) :
    IsPullback (link.toComma (i := i) θ h) (link.toCoslice i σ) (comma.toCoslice i b)
      (coslice.map θ (𝟙 B) (by simpa using h)) := by
  refine IsPullback.of_right (h₁₂ := comma.π i b) (h₂₂ := coslice.π _) ?_ (coslice.hom_ext ?_)
    (comma.isPullback i b)
  · rw [coslice.map_π, Category.comp_id, link.toComma, comma.lift_π]
    exact link.isPullback i σ
  · simp [link.toComma, link.coneMap]

/-- The union, in the join cylinder of `i : A ⟶ B`, of `A` and of the cells of the simplices of `B`
of dimension less than `k`. -/
noncomputable def skel (i : A ⟶ B) (k : ℕ) : (joinCylinder i).Subcomplex :=
  Subcomplex.range (inr i) ⊔
    ⨆ s : Σ m : Fin k, (Δ[m] : SSet.{u}) ⟶ B, Subcomplex.range (cell i s.2)

/-- A simplex lies in `skel i k` iff it comes from `A` or from a cell of dimension less than `k`. -/
lemma mem_skel_iff {k : ℕ} {n : SimplexCategoryᵒᵖ} (x : (joinCylinder i).obj n) :
    x ∈ (skel i k).obj n ↔ x ∈ (Subcomplex.range (inr i)).obj n ∨
      ∃ (m : ℕ) (_ : m < k) (σ : (Δ[m] : SSet.{u}) ⟶ B),
        x ∈ (Subcomplex.range (cell i σ)).obj n := by
  simp only [skel, Subfunctor.max_obj, Set.mem_union, Subfunctor.iSup_obj, Set.mem_iUnion,
    Sigma.exists, Fin.exists_iff]

/-- The union of the images of the endomorphisms of the link of `σ : Δ[k] ⟶ B` which are induced by
the operators `SimplexCategory.bump j` fixing `σ`. -/
noncomputable def degeneratePart {k : ℕ} (σ : Δ[k] ⟶ B) : (link i σ).Subcomplex :=
  ⨆ j : {j : Fin k // stdSimplex.map (SimplexCategory.bump j) ≫ σ = σ},
    Subcomplex.range (link.map (stdSimplex.map (SimplexCategory.bump j.val)) j.property)

/-- The degenerate part as a union of ranges. -/
lemma degeneratePart_def {k : ℕ} (σ : Δ[k] ⟶ B) : degeneratePart (i := i) σ =
    ⨆ j : {j : Fin k // stdSimplex.map (SimplexCategory.bump j) ≫ σ = σ},
      Subcomplex.range (link.map (stdSimplex.map (SimplexCategory.bump j.val)) j.property) :=
  (rfl)

lemma mem_degeneratePart_iff {k : ℕ} {σ : Δ[k] ⟶ B} {n : SimplexCategoryᵒᵖ}
    {x : (link i σ).obj n} : x ∈ (degeneratePart σ).obj n ↔
      ∃ j : {j : Fin k // stdSimplex.map (SimplexCategory.bump j) ≫ σ = σ},
        x ∈ (Subcomplex.range (link.map (stdSimplex.map (SimplexCategory.bump j.val))
          j.property)).obj n := by
  simp only [degeneratePart, Subfunctor.iSup_obj, Set.mem_iUnion]

/-- The skeleta of the join cylinder are increasing. -/
lemma skel_mono : Monotone (skel i) := fun k l hkl n x hx ↦ by
  obtain hx | ⟨m, hm, σ, hx⟩ := (mem_skel_iff _).1 hx
  · exact (mem_skel_iff _).2 (.inl hx)
  · exact (mem_skel_iff _).2 (.inr ⟨m, hm.trans_le hkl, σ, hx⟩)

lemma range_inr_le_skel (k : ℕ) : Subcomplex.range (inr i) ≤ skel i k := le_sup_left

variable (i) in
/-- The part `skel i 0` of the join cylinder is `A`. -/
lemma skel_zero : skel i 0 = Subcomplex.range (inr i) := by
  refine le_antisymm (fun n x hx ↦ ?_) (range_inr_le_skel 0)
  obtain hx | ⟨m, hm, -⟩ := (mem_skel_iff x).1 hx
  · exact hx
  · exact (Nat.not_lt_zero m hm).elim

lemma range_cell_le_skel {m k : ℕ} (h : m < k) (σ : Δ[m] ⟶ B) :
    Subcomplex.range (cell i σ) ≤ skel i k :=
  fun _ _ hx ↦ (mem_skel_iff _).2 (.inr ⟨m, h, σ, hx⟩)

/-- The comma cones lie in the positive skeleta. -/
lemma range_commaCone_le_skel (b : B _⦋0⦌) {k : ℕ} (hk : 0 < k) :
    Subcomplex.range (commaCone i b) ≤ skel i k := by
  obtain ⟨ρ, hρ⟩ := exists_map_comp_cell_eq (F := commaCone i b) (by simp) rfl
  rw [← hρ]
  exact (Subfunctor.range_comp_le _ _).trans (range_cell_le_skel hk _)

/-- A map to the cell of a `k`-simplex which is not surjective on the factor `Δ[k]` lands in
`skel i k`. -/
lemma range_map_comp_cell_le_skel {k a : ℕ} (σ : Δ[k] ⟶ B) (u : ⦋a⦌ ⟶ ⦋k⦌)
    (hu : ¬ Function.Surjective u) (ρ : Y ⟶ link i σ) :
    Subcomplex.range (join.map (stdSimplex.map u) ρ ≫ cell i σ) ≤ skel i k := by
  obtain _ | k := k
  · exact (hu fun x ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
  obtain ⟨j, v, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective u hu
  have h : join.map (stdSimplex.map (v ≫ SimplexCategory.δ j)) ρ ≫ cell i σ =
      (join.map (stdSimplex.map v) (ρ ≫ link.map (stdSimplex.map (SimplexCategory.δ j)) rfl)) ≫
        cell i (stdSimplex.map (SimplexCategory.δ j) ≫ σ) := by
    have := congr(join.map (stdSimplex.map v) ρ ≫
      $(map_linkMap_cell (i := i) (σ := σ) (stdSimplex.map (SimplexCategory.δ j)) rfl))
    simp only [← join.map_comp_assoc, Category.comp_id] at this
    rw [this, ← Functor.map_comp]
  rw [h]
  exact (Subfunctor.range_comp_le _ _).trans (range_cell_le_skel k.lt_succ_self _)

/-- For a simplex `x` of the join cylinder, either `x` lies in `A`, or the domain of `x` is
identified over `Δ[1]` with a join `Δ[a] ⋆ Y`, where `Y` is empty or a standard simplex. -/
lemma exists_presentation {n : ℕ} (x : Δ[n] ⟶ joinCylinder i) :
    (∃ a, a ≫ inr i = x) ∨ ∃ (a : ℕ) (Y : SSet.{u}) (e : Δ[n] ≅ join Δ[a] Y),
      e.hom ≫ join.π _ _ = x ≫ π i ∧ (¬ Y.Nonempty ∨ ∃ b, Y = Δ[b]) := by
  by_cases h : yonedaEquiv (x ≫ π i) 0 = 0
  · obtain ⟨a, Y, e, he⟩ := join.exists_iso_stdSimplex _ h
    exact .inr ⟨a, Y, e, he⟩
  · refine .inl (exists_comp_inr_eq (yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)))
    rw [stdSimplex.yonedaEquiv_eq_app_id (const _), stdSimplex.const_app_apply]
    have h₁ := Fin.eq_one_of_ne_zero _ h
    have h₂ : yonedaEquiv (x ≫ π i) 0 ≤ yonedaEquiv (x ≫ π i) j :=
      stdSimplex.monotone_apply _ (Fin.zero_le _)
    exact le_antisymm (Fin.le_last _) (h₁ ▸ h₂)

/-- An equality between simplices of two cells may be restricted along a section of the operator on
the first factor. -/
private lemma comp_eq_of_section {a k m : ℕ} {σ : Δ[k] ⟶ B} {σ' : Δ[m] ⟶ B} {u : ⦋a⦌ ⟶ ⦋k⦌}
    {u' : ⦋a⦌ ⟶ ⦋m⦌} {ρ : Y ⟶ link i σ} {ρ' : Y ⟶ link i σ'}
    (h : join.map (stdSimplex.map u) ρ ≫ cell i σ = join.map (stdSimplex.map u') ρ' ≫ cell i σ')
    {s : ⦋k⦌ ⟶ ⦋a⦌} (hs : s ≫ u = 𝟙 _) :
    join.map (𝟙 _) ρ ≫ cell i σ = join.map (stdSimplex.map (s ≫ u')) ρ' ≫ cell i σ' := by
  have := congr(join.map (stdSimplex.map s) (𝟙 _) ≫ $h)
  simpa only [← join.map_comp_assoc, ← Functor.map_comp, hs, Category.id_comp,
    CategoryTheory.Functor.map_id] using this

/-- An equality between a simplex and its restriction to the left factor determines that factor. -/
private lemma comp_eq_of_map_comp_cell {k m : ℕ} {σ : Δ[k] ⟶ B} {σ' : Δ[m] ⟶ B}
    {v : Δ[k] ⟶ Δ[m]} {ρ : Y ⟶ link i σ} {ρ' : Y ⟶ link i σ'}
    (h : join.map (𝟙 _) ρ ≫ cell i σ = join.map v ρ' ≫ cell i σ') : v ≫ σ' = σ := by
  simpa using congr(join.inl _ _ ≫ $h ≫ toBase i).symm

/-- The part `∂Δ[k] ⋆ link σ` of the cell of a `k`-simplex `σ` lies in `skel i k`. -/
lemma range_map_boundary_comp_cell_le_skel {k : ℕ} (σ : Δ[k] ⟶ B) :
    Subcomplex.range (join.map ∂Δ[k].ι (𝟙 _) ≫ cell i σ) ≤ skel i k := by
  rintro ⟨n⟩ _ ⟨z, rfl⟩
  induction n using SimplexCategory.rec with | _ n
  obtain ⟨z, rfl⟩ := yonedaEquiv.surjective z
  rw [← yonedaEquiv_comp]
  obtain ⟨b, hb⟩ | ⟨a, Y, e, he, -⟩ := exists_presentation (z ≫ join.map ∂Δ[k].ι (𝟙 _) ≫ cell i σ)
  · rw [← hb]
    exact range_inr_le_skel _ _ ⟨yonedaEquiv b, (yonedaEquiv_comp _ _).symm⟩
  · obtain ⟨w, ρ, hw⟩ := join.exists_eq_map (F := e.inv ≫ z)
      (by simpa [Iso.inv_comp_eq] using he.symm)
    obtain ⟨u, hu⟩ := stdSimplex.map_surjective (w ≫ ∂Δ[k].ι)
    have hz : z ≫ join.map ∂Δ[k].ι (𝟙 _) ≫ cell i σ =
        e.hom ≫ join.map (stdSimplex.map u) ρ ≫ cell i σ := by
      rw [hu, ← Iso.inv_comp_eq, reassoc_of% hw, ← join.map_comp_assoc, Category.comp_id]
    rw [hz]
    refine range_map_comp_cell_le_skel σ u ((boundary.exists_comp_ι_eq_iff u).1 ⟨w, hu.symm⟩) ρ _
      ⟨yonedaEquiv e.hom, (yonedaEquiv_comp _ _).symm⟩

/-- If a `k`-simplex `σ` is fixed by some operator `bump j₀`, then the part
`Δ[k] ⋆ degeneratePart σ` of its cell lies in `skel i k`. The assumption is needed when the
degenerate part is empty, since the left factor `Δ[k]` of the cell need not lie in `skel i k`. -/
lemma range_map_degeneratePart_comp_cell_le_skel {k : ℕ} {σ : Δ[k] ⟶ B} {j₀ : Fin k}
    (hj₀ : stdSimplex.map (SimplexCategory.bump j₀) ≫ σ = σ) :
    Subcomplex.range (join.map (𝟙 _) (degeneratePart (i := i) σ).ι ≫ cell i σ) ≤ skel i k := by
  rintro ⟨n⟩ _ ⟨z, rfl⟩
  induction n using SimplexCategory.rec with | _ n
  obtain ⟨z, rfl⟩ := yonedaEquiv.surjective z
  rw [← yonedaEquiv_comp]
  obtain ⟨b, hb⟩ | ⟨a, Y, e, he, hY⟩ :=
    exists_presentation (z ≫ join.map (𝟙 _) (degeneratePart (i := i) σ).ι ≫ cell i σ)
  · rw [← hb]
    exact range_inr_le_skel _ _ ⟨yonedaEquiv b, (yonedaEquiv_comp _ _).symm⟩
  obtain ⟨u, ρ, rfl⟩ := join.exists_eq_comp_map (e := e) (z := z) (by simpa using he)
  -- The part in the link lies in a single retract.
  obtain ⟨j, hj, w, hw⟩ : ∃ (j : Fin k) (hj : stdSimplex.map (SimplexCategory.bump j) ≫ σ = σ)
      (w : Y ⟶ link i σ),
      ρ ≫ (degeneratePart σ).ι = w ≫ link.map (stdSimplex.map (SimplexCategory.bump j)) hj := by
    obtain hY | ⟨b, rfl⟩ := hY
    · exact ⟨j₀, hj₀, ρ ≫ (degeneratePart σ).ι, (isInitialOfNotNonempty hY).hom_ext _ _⟩
    · obtain ⟨j, w, hw⟩ := mem_degeneratePart_iff.1 (yonedaEquiv ρ).property
      obtain ⟨w, rfl⟩ := yonedaEquiv.surjective w
      refine ⟨j, j.property, w, yonedaEquiv.injective ?_⟩
      rw [yonedaEquiv_comp, yonedaEquiv_comp]
      exact hw.symm
  have h := congr(join.map (stdSimplex.map u) w ≫ $(map_linkMap_cell (i := i) _ hj))
  simp only [← join.map_comp_assoc, ← hw, Category.comp_id, ← Functor.map_comp] at h
  rw [Category.assoc, ← join.map_comp_assoc, Category.comp_id, h]
  exact range_map_comp_cell_le_skel σ _ (fun hs ↦ SimplexCategory.not_surjective_bump j
    (Function.Surjective.of_comp (g := u) hs)) w _
    ⟨yonedaEquiv e.hom, (yonedaEquiv_comp _ _).symm⟩

/-- A simplex of the cell of a `k`-simplex `σ` which lies in `skel i k` is in `∂Δ[k] ⋆ link σ`, or
some operator `bump j` fixes `σ` and the simplex is in `Δ[k] ⋆ degeneratePart σ`. -/
lemma mem_range_or_of_cell_app_mem_skel {k : ℕ} {σ : Δ[k] ⟶ B} {n : SimplexCategoryᵒᵖ}
    {z : (join Δ[k] (link i σ)).obj n} (hz : (cell i σ).app n z ∈ (skel i k).obj n) :
    z ∈ (Subcomplex.range (join.map ∂Δ[k].ι (𝟙 (link i σ)))).obj n ∨
      (∃ j : Fin k, stdSimplex.map (SimplexCategory.bump j) ≫ σ = σ) ∧
        z ∈ (Subcomplex.range (join.map (𝟙 Δ[k]) (degeneratePart (i := i) σ).ι)).obj n := by
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  obtain ⟨z, rfl⟩ := yonedaEquiv.surjective z
  rw [← yonedaEquiv_comp] at hz
  have hinr (b : Δ[n] ⟶ A) (hb : b ≫ inr i = z ≫ cell i σ) :
      yonedaEquiv z ∈ (Subcomplex.range (join.map ∂Δ[k].ι (𝟙 (link i σ)))).obj _ := by
    obtain ⟨l, rfl⟩ := join.exists_comp_inr_eq_iff.2 (by
      simpa using congr($hb ≫ π i).symm : z ≫ join.π _ _ = _)
    exact ⟨yonedaEquiv (l ≫ join.inr _ _), by rw [← yonedaEquiv_comp]; simp⟩
  obtain ⟨b, hb⟩ | ⟨m, hm, σ', z', hz'⟩ := (mem_skel_iff _).1 hz
  · obtain ⟨b, rfl⟩ := yonedaEquiv.surjective b
    exact .inl (hinr b (yonedaEquiv.injective (by rw [← hb, yonedaEquiv_comp])))
  obtain ⟨z', rfl⟩ := yonedaEquiv.surjective z'
  rw [← yonedaEquiv_comp, EmbeddingLike.apply_eq_iff_eq] at hz'
  obtain ⟨b, hb⟩ | ⟨a, Y, e, he, -⟩ := exists_presentation (z ≫ cell i σ)
  · exact .inl (hinr b hb)
  obtain ⟨u', ρ', rfl⟩ := join.exists_eq_comp_map (e := e) (z := z') (by rw [he, ← hz']; simp)
  obtain ⟨u, ρ, rfl⟩ := join.exists_eq_comp_map (e := e) (z := z) (by simpa using he)
  simp only [Category.assoc, Iso.cancel_iso_hom_left] at hz'
  by_cases hu : Function.Surjective u
  -- If `u` has a section, the simplex `σ` is degenerate and `ρ` is fixed by some `bump j`.
  · obtain ⟨s, hs, -⟩ := SimplexCategory.exists_section_apply_eq u hu 0
    have h := comp_eq_of_section hz'.symm hs
    obtain ⟨j, hj⟩ := SimplexCategory.exists_bump_comp_eq hm (s ≫ u')
    have hσ : stdSimplex.map (SimplexCategory.bump j) ≫ σ = σ := by
      rw [← comp_eq_of_map_comp_cell h, ← Functor.map_comp_assoc, hj]
    have hρ : ρ ≫ link.map (stdSimplex.map (SimplexCategory.bump j)) hσ = ρ := by
      apply map_comp_cell_injective
      have h₁ := congr(join.map (stdSimplex.map (SimplexCategory.bump j)) (𝟙 _) ≫ $h)
      have h₂ := congr(join.map (𝟙 _) ρ ≫ $(map_linkMap_cell (i := i) _ hσ))
      simp only [← join.map_comp_assoc, ← Functor.map_comp, hj, Category.comp_id,
        Category.id_comp] at h₁ h₂
      rw [h₂, h₁, h]
    have hD : Subcomplex.range ρ ≤ degeneratePart σ := by
      rw [← hρ]
      exact (Subfunctor.range_comp_le _ _).trans
        fun _ _ hx ↦ mem_degeneratePart_iff.2 ⟨⟨j, hσ⟩, hx⟩
    refine .inr ⟨⟨j, hσ⟩, yonedaEquiv (e.hom ≫ join.map (stdSimplex.map u)
      (Subcomplex.lift ρ hD)), ?_⟩
    rw [← yonedaEquiv_comp, Category.assoc, ← join.map_comp, Subcomplex.lift_ι, Category.comp_id]
  · obtain ⟨w, hw⟩ := (boundary.exists_comp_ι_eq_iff u).2 hu
    refine .inl ⟨yonedaEquiv (e.hom ≫ join.map w ρ), ?_⟩
    rw [← yonedaEquiv_comp, Category.assoc, ← join.map_comp, hw, Category.comp_id]

/-- A simplex of the join cylinder outside `skel i k` lies in at most one cell of dimension `k`, and
comes from at most one simplex of it. -/
lemma eq_of_cell_app_eq {k : ℕ} {σ σ' : Δ[k] ⟶ B} {n : SimplexCategoryᵒᵖ}
    {z : (join Δ[k] (link i σ)).obj n} {z' : (join Δ[k] (link i σ')).obj n}
    (h : (cell i σ).app n z = (cell i σ').app n z')
    (hz : (cell i σ).app n z ∉ (skel i k).obj n) :
    (⟨σ, z⟩ : Σ σ : Δ[k] ⟶ B, (join Δ[k] (link i σ)).obj n) = ⟨σ', z'⟩ := by
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  obtain ⟨z, rfl⟩ := yonedaEquiv.surjective z
  obtain ⟨z', rfl⟩ := yonedaEquiv.surjective z'
  rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, EmbeddingLike.apply_eq_iff_eq] at h
  rw [← yonedaEquiv_comp] at hz
  obtain ⟨b, hb⟩ | ⟨a, Y, e, he, -⟩ := exists_presentation (z ≫ cell i σ)
  · rw [← hb] at hz
    exact (hz (range_inr_le_skel _ _ ⟨yonedaEquiv b, (yonedaEquiv_comp _ _).symm⟩)).elim
  obtain ⟨u, ρ, rfl⟩ := join.exists_eq_comp_map (e := e) (z := z) (by simpa using he)
  obtain ⟨u', ρ', rfl⟩ := join.exists_eq_comp_map (e := e) (z := z') (by rw [he, h]; simp)
  simp only [Category.assoc, Iso.cancel_iso_hom_left] at h hz
  have hsurj (τ : Δ[k] ⟶ B) (w : ⦋a⦌ ⟶ ⦋k⦌) (η : Y ⟶ link i τ)
      (hw : join.map (stdSimplex.map u) ρ ≫ cell i σ = join.map (stdSimplex.map w) η ≫ cell i τ) :
      Function.Surjective w := by
    by_contra hw'
    exact hz (hw ▸ range_map_comp_cell_le_skel τ w hw' η _
      ⟨yonedaEquiv e.hom, (yonedaEquiv_comp _ _).symm⟩)
  have hu := hsurj σ u ρ rfl
  have hs {s : ⦋k⦌ ⟶ ⦋a⦌} (hs : s ≫ u = 𝟙 _) : s ≫ u' = 𝟙 _ := by
    have h₁ := congr(join.map (stdSimplex.map u) (𝟙 _) ≫ $(comp_eq_of_section h hs))
    simp only [← join.map_comp_assoc, ← Functor.map_comp, Category.comp_id, Category.id_comp] at h₁
    have h₂ := hsurj _ _ _ h₁
    have : Epi (s ≫ u') := SimplexCategory.epi_iff_surjective.2 (Function.Surjective.of_comp h₂)
    exact SimplexCategory.eq_id_of_epi _
  obtain ⟨s, hsu, -⟩ := SimplexCategory.exists_section_apply_eq u hu 0
  have h₁ := comp_eq_of_section h hsu
  rw [hs hsu, CategoryTheory.Functor.map_id] at h₁
  obtain rfl : σ' = σ := by simpa using comp_eq_of_map_comp_cell h₁
  obtain rfl := map_comp_cell_injective h₁
  obtain rfl : u = u' := by
    ext x : 3
    obtain ⟨s, hsu, hx⟩ := SimplexCategory.exists_section_apply_eq u hu x
    have := ConcreteCategory.congr_hom (hs hsu) (u x)
    exact (this.symm.trans (congrArg u' hx))
  rfl

/-- A map on `skel i k` and compatible maps on the cells of dimension `k` glue to a map on
`skel i (k + 1)`. -/
lemma exists_skel_extension {C : SSet.{u}} {k : ℕ} (H : (skel i k : SSet) ⟶ C)
    (ψ : ∀ σ : Δ[k] ⟶ B, join Δ[k] (link i σ) ⟶ C)
    (hψ : ∀ σ n z (hz : (cell i σ).app n z ∈ (skel i k).obj n), (ψ σ).app n z = H.app n ⟨_, hz⟩) :
    ∃ H' : (skel i (k + 1) : SSet) ⟶ C, Subfunctor.homOfLe (skel_mono k.le_succ) ≫ H' = H ∧
      ∀ σ, Subfunctor.lift (cell i σ) (range_cell_le_skel k.lt_succ_self σ) ≫ H' = ψ σ := by
  let Z : Option (Δ[k] ⟶ B) → SSet.{u} := fun o ↦ o.elim (skel i k) fun σ ↦ join Δ[k] (link i σ)
  let f : ∀ o, Z o ⟶ joinCylinder i
    | none => (skel i k).ι
    | some σ => cell i σ
  let g : ∀ o, Z o ⟶ C
    | none => H
    | some σ => ψ σ
  obtain ⟨φ, hφ⟩ := Subfunctor.exists_desc_iSup_range f g fun o o' n z w hzw ↦ by
    match o, o' with
    | none, none => exact congrArg (H.app n) (Subtype.ext hzw)
    | none, some σ =>
      have hw : (cell i σ).app n w ∈ (skel i k).obj n := hzw ▸ z.property
      exact (congrArg (H.app n) (Subtype.ext hzw)).trans (hψ σ n w hw).symm
    | some σ, none =>
      have hz : (cell i σ).app n z ∈ (skel i k).obj n := hzw ▸ w.property
      exact (hψ σ n z hz).trans (congrArg (H.app n) (Subtype.ext hzw))
    | some σ, some σ' =>
      by_cases hz : (cell i σ).app n z ∈ (skel i k).obj n
      · have hw : (cell i σ').app n w ∈ (skel i k).obj n := hzw ▸ hz
        exact (hψ σ n z hz).trans ((congrArg (H.app n) (Subtype.ext hzw)).trans (hψ σ' n w hw).symm)
      · have h := eq_of_cell_app_eq hzw hz
        cases h
        rfl
  have hle : skel i (k + 1) ≤ ⨆ o, Subcomplex.range (f o) := fun n x hx ↦ by
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    obtain hx | ⟨m, hm, σ, hσ⟩ := (mem_skel_iff x).1 hx
    · exact ⟨none, ⟨x, range_inr_le_skel k _ hx⟩, rfl⟩
    · obtain hm | rfl := Nat.lt_succ_iff_lt_or_eq.1 hm
      · exact ⟨none, ⟨x, range_cell_le_skel hm σ _ hσ⟩, rfl⟩
      · exact ⟨some σ, hσ⟩
  refine ⟨Subfunctor.homOfLe hle ≫ φ, ?_, fun σ ↦ ?_⟩
  · have hmap : Subfunctor.homOfLe (skel_mono k.le_succ) ≫ Subfunctor.homOfLe hle =
        Subfunctor.lift (f none) (le_iSup (fun o ↦ Subcomplex.range (f o)) none) := by
      apply (cancel_mono (Subfunctor.ι _)).1
      simp only [Category.assoc, Subfunctor.homOfLe_ι]
      exact (Subfunctor.lift_ι (f none) _).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun e ↦ e ≫ φ) hmap).trans (hφ none))
  · rw [← Category.assoc, Subfunctor.lift_homOfLe]
    exact hφ (some σ)

variable (i) in
/-- The skeleta exhaust the join cylinder. -/
lemma iSup_skel : ⨆ k, skel i k = ⊤ := by
  refine top_le_iff.1 fun n x _ ↦ ?_
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  obtain ⟨x, rfl⟩ := yonedaEquiv.surjective x
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  obtain ⟨a, rfl⟩ | ⟨a, Y, e, he, -⟩ := exists_presentation x
  · exact ⟨0, range_inr_le_skel _ _ ⟨yonedaEquiv a, (yonedaEquiv_comp _ _).symm⟩⟩
  · obtain ⟨ρ, hρ⟩ := exists_map_comp_cell_eq (F := e.inv ≫ x) (by simp [← he]) rfl
    refine ⟨a + 1, range_cell_le_skel a.lt_succ_self _ _
      ⟨yonedaEquiv (e.hom ≫ join.map (𝟙 _) ρ), ?_⟩⟩
    rw [← yonedaEquiv_comp, Category.assoc, hρ, Iso.hom_inv_id_assoc]

end SSet.joinCylinder
