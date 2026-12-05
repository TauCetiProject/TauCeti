/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeExtension
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder.Cells
import TauCeti.CategoryTheory.Subfunctor.Basic

/-!
# Extending limit cones over the join cylinder

Let `i : A ⟶ B` be a map of simplicial sets, with `B` a quasicategory, and `F : A ⟶ C` a diagram in
a quasicategory. A map from the join cylinder of `i` to `C` extending `F` restricts to a cone over
the diagram `A ×_B B_{b/} ⟶ A ⟶ C`, for every vertex `b` of `B`. We show that every family of limit
cones over these diagrams arises in this way.

The map is constructed by induction on the skeleta of the join cylinder. For a `k`-simplex `σ` of
`B`, the projection from the link of `σ` to the comma simplicial set of the last vertex of `σ` is a
trivial fibration, because `B` is a quasicategory. If no operator `SimplexCategory.bump j` fixes
`σ`, the extension to the cell of `σ` comes from the limit property at the last vertex. Otherwise
the map is already given on part of the link, and extends because this part is a union of retracts
over the comma simplicial set of the last vertex.

## Main results

* `SSet.joinCylinder.exists_extension`: the extension of limit cones over the comma diagrams to a
  map from the join cylinder.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 4.3.2.13, for the inclusion of a full subcategory.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet.joinCylinder

variable {A B C : SSet.{u}} {i : A ⟶ B}

/-- The comma cones lie in the positive skeleta. -/
private lemma range_commaCone_le_skel (b : B _⦋0⦌) {k : ℕ} (hk : 0 < k) :
    Subcomplex.range (commaCone i b) ≤ skel i k := by
  obtain ⟨ρ, hρ⟩ := exists_map_comp_cell_eq (F := commaCone i b) (by simp) rfl
  rw [← hρ]
  exact (Subfunctor.range_comp_le _ _).trans (range_cell_le_skel hk _)

section cells

variable {k : ℕ} (σ : Δ[k] ⟶ B)

/-- The last vertex of `σ`, as a map from `Δ[0]`. -/
private lemma last_comp : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)) ≫ σ =
    const (yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)) ≫ σ)) :=
  yonedaEquiv.injective (by rw [yonedaEquiv_const])

/-- The projection from the link of `σ` to the comma simplicial set of its last vertex is a trivial
fibration. -/
private lemma rlp_toComma_last [Quasicategory B] :
    (monomorphisms SSet.{u}).rlp (link.toComma (i := i) _ (last_comp σ)) := by
  have hj : rightAnodyneExtensions
      (stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k))) := by
    convert rightAnodyneExtensions_const_last.{u} k using 1
    exact yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ rfl)
  have h (j : Δ[0] ⟶ Δ[k]) (hj : rightAnodyneExtensions j) (τ : Δ[0] ⟶ B)
      (hτ : j ≫ σ ≫ 𝟙 B = τ) : (monomorphisms SSet.{u}).rlp (coslice.map j (𝟙 B) hτ) := by
    obtain rfl : j ≫ σ = τ := by simpa using hτ
    exact coslice.rlp_map_of_rightAnodyneExtensions σ hj
  exact (monomorphisms SSet.{u}).rlp.of_isPullback
    (link.isPullback_toComma _ (last_comp σ)).flip (h _ hj _ _)

/-- A map on `skel i (k + 1)` which restricts to limit cones extends to the cell of any
`(k + 1)`-simplex. -/
private lemma exists_cell_extension [Quasicategory B] [Quasicategory C] {k : ℕ}
    (σ : Δ[k + 1] ⟶ B) {F : A ⟶ C}
    {c : ∀ b, (slice (comma.π i b ≫ F)) _⦋0⦌} (hc : ∀ b, slice.IsLimit _ (c b))
    (H : (skel i (k + 1) : SSet) ⟶ C)
    (hcone : ∀ b, Subfunctor.lift (commaCone i b) (range_commaCone_le_skel b (Nat.succ_pos k)) ≫ H =
      (slice.objEquiv (c b)).val) :
    ∃ ψ : join Δ[k + 1] (link i σ) ⟶ C, ∀ n z (hz : (cell i σ).app n z ∈ (skel i (k + 1)).obj n),
      ψ.app n z = H.app n ⟨_, hz⟩ := by
  let g₁ : join ∂Δ[k + 1] (link i σ) ⟶ C :=
    Subfunctor.lift _ (range_map_boundary_comp_cell_le_skel σ) ≫ H
  by_cases hJ : ∃ j, stdSimplex.map (SimplexCategory.bump j) ≫ σ = σ
  · obtain ⟨j₀, hj₀⟩ := hJ
    let g₂ : join Δ[k + 1] (degeneratePart (i := i) σ) ⟶ C :=
      Subfunctor.lift _ (range_map_degeneratePart_comp_cell_le_skel hj₀) ≫ H
    have hD : ∀ D : (link i σ).Subcomplex, D = degeneratePart σ → ∀ q : link i σ ⟶ C,
        (monomorphisms SSet.{u}).rlp
          (slice.map D.ι (𝟙 C) (by simp) : slice q ⟶ slice (D.ι ≫ q)) := by
      rintro _ rfl q
      rw [degeneratePart_def]
      have : Nonempty {j // stdSimplex.map (SimplexCategory.bump j) ≫ σ = σ} := ⟨⟨j₀, hj₀⟩⟩
      refine slice.rlp_map_ι_iSup_range (rlp_toComma_last σ) (fun j ↦ ?_) (fun j l hjl ↦ ?_)
        (fun j ↦ ?_) q
      · simp [← Functor.map_comp]
      · simp [← Functor.map_comp, SimplexCategory.bump_comp_bump_comp_bump hjl]
      · simp only [link.map_comp_toComma, ← Functor.map_comp, SimplexCategory.const_last_comp_bump]
    obtain ⟨ψ, hψ₁, hψ₂⟩ := slice.exists_map_comp_eq_of_rlp ∂Δ[k + 1].ι g₁ g₂ (by
      simp only [g₁, g₂, ← Category.assoc]
      congr 1
      rw [← cancel_mono (Subcomplex.ι _)]
      simp [← join.map_comp_assoc]) (hD _ rfl _)
    refine ⟨ψ, fun n z hz ↦ ?_⟩
    obtain ⟨z, rfl⟩ | ⟨-, z, rfl⟩ := mem_range_or_of_cell_app_mem_skel hz
    · exact congr($(hψ₁).app n z)
    · exact congr($(hψ₂).app n z)
  · let ℓ := stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)) ≫ boundary.ι 0
    have hℓ : ℓ ≫ ∂Δ[k + 1].ι =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last _)) := boundary.lastVertex_ι k
    obtain ⟨ψ, hψ⟩ := (hc _).exists_map_boundary_ι_comp_eq (rlp_toComma_last σ) g₁ ℓ hℓ (by
      rw [← hcone _, ← Category.assoc, ← Category.assoc]
      congr 1
      rw [← cancel_mono (Subcomplex.ι _)]
      simp [← join.map_comp_assoc, hℓ, map_toComma_commaCone])
    refine ⟨ψ, fun n z hz ↦ ?_⟩
    obtain ⟨z, rfl⟩ | ⟨h, -⟩ := mem_range_or_of_cell_app_mem_skel hz
    · exact congr($(hψ).app n z)
    · exact (hJ h).elim

/-- A map on `skel i 0`, which is `A`, extends to the cell of any vertex, by the cone prescribed
there. -/
private lemma exists_cell_extension_zero (σ : Δ[0] ⟶ B) {F : A ⟶ C}
    (c : ∀ b, (slice (comma.π i b ≫ F)) _⦋0⦌) (H : (skel i 0 : SSet) ⟶ C)
    (hF : Subfunctor.lift (inr i) (range_inr_le_skel 0) ≫ H = F) :
    ∃ ψ : join Δ[0] (link i σ) ⟶ C,
      (∀ n z (hz : (cell i σ).app n z ∈ (skel i 0).obj n), ψ.app n z = H.app n ⟨_, hz⟩) ∧
      ∀ (b : B _⦋0⦌) (ρ : comma i b ⟶ link i σ), join.map (𝟙 _) ρ ≫ cell i σ = commaCone i b →
        join.map (𝟙 _) ρ ≫ ψ = (slice.objEquiv (c b)).val := by
  obtain ⟨b, rfl⟩ : ∃ b, const b = σ := ⟨yonedaEquiv σ, yonedaEquiv.injective (yonedaEquiv_const _)⟩
  let t : link i (const b) ⟶ comma i b := link.toComma (𝟙 _) (by simp)
  refine ⟨join.map (𝟙 _) t ≫ (slice.objEquiv (c b)).val, fun n z hz ↦ ?_, fun b' ρ hρ ↦ ?_⟩
  · obtain ⟨z, rfl⟩ | ⟨⟨j, -⟩, -⟩ := mem_range_or_of_cell_app_mem_skel hz
    · -- The boundary of `Δ[0]` is empty, so this part of the cell lies in `A`.
      have h : join.map ∂Δ[0].ι (𝟙 _) ≫ join.map (𝟙 _) t ≫ (slice.objEquiv (c b)).val =
          Subfunctor.lift _ (range_map_boundary_comp_cell_le_skel (const b)) ≫ H := by
        have := join.isIso_inr (L := link i (const b : Δ[0] ⟶ B)) not_nonempty_boundary_zero.{u}
        rw [← cancel_epi (join.inr _ _)]
        have hl : join.inr ∂Δ[0] (link i (const b)) ≫
            Subfunctor.lift _ (range_map_boundary_comp_cell_le_skel (const b)) =
            link.π i (const b) ≫ Subfunctor.lift (inr i) (range_inr_le_skel 0) := by
          rw [← cancel_mono (Subcomplex.ι _)]
          simp
        rw [reassoc_of% hl, hF]
        have ht : t ≫ comma.π i b = link.π i (const b) := link.toComma_π _ _
        simp [(slice.objEquiv (c b)).property, reassoc_of% ht]
      exact congr($(h).app n z)
    · exact j.elim0
  · obtain rfl : b' = b := by
      have h := congr(yonedaEquiv (join.inl _ _ ≫ $hρ ≫ toBase i))
      simpa only [Category.assoc, cell_toBase, join.inl_map_assoc, Category.id_comp,
        link.inl_coneMap, commaCone_toBase, comma.inl_coneMap, yonedaEquiv_const, eq_comm] using h
    have : ρ ≫ t = 𝟙 _ := map_comp_commaCone_injective (by
      have h := map_toComma_commaCone (i := i) (σ := const b') (𝟙 _) (Category.id_comp _)
      rw [← Category.comp_id (𝟙 (Δ[0] : SSet.{u})), join.map_comp_assoc, h]
      simp [hρ])
    rw [← join.map_comp_assoc, this]
    simp

/-- A map on `skel i k` and compatible maps on the cells of dimension `k` glue to a map on
`skel i (k + 1)`. -/
private lemma exists_skel_extension {k : ℕ} (H : (skel i k : SSet) ⟶ C)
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

end cells

variable {F : A ⟶ C} {c : ∀ b, (slice (comma.π i b ≫ F)) _⦋0⦌}

variable (c) in
/-- The maps from `skel i k` to `C` which restrict to `F` and to the cones `c b`, the latter if
`0 < k`. -/
private def Stage (k : ℕ) : Type u :=
  {H : (skel i k : SSet) ⟶ C // Subfunctor.lift (inr i) (range_inr_le_skel k) ≫ H = F ∧
    ∀ (hk : 0 < k) (b : B _⦋0⦌),
      Subfunctor.lift (commaCone i b) (range_commaCone_le_skel b hk) ≫ H =
        (slice.objEquiv (c b)).val}

variable [Quasicategory B] [Quasicategory C]

/-- If the cones `c b` are limit cones, every stage extends to the next one. -/
private lemma exists_stage_succ (hc : ∀ b, slice.IsLimit _ (c b)) {k : ℕ} (H : Stage c k) :
    ∃ H' : Stage c (k + 1), Subfunctor.homOfLe (skel_mono k.le_succ) ≫ H'.val = H.val := by
  obtain ⟨H, hF, hcone⟩ := H
  have hinr (H' : (skel i (k + 1) : SSet) ⟶ C)
      (h : Subfunctor.homOfLe (skel_mono k.le_succ) ≫ H' = H) :
      Subfunctor.lift (inr i) (range_inr_le_skel (k + 1)) ≫ H' = F := by
    rw [← hF, ← h, ← Category.assoc, Subfunctor.lift_homOfLe]
  obtain _ | k := k
  · choose ψ hψ hψ' using fun σ ↦ exists_cell_extension_zero σ c H hF
    obtain ⟨H', hH', hσ⟩ := exists_skel_extension H ψ hψ
    refine ⟨⟨H', hinr H' hH', fun _ b ↦ ?_⟩, hH'⟩
    obtain ⟨ρ, hρ⟩ := exists_map_comp_cell_eq (F := commaCone i b) (by simp) rfl
    rw [← hψ' _ b ρ hρ, ← hσ, ← Category.assoc]
    congr 1
    rw [← cancel_mono (Subcomplex.ι _)]
    simp [hρ]
  · choose ψ hψ using fun σ ↦ exists_cell_extension σ hc H (hcone k.succ_pos)
    obtain ⟨H', hH', -⟩ := exists_skel_extension H ψ hψ
    refine ⟨⟨H', hinr H' hH', fun _ b ↦ ?_⟩, hH'⟩
    rw [← hcone k.succ_pos, ← hH', ← Category.assoc, Subfunctor.lift_homOfLe]

/-- **Extension of limit cones to the join cylinder.** Let `i : A ⟶ B` and `F : A ⟶ C` be maps to
quasicategories, and `c b` a limit cone over the comma diagram `A ×_B B_{b/} ⟶ A ⟶ C` for every
vertex `b` of `B`. There is a map from the join cylinder of `i` to `C` which restricts to `F` and to
all the cones `c b`. -/
theorem exists_extension (hc : ∀ b, slice.IsLimit _ (c b)) :
    ∃ H : joinCylinder i ⟶ C, inr i ≫ H = F ∧
      ∀ b, commaCone i b ≫ H = (slice.objEquiv (c b)).val := by
  have hle : skel i 0 ≤ Subcomplex.range (inr i) := fun n x hx ↦ by
    obtain hx | ⟨m, hm, -⟩ := (mem_skel_iff x).1 hx
    · exact hx
    · exact (Nat.not_lt_zero m hm).elim
  let H₀ : Stage c 0 := ⟨Subfunctor.homOfLe hle ≫ inv (Subfunctor.toRange (inr i)) ≫ F, by
    have : Subfunctor.lift (inr i) (range_inr_le_skel 0) ≫ Subfunctor.homOfLe hle =
      Subfunctor.toRange (inr i) := by
      rw [Subfunctor.lift_homOfLe]
      rw [← cancel_mono (Subcomplex.ι _)]
      simp
    simp [reassoc_of% this], fun h ↦ (lt_irrefl 0 h).elim⟩
  choose next hnext using fun k ↦ exists_stage_succ (k := k) hc
  let H (k : ℕ) : Stage c k := Nat.rec H₀ next k
  have hH {k l : ℕ} (hkl : k ≤ l) {n : SimplexCategoryᵒᵖ} (x : (joinCylinder i).obj n)
      (hx : x ∈ (skel i k).obj n) :
      (H l).val.app n ⟨x, skel_mono hkl _ hx⟩ = (H k).val.app n ⟨x, hx⟩ := by
    induction hkl with
    | refl => rfl
    | @step l hkl ih =>
      rw [← ih]
      exact congr($(hnext l (H l)).app n ⟨x, skel_mono hkl _ hx⟩)
  obtain ⟨φ, hφ⟩ := Subfunctor.exists_desc_iSup_range (fun k ↦ (skel i k).ι) (fun k ↦ (H k).val)
    fun k l n z w hzw ↦ by
      obtain ⟨z, hz⟩ := z
      obtain ⟨w, hw⟩ := w
      obtain rfl : z = w := hzw
      obtain h | h := le_total k l
      · exact (hH h z hz).symm
      · exact hH h z hw
  have htop : ⊤ ≤ ⨆ k, Subcomplex.range (skel i k).ι := by
    simp [iSup_skel]
  let ψ : joinCylinder i ⟶ C := Subfunctor.lift (𝟙 _) (le_top.trans htop) ≫ φ
  have hψ (k : ℕ) : (skel i k).ι ≫ ψ = (H k).val := by
    have hmap : (skel i k).ι ≫ Subfunctor.lift (𝟙 _) (le_top.trans htop) =
        Subfunctor.lift (skel i k).ι (le_iSup (fun k ↦ Subcomplex.range (skel i k).ι) k) := by
      rw [← cancel_mono (Subfunctor.ι _)]
      simp
    rw [← Category.assoc, hmap]
    exact hφ k
  refine ⟨ψ, ?_, fun b ↦ ?_⟩
  · rw [← (H 0).property.1, ← hψ, Subfunctor.lift_ι_assoc]
  · rw [← (H 1).property.2 one_pos, ← hψ, Subfunctor.lift_ι_assoc]

end SSet.joinCylinder
