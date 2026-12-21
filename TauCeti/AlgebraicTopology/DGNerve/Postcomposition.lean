/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.RightMappingSpace
public import TauCeti.AlgebraicTopology.DGNerve.Quasicategory
public import TauCeti.AlgebraicTopology.Quasicategory.Postcomposition
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator
import TauCeti.CategoryTheory.DG.Composition

/-!
# Strict postcomposition in the differential graded nerve

A closed degree-zero morphism out of the last object of a dg simplex acts on its last column
of coherences by composition. Appending a degenerate last vertex before this operation gives
composition triangles whose higher coherences involving the added edge are zero.

The resulting section of source restriction on the composition triangles identifies the strict
map on right mapping spaces with the geometric postcomposition map up to homotopy. Under
the normalized-chain comparison it acts on every simplex-chain value by DG composition.

Reference: J. Lurie, *Higher Algebra*, Construction 1.3.1.6 and Remark 1.3.1.12.
-/

public section

open CategoryTheory Finset Simplicial Opposite

namespace TauCeti.DGNerve.Simplex

-- An operator extended by a final vertex has exactly one preimage of the new final vertex.
private theorem joinVertex_map_eq_last_iff {m n : _root_.SimplexCategory} (f : m ⟶ n)
    (i : Fin (m.len + 2)) :
    (_root_.SimplexCategory.joinVertex.map f).toOrderHom i = Fin.last (n.len + 1) ↔
      i = Fin.last (m.len + 1) := by
  cases i using Fin.lastCases with
  | last =>
    rw [_root_.SimplexCategory.joinVertex_map_last]
    exact iff_of_true rfl rfl
  | cast i =>
    rw [_root_.SimplexCategory.joinVertex_map_castSucc]
    exact iff_of_false (Fin.castSucc_ne_last _) (Fin.castSucc_ne_last _)

universe v u

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C] {n : ℕ}

variable (x : Simplex R C n) {Z : C}

/-- The objects of a simplex after replacing its last vertex by `Z`. -/
private def replaceLastObj (Z : C) (i : Fin (n + 1)) : C :=
  if i = Fin.last n then Z else x.obj i

private theorem replaceLastObj_last : x.replaceLastObj Z (Fin.last n) = Z := by
  simp [replaceLastObj]

private theorem replaceLastObj_of_ne {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    x.replaceLastObj Z i = x.obj i := by
  simp [replaceLastObj, hi]

/-- The degreewise map on morphisms between distinct ordered vertices, composing with the
given closed morphism when the target is the last vertex. -/
private noncomputable def replaceLastHom (g : dgCycles R (x.obj (Fin.last n)) Z)
    {i j : Fin (n + 1)} (hij : i < j) (d : ℤ) :
    DGHom R d (x.obj i) (x.obj j) →ₗ[R]
      DGHom R d (x.replaceLastObj Z i) (x.replaceLastObj Z j) :=
  let hi := (x.replaceLastObj_of_ne (Z := Z) (hij.trans_le (Fin.le_last j)).ne).symm
  if hj : j = Fin.last n then
    (dgCast hi (Eq.symm (by subst j; exact x.replaceLastObj_last (Z := Z))) rfl).comp
      (((dgHomComplexPostcomp (x.obj i) g).f d).hom.comp
        (dgCast rfl (congrArg x.obj hj) rfl))
  else dgCast hi (x.replaceLastObj_of_ne (Z := Z) hj).symm rfl

private theorem replaceLastHom_of_ne (g : dgCycles R (x.obj (Fin.last n)) Z)
    {i j : Fin (n + 1)} (hij : i < j) (hj : j ≠ Fin.last n) {d : ℤ}
    (f : DGHom R d (x.obj i) (x.obj j)) :
    x.replaceLastHom g hij d f ≍ f := by
  rw [replaceLastHom, dite_eq_right hj]
  exact dgCast_heq _ _ _ _

private theorem replaceLastHom_last (g : dgCycles R (x.obj (Fin.last n)) Z)
    {i : Fin (n + 1)} (hi : i < Fin.last n) {d : ℤ}
    (f : DGHom R d (x.obj i) (x.obj (Fin.last n))) :
    x.replaceLastHom g hi d f ≍ dgComp R f g.val (add_zero d) := by
  rw [replaceLastHom, dite_eq_left rfl]
  simp only [LinearMap.comp_apply, dgCast_rfl, dgHomComplexPostcomp_f_apply]
  exact dgCast_heq _ _ _ _

private theorem replaceLastHom_differential (g : dgCycles R (x.obj (Fin.last n)) Z)
    {i j : Fin (n + 1)} (hij : i < j) {d : ℤ} (f : DGHom R d (x.obj i) (x.obj j)) :
    dgDifferential R d (x.replaceLastHom g hij d f) =
      x.replaceLastHom g hij (d + 1) (dgDifferential R d f) := by
  by_cases hj : j = Fin.last n
  · subst j
    rw [replaceLastHom, dite_eq_left rfl, replaceLastHom, dite_eq_left rfl]
    simp only [LinearMap.comp_apply, dgCast_rfl, dgDifferential_dgCast,
      dgHomComplexPostcomp_f_apply]
    exact congrArg _ (dgDifferential_dgComp_of_dgDifferential_eq_zero_right R f
      ((mem_dgCycles R).1 g.property))
  · simp only [replaceLastHom, dite_eq_right hj, dgDifferential_dgCast]

private theorem replaceLastHom_comp (g : dgCycles R (x.obj (Fin.last n)) Z)
    {i j k : Fin (n + 1)} (hij : i < j) (hjk : j < k) {p q d : ℤ}
    (f : DGHom R p (x.obj i) (x.obj j)) (h : DGHom R q (x.obj j) (x.obj k)) (e : p + q = d) :
    x.replaceLastHom g (hij.trans hjk) d (dgComp R f h e) =
      dgComp R (x.replaceLastHom g hij p f) (x.replaceLastHom g hjk q h) e := by
  have hj : j ≠ Fin.last n := (hjk.trans_le (Fin.le_last k)).ne
  by_cases hk : k = Fin.last n
  · subst k
    rw [replaceLastHom, dite_eq_left rfl, replaceLastHom, dite_eq_right hj,
      replaceLastHom, dite_eq_left rfl]
    simp only [LinearMap.comp_apply, dgCast_rfl, dgComp_dgCast, dgHomComplexPostcomp_f_apply]
    exact congrArg _ (dgComp_assoc R f h g.val e (add_zero q) (by omega : p + q + 0 = d))
  · simp only [replaceLastHom, dite_eq_right hj, dite_eq_right hk, dgComp_dgCast]

private noncomputable def replaceLastCoh (g : dgCycles R (x.obj (Fin.last n)) Z) :
    Coherences R (x.replaceLastObj Z) :=
  fun i j S d hij hS hd ↦ if h : i < j then
    x.replaceLastHom g h d (x.coh i j S d hij hS hd)
  else
    have he : i = j := le_antisymm hij (le_of_not_gt h)
    have hS' : S = ∅ := by rwa [he, Ioo_self, subset_empty] at hS
    dgCast rfl (congrArg (x.replaceLastObj Z) he) (by simp [hS'] at hd; exact hd.symm)
      (dgId R (x.replaceLastObj Z i))

private theorem replaceLastCoh_boundary (g : dgCycles R (x.obj (Fin.last n)) Z)
    {i j : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ}
    (hij : i < j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    boundary R (x.replaceLastCoh g) i j S d hij.le hS hd =
      x.replaceLastHom g hij (d + 1) (boundary R x.coh i j S d hij.le hS hd) := by
  rw [boundary_def, boundary_def, map_sum]
  apply sum_congr rfl
  intro t _
  have hit := (mem_Ioo.1 (hS t.property)).1
  have htj := (mem_Ioo.1 (hS t.property)).2
  simp only [replaceLastCoh, dite_eq_left hij, dite_eq_left hit, dite_eq_left htj,
    Units.smul_def, map_zsmul, map_sub]
  rw [replaceLastHom_comp x g hit htj]

/-- Replace the last vertex of a dg simplex using a closed degree-zero morphism out of that
vertex. Every coherence with distinct endpoints and ending at the last vertex is postcomposed
with that morphism. The other coherences are preserved. -/
noncomputable def postcompLast (g : dgCycles R (x.obj (Fin.last n)) Z) : Simplex R C n where
  obj := x.replaceLastObj Z
  coh := x.replaceLastCoh g
  coh_self i := by simp [replaceLastCoh]
  dgDifferential_coh i j S d hij hS hd := by
    by_cases h : i < j
    · rw [replaceLastCoh, dite_eq_left h, replaceLastHom_differential, x.dgDifferential_coh,
        ← replaceLastCoh_boundary x g h hS hd]
    · have he : i = j := le_antisymm hij (le_of_not_gt h)
      subst j
      obtain rfl : S = ∅ := by rwa [Ioo_self, subset_empty] at hS
      obtain rfl : d = 0 := by simpa using hd
      rw [boundary_empty]
      simp only [replaceLastCoh, lt_self_iff_false, dite_false, dgCast_rfl]
      exact dgDifferential_dgId R _

/-- The last object of the transformed simplex is the target of the closed morphism. -/
@[simp]
theorem postcompLast_obj_last (g : dgCycles R (x.obj (Fin.last n)) Z) :
    (x.postcompLast g).obj (Fin.last n) = Z :=
  x.replaceLastObj_last

/-- All the earlier objects of the simplex are preserved. -/
theorem postcompLast_obj_of_ne (g : dgCycles R (x.obj (Fin.last n)) Z)
    {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    (x.postcompLast g).obj i = x.obj i :=
  x.replaceLastObj_of_ne hi

/-- Coherences ending at an earlier vertex are preserved. -/
theorem postcompLast_coh_of_ne (g : dgCycles R (x.obj (Fin.last n)) Z)
    {i j : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ}
    (hij : i ≤ j) (hj : j ≠ Fin.last n) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    (x.postcompLast g).coh i j S d hij hS hd ≍ x.coh i j S d hij hS hd := by
  rcases hij.eq_or_lt with rfl | h
  · obtain rfl : S = ∅ := by rwa [Ioo_self, subset_empty] at hS
    obtain rfl : d = 0 := by simpa using hd
    rw [coh_self, coh_self]
    exact congr_arg_heq (dgId R) (x.postcompLast_obj_of_ne g hj)
  · -- The defining coherence field is the replacement of the last column.
    change x.replaceLastCoh g i j S d hij hS hd ≍ _
    rw [replaceLastCoh, dite_eq_left h]
    exact x.replaceLastHom_of_ne g h hj _

/-- Coherences from an earlier vertex to the last vertex are postcomposed with the closed
morphism. -/
theorem postcompLast_coh_last (g : dgCycles R (x.obj (Fin.last n)) Z)
    {i : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ}
    (hi : i < Fin.last n) (hS : S ⊆ Ioo i (Fin.last n)) (hd : d + #S = 0) :
    (x.postcompLast g).coh i (Fin.last n) S d hi.le hS hd ≍
      dgComp R (x.coh i (Fin.last n) S d hi.le hS hd) g.val (add_zero d) := by
  -- Unfold the coherence field of the new simplex.
  change x.replaceLastCoh g i (Fin.last n) S d hi.le hS hd ≍ _
  rw [replaceLastCoh, dite_eq_left hi]
  exact x.replaceLastHom_last g hi _

/-- Restriction to a face avoiding the last vertex does not see the postcomposition. -/
theorem postcompLast_map_of_ne {m : ℕ} (g : dgCycles R (x.obj (Fin.last n)) Z)
    (α : Fin (m + 1) →o Fin (n + 1)) (hα : ∀ i, α i ≠ Fin.last n) :
    (x.postcompLast g).map α = x.map α := by
  have hobj : ((x.postcompLast g).map α).obj = (x.map α).obj :=
    funext fun i ↦ x.postcompLast_obj_of_ne g (hα i)
  apply Simplex.ext hobj
  intro i j S d hij hS hd
  rw [map_coh, map_coh]
  by_cases h : #(S.image α) = #S ∧ S.image α ⊆ Ioo (α i) (α j)
  · rw [mapCoh_eq_coh _ _ h, mapCoh_eq_coh _ _ h]
    exact x.postcompLast_coh_of_ne g (α.monotone hij) (hα j) h.2 _
  · rw [mapCoh_eq_zero _ _ h, mapCoh_eq_zero _ _ h]
    exact (dgCast_eq_iff_heq (congrFun hobj i) (congrFun hobj j) rfl _ _).1 (map_zero _)

private theorem postcompLast_map_obj {m : ℕ} (g : dgCycles R (x.obj (Fin.last n)) Z)
    (α : Fin (m + 1) →o Fin (n + 1))
    (hα : ∀ i, α i = Fin.last n ↔ i = Fin.last m)
    (g' : dgCycles R ((x.map α).obj (Fin.last m)) Z) :
    ((x.postcompLast g).map α).obj = ((x.map α).postcompLast g').obj := by
  have hlast := (hα (Fin.last m)).2 rfl
  funext i
  by_cases hi : i = Fin.last m
  · subst i
    rw [map_obj, Function.comp_apply, hlast, postcompLast_obj_last, postcompLast_obj_last]
  · rw [map_obj, Function.comp_apply, postcompLast_obj_of_ne _ _ (mt (hα i).1 hi),
      postcompLast_obj_of_ne _ _ hi, map_obj, Function.comp_apply]

/-- Restriction along a monotone map that carries only its final vertex to the final vertex
commutes with postcomposition there. -/
theorem postcompLast_map {m : ℕ} (g : dgCycles R (x.obj (Fin.last n)) Z)
    (α : Fin (m + 1) →o Fin (n + 1))
    (hα : ∀ i, α i = Fin.last n ↔ i = Fin.last m)
    (g' : dgCycles R ((x.map α).obj (Fin.last m)) Z) (hg : g.val ≍ g'.val) :
    (x.postcompLast g).map α = (x.map α).postcompLast g' := by
  have hlast := (hα (Fin.last m)).2 rfl
  have hobj := x.postcompLast_map_obj g α hα g'
  refine Simplex.ext hobj ?_
  intro i j S d hij hS hd
  rcases hij.eq_or_lt with rfl | h
  · obtain rfl : S = ∅ := by rwa [Ioo_self, subset_empty] at hS
    obtain rfl : d = 0 := by simpa using hd
    rw [coh_self, coh_self]
    exact congr_arg_heq (dgId R) (congrFun hobj i)
  by_cases hj : j = Fin.last m
  · subst j
    have hi : α i < Fin.last n := lt_of_le_of_ne (Fin.le_last _) (mt (hα i).1 h.ne)
    have hright := (x.map α).postcompLast_coh_last g' h hS hd
    apply HEq.trans _ hright.symm
    rw [map_coh, map_coh]
    by_cases hc : #(S.image α) = #S ∧ S.image α ⊆ Ioo (α i) (α (Fin.last m))
    · rw [mapCoh_eq_coh _ _ hc, mapCoh_eq_coh _ _ hc]
      -- The last index is the last vertex of x, so use the last-column formula.
      have he := x.postcompLast_coh_last g hi (by simpa only [hlast] using hc.2)
        (by rwa [hc.1])
      have hcoh := (x.postcompLast g).coh_heq (i := α i) (j := α (Fin.last m))
        rfl hlast (S := S.image α) rfl
        (h₁ := α.monotone h.le) (h₂ := hc.2) (h₃ := by rwa [hc.1])
        (h₁' := hi.le) (h₂' := by simpa only [hlast] using hc.2)
        (h₃' := by rwa [hc.1])
      refine hcoh.trans (he.trans ?_)
      exact dgComp_heq rfl (congrArg x.obj hlast.symm) rfl
        (x.coh_heq rfl hlast.symm rfl) hg (add_zero d)
    · rw [mapCoh_eq_zero _ _ hc, mapCoh_eq_zero _ _ hc]
      -- Normalize the objects of the restricted simplices to evaluate the zero composite.
      change (0 : DGHom R d ((x.postcompLast g).obj (α i))
        ((x.postcompLast g).obj (α (Fin.last m)))) ≍
          dgComp R (0 : DGHom R d ((x.map α).obj i) ((x.map α).obj (Fin.last m))) g'.val
            (add_zero d)
      rw [zero_dgComp]
      exact (dgCast_eq_iff_heq (x.postcompLast_obj_of_ne g hi.ne)
        (by rw [hlast, postcompLast_obj_last]) rfl _ _).1 (map_zero _)
  · apply HEq.trans _ ((x.map α).postcompLast_coh_of_ne g' h.le hj hS hd).symm
    rw [map_coh, map_coh]
    by_cases hc : #(S.image α) = #S ∧ S.image α ⊆ Ioo (α i) (α j)
    · rw [mapCoh_eq_coh _ _ hc, mapCoh_eq_coh _ _ hc]
      exact x.postcompLast_coh_of_ne g (α.monotone h.le) (mt (hα j).1 hj) hc.2 _
    · rw [mapCoh_eq_zero _ _ hc, mapCoh_eq_zero _ _ hc]
      exact (dgCast_eq_iff_heq
        (x.postcompLast_obj_of_ne g (mt (hα i).1 (h.trans_le (Fin.le_last j)).ne))
        (x.postcompLast_obj_of_ne g (mt (hα j).1 hj)) rfl _ _).1 (map_zero _)

end TauCeti.DGNerve.Simplex

namespace TauCeti.dgNerve

open DGNerve _root_.SimplexCategory SSet

universe v u

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]
variable {X Y Z : C}

/-- Transport a closed morphism from the target object of a mapping-space simplex to its
last vertex. -/
private def cycleOfEq {Y' : C} (h : Y' = Y) (g : dgCycles R Y Z) : dgCycles R Y' Z :=
  h.symm ▸ g

private theorem cycleOfEq_val_heq {Y' : C} (h : Y' = Y) (g : dgCycles R Y Z) :
    (cycleOfEq h g).val ≍ g.val := by
  subst h
  rfl

private noncomputable def rightPostcompApp (g : dgCycles R Y Z) (n : ℕ)
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet) _⦋n⦌) :
    ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Z) : SSet) _⦋n⦌ := by
  let σ : Simplex R C (n + 1) := s.val
  have hs := (mem_rightMappingSpace_iff σ).1 s.property
  let g' := cycleOfEq hs.2.1 g
  let t : (dgNerve R C) _⦋n + 1⦌ := σ.postcompLast g'
  refine ⟨t, (SSet.mem_rightMappingSpace_iff _).2 ⟨?_, ?_⟩⟩
  · rw [dgNerve_δ]
    -- The simplex in the mapping space is the (n+1)-simplex σ of the dg nerve.
    change (σ.postcompLast g').map _ = _
    rw [Simplex.postcompLast_map_of_ne]
    · have h := (SSet.mem_rightMappingSpace_iff (X := dgNerve R C)
        (x := (dgNerveEquiv R C).symm X) (y := (dgNerveEquiv R C).symm Y) σ).1 s.property
      exact (dgNerve_δ R C (Fin.last (n + 1)) σ).symm.trans h.1
    · intro i
      -- The last coface is the inclusion of the earlier vertices.
      change (Fin.last (n + 1)).succAbove i ≠ Fin.last (n + 1)
      rw [Fin.succAbove_last]
      exact Fin.castSucc_ne_last i
  · rw [dgNerve_map_apply, dgNerveEquiv_symm_apply]
    apply Simplex.ext_zero
    exact σ.postcompLast_obj_last g'

/-- Strict postcomposition on the dg-nerve right mapping space, applying the closed morphism
to the last column of each simplex. -/
noncomputable def rightPostcomp (X : C) (g : dgCycles R Y Z) :
    ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet) ⟶
    ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Z) : SSet) where
  app m := ↾rightPostcompApp g m.unop.len
  naturality m m' f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    -- The simplicial operators of the mapping space fix its last vertex.
    let α := (joinVertex.map f.unop).toOrderHom
    exact (s.val.postcompLast_map _ α (Simplex.joinVertex_map_eq_last_iff f.unop) _
      ((cycleOfEq_val_heq _ g).trans (cycleOfEq_val_heq _ g).symm)).symm

/-- In the normalized-simplex-chain model, strict postcomposition acts on every face value
by composition with the given closed morphism. -/
theorem rightMappingSpaceEquiv_rightPostcomp_val (g : dgCycles R Y Z) {n : ℕ}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet) _⦋n⦌) (J : Finset (Fin (n + 1))) (d : ℤ) :
    (rightMappingSpaceEquiv X Z n ((rightPostcomp X g).app _ s)).val J d =
      dgComp R ((rightMappingSpaceEquiv X Y n s).val J d) g.val (add_zero d) := by
  by_cases hd : d + #J = 1
  · rcases J.eq_empty_or_nonempty with rfl | hJ
    · simp
    let i := J.min' hJ
    let S := J.erase i
    have hS : S ⊆ Ioi i := fun j hj ↦ mem_Ioi.2
      (lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase hj)) (ne_of_mem_erase hj).symm)
    have hJi : J = insert i S := (insert_erase (min'_mem J hJ)).symm
    have hdi : d + #S = 0 := by
      rw [hJi, card_insert_of_notMem (notMem_erase _ _)] at hd
      change d + ((#S + 1 : ℕ) : ℤ) = 1 at hd
      omega
    rw [hJi]
    let t := (rightPostcomp X g).app (op ⦋n⦌) s
    let σ : Simplex R C (n + 1) := s.val
    let τ : Simplex R C (n + 1) := t.val
    have hs := (mem_rightMappingSpace_iff σ).1 s.property
    have hc := σ.postcompLast_coh_last (cycleOfEq hs.2.1 g) (Fin.castSucc_lt_last i)
      (d := d) (S := S.map Fin.castSuccEmb)
      (by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := mem_map.1 hj
        exact mem_Ioo.2
          ⟨Fin.castSucc_lt_castSucc_iff.2 (mem_Ioi.1 (hS hk)), Fin.castSucc_lt_last k⟩)
      (by rwa [card_map])
    have hfs := rightMappingSpaceEquiv_apply_val_insert_heq σ s.property hS hdi
    have hft := rightMappingSpaceEquiv_apply_val_insert_heq τ t.property hS hdi
    have hs' : (⟨σ, s.property⟩ : ((dgNerve R C).rightMappingSpace
        ((dgNerveEquiv R C).symm X) ((dgNerveEquiv R C).symm Y) : SSet) _⦋n⦌) = s :=
      Subtype.ext rfl
    have ht' : (⟨τ, t.property⟩ : ((dgNerve R C).rightMappingSpace
        ((dgNerveEquiv R C).symm X) ((dgNerveEquiv R C).symm Z) : SSet) _⦋n⦌) = t :=
      Subtype.ext rfl
    rw [hs'] at hfs
    rw [ht'] at hft
    have he := eq_of_heq (hft.trans (hc.trans (dgComp_heq (hs.1 i) hs.2.1 rfl
      hfs.symm (cycleOfEq_val_heq hs.2.1 g) (add_zero d))))
    rw [units_smul_dgComp] at he
    have he' := congrArg ((((#S).choose 2 : ℕ) : ℤ).negOnePow • ·) he
    simpa only [smul_smul, Int.units_mul_self, one_smul] using he'
  · rw [CochainComplex.SimplexChainMap.val_eq_zero_of_ne _ _ _ hd,
      CochainComplex.SimplexChainMap.val_eq_zero_of_ne _ _ _ hd, zero_dgComp]

end TauCeti.dgNerve

namespace TauCeti.DGNerve.Simplex

open _root_.SimplexCategory

universe v u

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C] {n : ℕ}
variable (x : Simplex R C n) {Z : C}

private theorem last_obj_map_σ :
    (x.map (σ (Fin.last n)).toOrderHom).obj (Fin.last (n + 1)) = x.obj (Fin.last n) := by
  rw [map_obj, Function.comp_apply]
  exact congrArg x.obj Fin.predAbove_right_last

/-- Append a new final vertex along a closed morphism. The simplex is the last degeneracy
followed by strict postcomposition at the new vertex. -/
noncomputable def append (g : dgCycles R (x.obj (Fin.last n)) Z) : Simplex R C (n + 1) :=
  (x.map (σ (Fin.last n)).toOrderHom).postcompLast
    (dgNerve.cycleOfEq x.last_obj_map_σ g)

/-- The face opposite the appended vertex is the given simplex. -/
@[simp]
theorem append_map_δ_last (g : dgCycles R (x.obj (Fin.last n)) Z) :
    (x.append g).map (δ (Fin.last (n + 1))).toOrderHom = x := by
  rw [append, postcompLast_map_of_ne]
  · rw [map_map, ← SimplexCategory.comp_toOrderHom, SimplexCategory.δ_comp_σ_succ'
      (Fin.succ_last _).symm]
    exact x.map_id
  · intro i
    -- The last coface includes only the earlier vertices.
    change (Fin.last (n + 1)).succAbove i ≠ Fin.last (n + 1)
    rw [Fin.succAbove_last]
    exact Fin.castSucc_ne_last i

/-- Equality of simplices and of their closed morphisms implies equality of last-column
postcompositions. -/
private theorem postcompLast_congr {y : Simplex R C n} (h : x = y)
    {g : dgCycles R (x.obj (Fin.last n)) Z} {g' : dgCycles R (y.obj (Fin.last n)) Z}
    (hg : g.val ≍ g'.val) : x.postcompLast g = y.postcompLast g' := by
  subst y
  rw [Subtype.ext (eq_of_heq hg)]

/-- The face opposite the old last vertex is strict postcomposition of the given simplex. -/
@[simp]
theorem append_map_δ_castSucc_last (g : dgCycles R (x.obj (Fin.last n)) Z) :
    (x.append g).map (δ (Fin.last n).castSucc).toOrderHom = x.postcompLast g := by
  rw [append]
  let α := (δ (Fin.last n).castSucc).toOrderHom
  have hα (i : Fin (n + 1)) : α i = Fin.last (n + 1) ↔ i = Fin.last n := by
    cases i using Fin.lastCases with
    | last => simp [α, SimplexCategory.δ, Fin.succAbove_ne_last_last]
    | cast i =>
      dsimp only [α]
      rw [show (δ (Fin.last n).castSucc).toOrderHom i.castSucc =
        i.castSucc.castSucc from Fin.succAbove_of_castSucc_lt _ _ (by simp)]
      simp
  let y := x.map (σ (Fin.last n)).toOrderHom
  have h : y.map α = x := by
    dsimp only [y, α]
    rw [map_map, ← SimplexCategory.comp_toOrderHom, SimplexCategory.δ_comp_σ_self]
    exact x.map_id
  have hh : (y.map α).obj (Fin.last n) = x.obj (Fin.last n) :=
    congrArg (fun s : Simplex R C n ↦ s.obj (Fin.last n)) h
  exact (y.postcompLast_map (dgNerve.cycleOfEq x.last_obj_map_σ g) α hα (dgNerve.cycleOfEq hh g)
    ((dgNerve.cycleOfEq_val_heq _ g).trans (dgNerve.cycleOfEq_val_heq _ g).symm)).trans
      (postcompLast_congr _ h (dgNerve.cycleOfEq_val_heq _ g))

-- The codegeneracy collapsing the final vertex commutes with maps that fix that vertex.
private theorem σ_last_naturality {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (hf : f.toOrderHom (Fin.last m) = Fin.last n) :
    joinVertex.map f ≫ σ (Fin.last n) = σ (Fin.last m) ≫ f := by
  let α : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ := joinVertex.map f
  change α ≫ σ (Fin.last n) = σ (Fin.last m) ≫ f
  apply hom_ext_castSucc_last
  · intro i
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    rw [show α.toOrderHom i.castSucc = (f.toOrderHom i).castSucc
      from joinVertex_map_castSucc f i]
    -- Both codegeneracies restrict to the identity on all earlier vertices.
    change (Fin.last n).predAbove ((f.toOrderHom i).castSucc) =
      f.toOrderHom ((Fin.last m).predAbove i.castSucc)
    simp only [Fin.predAbove_last_castSucc]
  · simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    rw [show α.toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) from joinVertex_map_last f]
    change (Fin.last n).predAbove (Fin.last (n + 1)) =
      f.toOrderHom ((Fin.last m).predAbove (Fin.last (m + 1)))
    simp only [Fin.predAbove_right_last, hf]

/-- Appending a closed morphism commutes with pulling back along an operator that preserves the
last vertex of the original simplex. The operator is extended by the identity on the new
vertex. -/
theorem append_map {m : ℕ} (g : dgCycles R (x.obj (Fin.last n)) Z)
    (f : ⦋m⦌ ⟶ ⦋n⦌) (hf : f.toOrderHom (Fin.last m) = Fin.last n)
    (g' : dgCycles R ((x.map f.toOrderHom).obj (Fin.last m)) Z) (hg : g.val ≍ g'.val) :
    (x.append g).map (joinVertex.map f).toOrderHom = (x.map f.toOrderHom).append g' := by
  let y : Simplex R C (n + 1) := x.map (σ (Fin.last n)).toOrderHom
  let α : Fin (m + 2) →o Fin (n + 2) := (joinVertex.map f).toOrderHom
  have h : y.map α = (x.map f.toOrderHom).map (σ (Fin.last m)).toOrderHom := by
    have hcomp := congrArg (fun k : ⦋m + 1⦌ ⟶ ⦋n⦌ ↦
      (k.toOrderHom : Fin (m + 2) →o Fin (n + 1))) (σ_last_naturality f hf)
    exact (x.map_map _ α).trans ((congrArg (fun k : Fin (m + 2) →o Fin (n + 1) ↦
      x.map k) hcomp).trans (x.map_map _ _).symm)
  have hh : (y.map α).obj (Fin.last (m + 1)) = (x.map f.toOrderHom).obj (Fin.last m) :=
    (congrArg (fun z : Simplex R C (m + 1) ↦ z.obj (Fin.last (m + 1))) h).trans
      (last_obj_map_σ _)
  rw [append, append]
  exact (y.postcompLast_map (dgNerve.cycleOfEq x.last_obj_map_σ g) α
    (joinVertex_map_eq_last_iff f) (dgNerve.cycleOfEq hh g')
    ((dgNerve.cycleOfEq_val_heq _ g).trans (hg.trans (dgNerve.cycleOfEq_val_heq _ g').symm))).trans
    (postcompLast_congr _ h ((dgNerve.cycleOfEq_val_heq _ g').trans
      (dgNerve.cycleOfEq_val_heq _ g').symm))

-- Repeating the last vertex contributes an identity coherence on the final edge.
private theorem lastDegeneracy_coh (x : Simplex R C n) :
    (x.map (σ (Fin.last n)).toOrderHom).coh (Fin.last n).castSucc (Fin.last (n + 1)) ∅ 0
      (Fin.le_last _) (empty_subset _) (by simp) ≍ dgId R (x.obj (Fin.last n)) := by
  rw [map_coh, mapCoh_eq_coh _ _ (by simp)]
  exact (x.coh_heq (d := 0) Fin.predAbove_last_castSucc Fin.predAbove_right_last
    (image_empty (⇑(σ (Fin.last n)).toOrderHom))).trans (heq_of_eq (x.coh_self _))

/-- The final edge of an appended simplex is the given closed morphism. -/
@[simp]
theorem append_map_lastEdge (g : dgCycles R (x.obj (Fin.last n)) Z) :
    (x.append g).map (mkOfSucc (Fin.last n)).toOrderHom = edge g := by
  let α := (mkOfSucc (Fin.last n)).toOrderHom
  have ha : α 0 = (Fin.last n).castSucc := mkOfSucc_homToOrderHom_zero _
  have hb : α 1 = Fin.last (n + 1) :=
    (mkOfSucc_homToOrderHom_one _).trans (Fin.succ_last _)
  let y := x.map (σ (Fin.last n)).toOrderHom
  let g' := dgNerve.cycleOfEq x.last_obj_map_σ g
  have hobj : ((x.append g).map α).obj = (edge g).obj := by
    funext i
    fin_cases i
    · -- The first object of the restricted edge is the old last vertex.
      change (x.append g).obj (α 0) = (edge g).obj 0
      rw [ha, append, postcompLast_obj_of_ne _ _
        (Fin.castSucc_ne_last _), map_obj, Function.comp_apply, edge_obj]
      exact congrArg x.obj Fin.predAbove_last_castSucc
    · -- The second object of the restricted edge is the appended vertex.
      change (x.append g).obj (α 1) = (edge g).obj 1
      rw [hb, append, postcompLast_obj_last, edge_obj]
      rfl
  refine Simplex.ext hobj ?_
  intro i j S d hij hS hd
  obtain rfl : S = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro k hk
    have h := mem_Ioo.1 (hS hk)
    have h' : (j : ℕ) < 2 := j.isLt
    omega
  obtain rfl : d = 0 := by simpa using hd
  rcases hij.eq_or_lt with rfl | h
  · rw [coh_self, coh_self]
    exact congr_arg_heq (dgId R) (congrFun hobj i)
  have h' : (j : ℕ) < 2 := j.isLt
  have hlt : (i : ℕ) < j := h
  have hi : i = 0 := Fin.ext (by change (i : ℕ) = 0; omega)
  have hj : j = 1 := Fin.ext (by change (j : ℕ) = 1; omega)
  subst i j
  rw [map_coh, mapCoh_eq_coh _ _ (by simp), edge_coh_zero_one]
  have hcoh := (x.append g).coh_heq (d := 0) ha hb (image_empty (⇑α))
    (h₁ := α.monotone hij) (h₂ := by simp) (h₃ := by simp)
    (h₁' := Fin.le_last _) (h₂' := empty_subset _) (h₃' := by simp)
  refine hcoh.trans ?_
  have hp := y.postcompLast_coh_last g' (Fin.castSucc_lt_last (Fin.last n))
    (empty_subset _) (by simp : (0 : ℤ) + #(∅ : Finset (Fin (n + 2))) = 0)
  apply hp.trans
  have hy₀ : y.obj (Fin.last n).castSucc = x.obj (Fin.last n) :=
    congrArg x.obj Fin.predAbove_last_castSucc
  have hy₁ : y.obj (Fin.last (n + 1)) = x.obj (Fin.last n) := x.last_obj_map_σ
  have hc := lastDegeneracy_coh x
  exact (dgComp_heq hy₀ hy₁ rfl hc (dgNerve.cycleOfEq_val_heq _ g) (add_zero 0)).trans
    (heq_of_eq (dgId_dgComp R _))

end TauCeti.DGNerve.Simplex

namespace TauCeti.dgNerve

open DGNerve SSet _root_.SimplexCategory

universe v u w

/-- Read a join with an edge as two successive joins with a final vertex. -/
private noncomputable def joinEdgeHom (m : SimplexCategory) :
    join (stdSimplex.obj m) (Δ[1] : SSet.{w}) ⟶
      stdSimplex.obj (joinVertex.obj (joinVertex.obj m)) :=
  join.map (𝟙 _) (join.coneIso 0).inv ≫
    (join.associator (stdSimplex.obj m) Δ[0] Δ[0]).inv ≫
      join.map (join.joinVertexIso m).hom (𝟙 _) ≫ (join.joinVertexIso (joinVertex.obj m)).hom

@[reassoc]
private theorem joinEdgeHom_naturality {m n : SimplexCategory} (f : m ⟶ n) :
    join.map (stdSimplex.map f) (𝟙 (Δ[1] : SSet.{w})) ≫ joinEdgeHom n =
      joinEdgeHom m ≫ stdSimplex.map (joinVertex.map (joinVertex.map f)) := by
  simp only [joinEdgeHom, Category.assoc]
  rw [join.map_id_comp_id_map_assoc, ← (join.map_id (K := (Δ[0] : SSet.{w})) (L := Δ[0])),
    join.map_associator_inv_assoc, ← join.map_comp_assoc, Category.id_comp,
    join.map_comp_joinVertexIso_hom]
  have h : join.map ((join.joinVertexIso.{w} m).hom ≫ stdSimplex.map (joinVertex.map f))
      (𝟙 (Δ[0] : SSet.{w})) = join.map (join.joinVertexIso m).hom (𝟙 _) ≫
        join.map (stdSimplex.map (joinVertex.map f)) (𝟙 _) := by
    rw [← join.map_comp, Category.id_comp]
  rw [h, Category.assoc, join.map_comp_joinVertexIso_hom]

@[reassoc]
private theorem joinEdgeHom_inr (m : SimplexCategory) :
    join.inr (stdSimplex.obj m) (Δ[1] : SSet.{w}) ≫ joinEdgeHom m =
      stdSimplex.map (joinVertex.map (joinVertexInr m)) := by
  rw [joinEdgeHom, join.inr_map_assoc, join.inr_associator_inv_assoc,
    ← join.map_comp_assoc, Category.id_comp, join.inr_comp_joinVertexIso_hom,
    join.map_comp_joinVertexIso_hom, join.joinVertexIso_zero]
  exact Iso.inv_hom_id_assoc (join.coneIso 0) (stdSimplex.map (joinVertex.map (joinVertexInr m)))

@[reassoc]
private theorem joinEdgeHom_src (m : SimplexCategory) :
    join.map (𝟙 (stdSimplex.obj m)) (stdSimplex.δ 1) ≫ joinEdgeHom.{w} m =
      (join.joinVertexIso m).hom ≫ stdSimplex.map (joinVertexInl (joinVertex.obj m)) := by
  have h : stdSimplex.δ 1 ≫ (join.coneIso.{w} 0).inv = join.inl _ _ := by
    rw [Iso.comp_inv_eq, join.inl_comp_coneIso_hom]
    decide
  rw [joinEdgeHom, ← join.map_comp_assoc, Category.id_comp, h,
    ← join.inl_associator_hom, Category.assoc, Iso.hom_inv_id_assoc,
    join.inl_map_assoc, join.inl_comp_joinVertexIso_hom]

@[reassoc]
private theorem joinEdgeHom_tgt (m : SimplexCategory) :
    join.map (𝟙 (stdSimplex.obj m)) (stdSimplex.δ 0) ≫ joinEdgeHom.{w} m =
      (join.joinVertexIso m).hom ≫ stdSimplex.map (joinVertex.map (joinVertexInl m)) := by
  have h : stdSimplex.δ 0 ≫ (join.coneIso.{w} 0).inv = join.inr _ _ := by
    rw [Iso.comp_inv_eq, join.inr_comp_coneIso_hom]
  rw [joinEdgeHom, ← join.map_comp_assoc, Category.id_comp, h,
    ← join.map_inl_id_associator_hom, Category.assoc, Iso.hom_inv_id_assoc,
    ← join.map_comp_assoc, Category.id_comp, join.inl_comp_joinVertexIso_hom,
    join.map_comp_joinVertexIso_hom]

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]
variable {X Y Z : C}

private noncomputable def appendedSimplex (g : dgCycles R Y Z) {m : SimplexCategory}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj (op m)) :
    (dgNerve R C).obj (op (joinVertex.obj (joinVertex.obj m))) :=
  let σ : Simplex R C (m.len + 1) := s.val
  σ.append (cycleOfEq ((mem_rightMappingSpace_iff σ).1 s.property).2.1 g)

private theorem appendedSimplex_src (g : dgCycles R Y Z) {m : SimplexCategory}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj (op m)) :
    (dgNerve R C).map (joinVertexInl (joinVertex.obj m)).op (appendedSimplex g s) = s.val := by
  let σ : Simplex R C (m.len + 1) := s.val
  rw [dgNerve_map_apply, joinVertexInl_mk]
  exact σ.append_map_δ_last _

private theorem appendedSimplex_tgt (g : dgCycles R Y Z) {m : SimplexCategory}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj (op m)) :
    (dgNerve R C).map (joinVertex.map (joinVertexInl m)).op (appendedSimplex g s) =
      ((rightPostcomp X g).app _ s).val := by
  let σ : Simplex R C (m.len + 1) := s.val
  rw [dgNerve_map_apply]
  let α : ⦋m.len + 1⦌ ⟶ ⦋m.len + 2⦌ := joinVertex.map (joinVertexInl m)
  -- Read the shifted coface in its ordinal coordinates.
  change (appendedSimplex g s : Simplex R C (m.len + 2)).map α.toOrderHom = _
  have hα : α = δ (Fin.last (m.len + 1)).castSucc :=
    (congrArg joinVertex.map (joinVertexInl_mk m.len)).trans
      (joinVertex_map_δ (Fin.last (m.len + 1)))
  rw [hα]
  exact σ.append_map_δ_castSucc_last _

private theorem edge_cycleOfEq {Y' : C} (h : Y' = Y) (g : dgCycles R Y Z) :
    Simplex.edge (cycleOfEq h g) = Simplex.edge g := by
  subst h
  rfl

private theorem appendedSimplex_lastEdge (g : dgCycles R Y Z) {m : SimplexCategory}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj (op m)) :
    (dgNerve R C).map (joinVertex.map (joinVertexInr m)).op (appendedSimplex g s) =
      (edgeMk R C g).edge := by
  rw [dgNerve_map_apply, edgeMk_edge]
  let σ : Simplex R C (m.len + 1) := s.val
  let α : ⦋1⦌ ⟶ ⦋m.len + 2⦌ := joinVertex.map (joinVertexInr m)
  have ha : α = mkOfSucc (Fin.last (m.len + 1)) := by
    ext i : 3
    fin_cases i
    · have h : (joinVertexInr m).toOrderHom 0 = Fin.last (m.len + 1) := by
        rw [show joinVertexInr m = const ⦋0⦌ ⦋m.len + 1⦌ (Fin.last _) from
          joinVertexInr_mk m.len]
        rfl
      exact (joinVertex_map_castSucc (joinVertexInr m) 0).trans
        ((congrArg Fin.castSucc h).trans (mkOfSucc_homToOrderHom_zero _).symm)
    · exact (joinVertex_map_last (joinVertexInr m)).trans
        ((mkOfSucc_homToOrderHom_one _).trans (Fin.succ_last _)).symm
  -- The last two vertices form the edge of the appended simplex.
  change (appendedSimplex g s : Simplex R C (m.len + 2)).map α.toOrderHom = _
  rw [ha]
  exact (σ.append_map_lastEdge _).trans (edge_cycleOfEq _ g)

private theorem appendedSimplex_naturality (g : dgCycles R Y Z) {m m' : SimplexCategoryᵒᵖ}
    (f : m ⟶ m') (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj m) :
    (dgNerve R C).map (joinVertex.map (joinVertex.map f.unop)).op (appendedSimplex g s) =
      appendedSimplex g (((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
        ((dgNerveEquiv R C).symm Y) : SSet).map f s) := by
  rw [dgNerve_map_apply]
  let σ : Simplex R C (m.unop.len + 1) := s.val
  exact σ.append_map _ (joinVertex.map f.unop) (joinVertex_map_last f.unop) _
    ((cycleOfEq_val_heq _ g).trans (cycleOfEq_val_heq _ g).symm)

/-- The coherent triangle with final edge given by the closed morphism, obtained by appending
the final vertex of the dg-nerve simplex. -/
private noncomputable def triangleCone (g : dgCycles R Y Z) {m : SimplexCategory}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj (op m)) :
    join (stdSimplex.obj m) Δ[1] ⟶ dgNerve R C :=
  joinEdgeHom m ≫ yonedaEquiv.symm (appendedSimplex g s)

@[reassoc]
private theorem triangleCone_inr (g : dgCycles R Y Z) {m : SimplexCategory}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj (op m)) :
    join.inr (stdSimplex.obj m) Δ[1] ≫ triangleCone g s = yonedaEquiv.symm (edgeMk R C g).edge := by
  rw [triangleCone, joinEdgeHom_inr_assoc]
  exact (yonedaEquiv_symm_naturality_left (joinVertex.map (joinVertexInr m))
    (appendedSimplex g s)).trans (congrArg yonedaEquiv.symm (appendedSimplex_lastEdge g s))

@[reassoc]
private theorem triangleCone_src (g : dgCycles R Y Z) {m : SimplexCategory}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj (op m)) :
    join.map (𝟙 (stdSimplex.obj m)) (stdSimplex.δ 1) ≫ triangleCone g s =
      (join.joinVertexIso m).hom ≫ yonedaEquiv.symm s.val := by
  rw [triangleCone, joinEdgeHom_src_assoc, yonedaEquiv_symm_naturality_left,
    appendedSimplex_src]

@[reassoc]
private theorem triangleCone_tgt (g : dgCycles R Y Z) {m : SimplexCategory}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj (op m)) :
    join.map (𝟙 (stdSimplex.obj m)) (stdSimplex.δ 0) ≫ triangleCone g s =
      (join.joinVertexIso m).hom ≫ yonedaEquiv.symm ((rightPostcomp X g).app _ s).val := by
  rw [triangleCone, joinEdgeHom_tgt_assoc, yonedaEquiv_symm_naturality_left,
    appendedSimplex_tgt]

private theorem triangleCone_naturality (g : dgCycles R Y Z) {m m' : SimplexCategoryᵒᵖ}
    (f : m ⟶ m') (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj m) :
    join.map (stdSimplex.map f.unop) (𝟙 Δ[1]) ≫ triangleCone g s =
      triangleCone g (((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
        ((dgNerveEquiv R C).symm Y) : SSet).map f s) := by
  rw [triangleCone, triangleCone, joinEdgeHom_naturality_assoc,
    yonedaEquiv_symm_naturality_left, appendedSimplex_naturality]

open SSet.rightMappingSpace

private noncomputable def postcompSectionApp (g : dgCycles R Y Z) {m : SimplexCategory}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj (op m)) :
    (postcompSpace ((dgNerveEquiv R C).symm X) (edgeMk R C g) : SSet).obj (op m) := by
  refine ⟨slice.objEquiv.symm ⟨triangleCone g s, triangleCone_inr g s⟩, ?_⟩
  rw [mem_postcompSpace_iff, slice.π_app, Equiv.apply_symm_apply]
  have h : join.inl (stdSimplex.obj m) Δ[1] ≫ triangleCone g s =
      join.inl (stdSimplex.obj m) Δ[0] ≫
        join.map (𝟙 _) (stdSimplex.δ 1) ≫ triangleCone g s := by simp
  rw [h, triangleCone_src, join.inl_comp_joinVertexIso_hom_assoc,
    yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
  exact (SSet.mem_rightMappingSpace_obj_iff (X := dgNerve R C)
    (x := (dgNerveEquiv R C).symm X) (y := (dgNerveEquiv R C).symm Y) s.val).1 s.property |>.1

private theorem objEquiv_postcompSectionApp (g : dgCycles R Y Z) {m : SimplexCategory}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj (op m)) :
    (slice.objEquiv (postcompSectionApp g s).val).val = triangleCone g s :=
  congrArg Subtype.val (slice.objEquiv.apply_symm_apply _)

/-- The canonical composition triangles with a closed degree-zero morphism in the dg nerve.
Their first and long edges are the original simplex and its strict postcomposition. -/
noncomputable def rightPostcompSection (X : C) (g : dgCycles R Y Z) :
    ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet) ⟶
      (postcompSpace ((dgNerveEquiv R C).symm X) (edgeMk R C g) : SSet) where
  app _ := ↾postcompSectionApp g
  naturality m m' f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    apply slice.objEquiv.injective
    apply Subtype.ext
    -- Under the slice equivalence the simplex is the cone map on a join with the final edge.
    change (slice.objEquiv (postcompSectionApp g
      (((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
        ((dgNerveEquiv R C).symm Y) : SSet).map f s)).val).val =
        (slice.objEquiv ((slice (yonedaEquiv.symm (edgeMk R C g).edge)).map f
          (postcompSectionApp g s).val)).val
    rw [slice.objEquiv_map_coe, objEquiv_postcompSectionApp, objEquiv_postcompSectionApp,
      triangleCone_naturality]

/-- Restriction to the first edge recovers the original mapping-space simplex. -/
@[reassoc (attr := simp)]
theorem rightPostcompSection_src (X : C) (g : dgCycles R Y Z) :
    rightPostcompSection X g ≫ postcompSpace.src ((dgNerveEquiv R C).symm X) (edgeMk R C g) =
      𝟙 _ := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro s
  apply Subtype.ext
  -- The geometric source projection is restriction to the first edge of the triangle.
  change ((postcompSpace.src _ _).app m (postcompSectionApp g s)).val = s.val
  rw [postcompSpace.src_app_coe, objEquiv_postcompSectionApp, triangleCone_src,
    Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

/-- Restriction to the long edge gives strict postcomposition. -/
@[reassoc (attr := simp)]
theorem rightPostcompSection_tgt (X : C) (g : dgCycles R Y Z) :
    rightPostcompSection X g ≫ postcompSpace.tgt ((dgNerveEquiv R C).symm X) (edgeMk R C g) =
      rightPostcomp X g := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro s
  apply Subtype.ext
  -- The geometric target projection is restriction to the long edge of the triangle.
  change ((postcompSpace.tgt _ _).app m (postcompSectionApp g s)).val =
    ((rightPostcomp X g).app m s).val
  rw [postcompSpace.tgt_app_coe, objEquiv_postcompSectionApp, triangleCone_tgt,
    Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

/-- Strict dg postcomposition is homotopic to the geometric postcomposition on the native
right mapping spaces. -/
theorem nonempty_homotopy_rightPostcomp (X : C) (g : dgCycles R Y Z) :
    Nonempty (SSet.Homotopy (rightPostcomp X g)
      (postcomp ((dgNerveEquiv R C).symm X) (edgeMk R C g))) := by
  rw [← rightPostcompSection_tgt]
  exact exists_homotopy_postcomp _ _ (rightPostcompSection_src X g)

end TauCeti.dgNerve
