/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.RightMappingSpace.Basic
public import TauCeti.AlgebraicTopology.DGNerve.Quasicategory
public import TauCeti.AlgebraicTopology.Quasicategory.Postcomposition
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator
import TauCeti.CategoryTheory.DG.Composition
import TauCeti.Data.Finset.Basic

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

universe v u

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C] {n : ℕ}

variable (x : Simplex R C n) {Z : C}

/-- The degreewise map on morphisms between distinct ordered vertices, composing with the
given closed morphism when the target is the last vertex. -/
private noncomputable def replaceLastHom (g : dgCycles R (x.obj (Fin.last n)) Z)
    {i j : Fin (n + 1)} (hij : i < j) (d : ℤ) :
    DGHom R d (x.obj i) (x.obj j) →ₗ[R]
      DGHom R d (Function.update x.obj (Fin.last n) Z i) (Function.update x.obj (Fin.last n) Z j) :=
  let hi := (Function.update_of_ne (hij.trans_le (Fin.le_last j)).ne Z x.obj).symm
  if hj : j = Fin.last n then
    (dgCast hi (Eq.symm (by subst j; exact Function.update_self (Fin.last n) Z x.obj)) rfl).comp
      (((dgHomComplexPostcomp (x.obj i) g).f d).hom.comp
        (dgCast rfl (congrArg x.obj hj) rfl))
  else dgCast hi (Function.update_of_ne hj Z x.obj).symm rfl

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
    Coherences R (Function.update x.obj (Fin.last n) Z) :=
  fun i j S d hij hS hd ↦ if h : i < j then
    x.replaceLastHom g h d (x.coh i j S d hij hS hd)
  else
    have he : i = j := le_antisymm hij (le_of_not_gt h)
    have hS' : S = ∅ := by rwa [he, Ioo_self, subset_empty] at hS
    dgCast rfl (congrArg (Function.update x.obj (Fin.last n) Z) he)
      (by simp [hS'] at hd; exact hd.symm)
      (dgId R (Function.update x.obj (Fin.last n) Z i))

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
with that morphism. Coherences ending at earlier vertices are preserved, and the final
self-coherence is the identity of `Z`. -/
noncomputable def postcompLast (g : dgCycles R (x.obj (Fin.last n)) Z) : Simplex R C n where
  obj := Function.update x.obj (Fin.last n) Z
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

/-- The objects of the transformed simplex are those of the original one, with the last object
replaced by the target of the closed morphism. -/
theorem postcompLast_obj (g : dgCycles R (x.obj (Fin.last n)) Z) :
    (x.postcompLast g).obj = Function.update x.obj (Fin.last n) Z :=
  (rfl)

/-- The last object of the transformed simplex is the target of the closed morphism. -/
@[simp]
theorem postcompLast_obj_last (g : dgCycles R (x.obj (Fin.last n)) Z) :
    (x.postcompLast g).obj (Fin.last n) = Z := by
  rw [postcompLast_obj, Function.update_self]

/-- All the earlier objects of the simplex are preserved. -/
theorem postcompLast_obj_of_ne (g : dgCycles R (x.obj (Fin.last n)) Z)
    {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    (x.postcompLast g).obj i = x.obj i := by
  rw [postcompLast_obj, Function.update_of_ne hi]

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

-- A restricted coherence ending at an earlier vertex is not affected by the postcomposition.
private theorem postcompLast_map_coh_of_ne {m : ℕ} (g : dgCycles R (x.obj (Fin.last n)) Z)
    (α : Fin (m + 1) →o Fin (n + 1)) {i j : Fin (m + 1)} {S : Finset (Fin (m + 1))} {d : ℤ}
    (hij : i ≤ j) (hj : α j ≠ Fin.last n) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    ((x.postcompLast g).map α).coh i j S d hij hS hd ≍ (x.map α).coh i j S d hij hS hd := by
  rw [map_coh, map_coh]
  by_cases h : #(S.image α) = #S ∧ S.image α ⊆ Ioo (α i) (α j)
  · rw [mapCoh_eq_coh _ _ h, mapCoh_eq_coh _ _ h]
    exact x.postcompLast_coh_of_ne g (α.monotone hij) hj h.2 _
  · rw [mapCoh_eq_zero _ _ h, mapCoh_eq_zero _ _ h]
    exact dgHom_zero_heq_zero (x.postcompLast_obj_of_ne g
      ((α.monotone hij).trans_lt (Fin.lt_last_iff_ne_last.2 hj)).ne)
      (x.postcompLast_obj_of_ne g hj)

/-- Restriction to a face avoiding the last vertex does not see the postcomposition. -/
theorem postcompLast_map_of_ne {m : ℕ} (g : dgCycles R (x.obj (Fin.last n)) Z)
    (α : Fin (m + 1) →o Fin (n + 1)) (hα : ∀ i, α i ≠ Fin.last n) :
    (x.postcompLast g).map α = x.map α :=
  Simplex.ext (funext fun i ↦ x.postcompLast_obj_of_ne g (hα i))
    fun _ j _ _ hij hS hd ↦ x.postcompLast_map_coh_of_ne g α hij (hα j) hS hd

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
      exact dgHom_zero_heq_zero (x.postcompLast_obj_of_ne g hi.ne)
        (by rw [hlast, postcompLast_obj_last])
  · exact (x.postcompLast_map_coh_of_ne g α h.le (mt (hα j).1 hj) hS hd).trans
      ((x.map α).postcompLast_coh_of_ne g' h.le hj hS hd).symm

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
      exact (congrFun (coe_δ (Fin.last (n + 1))) i).trans_ne (Fin.succAbove_ne _ i)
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
    exact (s.val.postcompLast_map _ α (joinVertex_map_eq_last_iff f.unop) _
      ((cycleOfEq_val_heq _ g).trans (cycleOfEq_val_heq _ g).symm)).symm

/-- The underlying simplex of strict right postcomposition is obtained by replacing its last
column of coherences. -/
theorem rightPostcomp_app_val (X : C) (g : dgCycles R Y Z) {n : ℕ}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet) _⦋n⦌) :
    ((rightPostcomp X g).app _ s).val = (s.val : Simplex R C (n + 1)).postcompLast
      (((mem_rightMappingSpace_iff _).1 s.property).2.1.symm ▸ g) :=
  (rfl)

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
    obtain ⟨i, S, hS, rfl⟩ := hJ.exists_forall_lt_insert_eq
    replace hS : S ⊆ Ioi i := fun j hj ↦ mem_Ioi.2 (hS j hj)
    have hnot : i ∉ S := fun hi ↦ notMem_Ioi_self (hS hi)
    have hdi : d + #S = 0 := by
      rw [card_insert_of_notMem hnot] at hd
      omega
    let t := (rightPostcomp X g).app (op ⦋n⦌) s
    let σ : Simplex R C (n + 1) := s.val
    let τ : Simplex R C (n + 1) := t.val
    have hs := (mem_rightMappingSpace_iff σ).1 s.property
    have hc := σ.postcompLast_coh_last (cycleOfEq hs.2.1 g) (Fin.castSucc_lt_last i)
      (d := d) (S := S.map Fin.castSuccEmb)
      (Fin.map_castSuccEmb_Ioi i ▸ map_subset_map.2 hS)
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
    exact smul_left_cancel _ he
  · rw [CochainComplex.SimplexChainMap.val_eq_zero_of_ne _ _ _ hd,
      CochainComplex.SimplexChainMap.val_eq_zero_of_ne _ _ _ hd, zero_dgComp]

end TauCeti.dgNerve

namespace TauCeti.DGNerve.Simplex

open _root_.SimplexCategory

universe v u

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C] {n : ℕ}
variable (x : Simplex R C n) {Z : C}

private theorem σ_last_apply_castSucc (i : Fin (n + 1)) :
    (σ (Fin.last n)).toOrderHom i.castSucc = i :=
  (congrFun (coe_σ (Fin.last n)) i.castSucc).trans Fin.predAbove_last_castSucc

private theorem σ_last_apply_last :
    (σ (Fin.last n)).toOrderHom (Fin.last (n + 1)) = Fin.last n :=
  (congrFun (coe_σ (Fin.last n)) (Fin.last (n + 1))).trans Fin.predAbove_right_last

private theorem last_obj_map_σ :
    (x.map (σ (Fin.last n)).toOrderHom).obj (Fin.last (n + 1)) = x.obj (Fin.last n) := by
  rw [map_obj, Function.comp_apply, σ_last_apply_last]

private theorem castSucc_obj_map_σ (i : Fin (n + 1)) :
    (x.map (σ (Fin.last n)).toOrderHom).obj i.castSucc = x.obj i := by
  rw [map_obj, Function.comp_apply, σ_last_apply_castSucc]

/-- Append a new final vertex along a closed morphism. The simplex is the last degeneracy
followed by strict postcomposition at the new vertex. -/
noncomputable def append (g : dgCycles R (x.obj (Fin.last n)) Z) : Simplex R C (n + 1) :=
  (x.map (σ (Fin.last n)).toOrderHom).postcompLast
    (dgNerve.cycleOfEq x.last_obj_map_σ g)

/-- The last object of an appended simplex is the target of the closed morphism. -/
@[simp]
theorem append_obj_last (g : dgCycles R (x.obj (Fin.last n)) Z) :
    (x.append g).obj (Fin.last (n + 1)) = Z := by
  rw [append, postcompLast_obj_last]

/-- The earlier objects of an appended simplex are those of the original simplex. -/
@[simp]
theorem append_obj_castSucc (g : dgCycles R (x.obj (Fin.last n)) Z) (i : Fin (n + 1)) :
    (x.append g).obj i.castSucc = x.obj i := by
  rw [append, postcompLast_obj_of_ne _ _ (Fin.castSucc_ne_last i), castSucc_obj_map_σ]

-- Coherences of the last degeneracy whose interior avoids the repeated vertex.
private theorem map_σ_last_coh {i : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ}
    (hS : S ⊆ Ioo i (Fin.last n)) (hd : d + #S = 0)
    (hS' : S.map Fin.castSuccEmb ⊆ Ioo i.castSucc (Fin.last (n + 1)))
    (hd' : d + #(S.map Fin.castSuccEmb) = 0) :
    (x.map (σ (Fin.last n)).toOrderHom).coh i.castSucc (Fin.last (n + 1))
      (S.map Fin.castSuccEmb) d (Fin.le_last _) hS' hd' ≍
        x.coh i (Fin.last n) S d (Fin.le_last _) hS hd := by
  let α := (σ (Fin.last n)).toOrderHom
  have hα (j : Fin (n + 1)) : α j.castSucc = j := σ_last_apply_castSucc j
  have hl : α (Fin.last (n + 1)) = Fin.last n := σ_last_apply_last
  have himg : (S.map Fin.castSuccEmb).image α = S := by
    rw [map_eq_image, image_image]
    exact (image_congr fun j _ ↦ hα j).trans image_id
  rw [map_coh, mapCoh_eq_coh _ _ ⟨by rw [himg, card_map], by rwa [himg, hα, hl]⟩]
  exact x.coh_heq (hα i) hl himg

/-- Coherences of an appended simplex ending at the new vertex, whose interior avoids the old last
vertex, are the coherences ending at the old last vertex composed with the closed morphism. -/
theorem append_coh_last (g : dgCycles R (x.obj (Fin.last n)) Z)
    {i : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ}
    (hS : S ⊆ Ioo i (Fin.last n)) (hd : d + #S = 0) :
    (x.append g).coh i.castSucc (Fin.last (n + 1)) (S.map Fin.castSuccEmb) d (Fin.le_last _)
        (Fin.map_castSuccEmb_Ioi i ▸ map_subset_map.2 (hS.trans Ioo_subset_Ioi_self))
        (by rwa [card_map]) ≍
      dgComp R (x.coh i (Fin.last n) S d (Fin.le_last _) hS hd) g.val (add_zero d) :=
  (postcompLast_coh_last _ _ (Fin.castSucc_lt_last i) _ _).trans
    (dgComp_heq (x.castSucc_obj_map_σ i) x.last_obj_map_σ rfl
      (x.map_σ_last_coh hS hd _ _) (dgNerve.cycleOfEq_val_heq _ g) (add_zero d))

/-- An appended simplex has zero coherence whenever the old last vertex is interior and
the new vertex is the endpoint. -/
theorem append_coh_eq_zero (g : dgCycles R (x.obj (Fin.last n)) Z)
    {i : Fin (n + 2)} {S : Finset (Fin (n + 2))} {d : ℤ}
    (hS : S ⊆ Ioo i (Fin.last (n + 1))) (hd : d + #S = 0)
    (hmem : (Fin.last n).castSucc ∈ S) :
    (x.append g).coh i (Fin.last (n + 1)) S d (Fin.le_last _) hS hd = 0 := by
  have hi := (mem_Ioo.1 (hS hmem)).1.trans (Fin.castSucc_lt_last (Fin.last n))
  let α := (σ (Fin.last n)).toOrderHom
  have hzero : (x.map α).coh i (Fin.last (n + 1)) S d (Fin.le_last _) hS hd = 0 := by
    rw [map_coh]
    exact x.mapCoh_eq_zero_of_collapse α (Or.inr hmem) (Or.inl rfl) (Or.inl hmem)
      (Fin.castSucc_ne_last _) ((σ_last_apply_castSucc _).trans σ_last_apply_last.symm)
  -- By definition, append postcomposes the last degeneracy using a linear map.
  change (x.map α).replaceLastCoh _ i (Fin.last (n + 1)) S d (Fin.le_last _) hS hd = 0
  rw [replaceLastCoh, dite_eq_left hi, hzero, map_zero]

/-- The face opposite the appended vertex is the given simplex. -/
@[simp]
theorem append_map_δ_last (g : dgCycles R (x.obj (Fin.last n)) Z) :
    (x.append g).map (δ (Fin.last (n + 1))).toOrderHom = x := by
  rw [append, postcompLast_map_of_ne]
  · rw [map_map, ← SimplexCategory.comp_toOrderHom, SimplexCategory.δ_comp_σ_succ'
      (Fin.succ_last _).symm]
    exact x.map_id
  · intro i
    exact (congrFun (coe_δ (Fin.last (n + 1))) i).trans_ne (Fin.succAbove_ne _ i)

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
    rw [show ⇑α = (Fin.last n).castSucc.succAbove from coe_δ _]
    exact Fin.succAbove_eq_last_iff (Fin.castSucc_ne_last (Fin.last n))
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
      (k.toOrderHom : Fin (m + 2) →o Fin (n + 1))) (joinVertex_map_comp_σ_last f hf)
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

/-- The final edge of an appended simplex is the given closed morphism. -/
@[simp]
theorem append_map_lastEdge (g : dgCycles R (x.obj (Fin.last n)) Z) :
    (x.append g).map (mkOfSucc (Fin.last n)).toOrderHom = edge g := by
  let α := (mkOfSucc (Fin.last n)).toOrderHom
  have ha : α 0 = (Fin.last n).castSucc := mkOfSucc_homToOrderHom_zero _
  have hb : α 1 = Fin.last (n + 1) :=
    (mkOfSucc_homToOrderHom_one _).trans (Fin.succ_last _)
  have hobj : ((x.append g).map α).obj = (edge g).obj := by
    funext i
    fin_cases i
    · -- The first object of the restricted edge is the old last vertex.
      change (x.append g).obj (α 0) = (edge g).obj 0
      rw [ha, append_obj_castSucc, edge_obj]
      rfl
    · -- The second object of the restricted edge is the appended vertex.
      change (x.append g).obj (α 1) = (edge g).obj 1
      rw [hb, append_obj_last, edge_obj]
      rfl
  obtain ⟨f, hf⟩ := Simplex.exists_edge_eq ((x.append g).map α)
    (by rw [congrFun hobj 0, edge_obj]) (by rw [congrFun hobj 1, edge_obj])
  rw [← hf]
  congr 1
  apply Subtype.ext
  have he := congr_arg_heq
    (fun z : Simplex R C 1 ↦ z.coh 0 1 ∅ 0 (by decide) (empty_subset _) (by simp)) hf
  rw [edge_coh_zero_one, map_coh, mapCoh_eq_coh _ _ (by simp)] at he
  apply eq_of_heq
  refine he.trans ?_
  have hcoh := (x.append g).coh_heq (d := 0) ha hb (image_empty (⇑α))
    (h₁ := α.monotone (by decide)) (h₂ := by simp) (h₃ := by simp)
    (h₁' := Fin.le_last _) (h₂' := empty_subset _) (h₃' := by simp)
  refine hcoh.trans ?_
  -- This is the last-column formula for the identity coherence at the old last vertex.
  have hp := x.append_coh_last g (i := Fin.last n) (S := ∅) (d := 0) (empty_subset _) (by simp)
  rw [coh_self, dgId_dgComp] at hp
  exact hp

end TauCeti.DGNerve.Simplex

namespace TauCeti.dgNerve

open DGNerve SSet _root_.SimplexCategory

universe v u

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
  -- The last two vertices form the edge of the appended simplex.
  change (appendedSimplex g s : Simplex R C (m.len + 2)).map α.toOrderHom = _
  rw [show α = mkOfSucc (Fin.last (m.len + 1)) from joinVertex_map_joinVertexInr m]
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
  (join.stdSimplexIso m.len 1).hom ≫ yonedaEquiv.symm (appendedSimplex g s)

-- Composites with the triangle are computed after identifying the join with an edge with a simplex.
private theorem comp_triangleCone (g : dgCycles R Y Z) {m : SimplexCategory}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj (op m)) {K : SSet}
    {φ : K ⟶ join (stdSimplex.obj m) Δ[1]}
    {ψ : K ⟶ stdSimplex.obj (joinVertex.obj (joinVertex.obj m))}
    (h : φ ≫ (join.stdSimplexIso m.len 1).hom = ψ) :
    φ ≫ triangleCone g s = ψ ≫ yonedaEquiv.symm (appendedSimplex g s) :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ yonedaEquiv.symm (appendedSimplex g s)) h)

@[reassoc]
private theorem triangleCone_inr (g : dgCycles R Y Z) {m : SimplexCategory}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj (op m)) :
    join.inr (stdSimplex.obj m) Δ[1] ≫ triangleCone g s = yonedaEquiv.symm (edgeMk R C g).edge := by
  rw [comp_triangleCone g s (join.inr_comp_stdSimplexIso_one_hom m)]
  exact (yonedaEquiv_symm_naturality_left (joinVertex.map (joinVertexInr m))
    (appendedSimplex g s)).trans (congrArg yonedaEquiv.symm (appendedSimplex_lastEdge g s))

@[reassoc]
private theorem triangleCone_src (g : dgCycles R Y Z) {m : SimplexCategory}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj (op m)) :
    join.map (𝟙 (stdSimplex.obj m)) (stdSimplex.δ 1) ≫ triangleCone g s =
      (join.joinVertexIso m).hom ≫ yonedaEquiv.symm s.val := by
  rw [comp_triangleCone g s (join.map_δ_one_comp_stdSimplexIso_one_hom m), Category.assoc,
    yonedaEquiv_symm_naturality_left, appendedSimplex_src]

@[reassoc]
private theorem triangleCone_tgt (g : dgCycles R Y Z) {m : SimplexCategory}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj (op m)) :
    join.map (𝟙 (stdSimplex.obj m)) (stdSimplex.δ 0) ≫ triangleCone g s =
      (join.joinVertexIso m).hom ≫ yonedaEquiv.symm ((rightPostcomp X g).app _ s).val := by
  rw [comp_triangleCone g s (join.map_δ_zero_comp_stdSimplexIso_one_hom m), Category.assoc,
    yonedaEquiv_symm_naturality_left, appendedSimplex_tgt]

private theorem triangleCone_naturality (g : dgCycles R Y Z) {m m' : SimplexCategoryᵒᵖ}
    (f : m ⟶ m') (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj m) :
    join.map (stdSimplex.map f.unop) (𝟙 Δ[1]) ≫ triangleCone g s =
      triangleCone g (((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
        ((dgNerveEquiv R C).symm Y) : SSet).map f s) := by
  rw [comp_triangleCone g s (join.map_comp_stdSimplexIso_one_hom f.unop), Category.assoc,
    triangleCone]
  exact congrArg ((join.stdSimplexIso m'.unop.len 1).hom ≫ ·)
    ((SSet.yonedaEquiv_symm_naturality_left (joinVertex.map (joinVertex.map f.unop))
      (appendedSimplex g s)).trans (congrArg yonedaEquiv.symm (appendedSimplex_naturality g f s)))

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
    rw [slice.objEquiv_map_coe, postcompSectionApp, postcompSectionApp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, triangleCone_naturality]

/-- The composition triangle selected by the section is the cone on the simplex obtained
by appending the closed morphism. -/
theorem rightPostcompSection_app_objEquiv_val (X : C) (g : dgCycles R Y Z)
    {m : SimplexCategory}
    (s : ((dgNerve R C).rightMappingSpace ((dgNerveEquiv R C).symm X)
      ((dgNerveEquiv R C).symm Y) : SSet).obj (op m)) :
    (slice.objEquiv ((rightPostcompSection X g).app _ s).val).val =
      (join.stdSimplexIso m.len 1).hom ≫ yonedaEquiv.symm
        ((s.val : Simplex R C (m.len + 1)).append
          (((mem_rightMappingSpace_iff _).1 s.property).2.1.symm ▸ g)) :=
  congrArg Subtype.val (slice.objEquiv.apply_symm_apply _)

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
  change ((postcompSpace.src _ _).app m ((rightPostcompSection X g).app m s)).val = s.val
  rw [postcompSpace.src_app_coe, rightPostcompSection_app_objEquiv_val]
  -- The cone on the appended simplex is `triangleCone g s` by definition.
  change yonedaEquiv ((join.joinVertexIso m.unop).inv ≫
    join.map (𝟙 _) (stdSimplex.δ 1) ≫ triangleCone g s) = s.val
  rw [triangleCone_src, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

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
  change ((postcompSpace.tgt _ _).app m ((rightPostcompSection X g).app m s)).val =
    ((rightPostcomp X g).app m s).val
  rw [postcompSpace.tgt_app_coe, rightPostcompSection_app_objEquiv_val]
  -- The cone on the appended simplex is `triangleCone g s` by definition.
  change yonedaEquiv ((join.joinVertexIso m.unop).inv ≫
    join.map (𝟙 _) (stdSimplex.δ 0) ≫ triangleCone g s) = _
  rw [triangleCone_tgt, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

/-- Strict dg postcomposition is homotopic to the geometric postcomposition on the native
right mapping spaces. -/
theorem nonempty_homotopy_rightPostcomp (X : C) (g : dgCycles R Y Z) :
    Nonempty (SSet.Homotopy (rightPostcomp X g)
      (postcomp ((dgNerveEquiv R C).symm X) (edgeMk R C g))) := by
  rw [← rightPostcompSection_tgt]
  exact exists_homotopy_postcomp _ _ (rightPostcompSection_src X g)

end TauCeti.dgNerve
