/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Mixed.Basic
public import TauCeti.AlgebraicGeometry.Chow.PrincipalIntersection.Restriction
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth
import TauCeti.Data.Fin.SuccAbove

/-!
# Faces and degeneracies of mixed cycles

Let `X` be a scheme locally of finite type over a field. The mixed cycles on the products
`X × □ⁿ × Δᵐ` (`Chow.mixedCycles`) are stable under the faces and degeneracies of the cube. This
file constructs their faces and degeneracies in the direction of the simplex:

* the face `∂_i` is the pullback of cycles to the face `t_i = 0` of the simplex, with intersection
  multiplicities;
* the degeneracy `σ_i` is the flat pullback along the projection of simplices merging the vertices
  `i` and `i + 1`.

They satisfy the simplicial identities, and they commute with the faces and degeneracies of the
cube. All of these are identities of cycles, not only of cycle classes. For two faces this uses
admissibility: the components of a mixed cycle meet the product of a face of the cube and a face of
the simplex in the expected dimension, so that the order of the two intersections does not matter.
The constructions follow those for simplicial cycles in
`TauCeti.AlgebraicGeometry.Chow.Simplicial.Complex`.

## Main declarations

* `Chow.cubicalFace_mem_mixedCycles` and `Chow.cubicalCyclesDegen_mem_mixedCycles`: stability under
  the faces and degeneracies of the cube;
* `Chow.mixedSimplexFace` and `Chow.mixedSimplexDegen`: the faces and degeneracies in the direction
  of the simplex;
* `Chow.mixedSimplexFace_mixedSimplexFace`: the simplicial identity for two faces;
* `Chow.cubicalFace_mixedSimplexFace`: the faces of the cube commute with those of the simplex.

## References

* J. I. Burgos Gil, E. Feliu and Y. Takeda,
  [*On Goncharov's regulator and higher arithmetic Chow groups*](https://arxiv.org/abs/0909.5296),
  §6.4.
* M. Levine, *Bloch's higher Chow groups revisited*, Astérisque 226 (1994), 235–320, §4.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.AffineSpace
open scoped Simplicial

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} {j : ℤ} {m n : ℕ} [IsLocallyNoetherian X]
  (k : Type u) [Field k] [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-! ### Faces and degeneracies of the cube -/

/-- The faces of a mixed cycle in the directions of the cube are mixed cycles. -/
lemma cubicalFace_mem_mixedCycles (i : Fin (n + 1)) (ε : Bool)
    {α : cubicalCycles 𝔸(ULift.{u} (Fin m); X) (j + m) (n + 1)}
    (hα : α ∈ mixedCycles X j (n + 1) m) : cubicalFace k (j + m) i ε α ∈ mixedCycles X j n m := by
  refine mem_mixedCycles_iff.mpr fun y hy ↦ ?_
  rw [coe_cubicalFace] at hy
  refine (mem_pointsOfDimension_and_closure_of_mem_support_principalRestriction k (d := j + m + n)
    (P := IsAdmissibleMixedSupport X j (n + 1) m)
    (fun _ _ hZ h ↦ (hZ.preimage_cubeFace i ε).mono h) (fun x hx ↦ ?_) hy).2
  rw [add_assoc, ← Nat.cast_add_one]
  exact mem_pointsOfDimension_and_closure_of_mem_support_mixedCycles ⟨α, hα⟩ hx

omit [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] in
/-- The degeneracies of a mixed cycle in the directions of the cube are mixed cycles. -/
lemma cubicalCyclesDegen_mem_mixedCycles (i : Fin (n + 1))
    {α : cubicalCycles 𝔸(ULift.{u} (Fin m); X) (j + m) n} (hα : α ∈ mixedCycles X j n m) :
    cubicalCyclesDegen (j + m) i α ∈ mixedCycles X j (n + 1) m := by
  refine mem_mixedCycles_iff.mpr fun y hy ↦ ?_
  rw [coe_cubicalCyclesDegen] at hy
  exact (mem_pointsOfDimension_and_closure_of_mem_support_pullback _ (n := 1)
    (fun _ hx ↦ by rw [height_eq_height_cubeForget_add_one i hx, Nat.cast_one])
    (fun _ _ hZ h ↦ (hZ.preimage_cubeForget i).mono h)
    (fun _ ↦ mem_pointsOfDimension_and_closure_of_mem_support_mixedCycles ⟨α, hα⟩) hy).2

/-! ### Degeneracies of the simplex

The rewriting lemmas about faces and degeneracies in the direction of the simplex are not simp
lemmas: `simp` rewrites the cast in the grading `j + (m + 1 : ℕ)` of their left-hand sides. -/

/-- The degeneracy `σ_i` of mixed cycles in the direction of the simplex: the pullback of cycles
along the projection of simplices merging the vertices `i` and `i + 1`. -/
def mixedSimplexDegen (j : ℤ) (n : ℕ) (i : Fin (m + 1)) :
    mixedCycles X j n m →+ mixedCycles X j n (m + 1) :=
  mixedCyclesCodRestrict ((AlgebraicCycle.pullback (AffineSpace.map _ (cubeForget X i))).comp
      ((cubicalCycles _ (j + m) n).subtype.comp (mixedCycles X j n m).subtype.toAddMonoidHom))
    fun α y hy ↦ by
      have hi : ⇑i.predAboveOrderHom = i.predAbove := funext (Fin.predAboveOrderHom_coe i)
      rw [Nat.cast_add, ← add_assoc, add_right_comm]
      refine mem_pointsOfDimension_and_closure_of_mem_support_pullback
        (AffineSpace.map _ (cubeForget X i))
        (fun _ ↦ height_eq_height_add_of_isFiberGenericPoint k _ 1)
        (fun Z _ hZ h ↦ (hZ.preimage_simplexMap (l := m + 1) i.predAboveOrderHom).mono ?_)
        (fun _ ↦ mem_pointsOfDimension_and_closure_of_mem_support_mixedCycles α) hy
      rwa [hi, simplexMap_predAbove]

/-- Forgetting admissibility, a degeneracy in the direction of the simplex is the flat pullback of
cycles. -/
lemma coe_mixedSimplexDegen (i : Fin (m + 1)) (α : mixedCycles X j n m) :
    ((mixedSimplexDegen k j n i α).val : AlgebraicCycle _ ℤ) =
      AlgebraicCycle.pullback (AffineSpace.map _ (cubeForget X i)) α.val.val :=
  coe_mixedCyclesCodRestrict_apply _ _ α

/-- The simplicial identity `σ_i σ_l = σ_{l+1} σ_i` for `i ≤ l`. -/
lemma mixedSimplexDegen_mixedSimplexDegen {i l : Fin (m + 1)} (h : i ≤ l)
    (α : mixedCycles X j n m) :
    mixedSimplexDegen k j n i.castSucc (mixedSimplexDegen k j n l α) =
      mixedSimplexDegen k j n l.succ (mixedSimplexDegen k j n i α) := by
  have hc : cubeForget X i.castSucc ≫ cubeForget X l = cubeForget X l.succ ≫ cubeForget X i := by
    rw [cubeForget_cubeForget, Fin.succAbove_castSucc_of_le _ _ h,
      Fin.predAbove_castSucc_of_le _ _ h]
  apply mixedCycles_ext
  simp only [coe_mixedSimplexDegen]
  simp only [← AddMonoidHom.comp_apply, ← AlgebraicCycle.pullback_comp, ← AffineSpace.map_comp, hc]

/-- The faces of the cube commute with the degeneracies of the simplex. -/
lemma cubicalFace_mixedSimplexDegen (i : Fin (n + 1)) (ε : Bool) (l : Fin (m + 1))
    (α : mixedCycles X j (n + 1) m) :
    cubicalFace k (j + (m + 1 : ℕ)) i ε (mixedSimplexDegen k j (n + 1) l α).val =
      (mixedSimplexDegen k j n l
        ⟨cubicalFace k (j + m) i ε α.val, cubicalFace_mem_mixedCycles k i ε α.property⟩).val := by
  apply Subtype.ext
  have H := (isPullback_map_cubeFace (n := n) i (if ε then 1 else 0) (cubeForget X l)).flip
  have e := map_appTop_cubeFaceEquation i (if ε then 1 else 0) (cubeForget X l)
  rw [MonoidWithZeroHom.map_ite_one_zero] at H e
  rw [coe_mixedSimplexDegen, coe_cubicalFace, coe_mixedSimplexDegen, coe_cubicalFace, ← e]
  exact principalRestriction_pullback_of_isPullback k 1 H _ _

/-- The degeneracies of the cube commute with the degeneracies of the simplex. -/
lemma cubicalCyclesDegen_mixedSimplexDegen (i : Fin (n + 1)) (l : Fin (m + 1))
    (α : mixedCycles X j n m) :
    cubicalCyclesDegen (j + (m + 1 : ℕ)) i (mixedSimplexDegen k j n l α).val =
      (mixedSimplexDegen k j (n + 1) l
        ⟨cubicalCyclesDegen (j + m) i α.val,
          cubicalCyclesDegen_mem_mixedCycles i α.property⟩).val := by
  apply Subtype.ext
  simp only [coe_mixedSimplexDegen, coe_cubicalCyclesDegen]
  simp only [← AddMonoidHom.comp_apply, ← AlgebraicCycle.pullback_comp, map_cubeForget]

/-! ### Faces of the simplex -/

/-- The pullback to the `n`-cube over the `m`-simplex of the barycentric coordinate `t_i` of the
simplex. -/
abbrev mixedSimplexCoord (X : Scheme.{u}) (n m : ℕ) (i : Fin (m + 1)) :
    Γ(𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X)), ⊤) :=
  (𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin m); X)) ↘ 𝔸(ULift.{u} (Fin m); X)).appTop
    (simplexCoord X m i)

omit [IsLocallyNoetherian X] in
/-- A barycentric coordinate pulls back to a barycentric coordinate if its vertex has a single
preimage under the map of vertices. -/
private lemma map_simplexMap_appTop_mixedSimplexCoord {m' : ℕ} {φ : Fin (m' + 1) → Fin (m + 1)}
    {i : Fin (m + 1)} {i' : Fin (m' + 1)} (h : ∀ x, φ x = i ↔ x = i') :
    (AffineSpace.map _ (simplexMap X φ)).appTop (mixedSimplexCoord X n m i) =
      mixedSimplexCoord X n m' i' := by
  rw [mixedSimplexCoord, mixedSimplexCoord, ← simplexMap_appTop_simplexCoord_of_iff (S := X) h,
    ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, AffineSpace.map_over]

/-- The face `∂_i` of mixed cycles in the direction of the simplex: the pullback of a cycle to the
face `t_i = 0` of the simplex, with intersection multiplicities. -/
def mixedSimplexFace (j : ℤ) (n : ℕ) (i : Fin (m + 2)) :
    mixedCycles X j n (m + 1) →+ mixedCycles X j n m :=
  mixedCyclesCodRestrict ((principalRestriction (AffineSpace.map _ (simplexMap X i.succAbove))
      (mixedSimplexCoord X n (m + 1) i)).comp ((cubicalCycles _ (j + (m + 1 : ℕ)) n).subtype.comp
        (mixedCycles X j n (m + 1)).subtype.toAddMonoidHom))
    fun α y hy ↦ by
      have hi : ⇑i.succAboveOrderEmb.toOrderHom = i.succAbove := Fin.coe_succAboveOrderEmb i
      refine mem_pointsOfDimension_and_closure_of_mem_support_principalRestriction k
        (P := IsAdmissibleMixedSupport X j n (m + 1)) (Q := IsAdmissibleMixedSupport X j n m)
        (fun _ _ hZ h ↦ (hZ.preimage_simplexMap i.succAboveOrderEmb.toOrderHom).mono
          (by rwa [hi])) (fun x hx ↦ ?_) hy
      rw [add_right_comm, add_assoc j, ← Nat.cast_add_one]
      exact mem_pointsOfDimension_and_closure_of_mem_support_mixedCycles α hx

/-- Forgetting admissibility, a face in the direction of the simplex is the restriction of cycles
to the face. -/
lemma coe_mixedSimplexFace (i : Fin (m + 2)) (α : mixedCycles X j n (m + 1)) :
    ((mixedSimplexFace k j n i α).val : AlgebraicCycle _ ℤ) =
      principalRestriction (AffineSpace.map _ (simplexMap X i.succAbove))
        (mixedSimplexCoord X n (m + 1) i) α.val.val :=
  coe_mixedCyclesCodRestrict_apply _ _ α

/-- The simplicial identity `∂_i ∂_{l+1} = ∂_l ∂_i` for `i ≤ l`. -/
theorem mixedSimplexFace_mixedSimplexFace {i l : Fin (m + 2)} (h : i ≤ l)
    (α : mixedCycles X j n (m + 2)) :
    mixedSimplexFace k j n i (mixedSimplexFace k j n l.succ α) =
      mixedSimplexFace k j n l (mixedSimplexFace k j n i.castSucc α) := by
  have hi : l.succ.succAbove i = i.castSucc := Fin.succAbove_succ_of_le _ _ h
  have hl : i.castSucc.succAbove l = l.succ := Fin.succAbove_castSucc_of_le _ _ h
  -- The underlying maps of the cofaces are `succAbove`.
  have w : l.succ.succAbove ∘ i.succAbove = i.castSucc.succAbove ∘ l.succAbove :=
    congr(⇑($(SimplexCategory.δ_comp_δ h)).toOrderHom)
  have ei := map_simplexMap_appTop_mixedSimplexCoord (X := X) (n := n)
    (φ := l.succ.succAbove) (i := i.castSucc) (i' := i) (by simp [← hi])
  have el := map_simplexMap_appTop_mixedSimplexCoord (X := X) (n := n)
    (φ := i.castSucc.succAbove) (i := l.succ) (i' := l) (by simp [← hl])
  apply mixedCycles_ext
  rw [coe_mixedSimplexFace, coe_mixedSimplexFace, coe_mixedSimplexFace, coe_mixedSimplexFace, ← ei,
    ← el]
  refine principalRestriction_principalRestriction_comm_of_isPullback k (d := j + m + n)
    (ker_map_simplexMap_succAbove _ _) (ker_map_simplexMap_succAbove _ _)
    (isPullback_map_of_isPullback _
      (isPullback_simplexMap_succAbove (by simp [← hi]) w))
    (by push_cast; omega) (cubicalCycles_le_cyclesOfDimension α.val.property) fun v hv z hvz ↦ ?_
  refine (isAdmissibleMixedSupport_iff.mp (mem_mixedCycles_iff.mp α.property v hv)
    (i.succAboveOrderEmb.trans l.succ.succAboveOrderEmb)).exists_height_le (y := z) ?_
  rw [RelEmbedding.coe_trans, Fin.coe_succAboveOrderEmb, Fin.coe_succAboveOrderEmb,
    ← simplexMap_comp, AffineSpace.map_comp, Set.mem_preimage, Scheme.Hom.comp_apply]
  exact specializes_iff_mem_closure.mp hvz

/-- The faces of the cube commute with the faces of the simplex. -/
theorem cubicalFace_mixedSimplexFace (i : Fin (n + 1)) (ε : Bool) (l : Fin (m + 2))
    (α : mixedCycles X j (n + 1) (m + 1)) :
    cubicalFace k (j + m) i ε (mixedSimplexFace k j (n + 1) l α).val =
      (mixedSimplexFace k j n l ⟨cubicalFace k (j + (m + 1 : ℕ)) i ε α.val,
        cubicalFace_mem_mixedCycles k i ε α.property⟩).val := by
  apply Subtype.ext
  have H := (isPullback_map_cubeFace (n := n) i (if ε then 1 else 0)
    (simplexMap X l.succAbove)).flip
  have e := map_appTop_cubeFaceEquation i (if ε then 1 else 0) (simplexMap X l.succAbove)
  rw [MonoidWithZeroHom.map_ite_one_zero] at H e
  rw [coe_mixedSimplexFace, coe_cubicalFace, coe_mixedSimplexFace, coe_cubicalFace, ← e,
    mixedSimplexCoord, mixedSimplexCoord, ← cubeFace_appTop_over_appTop i (if ε then 1 else 0)]
  refine principalRestriction_principalRestriction_comm_of_isPullback k (d := j + m + n)
    (ker_map_simplexMap_succAbove _ _) (ker_cubeFace _ _) H
    (by push_cast; omega) (cubicalCycles_le_cyclesOfDimension α.val.property) fun v hv z hvz ↦ ?_
  have h := isAdmissibleMixedSupport_iff.mp (mem_mixedCycles_iff.mp α.property v hv)
    l.succAboveOrderEmb
  rw [Fin.coe_succAboveOrderEmb] at h
  exact ((isAdmissibleCubeSupport_succ_iff.mp h).2 i ε).exists_height_le (y := z)
    (specializes_iff_mem_closure.mp hvz)

/-- The degeneracies of the cube commute with the faces of the simplex. -/
theorem cubicalCyclesDegen_mixedSimplexFace (i : Fin (n + 1)) (l : Fin (m + 2))
    (α : mixedCycles X j n (m + 1)) :
    cubicalCyclesDegen (j + m) i (mixedSimplexFace k j n l α).val =
      (mixedSimplexFace k j (n + 1) l ⟨cubicalCyclesDegen (j + (m + 1 : ℕ)) i α.val,
        cubicalCyclesDegen_mem_mixedCycles i α.property⟩).val := by
  apply Subtype.ext
  have e : (cubeForget _ i).appTop (mixedSimplexCoord X n (m + 1) l) =
      mixedSimplexCoord X (n + 1) (m + 1) l := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, comp_over]
  rw [coe_mixedSimplexFace, coe_cubicalCyclesDegen, coe_cubicalCyclesDegen, coe_mixedSimplexFace,
    ← e]
  exact (principalRestriction_pullback_of_isPullback k 1 (isPullback_map_cubeForget i _) _ _).symm

/-! ### Faces of degenerate cycles -/

private lemma mixedSimplexFace_mixedSimplexDegen_of_section {i : Fin (m + 1)} {l : Fin (m + 2)}
    (hl : simplexMap X l.succAbove ≫ cubeForget X i = 𝟙 _) (α : mixedCycles X j n m) :
    mixedSimplexFace k j n l (mixedSimplexDegen k j n i α) = α := by
  apply mixedCycles_ext
  have hs : AffineSpace.map (ULift.{u} (Fin n)) (simplexMap X l.succAbove) ≫
      AffineSpace.map _ (cubeForget X i) = 𝟙 _ := by
    rw [← AffineSpace.map_comp, hl, AffineSpace.map_id]
  rw [coe_mixedSimplexFace, coe_mixedSimplexDegen]
  refine principalRestriction_pullback_of_section hs (ker_map_simplexMap_succAbove _ l)
    (fun y hy ↦ ?_) _
  -- The projection lowers the dimension at generic points of its fibres, but not on the section.
  have h := height_eq_height_add_of_isFiberGenericPoint k _ 1 hy
  rw [section_apply hs, Scheme.Hom.height_apply_eq_height] at h
  exact ((ENat.lt_add_one_iff (height_ne_top k y)).mpr le_rfl).ne h

/-- The simplicial identity `∂_i σ_i = id`. -/
theorem mixedSimplexFace_castSucc_mixedSimplexDegen (i : Fin (m + 1)) (α : mixedCycles X j n m) :
    mixedSimplexFace k j n i.castSucc (mixedSimplexDegen k j n i α) = α :=
  mixedSimplexFace_mixedSimplexDegen_of_section k (simplexMap_succAbove_castSucc_cubeForget i) α

/-- The simplicial identity `∂_{i+1} σ_i = id`. -/
theorem mixedSimplexFace_succ_mixedSimplexDegen (i : Fin (m + 1)) (α : mixedCycles X j n m) :
    mixedSimplexFace k j n i.succ (mixedSimplexDegen k j n i α) = α :=
  mixedSimplexFace_mixedSimplexDegen_of_section k (simplexMap_succAbove_succ_cubeForget i) α

/-- A face commutes with a degeneracy if its vertex has a single preimage `i'` under the map of
vertices underlying the degeneracy. -/
private lemma mixedSimplexFace_mixedSimplexDegen_of_iff {l i : Fin (m + 2)} {i' : Fin (m + 3)}
    {l' : Fin (m + 1)} (h : ∀ x, l.predAbove x = i ↔ x = i')
    (w : l.predAbove ∘ i'.succAbove = i.succAbove ∘ l'.predAbove)
    (α : mixedCycles X j n (m + 1)) :
    mixedSimplexFace k j n i' (mixedSimplexDegen k j n l α) =
      mixedSimplexDegen k j n l' (mixedSimplexFace k j n i α) := by
  have H := isPullback_map_of_isPullback (ULift.{u} (Fin n))
    (isPullback_simplexMap_succAbove (S := X) h w)
  have e := map_simplexMap_appTop_mixedSimplexCoord (X := X) (n := n) h
  simp only [simplexMap_predAbove] at H e
  apply mixedCycles_ext
  rw [coe_mixedSimplexFace, coe_mixedSimplexDegen, coe_mixedSimplexDegen, coe_mixedSimplexFace, ← e]
  exact principalRestriction_pullback_of_isPullback k 1 H _ _

/-- The simplicial identity `∂_i σ_{l+1} = σ_l ∂_i` for `i ≤ l`. -/
theorem mixedSimplexFace_castSucc_mixedSimplexDegen_succ {i : Fin (m + 2)} {l : Fin (m + 1)}
    (h : i ≤ l.castSucc) (α : mixedCycles X j n (m + 1)) :
    mixedSimplexFace k j n i.castSucc (mixedSimplexDegen k j n l.succ α) =
      mixedSimplexDegen k j n l (mixedSimplexFace k j n i α) := by
  refine mixedSimplexFace_mixedSimplexDegen_of_iff k (fun x ↦ ?_)
    -- The underlying maps of the cofaces and codegeneracies are `succAbove` and `predAbove`.
    congr(⇑($(SimplexCategory.δ_comp_σ_of_le h)).toOrderHom) α
  simp only [Fin.le_def, Fin.val_castSucc] at h
  simp only [Fin.ext_iff, Fin.val_predAbove, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

/-- The simplicial identity `∂_{i+1} σ_l = σ_l ∂_i` for `l < i`. -/
theorem mixedSimplexFace_succ_mixedSimplexDegen_castSucc {i : Fin (m + 2)} {l : Fin (m + 1)}
    (h : l.castSucc < i) (α : mixedCycles X j n (m + 1)) :
    mixedSimplexFace k j n i.succ (mixedSimplexDegen k j n l.castSucc α) =
      mixedSimplexDegen k j n l (mixedSimplexFace k j n i α) := by
  refine mixedSimplexFace_mixedSimplexDegen_of_iff k (fun x ↦ ?_)
    -- The underlying maps of the cofaces and codegeneracies are `succAbove` and `predAbove`.
    congr(⇑($(SimplexCategory.δ_comp_σ_of_gt h)).toOrderHom) α
  simp only [Fin.lt_def, Fin.val_castSucc] at h
  simp only [Fin.ext_iff, Fin.val_predAbove, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

end TauCeti.AlgebraicGeometry.Chow
