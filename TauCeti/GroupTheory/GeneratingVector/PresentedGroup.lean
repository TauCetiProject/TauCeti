/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Signature
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Presented signature groups

The standard orbifold group `SignatureGroup σ` has presentation
`⟨a_i, b_i, c_j | c_j ^ m_j, ∏ ⁅a_i, b_i⁆ ∏ c_j⟩`. Its universal property
`SignatureGroup.homEquiv` identifies homomorphisms to any group with tuples satisfying those
relations. For finite targets, the surjective maps whose peripheral images have the prescribed
exact orders give generating vectors for surface actions of signature `σ`.
In genus zero, `SignatureGroup.lift_C_castLE_surjective_of_h_eq_zero` drops the last peripheral
generator.

## References

* T. Breuer, *Characters and Automorphism Groups of Compact Riemann Surfaces*,
  Theorem 3.2 and §3.3.
* S. A. Broughton, *Classifying finite group actions on surfaces of low genus*, §§1–2.
-/

public section

namespace TauCeti

open scoped commutatorElement

/-- The relators of a signature: the peripheral powers and the ordered product of handle
commutators followed by peripheral generators. -/
def signatureRelators (σ : Signature) : Set (FreeGroup (Fin σ.h ⊕ Fin σ.h ⊕ Fin σ.r)) :=
  Set.range (fun j : Fin σ.r ↦ FreeGroup.of (Sum.inr (Sum.inr j)) ^ σ.m j) ∪
    {(List.ofFn fun i : Fin σ.h ↦
        ⁅FreeGroup.of (Sum.inl i : Fin σ.h ⊕ Fin σ.h ⊕ Fin σ.r),
          FreeGroup.of (Sum.inr (Sum.inl i))⁆).prod *
      (List.ofFn fun j : Fin σ.r ↦ FreeGroup.of (Sum.inr (Sum.inr j))).prod}

/-- A word is a signature relator exactly when it is a peripheral power or the surface word. -/
@[simp] theorem mem_signatureRelators_iff {σ : Signature}
    {w : FreeGroup (Fin σ.h ⊕ Fin σ.h ⊕ Fin σ.r)} :
    w ∈ signatureRelators σ ↔
      (∃ j : Fin σ.r, FreeGroup.of (Sum.inr (Sum.inr j)) ^ σ.m j = w) ∨
      w = (List.ofFn fun i : Fin σ.h ↦
        ⁅FreeGroup.of (Sum.inl i : Fin σ.h ⊕ Fin σ.h ⊕ Fin σ.r),
          FreeGroup.of (Sum.inr (Sum.inl i))⁆).prod *
        (List.ofFn fun j : Fin σ.r ↦ FreeGroup.of (Sum.inr (Sum.inr j))).prod :=
  Iff.rfl

/-- The group presented by the handle and peripheral generators of `σ` and
the relations in `signatureRelators σ`. -/
abbrev SignatureGroup (σ : Signature) : Type := PresentedGroup (signatureRelators σ)

namespace SignatureGroup

variable {σ : Signature}

/-- The first generator of handle `i` in the signature group. -/
def A (i : Fin σ.h) : SignatureGroup σ := PresentedGroup.of (Sum.inl i)

/-- The second generator of handle `i` in the signature group. -/
def B (i : Fin σ.h) : SignatureGroup σ := PresentedGroup.of (Sum.inr (Sum.inl i))

/-- The peripheral generator at branch point `j` in the signature group. -/
def C (j : Fin σ.r) : SignatureGroup σ := PresentedGroup.of (Sum.inr (Sum.inr j))

/-- The generator from the first handle summand is `A i`. -/
@[simp] theorem of_inl (i : Fin σ.h) :
    PresentedGroup.of (rels := signatureRelators σ) (Sum.inl i) = A i := (rfl)

/-- The generator from the second handle summand is `B i`. -/
@[simp] theorem of_inr_inl (i : Fin σ.h) :
    PresentedGroup.of (rels := signatureRelators σ) (Sum.inr (Sum.inl i)) = B i := (rfl)

/-- The generator from the peripheral summand is `C j`. -/
@[simp] theorem of_inr_inr (j : Fin σ.r) :
    PresentedGroup.of (rels := signatureRelators σ) (Sum.inr (Sum.inr j)) = C j := (rfl)

/-- The peripheral generator `C j` satisfies the power relation prescribed by `σ.m j`. -/
@[simp] theorem C_pow (j : Fin σ.r) : C j ^ σ.m j = 1 := by
  have h := PresentedGroup.one_of_mem (rels := signatureRelators σ)
    (mem_signatureRelators_iff.mpr (Or.inl ⟨j, rfl⟩))
  simpa only [map_pow, ← PresentedGroup.of.eq_def, of_inr_inr] using h

/-- The ordered product of the handle commutators followed by the peripheral generators is
trivial in the signature group. -/
@[simp] theorem surface_relation :
    (List.ofFn fun i ↦ ⁅A (σ := σ) i, B i⁆).prod * (List.ofFn (C (σ := σ))).prod = 1 := by
  have h := PresentedGroup.one_of_mem (rels := signatureRelators σ)
    (mem_signatureRelators_iff.mpr (Or.inr rfl))
  simpa only [map_mul, map_list_prod, List.map_ofFn, Function.comp_def,
    map_commutatorElement, ← PresentedGroup.of.eq_def, of_inl, of_inr_inl, of_inr_inr] using h

/-- Possible images of the signature generators in `G`, subject to the surface and power
relations, with no generation or exact order condition. -/
@[ext] structure HomTuple (σ : Signature) (G : Type*) [Group G] where
  /-- Images of the first handle generators. -/
  a : Fin σ.h → G
  /-- Images of the second handle generators. -/
  b : Fin σ.h → G
  /-- Images of the peripheral generators. -/
  c : Fin σ.r → G
  /-- The ordered surface product is trivial. -/
  surface_relation : (List.ofFn fun i ↦ ⁅a i, b i⁆).prod * (List.ofFn c).prod = 1
  /-- The image of each peripheral generator satisfies its prescribed power relation. -/
  c_pow : ∀ j, c j ^ σ.m j = 1

section

variable {G : Type*} [Group G]

/-- Homomorphisms out of the signature group agree if they agree on each family of generators. -/
@[ext] theorem hom_ext {f g : SignatureGroup σ →* G} (ha : ∀ i, f (A i) = g (A i))
    (hb : ∀ i, f (B i) = g (B i)) (hc : ∀ j, f (C j) = g (C j)) : f = g := by
  apply PresentedGroup.ext
  rintro (i | i | j)
  · simpa only [of_inl] using ha i
  · simpa only [of_inr_inl] using hb i
  · simpa only [of_inr_inr] using hc j

/-- Evaluation on `A`, `B`, and `C` identifies homomorphisms from the signature group to `G`
with tuples satisfying its defining relations. -/
def homEquiv : (SignatureGroup σ →* G) ≃ HomTuple σ G where
  toFun f :=
    { a i := f (A i)
      b i := f (B i)
      c j := f (C j)
      surface_relation := by
        simpa only [map_mul, map_list_prod, List.map_ofFn, Function.comp_def,
          map_commutatorElement, map_one] using
          congrArg f (surface_relation (σ := σ))
      c_pow j := by
        simpa only [map_pow, map_one] using congrArg f (C_pow (σ := σ) j) }
  invFun t := PresentedGroup.toGroup (f := Sum.elim t.a (Sum.elim t.b t.c)) (by
    intro w hw
    rcases mem_signatureRelators_iff.mp hw with (⟨j, rfl⟩ | rfl)
    · simpa only [map_pow, FreeGroup.lift_apply_of, Sum.elim_inr] using t.c_pow j
    · simpa only [map_mul, map_list_prod, List.map_ofFn, Function.comp_def,
        map_commutatorElement, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
        using t.surface_relation)
  left_inv f := by
    apply hom_ext <;> intro i <;>
      simp only [← of_inl, ← of_inr_inl, ← of_inr_inr, PresentedGroup.toGroup.of,
        Sum.elim_inl, Sum.elim_inr]
  right_inv t := by
    apply HomTuple.ext <;> funext i <;>
      simp only [← of_inl, ← of_inr_inl, ← of_inr_inr, PresentedGroup.toGroup.of,
        Sum.elim_inl, Sum.elim_inr]

/-- The first handle entry of `homEquiv f` is the image of `A i`. -/
@[simp] theorem homEquiv_apply_a (f : SignatureGroup σ →* G) (i : Fin σ.h) :
    (homEquiv f).a i = f (A i) := (rfl)

/-- The second handle entry of `homEquiv f` is the image of `B i`. -/
@[simp] theorem homEquiv_apply_b (f : SignatureGroup σ →* G) (i : Fin σ.h) :
    (homEquiv f).b i = f (B i) := (rfl)

/-- The peripheral entry of `homEquiv f` is the image of `C j`. -/
@[simp] theorem homEquiv_apply_c (f : SignatureGroup σ →* G) (j : Fin σ.r) :
    (homEquiv f).c j = f (C j) := (rfl)

/-- The homomorphism induced by `t` sends `A i` to `t.a i`. -/
@[simp] theorem homEquiv_symm_apply_A (t : HomTuple σ G) (i : Fin σ.h) :
    homEquiv.symm t (A i) = t.a i := by
  rw [← homEquiv_apply_a, Equiv.apply_symm_apply]

/-- The homomorphism induced by `t` sends `B i` to `t.b i`. -/
@[simp] theorem homEquiv_symm_apply_B (t : HomTuple σ G) (i : Fin σ.h) :
    homEquiv.symm t (B i) = t.b i := by
  rw [← homEquiv_apply_b, Equiv.apply_symm_apply]

/-- The homomorphism induced by `t` sends `C j` to `t.c j`. -/
@[simp] theorem homEquiv_symm_apply_C (t : HomTuple σ G) (j : Fin σ.r) :
    homEquiv.symm t (C j) = t.c j := by
  rw [← homEquiv_apply_c, Equiv.apply_symm_apply]

end

/-- The distinguished handle and peripheral generators generate the signature group. -/
theorem closure_range_generators :
    Subgroup.closure (Set.range (A (σ := σ)) ∪ Set.range (B (σ := σ)) ∪
      Set.range (C (σ := σ))) = ⊤ := by
  rw [Set.union_assoc, ← Set.Sum.elim_range, ← Set.Sum.elim_range]
  have h : Sum.elim (A (σ := σ)) (Sum.elim B C) = PresentedGroup.of := by
    funext x
    rcases x with (i | i | j) <;>
      simp only [Sum.elim_inl, Sum.elim_inr, of_inl, of_inr_inl, of_inr_inr]
  rw [h, PresentedGroup.closure_range_of]

/-- The range of a homomorphism out of the signature group is generated by the images of the
distinguished generators. -/
theorem range_eq_closure {G : Type*} [Group G] (f : SignatureGroup σ →* G) :
    f.range = Subgroup.closure (Set.range (fun i ↦ f (A i)) ∪ Set.range (fun i ↦ f (B i)) ∪
      Set.range (fun j ↦ f (C j))) := by
  simp only [MonoidHom.range_eq_map, ← closure_range_generators, MonoidHom.map_closure,
    Set.image_union, ← Set.range_comp, Function.comp_def]

/-- In genus zero with `n + 1` peripheral generators, the last is the inverse of the ordered
product of the first `n`. -/
theorem C_last_of_h_eq_zero (h : σ.h = 0) {n : ℕ} (hr : σ.r = n + 1) :
    C (σ := σ) (Fin.cast hr.symm (Fin.last n)) =
      (List.ofFn fun j : Fin n ↦ C (σ := σ) (Fin.cast hr.symm j.castSucc)).prod⁻¹ := by
  have hprod : (List.ofFn (C (σ := σ))).prod = 1 := by
    simpa only [List.ofFn_eq_nil_iff.mpr h, List.prod_nil, one_mul] using
      (surface_relation (σ := σ))
  rw [List.ofFn_congr hr, List.ofFn_succ', List.prod_concat] at hprod
  exact eq_inv_of_mul_eq_one_right hprod

/-- In genus zero, the free group on `σ.r - 1` generators surjects onto the signature group
by mapping them to the initial peripheral generators. -/
theorem lift_C_castLE_surjective_of_h_eq_zero (h : σ.h = 0) :
    Function.Surjective (FreeGroup.lift fun j : Fin (σ.r - 1) ↦
      C (σ := σ) (Fin.castLE (Nat.sub_le _ _) j)) := by
  rw [FreeGroup.lift_surjective_iff_closure_range_eq_top, eq_top_iff,
    ← closure_range_generators (σ := σ), Subgroup.closure_le]
  have : IsEmpty (Fin σ.h) := h.symm ▸ inferInstanceAs (IsEmpty (Fin 0))
  simp only [Set.range_eq_empty, Set.empty_union, Set.range_subset_iff]
  intro j
  rcases Nat.eq_zero_or_pos σ.r with hr | hr
  · exact Fin.elim0 (Fin.cast hr j)
  obtain ⟨n, hr⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let K := Subgroup.closure (Set.range fun k : Fin (σ.r - 1) ↦
    C (σ := σ) (Fin.castLE (Nat.sub_le _ _) k))
  have hc (i : Fin n) : C (σ := σ) (Fin.cast hr.symm i.castSucc) ∈ K :=
    Subgroup.subset_closure ⟨Fin.cast (by omega) i, rfl⟩
  have hj (i : Fin (n + 1)) : C (σ := σ) (Fin.cast hr.symm i) ∈ K := by
    refine Fin.lastCases ?_ hc i
    rw [C_last_of_h_eq_zero h hr]
    exact K.inv_mem (K.list_prod_mem (List.forall_mem_ofFn_iff.mpr hc))
  exact Fin.leftInverse_cast hr j ▸ hj (Fin.cast hr j)

end SignatureGroup
end TauCeti
