/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Coslice

/-!
# Splitting off the least element of a poset

The nerve of a poset with a least element is the simplicial cone on the
complement of that element. In an interval poset ordered by reverse inclusion,
this separates the full interval from all the proper subintervals.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.nerveCone

variable {P : Type u} [PartialOrder P] {b : P}

/-- Cone over an arbitrary diagram in the nerve of a poset with least element. -/
noncomputable def extend {K : SSet.{u}} (f : K ⟶ nerve P) (hb : IsBot b) :
    join Δ[0] K ⟶ nerve P :=
  let p : Δ[0] ⟶ nerve P := const (nerveEquiv.symm b)
  let g : K _⦋0⦌ → upperBounds (Set.range fun k : Δ[0] _⦋0⦌ ↦ nerveEquiv (p.app _ k)) :=
    fun a ↦ ⟨nerveEquiv (f.app _ a), by
      rintro _ ⟨k, rfl⟩
      change nerveEquiv (nerveEquiv.symm b) ≤ _
      rw [Equiv.apply_symm_apply]
      exact hb _⟩
  (coslice.homEquiv (nerve.homOfVertex g (fun _ _ e ↦ nerve.le_of_edge f e) ≫
    (nerve.upperBoundsCosliceIso p).hom)).val

@[reassoc (attr := simp)]
lemma inl_extend {K : SSet.{u}} (f : K ⟶ nerve P) (hb : IsBot b) :
    join.inl Δ[0] K ≫ extend f hb = const (nerveEquiv.symm b) :=
  by unfold extend; exact (coslice.homEquiv _).property

@[reassoc (attr := simp)]
lemma inr_extend {K : SSet.{u}} (f : K ⟶ nerve P) (hb : IsBot b) :
    join.inr Δ[0] K ≫ extend f hb = f := by
  unfold extend
  dsimp only
  rw [← coslice.comp_π]
  refine nerve.hom_ext_of_preorder fun x ↦ ?_
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    ← nerve.nerveEquiv_upperBoundsCosliceIso_inv_app_coe,
    ← types_comp_apply, ← NatTrans.comp_app, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    nerve.nerveEquiv_homOfVertex_app]

open Classical in
/-- The cut between the least vertex and all other vertices. -/
noncomputable def cut (hb : IsBot b) : nerve P ⟶ Δ[1] :=
  nerve.toStdSimplex (show Monotone (fun x : P ↦ if x = b then (0 : Fin 2) else 1) from by
    intro x y h
    dsimp only
    split
    · exact Fin.zero_le _
    · split
      · subst y
        exact False.elim (by rename_i hx; exact hx (le_antisymm h (hb x)))
      · exact le_rfl).functor

/-- The full subcomplex on the remaining vertices. -/
noncomputable def base (hb : IsBot b) : (nerve P).Subcomplex := joinFiber (cut hb) 1

lemma mem_base {n : ℕ} (s : (nerve P) _⦋n⦌) (hb : IsBot b) :
    s ∈ (base hb).obj _ ↔ ∀ j, s.obj j ≠ b := by
  classical
  rw [base, mem_joinFiber_iff]
  refine forall_congr' fun j ↦ ?_
  rw [cut, nerve.toStdSimplex_app_apply]
  change (if s.obj j = b then (0 : Fin 2) else 1) = 1 ↔ _
  split <;> simp_all

/-- The least vertex is the entire other fibre. -/
lemma zero_ι (hb : IsBot b) :
    (joinFiber (cut hb) 0).ι = const (nerveEquiv.symm b) := by
  classical
  refine nerve.hom_ext_of_preorder fun x ↦ ?_
  have h (y : (nerve P) _⦋0⦌) (hy : y ∈ (joinFiber (cut hb) 0).obj _) : y.obj 0 = b := by
    have he := (mem_joinFiber_iff (cut hb) 0 y).mp hy 0
    rw [cut, nerve.toStdSimplex_app_apply] at he
    change (if y.obj 0 = b then (0 : Fin 2) else 1) = 0 at he
    split at he <;> simp_all
  exact (h x.val x.property).trans (Equiv.apply_symm_apply nerveEquiv b).symm

/-- Split the nerve into its apex and base. -/
noncomputable def splitData (hb : IsBot b) : JoinData (nerve P) Δ[0] (base hb : SSet) :=
  ⟨cut hb, stdSimplex.isTerminalObj₀.from _, 𝟙 _⟩

lemma base_split (hb : IsBot b) :
    (base hb).ι ≫ join.homEquiv.symm (splitData hb) = join.inr _ _ := by
  exact (join.joinFiber_one_ι_comp_homEquiv_symm (splitData hb)).trans (Category.id_comp _)

lemma zero_split (hb : IsBot b) :
    (const (nerveEquiv.symm b) : Δ[0] ⟶ nerve P) ≫ join.homEquiv.symm (splitData hb) =
      join.inl _ _ := by
  have h : join.homEquiv.symm (splitData hb) ≫ join.π _ _ = cut hb := by
    rw [← join.homEquiv_p, Equiv.apply_symm_apply]
    rfl
  have he : (const (nerveEquiv.symm b) : Δ[0] ⟶ nerve P) ≫ cut hb =
      const (stdSimplex.const 1 0 (op ⦋0⦌)) := by
    erw [const_comp]
    congr 1
    refine stdSimplex.ext _ _ fun i ↦ ?_
    erw [cut, nerve.toStdSimplex_app_apply]
    classical
    change (if b = b then (0 : Fin 2) else 1) = 0
    simp
  refine (join.eq_from_comp_inl ?_).trans ?_
  · rw [Category.assoc, h, he]
  · exact (congrArg (fun f ↦ f ≫ join.inl Δ[0] (base hb : SSet))
      (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)

/-- Canonical cone decomposition at a least element. -/
noncomputable def iso (hb : IsBot b) : join Δ[0] (base hb : SSet) ≅ nerve P where
  hom := extend (base hb).ι hb
  inv := join.homEquiv.symm (splitData hb)
  hom_inv_id := by
    symm
    apply join.hom_ext_of_comp_π (by simp)
    · rw [Category.comp_id, inl_extend_assoc, zero_split]
    · rw [Category.comp_id, inr_extend_assoc, base_split]
  inv_hom_id := by
    refine nerve.hom_ext_of_preorder fun x ↦ ?_
    by_cases hx : x ∈ (joinFiber (cut hb) 0).obj _
    · have he := (join.joinFiber_zero_ι_comp_homEquiv_symm (splitData hb))
      have h : (joinFiber (cut hb) 0).ι ≫ join.homEquiv.symm (splitData hb) ≫
          extend (base hb).ι hb = (joinFiber (cut hb) 0).ι ≫ 𝟙 _ := by
        erw [← Category.assoc, he, Category.assoc, inl_extend, comp_const, Category.comp_id]
        exact (zero_ι hb).symm
      exact congrArg (fun f ↦ nerveEquiv (f.app _ ⟨x, hx⟩)) h
    · have hx' : x ∈ (base hb).obj _ := (notMem_joinFiber_zero_iff_mem_one _).mp hx
      have h : (base hb).ι ≫ join.homEquiv.symm (splitData hb) ≫
          extend (base hb).ι hb = (base hb).ι ≫ 𝟙 _ := by
        rw [← Category.assoc, base_split, inr_extend, Category.comp_id]
      exact congrArg (fun f ↦ nerveEquiv (f.app _ ⟨x, hx'⟩)) h

@[reassoc (attr := simp)]
lemma inl_iso_hom (hb : IsBot b) :
    join.inl _ _ ≫ (iso hb).hom = const (nerveEquiv.symm b) := inl_extend _ hb

@[reassoc (attr := simp)]
lemma inr_iso_hom (hb : IsBot b) :
    join.inr _ _ ≫ (iso hb).hom = (base hb).ι := inr_extend _ hb

@[reassoc (attr := simp)]
lemma map_extend {K L : SSet.{u}} (f : L ⟶ nerve P) (hb : IsBot b) (g : K ⟶ L) :
    join.map (𝟙 Δ[0]) g ≫ extend f hb = extend (g ≫ f) hb := by
  exact nerve.join_hom_ext_of_preorder (by simp) (by simp)

@[reassoc (attr := simp)]
lemma map_iso_hom {K : SSet.{u}} (hb : IsBot b) (g : K ⟶ (base hb : SSet)) :
    join.map (𝟙 Δ[0]) g ≫ (iso hb).hom = extend (g ≫ (base hb).ι) hb :=
  map_extend _ _ _

end SSet.nerveCone
