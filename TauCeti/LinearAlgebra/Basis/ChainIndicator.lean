/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Preorder.Chain
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Preorder.Finite
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.Triangular

/-!
# Bases containing the indicators of a chain

For a chain of sets in a finite ground set `E`, choose one pivot in each successive
set difference. Replacing the coordinate vector at each pivot by the corresponding
indicator is unitriangular. The pivots can avoid a prescribed strict lower bound `I`,
so all the coordinate vectors in `I` survive. Adjoining `E` to the chain and then
dropping its pivot gives a basis modulo constant functions.

This is the lattice calculation for the cones of Adiprasito, Huh and Katz,
*Hodge theory for combinatorial geometries*, §§2–3. The same indices work over
both the integers and the reals.
-/

public section

open Set Module Submodule Function

universe v

variable {α : Type*} {C : Set (Set α)} {I E : Set α}

/-- Choose distinct representatives outside `I` for a finite chain strictly above `I`.
The representative of `F` first appears at `F` in the chain. -/
theorem IsChain.exists_embedding_mem_iff_subset (hC : IsChain (· ⊆ ·) C) (hfin : C.Finite)
    (hI : ∀ F ∈ C, I ⊂ F) :
    ∃ p : C ↪ α, (∀ F, p F ∉ I) ∧ ∀ F G : C, p F ∈ G.val ↔ F.val ⊆ G.val := by
  have hD := hC.insert (a := I) fun F hF _ ↦ Or.inl (hI F hF).1
  have step (F : C) : ∃ x ∉ I, ∀ G : C, x ∈ G.val ↔ F.val ⊆ G.val := by
    -- Find the last set before `F`, including `I` as a possible predecessor.
    let D := {G ∈ insert I C | G ⊂ F.val}
    have hID : I ∈ D := ⟨mem_insert .., hI _ F.property⟩
    obtain ⟨A, hA, hmax⟩ := ((hfin.insert I).sep (· ⊂ F.val)).exists_maximal ⟨I, hID⟩
    have htop (G : Set α) (hG : G ∈ D) : G ⊆ A :=
      (hD.total hG.1 hA.1).elim id (hmax hG)
    obtain ⟨x, hx, hxA⟩ := exists_of_ssubset hA.2
    refine ⟨x, fun hi ↦ hxA (htop I hID hi), fun G ↦ ⟨fun hg ↦ ?_, fun h ↦ h hx⟩⟩
    by_contra hn
    have hGF := (hC.total F.property G.property).resolve_left hn
    exact hxA (htop G ⟨mem_insert_of_mem _ G.property, hGF, hn⟩ hg)
  choose p hpI hp using step
  have hinj : Injective p := by
    intro F G he
    have hself (A : C) := (hp A A).2 Subset.rfl
    exact Subtype.ext (Subset.antisymm ((hp F G).1 (he.symm ▸ hself G))
      ((hp G F).1 (he ▸ hself F)))
  exact ⟨⟨p, hinj⟩, hpI, hp⟩

/-- At each pivot `p F` replace the coordinate vector by the indicator of `F` on `E`.
If the pivots record inclusion by membership, the resulting family has determinant one. -/
theorem Function.Embedding.det_extend_indicator [Fintype E] [DecidableEq E] (p : C ↪ E)
    (hp : ∀ F G : C, (p F).val ∈ G.val ↔ F.val ⊆ G.val) (R : Type*) [CommRing R] :
    (Pi.basisFun R E).det (extend p (fun F ↦ (Subtype.val ⁻¹' F.val).indicator 1)
      (Pi.basisFun R E)) = 1 := by
  let rank := extend p Subtype.val (fun _ ↦ (∅ : Set α))
  rw [Basis.det_eq_prod_of_sub_smul_mem_span_image_apply_lt _ rank (c := fun _ ↦ 1),
    Finset.prod_const_one]
  intro i
  rw [one_smul]
  by_cases hi : ∃ F, p F = i
  · obtain ⟨F, rfl⟩ := hi
    rw [p.injective.extend_apply, Basis.mem_span_image_iff_repr_eq_zero]
    intro j hj
    rw [Pi.basisFun_repr, Pi.sub_apply, Pi.basisFun_apply, sub_eq_zero]
    by_cases h : j = p F
    · subst j
      simp [indicator_of_mem, (hp F F).2 Subset.rfl]
    rw [Pi.single_eq_of_ne h]
    apply indicator_of_notMem
    intro hjF
    apply hj
    simp only [mem_ofPred_eq, rank, p.injective.extend_apply]
    by_cases hjp : ∃ G, p G = j
    · obtain ⟨G, rfl⟩ := hjp
      rw [p.injective.extend_apply]
      exact lt_of_le_of_ne ((hp G F).1 hjF) (fun he ↦ h (congrArg p (Subtype.ext he)))
    · rw [extend_apply' _ _ _ hjp]
      exact empty_ssubset.mpr ⟨_, hjF⟩
  · rw [extend_apply' _ _ _ hi, sub_self]
    exact zero_mem _

/-- The indicators of a chain strictly above `I` extend to a basis of functions on `E`.
Each pivot first appears in its own set, and nonpivot indices (including all indices
in `I`) retain their singleton indicators. -/
theorem IsChain.exists_basis_indicator (hC : IsChain (· ⊆ ·) C) (hE : E.Finite)
    (hsub : ∀ F ∈ C, F ⊆ E) (hI : ∀ F ∈ C, I ⊂ F) :
    ∃ p : C ↪ E, (∀ F, (p F).val ∉ I) ∧ (∀ F G : C, (p F).val ∈ G.val ↔ F.val ⊆ G.val) ∧
      ∀ (R : Type v) [CommRing R], ∃ b : Basis E R (E → R),
        (∀ F, b (p F) = (Subtype.val ⁻¹' F.val).indicator 1) ∧
        ∀ i ∉ range p, b i = ({i} : Set E).indicator 1 := by
  classical
  let := hE.fintype
  obtain ⟨q, hqI, hq⟩ := hC.exists_embedding_mem_iff_subset (hE.powerset.subset hsub) hI
  let p : C ↪ E := q.codRestrict E fun F ↦ hsub _ F.property ((hq F F).2 Subset.rfl)
  refine ⟨p, hqI, hq, fun R _ ↦ ?_⟩
  obtain ⟨hli, hsp⟩ := (Pi.basisFun R E).is_basis_iff_det.mpr
    (p.det_extend_indicator hq R ▸ isUnit_one)
  refine ⟨Basis.mk hli hsp.ge, ?_, ?_⟩
  · intro F
    rw [Basis.coe_mk, p.injective.extend_apply]
  · intro i hi
    rw [Basis.coe_mk, extend_apply' _ _ _ hi]
    simp [Pi.basisFun_apply]

/-- The indicators of a chain strictly between `I` and `E`, together with the coordinate
vectors of `I`, extend to a basis modulo constants. The omitted index `t` lies outside
`I` and every set of the chain. The same indexing works over every commutative ring. -/
theorem IsChain.exists_basis_quotient_indicator (hC : IsChain (· ⊆ ·) C) (hE : E.Finite)
    (hIE : I ⊂ E) (hsub : ∀ F ∈ C, I ⊂ F ∧ F ⊂ E) :
    ∃ (t : E) (r : (↥I ⊕ ↥C) ↪ ↥({t}ᶜ : Set E)),
      t.val ∉ I ∧ (∀ F ∈ C, t.val ∉ F) ∧ ∀ (R : Type v) [CommRing R],
      ∃ b : Basis ↥({t}ᶜ : Set E) R ((E → R) ⧸ R ∙ (1 : E → R)),
        (∀ i : I, b (r (.inl i)) =
          Submodule.Quotient.mk (({inclusion hIE.1 i} : Set E).indicator 1)) ∧
        ∀ F : C, b (r (.inr F)) = Submodule.Quotient.mk ((Subtype.val ⁻¹' F.val).indicator 1) := by
  have hD := hC.insert (a := E) fun F hF _ ↦ Or.inr (hsub F hF).2.1
  obtain ⟨p, hpI, hp, hb⟩ := hD.exists_basis_indicator hE
    (forall_mem_insert.mpr ⟨Subset.rfl, fun F hF ↦ (hsub F hF).2.1⟩)
    (forall_mem_insert.mpr ⟨hIE, fun F hF ↦ (hsub F hF).1⟩)
  let top : ↥(insert E C) := ⟨E, mem_insert ..⟩
  let t := p top
  have ha (i : I) (F : ↥(insert E C)) : inclusion hIE.1 i ≠ p F :=
    fun he ↦ hpI F (by rw [← he]; exact i.property)
  let a : I → ↥({t}ᶜ : Set E) := fun i ↦ ⟨inclusion hIE.1 i, ha i top⟩
  let j := inclusion (subset_insert E C)
  have hd (F : C) : p (j F) ≠ t :=
    fun he ↦ (hsub F F.property).2.ne (congrArg Subtype.val (p.injective he))
  let d : C → ↥({t}ᶜ : Set E) := fun F ↦ ⟨p (j F), hd F⟩
  have hr : Injective (Sum.elim a d) := by
    refine Sum.elim_injective.mpr ⟨fun _ _ h ↦ inclusion_injective hIE.1 (congrArg Subtype.val h),
      fun _ _ h ↦ inclusion_injective (subset_insert E C) (p.injective (congrArg Subtype.val h)),
      fun i F h ↦ ha i (j F) (congrArg Subtype.val h)⟩
  refine ⟨t, ⟨_, hr⟩, hpI top, fun F hF ht ↦ (hsub F hF).2.2 ((hp top (j ⟨F, hF⟩)).1 ht),
    fun R _ ↦ ?_⟩
  obtain ⟨b, hbp, hbn⟩ := hb R
  have ht : b t = 1 := by
    rw [hbp top]
    ext i
    rw [indicator_of_mem]
    exact i.property
  -- Transport the basis on the complementary span to the quotient by the top vector.
  let S := ({t}ᶜ : Set E)
  have hc : IsCompl (R ∙ (1 : E → R)) (span R (range (b ∘ (Subtype.val : S → E)))) := by
    simpa only [range_comp, Subtype.range_coe, image_singleton, ht, S] using
      b.linearIndependent.isCompl_span_image b.span_eq (isCompl_compl (x := {t}))
  let c := (Basis.span (b.linearIndependent.comp _ Subtype.val_injective)).map
    (quotientEquivOfIsCompl _ _ hc).symm
  have hc' (i : S) : c i = Submodule.Quotient.mk (b i.val) := by
    simp [c, quotientEquivOfIsCompl_symm_apply]
  refine ⟨c, fun i ↦ ?_, fun F ↦ ?_⟩
  · exact (hc' (a i)).trans (congrArg Submodule.Quotient.mk (hbn _ fun ⟨G, hG⟩ ↦ ha i G hG.symm))
  · exact (hc' (d F)).trans (congrArg Submodule.Quotient.mk (hbp (j F)))
