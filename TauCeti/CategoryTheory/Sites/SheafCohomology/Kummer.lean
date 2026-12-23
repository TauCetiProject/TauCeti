/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.Algebra.Exact.Basic
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Cohomology of a power sequence

For a sheaf with locally surjective multiplication by `n`, the long exact sequence
expresses cohomology of its kernel as an extension of the `n`-torsion subgroup by a quotient.
The boundary embeds the quotient by `n`-th powers (`kummerBoundary_injective`).
The end terms may be presented by other groups, for example units and the Picard group.
See Stacks Project, Section 59.28 (03PK).
-/

public noncomputable section

open CategoryTheory Function

namespace CategoryTheory.Sheaf.H

universe u v w w'

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
  {F G : Sheaf J AddCommGrpCat.{w}}

variable {A B : Type*} [CommGroup A] [CommGroup B] {n : ℕ}
  {f : F ⟶ G} {g : G ⟶ G} {wfg : f ≫ g = 0}

variable (hs : (ShortComplex.mk f g wfg).ShortExact) (hg : g = n • 𝟙 G)
  (hf : f ≫ (n • 𝟙 G) = 0)
  (q : ℕ) (a : A ≃* Multiplicative (H G q))

private def kummerBoundaryAux : A →* Multiplicative (H F (q + 1)) :=
  (AddMonoidHom.toMultiplicative (δ hs q (q + 1) rfl)).comp a.toMonoidHom

private lemma kummerBoundaryAux_comp_symm :
    (kummerBoundaryAux hs q a).comp a.symm.toMonoidHom =
      (MulEquiv.refl _).toMonoidHom.comp
        (AddMonoidHom.toMultiplicative (δ hs q (q + 1) rfl)) := by
  ext
  simp [kummerBoundaryAux]

include hg in
private lemma mulExact_pow_kummerBoundaryAux :
    MulExact (powMonoidHom n) (kummerBoundaryAux hs q a) :=
  MulExact.of_ladder_mulEquiv_of_mulExact a.symm a.symm (MulEquiv.refl _)
    (f₁₂ := AddMonoidHom.toMultiplicative (map g q))
    (by rw [hg]; exact powMonoidHom_comp a.symm.toMonoidHom n)
    (kummerBoundaryAux_comp_symm hs q a) (exact_map_δ hs q (q + 1) rfl).toMultiplicative

/-- The connecting map descends to the quotient by powers. -/
def kummerBoundary : A ⧸ (powMonoidHom n).range →* Multiplicative (H F (q + 1)) :=
  QuotientGroup.lift _ (kummerBoundaryAux hs q a)
    (mulExact_pow_kummerBoundaryAux hs hg q a).monoidHom_ker_eq.ge

@[simp]
lemma kummerBoundary_mk (x : A) :
    kummerBoundary hs hg q a (QuotientGroup.mk x) = .ofAdd (δ hs q (q + 1) rfl (a x).toAdd) := by
  simp only [kummerBoundary, QuotientGroup.lift_mk', kummerBoundaryAux, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, AddMonoidHom.coe_toMultiplicative, Function.comp_apply]

/-- The connecting map is injective on the quotient by `n`-th powers. -/
lemma kummerBoundary_injective : Function.Injective (kummerBoundary hs hg q a) := by
  rw [kummerBoundary, QuotientGroup.injective_lift_iff]
  exact (mulExact_pow_kummerBoundaryAux hs hg q a).monoidHom_ker_eq.symm

private lemma kummerBoundary_range :
    (kummerBoundary hs hg q a).range = (kummerBoundaryAux hs q a).range := by
  rw [← MonoidHom.range_comp_of_surjective _ _ (QuotientGroup.mk'_surjective _),
    kummerBoundary, QuotientGroup.lift_comp_mk']

variable (b : B ≃* Multiplicative (H G q))

private def kummerProjAux : Multiplicative (H F q) →* B :=
  b.symm.toMonoidHom.comp (AddMonoidHom.toMultiplicative (map f q))

include hs hg in
private lemma mulExact_kummerProjAux_pow :
    MulExact (kummerProjAux (f := f) q b) (powMonoidHom n) := by
  subst g
  exact MulExact.of_ladder_mulEquiv_of_mulExact (MulEquiv.refl _) b.symm b.symm
    (f₁₂ := AddMonoidHom.toMultiplicative (map f q))
    (MonoidHom.comp_id (kummerProjAux (f := f) q b))
    (powMonoidHom_comp b.symm.toMonoidHom n)
    (exact_map_map hs q).toMultiplicative

include hf in
private lemma kummerProjAux_mem_ker (x : Multiplicative (H F q)) :
    kummerProjAux (f := f) q b x ∈ (powMonoidHom n).ker := by
  rw [MonoidHom.mem_ker, kummerProjAux, ← MonoidHom.comp_apply, ← MonoidHom.comp_assoc,
    powMonoidHom_comp]
  simp only [MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
    toAdd_ofAdd, ← map_comp_apply, hf]
  simp [map_apply]

/-- A map annihilated by multiplication by `n` induces a map into `n`-torsion in every degree. -/
def kummerProj : Multiplicative (H F q) →* (powMonoidHom (α := B) n).ker :=
  (kummerProjAux (f := f) q b).codRestrict _ (kummerProjAux_mem_ker hf q b)

@[simp]
lemma apply_kummerProj (y : Multiplicative (H F q)) :
    b (kummerProj hf q b y) = .ofAdd (map f q y.toAdd) := by
  simp only [kummerProj, MonoidHom.codRestrict_apply, kummerProjAux,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
    AddMonoidHom.coe_toMultiplicative, Function.comp_apply]

include hs in
/-- When multiplication by `n` is locally surjective, the projection from cohomology of its
kernel is onto the `n`-torsion in every degree, including degree zero. -/
lemma kummerProj_surjective :
    Surjective (kummerProj (f := f) (n := n) (hg ▸ wfg) q b) := by
  have hr := mulExact_kummerProjAux_pow hs hg q b
  rw [kummerProj]
  -- The underlying function of MonoidHom.codRestrict is Set.codRestrict.
  exact (Set.surjective_codRestrict (f := kummerProjAux (f := f) q b)
    (s := (powMonoidHom (α := B) n).ker) hr.apply_apply_eq_one).mpr
      (Set.ext fun y ↦ (hr y).symm)

/-- Cohomology of the kernel of a power map sits in a short exact sequence
between the quotient by powers and the torsion subgroup. -/
theorem kummer_sequence (b : B ≃* Multiplicative (H G (q + 1))) :
    Function.Injective (kummerBoundary hs hg q a) ∧
      MulExact (kummerBoundary hs hg q a) (kummerProj (f := f) (n := n) (hg ▸ wfg) (q + 1) b) ∧
      Surjective (kummerProj (f := f) (n := n) (hg ▸ wfg) (q + 1) b) := by
  have hm : MulExact (kummerBoundaryAux hs q a) (kummerProjAux (f := f) (q + 1) b) :=
    MulExact.of_ladder_mulEquiv_of_mulExact a.symm (MulEquiv.refl _) b.symm
      (f₂₃ := AddMonoidHom.toMultiplicative (map f (q + 1)))
      (kummerBoundaryAux_comp_symm hs q a) (MonoidHom.comp_id (kummerProjAux (f := f) (q + 1) b))
      (exact_δ_map hs q (q + 1) rfl).toMultiplicative
  refine ⟨kummerBoundary_injective hs hg q a, ?_, kummerProj_surjective hs hg (q + 1) b⟩
  rw [MonoidHom.mulExact_iff, kummerBoundary_range, kummerProj,
    MonoidHom.ker_codRestrict, hm.monoidHom_ker_eq]

end CategoryTheory.Sheaf.H
