/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.Basic
public import TauCeti.LinearAlgebra.Submodule.Section.Iterated
public import TauCeti.Order.ModularLattice.Compatible
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Iterated graded pieces of several filtrations

Let `F`, `G` and `H` be increasing filtrations of a module `M` by submodules. A second filtration
`G` induces a filtration on each graded piece `gr^F_p M = F_p / F_{p-1}`,
`TauCeti.GradedPiece.inducedFiltration F G p`, whose step `w` is the image of `F_p ∩ G_w`; it is
the image `Submodule.Section.imageInFactor` of `G_w` in the factor of the section
`F_{p-1} ≤ F_p`. Its graded pieces are the iterated graded pieces `gr^G_w gr^F_p M`. A mixed Hodge
module carries the Hodge, weight and Kashiwara–Malgrange filtrations at once, and its theory
passes between their iterated graded pieces taken in any order. The identifications here are
stated for increasing `ℤ`-indexed filtrations, with `gr_p = F_p / F_{p-1}`. A decreasing
`ℤ`-indexed filtration such as the Hodge filtration `F^p` is made increasing by `F_p = F^{-p}`;
the Kashiwara–Malgrange filtration, indexed by `ℚ`, is covered only after its discrete jumps are
reindexed by `ℤ`.

* `TauCeti.GradedPiece.gradedPieceInducedFiltrationEquiv`: by Zassenhaus' lemma
  (`Submodule.Section.pairEquivInduced`),
  `gr^G_w gr^F_p M ≅ (F_p ∩ G_w) / (F_{p-1} ∩ G_w + F_p ∩ G_{w-1})`, the class of the class of
  `x ∈ F_p ∩ G_w` going to the class of `x`.
* `TauCeti.GradedPiece.gradedPieceInducedFiltrationComm`: the right side is symmetric, so
  `gr^G_w gr^F_p M ≅ gr^F_p gr^G_w M`. This *interchange isomorphism* is the identity on
  representatives, and its inverse is the interchange isomorphism the other way round
  (`TauCeti.GradedPiece.gradedPieceInducedFiltrationComm_symm`).
* `TauCeti.GradedPiece.gradedPieceInducedFiltrationInducedFiltrationEquiv`: for three
  filtrations whose steps `F_p, F_{p-1}, G_w, G_{w-1}, H_v, H_{v-1}` together form a compatible
  family (`TauCeti.IsLatticeCompatible`), the iterated graded piece `gr^H_v gr^G_w gr^F_p M` is
  `(F_p ∩ G_w ∩ H_v) / (F_{p-1} ∩ G_w ∩ H_v + F_p ∩ G_{w-1} ∩ H_v + F_p ∩ G_w ∩ H_{v-1})`.
* `TauCeti.GradedPiece.gradedPieceInducedFiltrationInducedFiltrationComm`: this subquotient is
  symmetric in the three filtrations, which gives the interchange isomorphism
  `gr^H_v gr^G_w gr^F_p M ≅ gr^H_v gr^F_p gr^G_w M`, the identity on representatives. The
  interchange `gr^H_v gr^G_w gr^F_p M ≅ gr^G_w gr^H_v gr^F_p M` is the two-filtration
  interchange isomorphism for the filtrations induced on `gr^F_p M` and needs no compatibility.
  These two transpositions connect the iterated graded pieces taken in any of the six orders.

Two filtrations need no hypothesis beyond monotonicity: that case is Zassenhaus' lemma
(`Submodule.Section.pairEquivInduced`), which needs no compatibility. Three need compatibility:
in a plane with three distinct lines `L₀`, `L₁`, `L₂`, take `F_p = M`, `F_{p-1} = L₀`,
`G_w = L₁`, `H_v = L₂` and the previous steps of `G` and `H` zero. Then
`gr^H_v gr^G_w gr^F_p M` is the line `M / L₀`, whereas `F_p ∩ G_w ∩ H_v = 0`. For compatible
steps, the induced steps of `G` and `H` on `gr^F_p M` meet in the image of `G_w ∩ H_v`
(`TauCeti.GradedPiece.inducedFiltration_inf_inducedFiltration`).

## References

* H. Zassenhaus, *Zum Satz von Jordan–Hölder–Schreier*, Abh. Math. Sem. Univ. Hamburg 10
  (1934), 106–108.
* M. Saito, *Modules de Hodge polarisables*, Publ. Res. Inst. Math. Sci. 24 (1988), 849–995,
  §1.1 and Remark 1.2.15.
* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), 5–57, §1.1.
-/

public section

open Submodule

namespace TauCeti

namespace GradedPiece

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {F G H : ℤ → Submodule R M}

/-- The filtration induced by a filtration `G` on the graded piece `gr^F_p M = F_p / F_{p-1}` of a
filtration `F`: its step `w` is the image of `F_p ∩ G_w`. For increasing `F` this is the image
`Submodule.Section.imageInFactor` of `G_w` in the factor of the section `F_{p-1} ≤ F_p`
(`TauCeti.GradedPiece.inducedFiltration_eq_imageInFactor`). -/
def inducedFiltration (F G : ℤ → Submodule R M) (p w : ℤ) : Submodule R (GradedPiece F p) :=
  ((G w).comap (F p).subtype).map ((F (p - 1)).comap (F p).subtype).mkQ

/-- The step `w` of the filtration induced by `G` on `gr^F_p M` is the image of `G_w` in the
subquotient `F_p / F_{p-1}`. -/
theorem inducedFiltration_def (F G : ℤ → Submodule R M) (p w : ℤ) :
    inducedFiltration F G p w =
      ((G w).comap (F p).subtype).map ((F (p - 1)).comap (F p).subtype).mkQ :=
  (rfl)

/-- The section `F_{p-1} ≤ F_p` of an increasing filtration `F`, whose factor is the graded piece
`gr^F_p M`. -/
abbrev stepSection (hF : Monotone F) (p : ℤ) : Section R M :=
  ⟨(F (p - 1), F p), hF (by omega)⟩

/-- For an increasing filtration `F`, the step `w` of the filtration induced by `G` on `gr^F_p M`
is the image of `G_w` in the factor of the section `F_{p-1} ≤ F_p`. -/
theorem inducedFiltration_eq_imageInFactor (hF : Monotone F) (G : ℤ → Submodule R M) (p w : ℤ) :
    inducedFiltration F G p w = (stepSection hF p).imageInFactor (G w) :=
  (inducedFiltration_def F G p w).trans
    (Section.imageInFactor_apply (stepSection hF p) (G w)).symm

/-- The class of `x ∈ F_p` lies in the step `w` of the filtration induced by `G` on `gr^F_p M`
exactly when `x ∈ F_p ∩ G_w + F_{p-1}`. -/
@[simp]
theorem mk_mem_inducedFiltration_iff {p w : ℤ} (x : F p) :
    (Submodule.Quotient.mk x : GradedPiece F p) ∈ inducedFiltration F G p w ↔
      (x : M) ∈ F p ⊓ G w ⊔ F (p - 1) :=
  mk_mem_map_mkQ_comap_subtype_iff x

/-- The filtration induced by an increasing filtration is increasing. -/
theorem monotone_inducedFiltration (hG : Monotone G) (p : ℤ) :
    Monotone (inducedFiltration F G p) :=
  fun _ _ h ↦ map_mono (comap_mono (hG h))

/-- **Iterated graded pieces of two filtrations.** For increasing filtrations `F` and `G`, the
graded piece `gr^G_w gr^F_p M` of the filtration induced by `G` on `gr^F_p M` is the subquotient
`(F_p ∩ G_w) / (F_{p-1} ∩ G_w + F_p ∩ G_{w-1})` of `M`, by Zassenhaus' lemma
`Submodule.Section.pairEquivInduced`. -/
noncomputable def gradedPieceInducedFiltrationEquiv (hF : Monotone F) (hG : Monotone G)
    (p w : ℤ) :
    GradedPiece (inducedFiltration F G p) w ≃ₗ[R]
      (F p ⊓ G w).Subquotient (F (p - 1) ⊓ G w ⊔ F p ⊓ G (w - 1)) :=
  -- The source is the factor of the section induced by `G_{w-1} ≤ G_w` on the factor of
  -- `F_{p-1} ≤ F_p`, and the target is the factor of the paired section.
  subquotientEquivOfEq _ _ _ _
      ((inducedFiltration_eq_imageInFactor hF G p (w - 1)).trans
        (Section.induced_fst (stepSection hF p) (stepSection hG w)).symm)
      ((inducedFiltration_eq_imageInFactor hF G p w).trans
        (Section.induced_snd (stepSection hF p) (stepSection hG w)).symm) ≪≫ₗ
    ((stepSection hF p).pairEquivInduced (stepSection hG w)).symm ≪≫ₗ
    subquotientEquivOfEq _ _ _ _ (by rw [Section.pair_fst]; exact sup_comm _ _)
      (Section.pair_snd _ _)

/-- The identification `gr^G_w gr^F_p M ≅ (F_p ∩ G_w) / (F_{p-1} ∩ G_w + F_p ∩ G_{w-1})` sends
the class of the class of `x ∈ F_p ∩ G_w` to the class of `x`. -/
@[simp]
theorem gradedPieceInducedFiltrationEquiv_mk (hF : Monotone F) (hG : Monotone G) {p w : ℤ}
    (x : F p) (hx : (Submodule.Quotient.mk x : GradedPiece F p) ∈ inducedFiltration F G p w)
    (hxG : (x : M) ∈ G w) :
    gradedPieceInducedFiltrationEquiv hF hG p w
        (Submodule.Quotient.mk ⟨Submodule.Quotient.mk x, hx⟩) =
      Submodule.Quotient.mk ⟨x, x.property, hxG⟩ := by
  rw [gradedPieceInducedFiltrationEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    subquotientEquivOfEq_mk]
  exact (congrArg _ (Section.pairEquivInduced_symm_mk_of_coe_eq (stepSection hF p)
    (stepSection hG w) ⟨x, Section.mem_pair_snd.mpr ⟨x.property, hxG⟩⟩ rfl)).trans
    (subquotientEquivOfEq_mk _ _ _ _ _ _ _)

/-- **The interchange isomorphism** `gr^G_w gr^F_p M ≅ gr^F_p gr^G_w M` of two increasing
filtrations: both iterated graded pieces are `(F_p ∩ G_w) / (F_{p-1} ∩ G_w + F_p ∩ G_{w-1})`. -/
noncomputable def gradedPieceInducedFiltrationComm (hF : Monotone F) (hG : Monotone G)
    (p w : ℤ) :
    GradedPiece (inducedFiltration F G p) w ≃ₗ[R] GradedPiece (inducedFiltration G F w) p :=
  gradedPieceInducedFiltrationEquiv hF hG p w ≪≫ₗ
    subquotientEquivOfEq _ _ _ _ (by rw [sup_comm, inf_comm (F p), inf_comm (F (p - 1))])
      (inf_comm _ _) ≪≫ₗ
    (gradedPieceInducedFiltrationEquiv hG hF w p).symm

/-- The inverse of `gr^G_w gr^F_p M ≅ (F_p ∩ G_w) / (F_{p-1} ∩ G_w + F_p ∩ G_{w-1})` sends the
class of `x ∈ F_p ∩ G_w` to the class of the class of `x`. -/
@[simp]
theorem gradedPieceInducedFiltrationEquiv_symm_mk (hF : Monotone F) (hG : Monotone G) {p w : ℤ}
    (x : ↥(F p ⊓ G w)) :
    (gradedPieceInducedFiltrationEquiv hF hG p w).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk ⟨(x : M), (mem_inf.mp x.property).1⟩,
        (mk_mem_inducedFiltration_iff _).mpr (mem_sup_left x.property)⟩ := by
  rw [LinearEquiv.symm_apply_eq, gradedPieceInducedFiltrationEquiv_mk]
  exact (mem_inf.mp x.property).2

/-- The interchange isomorphism is the identity on representatives: it sends the class of the
class of `x ∈ F_p ∩ G_w` in `gr^G_w gr^F_p M` to the class of the class of `x` in
`gr^F_p gr^G_w M`. -/
@[simp]
theorem gradedPieceInducedFiltrationComm_mk (hF : Monotone F) (hG : Monotone G) {p w : ℤ}
    (x : F p) (hx : (Submodule.Quotient.mk x : GradedPiece F p) ∈ inducedFiltration F G p w)
    (hxG : (x : M) ∈ G w)
    (hx' : (Submodule.Quotient.mk ⟨x, hxG⟩ : GradedPiece G w) ∈ inducedFiltration G F w p) :
    gradedPieceInducedFiltrationComm hF hG p w
        (Submodule.Quotient.mk ⟨Submodule.Quotient.mk x, hx⟩) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk ⟨x, hxG⟩, hx'⟩ := by
  rw [gradedPieceInducedFiltrationComm, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    gradedPieceInducedFiltrationEquiv_mk, subquotientEquivOfEq_mk, LinearEquiv.symm_apply_eq,
    gradedPieceInducedFiltrationEquiv_mk]
  exacts [x.property, hxG]

/-- The inverse of the interchange isomorphism `gr^G_w gr^F_p M ≅ gr^F_p gr^G_w M` is the
interchange isomorphism `gr^F_p gr^G_w M ≅ gr^G_w gr^F_p M`. -/
@[simp]
theorem gradedPieceInducedFiltrationComm_symm (hF : Monotone F) (hG : Monotone G) (p w : ℤ) :
    (gradedPieceInducedFiltrationComm hF hG p w).symm =
      gradedPieceInducedFiltrationComm hG hF w p := by
  rw [gradedPieceInducedFiltrationComm, gradedPieceInducedFiltrationComm, LinearEquiv.trans_symm,
    LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.trans_assoc]
  congr 2
  ext z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp

/-- The meet of two members of a family lies in the lattice generated by the family. -/
private theorem inf_mem_latticeClosure_range {ι : Type*} (A : ι → Submodule R M) (i j : ι) :
    A i ⊓ A j ∈ latticeClosure (Set.range A) :=
  isSublattice_latticeClosure.infClosed (subset_latticeClosure (Set.mem_range_self i))
    (subset_latticeClosure (Set.mem_range_self j))

/-- Compatibility of six steps `A 0, …, A 5` passes to the four steps `A 0, A 1, A i, A j`. -/
private theorem isLatticeCompatible_four_steps {A : Fin 6 → Submodule R M}
    (h : IsLatticeCompatible A) (i j : Fin 6) : IsLatticeCompatible ![A 0, A 1, A i, A j] :=
  h.mono (Set.range_subset_iff.mpr fun k ↦ by
    fin_cases k <;> exact subset_latticeClosure (Set.mem_range_self _))

/-- Compatibility of the steps `F_p, F_{p-1}, G_w, G_{w-1}, H_v, H_{v-1}` does not depend on the
order in which `F` and `G` are listed. -/
private theorem isLatticeCompatible_swap_steps {p w v : ℤ}
    (h : IsLatticeCompatible ![F p, F (p - 1), G w, G (w - 1), H v, H (v - 1)]) :
    IsLatticeCompatible ![G w, G (w - 1), F p, F (p - 1), H v, H (v - 1)] :=
  h.mono <| Set.range_subset_iff.mpr fun k ↦ subset_latticeClosure <| by
    fin_cases k
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]

/-- The section `G_{w-1} ∩ H_v + G_w ∩ H_{v-1} ≤ G_w ∩ H_v` of increasing filtrations `G` and `H`.
-/
private abbrev meetStepSection (hG : Monotone G) (hH : Monotone H) (w v : ℤ) : Section R M :=
  ⟨(G (w - 1) ⊓ H v ⊔ G w ⊓ H (v - 1), G w ⊓ H v),
    sup_le (inf_le_inf_right _ (hG (by omega))) (inf_le_inf_left _ (hH (by omega)))⟩

/-- For compatible steps `F_p`, `F_{p-1}`, `G_w` and `H_v`, the steps `w` and `v` of the
filtrations induced by `G` and `H` on `gr^F_p M` meet in the image of `G_w ∩ H_v`. -/
theorem inducedFiltration_inf_inducedFiltration {p w v : ℤ}
    (h : IsLatticeCompatible ![F p, F (p - 1), G w, H v]) :
    inducedFiltration F G p w ⊓ inducedFiltration F H p v =
      ((G w ⊓ H v).comap (F p).subtype).map ((F (p - 1)).comap (F p).subtype).mkQ := by
  -- In the generated lattice, `(F_p ∩ G_w + F_{p-1}) ∩ (F_p ∩ H_v + F_{p-1})` is
  -- `F_p ∩ G_w ∩ H_v + F_{p-1}`.
  have hdistrib : (F p ⊓ G w ⊔ F (p - 1)) ⊓ (F p ⊓ H v ⊔ F (p - 1)) =
      F p ⊓ (G w ⊓ H v) ⊔ F (p - 1) := by
    rw [sup_comm, sup_comm _ (F (p - 1)), sup_comm _ (F (p - 1)),
      ← h.sup_inf_left (a := F (p - 1)) (b := F p ⊓ G w) (c := F p ⊓ H v)
        (subset_latticeClosure (Set.mem_range_self 1)) (inf_mem_latticeClosure_range _ 0 2)
        (inf_mem_latticeClosure_range _ 0 3), ← inf_inf_distrib_left]
  ext z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [mem_inf, mk_mem_inducedFiltration_iff, mk_mem_inducedFiltration_iff,
    mk_mem_map_mkQ_comap_subtype_iff, ← mem_inf, hdistrib]

/-- **Iterated graded pieces of three compatible filtrations.** Let `F`, `G` and `H` be
increasing filtrations whose steps `F_p, F_{p-1}, G_w, G_{w-1}, H_v, H_{v-1}` together form a
compatible family (`TauCeti.IsLatticeCompatible`). The iterated graded piece
`gr^H_v gr^G_w gr^F_p M`, the graded piece of the filtration induced by `H` on `gr^G_w gr^F_p M`,
is the subquotient
`(F_p ∩ G_w ∩ H_v) / (F_{p-1} ∩ G_w ∩ H_v + F_p ∩ G_{w-1} ∩ H_v + F_p ∩ G_w ∩ H_{v-1})` of `M`,
which is symmetric in the three filtrations. -/
noncomputable def gradedPieceInducedFiltrationInducedFiltrationEquiv (hF : Monotone F)
    (hG : Monotone G) (hH : Monotone H) {p w v : ℤ}
    (h : IsLatticeCompatible ![F p, F (p - 1), G w, G (w - 1), H v, H (v - 1)]) :
    GradedPiece (inducedFiltration (inducedFiltration F G p) (inducedFiltration F H p) w) v ≃ₗ[R]
      (F p ⊓ G w ⊓ H v).Subquotient
        (F (p - 1) ⊓ G w ⊓ H v ⊔ F p ⊓ G (w - 1) ⊓ H v ⊔ F p ⊓ G w ⊓ H (v - 1)) :=
  -- `F_p` distributes over the join of `G_{w-1} ∩ H_v` and `G_w ∩ H_{v-1}`.
  have hsup : F p ⊓ (G (w - 1) ⊓ H v ⊔ G w ⊓ H (v - 1)) =
      F p ⊓ (G (w - 1) ⊓ H v) ⊔ F p ⊓ (G w ⊓ H (v - 1)) :=
    h.inf_sup_left (subset_latticeClosure (Set.mem_range_self 0))
      (inf_mem_latticeClosure_range _ 3 4) (inf_mem_latticeClosure_range _ 2 5)
  -- The steps of the filtrations induced on `gr^F_p M` meet in the images of the meets, the
  -- endpoints of the section induced by `G_{w-1} ∩ H_v + G_w ∩ H_{v-1} ≤ G_w ∩ H_v`.
  have hamb : inducedFiltration F G p w ⊓ inducedFiltration F H p v =
      ((stepSection hF p).induced (meetStepSection hG hH w v)).snd := by
    rw [Section.induced_snd, Section.imageInFactor_apply]
    exact inducedFiltration_inf_inducedFiltration (isLatticeCompatible_four_steps h 2 4)
  have hden : inducedFiltration F G p (w - 1) ⊓ inducedFiltration F H p v ⊔
      inducedFiltration F G p w ⊓ inducedFiltration F H p (v - 1) =
      ((stepSection hF p).induced (meetStepSection hG hH w v)).fst := by
    rw [Section.induced_fst]
    refine Eq.trans ?_ ((stepSection hF p).imageInFactor_sup hsup).symm
    rw [Section.imageInFactor_apply, Section.imageInFactor_apply,
      inducedFiltration_inf_inducedFiltration (isLatticeCompatible_four_steps h 3 4),
      inducedFiltration_inf_inducedFiltration (isLatticeCompatible_four_steps h 2 5)]
  -- Read `gr^H_v gr^G_w gr^F_p M` in `gr^F_p M` by Zassenhaus' lemma, pass to the images of the
  -- meets, and apply Zassenhaus' lemma again in `M`.
  gradedPieceInducedFiltrationEquiv (monotone_inducedFiltration hG p)
      (monotone_inducedFiltration hH p) w v ≪≫ₗ
    subquotientEquivOfEq _ _ _ _ hden hamb ≪≫ₗ
    ((stepSection hF p).pairEquivInduced (meetStepSection hG hH w v)).symm ≪≫ₗ
    subquotientEquivOfEq _ _ _ _
      (by rw [Section.pair_fst, hsup, sup_comm]; simp only [inf_assoc, sup_assoc])
      ((Section.pair_snd _ _).trans (inf_assoc _ _ _).symm)

/-- The identification of `gr^H_v gr^G_w gr^F_p M` with
`(F_p ∩ G_w ∩ H_v) / (F_{p-1} ∩ G_w ∩ H_v + F_p ∩ G_{w-1} ∩ H_v + F_p ∩ G_w ∩ H_{v-1})` sends the
iterated class of `x ∈ F_p ∩ G_w ∩ H_v` to the class of `x`. -/
@[simp]
theorem gradedPieceInducedFiltrationInducedFiltrationEquiv_mk (hF : Monotone F)
    (hG : Monotone G) (hH : Monotone H) {p w v : ℤ}
    (h : IsLatticeCompatible ![F p, F (p - 1), G w, G (w - 1), H v, H (v - 1)]) (x : F p)
    (hx : (Submodule.Quotient.mk x : GradedPiece F p) ∈ inducedFiltration F G p w)
    (hx' : (Submodule.Quotient.mk ⟨Submodule.Quotient.mk x, hx⟩ :
      GradedPiece (inducedFiltration F G p) w) ∈
        inducedFiltration (inducedFiltration F G p) (inducedFiltration F H p) w v)
    (hxG : (x : M) ∈ G w) (hxH : (x : M) ∈ H v) :
    gradedPieceInducedFiltrationInducedFiltrationEquiv hF hG hH h
        (Submodule.Quotient.mk ⟨Submodule.Quotient.mk ⟨Submodule.Quotient.mk x, hx⟩, hx'⟩) =
      Submodule.Quotient.mk ⟨x, ⟨x.property, hxG⟩, hxH⟩ := by
  have hxH' : (Submodule.Quotient.mk x : GradedPiece F p) ∈ inducedFiltration F H p v :=
    (mk_mem_inducedFiltration_iff x).mpr (mem_sup_left ⟨x.property, hxH⟩)
  rw [gradedPieceInducedFiltrationInducedFiltrationEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    gradedPieceInducedFiltrationEquiv_mk _ _ _ _ hxH', subquotientEquivOfEq_mk]
  exact (congrArg _ (Section.pairEquivInduced_symm_mk_of_coe_eq (stepSection hF p)
    (meetStepSection hG hH w v)
    ⟨x, Section.mem_pair_snd.mpr ⟨x.property, hxG, hxH⟩⟩ rfl)).trans
    (subquotientEquivOfEq_mk _ _ _ _ _ _ _)

/-- The inverse of the identification of `gr^H_v gr^G_w gr^F_p M` with
`(F_p ∩ G_w ∩ H_v) / (F_{p-1} ∩ G_w ∩ H_v + F_p ∩ G_{w-1} ∩ H_v + F_p ∩ G_w ∩ H_{v-1})` sends the
class of `x ∈ F_p ∩ G_w ∩ H_v` to the iterated class of `x`. -/
@[simp]
theorem gradedPieceInducedFiltrationInducedFiltrationEquiv_symm_mk (hF : Monotone F)
    (hG : Monotone G) (hH : Monotone H) {p w v : ℤ}
    (h : IsLatticeCompatible ![F p, F (p - 1), G w, G (w - 1), H v, H (v - 1)])
    (x : ↥(F p ⊓ G w ⊓ H v)) :
    (gradedPieceInducedFiltrationInducedFiltrationEquiv hF hG hH h).symm
        (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk
        ⟨Submodule.Quotient.mk ⟨(x : M), (mem_inf.mp (mem_inf.mp x.property).1).1⟩,
          (mk_mem_inducedFiltration_iff _).mpr (mem_sup_left (mem_inf.mp x.property).1)⟩,
        (mk_mem_inducedFiltration_iff _).mpr (mem_sup_left ⟨(mk_mem_inducedFiltration_iff _).mpr
          (mem_sup_left (mem_inf.mp x.property).1),
          (mk_mem_inducedFiltration_iff _).mpr (mem_sup_left
            ⟨(mem_inf.mp (mem_inf.mp x.property).1).1, (mem_inf.mp x.property).2⟩)⟩)⟩ := by
  rw [LinearEquiv.symm_apply_eq, gradedPieceInducedFiltrationInducedFiltrationEquiv_mk]
  exacts [(mem_inf.mp (mem_inf.mp x.property).1).2, (mem_inf.mp x.property).2]

/-- **The interchange isomorphism** `gr^H_v gr^G_w gr^F_p M ≅ gr^H_v gr^F_p gr^G_w M` of three
increasing filtrations whose steps `F_p, F_{p-1}, G_w, G_{w-1}, H_v, H_{v-1}` together form a
compatible family: both iterated graded pieces are
`(F_p ∩ G_w ∩ H_v) / (F_{p-1} ∩ G_w ∩ H_v + F_p ∩ G_{w-1} ∩ H_v + F_p ∩ G_w ∩ H_{v-1})`.
Together with the two-filtration interchange isomorphism
`TauCeti.GradedPiece.gradedPieceInducedFiltrationComm` for the filtrations induced on
`gr^F_p M`, which needs no compatibility, it identifies the iterated graded pieces taken in any of
the six orders. -/
noncomputable def gradedPieceInducedFiltrationInducedFiltrationComm (hF : Monotone F)
    (hG : Monotone G) (hH : Monotone H) {p w v : ℤ}
    (h : IsLatticeCompatible ![F p, F (p - 1), G w, G (w - 1), H v, H (v - 1)]) :
    GradedPiece (inducedFiltration (inducedFiltration F G p) (inducedFiltration F H p) w) v ≃ₗ[R]
      GradedPiece (inducedFiltration (inducedFiltration G F w) (inducedFiltration G H w) p) v :=
  gradedPieceInducedFiltrationInducedFiltrationEquiv hF hG hH h ≪≫ₗ
    subquotientEquivOfEq _ _ _ _
      (by rw [inf_comm (G (w - 1)), inf_comm (G w) (F (p - 1)), inf_comm (G w) (F p),
        sup_comm (F (p - 1) ⊓ G w ⊓ H v)])
      (by rw [inf_comm (G w)]) ≪≫ₗ
    (gradedPieceInducedFiltrationInducedFiltrationEquiv hG hF hH
      (isLatticeCompatible_swap_steps h)).symm

/-- The interchange isomorphism `gr^H_v gr^G_w gr^F_p M ≅ gr^H_v gr^F_p gr^G_w M` is the identity
on representatives: it sends the iterated class of `x ∈ F_p ∩ G_w ∩ H_v` to the iterated class
of `x` taken in the other order. -/
@[simp]
theorem gradedPieceInducedFiltrationInducedFiltrationComm_mk (hF : Monotone F)
    (hG : Monotone G) (hH : Monotone H) {p w v : ℤ}
    (h : IsLatticeCompatible ![F p, F (p - 1), G w, G (w - 1), H v, H (v - 1)]) (x : F p)
    (hx : (Submodule.Quotient.mk x : GradedPiece F p) ∈ inducedFiltration F G p w)
    (hx' : (Submodule.Quotient.mk ⟨Submodule.Quotient.mk x, hx⟩ :
      GradedPiece (inducedFiltration F G p) w) ∈
        inducedFiltration (inducedFiltration F G p) (inducedFiltration F H p) w v)
    (hxG : (x : M) ∈ G w) (hxH : (x : M) ∈ H v)
    (hy : (Submodule.Quotient.mk ⟨x, hxG⟩ : GradedPiece G w) ∈ inducedFiltration G F w p)
    (hy' : (Submodule.Quotient.mk ⟨Submodule.Quotient.mk ⟨x, hxG⟩, hy⟩ :
      GradedPiece (inducedFiltration G F w) p) ∈
        inducedFiltration (inducedFiltration G F w) (inducedFiltration G H w) p v) :
    gradedPieceInducedFiltrationInducedFiltrationComm hF hG hH h
        (Submodule.Quotient.mk ⟨Submodule.Quotient.mk ⟨Submodule.Quotient.mk x, hx⟩, hx'⟩) =
      Submodule.Quotient.mk
        ⟨Submodule.Quotient.mk ⟨Submodule.Quotient.mk ⟨x, hxG⟩, hy⟩, hy'⟩ := by
  rw [gradedPieceInducedFiltrationInducedFiltrationComm, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, gradedPieceInducedFiltrationInducedFiltrationEquiv_mk,
    subquotientEquivOfEq_mk, LinearEquiv.symm_apply_eq,
    gradedPieceInducedFiltrationInducedFiltrationEquiv_mk]
  exacts [x.property, hxH, hxG, hxH]

/-- The inverse of the interchange isomorphism `gr^H_v gr^G_w gr^F_p M ≅ gr^H_v gr^F_p gr^G_w M`
is the interchange isomorphism `gr^H_v gr^F_p gr^G_w M ≅ gr^H_v gr^G_w gr^F_p M`; here `h'` is the
compatibility of the same six steps, listed with those of `G` first. -/
@[simp]
theorem gradedPieceInducedFiltrationInducedFiltrationComm_symm (hF : Monotone F)
    (hG : Monotone G) (hH : Monotone H) {p w v : ℤ}
    (h : IsLatticeCompatible ![F p, F (p - 1), G w, G (w - 1), H v, H (v - 1)])
    (h' : IsLatticeCompatible ![G w, G (w - 1), F p, F (p - 1), H v, H (v - 1)]) :
    (gradedPieceInducedFiltrationInducedFiltrationComm hF hG hH h).symm =
      gradedPieceInducedFiltrationInducedFiltrationComm hG hF hH h' := by
  rw [gradedPieceInducedFiltrationInducedFiltrationComm,
    gradedPieceInducedFiltrationInducedFiltrationComm, LinearEquiv.trans_symm,
    LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.trans_assoc]
  congr 2
  ext z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp

end GradedPiece

end TauCeti
