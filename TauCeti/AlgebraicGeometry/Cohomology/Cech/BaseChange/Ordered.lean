/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Comparison
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Ordered
public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
import TauCeti.Algebra.Homology.ModuleCat.FlatQuotient
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange.Comparison

/-!
# Base change for ordered Čech complexes

The ordered Čech complex is homotopy equivalent to the full complex extended to integer degrees.
Homology isomorphisms before and after scalar extension transfer bijectivity of base change.
For a finite affine cover with affine intersections, the ordered complex gives base change
for quasi-coherent cohomology once the degree is at least the size of the cover minus one.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry ComplexShape
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- If the comparison induces homology isomorphisms before and after scalar extension,
base change is bijective for `P` at `(n : ℤ)` iff for the full Čech complex at `n`. -/
lemma homologyBaseChange_bijective_iff_cech_of_quasiIsoAt
    {ι : Type u} [LinearOrder ι] (M : X.Modules) (U : ι → X.Opens)
    {S : Type v} [CommRing S] [Algebra R S]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (ψ : P ⟶ orderedCechComplex R U M)
    (n : ℕ) [QuasiIsoAt ψ (n : ℤ)]
    [QuasiIsoAt (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (.up ℤ)).map ψ) (n : ℤ)] :
    Function.Bijective (P.homologyBaseChange (CochainComplex.prev ℤ (n : ℤ))
      (CochainComplex.next ℤ (n : ℤ)) S) ↔
      Function.Bijective (((cechComplexFunctor U).obj
        ((sectionsBasePresheafFunctor R).obj M)).homologyBaseChange
          (rfl : (ComplexShape.up ℕ).prev n = _)
          (CochainComplex.next ℕ n) S) := by
  let F := ModuleCat.extendScalars (algebraMap R S)
  let θ := orderedCechComplexToExtend R U M
  have hθ := homotopyEquivalences_orderedCechComplexToExtend R U M
  have : QuasiIso θ := homotopyEquivalences_le_quasiIso _ _ _ hθ
  have : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map θ) :=
    homotopyEquivalences_le_quasiIso _ _ _
      (F.homotopyEquivalences_mapHomologicalComplex_map θ hθ)
  exact (HomologicalComplex.homologyBaseChange_bijective_iff_of_quasiIsoAt ψ
    (CochainComplex.prev ℤ (n : ℤ)) (CochainComplex.next ℤ (n : ℤ)) S).trans
    ((HomologicalComplex.homologyBaseChange_bijective_iff_of_quasiIsoAt θ
      (CochainComplex.prev ℤ (n : ℤ)) (CochainComplex.next ℤ (n : ℤ)) S).trans
      (HomologicalComplex.homologyBaseChange_bijective_extend_iff
        ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M))
        embeddingUpNat (embeddingUpNat_f n) rfl (CochainComplex.next ℕ n)
        (CochainComplex.prev ℤ (n : ℤ)) (CochainComplex.next ℤ (n : ℤ)) S))

private theorem bijective_cohomologyBaseChange_of_card_le_sameUniverse
    {S : Type u} [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {ι : Type u} [Finite ι] (U : ι → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    {q : ℕ} (hq : Nat.card ι ≤ q + 1) :
    Function.Bijective (cohomologyBaseChange H.toCommSq M q) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Finite.equivFin ι).injective
  let K := orderedCechComplex R U M
  have : K.IsStrictlyLE (Nat.card ι - 1) := isStrictlyLE_orderedCechComplex U M
  have hz := K.isZero_of_isStrictlyLE (Nat.card ι - 1) ((q : ℤ) + 1) (by omega)
  have : Subsingleton (K.X ((q : ℤ) + 1)) := ModuleCat.isZero_iff_subsingleton.mp hz
  exact (bijective_cohomologyBaseChange_iff_bijective_homologyBaseChange H U M hU hcover q).2
    ((homologyBaseChange_bijective_iff_cech_of_quasiIsoAt M U K (𝟙 K) q).1
      (K.homologyBaseChange_bijective_of_flat_quotient (CochainComplex.prev ℤ _)
        (CochainComplex.next ℤ _) S))

/-- For a finite cover whose nonempty finite intersections are affine, the cohomology of a
quasi-coherent module commutes with arbitrary coefficient extension in degrees at least the
number of opens minus one. The index type may lie in any universe. -/
theorem bijective_cohomologyBaseChange_of_card_le
    {S : Type u} [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {ι : Type*} [Finite ι] (U : ι → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    {q : ℕ} (hq : Nat.card ι ≤ q + 1) :
    Function.Bijective (cohomologyBaseChange H.toCommSq M q) := by
  let e : ι ≃ ULift.{u} (Fin (Nat.card ι)) := (Finite.equivFin ι).trans Equiv.ulift.symm
  exact bijective_cohomologyBaseChange_of_card_le_sameUniverse H (U ∘ e.symm) M
    (fun s hs ↦ by
      simpa only [Finset.inf_map, Function.comp_def, Equiv.coe_toEmbedding] using
        hU (s.map e.symm.toEmbedding) hs.map)
    ((e.symm.iSup_comp (g := U)).trans hcover) ((Nat.card_congr e).symm.trans_le hq)

end TauCeti.AlgebraicGeometry
