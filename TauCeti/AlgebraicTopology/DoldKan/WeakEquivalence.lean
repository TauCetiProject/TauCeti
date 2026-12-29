/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.Cochain
public import TauCeti.AlgebraicTopology.DoldKan.HomotopyGroups
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.Whitehead
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SimplicialGroup.Translation

/-!
# Weak equivalences under Dold–Kan

A quasi-isomorphism induces a weak homotopy equivalence on underlying simplicial sets
under Dold–Kan, also after good truncation of a cochain complex to nonpositive degrees.
The natural homology comparisons compute the homotopy groups at zero, and translation
identifies the groups at every vertex with those at zero. The naturality results are
`ChainComplex.doldKanPiZeroEquivHomology_map` and
`ChainComplex.doldKanPiAddEquivHomology_map`.
See Goerss and Jardine, *Simplicial Homotopy Theory*, Chapter III, §2, following Corollary 2.7.
-/

public section

open CategoryTheory Simplicial SimplicialObject SSet
open scoped Simplicial

open TauCeti

namespace HomologicalComplex.Hom

universe u

variable {R : Type*} [Ring R]

private theorem bijective_of_equiv_square {A B A' B' : Type*} {f : A → B} {g : A' → B'}
    (e : A ≃ A') (e' : B ≃ B') (h : ∀ x, e' (f x) = g (e x))
    (hg : Function.Bijective g) : Function.Bijective f := by
  rw [← Function.Bijective.of_comp_iff' e'.bijective, show e' ∘ f = g ∘ e from funext h]
  exact hg.comp e.bijective

open SSet.KanComplex in
/-- Dold–Kan sends a quasi-isomorphism of nonnegative chain complexes to a weak homotopy
equivalence of the underlying simplicial sets. -/
theorem isWeakHomotopyEquivalence_doldKan
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L) [QuasiIso f] :
    IsWeakHomotopyEquivalence (Functor.whiskerRight (Idempotents.DoldKan.Γ.map f)
      (CategoryTheory.forget (ModuleCat R))) := by
  let M := Idempotents.DoldKan.Γ.obj K
  let N := Idempotents.DoldKan.Γ.obj L
  let g : M ⟶ N := Idempotents.DoldKan.Γ.map f
  let g' := Functor.whiskerRight g (CategoryTheory.forget (ModuleCat R))
  have hzero : g'.app (Opposite.op ⦋0⦌) 0 = 0 := map_zero (g.app (Opposite.op ⦋0⦌)).hom
  have hb₀ : Function.Bijective (π.map (n := 0) g' hzero) :=
    bijective_of_equiv_square K.doldKanPiZeroEquivHomology L.doldKanPiZeroEquivHomology
      (K.doldKanPiZeroEquivHomology_map f) (ConcreteCategory.bijective_of_isIso (homologyMap f 0))
  have hbπ (n : ℕ) : Function.Bijective (π.map (n := n + 1) g' hzero) :=
    bijective_of_equiv_square (Additive.toMul.symm.trans (K.doldKanPiAddEquivHomology n).toEquiv)
      (Additive.toMul.symm.trans (L.doldKanPiAddEquivHomology n).toEquiv)
      (K.doldKanPiAddEquivHomology_map f n)
      (ConcreteCategory.bijective_of_isIso (homologyMap f (n + 1)))
  let (Δ : SimplexCategoryᵒᵖ) : AddGroup ((M ⋙ CategoryTheory.forget (ModuleCat R)).obj Δ) :=
    inferInstanceAs (AddGroup (M.obj Δ))
  let (Δ : SimplexCategoryᵒᵖ) : AddGroup ((N ⋙ CategoryTheory.forget (ModuleCat R)).obj Δ) :=
    inferInstanceAs (AddGroup (N.obj Δ))
  exact SSet.isWeakHomotopyEquivalence_of_bijective_π_map_zero
    (X := M ⋙ CategoryTheory.forget (ModuleCat R)) (Y := N ⋙ CategoryTheory.forget (ModuleCat R))
    (fun _ _ θ a b ↦ map_add (M.map θ).hom a b)
    (fun _ _ θ a b ↦ map_add (N.map θ).hom a b) g'
    (fun Δ a b ↦ map_add (g.app Δ).hom a b)
    (fun n ↦ Nat.casesOn n hb₀ hbπ)

/-- Good truncation to nonpositive cohomological degrees followed by Dold–Kan sends a map
that is a quasi-isomorphism in those degrees to a weak equivalence of underlying simplicial sets. -/
theorem isWeakHomotopyEquivalence_cochainToSSet_map
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L)
    (hf : ∀ n : ℕ, QuasiIsoAt f (ComplexShape.embeddingDownNat.f n)) :
    IsWeakHomotopyEquivalence ((cochainToSSet R).map f) := by
  let f' := (ComplexShape.embeddingDownNat.truncLE'Functor (ModuleCat R)).map f
  let : QuasiIso f' := (HomologicalComplex.quasiIso_truncLE'Map_iff f).2 hf
  let := isWeakHomotopyEquivalence_doldKan f'
  let : IsWeakHomotopyEquivalence ((cochainToSSet R).map f ≫ eqToHom (cochainToSSet_obj R L)) := by
    rw [cochainToSSet_map_comp_eqToHom]
    infer_instance
  exact IsWeakHomotopyEquivalence.of_postcomp _ (eqToHom (cochainToSSet_obj R L))

end HomologicalComplex.Hom

namespace CochainComplex

universe u

variable {R : Type*} [Ring R]

open SSet.KanComplex

/-- Connected components of the connective Dold–Kan model are the zeroth cohomology group. -/
noncomputable def cochainToSSetPiZeroEquivHomology
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    π₀ ((cochainToSSet R).obj K) ≃ K.homology 0 :=
  ((π₀Functor.mapIso (eqToIso (cochainToSSet_obj R K))).toEquiv.trans
    (π.zeroEquiv _ (0 : (Idempotents.DoldKan.Γ.obj
      (K.truncLE' ComplexShape.embeddingDownNat)) _⦋0⦌)).symm).trans K.doldKanPiZeroEquivHomology

/-- The identification of connected components with zeroth cohomology is natural. -/
theorem cochainToSSetPiZeroEquivHomology_map {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : K ⟶ L) (x : π₀ ((cochainToSSet R).obj K)) :
    L.cochainToSSetPiZeroEquivHomology (mapπ₀ ((cochainToSSet R).map f) x) =
      HomologicalComplex.homologyMap f 0 (K.cochainToSSetPiZeroEquivHomology x) := by
  let g := Idempotents.DoldKan.Γ.map
    (HomologicalComplex.truncLE'Map f ComplexShape.embeddingDownNat)
  let g' := Functor.whiskerRight g (CategoryTheory.forget (ModuleCat R))
  let MK := Idempotents.DoldKan.Γ.obj (K.truncLE' ComplexShape.embeddingDownNat)
  let eK := π.zeroEquiv (MK ⋙ CategoryTheory.forget (ModuleCat R)) (0 : MK _⦋0⦌)
  let ML := Idempotents.DoldKan.Γ.obj (L.truncLE' ComplexShape.embeddingDownNat)
  let eL := π.zeroEquiv (ML ⋙ CategoryTheory.forget (ModuleCat R)) (0 : ML _⦋0⦌)
  let a := eK.symm (mapπ₀ (eqToHom (cochainToSSet_obj R K)) x)
  -- Identify the component classes through the comparison with the explicit Dold–Kan model.
  change L.doldKanPiZeroEquivHomology
      (eL.symm (mapπ₀ (eqToHom (cochainToSSet_obj R L)) (mapπ₀ ((cochainToSSet R).map f) x))) =
    HomologicalComplex.homologyMap f 0 (K.doldKanPiZeroEquivHomology a)
  rw [← mapπ₀_comp_apply, cochainToSSet_map_comp_eqToHom, mapπ₀_comp_apply]
  have hzero : g'.app (Opposite.op ⦋0⦌) 0 = 0 := map_zero (g.app _).hom
  have h : eL.symm (mapπ₀ g' (mapπ₀ (eqToHom (cochainToSSet_obj R K)) x)) =
      π.map (n := 0) g' hzero a := by
    apply eL.injective
    rw [eL.apply_symm_apply]
    exact (congrArg (mapπ₀ g') (eK.apply_symm_apply _)).symm.trans
      (π.zeroEquiv_map g' hzero a).symm
  change L.doldKanPiZeroEquivHomology
      (eL.symm (mapπ₀ g' (mapπ₀ (eqToHom (cochainToSSet_obj R K)) x))) = _
  rw [h]
  exact CochainComplex.doldKanPiZeroEquivHomology_map f a

end CochainComplex
