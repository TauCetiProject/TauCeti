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
identifies the groups at every vertex with those at zero.
-/

public section

open CategoryTheory Simplicial SimplicialObject SSet
open scoped Simplicial

namespace TauCeti

universe u

variable {R : Type*} [Ring R]

open SSet.KanComplex in
/-- Dold–Kan sends a quasi-isomorphism of nonnegative chain complexes to a weak homotopy
equivalence of the underlying simplicial sets. -/
theorem isWeakHomotopyEquivalence_doldKan
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L) [QuasiIso f] :
    IsWeakHomotopyEquivalence (Functor.whiskerRight (Idempotents.DoldKan.Γ.map f)
      (forget (ModuleCat R))) := by
  let M := Idempotents.DoldKan.Γ.obj K
  let N := Idempotents.DoldKan.Γ.obj L
  let g : M ⟶ N := Idempotents.DoldKan.Γ.map f
  let g' := Functor.whiskerRight g (forget (ModuleCat R))
  have hzero : g'.app (Opposite.op ⦋0⦌) 0 = 0 := map_zero (g.app (Opposite.op ⦋0⦌)).hom
  have hb₀ : Function.Bijective (π.map (n := 0) g' hzero) := by
    rw [← Function.Bijective.of_comp_iff' L.doldKanPiZeroEquivHomology.bijective]
    convert ((ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap f 0)).comp
      K.doldKanPiZeroEquivHomology.bijective) using 1
    exact funext (K.doldKanPiZeroEquivHomology_map f)
  have hbπ (n : ℕ) : Function.Bijective (π.map (n := n + 1) g' hzero) := by
    let e := Additive.toMul.symm.trans (L.doldKanPiAddEquivHomology n).toEquiv
    rw [← Function.Bijective.of_comp_iff' e.bijective]
    convert ((ConcreteCategory.bijective_of_isIso
      (HomologicalComplex.homologyMap f (n + 1))).comp
        (Additive.toMul.symm.trans (K.doldKanPiAddEquivHomology n).toEquiv).bijective) using 1
    exact funext (K.doldKanPiAddEquivHomology_map f n)
  let (Δ : SimplexCategoryᵒᵖ) : AddGroup ((M ⋙ forget (ModuleCat R)).obj Δ) :=
    inferInstanceAs (AddGroup (M.obj Δ))
  let (Δ : SimplexCategoryᵒᵖ) : AddGroup ((N ⋙ forget (ModuleCat R)).obj Δ) :=
    inferInstanceAs (AddGroup (N.obj Δ))
  exact SSet.isWeakHomotopyEquivalence_of_bijective_π_map_zero
    (X := M ⋙ forget (ModuleCat R)) (Y := N ⋙ forget (ModuleCat R))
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

end TauCeti
