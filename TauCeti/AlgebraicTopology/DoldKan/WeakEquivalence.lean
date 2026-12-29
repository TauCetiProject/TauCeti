/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
  have : IsWeakHomotopyEquivalence g' := by
    refine (isWeakHomotopyEquivalence_iff_bijective_mapπ₀_and_bijective_π_map g').2 ⟨?_, ?_⟩
    · convert ((π.zeroEquiv _ _).bijective.comp hb₀).comp (π.zeroEquiv _ _).symm.bijective
      ext a
      rw [Function.comp_apply, Function.comp_apply, π.zeroEquiv_map, Equiv.apply_symm_apply]
    · intro x n
      let tx := (M.vertexTranslation x).hom
      let ty := (N.vertexTranslation (g'.app _ x)).hom
      have hx : tx.app _ 0 = x := M.vertexTranslation_hom_app_zero x
      have hy : ty.app _ 0 = g'.app _ x := N.vertexTranslation_hom_app_zero (g.app _ x)
      have htx := π.bijective_map_of_isWeakHomotopyEquivalence (n := n + 1) tx 0 hx
      have hty := π.bijective_map_of_isWeakHomotopyEquivalence (n := n + 1) ty 0 hy
      rw [← Function.Bijective.of_comp_iff _ htx]
      have hleft : (tx ≫ g').app (Opposite.op ⦋0⦌) 0 = g'.app (Opposite.op ⦋0⦌) x := by
        rw [SSet.comp_app, types_comp_apply, hx]
      have hright : (g' ≫ ty).app (Opposite.op ⦋0⦌) 0 = g'.app (Opposite.op ⦋0⦌) x := by
        rw [SSet.comp_app, types_comp_apply, hzero, hy]
      have he := π.bijective_map_congr (n := n + 1)
        (vertexTranslation_hom_naturality g x) hleft hright
      rw [← π.map_comp tx hx g' rfl hleft, he]
      exact (π.map_comp g' hzero ty hy hright).symm ▸ hty.comp (hbπ n)
  exact ‹IsWeakHomotopyEquivalence g'›

/-- Good truncation to nonpositive cohomological degrees followed by Dold–Kan sends a map
that is a quasi-isomorphism in those degrees to a weak equivalence of underlying simplicial sets. -/
theorem isWeakHomotopyEquivalence_doldKan_truncLE'Map
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L)
    (hf : ∀ n : ℕ, QuasiIsoAt f (ComplexShape.embeddingDownNat.f n)) :
    IsWeakHomotopyEquivalence (Functor.whiskerRight
      (Idempotents.DoldKan.Γ.map (HomologicalComplex.truncLE'Map f ComplexShape.embeddingDownNat))
      (forget (ModuleCat R))) := by
  have : QuasiIso (HomologicalComplex.truncLE'Map f ComplexShape.embeddingDownNat) :=
    ⟨fun n ↦ by
      have := hf n
      rw [quasiIsoAt_iff_isIso_homologyMap, ← isIso_comp_right_iff _
        (L.truncLE'HomologyIso ComplexShape.embeddingDownNat n).hom,
        K.truncLE'HomologyIso_hom_naturality f n]
      infer_instance⟩
  exact isWeakHomotopyEquivalence_doldKan _

end TauCeti
