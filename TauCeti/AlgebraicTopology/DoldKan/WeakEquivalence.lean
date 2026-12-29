/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.HomotopyGroups
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.Whitehead

/-!
# Weak equivalences under Dold–Kan

A quasi-isomorphism induces a weak homotopy equivalence on underlying simplicial sets
after good truncation and Dold–Kan. The natural homology comparisons compute the homotopy
groups at zero, and translation identifies the groups at every vertex with those at zero.
-/

public section

open CategoryTheory Simplicial SimplicialObject SSet
open scoped Simplicial

namespace TauCeti

universe u

variable {R : Type*} [Ring R]

private def translate (M : SimplicialObject (ModuleCat.{u} R)) (x : M _⦋0⦌) :
    (M ⋙ forget (ModuleCat R) : SSet) ≅ (M ⋙ forget (ModuleCat R) : SSet) where
  hom :=
    { app := fun Δ ↦ ↾fun (a : M.obj Δ) ↦
        a + M.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op x
      naturality := by
        intro Δ Δ' θ
        ext a
        dsimp
        rw [map_add, ← CategoryTheory.comp_apply, ← Functor.map_comp]
        rfl }
  inv :=
    { app := fun Δ ↦ ↾fun (a : M.obj Δ) ↦
        a - M.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op x
      naturality := by
        intro Δ Δ' θ
        ext a
        dsimp
        rw [map_sub, ← CategoryTheory.comp_apply, ← Functor.map_comp]
        rfl }
  hom_inv_id := by ext Δ a; exact add_sub_cancel_right _ _
  inv_hom_id := by ext Δ a; exact sub_add_cancel _ _

private theorem translate_zero (M : SimplicialObject (ModuleCat.{u} R)) (x : M _⦋0⦌) :
    (translate M x).hom.app _ 0 = x := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  change 0 + M.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  simp [h]

private theorem translate_naturality {M N : SimplicialObject (ModuleCat.{u} R)}
    (f : M ⟶ N) (x : M _⦋0⦌) :
    (translate M x).hom ≫ Functor.whiskerRight f (forget (ModuleCat R)) =
      Functor.whiskerRight f (forget (ModuleCat R)) ≫ (translate N (f.app _ x)).hom := by
  ext Δ a
  dsimp [translate]
  rw [map_add, add_right_inj]
  exact ConcreteCategory.congr_hom (f.naturality (Δ.unop.const ⦋0⦌ 0).op) x

open SSet.KanComplex in
/-- The Dold–Kan simplicial set of a quasi-isomorphism of cochain complexes is a weak
homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_doldKan_truncLEMap
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) [QuasiIso f] :
    IsWeakHomotopyEquivalence (Functor.whiskerRight
      (Idempotents.DoldKan.Γ.map (HomologicalComplex.truncLE'Map f ComplexShape.embeddingDownNat))
      (forget (ModuleCat R))) := by
  let M := Idempotents.DoldKan.Γ.obj (K.truncLE' ComplexShape.embeddingDownNat)
  let N := Idempotents.DoldKan.Γ.obj (L.truncLE' ComplexShape.embeddingDownNat)
  let g : M ⟶ N := Idempotents.DoldKan.Γ.map
    (HomologicalComplex.truncLE'Map f ComplexShape.embeddingDownNat)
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
      (HomologicalComplex.homologyMap f (-((n + 1 : ℕ) : ℤ)))).comp
        (Additive.toMul.symm.trans (K.doldKanPiAddEquivHomology n).toEquiv).bijective) using 1
    exact funext (K.doldKanPiAddEquivHomology_map f n)
  have : IsWeakHomotopyEquivalence g' := by
    refine (isWeakHomotopyEquivalence_iff_bijective_mapπ₀_and_bijective_π_map g').2 ⟨?_, ?_⟩
    · convert ((π.zeroEquiv _ _).bijective.comp hb₀).comp (π.zeroEquiv _ _).symm.bijective
      ext a
      rw [Function.comp_apply, Function.comp_apply, π.zeroEquiv_map, Equiv.apply_symm_apply]
    · intro x n
      let tx := (translate M x).hom
      let ty := (translate N (g'.app _ x)).hom
      have hx : tx.app _ 0 = x := translate_zero M x
      have hy : ty.app _ 0 = g'.app _ x := translate_zero N (g.app _ x)
      have htx := π.bijective_map_of_isWeakHomotopyEquivalence (n := n + 1) tx 0 hx
      have hty := π.bijective_map_of_isWeakHomotopyEquivalence (n := n + 1) ty 0 hy
      rw [← Function.Bijective.of_comp_iff _ htx]
      have hleft : (tx ≫ g').app (Opposite.op ⦋0⦌) 0 = g'.app (Opposite.op ⦋0⦌) x := by
        rw [SSet.comp_app, types_comp_apply, hx]
      have hright : (g' ≫ ty).app (Opposite.op ⦋0⦌) 0 = g'.app (Opposite.op ⦋0⦌) x := by
        rw [SSet.comp_app, types_comp_apply, hzero, hy]
      have he := π.bijective_map_congr (n := n + 1) (translate_naturality g x) hleft hright
      rw [← π.map_comp tx hx g' rfl hleft, he]
      exact (π.map_comp g' hzero ty hy hright).symm ▸ hty.comp (hbπ n)
  exact ‹IsWeakHomotopyEquivalence g'›

end TauCeti
