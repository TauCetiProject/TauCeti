/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.PowerFiltration

/-!
# Cohomology of décalage for a power filtration

Given a quotient of cohomology on which the twisted section becomes monic,
the next power of this quotient computes cohomology of the diagonal décalage.
This separates the homological argument from the calculation of ideal torsion.
-/

public section

open CategoryTheory HomologicalComplex

universe v u

namespace CochainComplex.DecalageFiltration

variable {R : Type u} [CommRing R] (T : ModuleCat.{v} R ≌ ModuleCat.{v} R)
  (s : T.functor ⟶ 𝟭 _) {C : CochainComplex (ModuleCat.{v} R) ℤ}
  (hC : ∀ i, Mono (s.app (C.X i))) (n : ℤ)

/-- The canonical cohomology comparison at one filtration level. -/
@[expose]
noncomputable def powerHomologyIso (j : ℤ) :
    ((powers T s hC).level n).homology j ≅ (T ^ n).functor.obj (C.homology j) :=
  (C.sc j).mapHomologyIso (T ^ n).functor

lemma homologyMap_powers_step (j : ℤ) :
    homologyMap ((powers T s hC).step n) j =
      (powerHomologyIso T s hC (n + 1) j).hom ≫ (powerStep T s n).app (C.homology j) ≫
        (powerHomologyIso T s hC n j).inv :=
  (C.sc j).homologyMap_mapNatTrans (powerStep T s n)

variable {Q : ModuleCat.{v} R} (q : C.homology (n + 1) ⟶ Q)
  (g : T.functor.obj Q ⟶ C.homology (n + 1))
  (e : T.functor.map q ≫ g = s.app (C.homology (n + 1)))

/-- The map from the cohomology at level `n+1` to the twist of the quotient. -/
@[expose]
noncomputable def powerQuotientMap :
    ((powers T s hC).level (n + 1)).homology (n + 1) ⟶ (T ^ (n + 1)).functor.obj Q :=
  (powerHomologyIso T s hC (n + 1) (n + 1)).hom ≫ (T ^ (n + 1)).functor.map q

include e in
lemma powerQuotientMap_fac :
    powerQuotientMap T s hC n q ≫ (powerSuccIso T n).hom.app Q ≫
      (T ^ n).functor.map g ≫ (powerHomologyIso T s hC n (n + 1)).inv =
        homologyMap ((powers T s hC).step n) (n + 1) := by
  rw [homologyMap_powers_step, powerStep_app, powerQuotientMap, Category.assoc,
    NatTrans.naturality_assoc, Functor.comp_map, ← Category.assoc ((T ^ n).functor.map _),
    ← Functor.map_comp, e, Category.assoc]

instance epi_powerQuotientMap [Epi q] : Epi (powerQuotientMap T s hC n q) := by
  unfold powerQuotientMap
  infer_instance

include e in
lemma ker_powerQuotientMap [Mono g] :
    LinearMap.ker (powerQuotientMap T s hC n q).hom =
      LinearMap.ker ((powers T s hC).fromLevel (n + 1)) := by
  rw [ker_fromLevel, ← powerQuotientMap_fac T s hC n q g e]
  let i := (powerSuccIso T n).hom.app Q ≫
    (T ^ n).functor.map g ≫ (powerHomologyIso T s hC n (n + 1)).inv
  have hi := (ModuleCat.mono_iff_injective i).mp inferInstance
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change powerQuotientMap T s hC n q x = 0 ↔ i (powerQuotientMap T s hC n q x) = 0
  rw [← hi.eq_iff, map_zero]

/-- The cohomology of the diagonal décalage as the twist of the quotient. -/
noncomputable def homologyPowerEquiv [Epi q] [Mono g] :
    (powers T s hC).decalage.homology (n + 1) ≃ₗ[R] (T ^ (n + 1)).functor.obj Q :=
  (((powers T s hC).fromLevel (n + 1)).quotKerEquivOfSurjective
    ((powers T s hC).fromLevel_surjective _)).symm.trans
      ((Submodule.quotEquivOfEq _ _ (ker_powerQuotientMap T s hC n q g e).symm).trans
        ((powerQuotientMap T s hC n q).hom.quotKerEquivOfSurjective
          ((ModuleCat.epi_iff_surjective _).mp inferInstance)))

lemma homologyPowerEquiv_fromLevel [Epi q] [Mono g]
    (x : ((powers T s hC).level (n + 1)).homology (n + 1)) :
    homologyPowerEquiv T s hC n q g e ((powers T s hC).fromLevel (n + 1) x) =
      powerQuotientMap T s hC n q x := by
  simp [homologyPowerEquiv]

end CochainComplex.DecalageFiltration
