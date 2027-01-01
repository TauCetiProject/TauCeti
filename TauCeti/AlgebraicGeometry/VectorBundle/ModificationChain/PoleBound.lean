/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Coarsen
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Framed
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.LineBundleAction
public import TauCeti.AlgebraicGeometry.VectorBundle.Pole.Locus
import TauCeti.Order.Fin.Induction

/-!
# Chains of modifications with bounded poles

Let `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` be a chain of modifications of vector bundles on a scheme `X`, in which
`E_j ⤳ E_{j + 1}` is an isomorphism over an open `U_j`. For ideal sheaves `I_j` and `J_j` on `X`,
this file defines the chains in which the poles of `E_j ⤳ E_{j + 1}` are bounded by `I_j` and those
of its inverse by `J_j`. In terms of lattices, for a trivial bundle and `I_j = J_j = (t ^ N)`, this
is the condition `t ^ N Λ ⊆ Λ' ⊆ t ^ (-N) Λ` on two lattices `Λ` and `Λ'`.

## Main declarations

* `TauCeti.AlgebraicGeometry.ModificationChain.isPoleBounded`: the chains with bounded poles;
* `TauCeti.AlgebraicGeometry.ModificationChain.isPoleBounded.restrict`,
  `TauCeti.AlgebraicGeometry.ModificationChain.isPoleBounded.pullback`: restriction to smaller opens
  and pullback along a morphism of schemes;
* `TauCeti.AlgebraicGeometry.ModificationChain.isPoleBounded_pullback_iff_of_isIso`: pullback along
  an isomorphism;
* `TauCeti.AlgebraicGeometry.ModificationChain.isPoleBounded_iff_of_flat`: if the `U_j` are
  scheme-theoretically dense with quasi-compact inclusions, bounds on the poles can be tested on a
  flat covering;
* `TauCeti.AlgebraicGeometry.ModificationChain.exists_forall_isPoleBounded_pullback_iff`: bounds on
  the poles are closed conditions on the base of a family;
* `TauCeti.AlgebraicGeometry.FramedModificationChain.isPoleBounded_top_iff_nonempty_iso_trivial`: if
  restriction to the `U_j` is faithful, a framed chain has no poles if and only if it is trivial;
* `TauCeti.AlgebraicGeometry.ModificationChain.isPoleBounded_top_eq_essImage_const`: under the same
  condition, a chain has no poles if and only if it is isomorphic to a constant chain;
* `TauCeti.AlgebraicGeometry.ModificationChain.isPoleBounded.composite`,
  `TauCeti.AlgebraicGeometry.ModificationChain.isPoleBounded.coarsen`: bounds multiply when
  modifications are composed;
* `TauCeti.AlgebraicGeometry.ModificationChain.isPoleBounded_actionObj_iff`: bounds do not change
  when the chain is tensored with a line bundle;
* `TauCeti.AlgebraicGeometry.ModificationChain.eventually_isPoleBounded_pow`: if `X` is
  quasi-compact, the `I_j` are locally finitely generated and the `U_j` are quasi-compactly
  embedded, scheme-theoretically dense opens containing the complements of `V(I_j)`, then the poles
  of every chain are bounded by powers of the `I_j`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 1.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf Scheme.Modules Scheme.Modules.Hom
open Scheme.Opens (ι)

universe u

variable {X Y : Scheme.{u}} {n k : ℕ} {U V : Fin k → X.Opens}

namespace ModificationChain

variable {I J I' J' : Fin k → X.IdealSheafData}

/-- The property of a chain of modifications that, for every `j`, the poles of the modification
`E_j ⤳ E_{j + 1}` are bounded by the ideal sheaf `I j` and those of its inverse `E_{j + 1} ⤳ E_j` by
the ideal sheaf `J j`. -/
def isPoleBounded (I J : Fin k → X.IdealSheafData) : ObjectProperty (ModificationChain n U) :=
  fun C ↦ ∀ j, (toModuleHom (C.modification j).hom).HasPolesBoundedBy (I j) ∧
    (toModuleHom (C.modification j).inv).HasPolesBoundedBy (J j)

/-- The defining property of `isPoleBounded`. -/
theorem isPoleBounded_iff {C : ModificationChain n U} : isPoleBounded I J C ↔
    ∀ j, (toModuleHom (C.modification j).hom).HasPolesBoundedBy (I j) ∧
      (toModuleHom (C.modification j).inv).HasPolesBoundedBy (J j) := Iff.rfl

/-- Bounds on the poles of a chain only depend on its isomorphism class. -/
instance : (isPoleBounded (n := n) (U := U) I J).IsClosedUnderIsomorphisms where
  of_iso {C D} e hC j := by
    let i (j : Fin (k + 1)) : (C.bundle j).obj ≅ (D.bundle j).obj :=
      ⟨e.hom.app j, e.inv.app j, by simp [← comp_app], by simp [← comp_app]⟩
    exact (hasPolesBoundedBy_hom_inv_iff_of_iso (i j.castSucc) (i j.succ) (e.hom.comm j)).mp (hC j)

/-- Bounds on the poles of a chain are weaker for smaller ideals. -/
theorem isPoleBounded_anti (hI : I' ≤ I) (hJ : J' ≤ J) :
    isPoleBounded (n := n) (U := U) I J ≤ isPoleBounded I' J' :=
  fun _ hC j ↦ ⟨(hC j).1.mono (hI j), (hC j).2.mono (hJ j)⟩

/-- A chain whose modifications are restrictions of isomorphisms of bundles on `X` satisfies all
bounds on the poles. -/
theorem isPoleBounded_of_modification_eq_mapIso (I J : Fin k → X.IdealSheafData)
    {C : ModificationChain n U} (φ : ∀ j : Fin k, (C.bundle j.castSucc).obj ≅ (C.bundle j.succ).obj)
    (hφ : ∀ j, C.modification j = (FiniteLocallyFreeSheaf.pullback (ι (U j))).mapIso (φ j)) :
    isPoleBounded I J C :=
  fun j ↦ by
    rw [hφ]
    exact ⟨hasPolesBoundedBy_toModuleHom_map _ _, hasPolesBoundedBy_toModuleHom_map _ _⟩

/-- The constant chain satisfies all bounds on the poles. -/
@[simp]
theorem isPoleBounded_const (I J : Fin k → X.IdealSheafData) (E : FixedRank X n) :
    isPoleBounded I J ((const n U).obj E) :=
  isPoleBounded_of_modification_eq_mapIso I J (fun _ ↦ Iso.refl E.obj) fun _ ↦
    (Functor.mapIso_refl _ _).symm

/-- The trivial chain satisfies all bounds on the poles. -/
@[simp]
theorem isPoleBounded_trivial (I J : Fin k → X.IdealSheafData) :
    isPoleBounded I J (trivial n U) :=
  -- The trivial chain is the constant chain of `𝒪_X^n`, by definition.
  isPoleBounded_const I J (FixedRank.free X n)

/-- If restriction to each of the opens `U_j` is faithful, a chain has no poles in either direction
if and only if its modifications are restrictions of isomorphisms of bundles on `X`. -/
theorem isPoleBounded_top_iff (hU : ∀ j, (FiniteLocallyFreeSheaf.pullback (ι (U j))).Faithful)
    {C : ModificationChain n U} : isPoleBounded ⊤ ⊤ C ↔
      ∀ j, ∃ φ : (C.bundle j.castSucc).obj ≅ (C.bundle j.succ).obj,
        (FiniteLocallyFreeSheaf.pullback (ι (U j))).mapIso φ = C.modification j := by
  refine ⟨fun h j ↦ exists_iso_of_hasPolesBoundedBy_top _ (h j).1 (h j).2, fun h ↦ ?_⟩
  choose φ hφ using h
  exact isPoleBounded_of_modification_eq_mapIso _ _ φ fun j ↦ (hφ j).symm

/-- **Chains without poles are constant.** If restriction to each of the opens `U_j` is faithful,
the chains without poles in either direction are those isomorphic to the constant chain
`E ⤳ ⋯ ⤳ E` of a bundle `E` on `X`. -/
theorem isPoleBounded_top_eq_essImage_const
    (hU : ∀ j, (FiniteLocallyFreeSheaf.pullback (ι (U j))).Faithful) :
    isPoleBounded ⊤ ⊤ = (const n U).essImage := by
  refine le_antisymm (fun C hC ↦ ?_) fun C ⟨E, ⟨e⟩⟩ ↦
    (isPoleBounded ⊤ ⊤).prop_of_iso e (isPoleBounded_const ⊤ ⊤ E)
  choose φ hφ using (isPoleBounded_top_iff hU).mp hC
  obtain ⟨e, -⟩ := C.exists_const_iso_of_modification_eq_map φ
    fun j ↦ (congrArg Iso.hom (hφ j)).symm
  exact ⟨_, ⟨e⟩⟩

/-- Restricting the modifications to smaller opens keeps the bounds on the poles. -/
theorem isPoleBounded.restrict {C : ModificationChain n U} (hC : isPoleBounded I J C)
    (h : ∀ j, V j ≤ U j) : isPoleBounded I J ((restrict h).obj C) := fun j ↦ by
  rw [restrict_obj_modification_hom, restrict_obj_modification_inv]
  exact ⟨(hC j).1.restrictOpenHom (h j), (hC j).2.restrictOpenHom (h j)⟩

/-- Replacing the opens `U_j` by equal ones does not change the bounds on the poles. -/
theorem isPoleBounded_restrict_iff_of_eq {C : ModificationChain n U} (h : ∀ j, V j = U j) :
    isPoleBounded I J ((restrict fun j ↦ (h j).le).obj C) ↔ isPoleBounded I J C := by
  obtain rfl : V = U := funext h
  exact (isPoleBounded I J).prop_iff_of_iso (restrictRefl.app C)

/-- Pullback of chains along `g : Y ⟶ X` keeps the bounds on the poles, with the ideals replaced by
their inverse images. This requires `g^* I_j` to be the inverse image ideal, which holds when `I_j`
and its inverse image are ideals of effective Cartier divisors, and similarly for `J_j`. -/
theorem isPoleBounded.pullback {C : ModificationChain n U} (hC : isPoleBounded I J C) (g : Y ⟶ X)
    {W : Fin k → Y.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) [∀ j, IsIso ((I j).pullbackSheafHom g)]
    [∀ j, IsIso ((J j).pullbackSheafHom g)] :
    isPoleBounded (fun j ↦ (I j).comap g) (fun j ↦ (J j).comap g)
      ((ModificationChain.pullback g h).obj C) := fun j ↦ by
  rw [pullback_obj_modification_hom, pullback_obj_modification_inv]
  exact ⟨(hC j).1.pullbackOpenHom g (h j), (hC j).2.pullbackOpenHom g (h j)⟩

/-- Pullback of chains along an isomorphism `g : Y ⟶ X` neither improves nor weakens the bounds on
the poles, with the ideals replaced by their inverse images. -/
theorem isPoleBounded_pullback_iff_of_isIso {C : ModificationChain n U} (g : Y ⟶ X) [IsIso g]
    {W : Fin k → Y.Opens} (hW : ∀ j, W j = g ⁻¹ᵁ U j) :
    isPoleBounded (fun j ↦ (I j).comap g) (fun j ↦ (J j).comap g)
      ((ModificationChain.pullback g fun j ↦ (hW j).le).obj C) ↔ isPoleBounded I J C := by
  refine ⟨fun hC ↦ ?_, fun hC ↦ hC.pullback g _⟩
  have hU (j : Fin k) : U j ≤ inv g ⁻¹ᵁ W j := by
    rw [hW, ← Scheme.Hom.comp_preimage, IsIso.inv_hom_id, Scheme.Hom.id_preimage]
  have h := hC.pullback (inv g) hU
  simp only [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id,
    Scheme.IdealSheafData.comap_id] at h
  exact (isPoleBounded I J).prop_of_iso ((pullbackCompIsoId (IsIso.inv_hom_id g) _ hU).app C) h

/-- **Bounds on poles are local for flat coverings.** Let the opens `U_j` be scheme-theoretically
dense with quasi-compact inclusions, and let `g i : X' i ⟶ X` be a jointly surjective family of flat
morphisms, for instance an open covering. A chain has poles bounded by the `I_j` and `J_j` if and
only if, for every `i`, its pullback to `X' i` has poles bounded by their inverse images. -/
theorem isPoleBounded_iff_of_flat [∀ j, QuasiCompact (ι (U j))]
    [∀ j, IsSchemeTheoreticallyDominant (ι (U j))] {C : ModificationChain n U} {A : Type*}
    {X' : A → Scheme.{u}} {g : ∀ i, X' i ⟶ X} [∀ i, Flat (g i)]
    (hg : ∀ x, ∃ i, x ∈ Set.range (g i)) {W : ∀ i, Fin k → (X' i).Opens}
    (hW : ∀ i j, W i j = g i ⁻¹ᵁ U j) : isPoleBounded I J C ↔
      ∀ i, isPoleBounded (fun j ↦ (I j).comap (g i)) (fun j ↦ (J j).comap (g i))
        ((ModificationChain.pullback (g i) fun j ↦ (hW i j).le).obj C) := by
  simp only [isPoleBounded_iff, pullback_obj_modification_hom, pullback_obj_modification_inv]
  rw [forall_comm]
  refine forall_congr' fun j ↦ (and_congr ?_ ?_).trans forall_and.symm
  -- The bundles of the pullback of a chain are the pullbacks of its bundles by definition.
  all_goals exact hasPolesBoundedBy_iff_of_flat hg fun i ↦ hW i j

/-- **Bounds on poles multiply along a chain.** If the poles of a chain are bounded by the
ideal sheaves `I_l` and `J_l`, then those of the composite `E_a ⤳ E_b` are bounded by the product of
the `I_l` with `a ≤ l < b`, and those of its inverse by the product of the `J_l`. -/
theorem isPoleBounded.composite {C : ModificationChain n U} (hC : isPoleBounded I J C)
    (W : X.Opens) {a b : Fin (k + 1)} (hab : a ≤ b)
    (hW : ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W ≤ U l) :
    (toModuleHom (C.composite W hab hW).hom).HasPolesBoundedBy
        (∏ l with a ≤ l.castSucc ∧ l.castSucc < b, I l) ∧
      (toModuleHom (C.composite W hab hW).inv).HasPolesBoundedBy
        (∏ l with a ≤ l.castSucc ∧ l.castSucc < b, J l) := by
  induction a, b, hab using Fin.le_induction_castSucc with
  | refl a =>
    rw [composite_self, ← (FiniteLocallyFreeSheaf.pullback (ι W)).mapIso_refl]
    exact ⟨hasPolesBoundedBy_toModuleHom_map _ _, hasPolesBoundedBy_toModuleHom_map _ _⟩
  | succ a l hal ih =>
    have hl := hC l
    obtain ⟨h₁, h₂⟩ := ih fun l' h₁ h₂ ↦ hW l' h₁ (h₂.trans l.castSucc_lt_succ)
    rw [composite_succ C W l hal, Fin.filter_le_castSucc_lt_succ_eq_insert hal,
      Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    constructor
    · rw [Iso.trans_hom, asIso_hom, mul_comm]
      exact h₁.toModuleHom_comp (hl.1.restrictOpenHom _)
    · rw [Iso.trans_inv, asIso_inv, ← restrictOpenHom_inv, IsIso.Iso.inv_hom]
      exact (hl.2.restrictOpenHom _).toModuleHom_comp h₂

/-- **Forgetting intermediate bundles.** If the poles of a chain are bounded by the ideal sheaves
`I_l` and `J_l`, then those of the chain `E_{s 0} ⤳ ⋯ ⤳ E_{s k'}` are bounded by the products of the
`I_l` and of the `J_l` with `s j ≤ l < s (j + 1)`. -/
theorem isPoleBounded.coarsen {C : ModificationChain n U} (hC : isPoleBounded I J C)
    {k' : ℕ} {V : Fin k' → X.Opens} (s : Fin (k' + 1) →o Fin (k + 1))
    (hV : ∀ (j : Fin k') (l : Fin k), s j.castSucc ≤ l.castSucc → l.castSucc < s j.succ →
      V j ≤ U l) :
    isPoleBounded (fun j ↦ ∏ l with s j.castSucc ≤ l.castSucc ∧ l.castSucc < s j.succ, I l)
      (fun j ↦ ∏ l with s j.castSucc ≤ l.castSucc ∧ l.castSucc < s j.succ, J l)
      ((ModificationChain.coarsen s hV).obj C) := fun j ↦ by
  rw [coarsen_obj_modification]
  exact hC.composite (V j) (s.monotone.imp j.castSucc_le_succ) (hV j)

open MonoidalCategory MonoidalLeftAction in
/-- Tensoring a chain with a line bundle does not change the bounds on its poles. -/
@[simp]
theorem isPoleBounded_actionObj_iff (L : InvertibleSheaf X) {C : ModificationChain n U} :
    isPoleBounded I J (L ⊙ₗ C) ↔ isPoleBounded I J C := by
  have key (L : InvertibleSheaf X) {C : ModificationChain n U} (hC : isPoleBounded I J C) :
      isPoleBounded I J (L ⊙ₗ C) := fun j ↦ by
    rw [actionObj_modification, tensorOpenIso_hom, tensorOpenIso_inv]
    exact ⟨(hC j).1.tensorOpenHom _, (hC j).2.tensorOpenHom _⟩
  -- The converse is the same statement for the dual line bundle. By definition, the functor
  -- `(curriedAction _ _).obj K` sends `C` to `K ⊙ₗ C`.
  refine ⟨fun h ↦ ?_, key L⟩
  exact (isPoleBounded I J).prop_of_iso ((αₗ L.dual L C).symm ≪≫
    ((curriedAction _ _).mapIso (InvertibleSheaf.dualTensorUnitIso L)).app C ≪≫ λₗ C) (key L.dual h)

/-- **Bounds on the poles of a chain are closed conditions on the base.** Let the poles of the
modifications of a chain on `X` and of their inverses be bounded by `I_j * I'_j` and `J_j * J'_j`,
where the `I'_j` and `J'_j` are ideal sheaves of relative effective Cartier divisors on `X` over `S`
which are finite and of finite presentation over `S`. Then there is an ideal sheaf `K` on `S` such
that, for every base change `X'` of `X` along a morphism `t : S' ⟶ S` and all scheme-theoretically
dense opens `W_j` of `X'` over `U_j` with quasi-compact inclusions, the poles of the pullback of the
chain to the `W_j` are bounded by the inverse images of the `I_j` and `J_j` if and only if `t`
factors through `V(K)`. -/
theorem exists_forall_isPoleBounded_pullback_iff {S : Scheme.{u}} {π : X ⟶ S}
    (hI' : ∀ j, (I' j).IsRelativeEffectiveCartier π)
    (hJ' : ∀ j, (J' j).IsRelativeEffectiveCartier π)
    [∀ j, IsFinite ((I' j).subschemeι ≫ π)] [∀ j, IsFinite ((J' j).subschemeι ≫ π)]
    [∀ j, LocallyOfFinitePresentation ((I' j).subschemeι ≫ π)]
    [∀ j, LocallyOfFinitePresentation ((J' j).subschemeι ≫ π)]
    {C : ModificationChain n U} (hC : isPoleBounded (I * I') (J * J') C) :
    ∃ K : S.IdealSheafData, ∀ {S' X' : Scheme.{u}} {t : S' ⟶ S} {g : X' ⟶ X} {π' : X' ⟶ S'}
      (_ : IsPullback g π' π t) {W : Fin k → X'.Opens} (hW : ∀ j, W j ≤ g ⁻¹ᵁ U j)
      [∀ j, QuasiCompact (ι (W j))] [∀ j, IsSchemeTheoreticallyDominant (ι (W j))],
      isPoleBounded (fun j ↦ (I j).comap g) (fun j ↦ (J j).comap g)
        ((ModificationChain.pullback g hW).obj C) ↔ K ≤ t.ker := by
  choose K hK using fun j ↦ exists_forall_hasPolesBoundedBy_pullbackOpenHom_iff (hI' j)
    (isPoleBounded_iff.mp hC j).1
  choose K' hK' using fun j ↦ exists_forall_hasPolesBoundedBy_pullbackOpenHom_iff (hJ' j)
    (isPoleBounded_iff.mp hC j).2
  refine ⟨⨆ j, K j ⊔ K' j, fun H W hW _ _ ↦ ?_⟩
  simp only [isPoleBounded_iff, pullback_obj_modification_hom, pullback_obj_modification_inv,
    iSup_le_iff, sup_le_iff]
  exact forall_congr' fun j ↦ and_congr (hK j H (hW j)) (hK' j H (hW j))

/-- **The poles of a chain are bounded.** Let `X` be quasi-compact and let `U_j` be quasi-compactly
embedded, scheme-theoretically dense opens containing the complements of the zero loci of locally
finitely generated ideal sheaves `I_j`. Then for every chain of modifications defined on the `U_j`,
the poles of the modifications and of their inverses are bounded by `I_j ^ m` for all sufficiently
large `m`. -/
theorem eventually_isPoleBounded_pow [CompactSpace X] [∀ j, QuasiCompact (ι (U j))]
    [∀ j, IsSchemeTheoreticallyDominant (ι (U j))]
    (hI : ∀ j, ∀ W : X.affineOpens, ((I j).ideal W).FG) (hU : ∀ j, (I j).support.compl ≤ U j)
    (C : ModificationChain n U) :
    ∀ᶠ m : ℕ in Filter.atTop, isPoleBounded (fun j ↦ I j ^ m) (fun j ↦ I j ^ m) C :=
  Filter.eventually_all.mpr fun j ↦ (eventually_hasPolesBoundedBy_pow (hI j) (hU j) _).and
    (eventually_hasPolesBoundedBy_pow (hI j) (hU j) _)

end ModificationChain

namespace FramedModificationChain

/-- **Framed chains without poles are trivial.** If restriction to each of the opens `U_j` is
faithful, a framed chain has no poles in either direction if and only if it is isomorphic to the
trivial one. -/
theorem isPoleBounded_top_iff_nonempty_iso_trivial
    (hU : ∀ j, (FiniteLocallyFreeSheaf.pullback (ι (U j))).Faithful)
    {C : FramedModificationChain n U} :
    ModificationChain.isPoleBounded ⊤ ⊤ C.toModificationChain ↔ Nonempty (trivial n U ≅ C) := by
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ (ModificationChain.isPoleBounded ⊤ ⊤).prop_of_iso
    ((forget n U).mapIso e) (ModificationChain.isPoleBounded_trivial ⊤ ⊤)⟩
  choose φ hφ using (ModificationChain.isPoleBounded_top_iff hU).mp h
  exact C.nonempty_iso_trivial_of_modification_eq_map φ fun j ↦ (congrArg Iso.hom (hφ j)).symm

end FramedModificationChain

end TauCeti.AlgebraicGeometry
