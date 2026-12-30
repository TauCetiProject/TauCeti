/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Framed
public import TauCeti.AlgebraicGeometry.VectorBundle.PoleBound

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
* `TauCeti.AlgebraicGeometry.FramedModificationChain.isPoleBounded_top_iff_nonempty_iso_trivial`: if
  restriction to the `U_j` is faithful, a framed chain has no poles if and only if it is trivial;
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
    -- The components of `modificationIso` are the modifications, by definition.
    have h₁ : (D.modification j).hom =
        (FiniteLocallyFreeSheaf.pullback (ι (U j))).map (e.inv.app j.castSucc) ≫
          (C.modification j).hom ≫
            (FiniteLocallyFreeSheaf.pullback (ι (U j))).map (e.hom.app j.succ) :=
      (NatTrans.naturality_1 (modificationIso n U j).hom e).symm
    have h₂ : (D.modification j).inv =
        (FiniteLocallyFreeSheaf.pullback (ι (U j))).map (e.inv.app j.succ) ≫
          (C.modification j).inv ≫
            (FiniteLocallyFreeSheaf.pullback (ι (U j))).map (e.hom.app j.castSucc) :=
      (NatTrans.naturality_1 (modificationIso n U j).inv e).symm
    rw [h₁, h₂]
    simp only [toModuleHom_comp, toModuleHom_map]
    exact ⟨((hC j).1.comp_map _).map_comp _, ((hC j).2.comp_map _).map_comp _⟩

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
