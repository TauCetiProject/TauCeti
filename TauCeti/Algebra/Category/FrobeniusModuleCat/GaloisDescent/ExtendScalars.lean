/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.Basic
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.MulSemiringAction

/-!
# Canonical Galois descent data on scalar extensions

Given an extension of commutative rings `K → L` with a `K`-linear `MulSemiringAction` of a group `G`
on `L` intertwined by `τ : L ≃+* L` via a group automorphism `γ`,
this file constructs the canonical Galois descent data
`ofExtendScalars` on `(extendScalars (algebraMap K L) h).obj M` acting on the left tensor factor
by `g • (a ⊗ₜ m) = (g • a) ⊗ₜ m`. When `K` is the `G`-fixed field of `L`
(`Algebra.IsInvariant K L G`), descending this data recovers `M` up to canonical horizontal
isomorphism (`descendOfExtendScalarsIso`).
-/

public noncomputable section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

section CommRing

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  {σ : K →+* K} {τ : L →+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  (M : FrobeniusModuleCat (σ : K →+* K))

open _root_.ModuleCat (extendScalarsRep extendScalarsRep_tmul
  extendScalarsRep_map_smul)

/-- The coefficient action of a monoid intertwined by Frobenius also intertwines the
scalar-extended Frobenius. -/
theorem extendScalarsRep_frobenius
    (G : Type*) [Monoid G] [MulSemiringAction G L] [SMulCommClass G K L]
    (γ : G → G) (hτ : ∀ (g : G) (a : L), γ g • τ a = τ (g • a)) (g : G)
    (v : (ModuleCat.extendScalars (algebraMap K L)).obj M.carrier) :
    extendScalarsRep (L := L) G M.carrier (γ g)
        (((extendScalars (algebraMap K L) h).obj M).frobenius v) =
      ((extendScalars (algebraMap K L) h).obj M).frobenius
        (extendScalarsRep (L := L) G M.carrier g v) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy =>
    erw [map_add, map_add, hx, hy, map_add, map_add]
    -- Restricting scalars preserves the underlying addition.
    rfl
  | tmul a m =>
    -- The tensor uses L restricted along algebraMap, while the Frobenius acts on L.
    -- Unfold this restriction and the coercion of τ to a ring homomorphism.
    erw [extendScalars_frobenius_tmul, extendScalarsRep_tmul, extendScalarsRep_tmul,
      extendScalars_frobenius_tmul, hτ]

end CommRing

namespace GaloisDescentData

section CommRing

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G K L]
  (γ : G ≃* G) {σ : K →+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  (M : FrobeniusModuleCat (σ : K →+* K))

open _root_.ModuleCat (extendScalarsRep extendScalarsRep_tmul
  extendScalarsRep_map_smul)

/-- The canonical Galois descent data on the scalar extension
`(extendScalars (algebraMap K L) h).obj M`, acting on the left factor by `g • (a ⊗ₜ m) =
(g • a) ⊗ₜ m`. -/
def ofExtendScalars (hτ : ∀ (g : G) (a : L), γ g • τ a = τ (g • a)) :
    GaloisDescentData G K γ ((extendScalars (algebraMap K L) h).obj M) where
  representation := extendScalarsRep (L := L) G M.carrier
  map_smul := extendScalarsRep_map_smul G M.carrier
  representation_frobenius := extendScalarsRep_frobenius h M G γ hτ

/-- The descent action agrees on every vector with the coefficient action. -/
theorem ofExtendScalars_representation (hτ : ∀ (g : G) (a : L), γ g • τ a = τ (g • a))
    (g : G) : (ofExtendScalars G γ h M hτ).representation g =
      ModuleCat.extendScalarsRep (L := L) G M.carrier g := (rfl)

/-- On pure tensors, `ofExtendScalars` acts on the scalar factor. -/
@[simp]
theorem ofExtendScalars_representation_tmul (hτ : ∀ (g : G) (a : L), γ g • τ a = τ (g • a))
    (g : G) (a : L) (m : M.carrier) :
    (ofExtendScalars G γ h M hτ).representation g (a ⊗ₜ[K,algebraMap K L] m) =
      (g • a) ⊗ₜ[K,algebraMap K L] m := by
  exact ModuleCat.extendScalarsRep_tmul G M.carrier g a m

/-- A scalar-extended horizontal map commutes with the canonical coefficient actions. -/
theorem ofExtendScalars_isEquivariant (hτ : ∀ (g : G) (a : L), γ g • τ a = τ (g • a))
    {N : FrobeniusModuleCat (σ : K →+* K)} (f : M ⟶ N) :
    (ofExtendScalars G γ h M hτ).IsEquivariant (ofExtendScalars G γ h N hτ)
      ((extendScalars (algebraMap K L) h).map f) := by
  rw [isEquivariant_iff]
  intro g v
  induction v using TensorProduct.inductionOn with
  | add x y hx hy =>
    erw [map_add, map_add, hx, hy, map_add, map_add]
    -- Restricting scalars preserves the underlying addition.
    rfl
  | tmul a m =>
    -- Unfold the restricted carrier to identify its pure tensors.
    erw [extendScalars_map_hom_f_tmul, ofExtendScalars_representation_tmul,
      ofExtendScalars_representation_tmul, extendScalars_map_hom_f_tmul]

end CommRing

end GaloisDescentData

open GaloisDescentData

section Field

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  (G : Type*) [Group G] [MulSemiringAction G L]
  [SMulCommClass G K L]
  (γ : G ≃* G) {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  (M : FrobeniusModuleCat (σ : K →+* K))
  (hτ : ∀ (g : G) (a : L), γ g • τ a = τ (g • a))

private def toDescendOfExtendScalarsLinear :
    M.carrier →ₗ[K] ((ofExtendScalars G γ h M hτ).descend h).carrier :=
  ((ModuleCat.extendRestrictScalarsAdj (algebraMap K L)).unit.app M.carrier).hom.codRestrict
    (ofExtendScalars G γ h M hτ).representation.invariants fun m g ↦ by
      -- The adjunction unit takes values in the restricted carrier of the extension.
      erw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
      exact (ofExtendScalars_representation_tmul G γ h M hτ g (1 : L) m).trans (by rw [smul_one])

@[simp] private theorem toDescendOfExtendScalarsLinear_apply_val (m : M.carrier) :
    (toDescendOfExtendScalarsLinear G γ h M hτ m).val =
      (1 : L) ⊗ₜ[K,algebraMap K L] m :=
  ModuleCat.extendRestrictScalarsAdj_unit_app_apply (algebraMap K L) M.carrier m

private theorem toDescendOfExtendScalarsLinear_injective :
    Function.Injective (toDescendOfExtendScalarsLinear G γ h M hτ) := by
  apply (LinearMap.injective_codRestrict_iff _).mpr
  intro x y he
  apply ModuleCat.ExtendScalars.oneTmul_injective (S := L) M.carrier
  -- Here he uses the linear map underlying the unit in the restricted module.
  erw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply,
    ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at he
  rw [ModuleCat.ExtendScalars.oneTmul_apply, ModuleCat.ExtendScalars.oneTmul_apply]
  exact he

variable [Algebra.IsInvariant K L G]

private theorem toDescendOfExtendScalarsLinear_surjective :
    Function.Surjective (toDescendOfExtendScalarsLinear G γ h M hτ) := by
  rintro ⟨x, hx⟩
  obtain ⟨m, hm⟩ :=
    (ModuleCat.extendScalarsRep_fixed_iff (L := L) G M.carrier x).mp hx
  refine ⟨m, Subtype.ext ?_⟩
  rw [toDescendOfExtendScalarsLinear_apply_val, hm]

/-- When `K` is the `G`-fixed field of `L`, descending the canonical Galois descent data on the
scalar extension of `M` recovers `M`. -/
def descendOfExtendScalarsIso : M ≅ (ofExtendScalars G γ h M hτ).descend h :=
  let f : M.carrier ⟶ ((ofExtendScalars G γ h M hτ).descend h).carrier :=
    ModuleCat.ofHom (toDescendOfExtendScalarsLinear G γ h M hτ)
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr
    ⟨toDescendOfExtendScalarsLinear_injective G γ h M hτ,
      toDescendOfExtendScalarsLinear_surjective G γ h M hτ⟩
  isoMkOfFrobenius (asIso f) fun m ↦ Subtype.ext <| by
    -- Expose the underlying map of the bundled isomorphism on the descent subtype.
    change (toDescendOfExtendScalarsLinear G γ h M hτ (M.frobenius m)).val =
      (((ofExtendScalars G γ h M hτ).descend h).frobenius
        (toDescendOfExtendScalarsLinear G γ h M hτ m)).val
    rw [descend_frobenius_val, toDescendOfExtendScalarsLinear_apply_val,
      toDescendOfExtendScalarsLinear_apply_val]
    exact (extendScalars_frobenius_one_tmul (algebraMap K L) h M m).symm

/-- The canonical isomorphism `M ≅ (ofExtendScalars ... M).descend h` sends `m` to `1 ⊗ₜ m`. -/
@[simp]
theorem descendOfExtendScalarsIso_hom_val (m : M.carrier) :
    ((descendOfExtendScalarsIso G γ h M hτ).hom.hom.f m).val =
      (1 : L) ⊗ₜ[K,algebraMap K L] m := by
  simp only [descendOfExtendScalarsIso, asIso, isoMkOfFrobenius_hom_hom_f]
  exact (congrArg Subtype.val
    (ModuleCat.ofHom_apply (toDescendOfExtendScalarsLinear G γ h M hτ) m)).trans
      (toDescendOfExtendScalarsLinear_apply_val G γ h M hτ m)

/-- The inverse descent map recovers a vector from its scalar extension. -/
@[simp] theorem descendOfExtendScalarsIso_inv_hom_f_one_tmul
    (m : M.carrier) (hi) :
    (descendOfExtendScalarsIso G γ h M hτ).inv.hom.f
      ⟨(1 : L) ⊗ₜ[K,algebraMap K L] m, hi⟩ = m := by
  let e := descendOfExtendScalarsIso G γ h M hτ
  have he : (⟨(1 : L) ⊗ₜ[K,algebraMap K L] m, hi⟩ :
      ((ofExtendScalars G γ h M hτ).descend h).carrier) = e.hom.hom.f m :=
    Subtype.ext (descendOfExtendScalarsIso_hom_val G γ h M hτ m).symm
  rw [he]
  exact ((forget _).mapIso e).hom_inv_id_apply m

/-- The canonical identification with the descent of scalar extension is natural. -/
@[reassoc]
theorem descendOfExtendScalarsIso_hom_naturality
    {N : FrobeniusModuleCat (σ : K →+* K)} (f : M ⟶ N) :
    f ≫ (descendOfExtendScalarsIso G γ h N hτ).hom =
      (descendOfExtendScalarsIso G γ h M hτ).hom ≫
        (ofExtendScalars G γ h M hτ).descendMap h (ofExtendScalars G γ h N hτ)
          ((extendScalars (algebraMap K L) h).map f)
          (ofExtendScalars_isEquivariant G γ h M hτ f) := by
  apply hom_ext
  apply ModuleCat.hom_ext
  ext v
  apply Subtype.ext
  rw [comp_hom_f, comp_hom_f, ModuleCat.comp_apply, ModuleCat.comp_apply,
    descendMap_val, descendOfExtendScalarsIso_hom_val, descendOfExtendScalarsIso_hom_val]
  exact (extendScalars_map_hom_f_tmul (algebraMap K L) h f 1 v).symm

end Field

end TauCeti.FrobeniusModuleCat
