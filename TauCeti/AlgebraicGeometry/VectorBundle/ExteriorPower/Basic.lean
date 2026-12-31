/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.LocallyFree
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Quasicoherent
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.LinearAlgebra.ExteriorPower.BaseChange

/-!
# Exterior powers of finite locally free sheaves on a scheme

The `n`-th exterior power of `𝒪_X`-modules (`SheafOfModules.exteriorPower X.sheaf n`) preserves
finite local freeness (`SheafOfModules.isFiniteLocallyFree_exteriorPower`), so it restricts to an
endofunctor `FiniteLocallyFreeSheaf.exteriorPower X n` of the category of finite locally free
sheaves on `X`. A basis of `E` with `r` elements over an open `U` induces a basis of `⋀ⁿ E` over
`U` indexed by the `n`-element subsets of the basis, so the rank of `⋀ⁿ E` at `x` is
`(E.rank x).choose n`. In particular, if `E` has constant rank `r`, then `⋀ʳ E` has rank one
at every point. When the local rings of `X` are domains, every exterior power of a monomorphism is
a monomorphism.

At each point, taking an exterior power commutes with passing to the stalk.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerStalkEquiv`: the stalk of
  the exterior power is the exterior power of the stalk, matching wedges of germs;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower X n`: the `n`-th exterior power
  of finite locally free sheaves on `X`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerFreeIso`: the exterior power of
  a finite free sheaf as the free sheaf on subsets of its basis;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_exteriorPower_apply`: the rank of
  `⋀ⁿ E` at `x` is `(E.rank x).choose n`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_exteriorPower_eq_one`: if `E` has
  constant rank `r`, then `⋀ʳ E` has rank one;
* `FiniteLocallyFreeSheaf.isZero_exteriorPower_obj_iff_forall_rank_lt`: the vanishing criterion
  for `⋀ⁿ E` in terms of the rank of `E` at each point;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.mono_exteriorPower_map`: when the local rings
  of `X` are domains, `⋀ⁿ φ` is a monomorphism for every monomorphism `φ`.

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter II, Exercise 5.16
-/

public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace FiniteLocallyFreeSheaf

variable (X : Scheme.{u})

/-- The `n`-th exterior power of finite locally free sheaves on a scheme `X`, computed as the
exterior power of the underlying `𝒪_X`-modules. -/
def exteriorPower (n : ℕ) : FiniteLocallyFreeSheaf X ⥤ FiniteLocallyFreeSheaf X :=
  (Scheme.Modules.isFiniteLocallyFree X).lift
    ((Scheme.Modules.isFiniteLocallyFree X).ι ⋙ SheafOfModules.exteriorPower X.sheaf n)
    fun E ↦ SheafOfModules.isFiniteLocallyFree_exteriorPower E.obj n E.property

variable {X}

/-- The underlying sheaf of the `n`-th exterior power of a finite locally free sheaf is the `n`-th
exterior power of its underlying `𝒪_X`-module. -/
@[simp]
lemma exteriorPower_obj_obj (n : ℕ) (E : FiniteLocallyFreeSheaf X) :
    ((exteriorPower X n).obj E).obj = (SheafOfModules.exteriorPower X.sheaf n).obj E.obj :=
  (rfl)

/-- Wedge a tuple of sections of a vector bundle over the same open set. -/
def exteriorPowerMk (E : FiniteLocallyFreeSheaf X) (n : ℕ) (U : X.Opens)
    (s : Fin n → Γ(E.obj, U)) : Γ(((exteriorPower X n).obj E).obj, U) :=
  E.obj.exteriorPowerMk (R := X.sheaf) (Opposite.op U) s

/-- The stalk of the exterior power of a vector bundle is the exterior power of its stalk. -/
def exteriorPowerStalkEquiv (E : FiniteLocallyFreeSheaf X) (x : X) (n : ℕ) :
    ((exteriorPower X n).obj E).obj.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      ⋀[X.presheaf.stalk x]^n (E.obj.presheaf.stalk x) :=
  E.obj.exteriorPowerStalkEquiv (R := X.sheaf) x n

theorem exteriorPowerMk_def (E : FiniteLocallyFreeSheaf X) (n : ℕ) (U : X.Opens)
    (s : Fin n → Γ(E.obj, U)) :
    E.exteriorPowerMk n U s ≍ E.obj.exteriorPowerMk (R := X.sheaf) (Opposite.op U) s := HEq.rfl

theorem exteriorPowerStalkEquiv_def (E : FiniteLocallyFreeSheaf X) (x : X) (n : ℕ) :
    E.exteriorPowerStalkEquiv x n ≍ E.obj.exteriorPowerStalkEquiv (R := X.sheaf) x n := HEq.rfl

/-- The alternating map taking local sections to their wedge. -/
def exteriorPowerAlternatingMap (E : FiniteLocallyFreeSheaf X) (n : ℕ) (U : X.Opens) :
    Γ(E.obj, U) [⋀^Fin n]→ₗ[Γ(X, U)] Γ(((exteriorPower X n).obj E).obj, U) :=
  E.obj.exteriorPowerAlternatingMap (R := X.sheaf) n (Opposite.op U)

@[simp] theorem exteriorPowerAlternatingMap_apply (E : FiniteLocallyFreeSheaf X)
    (n : ℕ) (U : X.Opens) (s : Fin n → Γ(E.obj, U)) :
    E.exteriorPowerAlternatingMap n U s = E.exteriorPowerMk n U s :=
  E.obj.exteriorPowerAlternatingMap_apply (R := X.sheaf) n (Opposite.op U) s

@[simp] theorem restrict_exteriorPowerMk (E : FiniteLocallyFreeSheaf X)
    {U V : X.Opens} (i : V ⟶ U) (n : ℕ) (s : Fin n → Γ(E.obj, U)) :
    ((exteriorPower X n).obj E).obj.presheaf.map i.op (E.exteriorPowerMk n U s) =
      E.exteriorPowerMk n V (fun j ↦ E.obj.presheaf.map i.op (s j)) :=
  SheafOfModules.exteriorPower_obj_map_mk (R := X.sheaf) E.obj i.op s

-- Apply the bundle map before exteriorPower_map_hom unfolds the underlying sheaf map.
@[simp↓] theorem exteriorPower_map_app_exteriorPowerMk {E F : FiniteLocallyFreeSheaf X}
    (f : E ⟶ F) (n : ℕ) (U : X.Opens) (s : Fin n → Γ(E.obj, U)) :
    ((exteriorPower X n).map f).hom.app U (E.exteriorPowerMk n U s) =
      F.exteriorPowerMk n U (f.hom.app U ∘ s) :=
  SheafOfModules.exteriorPower_map_val_app_mk (R := X.sheaf) n f.hom (Opposite.op U) s

/-- The exterior power comparison at a stalk commutes with bundle morphisms. -/
theorem exteriorPowerStalkEquiv_naturality {E F : FiniteLocallyFreeSheaf X}
    (f : E ⟶ F) (x : X) (n : ℕ) :
    (F.exteriorPowerStalkEquiv x n).toLinearMap ∘ₗ
        PresheafOfModules.stalkMapCommRing (S := X.sheaf.obj) x
          ((exteriorPower X n).map f).hom.val =
      _root_.exteriorPower.map n
        (PresheafOfModules.stalkMapCommRing (S := X.sheaf.obj) x f.hom.val) ∘ₗ
          (E.exteriorPowerStalkEquiv x n).toLinearMap :=
  E.obj.exteriorPowerStalkEquiv_naturality (R := X.sheaf) x n f.hom

/-- The germ of a wedge of sections corresponds to the wedge of their germs. -/
@[simp] theorem exteriorPowerStalkEquiv_symm_ιMulti_germ (E : FiniteLocallyFreeSheaf X)
    (x : X) (n : ℕ) (U : X.Opens) (h : x ∈ U) (s : Fin n → Γ(E.obj, U)) :
    (E.exteriorPowerStalkEquiv x n).symm (_root_.exteriorPower.ιMulti (X.presheaf.stalk x) n
      (fun i ↦ E.obj.presheaf.germ U x h (s i))) =
        ((exteriorPower X n).obj E).obj.presheaf.germ U x h (E.exteriorPowerMk n U s) :=
  E.obj.exteriorPowerStalkEquiv_symm_ιMulti_germ (R := X.sheaf) x n U h s

/-- The stalk comparison carries the germ of a wedge to the wedge of the germs. -/
@[simp] theorem exteriorPowerStalkEquiv_germ_mk (E : FiniteLocallyFreeSheaf X)
    (x : X) (n : ℕ) (U : X.Opens) (h : x ∈ U) (s : Fin n → Γ(E.obj, U)) :
    E.exteriorPowerStalkEquiv x n
      (((exteriorPower X n).obj E).obj.presheaf.germ U x h (E.exteriorPowerMk n U s)) =
        _root_.exteriorPower.ιMulti (X.presheaf.stalk x) n
          (fun i ↦ E.obj.presheaf.germ U x h (s i)) :=
  E.obj.exteriorPowerStalkEquiv_germ_mk (R := X.sheaf) x n U h s

/-- The exterior power of a free sheaf, expressed in the finite locally free category. -/
noncomputable def exteriorPowerFreeIso (X : Scheme.{u}) (I : Type u) [LinearOrder I] [Finite I]
    (n : ℕ) :
    (exteriorPower X n).obj (free X I) ≅ free X (Set.powersetCard I n) :=
  ObjectProperty.isoMk _
    (eqToIso (by simp only [exteriorPower_obj_obj, free_obj]; rfl) ≪≫
      SheafOfModules.exteriorPowerFreeIso (R := X.sheaf) I n ≪≫
      eqToIso (free_obj X (Set.powersetCard I n)).symm)

/-- The `n`-th exterior power acts on morphisms of finite locally free sheaves through the `n`-th
exterior power of the underlying morphisms of `𝒪_X`-modules. -/
@[simp]
lemma exteriorPower_map_hom (n : ℕ) {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) :
    ((exteriorPower X n).map φ).hom =
      eqToHom (exteriorPower_obj_obj n E) ≫ (SheafOfModules.exteriorPower X.sheaf n).map φ.hom ≫
        eqToHom (exteriorPower_obj_obj n F).symm := by
  -- Both `eqToHom`s are identities, but `simp` cannot remove them: the module category of
  -- `X.sheaf` is that of `X.Modules` only after unfolding `Scheme.sheaf`.
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Exterior powers of a monomorphism are monomorphisms.** If the local rings of `X` are domains,
the `n`-th exterior power `⋀ⁿ φ : ⋀ⁿ E ⟶ ⋀ⁿ F` of a monomorphism `φ : E ⟶ F` of finite locally free
sheaves is a monomorphism: on stalks it is the exterior power of an injective map out of a free
module over a domain (`TauCeti.exteriorPower.map_injective_of_isDomain`). -/
theorem mono_exteriorPower_map [∀ x : X, IsDomain (X.presheaf.stalk x)] (n : ℕ)
    {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) [Mono φ.hom] :
    Mono ((SheafOfModules.exteriorPower X.sheaf n).map φ.hom) := by
  refine (SheafOfModules.mono_iff_forall_injective_stalkMapCommRing _).mpr fun x ↦ ?_
  -- The stalk maps are stated for the underlying presheaves of `X.sheaf` and `E`, whose stalks are
  -- those of `X.presheaf` and `E.obj.presheaf`; restate the instances there.
  have : IsDomain (TopCat.Presheaf.stalk (C := CommRingCat) X.sheaf.obj x) :=
    inferInstanceAs (IsDomain (X.presheaf.stalk x))
  have : Module.Free (TopCat.Presheaf.stalk (C := CommRingCat) X.sheaf.obj x)
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) E.obj.val.presheaf x) :=
    inferInstanceAs (Module.Free (X.presheaf.stalk x) (E.obj.presheaf.stalk x))
  -- On stalks, `⋀ⁿ φ` is `⋀ⁿ` of the stalk map of `φ`, up to `exteriorPowerStalkEquiv`.
  have hnat := SheafOfModules.exteriorPowerStalkEquiv_naturality E.obj x n φ.hom
  intro a b hab
  refine (E.obj.exteriorPowerStalkEquiv x n).injective
    (TauCeti.exteriorPower.map_injective_of_isDomain
      ((SheafOfModules.mono_iff_forall_injective_stalkMapCommRing φ.hom).mp ‹_› x) n ?_)
  exact (LinearMap.congr_fun hnat a).symm.trans
    ((congrArg (F.obj.exteriorPowerStalkEquiv x n) hab).trans (LinearMap.congr_fun hnat b))

/-- The rank of the `n`-th exterior power of a finite locally free sheaf `E` at `x` is
`(E.rank x).choose n`. -/
@[simp]
theorem rank_exteriorPower_apply (n : ℕ) (E : FiniteLocallyFreeSheaf X) (x : X) :
    ((exteriorPower X n).obj E).rank x = (E.rank x).choose n := by
  classical
  obtain ⟨U, hx, σ, hσ, hI⟩ := E.exists_generatingSections x
  let _ : LinearOrder σ.I := linearOrderOfSTO WellOrderingRel
  -- A basis of `E` over `U` induces a basis of `⋀ⁿ E` over `U` indexed by its `n`-element subsets.
  -- Its instance arguments are passed explicitly: instance search does not see through
  -- `exteriorPower_obj_obj` to recognize the restriction of `⋀ⁿ E` they are stated for.
  rw [@rank_apply_eq_natCard _ ((exteriorPower X n).obj E) _ _ hx (σ.exteriorPower n)
      (SheafOfModules.GeneratingSections.isIso_exteriorPower_π (R := X.sheaf) σ n),
    E.rank_apply_eq_natCard hx σ]
  exact (congrArg Nat.card
    (SheafOfModules.GeneratingSections.exteriorPower_I (R := X.sheaf) σ n)).trans
      (Set.powersetCard.card _ _)

/-- The top exterior power of a finite locally free sheaf of constant rank `k` has rank one. -/
theorem rank_exteriorPower_eq_one {k : ℕ} {E : FiniteLocallyFreeSheaf X} (hk : ∀ x, E.rank x = k)
    (x : X) : ((exteriorPower X k).obj E).rank x = 1 := by
  rw [rank_exteriorPower_apply, hk, Nat.choose_self]

/-- The `n`-th exterior power of a finite locally free sheaf vanishes exactly when the rank
of the sheaf is less than `n` at every point. -/
theorem isZero_exteriorPower_obj_iff_forall_rank_lt (E : FiniteLocallyFreeSheaf X) (n : ℕ) :
    Limits.IsZero ((SheafOfModules.exteriorPower X.sheaf n).obj E.obj) ↔ ∀ x, E.rank x < n := by
  rw [← exteriorPower_obj_obj]
  refine (isZero_obj_iff_forall_rank_eq_zero ((exteriorPower X n).obj E)).trans ?_
  simp only [rank_exteriorPower_apply, Nat.choose_eq_zero_iff]

end FiniteLocallyFreeSheaf

end

end AlgebraicGeometry

end TauCeti
