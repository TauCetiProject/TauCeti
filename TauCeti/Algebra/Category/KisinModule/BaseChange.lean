/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.KisinModule.Basic

/-!
# Base change of Kisin modules

Let `f : S → S'` be a homomorphism of commutative rings with endomorphisms `σ` and `σ'` such that
`σ' ∘ f = f ∘ σ`, and let `E ∈ S` and `E' ∈ S'` be such that `f E` divides `E'`, for instance because
`f E` is a unit multiple of `E'`. Extension of scalars along `f` carries a `σ`-semilinear
endomorphism `φ` of `E`-height at most `h` to the `σ'`-semilinear endomorphism `s ⊗ m ↦ σ' s ⊗ φ m`
of `E'`-height at most `h` (`TauCeti.KisinModule.hasHeightLE_mapSemilinear`). This gives a functor
from Kisin modules over `(S, σ, E)` to Kisin modules over `(S', σ', E')`
(`TauCeti.KisinModule.baseChange`), which preserves the bound on the height
(`TauCeti.KisinModule.baseChangeHeightLE`).

No flatness of `f` is needed: when `E'` is a non-zero-divisor, the linearized Frobenius of the base
change is injective by `TauCeti.KisinModule.linearization_injective`, because the modules are free
of finite rank.

## References

* J. Anschütz and A.-C. Le Bras, *Prismatic Dieudonné theory*, arXiv:1907.10525v4, §4.1.
* B. Bhatt, M. Morrow and P. Scholze, *Integral p-adic Hodge theory*, arXiv:1602.03148v3,
  Definition 4.22.
-/

public section

noncomputable section

open CategoryTheory
open scoped ChangeOfRings

universe u

namespace TauCeti.KisinModule

variable {S S' : Type u} [CommRing S] [CommRing S'] {σ : S →+* S} {σ' : S' →+* S'} {E : S} {E' : S'}
  {f : S →+* S'}

/-- If `f E` divides `E'`, extension of scalars along `f` carries a semilinear endomorphism of
`E`-height at most `h` to one of `E'`-height at most `h`. -/
theorem hasHeightLE_mapSemilinear (hσ : σ'.comp f = f.comp σ) (hE : f E ∣ E') {M : ModuleCat.{u} S}
    {φ : M →ₛₗ[σ] M} {h : ℕ} (hφ : φ.HasHeightLE E h) :
    (ModuleCat.ExtendScalars.mapSemilinear f hσ φ).HasHeightLE E' h := by
  obtain ⟨c, rfl⟩ := hE
  set P := Submodule.span S' (Set.range (ModuleCat.ExtendScalars.mapSemilinear f hσ φ))
  -- `1 ⊗ (E ^ h • m)` lies in the span of the elements `1 ⊗ φ m'`.
  have hone (m : M) : f E ^ h • ModuleCat.ExtendScalars.oneTmul f M m ∈ P := by
    have hm := Submodule.image_span_subset_span (ModuleCat.ExtendScalars.oneTmul f M)
      (Set.range φ) ⟨_, LinearMap.hasHeightLE_iff.mp hφ m, rfl⟩
    rw [map_smulₛₗ, map_pow] at hm
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨_, ⟨m', rfl⟩, rfl⟩
    exact ⟨_, ModuleCat.ExtendScalars.mapSemilinear_oneTmul hσ φ m'⟩
  refine LinearMap.hasHeightLE_iff.mpr fun x ↦ ?_
  have hx : x ∈ Submodule.span S' (Set.range (ModuleCat.ExtendScalars.oneTmul f M)) := by
    rw [ModuleCat.ExtendScalars.span_range_oneTmul]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    rw [mul_pow, mul_comm, mul_smul]
    exact P.smul_mem _ (hone m)
  | zero => simp
  | add x y _ _ hx hy => simpa only [smul_add] using P.add_mem hx hy
  | smul a x _ hx => simpa only [smul_comm a] using P.smul_mem a hx

/-- The base change of a Kisin module along a homomorphism `f` commuting with the Frobenii such that
`f E` divides `E'`: the module `S' ⊗_{S,f} M` with Frobenius `s ⊗ m ↦ σ' s ⊗ φ m`. -/
@[expose] def baseChangeObj (hσ : σ'.comp f = f.comp σ) (hE : f E ∣ E') (M : KisinModule σ E) :
    KisinModule σ' E' where
  toModuleCat := (ModuleCat.extendScalars f).obj M.toModuleCat
  free := .of_basis (ModuleCat.ExtendScalars.basis f (Module.Free.chooseBasis S M))
  finite := .of_basis (ModuleCat.ExtendScalars.basis f (Module.Free.chooseBasis S M))
  frobenius := ModuleCat.ExtendScalars.mapSemilinear f hσ M.frobenius
  exists_hasHeightLE := M.exists_hasHeightLE.imp fun _ ↦ hasHeightLE_mapSemilinear hσ hE

@[simp]
theorem baseChangeObj_frobenius_tmul (hσ : σ'.comp f = f.comp σ) (hE : f E ∣ E')
    (M : KisinModule σ E) (s : S') (m : M) :
    (M.baseChangeObj hσ hE).frobenius (s ⊗ₜ[S,f] m) = σ' s ⊗ₜ[S,f] M.frobenius m :=
  ModuleCat.ExtendScalars.mapSemilinear_tmul hσ M.frobenius s m

/-- Base change does not increase the height. -/
theorem hasHeightLE_baseChangeObj_frobenius (hσ : σ'.comp f = f.comp σ) (hE : f E ∣ E')
    {M : KisinModule σ E} {h : ℕ} (hM : M.frobenius.HasHeightLE E h) :
    (M.baseChangeObj hσ hE).frobenius.HasHeightLE E' h :=
  hasHeightLE_mapSemilinear hσ hE hM

/-- The extension of scalars of a morphism of Kisin modules commutes with the Frobenii. -/
theorem map_baseChangeObj_frobenius (hσ : σ'.comp f = f.comp σ) (hE : f E ∣ E')
    {M N : KisinModule σ E} (g : M ⟶ N) (x : M.baseChangeObj hσ hE) :
    ((ModuleCat.extendScalars f).map (ModuleCat.ofHom g.hom)).hom
        ((M.baseChangeObj hσ hE).frobenius x) =
      (N.baseChangeObj hσ hE).frobenius
        (((ModuleCat.extendScalars f).map (ModuleCat.ofHom g.hom)).hom x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    refine (congrArg _ (map_add _ x y)).trans <| (map_add _ _ _).trans <|
      (congrArg₂ (· + ·) hx hy).trans ?_
    exact ((congrArg _ (map_add _ x y)).trans (map_add _ _ _)).symm
  | tmul s m =>
    refine (congrArg _ (baseChangeObj_frobenius_tmul hσ hE M s m)).trans <|
      (ModuleCat.ExtendScalars.map_tmul f _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (ModuleCat.ExtendScalars.map_tmul f _ s m)).symm
    refine Eq.trans ?_ (baseChangeObj_frobenius_tmul hσ hE N s (g.hom m)).symm
    exact congrArg (σ' s ⊗ₜ[S,f] ·) (g.hom_frobenius m)

/-- **Base change of Kisin modules** along a homomorphism `f` commuting with the Frobenii such that
`f E` divides `E'`. -/
@[expose, simps obj] def baseChange (hσ : σ'.comp f = f.comp σ) (hE : f E ∣ E') :
    KisinModule σ E ⥤ KisinModule σ' E' where
  obj M := M.baseChangeObj hσ hE
  map {M N} g := ofHom (M := M.baseChangeObj hσ hE) (N := N.baseChangeObj hσ hE)
    ((ModuleCat.extendScalars f).map (ModuleCat.ofHom g.hom)).hom
    (map_baseChangeObj_frobenius hσ hE g)
  map_id M := hom_ext <| congrArg ModuleCat.Hom.hom <|
    (ModuleCat.extendScalars f).map_id M.toModuleCat
  map_comp g g' := hom_ext <| congrArg ModuleCat.Hom.hom <|
    (ModuleCat.extendScalars f).map_comp (ModuleCat.ofHom g.hom) (ModuleCat.ofHom g'.hom)

@[simp]
theorem baseChange_map_hom (hσ : σ'.comp f = f.comp σ) (hE : f E ∣ E') {M N : KisinModule σ E}
    (g : M ⟶ N) : ((baseChange hσ hE).map g).hom =
      ((ModuleCat.extendScalars f).map (ModuleCat.ofHom g.hom)).hom := (rfl)

/-- Base change as a functor between the categories of Kisin modules of height at most `h`. -/
@[expose] def baseChangeHeightLE (hσ : σ'.comp f = f.comp σ) (hE : f E ∣ E') (h : ℕ) :
    (heightLE σ E h).FullSubcategory ⥤ (heightLE σ' E' h).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ baseChange hσ hE) fun M ↦ heightLE_iff.mpr <|
    hasHeightLE_baseChangeObj_frobenius hσ hE (heightLE_iff.mp M.property)

end TauCeti.KisinModule
