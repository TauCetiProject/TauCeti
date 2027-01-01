/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SemilinearMap

import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.LinearAlgebra.Exact

/-!
# The sheaf of equivariant semilinear maps into a sheaf of rings

Let `B` be a sheaf of commutative rings on a site with an endomorphism `φ`, and let `ι : A ⟶ B` be a
morphism of sheaves of commutative rings with `ι ≫ φ = ι`, for instance the inclusion of the sheaf
of `φ`-invariant sections. Let `c : L →+* B(T)` be a ring homomorphism to the global sections of
`B`, the sections over a terminal object `T`. Then `L` acts on every `B(U)` through `c`. For an
`L`-module `M` with a semilinear endomorphism `F`, the `L`-linear maps `g : M → B(U)` with

```text
φ (g m) = g (F m)
```

form a sheaf of `A`-modules, which is contravariant in `(M, F)`. It is a submodule of the sheaf of
all `L`-linear maps `M → B(U)` (`TauCeti.SheafOfModules.semilinearMapSheaf`).

The construction needs no relation between `φ` and `c`, and no finiteness of `M`. Its main use is
the following case. Let `L` be commutative and `σ` an automorphism of `L` with `φ ∘ c = c ∘ σ`, let
`D` be a finite free `L`-module with a bijective `σ`-semilinear Frobenius `Φ`, and let `M` be the
dual of `D` with the dual Frobenius `F ℓ = σ ∘ ℓ ∘ Φ⁻¹`. Then `φ ⊗ Φ` is a well-defined endomorphism
of `B(U) ⊗[L] D`, an `L`-linear map `M → B(U)` is an element of `B(U) ⊗[L] D`, and it is equivariant
exactly when this element is fixed by `φ ⊗ Φ`. Maps out of `M` are used instead of the tensor
product because they need no choice of a basis to be glued.

## Main definitions

* `TauCeti.SheafOfModules.equivariantHomSheaf`: the sheaf of `A`-modules of equivariant maps. Its
  sections are built by `equivariantHomSheaf.mk` and read by `equivariantHomSheaf.coe`.
* `TauCeti.SheafOfModules.equivariantHomSheafMap`: a linear map `M' → M` intertwining the
  semilinear endomorphisms induces a morphism between the sheaves of equivariant maps.
* `TauCeti.SheafOfModules.equivariantHomSheafIsoEigensheaf`: if `φ ∘ c = c ∘ σ` and `M` is free of
  rank one, with `F` given by a global section of `A`, then the sheaf of equivariant maps is an
  eigensheaf of `φ`.

## Main results

* `TauCeti.SheafOfModules.mono_equivariantHomSheafMap`,
  `TauCeti.SheafOfModules.exact_equivariantHomSheafMap_app`: the sheaf of equivariant maps carries
  an exact sequence `M'' → M → M' → 0` to a left exact sequence.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti

universe u v₁ u₁ w

noncomputable section

namespace SheafOfModules

open _root_.SheafOfModules (unit)

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] {A B : Sheaf J CommRingCat.{u}}
  {L : Type w} [Semiring L] {T : C} (hT : IsTerminal T) (c : L →+* B.obj.obj (op T))

/-! ### The sheaf of equivariant maps -/

variable {M : Type u} [AddCommMonoid M] [Module L M]
  (ι : A ⟶ B) (φ : B ⟶ B) (hφ : ι ≫ φ = ι) {σ : L →+* L} (F : M →ₛₗ[σ] M)

/-- The equivariant maps, as a submodule of the sheaf of `A`-modules `U ↦ Hom_L(M, B(U))`. -/
-- By definition the sections and restriction maps of the restriction of scalars along `ι` are those
-- of `semilinearMapSheaf hT c M`, and a section `r` of `A` acts on them as `ι r`.
private def equivariantHomSubmodule : ((_root_.SheafOfModules.restrictScalars
    ((sheafCompose J (forget₂ CommRingCat RingCat.{u})).map ι)).obj
      (semilinearMapSheaf hT c M)).Submodule where
  obj U :=
    let E := semilinearMapSheafSectionsEquiv hT c M U
    { carrier := {g : (semilinearMapSheaf hT c M).val.obj U |
        ∀ m, φ.hom.app U (E g m) = E g (F m)}
      add_mem' {g g' : (semilinearMapSheaf hT c M).val.obj U} hg hg' :=
        have h (m : M) : φ.hom.app U (E (g + g') m) = E (g + g') (F m) := by
          rw [map_add, LinearMap.add_apply, map_add, hg m, hg' m, LinearMap.add_apply]
        h
      zero_mem' :=
        have h (m : M) : φ.hom.app U (E 0 m) = E 0 (F m) := by
          rw [map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
        h
      smul_mem' r (g : (semilinearMapSheaf hT c M).val.obj U) hg :=
        have h (m : M) : φ.hom.app U (E (ι.hom.app U r • g) m) = E (ι.hom.app U r • g) (F m) := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, hg m,
            isEigensection_one_iff.mp (isEigensection_app (hT := hT) hφ r), LinearMap.smul_apply,
            smul_eq_mul]
        h }
  map {U V} f (g : (semilinearMapSheaf hT c M).val.obj U) hg m := by
    refine (congrArg _ (semilinearMapSheafSectionsEquiv_map_apply hT c M f g m)).trans ?_
    refine Eq.trans ?_ (semilinearMapSheafSectionsEquiv_map_apply hT c M f g (F m)).symm
    rw [NatTrans.naturality_apply, hg m]
  isSheaf U (g : (semilinearMapSheaf hT c M).val.obj U) hg m := by
    -- `B` is separated, as the sheaf underlying `unit (ringCatSheaf B)`
    refine (unit (ringCatSheaf B)).isSheaf.isSeparated _ _ hg _ _ fun V f hf ↦ ?_
    refine (NatTrans.naturality_apply φ.hom f.op _).symm.trans ?_
    have h (m : M) := semilinearMapSheafSectionsEquiv_map_apply hT c M f.op g m
    exact (congrArg _ (h m).symm).trans ((hf m).trans (h (F m)))

/-- **The sheaf of equivariant maps**: the sheaf of `A`-modules whose sections over `U` are the
`L`-linear maps `g : M → B(U)` with `φ (g m) = g (F m)`. -/
def equivariantHomSheaf : _root_.SheafOfModules.{u} (ringCatSheaf A) :=
  (equivariantHomSubmodule hT c ι φ hφ F).toSheafOfModules

variable {hT c ι φ hφ F} {U : Cᵒᵖ}

namespace equivariantHomSheaf

-- By definition a section of `equivariantHomSheaf` is a section of `semilinearMapSheaf` whose
-- underlying map is equivariant, with the same addition and restriction. The proofs below that are
-- terms about `semilinearMapSheafSectionsEquiv` use this.

/-- The section of the sheaf of equivariant maps given by an equivariant map. -/
def mk (g : M →ₛₗ[B.obj.coefficientHom hT c U] B.obj.obj U)
    (hg : ∀ m, φ.hom.app U (g m) = g (F m)) :
    (equivariantHomSheaf hT c ι φ hφ F).val.obj U :=
  ⟨(semilinearMapSheafSectionsEquiv hT c M U).symm g, fun m ↦ by simpa using hg m⟩

/-- The equivariant map underlying a section of the sheaf of equivariant maps. -/
def coe (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    M →ₛₗ[B.obj.coefficientHom hT c U] B.obj.obj U :=
  semilinearMapSheafSectionsEquiv hT c M U g.val

/-- The map underlying a section is equivariant. -/
@[simp]
theorem app_coe_apply (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) (m : M) :
    φ.hom.app U (coe g m) = coe g (F m) :=
  g.property m

@[ext]
theorem ext {g g' : (equivariantHomSheaf hT c ι φ hφ F).val.obj U} (h : coe g = coe g') : g = g' :=
  Subtype.ext ((semilinearMapSheafSectionsEquiv hT c M U).injective h)

@[simp]
theorem coe_mk (g : M →ₛₗ[B.obj.coefficientHom hT c U] B.obj.obj U)
    (hg : ∀ m, φ.hom.app U (g m) = g (F m)) : coe (mk (hφ := hφ) g hg) = g :=
  (semilinearMapSheafSectionsEquiv hT c M U).apply_symm_apply g

@[simp]
theorem mk_coe (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    mk (coe g) (app_coe_apply g) = g :=
  ext (coe_mk _ _)

@[simp]
theorem coe_zero : coe (0 : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) = 0 :=
  map_zero (semilinearMapSheafSectionsEquiv hT c M U)

@[simp]
theorem coe_add (g g' : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    coe (g + g') = coe g + coe g' :=
  map_add (semilinearMapSheafSectionsEquiv hT c M U) g.val g'.val

@[simp]
theorem coe_neg (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) : coe (-g) = -coe g :=
  map_neg (semilinearMapSheafSectionsEquiv hT c M U) g.val

@[simp]
theorem coe_sub (g g' : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    coe (g - g') = coe g - coe g' :=
  map_sub (semilinearMapSheafSectionsEquiv hT c M U) g.val g'.val

/-- `A` acts on equivariant maps by multiplication through `ι`. -/
@[simp]
theorem coe_smul (r : A.obj.obj U) (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    coe (r • g) = ι.hom.app U r • coe g :=
  -- by definition `r` acts on a section of the restriction of scalars along `ι` as `ι r`
  let g' : (semilinearMapSheaf hT c M).val.obj U := g.val
  map_smul (semilinearMapSheafSectionsEquiv hT c M U) (ι.hom.app U r) g'

/-- The restriction maps of the sheaf of equivariant maps are those of `B`. -/
-- Not `@[simp]`, as for `eigensheaf.coe_map`: `simp` rewrites the ring `(ringCatSheaf A).obj.obj U`
-- of the module of sections, so the `simpNF` linter rejects the left-hand side. The same holds for
-- the lemmas below that evaluate a morphism on sections.
theorem coe_map_apply {V : Cᵒᵖ} (f : U ⟶ V) (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U)
    (m : M) :
    coe (hT := hT) (c := c) (hφ := hφ) (F := F) (U := V)
        ((equivariantHomSheaf hT c ι φ hφ F).val.map f g) m = B.obj.map f (coe g m) :=
  semilinearMapSheafSectionsEquiv_map_apply hT c M f g.val m

end equivariantHomSheaf

/-! ### Functoriality -/

variable {M' M'' : Type u} [AddCommMonoid M'] [Module L M'] [AddCommMonoid M''] [Module L M'']
  {F' : M' →ₛₗ[σ] M'} {F'' : M'' →ₛₗ[σ] M''}

variable (hT c ι φ hφ) in
/-- A linear map `f : M' → M` intertwining the semilinear endomorphisms induces a morphism from the
sheaf of equivariant maps out of `M` to that of equivariant maps out of `M'`, by composition. -/
def equivariantHomSheafMap (f : M' →ₗ[L] M) (hf : ∀ m, f (F' m) = F (f m)) :
    equivariantHomSheaf hT c ι φ hφ F ⟶ equivariantHomSheaf hT c ι φ hφ F' :=
  ⟨{  app U := ModuleCat.ofHom
        (X := (equivariantHomSheaf hT c ι φ hφ F).val.obj U)
        (Y := (equivariantHomSheaf hT c ι φ hφ F').val.obj U)
        { toFun g := equivariantHomSheaf.mk ((equivariantHomSheaf.coe g).comp f) fun m ↦ by
            simp [hf]
          map_add' g g' := equivariantHomSheaf.ext <| by simp [LinearMap.add_comp]
          map_smul' (r : A.obj.obj U) g := equivariantHomSheaf.ext <| by
            rw [equivariantHomSheaf.coe_mk]
            refine (congrArg (LinearMap.comp · f) (equivariantHomSheaf.coe_smul r g)).trans ?_
            refine Eq.trans ?_ (equivariantHomSheaf.coe_smul r _).symm
            rw [equivariantHomSheaf.coe_mk, LinearMap.smul_comp] }
      naturality {U V} i := by
        ext g
        -- both sides are evaluated on sections one morphism at a time, by definition
        refine equivariantHomSheaf.ext (LinearMap.ext fun m ↦ ?_)
        have h (W) (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj W) (m : M') :=
          LinearMap.congr_fun (equivariantHomSheaf.coe_mk (hφ := hφ) (F := F')
            ((equivariantHomSheaf.coe g).comp f) fun m ↦ by simp [hf]) m
        exact (h V _ m).trans <| (equivariantHomSheaf.coe_map_apply i g (f m)).trans <|
          ((equivariantHomSheaf.coe_map_apply i _ m).trans congr(B.obj.map i $(h U g m))).symm }⟩

theorem coe_equivariantHomSheafMap_app (f : M' →ₗ[L] M) (hf : ∀ m, f (F' m) = F (f m))
    (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    equivariantHomSheaf.coe ((equivariantHomSheafMap hT c ι φ hφ f hf).val.app U g) =
      (equivariantHomSheaf.coe g).comp f :=
  -- by definition the component of `equivariantHomSheafMap` at `U` sends `g` to
  -- `mk ((coe g).comp f)`
  equivariantHomSheaf.coe_mk (hφ := hφ) ((equivariantHomSheaf.coe g).comp f) fun m ↦ by simp [hf]

/-- Morphisms into a sheaf of equivariant maps agree if they do on underlying maps. -/
theorem equivariantHomSheaf_hom_ext {N : _root_.SheafOfModules.{u} (ringCatSheaf A)}
    {f f' : N ⟶ equivariantHomSheaf hT c ι φ hφ F}
    (h : ∀ (U : Cᵒᵖ) (s : N.val.obj U),
      equivariantHomSheaf.coe (f.val.app U s) = equivariantHomSheaf.coe (f'.val.app U s)) :
    f = f' := by
  ext U s m
  exact LinearMap.congr_fun (h U s) m

@[simp]
theorem equivariantHomSheafMap_id :
    equivariantHomSheafMap hT c ι φ hφ (LinearMap.id : M →ₗ[L] M) (F := F) (fun _ ↦ rfl) = 𝟙 _ :=
  equivariantHomSheaf_hom_ext fun U g ↦ by
    rw [coe_equivariantHomSheafMap_app, LinearMap.comp_id, SheafOfModules.id_val,
      PresheafOfModules.id_app, ModuleCat.id_apply]

/-- Composition of linear maps is composition of the induced morphisms, in the opposite order. -/
theorem equivariantHomSheafMap_comp (f : M' →ₗ[L] M) (hf : ∀ m, f (F' m) = F (f m))
    (f' : M'' →ₗ[L] M') (hf' : ∀ m, f' (F'' m) = F' (f' m)) :
    equivariantHomSheafMap hT c ι φ hφ (f.comp f') (fun m ↦ by simp [hf, hf']) =
      equivariantHomSheafMap hT c ι φ hφ f hf ≫ equivariantHomSheafMap hT c ι φ hφ f' hf' :=
  equivariantHomSheaf_hom_ext fun U g ↦ by
    rw [coe_equivariantHomSheafMap_app, SheafOfModules.comp_val, PresheafOfModules.comp_app,
      ModuleCat.comp_apply, coe_equivariantHomSheafMap_app, coe_equivariantHomSheafMap_app,
      LinearMap.comp_assoc]

/-- The zero map induces the zero morphism. -/
@[simp]
theorem equivariantHomSheafMap_zero :
    equivariantHomSheafMap hT c ι φ hφ (0 : M' →ₗ[L] M) (F := F) (F' := F') (fun _ ↦ by simp) =
      0 :=
  equivariantHomSheaf_hom_ext fun U g ↦ by
    have h : (0 : equivariantHomSheaf hT c ι φ hφ F ⟶ equivariantHomSheaf hT c ι φ hφ F').val = 0 :=
      (_root_.SheafOfModules.forget _).map_zero _ _
    rw [coe_equivariantHomSheafMap_app, LinearMap.comp_zero, h, PresheafOfModules.zero_app]
    -- the zero morphism of modules sends `g` to `0`, by definition
    exact equivariantHomSheaf.coe_zero.symm

/-- Addition of linear maps is addition of the induced morphisms. -/
theorem equivariantHomSheafMap_add (f f' : M' →ₗ[L] M)
    (hf : ∀ m, f (F' m) = F (f m)) (hf' : ∀ m, f' (F' m) = F (f' m)) :
    equivariantHomSheafMap hT c ι φ hφ (f + f') (fun m ↦ by simp [hf, hf']) =
      equivariantHomSheafMap hT c ι φ hφ f hf + equivariantHomSheafMap hT c ι φ hφ f' hf' :=
  equivariantHomSheaf_hom_ext fun U g ↦ by
    rw [coe_equivariantHomSheafMap_app, SheafOfModules.add_val, PresheafOfModules.add_app,
      LinearMap.comp_add, ← coe_equivariantHomSheafMap_app f hf,
      ← coe_equivariantHomSheafMap_app f' hf']
    -- a sum of morphisms of modules is evaluated at `g` termwise, by definition
    exact (equivariantHomSheaf.coe_add _ _).symm

/-- A surjection of modules induces a monomorphism of sheaves of equivariant maps. -/
theorem mono_equivariantHomSheafMap (f : M' →ₗ[L] M) (hf : ∀ m, f (F' m) = F (f m))
    (hsurj : Function.Surjective f) : Mono (equivariantHomSheafMap hT c ι φ hφ f hf) where
  right_cancellation _ _ h := equivariantHomSheaf_hom_ext fun U s ↦
    LinearMap.cancel_right hsurj |>.mp <| by
      simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply,
        coe_equivariantHomSheafMap_app] using congr(equivariantHomSheaf.coe (($h).val.app U s))

/-- **Equivariant maps are left exact.** If `M'' → M → M' → 0` is an exact sequence of modules whose
maps intertwine the semilinear endomorphisms, then an equivariant map out of `M` comes from `M'` if
and only if its restriction to `M''` is zero. By `mono_equivariantHomSheafMap` it comes from only
one equivariant map. -/
theorem exact_equivariantHomSheafMap_app {M : Type u} [AddCommGroup M] [Module L M]
    {F : M →ₛₗ[σ] M} (f : M →ₗ[L] M') (hf : ∀ m, f (F m) = F' (f m)) (f' : M'' →ₗ[L] M)
    (hf' : ∀ m, f' (F'' m) = F (f' m)) (hex : Function.Exact f' f) (hsurj : Function.Surjective f)
    (U : Cᵒᵖ) :
    Function.Exact ((equivariantHomSheafMap hT c ι φ hφ f hf).val.app U)
      ((equivariantHomSheafMap hT c ι φ hφ f' hf').val.app U) := by
  refine fun (x : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) ↦ ⟨fun hx ↦ ?_, ?_⟩
  · have hx' (m : M'') : equivariantHomSheaf.coe x (f' m) = 0 :=
      congr($((coe_equivariantHomSheafMap_app f' hf' x).symm.trans
        ((congrArg _ hx).trans equivariantHomSheaf.coe_zero)) m)
    -- descend `x`, as a linear map for the action of `L` on `B(U)` through the coefficients
    let : Module L (B.obj.obj U) := Module.compHom _ (B.obj.coefficientHom hT c U)
    have hL (a : L) (b : B.obj.obj U) : a • b = B.obj.coefficientHom hT c U a • b :=
      MulAction.compHom_smul_def (B.obj.coefficientHom hT c U).toMonoidHom a b
    obtain ⟨y', hy'⟩ := (hex.lcomp_of_surjective (T := ℕ) _ hsurj
      ((equivariantHomSheaf.coe x).toLinearMapOfCompHom hL)).mp <| LinearMap.ext fun m ↦ by
        simpa using hx' m
    let y := y'.toSemilinearMapOfCompHom hL
    have hy (m : M) : y (f m) = equivariantHomSheaf.coe x m := by
      simpa [y] using LinearMap.congr_fun hy' m
    refine ⟨equivariantHomSheaf.mk y <| hsurj.forall.mpr fun m ↦ by
      rw [← hf, hy, hy, equivariantHomSheaf.app_coe_apply], equivariantHomSheaf.ext <|
        (coe_equivariantHomSheafMap_app f hf _).trans <| LinearMap.ext fun m ↦ ?_⟩
    rw [equivariantHomSheaf.coe_mk, LinearMap.comp_apply, hy]
  · rintro ⟨y, rfl⟩
    refine equivariantHomSheaf.ext <| (coe_equivariantHomSheafMap_app f' hf' _).trans <|
      LinearMap.ext fun m ↦ ?_
    rw [coe_equivariantHomSheafMap_app f hf y, equivariantHomSheaf.coe_zero, LinearMap.comp_apply,
      LinearMap.comp_apply, hex.apply_apply_eq_zero, map_zero, LinearMap.zero_apply]

/-! ### Rank one -/

/-- An equivariant map sends eigenvectors of `F` to eigensections. -/
theorem equivariantHomSheaf.isEigensection_coe_apply {a : A.obj.obj (op T)} {a' : L}
    (ha : ι.hom.app (op T) a = c a') {m : M} (hF : F m = a' • m)
    (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    IsEigensection ι φ hT a (equivariantHomSheaf.coe g m) := by
  rw [isEigensection_iff, equivariantHomSheaf.app_coe_apply, hF, map_smulₛₗ,
    NatTrans.naturality_apply, ha, Functor.coefficientHom_apply, smul_eq_mul]

section RankOne

variable {I : Type*} [Unique I] (b : Module.Basis I L M)

variable (hT hφ) in
/-- **Rank one.** Suppose that `φ` acts on the coefficients through `σ`. If `M` is free with one
basis vector `e` and `F e = a' • e`, then evaluation at `e` is an isomorphism from the sheaf of
equivariant maps out of `M` to the eigensheaf of `φ` for the eigenvalue `a'`, here given as a global
section `a` of `A`. -/
def equivariantHomSheafIsoEigensheaf (hc : ∀ x, φ.hom.app (op T) (c x) = c (σ x))
    {a : A.obj.obj (op T)} {a' : L} (ha : ι.hom.app (op T) a = c a')
    (hF : F (b default) = a' • b default) :
    equivariantHomSheaf hT c ι φ hφ F ≅ eigensheaf ι φ hφ hT a :=
  let e (U : Cᵒᵖ) : (equivariantHomSheaf hT c ι φ hφ F).val.obj U ≃ₗ[A.obj.obj U]
      (eigensheaf ι φ hφ hT a).val.obj U :=
    { toFun g := eigensheaf.mk _ (equivariantHomSheaf.isEigensection_coe_apply ha hF g)
      map_add' _ _ := eigensheaf.ext (by simp)
      map_smul' _ _ := eigensheaf.ext (by simp)
      invFun s := equivariantHomSheaf.mk
        (eigensheaf.coe s • (B.obj.coefficientHom hT c U).toSemilinearMap.comp (b.coord default))
        fun m ↦ by
        have hs := isEigensection_iff.mp (eigensheaf.isEigensection_coe s)
        rw [NatTrans.naturality_apply, ha, ← Functor.coefficientHom_apply] at hs
        have hm : F m = (σ (b.repr m default) * a') • b default := by
          conv_lhs => rw [← b.sum_repr m]
          simp [hF, mul_smul]
        simp only [hm, LinearMap.smul_apply, LinearMap.comp_apply, RingHom.coe_toSemilinearMap,
          b.coord_apply, smul_eq_mul, map_mul, hs, Functor.app_coefficientHom hT hc, map_smul,
          _root_.smul_apply, b.repr_self, Finsupp.single_eq_same, mul_one]
        ring
      left_inv g := equivariantHomSheaf.ext <| b.ext fun i ↦ by simp [Subsingleton.elim i default]
      right_inv s := eigensheaf.ext (by simp) }
  (_root_.SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk (fun U ↦ (e U).toModuleIso) fun U V f ↦ by
      ext g
      -- both sides are evaluated on sections one morphism at a time, by definition
      have h (V) (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj V) :=
        eigensheaf.coe_mk (hφ := hφ) _ (equivariantHomSheaf.isEigensection_coe_apply ha hF g)
      exact eigensheaf.ext <| (h V _).trans <| (equivariantHomSheaf.coe_map_apply f g _).trans
        ((eigensheaf.coe_map f _).trans congr(B.obj.map f $(h U g))).symm

/-- `equivariantHomSheafIsoEigensheaf` is evaluation at the basis vector. -/
theorem coe_equivariantHomSheafIsoEigensheaf_hom_app
    (hc : ∀ x, φ.hom.app (op T) (c x) = c (σ x)) {a : A.obj.obj (op T)} {a' : L}
    (ha : ι.hom.app (op T) a = c a') (hF : F (b default) = a' • b default)
    (g : (equivariantHomSheaf hT c ι φ hφ F).val.obj U) :
    eigensheaf.coe ((equivariantHomSheafIsoEigensheaf hT hφ b hc ha hF).hom.val.app U g) =
      equivariantHomSheaf.coe g (b default) :=
  -- the components of the isomorphism are, by definition, the linear equivalences it is built from
  eigensheaf.coe_mk _ (equivariantHomSheaf.isEigensection_coe_apply ha hF g)

/-- The inverse of `equivariantHomSheafIsoEigensheaf` sends an eigensection `s` to the equivariant
map with value `s` at the basis vector. -/
theorem coe_equivariantHomSheafIsoEigensheaf_inv_app_apply
    (hc : ∀ x, φ.hom.app (op T) (c x) = c (σ x)) {a : A.obj.obj (op T)} {a' : L}
    (ha : ι.hom.app (op T) a = c a') (hF : F (b default) = a' • b default)
    (s : (eigensheaf ι φ hφ hT a).val.obj U) (m : M) :
    equivariantHomSheaf.coe
        ((equivariantHomSheafIsoEigensheaf hT hφ b hc ha hF).inv.val.app U s) m =
      B.obj.coefficientHom hT c U (b.repr m default) * eigensheaf.coe s := by
  let α := equivariantHomSheafIsoEigensheaf hT hφ b hc ha hF
  have hs : α.hom.val.app U (α.inv.val.app U s) = s := by
    rw [← ModuleCat.comp_apply, ← PresheafOfModules.comp_app, ← SheafOfModules.comp_val,
      α.inv_hom_id, SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.id_apply]
  conv_lhs => rw [← b.sum_repr m, Fintype.sum_unique, map_smulₛₗ, smul_eq_mul,
    ← coe_equivariantHomSheafIsoEigensheaf_hom_app b hc ha hF, hs]

end RankOne

end SheafOfModules

end

end TauCeti
