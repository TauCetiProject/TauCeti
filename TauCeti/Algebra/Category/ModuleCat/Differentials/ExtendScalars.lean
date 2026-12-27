/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.RingTheory.Derivation.Basic

/-!
# Differentials with extended scalars

For an `A`-algebra `T` and a ring homomorphism `π : T →+* B`, this file studies the `B`-module
`B ⊗_T Ω_(T/A)`, as an object `TauCeti.tensorDifferentials A π` of `ModuleCat B`. It is generated
by the elements `TauCeti.tensorDifferentials.D A π t = 1 ⊗ dt`, and a `B`-linear map out of it is
the same as an `A`-derivation of `T` with values in a `B`-module, regarded as a `T`-module through
`π` (`TauCeti.tensorDifferentials.desc`).

A commutative diagram of rings
```
A  ⟶ T  ⟶ B
|     |     |
A' ⟶ T' ⟶ B'
```
induces a map `B ⊗_T Ω_(T/A) ⟶ B' ⊗_(T') Ω_(T'/A')`, semilinear along `b : B →+* B'`, which sends
`1 ⊗ dt` to `1 ⊗ d(φ t)` for the middle vertical map `φ`
(`TauCeti.tensorDifferentials.semilinearMap`). When `B = B'`, `A = A'` and the outer vertical maps
are identities, it is recorded as a `B`-linear map `TauCeti.tensorDifferentials.map`.

These modules are the terms of the cotangent complex of `A → B`, for `T` running through a
simplicial polynomial resolution of `B`. If `T` is a polynomial algebra, then `B ⊗_T Ω_(T/A)` is
free, hence flat, over `B` (`TauCeti.tensorDifferentials.flat_mvPolynomial`).
-/

public section

open CategoryTheory TensorProduct

universe u

namespace TauCeti

variable (A : Type u) [CommRing A] {T B : Type u} [CommRing T] [Algebra A T] [CommRing B]

/-- The `B`-module `B ⊗_T Ω_(T/A)`, for an `A`-algebra `T` and a ring homomorphism
`π : T →+* B`. -/
noncomputable def tensorDifferentials (π : T →+* B) : ModuleCat.{u} B :=
  (ModuleCat.extendScalars.{u, u, u} π).obj (ModuleCat.of T Ω[T⁄A])

namespace tensorDifferentials

/-- The additive map `Ω_(T/A) → B ⊗_T Ω_(T/A)` sending `ω` to `1 ⊗ ω`. -/
private noncomputable def ι (π : T →+* B) : Ω[T⁄A] →+ tensorDifferentials A π :=
  ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} π).unit.app
    (ModuleCat.of T Ω[T⁄A])).hom.toAddMonoidHom

private lemma ι_smul (π : T →+* B) (t : T) (ω : Ω[T⁄A]) : ι A π (t • ω) = π t • ι A π ω :=
  ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} π).unit.app
    (ModuleCat.of T Ω[T⁄A])).hom.map_smul t ω

/-- The element `1 ⊗ dt` of `B ⊗_T Ω_(T/A)`. -/
noncomputable def D (π : T →+* B) (t : T) : tensorDifferentials A π :=
  ι A π (KaehlerDifferential.D A T t)

variable {A} (π : T →+* B)

@[simp]
lemma D_add (s t : T) : D A π (s + t) = D A π s + D A π t := by
  simp only [D, map_add]

@[simp]
lemma D_zero : D A π 0 = 0 := by
  simp only [D, map_zero]

@[simp]
lemma D_sub (s t : T) : D A π (s - t) = D A π s - D A π t := by
  simp only [D, map_sub]

/-- The Leibniz rule for `t ↦ 1 ⊗ dt`. -/
lemma D_mul (s t : T) : D A π (s * t) = π s • D A π t + π t • D A π s := by
  simp only [D, Derivation.leibniz, map_add, ι_smul]

@[simp]
lemma D_algebraMap (r : A) : D A π (algebraMap A T r) = 0 := by
  simp only [D, Derivation.map_algebraMap, map_zero]

variable {π}

section desc

variable {M : ModuleCat.{u} B} (δ : T → M) (hadd : ∀ s t, δ (s + t) = δ s + δ t)
  (hmul : ∀ s t, δ (s * t) = π s • δ t + π t • δ s) (halg : ∀ r : A, δ (algebraMap A T r) = 0)

/-- The `T`-linear map `Ω_(T/A) → M` induced by `δ`, for `T` acting on `M` through `π`. It is the
lift of the `A`-derivation `δ`, obtained from the additive derivation `δ` by
`Derivation.ofMapAlgebraMap`. -/
private noncomputable def descLinearMap : Ω[T⁄A] →ₗ[T] (ModuleCat.restrictScalars π).obj M :=
  letI : Module T M := Module.compHom M π
  letI : Module A M := Module.compHom M (algebraMap A T)
  haveI : IsScalarTower A T M := .of_compHom A T M
  ((Derivation.mk' (AddMonoidHom.mk' δ hadd).toIntLinearMap hmul).ofMapAlgebraMap
    halg).liftKaehlerDifferential

private lemma descLinearMap_D (t : T) :
    descLinearMap δ hadd hmul halg (KaehlerDifferential.D A T t) = δ t := by
  let : Module T M := Module.compHom M π
  let : Module A M := Module.compHom M (algebraMap A T)
  have : IsScalarTower A T M := .of_compHom A T M
  let δ' := Derivation.mk' (AddMonoidHom.mk' δ hadd).toIntLinearMap hmul
  exact (Derivation.liftKaehlerDifferential_comp_D (δ'.ofMapAlgebraMap halg) t).trans
    (congrFun ((Derivation.coe_ofMapAlgebraMap δ' halg).trans (Derivation.coe_mk' _ _)) t)

/-- An `A`-derivation `δ` of `T` with values in a `B`-module `M`, on which `T` acts through
`π : T →+* B`, induces a `B`-linear map `B ⊗_T Ω_(T/A) ⟶ M` sending `1 ⊗ dt` to `δ t`. -/
noncomputable def desc : tensorDifferentials A π ⟶ M :=
  ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} π).homEquiv _ M).symm
    (ModuleCat.ofHom (Y := (ModuleCat.restrictScalars π).obj M) (descLinearMap δ hadd hmul halg))

@[simp]
lemma desc_D (t : T) : (desc δ hadd hmul halg).hom (D A π t) = δ t := by
  have h := ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} π).homEquiv _ M).apply_symm_apply
    (ModuleCat.ofHom (Y := (ModuleCat.restrictScalars π).obj M) (descLinearMap δ hadd hmul halg))
  rw [Adjunction.homEquiv_unit] at h
  exact (ConcreteCategory.congr_hom h (KaehlerDifferential.D A T t)).trans
    (descLinearMap_D δ hadd hmul halg t)

end desc

/-- Two `B`-linear maps out of `B ⊗_T Ω_(T/A)` agree if they agree on the elements `1 ⊗ dt`. -/
@[ext]
lemma hom_ext {M : ModuleCat.{u} B} {f g : tensorDifferentials A π ⟶ M}
    (h : ∀ t, f.hom (D A π t) = g.hom (D A π t)) : f = g := by
  let N := LinearMap.eqLocus f.hom g.hom
  have hN (ω : Ω[T⁄A]) : ι A π ω ∈ N := by
    induction (KaehlerDifferential.span_range_derivation A T).ge (Submodule.mem_top (x := ω))
      using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨t, rfl⟩ := hx
      exact h t
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
    | smul t _ _ hx => rw [ι_smul]; exact N.smul_mem _ hx
  exact ModuleCat.ExtendScalars.hom_ext hN

section TensorProduct

variable [Algebra T B] (h : algebraMap T B = π)

/-- The module `B ⊗_T Ω_(T/A)` is Mathlib's tensor product of modules, when `B` is a `T`-algebra
through `π`. This is `ModuleCat.extendScalarsAlgebraMapIso` for the module `Ω_(T/A)`. The
isomorphism sends `1 ⊗ dt` to `1 ⊗ dt` (`isoTensorProduct_hom_D`). -/
noncomputable def isoTensorProduct :
    tensorDifferentials A π ≅ ModuleCat.of B (B ⊗[T] Ω[T⁄A]) := by
  subst h
  exact ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of T Ω[T⁄A])

@[simp]
lemma isoTensorProduct_hom_D (t : T) :
    (isoTensorProduct (A := A) h).hom.hom (D A π t) =
      (1 : B) ⊗ₜ[T] KaehlerDifferential.D A T t := by
  subst h
  exact ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (ModuleCat.of T Ω[T⁄A]) 1
    (KaehlerDifferential.D A T t)

@[simp]
lemma isoTensorProduct_inv_tmul_D (b : B) (t : T) :
    (isoTensorProduct (A := A) h).inv.hom (b ⊗ₜ[T] KaehlerDifferential.D A T t) =
      b • D A π t := by
  subst h
  refine (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (ModuleCat.of T Ω[T⁄A]) b
    (KaehlerDifferential.D A T t)).trans ?_
  -- By definition, `D A π t` is the pure tensor `1 ⊗ dt`.
  exact (ModuleCat.ExtendScalars.smul_one_tmul (algebraMap T B) (M := ModuleCat.of T Ω[T⁄A]) b
    (KaehlerDifferential.D A T t)).symm

end TensorProduct

/-- If `T` is a polynomial algebra over `A`, then `B ⊗_T Ω_(T/A)` is flat over `B`. -/
lemma flat_mvPolynomial {σ : Type u} (π : MvPolynomial σ A →+* B) :
    Module.Flat B (tensorDifferentials A π) := by
  have : Module.Free (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A] :=
    .of_basis (KaehlerDifferential.mvPolynomialBasis A σ)
  exact ModuleCat.flat_extendScalars π (ModuleCat.of _ Ω[MvPolynomial σ A⁄A])

/-! ### Functoriality -/

section map

variable {T' T'' : Type u} [CommRing T'] [Algebra A T'] [CommRing T''] [Algebra A T'']
  {π' : T' →+* B} {π'' : T'' →+* B}

/-- A homomorphism `f : T →ₐ[A] T'` over `B` induces the `B`-linear map
`B ⊗_T Ω_(T/A) ⟶ B ⊗_(T') Ω_(T'/A)` sending `1 ⊗ dt` to `1 ⊗ d(f t)`. -/
noncomputable def map (f : T →ₐ[A] T') (h : ∀ t, π' (f t) = π t) :
    tensorDifferentials A π ⟶ tensorDifferentials A π' :=
  desc (fun t ↦ D A π' (f t)) (by simp) (by simp [D_mul, h]) (by simp)

@[simp]
lemma map_D (f : T →ₐ[A] T') (h : ∀ t, π' (f t) = π t) (t : T) :
    (map f h).hom (D A π t) = D A π' (f t) :=
  desc_D ..

@[simp]
lemma map_id (h : ∀ t, π (AlgHom.id A T t) = π t) :
    map (AlgHom.id A T) h = 𝟙 (tensorDifferentials A π) := by
  ext; simp

@[reassoc]
lemma map_comp (f : T →ₐ[A] T') (h : ∀ t, π' (f t) = π t) (g : T' →ₐ[A] T'')
    (h' : ∀ t, π'' (g t) = π' t) (h'' : ∀ t, π'' (g.comp f t) = π t) :
    map (g.comp f) h'' = map f h ≫ map g h' := by
  ext; simp

end map

section semilinearMap

variable {A' T' B' : Type u} [CommRing A'] [CommRing T'] [Algebra A' T'] [CommRing B']
  {π' : T' →+* B'}

/-- A commutative diagram from `A → T → B` to `A' → T' → B'` with vertical maps `a`, `f` and `b`
induces the map `B ⊗_T Ω_(T/A) ⟶ B' ⊗_(T') Ω_(T'/A')`, semilinear along `b`, which sends
`1 ⊗ dt` to `1 ⊗ d(f t)`. -/
noncomputable def semilinearMap (a : A →+* A') (f : T →+* T') (b : B →+* B')
    (ha : ∀ r, f (algebraMap A T r) = algebraMap A' T' (a r)) (hb : ∀ t, π' (f t) = b (π t)) :
    tensorDifferentials A π ⟶ (ModuleCat.restrictScalars b).obj (tensorDifferentials A' π') :=
  desc (M := (ModuleCat.restrictScalars b).obj (tensorDifferentials A' π'))
    (fun t ↦ (D A' π' (f t) : tensorDifferentials A' π'))
    -- The restriction of scalars along `b` has the additive group of the original module, on
    -- which `B` acts through `b` (`ModuleCat.restrictScalars.smul_def`), so the remaining goals
    -- hold by definition.
    (fun s t ↦ by rw [map_add, D_add]; rfl)
    (fun s t ↦ by rw [map_mul, D_mul, hb, hb]; rfl)
    (fun r ↦ by rw [ha, D_algebraMap]; rfl)

@[simp]
lemma semilinearMap_D (a : A →+* A') (f : T →+* T') (b : B →+* B')
    (ha : ∀ r, f (algebraMap A T r) = algebraMap A' T' (a r)) (hb : ∀ t, π' (f t) = b (π t))
    (t : T) : (semilinearMap a f b ha hb).hom (D A π t) = D A' π' (f t) :=
  desc_D ..

end semilinearMap

end tensorDifferentials

end TauCeti
