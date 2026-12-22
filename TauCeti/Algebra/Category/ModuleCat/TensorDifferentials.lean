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

/-!
# Differentials with extended scalars

For an `A`-algebra `T` and a ring homomorphism `π : T →+* B`, this file studies the `B`-module
`B ⊗_T Ω_(T/A)`, as an object `TauCeti.tensorDifferentials A π` of `ModuleCat B`. It is generated
by the elements `TauCeti.tensorDifferentials.d A π t = 1 ⊗ dt`, and a `B`-linear map out of it is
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
noncomputable def d (π : T →+* B) (t : T) : tensorDifferentials A π :=
  ι A π (KaehlerDifferential.D A T t)

variable {A} (π : T →+* B)

@[simp]
lemma d_add (s t : T) : d A π (s + t) = d A π s + d A π t := by
  simp only [d, map_add]

@[simp]
lemma d_zero : d A π 0 = 0 := by
  simp only [d, map_zero]

@[simp]
lemma d_sub (s t : T) : d A π (s - t) = d A π s - d A π t := by
  simp only [d, map_sub]

/-- The Leibniz rule for `t ↦ 1 ⊗ dt`. -/
lemma d_mul (s t : T) : d A π (s * t) = π s • d A π t + π t • d A π s := by
  simp only [d, Derivation.leibniz, map_add, ι_smul]

@[simp]
lemma d_algebraMap (r : A) : d A π (algebraMap A T r) = 0 := by
  simp only [d, Derivation.map_algebraMap, map_zero]

variable {π}

section desc

variable {M : ModuleCat.{u} B} (D : T → M) (hadd : ∀ s t, D (s + t) = D s + D t)
  (hmul : ∀ s t, D (s * t) = π s • D t + π t • D s) (halg : ∀ r : A, D (algebraMap A T r) = 0)

/-- An `A`-derivation `D` of `T` with values in a `B`-module `M`, on which `T` acts through
`π : T →+* B`, induces a `B`-linear map `B ⊗_T Ω_(T/A) ⟶ M` sending `1 ⊗ dt` to `D t`. -/
noncomputable def desc : tensorDifferentials A π ⟶ M :=
  letI : Module T M := Module.compHom M π
  letI : Module A M := Module.compHom M (algebraMap A T)
  haveI : IsScalarTower A T M := .of_compHom A T M
  letI D' : Derivation A T M := .mk'
    { toFun := D
      map_add' := hadd
      map_smul' := fun r t ↦ by
        rw [Algebra.smul_def, hmul, halg, smul_zero, add_zero]
        rfl } hmul
  ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} π).homEquiv _ M).symm
    (ModuleCat.ofHom (Y := (ModuleCat.restrictScalars π).obj M) D'.liftKaehlerDifferential)

@[simp]
lemma desc_d (t : T) : (desc D hadd hmul halg).hom (d A π t) = D t := by
  let : Module T M := Module.compHom M π
  let : Module A M := Module.compHom M (algebraMap A T)
  have : IsScalarTower A T M := .of_compHom A T M
  let D' : Derivation A T M := .mk'
    { toFun := D
      map_add' := hadd
      map_smul' := fun r t ↦ by
        rw [Algebra.smul_def, hmul, halg, smul_zero, add_zero]
        rfl } hmul
  have h := ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} π).homEquiv _ M).apply_symm_apply
    (ModuleCat.ofHom (Y := (ModuleCat.restrictScalars π).obj M) D'.liftKaehlerDifferential)
  rw [Adjunction.homEquiv_unit] at h
  exact (ConcreteCategory.congr_hom h (KaehlerDifferential.D A T t)).trans
    (D'.liftKaehlerDifferential_comp_D t)

end desc

/-- Two `B`-linear maps out of `B ⊗_T Ω_(T/A)` agree if they agree on the elements `1 ⊗ dt`. -/
@[ext]
lemma hom_ext {M : ModuleCat.{u} B} {f g : tensorDifferentials A π ⟶ M}
    (h : ∀ t, f.hom (d A π t) = g.hom (d A π t)) : f = g := by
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
  desc (fun t ↦ d A π' (f t)) (by simp) (by simp [d_mul, h]) (by simp)

@[simp]
lemma map_d (f : T →ₐ[A] T') (h : ∀ t, π' (f t) = π t) (t : T) :
    (map f h).hom (d A π t) = d A π' (f t) :=
  desc_d ..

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
    (fun t ↦ (d A' π' (f t) : tensorDifferentials A' π'))
    (fun s t ↦ by rw [map_add, d_add]; rfl)
    (fun s t ↦ by rw [map_mul, d_mul, hb, hb]; rfl) (fun r ↦ by rw [ha, d_algebraMap]; rfl)

@[simp]
lemma semilinearMap_d (a : A →+* A') (f : T →+* T') (b : B →+* B')
    (ha : ∀ r, f (algebraMap A T r) = algebraMap A' T' (a r)) (hb : ∀ t, π' (f t) = b (π t))
    (t : T) : (semilinearMap a f b ha hb).hom (d A π t) = d A' π' (f t) :=
  desc_d ..

end semilinearMap

end tensorDifferentials

end TauCeti
