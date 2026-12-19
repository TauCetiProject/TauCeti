/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Restricted.Toral
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.Characteristic
public import TauCeti.RingTheory.Derivation.PPow

/-!
# The restricted Lie algebra of vector fields on a scheme

Let `X` be a scheme over a commutative ring `k`. A global vector field on `X` is a `k`-derivation
of the structure sheaf `𝒪_X` into itself: a family `D = (D_U)` of `k`-derivations of the rings of
sections `Γ(X, U)`, over all opens `U`, compatible with restriction
(`AlgebraicGeometry.Scheme.VectorField`). By the universal property of the sheaf of relative
differentials (`AlgebraicGeometry.Scheme.relativeDifferentialsHomEquiv`), these are the morphisms
`Ω_{X/k} ⟶ 𝒪_X`, that is, the global sections of the tangent sheaf.

Vector fields form a Lie algebra over `k`, with the bracket defined openwise as the commutator
`⁅D, E⁆_U = D_U ∘ E_U - E_U ∘ D_U`, and a module over the global functions `Γ(X, ⊤)`. When `X` has
prime characteristic `p` (`TauCeti.AlgebraicGeometry.SchemeCharP`), for instance when `k` does,
the `p`-th iterate of every `D_U` is again a derivation
(`Derivation.iterate_leibniz_of_natCast_eq_zero`), and these iterates commute with restriction, so
they form a vector field `D^[p]`. This `p`-map makes the vector fields a restricted Lie algebra
over `k` (Jacobson): `(c • D)^[p] = c ^ p • D^[p]`, `ad (D^[p]) = (ad D) ^ p`, and
`(D + E)^[p] = D^[p] + E^[p] + Λ_p(D, E)`. For a global function `f`, Hochschild's formula
`(f • D)^[p] = f ^ p • D^[p] + ((f • D)^(p - 1) f) • D` holds. On an open `U` whose ring of
sections has characteristic `p`, for instance any nonempty open, the component of `D^[p]` is the
`p`-th power `Derivation.pPow` of the derivation `D_U`, so restriction to `U` is a morphism of
restricted Lie algebras.

The construction does not require the rings of sections to have characteristic `p`: over the
empty open the ring of sections is the zero ring, of characteristic one, and every derivation of it
is zero. The restricted structure is obtained by embedding the vector fields into the
endomorphisms of the `k`-module `∏_U Γ(X, U)`, a restricted Lie algebra under `f ↦ f ^ p` because
`p` annihilates this module.

This is the structure used to produce `p`-closed vector fields (`D^[p] = 0` or `D^[p] = D`) on a
proper scheme with a nonzero vector field, in the theory of inseparable quotients of surfaces.
Over an algebraically closed field of characteristic `p`, whenever the vector fields form a nonzero
finite-dimensional space, for instance on a proper scheme with a nonzero vector field, some nonzero
vector field is of additive type, `D^[p] = 0`, or of multiplicative type, `D^[p] = D`
(`AlgebraicGeometry.Scheme.VectorField.exists_ne_zero_pPow_eq_zero_or_pPow_eq_self`).

## Main declarations

* `AlgebraicGeometry.Scheme.VectorField k X`: the `k`-derivations of `𝒪_X` into itself.
* `AlgebraicGeometry.Scheme.VectorField.app`: the component `D_U`, a `k`-derivation of
  `Γ(X, U)`; `AlgebraicGeometry.Scheme.VectorField.mk` builds a vector field from a compatible
  family of derivations.
* `AlgebraicGeometry.Scheme.VectorField.instLieAlgebra`: the Lie algebra of vector fields, with
  `AlgebraicGeometry.Scheme.VectorField.appLieHom` the restriction to an open.
* `AlgebraicGeometry.Scheme.VectorField.pPow`: the `p`-th power `D^[p]`, with
  `AlgebraicGeometry.Scheme.VectorField.pPow_add` (Jacobson's formula) and
  `AlgebraicGeometry.Scheme.VectorField.pPow_smul` (Hochschild's formula).
* `AlgebraicGeometry.Scheme.VectorField.instRestrictedLieAlgebra`: the restricted Lie algebra
  structure in characteristic `p`.
* `AlgebraicGeometry.Scheme.VectorField.appRestrictedLieHom`: restriction to an open with ring of
  sections of characteristic `p` is a morphism of restricted Lie algebras.
* `AlgebraicGeometry.Scheme.VectorField.exists_ne_zero_pPow_eq_zero_or_pPow_eq_self`: a nonzero
  vector field of additive or multiplicative type, when the vector fields are finite-dimensional
  over an algebraically closed field (Rudakov–Šafarevič).

## References

* N. Jacobson, *Abstract derivation and Lie algebras*, Trans. Amer. Math. Soc. **42** (1937),
  206--224.
* G. Hochschild, *Simple algebras with purely inseparable splitting fields of exponent 1*,
  Trans. Amer. Math. Soc. **79** (1955), 477--489.
* A. N. Rudakov and I. R. Šafarevič, *Inseparable morphisms of algebraic surfaces*, Math. USSR
  Izv. **10** (1976), 1205--1237, §1, Lemma 1 and its Corollary.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [CommRing k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- The **global vector fields** on a scheme `X` over `k`: the `k`-derivations of the structure
sheaf `𝒪_X` into itself, that is, compatible families of `k`-derivations of the rings of sections
`Γ(X, U)`. They correspond to the morphisms `Ω_{X/k} ⟶ 𝒪_X`
(`AlgebraicGeometry.Scheme.relativeDifferentialsHomEquiv`). -/
abbrev VectorField : Type u :=
  Scheme.Modules.Derivation k (SheafOfModules.unit X.ringCatSheaf : X.Modules)

attribute [local instance] algebraOfOver

variable {k X}

namespace VectorField

/-- The component `D_U` of a vector field on an open `U`, as a `k`-derivation of `Γ(X, U)`. -/
noncomputable def app (D : X.VectorField k) (U : X.Opens) : Derivation k Γ(X, U) Γ(X, U) :=
  Derivation.mk'
    { toFun a := D.d (X := op U) a
      map_add' a b := map_add _ a b
      map_smul' c a := by
        have h₀ : D.d (X := op U) (algebraMap k Γ(X, U) c) = 0 := D.d_app c
        rw [Algebra.smul_def, D.d_mul, h₀, smul_zero, add_zero, RingHom.id_apply]
        -- The sections of the unit sheaf of modules over `U` are `Γ(X, U)`, acting on itself by
        -- multiplication, so the scalar action of `algebraMap k Γ(X, U) c` is that of `c`.
        exact (Algebra.smul_def c _).symm }
    fun a b ↦ D.d_mul a b

theorem app_apply (D : X.VectorField k) (U : X.Opens) (a : Γ(X, U)) :
    D.app U a = D.d (X := op U) a :=
  (rfl)

/-- The components of a vector field commute with restriction. -/
theorem app_map (D : X.VectorField k) {U V : X.Opens} (i : V ⟶ U) (a : Γ(X, U)) :
    D.app V (X.presheaf.map i.op a) = X.presheaf.map i.op (D.app U a) :=
  D.d_map i.op a

/-- A vector field is determined by its components. -/
@[ext]
theorem ext {D E : X.VectorField k} (h : ∀ U, D.app U = E.app U) : D = E := by
  ext U a
  exact congr($(h U.unop) a)

/-- A vector field is determined by its family of components. -/
theorem app_injective : Function.Injective fun (D : X.VectorField k) U ↦ D.app U :=
  fun _ _ h ↦ ext fun U ↦ congr_fun h U

/-- The vector field with components a family of `k`-derivations of the rings of sections which
commutes with restriction. -/
noncomputable def mk (d : ∀ U : X.Opens, Derivation k Γ(X, U) Γ(X, U))
    (hd : ∀ ⦃U V : X.Opens⦄ (i : V ⟶ U) (a : Γ(X, U)),
      d V (X.presheaf.map i.op a) = X.presheaf.map i.op (d U a)) :
    X.VectorField k where
  d {U} := (d U.unop).toAddMonoidHom
  d_mul {U} a b := (d U.unop).leibniz a b
  d_map i a := hd i.unop a
  d_app {U} c := (d U.unop).map_algebraMap c

@[simp]
theorem app_mk (d : ∀ U : X.Opens, Derivation k Γ(X, U) Γ(X, U))
    (hd : ∀ ⦃U V : X.Opens⦄ (i : V ⟶ U) (a : Γ(X, U)),
      d V (X.presheaf.map i.op a) = X.presheaf.map i.op (d U a)) (U : X.Opens) :
    (mk d hd).app U = d U :=
  (rfl)

@[simp]
theorem mk_app (D : X.VectorField k) : mk D.app (fun _ _ ↦ D.app_map) = D :=
  (rfl)

/-! ### The Lie algebra of vector fields -/

noncomputable instance : Zero (X.VectorField k) :=
  ⟨mk (fun _ ↦ 0) fun _ _ _ _ ↦ by simp⟩

noncomputable instance : Add (X.VectorField k) :=
  ⟨fun D E ↦ mk (fun U ↦ D.app U + E.app U) fun _ _ _ _ ↦ by simp [app_map]⟩

noncomputable instance : Neg (X.VectorField k) :=
  ⟨fun D ↦ mk (fun U ↦ -D.app U) fun _ _ _ _ ↦ by simp [app_map]⟩

noncomputable instance : Sub (X.VectorField k) :=
  ⟨fun D E ↦ mk (fun U ↦ D.app U - E.app U) fun _ _ _ _ ↦ by simp [app_map]⟩

noncomputable instance : SMul ℕ (X.VectorField k) :=
  ⟨fun n D ↦ mk (fun U ↦ n • D.app U) fun _ _ _ _ ↦ by simp [app_map]⟩

noncomputable instance : SMul ℤ (X.VectorField k) :=
  ⟨fun n D ↦ mk (fun U ↦ n • D.app U) fun _ _ _ _ ↦ by simp [app_map]⟩

noncomputable instance : SMul k (X.VectorField k) :=
  ⟨fun c D ↦ mk (fun U ↦ c • D.app U) fun _ _ _ _ ↦ by simp [app_map, Algebra.smul_def]⟩

@[simp] theorem app_zero (U : X.Opens) : (0 : X.VectorField k).app U = 0 := (rfl)

@[simp] theorem app_add (D E : X.VectorField k) (U : X.Opens) :
    (D + E).app U = D.app U + E.app U := (rfl)

@[simp] theorem app_neg (D : X.VectorField k) (U : X.Opens) : (-D).app U = -D.app U := (rfl)

@[simp] theorem app_sub (D E : X.VectorField k) (U : X.Opens) :
    (D - E).app U = D.app U - E.app U := (rfl)

@[simp] theorem app_nsmul (n : ℕ) (D : X.VectorField k) (U : X.Opens) :
    (n • D).app U = n • D.app U := (rfl)

@[simp] theorem app_zsmul (n : ℤ) (D : X.VectorField k) (U : X.Opens) :
    (n • D).app U = n • D.app U := (rfl)

@[simp] theorem app_smul (c : k) (D : X.VectorField k) (U : X.Opens) :
    (c • D).app U = c • D.app U := (rfl)

/-- Multiplication of a vector field by a global function `f`, `(f • D)_U = f|_U • D_U`. -/
noncomputable instance : SMul Γ(X, ⊤) (X.VectorField k) :=
  ⟨fun f D ↦ mk (fun U ↦ X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op f • D.app U)
    fun U V i _ ↦ by
      -- Restricting `f` from `⊤` to `U` and then to `V` is restricting it from `⊤` to `V`, since
      -- morphisms between opens are unique.
      simp only [smul_apply, smul_eq_mul, app_map, map_mul]
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        Subsingleton.elim ((homOfLE le_top : U ⟶ ⊤).op ≫ i.op) (homOfLE le_top : V ⟶ ⊤).op]⟩

@[simp] theorem app_smul_globalSection (f : Γ(X, ⊤)) (D : X.VectorField k) (U : X.Opens) :
    (f • D).app U = X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op f • D.app U := (rfl)

noncomputable instance : AddCommGroup (X.VectorField k) :=
  app_injective.addCommGroup _ (funext fun _ ↦ app_zero _) (fun _ _ ↦ funext fun _ ↦ app_add ..)
    (fun _ ↦ funext fun _ ↦ app_neg ..) (fun _ _ ↦ funext fun _ ↦ app_sub ..)
    (fun _ _ ↦ funext fun _ ↦ app_nsmul ..) fun _ _ ↦ funext fun _ ↦ app_zsmul ..

noncomputable instance : Module k (X.VectorField k) :=
  app_injective.module k
    { toFun D U := D.app U, map_zero' := funext fun _ ↦ app_zero _,
      map_add' _ _ := funext fun _ ↦ app_add .. }
    fun _ _ ↦ funext fun _ ↦ app_smul ..

/-- The global vector fields form a module over the global functions. -/
noncomputable instance : Module Γ(X, ⊤) (X.VectorField k) where
  one_smul _ := ext fun _ ↦ by simp
  mul_smul _ _ _ := ext fun _ ↦ by simp [mul_smul]
  smul_zero _ := ext fun _ ↦ by simp
  smul_add _ _ _ := ext fun _ ↦ by simp
  add_smul _ _ _ := ext fun _ ↦ by simp [add_smul]
  zero_smul _ := ext fun _ ↦ by simp

instance : IsScalarTower k Γ(X, ⊤) (X.VectorField k) where
  smul_assoc c f D := ext fun U ↦ by
    ext a
    simp only [app_smul, app_smul_globalSection, smul_apply]
    rw [Algebra.smul_def c f, map_mul, Scheme.presheaf_map_algebraMap, ← Algebra.smul_def,
      smul_assoc]

instance : SMulCommClass k Γ(X, ⊤) (X.VectorField k) where
  smul_comm c f D := ext fun U ↦ by
    ext a
    simp only [app_smul, app_smul_globalSection, smul_apply]
    exact smul_comm _ _ _

/-- The Lie bracket of vector fields, the commutator `⁅D, E⁆_U = D_U ∘ E_U - E_U ∘ D_U` on every
open `U`. -/
noncomputable instance : Bracket (X.VectorField k) (X.VectorField k) :=
  ⟨fun D E ↦ mk (fun U ↦ ⁅D.app U, E.app U⁆) fun _ _ _ _ ↦ by
    simp [Derivation.commutator_apply, app_map]⟩

@[simp] theorem app_lie (D E : X.VectorField k) (U : X.Opens) :
    ⁅D, E⁆.app U = ⁅D.app U, E.app U⁆ := (rfl)

noncomputable instance instLieRing : LieRing (X.VectorField k) where
  add_lie _ _ _ := ext fun _ ↦ by simp [add_lie]
  lie_add _ _ _ := ext fun _ ↦ by simp [lie_add]
  lie_self _ := ext fun _ ↦ by simp
  leibniz_lie _ _ _ := ext fun _ ↦ by simp only [app_lie, app_add]; exact leibniz_lie ..

noncomputable instance instLieAlgebra : LieAlgebra k (X.VectorField k) where
  lie_smul _ _ _ := ext fun _ ↦ by simp

variable (k X) in
/-- Restriction of vector fields to an open `U`, as a morphism of Lie algebras into the
`k`-derivations of `Γ(X, U)`. -/
noncomputable def appLieHom (U : X.Opens) : X.VectorField k →ₗ⁅k⁆ Derivation k Γ(X, U) Γ(X, U) where
  toFun D := D.app U
  map_add' _ _ := app_add ..
  map_smul' _ _ := app_smul ..
  map_lie' := app_lie ..

@[simp] theorem appLieHom_apply (U : X.Opens) (D : X.VectorField k) :
    appLieHom k X U D = D.app U := (rfl)

/-! ### The `p`-th power of a vector field -/

section PPow

open TauCeti.AlgebraicGeometry

variable (p : ℕ) [Fact p.Prime] [SchemeCharP X p]

/-- The **`p`-th power of a vector field** on a scheme of characteristic `p`: the vector field
whose component on every open `U` is the `p`-th iterate of `D_U`. -/
noncomputable def pPow (D : X.VectorField k) : X.VectorField k :=
  mk (fun U ↦ Derivation.mk' ((D.app U : Module.End k Γ(X, U)) ^ p) fun a b ↦ by
      simpa [pow_apply_eq_iterate, smul_eq_mul] using (D.app U).iterate_leibniz_of_natCast_eq_zero
        p (SchemeCharP.natCast_eq_zero ‹_› U) a b)
    fun U V i a ↦ by
      have h : Function.Semiconj (X.presheaf.map i.op) (D.app U) (D.app V) :=
        fun b ↦ (D.app_map i b).symm
      simpa only [Derivation.coe_mk', pow_apply_eq_iterate, Derivation.coeFn_coe] using
        (h.iterate_right p a).symm

@[simp]
theorem pPow_app_apply (D : X.VectorField k) (U : X.Opens) (a : Γ(X, U)) :
    (D.pPow p).app U a = (D.app U)^[p] a := by
  simp [pPow, pow_apply_eq_iterate]

/-- On an open whose ring of sections has exponential characteristic `p`, for instance a nonempty
open (`TauCeti.AlgebraicGeometry.SchemeCharP.charP_sections`), the component of the `p`-th power
of a vector field is the `p`-th power of its component. -/
theorem pPow_app (D : X.VectorField k) (U : X.Opens) [ExpChar Γ(X, U) p] :
    (D.pPow p).app U = (D.app U).pPow p := by
  ext a
  simp

/-- **Hochschild's formula for vector fields.** For a global function `f` and a vector field `D`
on a scheme of characteristic `p`, `(f • D)^[p] = f ^ p • D^[p] + ((f • D)^(p - 1) f) • D`, where
`(f • D)^(p - 1) f` is the `(p - 1)`-st iterate of the derivation `f • D` of `Γ(X, ⊤)` applied
to `f`. -/
theorem pPow_smul (f : Γ(X, ⊤)) (D : X.VectorField k) :
    (f • D).pPow p = f ^ p • D.pPow p + ((f • D).app ⊤)^[p - 1] f • D := by
  ext U : 1
  rcases U.carrier.eq_empty_or_nonempty with hU | hU
  · have : Subsingleton Γ(X, U) :=
      CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty (SetLike.ext' hU))
    ext a
    exact Subsingleton.elim _ _
  have : Nonempty U := hU.to_subtype
  have := SchemeCharP.charP_sections ‹_› U
  have h : Function.Semiconj (X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op) ((f • D).app ⊤)
      ((f • D).app U) := fun b ↦ ((f • D).app_map _ b).symm
  rw [app_add, app_smul_globalSection, app_smul_globalSection, h.iterate_right]
  simp [pPow_app, Derivation.pPow_smul]

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k X) in
/-- The action of vector fields on families of local functions, `(D f)_U = D_U (f_U)`, as a
morphism of Lie algebras into the endomorphisms of the `k`-module `∏_U Γ(X, U)`. -/
private noncomputable def toEnd : X.VectorField k →ₗ⁅k⁆ Module.End k (∀ U : X.Opens, Γ(X, U)) where
  toFun D := LinearMap.pi fun U ↦ (D.app U : Module.End k Γ(X, U)) ∘ₗ LinearMap.proj U
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  map_lie' := by
    intro D E
    ext f U
    simp [Ring.lie_def]

private theorem toEnd_apply (D : X.VectorField k) (f : ∀ U : X.Opens, Γ(X, U)) (U : X.Opens) :
    toEnd k X D f U = D.app U (f U) :=
  (rfl)

private theorem toEnd_injective : Function.Injective (toEnd k X) := by
  classical
  intro D E h
  ext U a
  simpa [toEnd_apply] using congr($h (Pi.single U a) U)

private theorem toEnd_pPow (D : X.VectorField k) : toEnd k X (D.pPow p) = toEnd k X D ^ p := by
  have h (n : ℕ) (f : ∀ U : X.Opens, Γ(X, U)) (U : X.Opens) :
      (toEnd k X D)^[n] f U = (D.app U)^[n] (f U) := by
    induction n generalizing f with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ih, toEnd_apply, Function.iterate_succ_apply]
  ext f U
  rw [toEnd_apply, pPow_app_apply, pow_apply_eq_iterate, h]

/-- The restricted Lie algebra structure on vector fields, pulled back from the endomorphisms
of `∏_U Γ(X, U)` along `toEnd`. -/
private noncomputable abbrev restrictedLieAlgebraAux :
    TauCeti.RestrictedLieAlgebra k (X.VectorField k) p :=
  have hM (f : ∀ U : X.Opens, Γ(X, U)) : p • f = 0 :=
    funext fun U ↦ by simp [nsmul_eq_mul, SchemeCharP.natCast_eq_zero ‹_› U]
  letI := TauCeti.RestrictedLieAlgebra.ofModuleEnd k (∀ U : X.Opens, Γ(X, U)) p hM
  toEnd_injective.restrictedLieAlgebra (pPow p) fun D ↦
    (toEnd_pPow p D).trans (TauCeti.RestrictedLieAlgebra.ofModuleEnd_pMap k _ p hM _).symm

/-- The `p`-th power of vector fields is `p`-homogeneous: `(c • D)^[p] = c ^ p • D^[p]`. -/
theorem pPow_const_smul (c : k) (D : X.VectorField k) : (c • D).pPow p = c ^ p • D.pPow p :=
  (restrictedLieAlgebraAux p).pMap_smul c D

/-- **The `p`-th power and the adjoint action.** `ad (D^[p]) = (ad D) ^ p`. -/
theorem ad_pPow (D : X.VectorField k) :
    LieAlgebra.ad k (X.VectorField k) (D.pPow p) = LieAlgebra.ad k (X.VectorField k) D ^ p :=
  (restrictedLieAlgebraAux p).ad_pMap D

/-- **Jacobson's formula for vector fields.** `(D + E)^[p] = D^[p] + E^[p] + Λ_p(D, E)`, where
`Λ_p` is Jacobson's Lie polynomial. -/
theorem pPow_add (D E : X.VectorField k) :
    (D + E).pPow p = D.pPow p + E.pPow p + TauCeti.LieAlgebra.jacobson p D E :=
  (restrictedLieAlgebraAux p).pMap_add D E

/-- **Vector fields form a restricted Lie algebra** (Jacobson): on a scheme of prime
characteristic `p`, the `p`-map is the openwise `p`-th iterate `D ↦ D^[p]`. -/
noncomputable instance instRestrictedLieAlgebra :
    TauCeti.RestrictedLieAlgebra k (X.VectorField k) p where
  pMap := pPow p
  pMap_smul := pPow_const_smul p
  ad_pMap := ad_pPow p
  pMap_add := pPow_add p

/-- The `p`-map of the vector fields is `pPow`. -/
@[simp]
theorem pMap_eq_pPow (D : X.VectorField k) :
    TauCeti.RestrictedLieAlgebra.pMap k p D = D.pPow p :=
  (rfl)

variable (k X) in
/-- Restriction of vector fields to an open `U` whose ring of sections has exponential
characteristic `p` is a morphism of restricted Lie algebras into the `k`-derivations of
`Γ(X, U)`. -/
noncomputable def appRestrictedLieHom (U : X.Opens) [ExpChar Γ(X, U) p] :
    TauCeti.RestrictedLieHom k (X.VectorField k) (Derivation k Γ(X, U) Γ(X, U)) p where
  __ := appLieHom k X U
  map_pMap' D := pPow_app p D U

@[simp]
theorem appRestrictedLieHom_apply (U : X.Opens) [ExpChar Γ(X, U) p] (D : X.VectorField k) :
    appRestrictedLieHom k X p U D = D.app U :=
  (rfl)

end PPow

end VectorField

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.VectorField

open TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (p : ℕ) [Fact p.Prime] [CharP k p] [SchemeCharP X p]

/-- **Vector fields of additive or multiplicative type** (Rudakov–Šafarevič). Over an
algebraically closed field `k` of characteristic `p`, if the global vector fields on `X` form a
nonzero finite-dimensional `k`-vector space, then some nonzero vector field `D` satisfies
`D^[p] = 0` or `D^[p] = D`. -/
theorem exists_ne_zero_pPow_eq_zero_or_pPow_eq_self [FiniteDimensional k (X.VectorField k)]
    [Nontrivial (X.VectorField k)] :
    ∃ D : X.VectorField k, D ≠ 0 ∧ (D.pPow p = 0 ∨ D.pPow p = D) := by
  simpa using TauCeti.RestrictedLieAlgebra.exists_ne_zero_pMap_eq_zero_or_pMap_eq_self
    (k := k) (L := X.VectorField k) (p := p)

end AlgebraicGeometry.Scheme.VectorField
