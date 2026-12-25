/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic

/-!
# Isomorphisms of isogeny diagrams

An isomorphism of isogeny diagrams from `φ : W₁ → W₂` to `φ' : W₁' → W₂'` over a field `F` is a
pair of changes of variables `dom : W₁ ≅ W₁'` and `cod : W₂ ≅ W₂'` over `F` making the square
`cod ∘ φ = φ' ∘ dom` commute (`TauCeti.Isogeny.DiagramIso`). Between elliptic curves every
isogeny of degree one is the isogeny of a unique change of variables
(`TauCeti.Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one`), so a commuting square with
arbitrary degree-one vertical isogenies produces a `DiagramIso`
(`TauCeti.Isogeny.DiagramIso.ofDegreeEqOne`).

Diagram isomorphisms form a groupoid (`refl`, `symm`, `trans`), preserve the degree of the
isogeny (`degree_eq`), and are functorial under base change along field homomorphisms (`map`,
`baseChange`) and under passage to the dual isogeny (`dual`), where the domain and codomain
changes of variables are swapped because `(variableChangeIsogeny C h).dual` is the inverse change
of variables (`TauCeti.Isogeny.dual_variableChangeIsogeny`). Because precomposition with an
isogeny is right-cancellative, a diagram isomorphism is determined by its domain change of
variables alone (`DiagramIso.ext`), and for elliptic curves also by its codomain change of
variables (`DiagramIso.ext_cod`).

## Main definitions

* `TauCeti.Isogeny.DiagramIso`: an isomorphism of isogeny diagrams `φ ≅ φ'`.
* `TauCeti.Isogeny.DiagramIso.domIsogeny`, `TauCeti.Isogeny.DiagramIso.codIsogeny`: the vertical
  change-of-variables isogenies on the domain and codomain.
* `TauCeti.Isogeny.DiagramIso.refl`, `TauCeti.Isogeny.DiagramIso.symm`,
  `TauCeti.Isogeny.DiagramIso.trans`: the groupoid operations.
* `TauCeti.Isogeny.DiagramIso.ofDegreeEqOne`: construct a diagram isomorphism from a commuting
  square of degree-one isogenies.
* `TauCeti.Isogeny.DiagramIso.map`, `TauCeti.Isogeny.DiagramIso.baseChange`: base change of a
  diagram isomorphism along a homomorphism of fields.
* `TauCeti.Isogeny.DiagramIso.dual`: the induced isomorphism between dual isogenies.

## Main results

* `TauCeti.Isogeny.variableChangeIsogeny_map`: base change commutes with `variableChangeIsogeny`.
* `TauCeti.Isogeny.dual_variableChangeIsogeny`: the dual of a change-of-variables isogeny is the
  inverse change-of-variables isogeny.
* `TauCeti.Isogeny.DiagramIso.ext` and `TauCeti.Isogeny.DiagramIso.ext_cod`: a diagram isomorphism
  is determined by its domain component, and for elliptic curves also by its codomain component.
* `TauCeti.Isogeny.DiagramIso.degree_eq`: isomorphic isogenies have the same degree.
* Functoriality of `map` and `dual` with respect to `refl`, `symm`, and `trans`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1, III.3.1, III.4.12 and
  III.6.1.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine.CoordinateRing

namespace TauCeti.Isogeny

variable {F : Type*} [Field F]

/-! ### Base change and dual of `variableChangeIsogeny` -/

/-- **Base change commutes with `variableChangeIsogeny`**: applying a field homomorphism `f` to
the isogeny of a change of variables `C` gives the isogeny of the mapped change of variables
`C.map f`. -/
@[simp]
theorem variableChangeIsogeny_map {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve.Affine F}
    (C : VariableChange F) (h : C • W₁ = W₂) (f : F →+* K) :
    (variableChangeIsogeny C h).map f =
      variableChangeIsogeny (C.map f) (by rw [WeierstrassCurve.map_variableChange, h]) := by
  have hinv : (C.map f)⁻¹ = C⁻¹.map f :=
    (map_inv (VariableChange.mapHom f) C).symm
  refine Isogeny.ext (Affine.CoordinateRing.algHom_ext ?_ ?_)
  · simp only [map_pullback, CoordinatePullback.map_of_X, variableChangeIsogeny_pullback,
      variableChangePullback_apply, Affine.FunctionField.map_algebraMap_coordinateRing,
      variableChangeEquiv_symm_of_X, map_add, map_mul, map_pow,
      Affine.CoordinateRing.map_of_X, ← IsScalarTower.algebraMap_apply,
      Affine.FunctionField.map_algebraMap, hinv, VariableChange.map_u, VariableChange.map_r,
      Units.coe_map, MonoidHom.coe_ofClass]
  · simp only [map_pullback, CoordinatePullback.map_root, variableChangeIsogeny_pullback,
      variableChangePullback_apply, Affine.FunctionField.map_algebraMap_coordinateRing,
      variableChangeEquiv_symm_root, map_add, map_mul, map_pow,
      Affine.CoordinateRing.map_of_X, Affine.CoordinateRing.map_root,
      ← IsScalarTower.algebraMap_apply, Affine.FunctionField.map_algebraMap, hinv,
      VariableChange.map_u, VariableChange.map_s, VariableChange.map_t,
      Units.coe_map, MonoidHom.coe_ofClass]

/-- **The dual of a change-of-variables isogeny is the inverse change-of-variables isogeny**: a
change of variables has degree one, so its dual is its two-sided inverse. -/
@[simp]
theorem dual_variableChangeIsogeny {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
    [W₂.IsElliptic] (C : VariableChange F) (h : C • W₁ = W₂) :
    (variableChangeIsogeny C h).dual =
      variableChangeIsogeny C⁻¹ (by rw [← h, inv_smul_smul]) := by
  refine (variableChangeIsogeny C h).comp_right_injective ?_
  dsimp only
  apply Hom.ofIsogeny_injective
  rw [← Hom.ofIsogeny_comp_ofIsogeny, ofIsogeny_dual_comp_ofIsogeny, degree_variableChangeIsogeny,
    one_smul, variableChangeIsogeny_inv_comp, ← Hom.id_def]

/-! ### Isomorphisms of isogeny diagrams -/

/-- **An isomorphism of isogeny diagrams** from `φ : W₁ → W₂` to `φ' : W₁' → W₂'`: changes of
variables `dom : W₁ ≅ W₁'` and `cod : W₂ ≅ W₂'` over `F` making the square `cod ∘ φ = φ' ∘ dom`
commute. -/
structure DiagramIso {W₁ W₂ W₁' W₂' : WeierstrassCurve.Affine F}
    (φ : Isogeny W₁ W₂) (φ' : Isogeny W₁' W₂') where
  /-- The change of variables on the domain. -/
  dom : VariableChange F
  /-- The domain change of variables carries `W₁` to `W₁'`. -/
  dom_smul : dom • W₁ = W₁'
  /-- The change of variables on the codomain. -/
  cod : VariableChange F
  /-- The codomain change of variables carries `W₂` to `W₂'`. -/
  cod_smul : cod • W₂ = W₂'
  /-- The square commutes: `cod ∘ φ = φ' ∘ dom`. -/
  comm : (variableChangeIsogeny cod cod_smul).comp φ =
    φ'.comp (variableChangeIsogeny dom dom_smul)

namespace DiagramIso

variable {W₁ W₂ W₁' W₂' W₁'' W₂'' : WeierstrassCurve.Affine F}
  {φ : Isogeny W₁ W₂} {φ' : Isogeny W₁' W₂'} {φ'' : Isogeny W₁'' W₂''}

/-- The domain change-of-variables isogeny `W₁ → W₁'` of a diagram isomorphism. -/
noncomputable def domIsogeny (e : DiagramIso φ φ') : Isogeny W₁ W₁' :=
  variableChangeIsogeny e.dom e.dom_smul

/-- The codomain change-of-variables isogeny `W₂ → W₂'` of a diagram isomorphism. -/
noncomputable def codIsogeny (e : DiagramIso φ φ') : Isogeny W₂ W₂' :=
  variableChangeIsogeny e.cod e.cod_smul

theorem domIsogeny_def (e : DiagramIso φ φ') :
    e.domIsogeny = variableChangeIsogeny e.dom e.dom_smul := (rfl)

theorem codIsogeny_def (e : DiagramIso φ φ') :
    e.codIsogeny = variableChangeIsogeny e.cod e.cod_smul := (rfl)

/-- The commuting square of a diagram isomorphism, written with `domIsogeny` and `codIsogeny`. -/
theorem codIsogeny_comp (e : DiagramIso φ φ') : e.codIsogeny.comp φ = φ'.comp e.domIsogeny :=
  e.comm

/-- The domain vertical isogeny has degree one. -/
@[simp]
theorem degree_domIsogeny (e : DiagramIso φ φ') : e.domIsogeny.degree = 1 :=
  degree_variableChangeIsogeny e.dom e.dom_smul

/-- The codomain vertical isogeny has degree one. -/
@[simp]
theorem degree_codIsogeny (e : DiagramIso φ φ') : e.codIsogeny.degree = 1 :=
  degree_variableChangeIsogeny e.cod e.cod_smul

/-- **A diagram isomorphism is determined by its domain component**: if two diagram isomorphisms
`φ ≅ φ'` have the same domain change of variables, then they have the same codomain change of
variables too, because precomposition with `φ` is injective. -/
@[ext]
theorem ext {e₁ e₂ : DiagramIso φ φ'} (h : e₁.dom = e₂.dom) : e₁ = e₂ := by
  have hcod : e₁.cod = e₂.cod := by
    refine (variableChangeIsogeny_inj e₁.cod e₂.cod e₁.cod_smul e₂.cod_smul).1
      (φ.comp_right_injective ?_)
    dsimp only
    rw [e₁.comm, e₂.comm]
    congr 1
    exact (variableChangeIsogeny_inj _ _ _ _).2 h
  cases e₁
  cases e₂
  cases h
  cases hcod
  rfl

/-- **For elliptic curves, a diagram isomorphism is also determined by its codomain component**:
the morphism ring of elliptic curves has no zero divisors, so postcomposition with `φ'` is
injective as well. -/
theorem ext_cod [W₂'.IsElliptic] {e₁ e₂ : DiagramIso φ φ'} (h : e₁.cod = e₂.cod) : e₁ = e₂ := by
  have : W₁'.IsElliptic := φ'.isElliptic
  have : W₁.IsElliptic := (isElliptic_smul_iff e₁.dom W₁).1 (by rwa [e₁.dom_smul])
  refine ext <| (variableChangeIsogeny_inj e₁.dom e₂.dom e₁.dom_smul e₂.dom_smul).1 <|
    Hom.ofIsogeny_injective <| sub_eq_zero.1 <|
      (Hom.comp_eq_zero_iff.1 ?_).resolve_left (Hom.ofIsogeny_ne_zero φ')
  rw [Hom.comp_sub, Hom.ofIsogeny_comp_ofIsogeny, Hom.ofIsogeny_comp_ofIsogeny, ← e₁.comm,
    ← e₂.comm, (variableChangeIsogeny_inj e₁.cod e₂.cod e₁.cod_smul e₂.cod_smul).2 h, sub_self]

/-- **Isomorphic isogenies have the same degree.** -/
theorem degree_eq (e : DiagramIso φ φ') : φ.degree = φ'.degree := by
  have h := congrArg Isogeny.degree e.comm
  simpa only [degree_comp, degree_variableChangeIsogeny, one_mul, mul_one] using h

/-! ### Groupoid structure -/

/-- **The identity isomorphism** of an isogeny diagram `φ`. -/
def refl (φ : Isogeny W₁ W₂) : DiagramIso φ φ where
  dom := 1
  dom_smul := one_smul _ _
  cod := 1
  cod_smul := one_smul _ _
  comm := by simp

/-- **The inverse** of an isomorphism of isogeny diagrams. -/
def symm (e : DiagramIso φ φ') : DiagramIso φ' φ where
  dom := e.dom⁻¹
  dom_smul := inv_smul_eq_iff.mpr e.dom_smul.symm
  cod := e.cod⁻¹
  cod_smul := inv_smul_eq_iff.mpr e.cod_smul.symm
  comm := by
    have hdom : (variableChangeIsogeny e.dom e.dom_smul).comp
        (variableChangeIsogeny e.dom⁻¹ (inv_smul_eq_iff.mpr e.dom_smul.symm)) =
        Isogeny.id W₁' := by
      simp [variableChangeIsogeny_comp]
    calc (variableChangeIsogeny e.cod⁻¹ (inv_smul_eq_iff.mpr e.cod_smul.symm)).comp φ'
        = (variableChangeIsogeny e.cod⁻¹ (inv_smul_eq_iff.mpr e.cod_smul.symm)).comp
            ((φ'.comp (variableChangeIsogeny e.dom e.dom_smul)).comp
              (variableChangeIsogeny e.dom⁻¹ (inv_smul_eq_iff.mpr e.dom_smul.symm))) := by
          rw [comp_assoc, hdom, comp_id]
      _ = ((variableChangeIsogeny e.cod⁻¹ (inv_smul_eq_iff.mpr e.cod_smul.symm)).comp
            (variableChangeIsogeny e.cod e.cod_smul)).comp
            (φ.comp (variableChangeIsogeny e.dom⁻¹ (inv_smul_eq_iff.mpr e.dom_smul.symm))) := by
          rw [← e.comm, comp_assoc, comp_assoc]
      _ = φ.comp (variableChangeIsogeny e.dom⁻¹ (inv_smul_eq_iff.mpr e.dom_smul.symm)) := by
          rw [variableChangeIsogeny_inv_comp, id_comp]

/-- **The composite** of two isomorphisms of isogeny diagrams. -/
def trans (e₁ : DiagramIso φ φ') (e₂ : DiagramIso φ' φ'') : DiagramIso φ φ'' where
  dom := e₂.dom * e₁.dom
  dom_smul := by rw [mul_smul, e₁.dom_smul, e₂.dom_smul]
  cod := e₂.cod * e₁.cod
  cod_smul := by rw [mul_smul, e₁.cod_smul, e₂.cod_smul]
  comm := by
    rw [← variableChangeIsogeny_comp e₁.cod e₂.cod e₁.cod_smul e₂.cod_smul,
      ← variableChangeIsogeny_comp e₁.dom e₂.dom e₁.dom_smul e₂.dom_smul,
      comp_assoc, e₁.comm, ← comp_assoc, e₂.comm, comp_assoc]

@[simp] theorem dom_refl (φ : Isogeny W₁ W₂) : (refl φ).dom = 1 := (rfl)
@[simp] theorem cod_refl (φ : Isogeny W₁ W₂) : (refl φ).cod = 1 := (rfl)
@[simp] theorem dom_symm (e : DiagramIso φ φ') : e.symm.dom = e.dom⁻¹ := (rfl)
@[simp] theorem cod_symm (e : DiagramIso φ φ') : e.symm.cod = e.cod⁻¹ := (rfl)
@[simp] theorem dom_trans (e₁ : DiagramIso φ φ') (e₂ : DiagramIso φ' φ'') :
    (e₁.trans e₂).dom = e₂.dom * e₁.dom := (rfl)
@[simp] theorem cod_trans (e₁ : DiagramIso φ φ') (e₂ : DiagramIso φ' φ'') :
    (e₁.trans e₂).cod = e₂.cod * e₁.cod := (rfl)

@[simp]
theorem domIsogeny_refl (φ : Isogeny W₁ W₂) : (refl φ).domIsogeny = Isogeny.id W₁ := by
  simp [domIsogeny_def]

@[simp]
theorem codIsogeny_refl (φ : Isogeny W₁ W₂) : (refl φ).codIsogeny = Isogeny.id W₂ := by
  simp [codIsogeny_def]

@[simp]
theorem domIsogeny_trans (e₁ : DiagramIso φ φ') (e₂ : DiagramIso φ' φ'') :
    (e₁.trans e₂).domIsogeny = e₂.domIsogeny.comp e₁.domIsogeny := by
  simp [domIsogeny_def]

@[simp]
theorem codIsogeny_trans (e₁ : DiagramIso φ φ') (e₂ : DiagramIso φ' φ'') :
    (e₁.trans e₂).codIsogeny = e₂.codIsogeny.comp e₁.codIsogeny := by
  simp [codIsogeny_def]

@[simp]
theorem domIsogeny_symm_comp (e : DiagramIso φ φ') :
    e.symm.domIsogeny.comp e.domIsogeny = Isogeny.id W₁ :=
  variableChangeIsogeny_inv_comp e.dom e.dom_smul e.symm.dom_smul

@[simp]
theorem domIsogeny_comp_symm (e : DiagramIso φ φ') :
    e.domIsogeny.comp e.symm.domIsogeny = Isogeny.id W₁' := by
  have h : e.dom⁻¹⁻¹ • W₁ = W₁' := by simpa only [inv_inv] using e.dom_smul
  have h1 := variableChangeIsogeny_inv_comp e.dom⁻¹ e.symm.dom_smul h
  simpa only [domIsogeny_def, dom_symm, inv_inv] using h1

@[simp]
theorem codIsogeny_symm_comp (e : DiagramIso φ φ') :
    e.symm.codIsogeny.comp e.codIsogeny = Isogeny.id W₂ :=
  variableChangeIsogeny_inv_comp e.cod e.cod_smul e.symm.cod_smul

@[simp]
theorem codIsogeny_comp_symm (e : DiagramIso φ φ') :
    e.codIsogeny.comp e.symm.codIsogeny = Isogeny.id W₂' := by
  have h : e.cod⁻¹⁻¹ • W₂ = W₂' := by simpa only [inv_inv] using e.cod_smul
  have h1 := variableChangeIsogeny_inv_comp e.cod⁻¹ e.symm.cod_smul h
  simpa only [codIsogeny_def, cod_symm, inv_inv] using h1

@[simp]
theorem refl_trans (e : DiagramIso φ φ') : (refl φ).trans e = e :=
  DiagramIso.ext (by simp)

@[simp]
theorem trans_refl (e : DiagramIso φ φ') : e.trans (refl φ') = e :=
  DiagramIso.ext (by simp)

@[simp]
theorem trans_assoc {W₁''' W₂''' : WeierstrassCurve.Affine F} {φ''' : Isogeny W₁''' W₂'''}
    (e₁ : DiagramIso φ φ') (e₂ : DiagramIso φ' φ'') (e₃ : DiagramIso φ'' φ''') :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) :=
  DiagramIso.ext (by simp [mul_assoc])

@[simp]
theorem symm_refl (φ : Isogeny W₁ W₂) : (refl φ).symm = refl φ :=
  DiagramIso.ext (by simp)

@[simp]
theorem symm_symm (e : DiagramIso φ φ') : e.symm.symm = e :=
  DiagramIso.ext (by simp)

@[simp]
theorem symm_trans (e₁ : DiagramIso φ φ') (e₂ : DiagramIso φ' φ'') :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm :=
  DiagramIso.ext (by simp)

@[simp]
theorem symm_trans_self (e : DiagramIso φ φ') : e.symm.trans e = refl φ' :=
  DiagramIso.ext (by simp)

@[simp]
theorem trans_symm_self (e : DiagramIso φ φ') : e.trans e.symm = refl φ :=
  DiagramIso.ext (by simp)

/-! ### Construction from arbitrary degree-one isogenies -/

/-- **Construct a diagram isomorphism from a commuting square of degree-one isogenies**: between
elliptic curves every isogeny of degree one comes from a change of variables
(`TauCeti.Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one`). Only `[W₂'.IsElliptic]` is
assumed; ellipticity of the other three curves is derived from the isogenies. -/
noncomputable def ofDegreeEqOne [W₂'.IsElliptic] (α : Isogeny W₁ W₁') (β : Isogeny W₂ W₂')
    (hα : α.degree = 1) (hβ : β.degree = 1) (h : β.comp φ = φ'.comp α) : DiagramIso φ φ' :=
  haveI : W₁'.IsElliptic := φ'.isElliptic
  haveI : W₁.IsElliptic := α.isElliptic
  haveI : W₂.IsElliptic := β.isElliptic
  let h₁ := exists_variableChangeIsogeny_eq_of_degree_eq_one α hα
  let h₂ := exists_variableChangeIsogeny_eq_of_degree_eq_one β hβ
  { dom := h₁.choose
    dom_smul := h₁.choose_spec.choose
    cod := h₂.choose
    cod_smul := h₂.choose_spec.choose
    comm := by rw [h₁.choose_spec.choose_spec, h₂.choose_spec.choose_spec, h] }

@[simp]
theorem domIsogeny_ofDegreeEqOne [W₂'.IsElliptic] (α : Isogeny W₁ W₁') (β : Isogeny W₂ W₂')
    (hα : α.degree = 1) (hβ : β.degree = 1) (h : β.comp φ = φ'.comp α) :
    (ofDegreeEqOne α β hα hβ h).domIsogeny = α :=
  haveI : W₁'.IsElliptic := φ'.isElliptic
  haveI : W₁.IsElliptic := α.isElliptic
  (exists_variableChangeIsogeny_eq_of_degree_eq_one α hα).choose_spec.choose_spec

@[simp]
theorem codIsogeny_ofDegreeEqOne [W₂'.IsElliptic] (α : Isogeny W₁ W₁') (β : Isogeny W₂ W₂')
    (hα : α.degree = 1) (hβ : β.degree = 1) (h : β.comp φ = φ'.comp α) :
    (ofDegreeEqOne α β hα hβ h).codIsogeny = β :=
  haveI : W₂.IsElliptic := β.isElliptic
  (exists_variableChangeIsogeny_eq_of_degree_eq_one β hβ).choose_spec.choose_spec

/-! ### Base change -/

section Map

variable {K : Type*} [Field K]

/-- **Base change of an isomorphism of isogeny diagrams** along a field homomorphism `f : F →+* K`.
-/
def map (e : DiagramIso φ φ') (f : F →+* K) : DiagramIso (φ.map f) (φ'.map f) where
  dom := e.dom.map f
  dom_smul := by rw [WeierstrassCurve.map_variableChange, e.dom_smul]
  cod := e.cod.map f
  cod_smul := by rw [WeierstrassCurve.map_variableChange, e.cod_smul]
  comm := by
    rw [← variableChangeIsogeny_map e.cod e.cod_smul f,
      ← variableChangeIsogeny_map e.dom e.dom_smul f, ← comp_map, ← comp_map, e.comm]

@[simp]
theorem dom_map (e : DiagramIso φ φ') (f : F →+* K) : (e.map f).dom = e.dom.map f := (rfl)

@[simp]
theorem cod_map (e : DiagramIso φ φ') (f : F →+* K) : (e.map f).cod = e.cod.map f := (rfl)

@[simp]
theorem domIsogeny_map (e : DiagramIso φ φ') (f : F →+* K) :
    (e.map f).domIsogeny = e.domIsogeny.map f := by
  simp [domIsogeny_def]

@[simp]
theorem codIsogeny_map (e : DiagramIso φ φ') (f : F →+* K) :
    (e.map f).codIsogeny = e.codIsogeny.map f := by
  simp [codIsogeny_def]

@[simp]
theorem map_refl (φ : Isogeny W₁ W₂) (f : F →+* K) :
    (refl φ).map f = refl (φ.map f) :=
  DiagramIso.ext (map_one (VariableChange.mapHom f))

@[simp]
theorem map_symm (e : DiagramIso φ φ') (f : F →+* K) :
    e.symm.map f = (e.map f).symm :=
  DiagramIso.ext (map_inv (VariableChange.mapHom f) e.dom)

@[simp]
theorem map_trans (e₁ : DiagramIso φ φ') (e₂ : DiagramIso φ' φ'') (f : F →+* K) :
    (e₁.trans e₂).map f = (e₁.map f).trans (e₂.map f) :=
  DiagramIso.ext (map_mul (VariableChange.mapHom f) e₂.dom e₁.dom)

variable (K) in
/-- Base change of an isomorphism of isogeny diagrams to a field extension `K` of `F`. -/
abbrev baseChange [Algebra F K] {W₁ W₂ W₁' W₂' : WeierstrassCurve F}
    {φ : Isogeny W₁.toAffine W₂.toAffine} {φ' : Isogeny W₁'.toAffine W₂'.toAffine}
    (e : DiagramIso φ φ') : DiagramIso (φ.baseChange K) (φ'.baseChange K) :=
  e.map (algebraMap F K)

end Map

/-! ### Dual isogeny -/

section Dual

variable [W₁.IsElliptic] [W₂.IsElliptic] [W₁'.IsElliptic] [W₂'.IsElliptic]

/-- **The dual of an isomorphism of isogeny diagrams**: an isomorphism `φ ≅ φ'` with vertical maps
`(dom, cod)` induces an isomorphism `φ̂ ≅ φ̂'` with vertical maps `(cod, dom)`. -/
def dual (e : DiagramIso φ φ') : DiagramIso φ.dual φ'.dual where
  dom := e.cod
  dom_smul := e.cod_smul
  cod := e.dom
  cod_smul := e.dom_smul
  comm := by
    have h := congrArg Isogeny.dual e.comm
    rw [← dual_comp_dual, ← dual_comp_dual, dual_variableChangeIsogeny,
      dual_variableChangeIsogeny] at h
    calc (variableChangeIsogeny e.dom e.dom_smul).comp φ.dual
        = (variableChangeIsogeny e.dom e.dom_smul).comp
            ((φ.dual.comp (variableChangeIsogeny e.cod⁻¹
                (inv_smul_eq_iff.mpr e.cod_smul.symm))).comp
              (variableChangeIsogeny e.cod e.cod_smul)) := by
          rw [comp_assoc, variableChangeIsogeny_inv_comp, comp_id]
      _ = ((variableChangeIsogeny e.dom e.dom_smul).comp
            (variableChangeIsogeny e.dom⁻¹ (inv_smul_eq_iff.mpr e.dom_smul.symm))).comp
            (φ'.dual.comp (variableChangeIsogeny e.cod e.cod_smul)) := by
          rw [h, comp_assoc, comp_assoc]
      _ = φ'.dual.comp (variableChangeIsogeny e.cod e.cod_smul) := by
          simp [variableChangeIsogeny_comp]

@[simp] theorem dom_dual (e : DiagramIso φ φ') : e.dual.dom = e.cod := (rfl)
@[simp] theorem cod_dual (e : DiagramIso φ φ') : e.dual.cod = e.dom := (rfl)

@[simp]
theorem domIsogeny_dual (e : DiagramIso φ φ') : e.dual.domIsogeny = e.codIsogeny := (rfl)

@[simp]
theorem codIsogeny_dual (e : DiagramIso φ φ') : e.dual.codIsogeny = e.domIsogeny := (rfl)

@[simp]
theorem dual_refl (φ : Isogeny W₁ W₂) : (refl φ).dual = refl φ.dual :=
  DiagramIso.ext rfl

@[simp]
theorem dual_symm (e : DiagramIso φ φ') : e.symm.dual = e.dual.symm :=
  DiagramIso.ext rfl

@[simp]
theorem dual_trans [W₁''.IsElliptic] [W₂''.IsElliptic]
    (e₁ : DiagramIso φ φ') (e₂ : DiagramIso φ' φ'') :
    (e₁.trans e₂).dual = e₁.dual.trans e₂.dual :=
  DiagramIso.ext rfl

end Dual

end DiagramIso

end TauCeti.Isogeny
