/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.EquationDifferential
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Restrict
public import TauCeti.CategoryTheory.Yoneda

/-!
# Weakly holomorphic forms on a moduli problem of elliptic curves

Let `R` be a commutative ring and `𝒫` a moduli problem over the category `Ell/R` of elliptic curves
over `R`-schemes. Following Deligne–Serre and Katz, a modular form of weight `k` is a rule `F` which
assigns to every elliptic curve `E/S` over an `R`-scheme `S` with a level structure `α ∈ 𝒫(E/S)` a
section `F(E/S, α)` of `ω_{E/S}^{⊗k}` over `S`, compatibly with isomorphisms and base change. The
`R`-module of these rules is `𝒫.weaklyHolomorphicForms k`. The forms are called weakly holomorphic
because nothing is required at the cusps: conditions on the expansions at Tate curves single out
holomorphic modular forms and cusp forms.

Suppose that `𝒫` is represented by an elliptic curve `U = (𝓔/Y)`, for example the universal elliptic
curve over a fine modular curve. Evaluating a rule on `𝓔/Y` with its universal level structure gives
a section of `ω_{𝓔/Y}^{⊗k}` over `Y`. Conversely a section over `Y` pulls back along the classifying
arrow of every `(E/S, α)`. These two maps are inverse to each other, so
`𝒫.weaklyHolomorphicForms k ≃ₗ[R] Γ(Y, ω_{𝓔/Y}^{⊗k})` (`universalEquiv`).

This isomorphism is compatible with morphisms of moduli problems and with extension of scalars. For
a ring homomorphism `φ : R →+* R'`, a rule over `R` restricts to a rule on elliptic curves over
`R'`-schemes (`baseChange`). If the restricted problem is represented by `𝓔'/Y'`, the section over
`Y'` attached to the restricted rule is the pullback of the section over `Y` attached to the
original one, along the classifying arrow of the universal level structure on `𝓔'/Y'`
(`universalEquiv_baseChange`).

If `η` is an invariant differential on `E/S` which vanishes nowhere, then `F(E/S, α) = c • η^k` for
a unique function `c` on `S`, the coefficient `F(E/S, η, α)` of Katz. It commutes with base change,
and replacing `η` by `u • η` for a unit `u` multiplies it by `u⁻ᵏ` (`coefficient_units_smul`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms P k`: the `R`-module of rules of
  weight `k` on the moduli problem `P`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms.comap`: the action of morphisms of
  moduli problems on rules.
* `TauCeti.AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms.universalEquiv`: rules on a
  representable problem are the sections of `ω^{⊗k}` over the representing scheme.
* `TauCeti.AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms.baseChange`: extension of scalars.
* `TauCeti.AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms.coefficient`: the coefficient of a
  rule relative to an invariant differential vanishing nowhere.

## Main results

* `ModuliProblem.weaklyHolomorphicForms.universalEquiv_comap` and
  `ModuliProblem.weaklyHolomorphicForms.universalEquiv_baseChange`: compatibility of
  `universalEquiv` with morphisms of moduli problems and with extension of scalars.
* `ModuliProblem.weaklyHolomorphicForms.baseChange_id_apply` and
  `ModuliProblem.weaklyHolomorphicForms.baseChange_comp_apply`: extension of scalars is functorial
  in the base ring.
* `ModuliProblem.weaklyHolomorphicForms.coefficient_units_smul` and
  `ModuliProblem.weaklyHolomorphicForms.coefficient_map`: the coefficient has weight `-k` in the
  differential and commutes with base change.
* `ModuliProblem.weaklyHolomorphicForms.coefficient_comap` and
  `ModuliProblem.weaklyHolomorphicForms.coefficient_baseChange`: the coefficient is compatible with
  morphisms of moduli problems and with extension of scalars.
* `ModuliProblem.weaklyHolomorphicForms.differentialPowerEquiv_symm_apply_eq_coefficient`: the
  coefficient relative to the invariant differential of a Weierstrass equation.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, Modular Functions of One
  Variable III, Lecture Notes in Mathematics 350, 1973, §§1.1–1.2.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2.1.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 4.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

noncomputable section

variable {R : Type u} [CommRing R] {P Q Q' : ModuliProblem (Spec (.of R))} {k : ℕ}

variable (P k) in
/-- **Weakly holomorphic forms of weight `k` on a moduli problem** `P` over `Ell/R`: the `R`-module
of rules `F` assigning to every object `X = (E/S)` of `Ell/R` and every level structure `α ∈ P(E/S)`
a section `F X α` of `ω_{E/S}^{⊗k}` over `S`, such that for every arrow `f : X ⟶ Y` of `Ell/R` the
value on the pullback of `α` is the pullback of the value on `α`. No condition is imposed at the
cusps. -/
def weaklyHolomorphicForms :
    Submodule R (∀ X : EllObj (Spec (.of R)), P.obj (op X) → Γ(X.differentialPower k, ⊤)) where
  carrier := {F | ∀ ⦃X Y : EllObj (Spec (.of R))⦄ (f : X ⟶ Y) (α : P.obj (op Y)),
    F X (P.map f.op α) = f.pullbackDifferentialPower k (F Y α)}
  add_mem' hF hG X Y f α := by simp [hF f α, hG f α]
  zero_mem' X Y f α := by simp
  smul_mem' r F hF X Y f α := by simp only [Pi.smul_apply, hF f α, map_smul]

namespace weaklyHolomorphicForms

/-- A rule is a weakly holomorphic form when it is compatible with the arrows of `Ell/R`. -/
theorem mem_iff {F : ∀ X : EllObj (Spec (.of R)), P.obj (op X) → Γ(X.differentialPower k, ⊤)} :
    F ∈ P.weaklyHolomorphicForms k ↔
      ∀ ⦃X Y : EllObj (Spec (.of R))⦄ (f : X ⟶ Y) (α : P.obj (op Y)),
        F X (P.map f.op α) = f.pullbackDifferentialPower k (F Y α) :=
  Iff.rfl

/-- A form is a function of an elliptic curve and a level structure on it. -/
instance : CoeFun (P.weaklyHolomorphicForms k)
    fun _ ↦ ∀ X : EllObj (Spec (.of R)), P.obj (op X) → Γ(X.differentialPower k, ⊤) :=
  ⟨Subtype.val⟩

/-- Two forms are equal when they have the same values. -/
@[ext]
theorem ext {F G : P.weaklyHolomorphicForms k} (h : ∀ X α, F X α = G X α) : F = G :=
  Subtype.ext (funext₂ h)

/-- The value of a form on a pulled-back level structure is the pullback of its value. -/
theorem apply_map (F : P.weaklyHolomorphicForms k) {X Y : EllObj (Spec (.of R))} (f : X ⟶ Y)
    (α : P.obj (op Y)) : F X (P.map f.op α) = f.pullbackDifferentialPower k (F Y α) :=
  F.property f α

/-! ### Morphisms of moduli problems -/

/-- A morphism `ψ : P ⟶ Q` of moduli problems turns a form `F` on `Q` into the form
`(E/S, α) ↦ F(E/S, ψ α)` on `P`. -/
def comap (ψ : P ⟶ Q) : Q.weaklyHolomorphicForms k →ₗ[R] P.weaklyHolomorphicForms k where
  toFun F := ⟨fun X α ↦ F X (ψ.app (op X) α), fun X Y f α ↦ by
    rw [← apply_map, ← NatTrans.naturality_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem comap_apply (ψ : P ⟶ Q) (F : Q.weaklyHolomorphicForms k) (X : EllObj (Spec (.of R)))
    (α : P.obj (op X)) : (comap ψ F) X α = F X (ψ.app (op X) α) :=
  (rfl)

@[simp]
theorem comap_id : comap (k := k) (𝟙 P) = LinearMap.id :=
  (rfl)

@[simp]
theorem comap_comap (ψ : P ⟶ Q) (χ : Q ⟶ Q') (F : Q'.weaklyHolomorphicForms k) :
    comap ψ (comap χ F) = comap (ψ ≫ χ) F :=
  (rfl)

/-- Isomorphic moduli problems have the same forms. -/
def congr (e : P ≅ Q) : P.weaklyHolomorphicForms k ≃ₗ[R] Q.weaklyHolomorphicForms k :=
  LinearEquiv.ofLinearMap (comap e.inv) (comap e.hom)
    (LinearMap.ext fun F ↦ by simp) (LinearMap.ext fun F ↦ by simp)

@[simp]
theorem congr_apply (e : P ≅ Q) (F : P.weaklyHolomorphicForms k) : congr e F = comap e.inv F :=
  (rfl)

@[simp]
theorem congr_symm_apply (e : P ≅ Q) (F : Q.weaklyHolomorphicForms k) :
    (congr e).symm F = comap e.hom F :=
  (rfl)

/-! ### Forms on a representable moduli problem -/

variable {U : EllObj (Spec (.of R))}

/-- Let `U` represent `P`. A section `s` of `ω^{⊗k}` over the base of `U` defines a form on `P`: its
value on `(E/S, α)` is the pullback of `s` along the arrow `(E/S) ⟶ U` classifying `α`. -/
def ofSection (h : P.RepresentableBy U) (s : Γ(U.differentialPower k, ⊤)) :
    P.weaklyHolomorphicForms k :=
  ⟨fun _ α ↦ (h.homEquiv.symm α).pullbackDifferentialPower k s, fun X Y f α ↦ by
    beta_reduce
    rw [← h.comp_homEquiv_symm, EllObj.Hom.pullbackDifferentialPower_comp, LinearMap.comp_apply]⟩

@[simp]
theorem ofSection_apply (h : P.RepresentableBy U) (s : Γ(U.differentialPower k, ⊤))
    (X : EllObj (Spec (.of R))) (α : P.obj (op X)) :
    (ofSection h s) X α = (h.homEquiv.symm α).pullbackDifferentialPower k s :=
  (rfl)

variable (k) in
/-- **Forms on a representable moduli problem are sections over the representing scheme.** Let
`U = (𝓔/Y)` represent `P`. Evaluation on `𝓔/Y` with its universal level structure is an `R`-linear
isomorphism from the forms of weight `k` on `P` to `Γ(Y, ω_{𝓔/Y}^{⊗k})`. Its inverse pulls a
section back along classifying arrows (`ofSection`). -/
def universalEquiv (h : P.RepresentableBy U) :
    P.weaklyHolomorphicForms k ≃ₗ[R] Γ(U.differentialPower k, ⊤) where
  toFun F := F U (h.homEquiv (𝟙 U))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ofSection h
  left_inv F := ext fun X α ↦ by
    rw [ofSection_apply, ← apply_map, ← h.homEquiv_eq, Equiv.apply_symm_apply]
  right_inv s := by simp

theorem universalEquiv_apply (h : P.RepresentableBy U) (F : P.weaklyHolomorphicForms k) :
    universalEquiv k h F = F U (h.homEquiv (𝟙 U)) :=
  (rfl)

/-- The inverse of `universalEquiv` is `ofSection`. This is not a `simp` lemma, so that
`LinearEquiv.apply_symm_apply` and `LinearEquiv.symm_apply_apply` apply to `universalEquiv`. -/
theorem universalEquiv_symm_apply (h : P.RepresentableBy U) (s : Γ(U.differentialPower k, ⊤)) :
    (universalEquiv k h).symm s = ofSection h s :=
  (rfl)

/-- The value of a form on the level structure classified by an arrow `f` to the representing object
is the pullback along `f` of the section attached to the form. -/
theorem apply_homEquiv (h : P.RepresentableBy U) (F : P.weaklyHolomorphicForms k)
    {X : EllObj (Spec (.of R))} (f : X ⟶ U) :
    F X (h.homEquiv f) = f.pullbackDifferentialPower k (universalEquiv k h F) := by
  rw [h.homEquiv_eq, apply_map, universalEquiv_apply]

/-- The value of a form on `(E/S, α)` is the pullback, along the arrow classifying `α`, of the
section attached to the form. -/
theorem apply_eq_pullbackDifferentialPower (h : P.RepresentableBy U)
    (F : P.weaklyHolomorphicForms k) (X : EllObj (Spec (.of R))) (α : P.obj (op X)) :
    F X α = (h.homEquiv.symm α).pullbackDifferentialPower k (universalEquiv k h F) := by
  rw [← apply_homEquiv, Equiv.apply_symm_apply]

/-- **Naturality in the moduli problem.** Let `U` and `V` represent `P` and `Q`, and let
`ψ : P ⟶ Q`. The section attached to `comap ψ F` is the pullback of the section attached to `F`
along the arrow `U ⟶ V` induced by `ψ`. For `ψ = 𝟙 P` this compares two objects representing `P`. -/
theorem universalEquiv_comap {V : EllObj (Spec (.of R))} (h : P.RepresentableBy U)
    (h' : Q.RepresentableBy V) (ψ : P ⟶ Q) (F : Q.weaklyHolomorphicForms k) :
    universalEquiv k h (comap ψ F) =
      (h.homOfNatTrans h' ψ).pullbackDifferentialPower k (universalEquiv k h' F) := by
  rw [universalEquiv_apply, comap_apply, ← h.homEquiv_homOfNatTrans h' ψ, apply_homEquiv]

/-! ### Extension of scalars -/

section BaseChange

variable {R' : Type u} [CommRing R'] (φ : R →+* R')

/-- **Extension of scalars.** For `φ : R →+* R'`, a form over `R` restricts to a form on elliptic
curves over `R'`-schemes, regarded as `R`-schemes through `φ`. -/
def baseChange : P.weaklyHolomorphicForms k →ₛₗ[φ]
    (P.restrict (Spec.map (CommRingCat.ofHom φ))).weaklyHolomorphicForms k where
  -- level structures for the restricted problem on `X` are by definition those for `P` on
  -- `(EllObj.map _).obj X`, and pull back in the same way
  toFun F := ⟨fun X α ↦ EllObj.mapDifferentialPowerSections φ X k (F ((EllObj.map _).obj X) α),
    fun X _ f α ↦ (congrArg (EllObj.mapDifferentialPowerSections φ X k)
      (F.property ((EllObj.map (Spec.map (CommRingCat.ofHom φ))).map f) α)).trans
        (EllObj.mapDifferentialPowerSections_pullbackDifferentialPower φ f _)⟩
  map_add' _ _ := ext fun X _ ↦ map_add (EllObj.mapDifferentialPowerSections φ X k) _ _
  map_smul' r _ := ext fun X _ ↦ map_smulₛₗ (EllObj.mapDifferentialPowerSections φ X k) r _

@[simp]
theorem baseChange_apply (F : P.weaklyHolomorphicForms k) (X : EllObj (Spec (.of R')))
    (α : (P.restrict (Spec.map (CommRingCat.ofHom φ))).obj (op X)) :
    (baseChange φ F) X α =
      EllObj.mapDifferentialPowerSections φ X k (F ((EllObj.map _).obj X) α) :=
  (rfl)

/-- The value of a form on `(E/S, α)` does not change when the structure morphism of `S` is replaced
by an equal one. -/
private theorem apply_map_eqToHom (F : P.weaklyHolomorphicForms k) (X : EllObj (Spec (.of R)))
    {s : X.base ⟶ Spec (.of R)} (hs : s = X.structureMap) (α : P.obj (op X)) :
    F ⟨X.base, s, X.curve⟩ (P.map (eqToHom (by rw [hs])).op α) = F X α := by
  subst hs
  simp

/-- **Extension of scalars along the identity of `R` is the identity**: the two forms agree after
the identification of level structures on `E/S` along the equality `EllObj.map_id_obj`. -/
theorem baseChange_id_apply (F : P.weaklyHolomorphicForms k) (X : EllObj (Spec (.of R)))
    (α : P.obj (op X)) :
    baseChange (RingHom.id R) F X (P.map (eqToHom (by
      rw [CommRingCat.ofHom_id, Spec.map_id, EllObj.map_id_obj])).op α) = F X α := by
  rw [baseChange_apply, EllObj.mapDifferentialPowerSections_apply]
  -- `EllObj.map p` sends `(E/S)` to `⟨X.base, X.structureMap ≫ p, X.curve⟩` by definition
  exact apply_map_eqToHom F X
    (s := X.structureMap ≫ Spec.map (CommRingCat.ofHom (RingHom.id R))) (by simp) α

/-- **Extension of scalars along a composite** `ψ ∘ φ` is extension along `φ` and then along `ψ`:
the two forms agree after the identification of level structures on `E/S` along the equality
`EllObj.map_comp_obj`. -/
theorem baseChange_comp_apply {R'' : Type u} [CommRing R''] (ψ : R' →+* R'')
    (F : P.weaklyHolomorphicForms k) (X : EllObj (Spec (.of R'')))
    (α : P.obj (op ((EllObj.map (Spec.map (CommRingCat.ofHom φ))).obj
      ((EllObj.map (Spec.map (CommRingCat.ofHom ψ))).obj X)))) :
    baseChange (ψ.comp φ) F X (P.map (eqToHom (by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, EllObj.map_comp_obj])).op α) =
      baseChange ψ (baseChange φ F) X α := by
  have hs : X.structureMap ≫ Spec.map (CommRingCat.ofHom (ψ.comp φ)) =
      (X.structureMap ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom φ) := by
    simp
  rw [baseChange_apply, EllObj.mapDifferentialPowerSections_apply, baseChange_apply,
    EllObj.mapDifferentialPowerSections_apply, baseChange_apply,
    EllObj.mapDifferentialPowerSections_apply]
  -- `EllObj.map p` sends `(E/S)` to `⟨X.base, X.structureMap ≫ p, X.curve⟩` by definition
  exact apply_map_eqToHom F ((EllObj.map (Spec.map (CommRingCat.ofHom φ))).obj
    ((EllObj.map (Spec.map (CommRingCat.ofHom ψ))).obj X)) hs α

/-- Extension of scalars is natural in the moduli problem. -/
theorem baseChange_comap (ψ : P ⟶ Q) (F : Q.weaklyHolomorphicForms k) :
    baseChange φ (comap ψ F) =
      comap (Functor.whiskerLeft (EllObj.map (Spec.map (CommRingCat.ofHom φ))).op ψ)
        (baseChange φ F) := by
  ext X α
  simp

/-- **Compatibility with extension of scalars.** Let `U` represent `P` over `R` and let `U'`
represent its restriction to `R'`, for example the base change of `U` to `R'`. The section
attached to the extension of scalars of `F` is the pullback of the section attached to `F` along the
arrow `U' ⟶ U` of `Ell/R` classifying the universal level structure of `U'`. -/
theorem universalEquiv_baseChange {U' : EllObj (Spec (.of R'))} (h : P.RepresentableBy U)
    (h' : (P.restrict (Spec.map (CommRingCat.ofHom φ))).RepresentableBy U')
    (F : P.weaklyHolomorphicForms k) :
    universalEquiv k h' (baseChange φ F) =
      EllObj.mapDifferentialPowerSections φ U' k
        ((h.homEquiv.symm (h'.homEquiv (𝟙 U'))).pullbackDifferentialPower k
          (universalEquiv k h F)) := by
  rw [universalEquiv_apply, baseChange_apply, apply_eq_pullbackDifferentialPower h F]

end BaseChange

/-! ### The coefficient relative to a differential -/

section Coefficient

variable (F : P.weaklyHolomorphicForms k) {X Y : EllObj (Spec (.of R))} (α : P.obj (op Y))
  {η : Γ(Y.curve.invariantDifferentialLine.obj, ⊤)}
  (hη : Y.curve.invariantDifferentialLine.obj.nonvanishingLocus η = ⊤)

/-- The **coefficient** `F(E/S, η, α)` of a form of weight `k` relative to an invariant differential
`η` of `E/S` which vanishes nowhere: the function `c` on `S` with `F(E/S, α) = c • η^k`. -/
def coefficient : Γ(Y.base, ⊤) :=
  (Scheme.Modules.smulTensorPowSectionEquiv hη k).symm (F Y α)

/-- The coefficient `c` is characterised by `F(E/S, α) = c • η^k`. -/
theorem coefficient_eq_iff {c : Γ(Y.base, ⊤)} :
    coefficient F α hη = c ↔ F Y α = c • Scheme.Modules.tensorPowSection η k := by
  rw [coefficient, LinearEquiv.symm_apply_eq, Scheme.Modules.smulTensorPowSectionEquiv_apply]

/-- The value of a form is its coefficient times `η^k`. -/
@[simp]
theorem coefficient_smul_tensorPowSection :
    coefficient F α hη • Scheme.Modules.tensorPowSection η k = F Y α :=
  ((coefficient_eq_iff F α hη).mp rfl).symm

/-- The coefficient of the zero form is zero. -/
@[simp]
theorem coefficient_zero : coefficient (0 : P.weaklyHolomorphicForms k) α hη = 0 := by
  simp [coefficient]

/-- The coefficient of a sum of forms is the sum of their coefficients. -/
@[simp]
theorem coefficient_add (G : P.weaklyHolomorphicForms k) :
    coefficient (F + G) α hη = coefficient F α hη + coefficient G α hη := by
  simp [coefficient]

/-- The coefficient of `-F` is the negative of the coefficient of `F`. -/
@[simp]
theorem coefficient_neg : coefficient (-F) α hη = -coefficient F α hη := by
  simp [coefficient]

/-- The coefficient of a difference of forms is the difference of their coefficients. -/
@[simp]
theorem coefficient_sub (G : P.weaklyHolomorphicForms k) :
    coefficient (F - G) α hη = coefficient F α hη - coefficient G α hη := by
  simp [coefficient]

/-- The coefficient of `r • F`, for `r` in the base ring `R`, is the function on `S` given by `r`
times the coefficient of `F`. -/
@[simp]
theorem coefficient_smul (r : R) :
    coefficient (r • F) α hη =
      Scheme.Modules.baseRingToGlobalSections R Y.base r * coefficient F α hη := by
  simp [coefficient_eq_iff, mul_smul]

/-- The coefficient of `comap ψ F` on `(E/S, α)` is the coefficient of `F` on `(E/S, ψ α)`. -/
@[simp]
theorem coefficient_comap (F : Q.weaklyHolomorphicForms k) (ψ : P ⟶ Q) :
    coefficient (comap ψ F) α hη = coefficient F (ψ.app (op Y) α) hη := by
  rw [coefficient_eq_iff, comap_apply, coefficient_smul_tensorPowSection]

/-- **The weight of the coefficient.** Multiplying the differential `η` by a unit `u` multiplies the
coefficient of a form of weight `k` by `u⁻ᵏ`. -/
theorem coefficient_units_smul (u : Γ(Y.base, ⊤)ˣ) :
    coefficient F α ((Scheme.Modules.nonvanishingLocus_units_smul u η).trans hη) =
      ((u⁻¹ ^ k : Γ(Y.base, ⊤)ˣ) : Γ(Y.base, ⊤)) * coefficient F α hη := by
  rw [coefficient_eq_iff, Scheme.Modules.tensorPowSection_smul, smul_smul,
    ← coefficient_smul_tensorPowSection F α hη]
  congr 1
  grind [Units.inv_mul, inv_pow, Units.val_pow_eq_pow_val]

/-- **The coefficient commutes with base change**: the coefficient on the pullback of `(E/S, α)`
relative to the pullback of `η` is the pullback of the coefficient. -/
theorem coefficient_map (f : X ⟶ Y) :
    coefficient F (P.map f.op α) ((f.nonvanishingLocus_pullbackDifferential η).trans
        ((congrArg (f.base ⁻¹ᵁ ·) hη).trans f.base.preimage_top)) =
      f.base.appTop (coefficient F α hη) := by
  rw [coefficient_eq_iff, ← EllObj.Hom.pullbackDifferentialPower_tensorPowSection,
    ← EllObj.Hom.pullbackDifferentialPower_smul, coefficient_smul_tensorPowSection, apply_map]

/-- The coefficient of the extension of scalars of `F` on an elliptic curve `E/S` over an
`R'`-scheme is the coefficient of `F` on `E/S`, with `S` regarded as an `R`-scheme. -/
@[simp]
theorem coefficient_baseChange {R' : Type u} [CommRing R'] (φ : R →+* R')
    {X : EllObj (Spec (.of R'))} (α : (P.restrict (Spec.map (CommRingCat.ofHom φ))).obj (op X))
    {η : Γ(X.curve.invariantDifferentialLine.obj, ⊤)}
    (hη : X.curve.invariantDifferentialLine.obj.nonvanishingLocus η = ⊤) :
    coefficient (baseChange φ F) α hη =
      coefficient (Y := (EllObj.map (Spec.map (CommRingCat.ofHom φ))).obj X) F α hη := by
  refine (coefficient_eq_iff _ _ _).mpr ?_
  rw [baseChange_apply, EllObj.mapDifferentialPowerSections_apply]
  -- `EllObj.map` changes neither the base nor the curve, by definition
  exact (coefficient_smul_tensorPowSection F _ _).symm

/-- For the curve of an equation `W` over an `R`-algebra `A`, the coefficient of `F(W, α)` with
respect to `ω_W^{⊗k}`, as an element of `A`, is the coefficient of `F` relative to `ω_W`. -/
theorem differentialPowerEquiv_symm_apply_eq_coefficient {A : Type u} [CommRing A] [Algebra R A]
    (W : WeierstrassCurve A) [W.IsElliptic] (α : P.obj (op (W.toEllObjOver R))) :
    (W.differentialPowerEquiv R k).symm (F (W.toEllObjOver R) α) =
      (Scheme.ΓSpecIso (.of A)).hom
        (coefficient F α W.nonvanishingLocus_invariantDifferential) := by
  rw [LinearEquiv.symm_apply_eq, WeierstrassCurve.differentialPowerEquiv_apply,
    Iso.hom_inv_id_apply, coefficient_smul_tensorPowSection]

end Coefficient

end weaklyHolomorphicForms

end

end TauCeti.AlgebraicGeometry.ModuliProblem
