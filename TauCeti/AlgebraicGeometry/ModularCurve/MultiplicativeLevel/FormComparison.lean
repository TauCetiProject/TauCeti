/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.EquationDifferential
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Diamond
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ScalarExtension
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.WeaklyHolomorphicForm
public import TauCeti.AlgebraicGeometry.ModularCurve.YMu
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.FormExtension
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Modular forms on `μ_N`-level structures as functions of Weierstrass equations

Let `K` be a commutative ring, `N ≥ 1` and `k ∈ ℕ`. Following Katz, there are two ways to define a
modular form of weight `k` on `Γ₁(N)` over `K`, without a condition at the cusps.

* A rule which assigns to every elliptic curve `E/S` over a `K`-scheme `S`, with a closed immersion
  of group schemes `α : μ_N ↪ E[N]`, a section of `ω_{E/S}^{⊗k}`, compatibly with base change. These
  are the `ModuliProblem.weaklyHolomorphicForms` of the moduli problem `multiplicativeLevel`.
* A function `f` which assigns to every Weierstrass equation over a `K`-algebra `A`, with such an
  `α`, an element of `A`, which commutes with base change and scales by `u⁻ᵏ` under a change of
  variables `(u, r, s, t)`. These are the `TauCeti.weakArithmeticForms`.

This file proves that they are the same: evaluating a rule `F` on the curve of an equation `W`, and
dividing by the `k`-th power of the invariant differential `ω_W`, is an isomorphism of `K`-modules
(`weaklyHolomorphicForms.weakArithmeticFormsEquiv`). It commutes with the diamond operators.

The content is that a function of equations extends to all elliptic curves. An arrow of `Ell/K`
between the curves of two equations is a homomorphism of algebras together with a change of
variables, and pulls `ω_W` back to `u⁻¹ ω_V`, so the sections `f(W, α) ω_W^{⊗k}` are compatible with
all such arrows. An elliptic curve has a Weierstrass equation locally on its base, and the
sections glue.

If `N ≥ 4` is invertible in `K`, then the rules are the sections of `ω^{⊗k}` over the fine modular
curve `Y_μ(N)`, so the functions of equations are too (`TauCeti.weakArithmeticFormsEquivYMu`). This
identification carries diamond operators to pullback along the automorphisms of `Y_μ(N)`, and
extension of scalars from `K` to `K'` to pullback along the projection of `Y_μ(N)` over `K'` to
`Y_μ(N)` over `K`. So sections over `Y_μ(N)` commute with flat extension of scalars.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms.weakArithmeticFormsEquiv`: rules
  on elliptic curves are functions of equations.
* `TauCeti.weakArithmeticFormsEquivYMu`: functions of equations are sections over `Y_μ(N)`.
* `TauCeti.MuMarkedWeierstrassCurve.evalSection`: the value of a section over `Y_μ(N)` at a marked
  equation.
* `TauCeti.yMuExtendScalars`: extension of scalars for sections over `Y_μ(N)`.
* `TauCeti.yMuBaseChangeEquiv`: `K' ⊗ Γ(Y_μ(N)_K, ω^{⊗k}) ≃ Γ(Y_μ(N)_{K'}, ω^{⊗k})` for `K'` flat.

## Main results

* `weaklyHolomorphicForms.weakArithmeticFormsEquiv_comap_multiplicativeLevelDiamondHom`:
  the isomorphism commutes with the diamond operators.
* `TauCeti.pullbackDifferentialPower_weakArithmeticFormsEquivYMu`: the section over `Y_μ(N)`
  attached to `f` pulls back to `f(W, α) ω_W^{⊗k}` along the arrow classifying `(W, α)`.
  `TauCeti.weakArithmeticFormsEquivYMu_symm_apply` describes the function attached to a section by
  the values of the section, and `TauCeti.yMu_section_ext` says that these determine the section.
* `weaklyHolomorphicForms.weakArithmeticFormsEquiv_multiplicativeLevelBaseChange` and
  `TauCeti.weakArithmeticFormsEquivYMu_extendScalars`: both isomorphisms commute with extension of
  scalars.
* `TauCeti.weakArithmeticFormsEquivYMu_weakArithmeticDiamond`: the diamond operators on sections.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry WeierstrassCurve
open scoped TensorProduct

universe u

namespace TauCeti

open AlgebraicGeometry AlgebraicGeometry.ModuliProblem AlgebraicGeometry.EllObj

noncomputable section

variable {K : Type u} [CommRing K] {N : ℕ} [NeZero N] {k : ℕ}

namespace AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms

open MuMarkedWeierstrassCurve

/-- The coefficient of a form `F` at a marked equation `C • X.map φ` is `u⁻ᵏ` times the image of its
coefficient at `X`. -/
private theorem symm_apply_smul_map
    (F : (multiplicativeLevel (Spec (.of K)) N).weaklyHolomorphicForms k)
    {A A' : Type u} [CommRing A] [Algebra K A] [CommRing A'] [Algebra K A']
    (X : MuMarkedWeierstrassCurve A N) (φ : A →ₐ[K] A') (C : VariableChange A')
    {Y : MuMarkedWeierstrassCurve A' N} (hY : C • X.map (φ : A →+* A') = Y) :
    (Y.curve.differentialPowerEquiv K k).symm (F (Y.curve.toEllObjOver K) (Y.level K)) =
      ↑(C.u ^ (-(k : ℤ))) *
        φ ((X.curve.differentialPowerEquiv K k).symm (F (X.curve.toEllObjOver K) (X.level K))) := by
  have hC : C • X.curve.map (φ : A →+* A') = Y.curve := by rw [← hY, smul_curve, map_curve]
  have h := ofLevel_map hC (X.level K)
  rw [ofLevel_level, hY] at h
  rw [LinearEquiv.symm_apply_eq, ← ofLevel_injective Y.curve (h.trans (ofLevel_level Y).symm),
    apply_map, ← pullbackDifferentialPower_equationArrow hC, LinearEquiv.apply_symm_apply]

/-- The function of marked equations attached to a form `F`: its value on `(W, α)` is the
coefficient of `F(W, α)` with respect to `ω_W^{⊗k}`. -/
private def toWeakArithmeticForms :
    (multiplicativeLevel (Spec (.of K)) N).weaklyHolomorphicForms k →ₗ[K]
      weakArithmeticForms K N k where
  toFun F := ⟨fun A X ↦
      (X.curve.differentialPowerEquiv K k).symm (F (X.curve.toEllObjOver K) (X.level K)),
    mem_weakArithmeticForms.mpr {
      hasWeight A := TauCeti.WeierstrassCurve.hasWeight_iff.mpr fun C X ↦ by
        simpa using symm_apply_smul_map F X (.id K A) C (Y := C • X) (by simp)
      apply_map φ X := by
        simpa [VariableChange.one_def] using
          symm_apply_smul_map F X φ 1 (Y := X.map (φ : _ →+* _)) (one_smul _ _) }⟩
  map_add' F G := Subtype.ext <| funext₂ fun A X ↦ map_add _ _ _
  map_smul' a F := Subtype.ext <| funext₂ fun A X ↦
    (X.curve.differentialPowerEquiv K k).symm.map_smul a (F (X.curve.toEllObjOver K) (X.level K))

/-- The value of the function attached to `F` on a marked equation. -/
private theorem toWeakArithmeticForms_apply
    (F : (multiplicativeLevel (Spec (.of K)) N).weaklyHolomorphicForms k) (A : CommAlgCat.{u} K)
    (X : MuMarkedWeierstrassCurve A N) :
    (toWeakArithmeticForms F).val A X =
      (X.curve.differentialPowerEquiv K k).symm (F (X.curve.toEllObjOver K) (X.level K)) :=
  rfl

/-- The value of `F` on an equation, in terms of the function attached to `F`. -/
private theorem apply_eq_toWeakArithmeticForms
    (F : (multiplicativeLevel (Spec (.of K)) N).weaklyHolomorphicForms k) (A : CommAlgCat.{u} K)
    (W : WeierstrassCurve A) [W.IsElliptic]
    (α : (multiplicativeLevel (Spec (.of K)) N).obj (op (W.toEllObjOver K))) :
    F (W.toEllObjOver K) α =
      W.differentialPowerEquiv K k ((toWeakArithmeticForms F).val A (ofLevel W α)) := by
  rw [toWeakArithmeticForms_apply]
  -- the curve of `ofLevel W α` is `W` by unfolding; it occurs in the type of the level structure
  exact ((LinearEquiv.apply_symm_apply _ _).trans
    (congrArg (F (W.toEllObjOver K)) (level_ofLevel W α))).symm

/-- A function of marked equations with the weight and base change laws is attached to a unique
form. -/
private theorem existsUnique_toWeakArithmeticForms_eq (f : weakArithmeticForms K N k) :
    ∃! F : (multiplicativeLevel (Spec (.of K)) N).weaklyHolomorphicForms k,
      toWeakArithmeticForms F = f := by
  have hf := mem_weakArithmeticForms.mp f.property
  refine (existsUnique_congr fun F ↦ ⟨fun h A W hW α ↦ ?_, fun h ↦ ?_⟩).mpr
    (existsUnique_forall_weierstrass_apply_eq
      (fun A W hW α ↦ W.differentialPowerEquiv K k (f.val A (ofLevel W α)))
      fun A A' V W hV hW g α ↦ ?_)
  · rw [apply_eq_toWeakArithmeticForms, h]
  · refine Subtype.ext (funext₂ fun A X ↦ ?_)
    rw [toWeakArithmeticForms_apply, h A X.curve (X.level K), LinearEquiv.symm_apply_apply,
      ofLevel_level]
  · -- an arrow between equations is a homomorphism of algebras and a change of variables
    obtain ⟨φ, hφ⟩ := exists_algHom_SpecMap_eq (R := K) g.base g.base_structureMap
    obtain ⟨C, ⟨hC, hb, rfl⟩, -⟩ :=
      g.existsUnique_eq_equationArrow (φ := (φ : A →+* A')) hφ.symm
    rw [pullbackDifferentialPower_equationArrow, ofLevel_map, (hf.hasWeight A').apply_smul,
      hf.apply_map]

variable (K N k) in
/-- **Rules on elliptic curves are functions of equations.** The forms of weight `k` on the moduli
problem of closed immersions `μ_N ↪ E[N]` over `K`, which are rules valued in `ω_{E/S}^{⊗k}` on all
elliptic curves over `K`-schemes, are the weak arithmetic modular forms of weight `k`, which are
functions of marked Weierstrass equations over `K`-algebras. The value of the function attached to
`F` on `(W, α)` is the coefficient of `F(W, α)` with respect to `ω_W^{⊗k}`. -/
def weakArithmeticFormsEquiv :
    (multiplicativeLevel (Spec (.of K)) N).weaklyHolomorphicForms k ≃ₗ[K]
      weakArithmeticForms K N k :=
  .ofBijective toWeakArithmeticForms
    ((Function.bijective_iff_existsUnique _).mpr existsUnique_toWeakArithmeticForms_eq)

/-- The comparison is given by the function attached to a form. -/
private theorem weakArithmeticFormsEquiv_eq_toWeakArithmeticForms
    (F : (multiplicativeLevel (Spec (.of K)) N).weaklyHolomorphicForms k) :
    weakArithmeticFormsEquiv K N k F = toWeakArithmeticForms F :=
  LinearEquiv.ofBijective_apply _ _

/-- The function attached to a form `F` sends a marked equation `(W, α)` to the coefficient of `F`
at `α` relative to the invariant differential `ω_W`. -/
@[simp]
theorem weakArithmeticFormsEquiv_apply
    (F : (multiplicativeLevel (Spec (.of K)) N).weaklyHolomorphicForms k) (A : CommAlgCat.{u} K)
    (X : MuMarkedWeierstrassCurve A N) :
    (weakArithmeticFormsEquiv K N k F).val A X = (Scheme.ΓSpecIso (.of A)).hom
      (coefficient F (X.level K) X.curve.nonvanishingLocus_invariantDifferential) := by
  rw [weakArithmeticFormsEquiv_eq_toWeakArithmeticForms, toWeakArithmeticForms_apply,
    differentialPowerEquiv_symm_apply_eq_coefficient]

/-- The form attached to a function `f` sends the curve of an equation `W` with a level structure
`α` to `f(W, α) ω_W^{⊗k}`. -/
@[simp]
theorem weakArithmeticFormsEquiv_symm_apply (f : weakArithmeticForms K N k) (A : CommAlgCat.{u} K)
    (W : WeierstrassCurve A) [W.IsElliptic]
    (α : (multiplicativeLevel (Spec (.of K)) N).obj (op (W.toEllObjOver K))) :
    (weakArithmeticFormsEquiv K N k).symm f (W.toEllObjOver K) α =
      W.differentialPowerEquiv K k (f.val A (ofLevel W α)) := by
  obtain ⟨F, rfl⟩ := (weakArithmeticFormsEquiv K N k).surjective f
  rw [LinearEquiv.symm_apply_apply, weakArithmeticFormsEquiv_eq_toWeakArithmeticForms]
  exact apply_eq_toWeakArithmeticForms F A W α

/-- The comparison of rules with functions of equations commutes with the diamond operators. -/
theorem weakArithmeticFormsEquiv_comap_multiplicativeLevelDiamondHom (d : (ZMod N)ˣ)
    (F : (multiplicativeLevel (Spec (.of K)) N).weaklyHolomorphicForms k) :
    weakArithmeticFormsEquiv K N k (comap (multiplicativeLevelDiamondHom d) F) =
      weakArithmeticDiamond K N k d (weakArithmeticFormsEquiv K N k F) := by
  refine Subtype.ext (funext₂ fun A X ↦ ?_)
  rw [weakArithmeticDiamond_apply, weakArithmeticFormsEquiv_apply, weakArithmeticFormsEquiv_apply,
    coefficient_comap]
  -- `d • X` and `X` have the same curve, so only the level structures have to be compared
  exact congrArg (fun α ↦ (Scheme.ΓSpecIso (.of A)).hom
    (coefficient F α X.curve.nonvanishingLocus_invariantDifferential)) (level_units_smul d X).symm

/-- The coefficient of a form on an elliptic curve does not change when the structure morphism of
the base is replaced by an equal one. -/
private theorem coefficient_multiplicativeLevelEquiv_symm_of_eq
    (F : (multiplicativeLevel (Spec (.of K)) N).weaklyHolomorphicForms k)
    (Y : EllObj (Spec (.of K))) {s : Y.base ⟶ Spec (.of K)} (hs : s = Y.structureMap)
    (a : {a : (GroupScheme.mu Y.base N).X ⟶ (Y.curve.torsion N).X //
      IsMonHom a ∧ IsClosedImmersion a.left})
    {η : Γ(Y.curve.invariantDifferentialLine.obj, ⊤)}
    (hη : Y.curve.invariantDifferentialLine.obj.nonvanishingLocus η = ⊤) :
    coefficient (Y := ⟨Y.base, s, Y.curve⟩) F
        ((multiplicativeLevelEquiv ⟨Y.base, s, Y.curve⟩).symm a) hη =
      coefficient F ((multiplicativeLevelEquiv Y).symm a) hη := by
  subst hs
  rfl

/-- The comparison of rules with functions of equations commutes with extension of scalars. -/
theorem weakArithmeticFormsEquiv_multiplicativeLevelBaseChange (K' : Type u) [CommRing K']
    [Algebra K K'] (F : (multiplicativeLevel (Spec (.of K)) N).weaklyHolomorphicForms k) :
    weakArithmeticFormsEquiv K' N k (multiplicativeLevelBaseChange (algebraMap K K') F) =
      weakArithmeticForms.extendScalars K' k (weakArithmeticFormsEquiv K N k F) := by
  refine Subtype.ext (funext₂ fun A X ↦ ?_)
  rw [weakArithmeticFormsEquiv_apply, coefficient_multiplicativeLevelBaseChange,
    weakArithmeticForms.coe_extendScalars, weakArithmeticForms.extendScalarsRule_apply,
    weakArithmeticFormsEquiv_apply]
  let : Algebra K A := .compHom A (algebraMap K K')
  -- the structure morphisms of the two objects of `Ell/K` are `Spec` of `K → K' → A`, once as a
  -- composite and once as one homomorphism; the bases and the curves are the same by definition
  refine congrArg (Scheme.ΓSpecIso (.of A)).hom ((coefficient_multiplicativeLevelEquiv_symm_of_eq F
    (X.curve.toEllObjOver K) (s := Spec.map (CommRingCat.ofHom (algebraMap K' A)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K K'))) (Spec.map_comp _ _).symm _ _).trans ?_)
  refine congrArg (coefficient F · X.curve.nonvanishingLocus_invariantDifferential)
    ((Equiv.symm_apply_eq _).mpr (Subtype.ext ?_))
  exact (multiplicativeLevelEquiv_level X).trans (multiplicativeLevelEquiv_level (K := K) X).symm

end AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms

section FineModuli

variable (hN : ∀ b : Spec (.of K), (N : (Spec (.of K)).residueField b) ≠ 0) (h4 : 4 ≤ N)

/-- **Weak arithmetic modular forms are sections over the fine modular curve.** For `N ≥ 4`
invertible in `K`, the functions of `μ_N`-marked Weierstrass equations over `K`-algebras which
commute with base change and scale by `u⁻ᵏ` are the global sections of `ω^{⊗k}` over `Y_μ(N)`. The
section attached to a function is characterized by
`pullbackDifferentialPower_weakArithmeticFormsEquivYMu`. -/
def weakArithmeticFormsEquivYMu :
    weakArithmeticForms K N k ≃ₗ[K] Γ((EllObj.yMu hN h4).differentialPower k, ⊤) :=
  (weaklyHolomorphicForms.weakArithmeticFormsEquiv K N k).symm.trans
    (weaklyHolomorphicForms.universalEquiv k (multiplicativeLevelRepresentableByYMu hN h4))

/-- The section over `Y_μ(N)` attached to the function of a rule `F` is the value of `F` at the
universal elliptic curve with its universal level structure. -/
@[simp]
theorem weakArithmeticFormsEquivYMu_weakArithmeticFormsEquiv
    (F : (multiplicativeLevel (Spec (.of K)) N).weaklyHolomorphicForms k) :
    weakArithmeticFormsEquivYMu hN h4 (weaklyHolomorphicForms.weakArithmeticFormsEquiv K N k F) =
      weaklyHolomorphicForms.universalEquiv k (multiplicativeLevelRepresentableByYMu hN h4) F := by
  rw [weakArithmeticFormsEquivYMu, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- The pullback of the section over `Y_μ(N)` attached to `f`, along the arrow classifying a marked
equation `X = (W, α)`, is `f(W, α) ω_W^{⊗k}`. -/
@[simp]
theorem pullbackDifferentialPower_weakArithmeticFormsEquivYMu (f : weakArithmeticForms K N k)
    (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    ((multiplicativeLevelRepresentableByYMu hN h4).homEquiv.symm
        (X.level K)).pullbackDifferentialPower k (weakArithmeticFormsEquivYMu hN h4 f) =
      X.curve.differentialPowerEquiv K k (f.val A X) := by
  rw [weakArithmeticFormsEquivYMu, LinearEquiv.trans_apply,
    ← weaklyHolomorphicForms.apply_eq_pullbackDifferentialPower,
    weaklyHolomorphicForms.weakArithmeticFormsEquiv_symm_apply,
    MuMarkedWeierstrassCurve.ofLevel_level]

/-! ### The value of a section at a marked curve -/

namespace MuMarkedWeierstrassCurve

variable (k) in
/-- **The value of a section of `ω^{⊗k}` over `Y_μ(N)`** at a marked Weierstrass curve `X = (W, α)`
over a `K`-algebra `A`: the element `a` of `A` such that the pullback of the section along the arrow
classifying `X` is `a ω_W^{⊗k}`. -/
def evalSection {A : Type u} [CommRing A] [Algebra K A] (X : MuMarkedWeierstrassCurve A N) :
    Γ((EllObj.yMu hN h4).differentialPower k, ⊤) →ₗ[K] A :=
  (X.curve.differentialPowerEquiv K k).symm.toLinearMap ∘ₗ
    ((multiplicativeLevelRepresentableByYMu hN h4).homEquiv.symm
      (X.level K)).pullbackDifferentialPower k

/-- The value `a` of a section `s` at `X = (W, α)` is characterized by the equality of `a ω_W^{⊗k}`
with the pullback of `s` along the arrow classifying `X`. -/
theorem evalSection_eq_iff {A : Type u} [CommRing A] [Algebra K A]
    (X : MuMarkedWeierstrassCurve A N) {s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)} {a : A} :
    X.evalSection k hN h4 s = a ↔
      ((multiplicativeLevelRepresentableByYMu hN h4).homEquiv.symm
        (X.level K)).pullbackDifferentialPower k s = X.curve.differentialPowerEquiv K k a :=
  (X.curve.differentialPowerEquiv K k).symm_apply_eq

end MuMarkedWeierstrassCurve

/-- The function attached to a section `s` over `Y_μ(N)` sends a marked equation to the value of `s`
there. -/
@[simp]
theorem weakArithmeticFormsEquivYMu_symm_apply (s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤))
    (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    ((weakArithmeticFormsEquivYMu hN h4).symm s).val A X = X.evalSection k hN h4 s := by
  rw [eq_comm, MuMarkedWeierstrassCurve.evalSection_eq_iff,
    ← pullbackDifferentialPower_weakArithmeticFormsEquivYMu hN h4, LinearEquiv.apply_symm_apply]

namespace MuMarkedWeierstrassCurve

variable {A : Type u} [CommRing A] [Algebra K A]

/-- The function of marked curves attached to a section is given by its values. -/
@[simp]
theorem eval_weakArithmeticFormsEquivYMu_symm (X : MuMarkedWeierstrassCurve A N)
    (s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)) :
    X.eval K k ((weakArithmeticFormsEquivYMu hN h4).symm s) = X.evalSection k hN h4 s :=
  (eval_apply X _).trans (weakArithmeticFormsEquivYMu_symm_apply hN h4 s (.of K A) X)

/-- The value at `X` of the section attached to a weak arithmetic modular form `f` is `f(X)`. -/
@[simp]
theorem evalSection_weakArithmeticFormsEquivYMu (X : MuMarkedWeierstrassCurve A N)
    (f : weakArithmeticForms K N k) :
    X.evalSection k hN h4 (weakArithmeticFormsEquivYMu hN h4 f) = X.eval K k f := by
  rw [← eval_weakArithmeticFormsEquivYMu_symm, LinearEquiv.symm_apply_apply]

/-- The value of a section commutes with base change. -/
@[simp]
theorem evalSection_map {B : Type u} [CommRing B] [Algebra K B] (X : MuMarkedWeierstrassCurve A N)
    (φ : A →ₐ[K] B) (s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)) :
    (X.map (φ : A →+* B)).evalSection k hN h4 s = φ (X.evalSection k hN h4 s) := by
  simp only [← eval_weakArithmeticFormsEquivYMu_symm, eval_map]

/-- The value of a section of `ω^{⊗k}` scales by `u⁻ᵏ` under changes of variables. -/
@[simp]
theorem evalSection_smul (C : VariableChange A) (X : MuMarkedWeierstrassCurve A N)
    (s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)) :
    (C • X).evalSection k hN h4 s = ↑(C.u ^ (-(k : ℤ))) * X.evalSection k hN h4 s := by
  simp only [← eval_weakArithmeticFormsEquivYMu_symm, eval_smul]

end MuMarkedWeierstrassCurve

/-- **Sections are determined by their values** at marked Weierstrass curves. -/
theorem yMu_section_ext {s t : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)}
    (h : ∀ (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N),
      X.evalSection k hN h4 s = X.evalSection k hN h4 t) : s = t := by
  refine (weakArithmeticFormsEquivYMu hN h4).symm.injective (Subtype.ext (funext₂ fun A X ↦ ?_))
  rw [weakArithmeticFormsEquivYMu_symm_apply, weakArithmeticFormsEquivYMu_symm_apply, h]

/-! ### Diamond operators -/

/-- **Diamond operators on sections over `Y_μ(N)`.** The section attached to the diamond translate
of `f` by `d` is the pullback of the section attached to `f` along the arrow `Y_μ(N) ⟶ Y_μ(N)`
induced by `(E, α) ↦ (E, α ∘ [d])`. -/
theorem weakArithmeticFormsEquivYMu_weakArithmeticDiamond (d : (ZMod N)ˣ)
    (f : weakArithmeticForms K N k) :
    weakArithmeticFormsEquivYMu hN h4 (weakArithmeticDiamond K N k d f) =
      ((multiplicativeLevelRepresentableByYMu hN h4).homOfNatTrans
        (multiplicativeLevelRepresentableByYMu hN h4)
        (multiplicativeLevelDiamondHom d)).pullbackDifferentialPower k
          (weakArithmeticFormsEquivYMu hN h4 f) := by
  obtain ⟨F, rfl⟩ := (weaklyHolomorphicForms.weakArithmeticFormsEquiv K N k).surjective f
  rw [← weaklyHolomorphicForms.weakArithmeticFormsEquiv_comap_multiplicativeLevelDiamondHom,
    weakArithmeticFormsEquivYMu_weakArithmeticFormsEquiv,
    weakArithmeticFormsEquivYMu_weakArithmeticFormsEquiv,
    weaklyHolomorphicForms.universalEquiv_comap]

/-! ### Extension of scalars -/

variable (K' : Type u) [CommRing K'] [Algebra K K']
  (hN' : ∀ b : Spec (.of K'), (N : (Spec (.of K')).residueField b) ≠ 0)

variable (k) in
/-- **Extension of scalars for sections over `Y_μ(N)`**: the pullback of sections of `ω^{⊗k}` along
the projection from the curve `Y_μ(N)` over `K'` to the one over `K`, which presents the first as
the base change of the second (`TauCeti.AlgebraicGeometry.EllObj.yMuIsoPullback`). -/
def yMuExtendScalars : Γ((EllObj.yMu hN h4).differentialPower k, ⊤) →ₛₗ[algebraMap K K']
    Γ((EllObj.yMu hN' h4).differentialPower k, ⊤) :=
  (EllObj.mapDifferentialPowerSections (algebraMap K K') (EllObj.yMu hN' h4) k).comp
    (((EllObj.map _).map (EllObj.yMuIsoPullback _ hN h4).hom ≫
      (EllObj.yMu hN h4).pullbackHom _).pullbackDifferentialPower k)

/-- The defining formula of extension of scalars for sections over `Y_μ(N)`. -/
theorem yMuExtendScalars_apply (s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)) :
    yMuExtendScalars k hN h4 K' hN' s =
      EllObj.mapDifferentialPowerSections (algebraMap K K') (EllObj.yMu hN' h4) k
        (((EllObj.map _).map (EllObj.yMuIsoPullback _ hN h4).hom ≫
          (EllObj.yMu hN h4).pullbackHom _).pullbackDifferentialPower k s) :=
  (rfl)

/-- **The identification of functions of equations with sections over `Y_μ(N)` commutes with
extension of scalars.** -/
@[simp]
theorem weakArithmeticFormsEquivYMu_extendScalars (f : weakArithmeticForms K N k) :
    weakArithmeticFormsEquivYMu hN' h4 (weakArithmeticForms.extendScalars K' k f) =
      yMuExtendScalars k hN h4 K' hN' (weakArithmeticFormsEquivYMu hN h4 f) := by
  obtain ⟨F, rfl⟩ := (weaklyHolomorphicForms.weakArithmeticFormsEquiv K N k).surjective f
  rw [← weaklyHolomorphicForms.weakArithmeticFormsEquiv_multiplicativeLevelBaseChange,
    weakArithmeticFormsEquivYMu_weakArithmeticFormsEquiv,
    weakArithmeticFormsEquivYMu_weakArithmeticFormsEquiv,
    weaklyHolomorphicForms.universalEquiv_multiplicativeLevelBaseChange, yMuExtendScalars_apply]
  -- both arrows from the curve over `K'` to the one over `K` classify the universal embedding
  refine congrArg (fun f ↦ EllObj.mapDifferentialPowerSections (algebraMap K K') _ k
    (EllObj.Hom.pullbackDifferentialPower f k _)) ?_
  rw [Equiv.symm_apply_eq, homEquiv_yMuIsoPullback_hom_comp]
  exact (Equiv.symm_apply_eq _).mpr
    (multiplicativeLevelEquiv_multiplicativeLevelRestrictIso_inv_app _ _ _).symm

variable {K'} in
/-- **Extension of scalars does not change the values of a section** at marked curves over
`K'`-algebras. -/
@[simp]
theorem MuMarkedWeierstrassCurve.evalSection_yMuExtendScalars {A : Type u} [CommRing A]
    [Algebra K A] [Algebra K' A] [IsScalarTower K K' A] (X : MuMarkedWeierstrassCurve A N)
    (s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)) :
    X.evalSection k hN' h4 (yMuExtendScalars k hN h4 K' hN' s) = X.evalSection k hN h4 s := by
  obtain ⟨f, rfl⟩ := (weakArithmeticFormsEquivYMu hN h4).surjective s
  rw [← weakArithmeticFormsEquivYMu_extendScalars, evalSection_weakArithmeticFormsEquivYMu,
    evalSection_weakArithmeticFormsEquivYMu, weakArithmeticForms.eval_extendScalars]

/-- Extension of scalars along the identity of `K` is the identity. -/
@[simp]
theorem yMuExtendScalars_self (s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)) :
    yMuExtendScalars k hN h4 K hN s = s :=
  yMu_section_ext hN h4 fun _ X ↦ X.evalSection_yMuExtendScalars hN h4 hN s

/-- Extension of scalars is transitive in towers `K → K' → K''`. -/
@[simp]
theorem yMuExtendScalars_yMuExtendScalars (K'' : Type u) [CommRing K''] [Algebra K K'']
    [Algebra K' K''] [IsScalarTower K K' K'']
    (hN'' : ∀ b : Spec (.of K''), (N : (Spec (.of K'')).residueField b) ≠ 0)
    (s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)) :
    yMuExtendScalars k hN' h4 K'' hN'' (yMuExtendScalars k hN h4 K' hN' s) =
      yMuExtendScalars k hN h4 K'' hN'' s := by
  obtain ⟨f, rfl⟩ := (weakArithmeticFormsEquivYMu hN h4).surjective s
  simp only [← weakArithmeticFormsEquivYMu_extendScalars,
    weakArithmeticForms.extendScalars_extendScalars]

variable (k) in
/-- **Sections over `Y_μ(N)` commute with flat extension of scalars**, for example with extension of
fields: `K' ⊗ Γ(Y_μ(N)_K, ω^{⊗k}) ≃ Γ(Y_μ(N)_{K'}, ω^{⊗k})`, by `a ⊗ s ↦ a • s'` with `s'` the
pullback of `s` (`yMuBaseChangeEquiv_tmul`). -/
def yMuBaseChangeEquiv [Module.Flat K K'] :
    K' ⊗[K] Γ((EllObj.yMu hN h4).differentialPower k, ⊤) ≃ₗ[K']
      Γ((EllObj.yMu hN' h4).differentialPower k, ⊤) :=
  (weakArithmeticFormsEquivYMu hN h4).symm.baseChange K K' _ _ ≪≫ₗ
    weakArithmeticForms.baseChangeEquiv K' ((Scheme.isInvertibleOn_Spec_iff N (.of K)).mp <|
      (Scheme.isInvertibleOn_iff_forall_residueField_ne_zero N _).mpr hN) k ≪≫ₗ
        weakArithmeticFormsEquivYMu hN' h4

/-- The base change isomorphism sends `a ⊗ s` to `a` times the pullback of `s`. -/
@[simp]
theorem yMuBaseChangeEquiv_tmul [Module.Flat K K'] (a : K')
    (s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)) :
    yMuBaseChangeEquiv k hN h4 K' hN' (a ⊗ₜ s) = a • yMuExtendScalars k hN h4 K' hN' s := by
  rw [yMuBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, weakArithmeticForms.baseChangeEquiv_tmul, map_smul,
    weakArithmeticFormsEquivYMu_extendScalars hN, LinearEquiv.apply_symm_apply]

/-- The inverse of the base change isomorphism sends the pullback of `s` to `1 ⊗ s`. -/
@[simp]
theorem yMuBaseChangeEquiv_symm_yMuExtendScalars [Module.Flat K K']
    (s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)) :
    (yMuBaseChangeEquiv k hN h4 K' hN').symm (yMuExtendScalars k hN h4 K' hN' s) = 1 ⊗ₜ s := by
  rw [LinearEquiv.symm_apply_eq, yMuBaseChangeEquiv_tmul, one_smul]

end FineModuli

end

end TauCeti
