/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.EquationDifferential
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Diamond
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.WeaklyHolomorphicForm
public import TauCeti.AlgebraicGeometry.ModularCurve.YMu
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.FormExtension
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
curve `Y_μ(N)`, so the functions of equations are too (`TauCeti.weakArithmeticFormsEquivYMu`).

## Main definitions

* `TauCeti.MuMarkedWeierstrassCurve.level` and `TauCeti.MuMarkedWeierstrassCurve.ofLevel`: a marked
  equation is an equation with a multiplicative level structure on its elliptic curve.
* `TauCeti.AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms.weakArithmeticFormsEquiv`: rules
  on elliptic curves are functions of equations.
* `TauCeti.weakArithmeticFormsEquivYMu`: functions of equations are sections over `Y_μ(N)`.

## Main results

* `TauCeti.MuMarkedWeierstrassCurve.ofLevel_map`: the pullback of level structures along an arrow
  between equations is base change followed by a change of variables.
* `weaklyHolomorphicForms.weakArithmeticFormsEquiv_comap_multiplicativeLevelDiamondHom`:
  the isomorphism commutes with the diamond operators.
* `TauCeti.pullbackDifferentialPower_weakArithmeticFormsEquivYMu`: the section over `Y_μ(N)`
  attached to `f` pulls back to `f(W, α) ω_W^{⊗k}` along the arrow classifying `(W, α)`.
  `TauCeti.weakArithmeticFormsEquivYMu_symm_apply` describes the function attached to a section.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry WeierstrassCurve

universe u

namespace TauCeti

open AlgebraicGeometry AlgebraicGeometry.ModuliProblem AlgebraicGeometry.EllObj

noncomputable section

variable {K : Type u} [CommRing K] {N : ℕ} [NeZero N] {k : ℕ}

namespace MuMarkedWeierstrassCurve

section Level

variable {A : Type u} [CommRing A] [Algebra K A]

variable (K) in
/-- The multiplicative level structure on the elliptic curve of a marked equation given by its
marking. -/
def level (X : MuMarkedWeierstrassCurve A N) :
    (multiplicativeLevel (Spec (.of K)) N).obj (op (X.curve.toEllObjOver K)) :=
  (multiplicativeLevelEquiv (X.curve.toEllObjOver K)).symm
    ⟨X.marking, X.isMonHom, X.isClosedImmersion⟩

-- The body is exposed since the statements of `ofLevel_marking` and `level_ofLevel` typecheck only
-- if the curve of `ofLevel W α` unfolds to `W`.
/-- The marked equation given by an equation `W` and a multiplicative level structure on its
elliptic curve. -/
@[expose, simps curve marking]
def ofLevel (W : WeierstrassCurve A) [W.IsElliptic]
    (α : (multiplicativeLevel (Spec (.of K)) N).obj (op (W.toEllObjOver K))) :
    MuMarkedWeierstrassCurve A N where
  curve := W
  marking := (multiplicativeLevelEquiv _ α).val
  isMonHom := (multiplicativeLevelEquiv _ α).property.1
  isClosedImmersion := (multiplicativeLevelEquiv _ α).property.2

/-- The marking recovered from the level structure of a marked equation. -/
@[simp]
theorem multiplicativeLevelEquiv_level (X : MuMarkedWeierstrassCurve A N) :
    (multiplicativeLevelEquiv (X.curve.toEllObjOver K) (X.level K)).val = X.marking := by
  simp [level]

/-- A marked equation is recovered from its level structure. -/
@[simp]
theorem ofLevel_level (X : MuMarkedWeierstrassCurve A N) : ofLevel X.curve (X.level K) = X := by
  simp [ofLevel, level]

/-- A level structure is recovered from its marked equation. -/
@[simp]
theorem level_ofLevel (W : WeierstrassCurve A) [W.IsElliptic]
    (α : (multiplicativeLevel (Spec (.of K)) N).obj (op (W.toEllObjOver K))) :
    (ofLevel W α).level K = α :=
  (multiplicativeLevelEquiv (W.toEllObjOver K)).symm_apply_apply α

/-- A level structure on the curve of `W` is determined by its marked equation. -/
theorem ofLevel_injective (W : WeierstrassCurve A) [W.IsElliptic] :
    Function.Injective (ofLevel (K := K) (N := N) W) := fun α β h ↦ by
  rw [← level_ofLevel W α, ← level_ofLevel W β]
  exact eq_of_heq (congr_arg_heq (level K) h)

/-- **Pullback of level structures between equations.** The pullback of a level structure `α` on the
curve of `W` along the arrow given by `φ : A →ₐ[K] A'` and a change of variables `C` is the base
change of `(W, α)` along `φ`, followed by `C`. -/
theorem ofLevel_map {A' : Type u} [CommRing A'] [Algebra K A'] {W : WeierstrassCurve A}
    [W.IsElliptic] {V : WeierstrassCurve A'} [V.IsElliptic] {φ : A →ₐ[K] A'}
    {C : VariableChange A'} (hC : C • W.map (φ : A →+* A') = V)
    (α : (multiplicativeLevel (Spec (.of K)) N).obj (op (W.toEllObjOver K))) :
    ofLevel V ((multiplicativeLevel (Spec (.of K)) N).map (equationArrow (φ : A →+* A') C hC
      (Spec.map_algHom_comp_map_algebraMap φ)).op α) = C • (ofLevel W α).map φ := by
  let f := equationArrow (φ : A →+* A') C hC (Spec.map_algHom_comp_map_algebraMap φ)
  have h : f.total ≫ W.toEllipticCurveGeomIso.hom =
      V.toEllipticCurveGeomIso.hom ≫ projModelHom (φ : A →+* A') C hC := by simp [f]
  refine Eq.trans ?_ ((ofLevel W α).pullback_eq_smul_map f.isPullback f.zero_total hC h)
  -- both sides have the curve `V`, so the transport of markings between them is the identity
  exact ext_eqToHom rfl ((Category.comp_id _).trans (multiplicativeLevelEquiv_map _ α))

/-- The diamond operators on level structures and on marked equations agree. -/
@[simp]
theorem ofLevel_multiplicativeLevelDiamondHom_app (W : WeierstrassCurve A) [W.IsElliptic]
    (d : (ZMod N)ˣ) (α : (multiplicativeLevel (Spec (.of K)) N).obj (op (W.toEllObjOver K))) :
    ofLevel W ((multiplicativeLevelDiamondHom d).app _ α) = d • ofLevel W α :=
  -- both sides have the curve `W`, so the transport of markings between them is the identity
  ext_eqToHom rfl ((Category.comp_id _).trans
    (multiplicativeLevelEquiv_multiplicativeLevelDiamondHom_app d _ α))

/-- The level structure of a diamond translate of a marked equation. -/
@[simp]
theorem level_units_smul (d : (ZMod N)ˣ) (X : MuMarkedWeierstrassCurve A N) :
    (d • X).level K = (multiplicativeLevelDiamondHom d).app _ (X.level K) := by
  -- `d • X` and `X` have the same curve, so both sides are level structures on one object
  refine ofLevel_injective X.curve ((ofLevel_level (d • X)).trans ?_)
  rw [ofLevel_multiplicativeLevelDiamondHom_app, ofLevel_level]

end Level

end MuMarkedWeierstrassCurve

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

/-- The value of `F` on an equation, in terms of the function attached to `F`. -/
private theorem apply_eq_toWeakArithmeticForms
    (F : (multiplicativeLevel (Spec (.of K)) N).weaklyHolomorphicForms k) (A : CommAlgCat.{u} K)
    (W : WeierstrassCurve A) [W.IsElliptic]
    (α : (multiplicativeLevel (Spec (.of K)) N).obj (op (W.toEllObjOver K))) :
    F (W.toEllObjOver K) α =
      W.differentialPowerEquiv K k ((toWeakArithmeticForms F).val A (ofLevel W α)) :=
  ((LinearEquiv.apply_symm_apply _ _).trans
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
    refine (congrArg (X.curve.differentialPowerEquiv K k).symm
      (h A X.curve (X.level K))).trans ?_
    rw [LinearEquiv.symm_apply_apply, ofLevel_level]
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

/-- The function attached to a form `F` sends a marked equation `(W, α)` to the coefficient of `F`
at `α` relative to the invariant differential `ω_W`. -/
@[simp]
theorem weakArithmeticFormsEquiv_apply
    (F : (multiplicativeLevel (Spec (.of K)) N).weaklyHolomorphicForms k) (A : CommAlgCat.{u} K)
    (X : MuMarkedWeierstrassCurve A N) :
    (weakArithmeticFormsEquiv K N k F).val A X = (Scheme.ΓSpecIso (.of A)).hom
      (coefficient F (X.level K) X.curve.nonvanishingLocus_invariantDifferential) :=
  differentialPowerEquiv_symm_apply_eq_coefficient F X.curve (X.level K)

/-- The form attached to a function `f` sends the curve of an equation `W` with a level structure
`α` to `f(W, α) ω_W^{⊗k}`. -/
@[simp]
theorem weakArithmeticFormsEquiv_symm_apply (f : weakArithmeticForms K N k) (A : CommAlgCat.{u} K)
    (W : WeierstrassCurve A) [W.IsElliptic]
    (α : (multiplicativeLevel (Spec (.of K)) N).obj (op (W.toEllObjOver K))) :
    (weakArithmeticFormsEquiv K N k).symm f (W.toEllObjOver K) α =
      W.differentialPowerEquiv K k (f.val A (ofLevel W α)) := by
  obtain ⟨F, rfl⟩ := (weakArithmeticFormsEquiv K N k).surjective f
  rw [LinearEquiv.symm_apply_apply]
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

/-- The pullback of the section over `Y_μ(N)` attached to `f`, along the arrow classifying a marked
equation `X = (W, α)`, is `f(W, α) ω_W^{⊗k}`. -/
theorem pullbackDifferentialPower_weakArithmeticFormsEquivYMu (f : weakArithmeticForms K N k)
    (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    ((multiplicativeLevelRepresentableByYMu hN h4).homEquiv.symm
        (X.level K)).pullbackDifferentialPower k (weakArithmeticFormsEquivYMu hN h4 f) =
      X.curve.differentialPowerEquiv K k (f.val A X) := by
  rw [weakArithmeticFormsEquivYMu, LinearEquiv.trans_apply,
    ← weaklyHolomorphicForms.apply_eq_pullbackDifferentialPower,
    weaklyHolomorphicForms.weakArithmeticFormsEquiv_symm_apply,
    MuMarkedWeierstrassCurve.ofLevel_level]

/-- The function attached to a section `s` over `Y_μ(N)` sends a marked equation `X = (W, α)` to the
coefficient, with respect to `ω_W^{⊗k}`, of the pullback of `s` along the arrow classifying `X`. -/
@[simp]
theorem weakArithmeticFormsEquivYMu_symm_apply (s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤))
    (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    ((weakArithmeticFormsEquivYMu hN h4).symm s).val A X =
      (X.curve.differentialPowerEquiv K k).symm
        (((multiplicativeLevelRepresentableByYMu hN h4).homEquiv.symm
          (X.level K)).pullbackDifferentialPower k s) := by
  rw [LinearEquiv.eq_symm_apply, ← pullbackDifferentialPower_weakArithmeticFormsEquivYMu hN h4,
    LinearEquiv.apply_symm_apply]

end FineModuli

end

end TauCeti
