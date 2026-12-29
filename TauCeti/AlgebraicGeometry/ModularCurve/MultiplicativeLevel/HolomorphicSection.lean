/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.AuxiliaryLevel
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.FormComparison
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility

/-!
# Arithmetic modular forms as sections over `Y_μ(N)`

Let `N ≥ 4` be invertible in a field `K`, and let `Y_μ(N)` be the fine moduli scheme over `K` of
elliptic curves with a closed immersion `μ_N ↪ E[N]`. The weak arithmetic modular forms of weight
`k` on `Γ₁(N)` are the sections of `ω^{⊗k}` over `Y_μ(N)` (`TauCeti.weakArithmeticFormsEquivYMu`).
This curve is affine, and a section need not extend to the cusps. This file describes the sections
which correspond to modular forms and to cusp forms.

A marked Weierstrass curve `X = (W, α)` over a `K`-algebra `A` is classified by an `A`-valued point
of `Y_μ(N)`. The pullback of a section `s` along it is `a ω_W^{⊗k}` for one `a ∈ A`, the **value**
of `s` at `X` (`TauCeti.MuMarkedWeierstrassCurve.evalSection`). The values of `s` at the marked Tate
curves `TauCeti.tateMarkedCurve` are its **Tate expansions** at the cusps.

* The sections whose Tate expansions have no negative powers form the `K`-module
  `TauCeti.yMuHolomorphicSections`. It is isomorphic to the module of arithmetic modular forms
  (`TauCeti.arithmeticFormsEquivYMu`).
* The sections whose Tate expansions have only positive powers form the `K`-module
  `TauCeti.yMuCuspidalSections`. It is isomorphic to the module of arithmetic cusp forms
  (`TauCeti.arithmeticCuspFormsEquivYMu`).

Extension of the field `K` preserves both conditions
(`TauCeti.yMuExtendScalars_mem_yMuHolomorphicSections`,
`TauCeti.yMuExtendScalars_mem_yMuCuspidalSections`).

## Small levels

For `N ≤ 3` marked curves can have automorphisms, and the moduli problem has no fine moduli scheme
over which modular forms could be sections. Let `M` be prime to `N` with `N M ≥ 4` invertible in
`K`. A section `s` over `Y_μ(N M)` satisfies the **descent condition** if its value at a marked
curve depends only on the restriction of the marking to `μ_N` (`TauCeti.yMuDescentSections`). For
every `N ≥ 1` the weak arithmetic modular forms of level `N` are the sections over `Y_μ(N M)` with
this property, and arithmetic modular forms and cusp forms are those which satisfy the conditions at
the cusps of `Y_μ(N M)` as well (`TauCeti.weakArithmeticFormsEquivYMuDescent`,
`TauCeti.arithmeticFormsEquivYMuDescent`, `TauCeti.arithmeticCuspFormsEquivYMuDescent`).

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2.
-/

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry WeierstrassCurve
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ModuliProblem
open TauCeti.GroupScheme TauCeti.LaurentSeries
open scoped LaurentSeries MatrixGroups

universe u

namespace TauCeti

noncomputable section

/-! ### The value of a section at a marked curve -/

section Value

variable {K : Type u} [CommRing K] {N : ℕ} [NeZero N] {k : ℕ}
  (hN : ∀ b : Spec (.of K), (N : (Spec (.of K)).residueField b) ≠ 0) (h4 : 4 ≤ N)
  {A : Type u} [CommRing A] [Algebra K A]

namespace MuMarkedWeierstrassCurve

variable (k) in
/-- **The value of a section of `ω^{⊗k}` over `Y_μ(N)`** at a marked Weierstrass curve `X = (W, α)`
over a `K`-algebra `A`: the element `a` of `A` such that the pullback of the section along the arrow
classifying `X` is `a ω_W^{⊗k}`. -/
def evalSection (X : MuMarkedWeierstrassCurve A N) :
    Γ((EllObj.yMu hN h4).differentialPower k, ⊤) →ₗ[K] A :=
  (X.curve.differentialPowerEquiv K k).symm.toLinearMap ∘ₗ
    ((multiplicativeLevelRepresentableByYMu hN h4).homEquiv.symm
      (X.level K)).pullbackDifferentialPower k

/-- The value `a` of a section `s` at `X = (W, α)` is characterized by the equality of `a ω_W^{⊗k}`
with the pullback of `s` along the arrow classifying `X`. -/
theorem evalSection_eq_iff (X : MuMarkedWeierstrassCurve A N)
    {s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)} {a : A} :
    X.evalSection k hN h4 s = a ↔
      ((multiplicativeLevelRepresentableByYMu hN h4).homEquiv.symm
        (X.level K)).pullbackDifferentialPower k s = X.curve.differentialPowerEquiv K k a :=
  (X.curve.differentialPowerEquiv K k).symm_apply_eq

/-- The function of marked curves attached to a section is given by its values. -/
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

/-- **Extension of scalars does not change the values of a section** at marked curves over
`K'`-algebras. -/
@[simp]
theorem evalSection_yMuExtendScalars {K' : Type u} [CommRing K'] [Algebra K K'] [Algebra K' A]
    [IsScalarTower K K' A] (hN' : ∀ b : Spec (.of K'), (N : (Spec (.of K')).residueField b) ≠ 0)
    (X : MuMarkedWeierstrassCurve A N) (s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)) :
    X.evalSection k hN' h4 (yMuExtendScalars k hN h4 K' hN' s) = X.evalSection k hN h4 s := by
  obtain ⟨f, rfl⟩ := (weakArithmeticFormsEquivYMu hN h4).surjective s
  rw [← weakArithmeticFormsEquivYMu_extendScalars, evalSection_weakArithmeticFormsEquivYMu,
    evalSection_weakArithmeticFormsEquivYMu, weakArithmeticForms.eval_extendScalars]

end MuMarkedWeierstrassCurve

-- `evalSection_weakArithmeticFormsEquivYMu` for a bundled algebra, in terms of the rule.
private theorem evalSection_weakArithmeticFormsEquivYMu_eq_val {A : CommAlgCat.{u} K}
    (X : MuMarkedWeierstrassCurve A N) (f : weakArithmeticForms K N k) :
    X.evalSection k hN h4 (weakArithmeticFormsEquivYMu hN h4 f) = f.val A X :=
  (X.evalSection_weakArithmeticFormsEquivYMu hN h4 f).trans
    (MuMarkedWeierstrassCurve.eval_apply X f)

/-- **Sections are determined by their values** at marked Weierstrass curves. -/
theorem yMu_section_ext {s t : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)}
    (h : ∀ (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N),
      X.evalSection k hN h4 s = X.evalSection k hN h4 t) : s = t := by
  obtain ⟨f, rfl⟩ := (weakArithmeticFormsEquivYMu hN h4).surjective s
  obtain ⟨g, rfl⟩ := (weakArithmeticFormsEquivYMu hN h4).surjective t
  simp only [evalSection_weakArithmeticFormsEquivYMu_eq_val] at h
  exact congrArg _ (Subtype.ext (funext₂ h))

end Value

/-! ### Sections and the conditions at the cusps -/

section Cusps

variable {K : Type u} [Field K] {N : ℕ} [NeZero N] [NeZero (N : K)] {k : ℕ}
  (hN : ∀ b : Spec (.of K), (N : (Spec (.of K)).residueField b) ≠ 0) (h4 : 4 ≤ N)

variable (k) in
/-- **The sections of `ω^{⊗k}` over `Y_μ(N)` which are holomorphic at the cusps**: those whose Tate
expansions have no negative powers (`TauCeti.mem_yMuHolomorphicSections`). -/
def yMuHolomorphicSections : Submodule K Γ((EllObj.yMu hN h4).differentialPower k, ⊤) :=
  ((arithmeticForms K N k).comap (weakArithmeticForms K N k).subtype).comap
    (weakArithmeticFormsEquivYMu hN h4).symm.toLinearMap

variable (k) in
/-- **The sections of `ω^{⊗k}` over `Y_μ(N)` which vanish at the cusps**: those whose Tate
expansions have only positive powers (`TauCeti.mem_yMuCuspidalSections`). -/
def yMuCuspidalSections : Submodule K Γ((EllObj.yMu hN h4).differentialPower k, ⊤) :=
  ((arithmeticCuspForms K N k).comap (weakArithmeticForms K N k).subtype).comap
    (weakArithmeticFormsEquivYMu hN h4).symm.toLinearMap

variable {hN h4} in
/-- A section is holomorphic at the cusps when its function of marked curves is an arithmetic
modular form. -/
theorem mem_yMuHolomorphicSections_iff_isArithmeticForm
    {s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)} :
    s ∈ yMuHolomorphicSections k hN h4 ↔
      IsArithmeticForm k ((weakArithmeticFormsEquivYMu hN h4).symm s).val :=
  mem_arithmeticForms

variable {hN h4} in
/-- A section vanishes at the cusps when its function of marked curves is an arithmetic cusp
form. -/
theorem mem_yMuCuspidalSections_iff_isArithmeticCuspForm
    {s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)} :
    s ∈ yMuCuspidalSections k hN h4 ↔
      IsArithmeticCuspForm k ((weakArithmeticFormsEquivYMu hN h4).symm s).val :=
  mem_arithmeticCuspForms

variable {hN h4} in
/-- **Holomorphy at the cusps by Tate expansions.** A section over `Y_μ(N)` is holomorphic at the
cusps exactly when its values at the Tate curve with parameter `q = X ^ N` over `L⸨X⸩` and all its
markings by units of order `N` modulo `q^ℤ` have no negative powers of `X`, for every field `L` over
`K`. -/
theorem mem_yMuHolomorphicSections {s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)} :
    s ∈ yMuHolomorphicSections k hN h4 ↔ ∀ (L : Type u) [Field L] [Algebra K L]
      {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X} (hξ : IsPrimitiveSection ξ)
      (u : L⸨X⸩ˣ) (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N),
      0 ≤ HahnSeries.orderTop ((tateMarkedCurve hξ N u hu).evalSection k hN h4 s) := by
  simp only [← MuMarkedWeierstrassCurve.eval_weakArithmeticFormsEquivYMu_symm,
    MuMarkedWeierstrassCurve.eval_apply, mem_yMuHolomorphicSections_iff_isArithmeticForm]
  exact ⟨fun h ↦ h.zero_le_orderTop,
    fun h ↦ ⟨mem_weakArithmeticForms.mp (Subtype.property _), h⟩⟩

variable {hN h4} in
/-- **Vanishing at the cusps by Tate expansions.** A section over `Y_μ(N)` vanishes at the cusps
exactly when its values at the Tate curve with parameter `q = X ^ N` over `L⸨X⸩` and all its
markings by units of order `N` modulo `q^ℤ` have only positive powers of `X`, for every field `L`
over `K`. -/
theorem mem_yMuCuspidalSections {s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)} :
    s ∈ yMuCuspidalSections k hN h4 ↔ ∀ (L : Type u) [Field L] [Algebra K L]
      {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X} (hξ : IsPrimitiveSection ξ)
      (u : L⸨X⸩ˣ) (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N),
      0 < HahnSeries.orderTop ((tateMarkedCurve hξ N u hu).evalSection k hN h4 s) := by
  simp only [← MuMarkedWeierstrassCurve.eval_weakArithmeticFormsEquivYMu_symm,
    MuMarkedWeierstrassCurve.eval_apply, mem_yMuCuspidalSections_iff_isArithmeticCuspForm]
  exact ⟨fun h ↦ h.zero_lt_orderTop,
    fun h ↦ ⟨mem_weakArithmeticForms.mp (Subtype.property _), h⟩⟩

/-- Sections which vanish at the cusps are holomorphic at the cusps. -/
theorem yMuCuspidalSections_le_yMuHolomorphicSections :
    yMuCuspidalSections k hN h4 ≤ yMuHolomorphicSections k hN h4 :=
  fun _ h ↦ arithmeticCuspForms_le_arithmeticForms h

variable {hN h4} in
/-- If `K` contains a primitive `N`-th root of unity `ζ`, holomorphy of a section at the cusps may
be tested over `K⸨X⸩`, at the marked Tate curves `TauCeti.cuspTateMarkedCurve` of the cusps. -/
theorem mem_yMuHolomorphicSections_iff_cuspTateMarkedCurve {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)} :
    s ∈ yMuHolomorphicSections k hN h4 ↔ ∀ γ : SL(2, ℤ),
      0 ≤ HahnSeries.orderTop ((cuspTateMarkedCurve hζ γ).evalSection k hN h4 s) := by
  simp only [← MuMarkedWeierstrassCurve.eval_weakArithmeticFormsEquivYMu_symm,
    MuMarkedWeierstrassCurve.eval_apply, mem_yMuHolomorphicSections_iff_isArithmeticForm]
  exact (mem_weakArithmeticForms.mp (Subtype.property _)).isArithmeticForm_iff hζ

variable {hN h4} in
/-- If `K` contains a primitive `N`-th root of unity `ζ`, vanishing of a section at the cusps may be
tested over `K⸨X⸩`, at the marked Tate curves `TauCeti.cuspTateMarkedCurve` of the cusps. -/
theorem mem_yMuCuspidalSections_iff_cuspTateMarkedCurve {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)} :
    s ∈ yMuCuspidalSections k hN h4 ↔ ∀ γ : SL(2, ℤ),
      0 < HahnSeries.orderTop ((cuspTateMarkedCurve hζ γ).evalSection k hN h4 s) := by
  simp only [← MuMarkedWeierstrassCurve.eval_weakArithmeticFormsEquivYMu_symm,
    MuMarkedWeierstrassCurve.eval_apply, mem_yMuCuspidalSections_iff_isArithmeticCuspForm]
  exact (mem_weakArithmeticForms.mp (Subtype.property _)).isArithmeticCuspForm_iff hζ

/-! ### Comparison with arithmetic modular forms -/

-- The equivalence of a submodule `P` of the weak forms with the sections whose rules are in `P`.
private def submoduleEquivYMu
    {P : Submodule K (∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A)}
    (hP : P ≤ weakArithmeticForms K N k) :
    P ≃ₗ[K] (P.comap (weakArithmeticForms K N k).subtype).comap
      (weakArithmeticFormsEquivYMu hN h4).symm.toLinearMap :=
  (Submodule.comapSubtypeEquivOfLe hP).symm ≪≫ₗ
    ((weakArithmeticFormsEquivYMu hN h4).symm.ofSubmodule' _).symm

variable (k) in
/-- **Arithmetic modular forms are the sections over `Y_μ(N)` which are holomorphic at the cusps.**
This is the restriction of `TauCeti.weakArithmeticFormsEquivYMu`. -/
def arithmeticFormsEquivYMu : arithmeticForms K N k ≃ₗ[K] yMuHolomorphicSections k hN h4 :=
  submoduleEquivYMu hN h4 arithmeticForms_le_weakArithmeticForms

/-- The section attached to an arithmetic modular form is the one attached to it as a weak form. -/
@[simp]
theorem coe_arithmeticFormsEquivYMu (f : arithmeticForms K N k) :
    (arithmeticFormsEquivYMu k hN h4 f : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)) =
      weakArithmeticFormsEquivYMu hN h4
        (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f) :=
  (rfl)

/-- The rule attached to a section sends a marked curve to the value of the section there. -/
theorem arithmeticFormsEquivYMu_symm_apply (s : yMuHolomorphicSections k hN h4)
    (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    ((arithmeticFormsEquivYMu k hN h4).symm s).val A X = X.evalSection k hN h4 s := by
  obtain ⟨f, rfl⟩ := (arithmeticFormsEquivYMu k hN h4).surjective s
  rw [LinearEquiv.symm_apply_apply, coe_arithmeticFormsEquivYMu,
    evalSection_weakArithmeticFormsEquivYMu_eq_val, Submodule.coe_inclusion]

variable (k) in
/-- **Arithmetic cusp forms are the sections over `Y_μ(N)` which vanish at the cusps.** This is the
restriction of `TauCeti.weakArithmeticFormsEquivYMu`. -/
def arithmeticCuspFormsEquivYMu : arithmeticCuspForms K N k ≃ₗ[K] yMuCuspidalSections k hN h4 :=
  submoduleEquivYMu hN h4
    (arithmeticCuspForms_le_arithmeticForms.trans arithmeticForms_le_weakArithmeticForms)

/-- The section attached to an arithmetic cusp form is the one attached to it as a weak form. -/
@[simp]
theorem coe_arithmeticCuspFormsEquivYMu (f : arithmeticCuspForms K N k) :
    (arithmeticCuspFormsEquivYMu k hN h4 f : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)) =
      weakArithmeticFormsEquivYMu hN h4 (Submodule.inclusion
        (arithmeticCuspForms_le_arithmeticForms.trans arithmeticForms_le_weakArithmeticForms) f) :=
  (rfl)

/-- The rule attached to a section sends a marked curve to the value of the section there. -/
theorem arithmeticCuspFormsEquivYMu_symm_apply (s : yMuCuspidalSections k hN h4)
    (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    ((arithmeticCuspFormsEquivYMu k hN h4).symm s).val A X = X.evalSection k hN h4 s := by
  obtain ⟨f, rfl⟩ := (arithmeticCuspFormsEquivYMu k hN h4).surjective s
  rw [LinearEquiv.symm_apply_apply, coe_arithmeticCuspFormsEquivYMu,
    evalSection_weakArithmeticFormsEquivYMu_eq_val, Submodule.coe_inclusion]

/-! ### Extension of the field -/

variable (K' : Type u) [Field K'] [Algebra K K'] [NeZero (N : K')]
  (hN' : ∀ b : Spec (.of K'), (N : (Spec (.of K')).residueField b) ≠ 0)

omit [NeZero N] [NeZero (N : K)] [NeZero (N : K')] in
-- A condition on the orders of the Tate expansions passes from a section to its pullback: the Tate
-- expansions of the pullback are Tate expansions of the section.
private theorem forall_orderTop_evalSection_yMuExtendScalars [NeZero N] {P : WithTop ℤ → Prop}
    {s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)}
    (hs : ∀ (L : Type u) [Field L] [Algebra K L]
      {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X} (hξ : IsPrimitiveSection ξ)
      (u : L⸨X⸩ˣ) (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N),
      P (HahnSeries.orderTop ((tateMarkedCurve hξ N u hu).evalSection k hN h4 s)))
    (L : Type u) [Field L] [Algebra K' L]
    {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X} (hξ : IsPrimitiveSection ξ)
    (u : L⸨X⸩ˣ) (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N) :
    P (HahnSeries.orderTop ((tateMarkedCurve hξ N u hu).evalSection k hN' h4
      (yMuExtendScalars k hN h4 K' hN' s))) := by
  let : Algebra K L := .compHom L (algebraMap K K')
  have : IsScalarTower K K' L := .of_algebraMap_eq' rfl
  rw [MuMarkedWeierstrassCurve.evalSection_yMuExtendScalars]
  exact hs L hξ u hu

/-- **Extension of the field preserves holomorphy at the cusps.** -/
theorem yMuExtendScalars_mem_yMuHolomorphicSections
    {s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)} (hs : s ∈ yMuHolomorphicSections k hN h4) :
    yMuExtendScalars k hN h4 K' hN' s ∈ yMuHolomorphicSections k hN' h4 :=
  mem_yMuHolomorphicSections.mpr <| forall_orderTop_evalSection_yMuExtendScalars hN h4 K' hN'
    (P := (0 ≤ ·)) (mem_yMuHolomorphicSections.mp hs)

/-- **Extension of the field preserves vanishing at the cusps.** -/
theorem yMuExtendScalars_mem_yMuCuspidalSections
    {s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)} (hs : s ∈ yMuCuspidalSections k hN h4) :
    yMuExtendScalars k hN h4 K' hN' s ∈ yMuCuspidalSections k hN' h4 :=
  mem_yMuCuspidalSections.mpr <| forall_orderTop_evalSection_yMuExtendScalars hN h4 K' hN'
    (P := (0 < ·)) (mem_yMuCuspidalSections.mp hs)

end Cusps

/-! ### Descent from an auxiliary level -/

section DescentCondition

variable {K : Type u} [CommRing K] {d N : ℕ} [NeZero d] [NeZero N] (k : ℕ)
  (hN : ∀ b : Spec (.of K), (N : (Spec (.of K)).residueField b) ≠ 0) (h4 : 4 ≤ N) (hd : d ∣ N)

/-- **The sections of `ω^{⊗k}` over `Y_μ(N)` which satisfy the descent condition to level `d`**, for
`d ∣ N`: those whose value at a marked curve depends only on the restriction of the marking to
`μ_d`. -/
def yMuDescentSections : Submodule K Γ((EllObj.yMu hN h4).differentialPower k, ⊤) where
  carrier := {s | ∀ (A : CommAlgCat.{u} K) (Y Y' : MuMarkedWeierstrassCurve A N),
    Y.restrict hd = Y'.restrict hd → Y.evalSection k hN h4 s = Y'.evalSection k hN h4 s}
  zero_mem' := fun A Y Y' _ ↦ by simp only [map_zero]
  add_mem' := fun hs ht A Y Y' h ↦ by simp only [map_add, hs A Y Y' h, ht A Y Y' h]
  smul_mem' := fun a s hs A Y Y' h ↦ by simp only [map_smul, hs A Y Y' h]

variable {k hN h4 hd} in
/-- The descent condition on a section: its values at two marked curves agree when the restrictions
of the markings to `μ_d` do. -/
theorem mem_yMuDescentSections {s : Γ((EllObj.yMu hN h4).differentialPower k, ⊤)} :
    s ∈ yMuDescentSections k hN h4 hd ↔
      ∀ (A : CommAlgCat.{u} K) (Y Y' : MuMarkedWeierstrassCurve A N),
        Y.restrict hd = Y'.restrict hd → Y.evalSection k hN h4 s = Y'.evalSection k hN h4 s :=
  Iff.rfl

variable {k} in
/-- The section attached to a weak form satisfies the descent condition exactly when the form
does. -/
theorem weakArithmeticFormsEquivYMu_mem_yMuDescentSections_iff {f : weakArithmeticForms K N k} :
    weakArithmeticFormsEquivYMu hN h4 f ∈ yMuDescentSections k hN h4 hd ↔
      ∀ (A : CommAlgCat.{u} K) (Y Y' : MuMarkedWeierstrassCurve A N),
        Y.restrict hd = Y'.restrict hd → f.val A Y = f.val A Y' := by
  simp only [mem_yMuDescentSections, evalSection_weakArithmeticFormsEquivYMu_eq_val]

end DescentCondition

section Descent

-- Let `r : P → Q` be injective and let `e` identify `Q` with a submodule `S` of `V`. If the image
-- of `r` is cut out by the condition that `e g` is in `D`, then `P` is identified with `S ⊓ D`.
private def equivInfOfMemRangeIff {R P Q V : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [AddCommGroup V] [Module R V] {r : P →ₗ[R] Q}
    (hr : Function.Injective r) {S D : Submodule R V} (e : Q ≃ₗ[R] S)
    (h : ∀ g, g ∈ LinearMap.range r ↔ (e g : V) ∈ D) : P ≃ₗ[R] ↥(S ⊓ D) :=
  LinearEquiv.ofInjective ((S.subtype ∘ₗ e.toLinearMap) ∘ₗ r)
    ((Subtype.val_injective.comp e.injective).comp hr) ≪≫ₗ LinearEquiv.ofEq _ _ (by
      ext v
      constructor
      · rintro ⟨f, rfl⟩
        exact ⟨(e (r f)).property, (h _).mp ⟨f, rfl⟩⟩
      · rintro ⟨hS, hD⟩
        obtain ⟨f, hf⟩ := (h (e.symm ⟨v, hS⟩)).mpr (by simpa using hD)
        exact ⟨f, by simp [hf]⟩)

variable {N M : ℕ} [NeZero N] [NeZero M] (h : N.Coprime M) (h4 : 4 ≤ N * M)

section Ring

variable {K : Type u} [CommRing K] (k : ℕ)
  (hN : ∀ b : Spec (.of K), ((N * M : ℕ) : (Spec (.of K)).residueField b) ≠ 0)

omit [NeZero N] [NeZero M] in
include hN in
private theorem isUnit_natCast_right : IsUnit (M : K) := by
  have : IsUnit ((N * M : ℕ) : K) := (Scheme.isInvertibleOn_Spec_iff (N * M) (.of K)).mp <|
    (Scheme.isInvertibleOn_iff_forall_residueField_ne_zero (N * M) _).mpr hN
  exact isUnit_of_mul_isUnit_right (Nat.cast_mul (α := K) N M ▸ this)

/-- **Weak arithmetic modular forms of any level as sections.** Let `M` be prime to `N`, with
`N M ≥ 4` invertible in `K`. The weak arithmetic modular forms of weight `k` on `Γ₁(N)` are the
sections of `ω^{⊗k}` over `Y_μ(N M)` which satisfy the descent condition to level `N`. This includes
the levels `N ≤ 3`. -/
def weakArithmeticFormsEquivYMuDescent :
    weakArithmeticForms K N k ≃ₗ[K] yMuDescentSections k hN h4 (dvd_mul_right N M) :=
  LinearEquiv.ofInjective _ (weakArithmeticFormsRestrict_injective h (isUnit_natCast_right hN) k)
    ≪≫ₗ (weakArithmeticFormsEquivYMu hN h4).ofSubmodules _ _ (by
      ext s
      obtain ⟨g, rfl⟩ := (weakArithmeticFormsEquivYMu hN h4).surjective s
      rw [weakArithmeticFormsEquivYMu_mem_yMuDescentSections_iff,
        ← mem_range_weakArithmeticFormsRestrict_iff h (isUnit_natCast_right hN)]
      exact (weakArithmeticFormsEquivYMu hN h4).injective.mem_set_image)

/-- The section over `Y_μ(N M)` attached to a weak form of level `N` is the one attached to its
restriction to level `N * M`. -/
@[simp]
theorem coe_weakArithmeticFormsEquivYMuDescent (f : weakArithmeticForms K N k) :
    (weakArithmeticFormsEquivYMuDescent h h4 k hN f :
        Γ((EllObj.yMu hN h4).differentialPower k, ⊤)) =
      weakArithmeticFormsEquivYMu hN h4 (weakArithmeticFormsRestrict K (dvd_mul_right N M) k f) :=
  (rfl)

/-- The form of level `N` attached to a section over `Y_μ(N M)` is characterized by its values at
restrictions of markings by `μ_{N M}`: they are the values of the section. -/
theorem weakArithmeticFormsEquivYMuDescent_symm_apply_restrict
    (s : yMuDescentSections k hN h4 (dvd_mul_right N M))
    (A : CommAlgCat.{u} K) (Y : MuMarkedWeierstrassCurve A (N * M)) :
    ((weakArithmeticFormsEquivYMuDescent h h4 k hN).symm s).val A (Y.restrict (dvd_mul_right N M)) =
      Y.evalSection k hN h4 s := by
  obtain ⟨f, rfl⟩ := (weakArithmeticFormsEquivYMuDescent h h4 k hN).surjective s
  rw [LinearEquiv.symm_apply_apply, coe_weakArithmeticFormsEquivYMuDescent,
    evalSection_weakArithmeticFormsEquivYMu_eq_val, coe_weakArithmeticFormsRestrict]

end Ring

variable {K : Type u} [Field K] [NeZero (N : K)] [NeZero ((N * M : ℕ) : K)] (k : ℕ)
  (hN : ∀ b : Spec (.of K), ((N * M : ℕ) : (Spec (.of K)).residueField b) ≠ 0)

/-- **Arithmetic modular forms of any level as sections.** Let `M` be prime to `N`, with `N M ≥ 4`
invertible in `K`. The arithmetic modular forms of weight `k` on `Γ₁(N)` are the sections of
`ω^{⊗k}` over `Y_μ(N M)` which are holomorphic at the cusps and satisfy the descent condition to
level `N`. This includes the levels `N ≤ 3`. -/
def arithmeticFormsEquivYMuDescent : arithmeticForms K N k ≃ₗ[K]
    ↥(yMuHolomorphicSections k hN h4 ⊓ yMuDescentSections k hN h4 (dvd_mul_right N M)) :=
  equivInfOfMemRangeIff (arithmeticFormsRestrict_injective h k) (arithmeticFormsEquivYMu k hN h4)
    fun g ↦ (mem_range_arithmeticFormsRestrict_iff h).trans <| by
      rw [coe_arithmeticFormsEquivYMu, weakArithmeticFormsEquivYMu_mem_yMuDescentSections_iff,
        Submodule.coe_inclusion]

/-- The section over `Y_μ(N M)` attached to an arithmetic modular form of level `N` is the one
attached to its restriction to level `N * M`. -/
@[simp]
theorem coe_arithmeticFormsEquivYMuDescent (f : arithmeticForms K N k) :
    (arithmeticFormsEquivYMuDescent h h4 k hN f :
        Γ((EllObj.yMu hN h4).differentialPower k, ⊤)) =
      arithmeticFormsEquivYMu k hN h4 (arithmeticFormsRestrict K (dvd_mul_right N M) k f) :=
  (rfl)

/-- The form of level `N` attached to a section over `Y_μ(N M)` is characterized by its values at
restrictions of markings by `μ_{N M}`: they are the values of the section. -/
theorem arithmeticFormsEquivYMuDescent_symm_apply_restrict
    (s : ↥(yMuHolomorphicSections k hN h4 ⊓ yMuDescentSections k hN h4 (dvd_mul_right N M)))
    (A : CommAlgCat.{u} K) (Y : MuMarkedWeierstrassCurve A (N * M)) :
    ((arithmeticFormsEquivYMuDescent h h4 k hN).symm s).val A (Y.restrict (dvd_mul_right N M)) =
      Y.evalSection k hN h4 s := by
  obtain ⟨f, rfl⟩ := (arithmeticFormsEquivYMuDescent h h4 k hN).surjective s
  rw [LinearEquiv.symm_apply_apply, coe_arithmeticFormsEquivYMuDescent, coe_arithmeticFormsEquivYMu,
    evalSection_weakArithmeticFormsEquivYMu_eq_val, Submodule.coe_inclusion,
    coe_arithmeticFormsRestrict]

/-- **Arithmetic cusp forms of any level as sections.** Let `M` be prime to `N`, with `N M ≥ 4`
invertible in `K`. The arithmetic cusp forms of weight `k` on `Γ₁(N)` are the sections of `ω^{⊗k}`
over `Y_μ(N M)` which vanish at the cusps and satisfy the descent condition to level `N`. This
includes the levels `N ≤ 3`. -/
def arithmeticCuspFormsEquivYMuDescent : arithmeticCuspForms K N k ≃ₗ[K]
    ↥(yMuCuspidalSections k hN h4 ⊓ yMuDescentSections k hN h4 (dvd_mul_right N M)) :=
  equivInfOfMemRangeIff (arithmeticCuspFormsRestrict_injective h k)
    (arithmeticCuspFormsEquivYMu k hN h4)
    fun g ↦ (mem_range_arithmeticCuspFormsRestrict_iff h).trans <| by
      rw [coe_arithmeticCuspFormsEquivYMu, weakArithmeticFormsEquivYMu_mem_yMuDescentSections_iff,
        Submodule.coe_inclusion]

/-- The section over `Y_μ(N M)` attached to an arithmetic cusp form of level `N` is the one attached
to its restriction to level `N * M`. -/
@[simp]
theorem coe_arithmeticCuspFormsEquivYMuDescent (f : arithmeticCuspForms K N k) :
    (arithmeticCuspFormsEquivYMuDescent h h4 k hN f :
        Γ((EllObj.yMu hN h4).differentialPower k, ⊤)) =
      arithmeticCuspFormsEquivYMu k hN h4
        (arithmeticCuspFormsRestrict K (dvd_mul_right N M) k f) :=
  (rfl)

/-- The form of level `N` attached to a section over `Y_μ(N M)` is characterized by its values at
restrictions of markings by `μ_{N M}`: they are the values of the section. -/
theorem arithmeticCuspFormsEquivYMuDescent_symm_apply_restrict
    (s : ↥(yMuCuspidalSections k hN h4 ⊓ yMuDescentSections k hN h4 (dvd_mul_right N M)))
    (A : CommAlgCat.{u} K) (Y : MuMarkedWeierstrassCurve A (N * M)) :
    ((arithmeticCuspFormsEquivYMuDescent h h4 k hN).symm s).val A (Y.restrict (dvd_mul_right N M)) =
      Y.evalSection k hN h4 s := by
  obtain ⟨f, rfl⟩ := (arithmeticCuspFormsEquivYMuDescent h h4 k hN).surjective s
  rw [LinearEquiv.symm_apply_apply, coe_arithmeticCuspFormsEquivYMuDescent,
    coe_arithmeticCuspFormsEquivYMu, evalSection_weakArithmeticFormsEquivYMu_eq_val,
    Submodule.coe_inclusion, coe_arithmeticCuspFormsRestrict]

end Descent

end

end TauCeti
