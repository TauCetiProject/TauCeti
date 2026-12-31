/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import TauCeti.AlgebraicGeometry.WeilDivisor.Order
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule

/-!
# The sheaf `𝒪_X(D)` of a Weil divisor

For a Weil divisor `D` on an integral locally Noetherian scheme `X` which is regular in
codimension one, this file builds the sheaf of `𝒪_X`-modules

`Γ(U, 𝒪_X(D)) = {f ∈ K(X) | f = 0 or ord_x f ≥ -D(x) for every codimension-one x ∈ U}`

for nonempty `U`, as an `𝒪_X`-submodule of the sheaf `𝒦_X` of rational functions of
`TauCeti/AlgebraicGeometry/Modules/RationalFunctions.lean`; over the empty open subset the sections
are zero. Regularity in codimension one enters
as the hypothesis that the local ring at every codimension-one point is a discrete valuation
ring. Under this hypothesis, the nonarchimedean order inequality makes the displayed set a
submodule.

## Main declarations

* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.sections D U`, the displayed `Γ(X, U)`-submodule of
  `Γ(𝒦_X, U)`, with `mem_sections_iff` its description over a nonempty open subset and
  `rationalFunctionsEquiv_symm_mem_sections` its membership criterion for a rational function;
  `nonneg_iff_one_mem_sections` detects effectivity using the rational section `1`, while
  `sections_congr` and `sections_add_zsmul_ofPoint_eq` describe its dependence on the divisor's
  coefficients inside `U`;
* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.submodule D`, the same data as a submodule of the
  *sheaf* `𝒦_X` — the membership condition is local — and
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.sheaf D`, the resulting sheaf `𝒪_X(D)` of
  `𝒪_X`-modules, together with its monomorphism `sheafι D : 𝒪_X(D) ⟶ 𝒦_X`, which is described on
  sections by `sheafι_app_injective`, `sheafι_app_mem` and `range_sheafι_app`, and the construction
  `sectionMk` of a section from a rational function satisfying the order bound, and
  `sheafLift`, the factorization through `𝒪_X(D)` of a morphism to `𝒦_X` satisfying that bound;
* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.sheafHomOfLE`, the inclusion
  `𝒪_X(D) ⟶ 𝒪_X(E)` for `D ≤ E`, with `sheafHomOfLE_app_bijective_of_coeff_eq` showing that it is
  bijective on sections wherever the divisors' coefficients agree, and
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.unitToSheaf`, the factorization of `𝒪_X ⟶ 𝒦_X`
  through `𝒪_X(D)` for an effective `D`;
* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.sheafOverMulIsoOfCoeffEq`, multiplication by a
  local equation as an isomorphism between restricted divisor sheaves;
* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.sheafHomOfMul`, multiplication by a global section
  `f` of `𝒪_X(E - D)` as a morphism `𝒪_X(D) ⟶ 𝒪_X(E)`;
* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.sheafMulIso`, multiplication by a nonzero rational
  function as an isomorphism `𝒪_X(D) ≅ 𝒪_X(D - div g)` on a Noetherian `X`, and
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.nonempty_iso_sheaf_of_linearlyEquivalent`: on such
  an `X`, linearly equivalent divisors have isomorphic sheaves.

When every point of `X` has coheight at most one, the sheaf of a locally principal divisor is
invertible; see `SchemeWeilDivisor.IsLocallyPrincipal.isInvertible_sheaf` in
`TauCeti/AlgebraicGeometry/WeilDivisor/Scheme/LocalTriviality.lean`.

No formalization is vendored. The construction reuses Mathlib's `AlgebraicGeometry.Scheme.ord`
with its order-of-vanishing lemmas, `SheafOfModules.Submodule`, and the sheaf `𝒦_X` and its
multiplication endomorphisms from `TauCeti/AlgebraicGeometry/Modules/RationalFunctions.lean`.
-/

public section

open CategoryTheory Order TopologicalSpace AlgebraicGeometry Opposite

namespace TauCeti

namespace AlgebraicGeometry

universe u

namespace SchemeWeilDivisor

variable {X : Scheme.{u}} [IsIntegral X]
  [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]

noncomputable section

section LocallyNoetherian

variable [IsLocallyNoetherian X]

open Scheme in
/-- The sections of `𝒪_X(D)` over an open subset `U`: the rational functions vanishing, or with
order at least `-D(x)`, at every codimension-one point `x` of `U`.

Closure under addition uses the nonarchimedean order inequality available when the codimension-one
local rings are discrete valuation rings; closure under multiplication by a regular function is
`Scheme.ord_le_smul`. -/
def sections (D : SchemeWeilDivisor X) (U : X.Opens) :
    Submodule Γ(X, U) Γ(rationalFunctions X, U) where
  carrier := {s | ∀ (x : CodimensionOnePoint X) (hx : (x : X) ∈ U),
    haveI : Nonempty U := ⟨⟨x, hx⟩⟩
    rationalFunctionsEquiv U s = 0 ∨
      -WeilDivisor.coeff D x ≤ X.ord (rationalFunctionsEquiv U s) x}
  zero_mem' := by
    intro x hx
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    exact Or.inl (map_zero _)
  add_mem' := by
    intro s t hs ht x hx
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    have hst : rationalFunctionsEquiv U (s + t) =
        rationalFunctionsEquiv U s + rationalFunctionsEquiv U t := map_add _ _ _
    rw [hst]
    rcases hs x hx with h₁ | h₁
    · rw [h₁, zero_add]
      exact ht x hx
    · rcases ht x hx with h₂ | h₂
      · rw [h₂, add_zero]
        exact Or.inr h₁
      · by_cases h : rationalFunctionsEquiv U s + rationalFunctionsEquiv U t = 0
        · exact Or.inl h
        · exact Or.inr <| le_trans (le_min h₁ h₂) (Scheme.ord_add h)
  smul_mem' := by
    intro r s hs x hx
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    have hrs : rationalFunctionsEquiv U (r • s) = r • rationalFunctionsEquiv U s :=
      map_smul _ _ _
    rw [hrs]
    rcases eq_or_ne r 0 with rfl | hr
    · exact Or.inl (by simp)
    · rcases hs x hx with h₁ | h₁
      · exact Or.inl (by rw [h₁, smul_zero])
      · exact Or.inr <| h₁.trans (Scheme.ord_le_smul hx hr _)

/-- Membership in `SchemeWeilDivisor.sections`, unfolded: the condition is imposed one
codimension-one point at a time, so it makes sense over an open subset not known to be
nonempty. -/
@[simp]
lemma mem_sections {D : SchemeWeilDivisor X} {U : X.Opens}
    {s : Γ(Scheme.rationalFunctions X, U)} :
    s ∈ sections D U ↔ ∀ (x : CodimensionOnePoint X) (hx : (x : X) ∈ U),
      haveI : Nonempty U := ⟨⟨x, hx⟩⟩
      Scheme.rationalFunctionsEquiv U s = 0 ∨
        -WeilDivisor.coeff D x ≤ X.ord (Scheme.rationalFunctionsEquiv U s) x :=
  (Iff.rfl)

/-- A Weil divisor is effective exactly when the rational section `1` belongs to its divisor
sheaf over the whole scheme. -/
theorem nonneg_iff_one_mem_sections (D : SchemeWeilDivisor X) :
    0 ≤ D ↔
      Scheme.Modules.Hom.app (Scheme.toRationalFunctions X) ⊤
        (1 : Γ(X, (⊤ : X.Opens))) ∈ sections D ⊤ := by
  rw [mem_sections]
  simp only [Scheme.rationalFunctionsEquiv_toRationalFunctions_app, map_one, one_ne_zero,
    false_or, AlgebraicGeometry.Scheme.ord_one, Pi.zero_apply]
  rw [WeilDivisor.nonneg_iff]
  constructor
  · intro h x _
    have hx := h x
    omega
  · intro h x
    have hx := h x trivial
    omega

/-- The sections of `𝒪_X(D)` over `U` depend only on the coefficients of `D` at the
codimension-one points of `U`. -/
lemma sections_congr {D E : SchemeWeilDivisor X} {U : X.Opens}
    (h : ∀ y : CodimensionOnePoint X, (y : X) ∈ U →
      WeilDivisor.coeff D y = WeilDivisor.coeff E y) :
    sections D U = sections E U := by
  ext s
  simp only [mem_sections]
  exact forall_congr' fun y ↦ forall_congr' fun hy ↦ by rw [h y hy]

/-- Altering a divisor at a codimension-one point `x₀` leaves the sections of its sheaf unchanged
over every open subset missing `x₀`: the two divisor sheaves agree away from the closure of
`x₀`. -/
lemma sections_add_zsmul_ofPoint_eq (D : SchemeWeilDivisor X) (x₀ : CodimensionOnePoint X)
    (n : ℤ) {U : X.Opens} (hU : (x₀ : X) ∉ U) :
    sections (D + n • WeilDivisor.ofPoint x₀) U = sections D U :=
  sections_congr fun y hy ↦ by
    have hne : y ≠ x₀ := fun hyx ↦ hU (hyx ▸ hy)
    simp [hne]

open Scheme in
/-- Over a nonempty open subset, a section of `𝒦_X` lies in `𝒪_X(D)` exactly when it vanishes or
has order at least `-D` at every codimension-one point of that subset.

This is deliberately not tagged `@[simp]`: the general `mem_sections` above already rewrites
`s ∈ sections D U`, for an arbitrary open subset, so tagging this specialization as well is a
`simpNF` failure. Use it through `rw` or `simp [mem_sections_iff]`. -/
lemma mem_sections_iff {D : SchemeWeilDivisor X} {U : X.Opens} [Nonempty U]
    {s : Γ(rationalFunctions X, U)} :
    s ∈ sections D U ↔ rationalFunctionsEquiv U s = 0 ∨
      ∀ x : CodimensionOnePoint X, (x : X) ∈ U →
        -WeilDivisor.coeff D x ≤ X.ord (rationalFunctionsEquiv U s) x := by
  rw [mem_sections]
  constructor
  · intro h
    by_cases h0 : rationalFunctionsEquiv U s = 0
    · exact Or.inl h0
    · exact Or.inr fun x hx ↦ (h x hx).resolve_left h0
  · rintro (h0 | h) x hx
    · exact Or.inl h0
    · exact Or.inr (h x hx)

/-- A rational function whose order is at least `-D` at every codimension-one point of a nonempty
open subset `U` is a section of `𝒪_X(D)` over `U`. -/
lemma rationalFunctionsEquiv_symm_mem_sections {D : SchemeWeilDivisor X} {U : X.Opens}
    [Nonempty U] {c : X.functionField}
    (h : ∀ x : CodimensionOnePoint X, (x : X) ∈ U → -WeilDivisor.coeff D x ≤ X.ord c x) :
    (Scheme.rationalFunctionsEquiv U).symm c ∈ sections D U := by
  rw [mem_sections_iff]
  exact Or.inr fun x hx ↦ by rw [LinearEquiv.apply_symm_apply]; exact h x hx

/-- Over an empty open subset, `𝒪_X(D)` has all of the (zero) sections of `𝒦_X`. -/
lemma sections_eq_top_of_eq_bot (D : SchemeWeilDivisor X) {U : X.Opens} (hU : U = ⊥) :
    sections D U = ⊤ :=
  eq_top_iff.mpr fun s _ ↦ mem_sections.mpr fun x hx ↦ absurd (hU ▸ hx) (by simp)

/-- Restricting to a smaller open subset preserves the bound imposed by `D`. -/
lemma sections_map {D : SchemeWeilDivisor X} {U V : X.Opens} (i : V ⟶ U)
    {s : Γ(Scheme.rationalFunctions X, U)} (hs : s ∈ sections D U) :
    (Scheme.rationalFunctions X).presheaf.map i.op s ∈ sections D V := by
  refine mem_sections.mpr fun x hx ↦ ?_
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have : Nonempty U := ⟨⟨x, i.le hx⟩⟩
  rw [Scheme.rationalFunctionsEquiv_map]
  exact mem_sections.mp hs x (i.le hx)

/-- The `𝒪_X`-submodule `𝒪_X(D)` of the sheaf `𝒦_X` of rational functions: over `U` it consists
of the rational functions whose divisor is at least `-D` at every codimension-one point of `U`.

The membership condition is local, so this really is a submodule of the *sheaf* `𝒦_X`. -/
def submodule (D : SchemeWeilDivisor X) : (Scheme.rationalFunctions X).Submodule where
  obj U := sections D U.unop
  map i := fun {_} hs ↦ sections_map i.unop hs
  isSheaf {U} s hs := by
    refine mem_sections.mpr fun x hx ↦ ?_
    obtain ⟨V, i, hi, hxV⟩ := hs (x : X) hx
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    have : Nonempty U.unop := ⟨⟨x, hx⟩⟩
    have hi' : (Scheme.rationalFunctions X).presheaf.map i.op s ∈ sections D V := hi
    have h := mem_sections.mp hi' x hxV
    have key := Scheme.rationalFunctionsEquiv_map i s
    rw [← key]
    exact h

/-- The component of the submodule `𝒪_X(D) ⊆ 𝒦_X` at an object of the opposite category. -/
@[simp]
lemma submodule_obj_unop (D : SchemeWeilDivisor X) (U : (Opens X)ᵒᵖ) :
    (submodule D).toSubmodule.obj U = sections D U.unop := by
  induction U using Opposite.rec
  rfl

/-- The sheaf `𝒪_X(D)` of `𝒪_X`-modules attached to a Weil divisor `D`. -/
def sheaf (D : SchemeWeilDivisor X) : X.Modules :=
  (submodule D).toSheafOfModules

/-- The sections of `𝒪_X(D)` over `U` are the subtype cut out by `sections D U`. -/
@[simp]
lemma sheaf_val_obj (D : SchemeWeilDivisor X) (U : X.Opens) :
    (sheaf D).val.obj (op U) = ModuleCat.of Γ(X, U) (sections D U) :=
  (rfl)

/-- The inclusion `𝒪_X(D) ⟶ 𝒦_X`. -/
def sheafι (D : SchemeWeilDivisor X) : sheaf D ⟶ Scheme.rationalFunctions X :=
  (submodule D).ι

/-- A rational function on `U` satisfying the order bound imposed by `D`, viewed as a section of
`𝒪_X(D)` over `U`.

Together with `sheafι_app_mem` and `sheafι_app_injective` this describes the sections of `𝒪_X(D)`
completely: they are exactly the rational functions satisfying the bound. -/
def sectionMk {D : SchemeWeilDivisor X} {U : X.Opens} (s : Γ(Scheme.rationalFunctions X, U))
    (hs : s ∈ sections D U) : Γ(sheaf D, U) :=
  ⟨s, hs⟩

/-- The inclusion `𝒪_X(D) ⟶ 𝒦_X` is injective on sections over every open subset. -/
lemma sheafι_app_injective (D : SchemeWeilDivisor X) (U : X.Opens) :
    Function.Injective (Scheme.Modules.Hom.app (sheafι D) U) :=
  PresheafOfModules.injective_of_mono (submodule D).toSubmodule.ι (op U)

/-- The section of `𝒪_X(D)` built from a rational function includes back into `𝒦_X` as that
rational function. -/
@[simp]
lemma sheafι_app_sectionMk {D : SchemeWeilDivisor X} {U : X.Opens}
    (s : Γ(Scheme.rationalFunctions X, U)) (hs : s ∈ sections D U) :
    Scheme.Modules.Hom.app (sheafι D) U (sectionMk s hs) = s :=
  (rfl)

/-- A section of `𝒪_X(D)` over `U`, viewed as a rational function, satisfies the order bound
imposed by `D`. -/
lemma sheafι_app_mem (D : SchemeWeilDivisor X) (U : X.Opens) (t : Γ(sheaf D, U)) :
    Scheme.Modules.Hom.app (sheafι D) U t ∈ sections D U :=
  (submodule D).toSubmodule.ι_app_mem (op U) t

/-- **The sections of `𝒪_X(D)` over `U` are exactly `sections D U`.** Together with
`SchemeWeilDivisor.sheafι_app_injective` this identifies the sections of `𝒪_X(D)` with the
submodule of `Γ(𝒦_X, U)` which defines it. -/
@[simp]
lemma range_sheafι_app (D : SchemeWeilDivisor X) (U : X.Opens) :
    Set.range (Scheme.Modules.Hom.app (sheafι D) U) = sections D U :=
  (submodule D).toSubmodule.range_ι_app (op U)

/-- The canonical inclusion `𝒪_X(D) ⟶ 𝒦_X` is a monomorphism. -/
instance (D : SchemeWeilDivisor X) : Mono (sheafι D) :=
  SheafOfModules.Submodule.instMonoι (submodule D)

/-- A morphism to `𝒦_X` whose sections all satisfy the order bound imposed by `D` factors through
`𝒪_X(D)`. -/
def sheafLift {M : X.Modules} (D : SchemeWeilDivisor X) (φ : M ⟶ Scheme.rationalFunctions X)
    (hφ : ∀ (U : X.Opens) (s : Γ(M, U)), Scheme.Modules.Hom.app φ U s ∈ sections D U) :
    M ⟶ sheaf D :=
  (submodule D).lift φ fun U s ↦ hφ U.unop s

/-- A factorization through `𝒪_X(D)` is an isomorphism if its map into rational functions is
injective on sections and has image exactly the sections of `𝒪_X(D)`. -/
theorem isIso_sheafLift {M : X.Modules} (D : SchemeWeilDivisor X)
    (φ : M ⟶ Scheme.rationalFunctions X)
    (hφ : ∀ (U : X.Opens) (s : Γ(M, U)), Scheme.Modules.Hom.app φ U s ∈ sections D U)
    (hinj : ∀ U : X.Opens, Function.Injective (Scheme.Modules.Hom.app φ U))
    (hsurj : ∀ (U : X.Opens) (s : Γ(Scheme.rationalFunctions X, U)),
      s ∈ sections D U → ∃ t, Scheme.Modules.Hom.app φ U t = s) :
    IsIso (sheafLift D φ hφ) := by
  exact SheafOfModules.Submodule.isIso_lift _ _ _
    (fun U ↦ hinj U.unop) (fun U s hs ↦ hsurj U.unop s ((submodule_obj_unop D U) ▸ hs))

/-- `sheafLift` factors `φ` through `𝒪_X(D)`: composing it with the canonical inclusion
`sheafι D : 𝒪_X(D) ⟶ 𝒦_X` recovers the original morphism `φ`. -/
@[reassoc (attr := simp)]
lemma sheafLift_ι {M : X.Modules} (D : SchemeWeilDivisor X) (φ : M ⟶ Scheme.rationalFunctions X)
    (hφ : ∀ (U : X.Opens) (s : Γ(M, U)), Scheme.Modules.Hom.app φ U s ∈ sections D U) :
    sheafLift D φ hφ ≫ sheafι D = φ :=
  SheafOfModules.Submodule.lift_ι _ _ _

/-- On sections, `sheafLift` followed by the inclusion into `𝒦_X` is the original morphism. -/
@[simp]
lemma sheafι_app_sheafLift {M : X.Modules} (D : SchemeWeilDivisor X)
    (φ : M ⟶ Scheme.rationalFunctions X)
    (hφ : ∀ (U : X.Opens) (s : Γ(M, U)), Scheme.Modules.Hom.app φ U s ∈ sections D U)
    (U : X.Opens) (s : Γ(M, U)) :
    Scheme.Modules.Hom.app (sheafι D) U (Scheme.Modules.Hom.app (sheafLift D φ hφ) U s) =
      Scheme.Modules.Hom.app φ U s := by
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom
      (congrArg (fun η ↦ Scheme.Modules.Hom.app η U) (sheafLift_ι D φ hφ)) s

/-- A larger divisor allows more sections. -/
lemma sections_mono {D E : SchemeWeilDivisor X} (h : D ≤ E) (U : X.Opens) :
    sections D U ≤ sections E U := by
  intro s hs
  refine mem_sections.mpr fun x hx ↦ ?_
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  exact (mem_sections.mp hs x hx).imp id
    (le_trans (neg_le_neg (WeilDivisor.coeff_le_coeff h x)))

/-- A larger divisor allows more sections, as submodules of `𝒦_X`. -/
lemma submodule_mono {D E : SchemeWeilDivisor X} (h : D ≤ E) :
    (submodule D).toSubmodule ≤ (submodule E).toSubmodule :=
  fun U ↦ sections_mono h U.unop

/-- The inclusion `𝒪_X(D) ⟶ 𝒪_X(E)` of the sheaf of a divisor into the sheaf of a larger one. -/
def sheafHomOfLE {D E : SchemeWeilDivisor X} (h : D ≤ E) : sheaf D ⟶ sheaf E :=
  SheafOfModules.Submodule.homOfLE (SheafOfModules.Submodule.le_iff.mpr (submodule_mono h))

@[reassoc (attr := simp)]
lemma sheafHomOfLE_ι {D E : SchemeWeilDivisor X} (h : D ≤ E) :
    sheafHomOfLE h ≫ sheafι E = sheafι D :=
  SheafOfModules.Submodule.homOfLE_ι (SheafOfModules.Submodule.le_iff.mpr (submodule_mono h))

/-- The inclusion of divisor sheaves attached to `D ≤ E` is a monomorphism. -/
instance {D E : SchemeWeilDivisor X} (h : D ≤ E) : Mono (sheafHomOfLE h) := by
  have : Mono (sheafHomOfLE h ≫ sheafι E) := by
    rw [sheafHomOfLE_ι]
    infer_instance
  exact mono_of_mono (sheafHomOfLE h) (sheafι E)

/-- The inclusion attached to `le_refl D` is the identity of `𝒪_X(D)`. -/
@[simp]
lemma sheafHomOfLE_refl (D : SchemeWeilDivisor X) : sheafHomOfLE (le_refl D) = 𝟙 (sheaf D) := by
  rw [← cancel_mono (sheafι D), sheafHomOfLE_ι, Category.id_comp]

/-- The inclusions attached to `D ≤ E` and `E ≤ F` compose to the one attached to `D ≤ F`. -/
@[reassoc (attr := simp)]
lemma sheafHomOfLE_comp {D E F : SchemeWeilDivisor X} (h : D ≤ E) (h' : E ≤ F) :
    sheafHomOfLE h ≫ sheafHomOfLE h' = sheafHomOfLE (h.trans h') := by
  rw [← cancel_mono (sheafι F), Category.assoc, sheafHomOfLE_ι, sheafHomOfLE_ι, sheafHomOfLE_ι]

/-- The comparison map `𝒪_X(D) ⟶ 𝒪_X(E)` of a pair `D ≤ E` is bijective on sections over an open
subset on which the larger sheaf has no more sections than the smaller one. -/
lemma sheafHomOfLE_app_bijective {D E : SchemeWeilDivisor X} (h : D ≤ E) (U : X.Opens)
    (hDE : sections E U ≤ sections D U) :
    Function.Bijective (Scheme.Modules.Hom.app (sheafHomOfLE h) U) := by
  have happ : Scheme.Modules.Hom.app (sheafHomOfLE h) U ≫ Scheme.Modules.Hom.app (sheafι E) U =
      Scheme.Modules.Hom.app (sheafι D) U := by
    rw [← Scheme.Modules.Hom.comp_app, sheafHomOfLE_ι]
  have hcomp : ∀ a : Γ(sheaf D, U),
      Scheme.Modules.Hom.app (sheafι E) U (Scheme.Modules.Hom.app (sheafHomOfLE h) U a) =
        Scheme.Modules.Hom.app (sheafι D) U a := fun a ↦ by
    simpa using ConcreteCategory.congr_hom happ a
  have hinj : Function.Injective (Scheme.Modules.Hom.app (sheafHomOfLE h) U) := fun a b hab ↦
    sheafι_app_injective D U (by rw [← hcomp a, ← hcomp b, hab])
  refine ⟨hinj, fun t ↦ ?_⟩
  obtain ⟨a, ha⟩ : Scheme.Modules.Hom.app (sheafι E) U t ∈
      Set.range (Scheme.Modules.Hom.app (sheafι D) U) := by
    rw [range_sheafι_app]
    exact hDE (sheafι_app_mem E U t)
  exact ⟨a, sheafι_app_injective E U (by rw [hcomp a, ha])⟩

/-- The comparison map `𝒪_X(D) ⟶ 𝒪_X(E)` of a pair `D ≤ E` is bijective on sections over an open
subset at whose codimension-one points the two divisors agree. -/
lemma sheafHomOfLE_app_bijective_of_coeff_eq {D E : SchemeWeilDivisor X} (h : D ≤ E)
    {U : X.Opens} (hcoeff : ∀ y : CodimensionOnePoint X, (y : X) ∈ U →
      WeilDivisor.coeff D y = WeilDivisor.coeff E y) :
    Function.Bijective (Scheme.Modules.Hom.app (sheafHomOfLE h) U) :=
  sheafHomOfLE_app_bijective h U (sections_congr hcoeff).ge

/-- For an effective divisor `D`, every regular function on `U` is a section of `𝒪_X(D)`. -/
lemma toRationalFunctions_app_mem_sections {D : SchemeWeilDivisor X}
    (hD : 0 ≤ D) (U : X.Opens) (a : Γ(X, U)) :
    Scheme.Modules.Hom.app (Scheme.toRationalFunctions X) U a ∈ sections D U := by
  refine mem_sections.mpr fun x hx ↦ ?_
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [Scheme.rationalFunctionsEquiv_toRationalFunctions_app]
  exact Or.inr <| (neg_nonpos.mpr (WeilDivisor.coeff_nonneg hD x)).trans
    (Scheme.ord_germToFunctionField_nonneg a hx)

/-- For an effective divisor `D`, the inclusion `𝒪_X ⟶ 𝒦_X` factors through `𝒪_X(D)`. -/
def unitToSheaf {D : SchemeWeilDivisor X} (hD : 0 ≤ D) :
    @Quiver.Hom X.Modules _ (SheafOfModules.unit X.ringCatSheaf) (sheaf D) :=
  (submodule D).lift (Scheme.toRationalFunctions X)
    fun U a ↦ toRationalFunctions_app_mem_sections hD U.unop a

/-- The canonical map `𝒪_X ⟶ 𝒪_X(D)` is an isomorphism if every section of `𝒪_X(D)` is
regular. -/
theorem isIso_unitToSheaf {D : SchemeWeilDivisor X} (hD : 0 ≤ D)
    (hsurj : ∀ (U : X.Opens) (s : Γ(Scheme.rationalFunctions X, U)),
      s ∈ sections D U → ∃ t, Scheme.Modules.Hom.app (Scheme.toRationalFunctions X) U t = s) :
    IsIso (unitToSheaf hD) := by
  exact isIso_sheafLift D (Scheme.toRationalFunctions X)
    (toRationalFunctions_app_mem_sections hD)
    Scheme.toRationalFunctions_app_injective hsurj

@[simp, reassoc]
lemma unitToSheaf_ι {D : SchemeWeilDivisor X} (hD : 0 ≤ D) :
    unitToSheaf hD ≫ sheafι D = Scheme.toRationalFunctions X :=
  SheafOfModules.Submodule.lift_ι _ _ _

/-- Transporting `𝒪_X(D)` along an equality of divisors. -/
@[reassoc]
lemma eqToHom_sheafι {D E : SchemeWeilDivisor X} (h : D = E) :
    eqToHom (congrArg sheaf h) ≫ sheafι E = sheafι D := by
  subst h
  simp

/-- Multiplying a section of `𝒪_X(D)` over `U` by a rational function `f` which is a section of
`𝒪_X(E - D)` over `U`, that is, `f = 0` or `ord_y f ≥ D(y) - E(y)` at every codimension-one point
`y ∈ U`, gives a section of `𝒪_X(E)` over `U`. -/
lemma rationalFunctionsMul_mem_sections_of_le_ord {D E : SchemeWeilDivisor X}
    {f : X.functionField} {U : X.Opens}
    (hf : ∀ y : CodimensionOnePoint X, (y : X) ∈ U →
      f = 0 ∨ -WeilDivisor.coeff (E - D) y ≤ X.ord f y)
    {s : Γ(Scheme.rationalFunctions X, U)} (hs : s ∈ sections D U) :
    Scheme.Modules.Hom.app (Scheme.rationalFunctionsMul X f) U s ∈ sections E U := by
  refine mem_sections.mpr fun y hy ↦ ?_
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  rw [Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app]
  by_cases h0 : f * Scheme.rationalFunctionsEquiv U s = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    obtain ⟨hf0, hs0⟩ := mul_ne_zero_iff.mp h0
    have hfy := (hf y hy).resolve_left hf0
    have hsy := (mem_sections.mp hs y hy).resolve_left hs0
    rw [WeilDivisor.coeff_sub] at hfy
    rw [Scheme.ord_mul hf0 hs0]
    omega

private lemma rationalFunctionsMul_over_mem_sections_of_coeffEq
    (g : Additive X.functionFieldˣ) {D E : SchemeWeilDivisor X} {U : X.Opens}
    (V : (Over U)ᵒᵖ)
    (h : ∀ y : CodimensionOnePoint X, (y : X) ∈ U →
      WeilDivisor.coeff D y = WeilDivisor.coeff E y + orderAt y g)
    (s : (((submodule D).toSheafOfModules).over U).val.obj V) :
    ((Scheme.rationalFunctionsMul X
      ((Additive.toMul g : X.functionFieldˣ) : X.functionField)).over U).val.app V s.val ∈
        (submodule E).toSubmodule.obj ((Over.forget U).op.obj V) := by
  have hD := submodule_obj_unop D ((Over.forget U).op.obj V)
  have hE := submodule_obj_unop E ((Over.forget U).op.obj V)
  have hs : s.val ∈ sections D V.unop.left := hD ▸ s.property
  have key := rationalFunctionsMul_mem_sections_of_le_ord (f := ((Additive.toMul g :
    X.functionFieldˣ) : X.functionField)) (E := E) (fun y hy ↦ Or.inr <| by
      have := h y (V.unop.hom.le hy)
      rw [WeilDivisor.coeff_sub, ← orderAt_apply]
      omega) hs
  exact hE.symm ▸ key

/-- If the coefficients of `D` and `E` differ on `U` by the orders of a nonzero rational
function `g`, then multiplication by `g` identifies their divisor sheaves over `U`. -/
def sheafOverMulIsoOfCoeffEq
    (D E : SchemeWeilDivisor X) (U : X.Opens) (g : Additive X.functionFieldˣ)
    (h : ∀ y : CodimensionOnePoint X, (y : X) ∈ U →
      WeilDivisor.coeff D y = WeilDivisor.coeff E y + orderAt y g) :
    (sheaf D).over U ≅ (sheaf E).over U := by
  have hinverse : ∀ y : CodimensionOnePoint X, (y : X) ∈ U →
      WeilDivisor.coeff E y = WeilDivisor.coeff D y + orderAt y (-g) := by
    intro y hy
    have := h y hy
    rw [map_neg]
    omega
  exact (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk
      (fun V ↦ by
        letI := ((((submodule D).toSheafOfModules).over U).val.obj V).isModule
        letI := ((((submodule E).toSheafOfModules).over U).val.obj V).isModule
        exact LinearEquiv.toModuleIso ({
          toFun := fun s ↦
            ⟨((Scheme.rationalFunctionsMul X
                ((Additive.toMul g : X.functionFieldˣ) : X.functionField)).over U).val.app V s.val,
              rationalFunctionsMul_over_mem_sections_of_coeffEq g V h s⟩
          invFun := fun s ↦
            ⟨((Scheme.rationalFunctionsMul X
                ((Additive.toMul (-g) : X.functionFieldˣ) : X.functionField)).over U).val.app V
                  s.val,
              rationalFunctionsMul_over_mem_sections_of_coeffEq (-g) V hinverse s⟩
          left_inv := fun s ↦ Subtype.ext <| by
            -- Over-site evaluation reduces to evaluation on the source open `V.unop.left`,
            -- and `Additive.toMul (-g)` is `(Additive.toMul g)⁻¹` by definition.
            exact Scheme.rationalFunctionsMul_inv_app_rationalFunctionsMul_app
              (Additive.toMul g) V.unop.left s.val
          right_inv := fun s ↦ Subtype.ext <| by
            -- Over-site evaluation reduces to evaluation on the source open `V.unop.left`,
            -- and `Additive.toMul (-g)` is `(Additive.toMul g)⁻¹` by definition.
            exact Scheme.rationalFunctionsMul_app_rationalFunctionsMul_inv_app
              (Additive.toMul g) V.unop.left s.val
          map_add' := by
            intro s t
            apply Subtype.ext
            exact map_add _ _ _
          map_smul' := by
            intro r s
            apply Subtype.ext
            exact (((Scheme.rationalFunctionsMul X
              ((Additive.toMul g : X.functionFieldˣ) : X.functionField)).over U).val.app V).hom
                |>.map_smul r s.val } :
          (((submodule D).toSheafOfModules).over U).val.obj V
              ≃ₗ[((X.ringCatSheaf.over U).obj.obj V : Type u)]
            (((submodule E).toSheafOfModules).over U).val.obj V))
      (by
        intro V W f
        ext s
        apply Subtype.ext
        exact PresheafOfModules.naturality_apply
          ((Scheme.rationalFunctionsMul X
            ((Additive.toMul g : X.functionFieldˣ) : X.functionField)).over U).val f s.val)

/-- The forward map of the restricted multiplication isomorphism is multiplication by `g`. -/
@[reassoc (attr := simp)]
lemma sheafOverMulIsoOfCoeffEq_hom_ι
    (D E : SchemeWeilDivisor X) (U : X.Opens) (g : Additive X.functionFieldˣ)
    (h : ∀ y : CodimensionOnePoint X, (y : X) ∈ U →
      WeilDivisor.coeff D y = WeilDivisor.coeff E y + orderAt y g) :
    (sheafOverMulIsoOfCoeffEq D E U g h).hom ≫ (sheafι E).over U =
      (sheafι D).over U ≫ (Scheme.rationalFunctionsMul X
        ((Additive.toMul g : X.functionFieldˣ) : X.functionField)).over U := by
  ext V s
  rfl

/-- The inverse map of the restricted multiplication isomorphism is multiplication by `g⁻¹`. -/
@[reassoc (attr := simp)]
lemma sheafOverMulIsoOfCoeffEq_inv_ι
    (D E : SchemeWeilDivisor X) (U : X.Opens) (g : Additive X.functionFieldˣ)
    (h : ∀ y : CodimensionOnePoint X, (y : X) ∈ U →
      WeilDivisor.coeff D y = WeilDivisor.coeff E y + orderAt y g) :
    (sheafOverMulIsoOfCoeffEq D E U g h).inv ≫ (sheafι D).over U =
      (sheafι E).over U ≫ (Scheme.rationalFunctionsMul X
        ((Additive.toMul (-g) : X.functionFieldˣ) : X.functionField)).over U := by
  ext V s
  rfl

/-- Multiplication by a rational function `f` which is a global section of `𝒪_X(E - D)`, as a
morphism `𝒪_X(D) ⟶ 𝒪_X(E)`. Unlike `SchemeWeilDivisor.sheafMul`, the multiplier may vanish and
the target need not be `𝒪_X(D - div f)`. -/
def sheafHomOfMul {D E : SchemeWeilDivisor X} (f : X.functionField)
    (hf : ∀ y : CodimensionOnePoint X, f = 0 ∨ -WeilDivisor.coeff (E - D) y ≤ X.ord f y) :
    sheaf D ⟶ sheaf E :=
  sheafLift E (sheafι D ≫ Scheme.rationalFunctionsMul X f) fun U s ↦ by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    exact rationalFunctionsMul_mem_sections_of_le_ord (fun y _ ↦ hf y) (sheafι_app_mem D U s)

/-- `SchemeWeilDivisor.sheafHomOfMul f` is multiplication by `f` inside `𝒦_X`. -/
@[reassoc (attr := simp)]
lemma sheafHomOfMul_ι {D E : SchemeWeilDivisor X} (f : X.functionField)
    (hf : ∀ y : CodimensionOnePoint X, f = 0 ∨ -WeilDivisor.coeff (E - D) y ≤ X.ord f y) :
    sheafHomOfMul f hf ≫ sheafι E = sheafι D ≫ Scheme.rationalFunctionsMul X f :=
  sheafLift_ι _ _ _

/-- If the inclusion of `𝒪_X(D)` into `𝒦_X` followed by multiplication by `c` factors through
`𝒪_X(E)`, then multiplication by `c` carries the sections of `𝒪_X(D)` into those of `𝒪_X(E)`. -/
lemma rationalFunctionsMul_app_mem_sections_of_comp_sheafι_eq {D E : SchemeWeilDivisor X}
    {c : X.functionField} {χ : sheaf D ⟶ sheaf E}
    (hχ : χ ≫ sheafι E = sheafι D ≫ Scheme.rationalFunctionsMul X c)
    (U : X.Opens) {t : Γ(Scheme.rationalFunctions X, U)} (ht : t ∈ sections D U) :
    Scheme.Modules.Hom.app (Scheme.rationalFunctionsMul X c) U t ∈ sections E U := by
  obtain ⟨s, rfl⟩ := (range_sheafι_app D U).ge ht
  have key := ConcreteCategory.congr_hom (congrArg (fun η ↦ Scheme.Modules.Hom.app η U) hχ) s
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at key
  rw [← key]
  exact sheafι_app_mem E U _

end LocallyNoetherian

section Mul

variable [IsNoetherian X]
variable (g : Additive X.functionFieldˣ)

omit [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))] in
/-- The order bound behind multiplying `𝒪_X(D)` into `𝒪_X(D - div g)`: the coefficient of
`(D - div g) - D` at `y` is `-ord g y`, so the bound holds with equality. -/
private lemma ord_bound_sheafMul (D : SchemeWeilDivisor X) (y : CodimensionOnePoint X) :
    ((Additive.toMul g : X.functionFieldˣ) : X.functionField) = 0 ∨
      -WeilDivisor.coeff ((D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) - D) y ≤
        X.ord ((Additive.toMul g : X.functionFieldˣ) : X.functionField) y := by
  refine Or.inr ?_
  rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, WeilDivisor.OrderSystem.coeff_principalDivisor,
    WeilDivisor.OrderSystem.ofScheme_ord, orderAt_apply]
  omega

/-- Multiplying a section of `𝒪_X(D)` by a nonzero rational function `g` gives a section of
`𝒪_X(D - div g)`: multiplying by `g` shifts every order of vanishing by `ord g`. -/
lemma rationalFunctionsMul_mem_sections {D : SchemeWeilDivisor X} {U : X.Opens}
    {s : Γ(Scheme.rationalFunctions X, U)} (hs : s ∈ sections D U) :
    Scheme.Modules.Hom.app
        (Scheme.rationalFunctionsMul X ((Additive.toMul g : X.functionFieldˣ) : X.functionField))
        U s ∈ sections (D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) U :=
  rationalFunctionsMul_mem_sections_of_le_ord (fun y _ ↦ ord_bound_sheafMul g D y) hs

/-- Multiplication by `g`, as a morphism `𝒪_X(D) ⟶ 𝒪_X(D - div g)`. -/
def sheafMul (D : SchemeWeilDivisor X) :
    sheaf D ⟶ sheaf (D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) :=
  sheafHomOfMul ((Additive.toMul g : X.functionFieldˣ) : X.functionField)
    (ord_bound_sheafMul g D)

@[reassoc (attr := simp)]
lemma sheafMul_ι (D : SchemeWeilDivisor X) :
    sheafMul g D ≫ sheafι _ =
      sheafι D ≫ Scheme.rationalFunctionsMul X
        ((Additive.toMul g : X.functionFieldˣ) : X.functionField) := by
  rw [sheafMul, sheafHomOfMul_ι]

omit [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))] in
/-- The divisor bookkeeping behind `SchemeWeilDivisor.sheafMulIso`. -/
private lemma sub_principalDivisor_sub_principalDivisor_neg (D : SchemeWeilDivisor X) :
    D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g -
        (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (-g) = D := by
  rw [map_neg]
  abel

/-- **Multiplication by a nonzero rational function is an isomorphism**
`𝒪_X(D) ≅ 𝒪_X(D - div g)`: linearly equivalent divisors have isomorphic sheaves. -/
def sheafMulIso (D : SchemeWeilDivisor X) :
    sheaf D ≅ sheaf (D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) :=
  have hg := sub_principalDivisor_sub_principalDivisor_neg g D
  { hom := sheafMul g D
    inv := sheafMul (-g) _ ≫ eqToHom (congrArg sheaf hg)
    hom_inv_id := by
      rw [← cancel_mono (sheafι D), Category.assoc, Category.assoc, eqToHom_sheafι hg,
        sheafMul_ι, sheafMul_ι_assoc, toMul_neg, Scheme.rationalFunctionsMul_comp_inv,
        Category.comp_id, Category.id_comp]
    inv_hom_id := by
      rw [← cancel_mono (sheafι _), Category.assoc, Category.assoc, sheafMul_ι,
        eqToHom_sheafι_assoc hg, sheafMul_ι_assoc, toMul_neg,
        Scheme.rationalFunctionsMul_inv_comp, Category.comp_id, Category.id_comp] }

/-- The forward morphism of `sheafMulIso` is multiplication by `g`. -/
@[simp]
lemma sheafMulIso_hom (D : SchemeWeilDivisor X) :
    (sheafMulIso g D).hom = sheafMul g D := by
  rw [sheafMulIso]

/-- The inverse morphism of `sheafMulIso`, included into `𝒦_X`, is multiplication by `g⁻¹`. -/
@[reassoc (attr := simp)]
lemma sheafMulIso_inv_ι (D : SchemeWeilDivisor X) :
    (sheafMulIso g D).inv ≫ sheafι D =
      sheafι (D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) ≫
        Scheme.rationalFunctionsMul X
          ((Additive.toMul (-g) : X.functionFieldˣ) : X.functionField) := by
  rw [← cancel_epi (sheafMulIso g D).hom, Iso.hom_inv_id_assoc, sheafMulIso_hom,
    sheafMul_ι_assoc, toMul_neg, Scheme.rationalFunctionsMul_comp_inv, Category.comp_id]

variable {g}

/-- **Linearly equivalent Weil divisors have isomorphic sheaves.** This is the sheaf-level form
of the fact that `𝒪_X(D)` depends only on the divisor class of `D`, and the reason the divisor
class group maps to isomorphism classes of `𝒪_X`-modules. -/
theorem nonempty_iso_sheaf_of_linearlyEquivalent {D E : SchemeWeilDivisor X}
    (h : (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent D E) :
    Nonempty (sheaf D ≅ sheaf E) := by
  obtain ⟨g, hg⟩ :=
    (WeilDivisor.OrderSystem.linearlyEquivalent_iff_exists_principalDivisor _).mp h
  refine ⟨sheafMulIso g D ≪≫ eqToIso (congrArg sheaf ?_)⟩
  rw [hg]
  abel

end Mul

end

end SchemeWeilDivisor

end AlgebraicGeometry

end TauCeti
