/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Difference
public import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# The canonical section of the line bundle of an effective Cartier divisor

Let `D` be an effective Cartier divisor on an integral scheme `X`. The inclusion
`𝒪_X ⟶ 𝒪_X(D)` sends the constant function `1` to a global section `s_D` of the line bundle
`𝒪_X(D)`, its *canonical section*: inside the sheaf `𝒦_X` of rational functions it is the
rational function `1`. Near a point `x` where `f` is a local equation of `D`, the line bundle is
`f⁻¹ 𝒪_X` and `s_D` is `f · f⁻¹`, so `s_D` generates `𝒪_X(D)` at `x` exactly when `f` is a unit of
the local ring `𝒪_{X,x}`. Its nonvanishing locus is therefore the complement of the support of
`D`: over an open `U` on which a regular function `a` is an equation of `D`, the canonical section
is `a` times the generator `f⁻¹` of `𝒪_X(D)`, so it vanishes on `U` exactly where `a` does. In
particular `s_D` does not vanish at the generic point, and at a point where it does not vanish
every local equation of `D` is a unit of the local ring.

Twisting by powers of `s_D` removes `D` from nonvanishing loci. If `E` is the effective Cartier
divisor cut out by an ideal `I`, a section `t` of a line bundle `L` gives, for `n > 0`, a section
`t ⊗ s_E^{⊗ n}` of the twist `L(nE)` whose nonvanishing locus is `X_t ∖ E`; when `X_t` is affine,
so is `X_t ∖ E`
(`IdealSheafData.IsEffectiveCartier.isAffineOpen_inf_support_compl`).
Sections of this kind, together with sections of `L(nE)` generating it along `E`, are the sections
defining the morphism that contracts an exceptional curve `E` of the first kind.

On an integral scheme of dimension at most one with Noetherian underlying space, for instance a
proper integral curve over a field, the complement of a nonempty open `V` is a finite set of closed
points. Each of them is a zero of an effective Cartier divisor, the divisor of a regular function
on an affine neighbourhood vanishing at that point
(`TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.exists_isEffective_restrict_eq`). Their sum is an
effective divisor `D` whose canonical section vanishes at every point outside `V`, so that its
nonvanishing locus `X_{s_D}` is a nonempty open contained in `V`. This is the kind of section of a
line bundle along which sections of quasi-coherent sheaves over `X_{s_D}` extend to global
sections after twisting by a power of `𝒪_X(D)`
(`AlgebraicGeometry.Scheme.Modules.exists_map_eq_tmulRight_tensorPowSection`; Hartshorne, Lemma
II.5.14).

## Main declarations

* `Scheme.CartierDivisor.IsEffective.canonicalSection`: the canonical global section `s_D` of
  `𝒪_X(D)`.
* `Scheme.CartierDivisor.IsEffective.genericPoint_mem_nonvanishingLocus`: `s_D` does not vanish at
  the generic point.
* `Scheme.CartierDivisor.IsEffective.inv_mem_range_of_mem_nonvanishingLocus`: where `s_D` does not
  vanish, every local equation of `D` is a unit of the local ring.
* `Scheme.CartierDivisor.IsEffective.inf_nonvanishingLocus_canonicalSection`: on an open `U` where
  the regular function `a` is an equation of `D`, `U ∩ X_{s_D} = D(a)`.
* `Scheme.CartierDivisor.IsEffective.nonvanishingLocus_canonicalSection`: the nonvanishing locus of
  `s_D` is the complement of the support of the closed subscheme cut out by `D`.
* `IdealSheafData.IsEffectiveCartier.exists_nonvanishingLocus_eq_inf_support_compl`:
  for an effective Cartier divisor `E`, a section `t` of `L` and `n > 0`, every line bundle in the
  class of `L(nE)` has a section with nonvanishing locus `X_t ∖ E`.
* `Scheme.CartierDivisor.exists_isEffective_nonvanishingLocus_le`: on an
  integral scheme of dimension at most one with Noetherian underlying space, every nonempty open
  contains the nonvanishing locus of the canonical section of some effective Cartier divisor.

## References

* R. Hartshorne, *Algebraic Geometry*, Section II.6, the line bundle `𝓛(D)` of a Cartier divisor
  and its section `1` (Proposition II.6.13 and Remark II.6.17.1).
* The Stacks Project, *Divisors*, Definition 31.14.1 (Tag 01WR), the canonical section of the
  invertible sheaf of an effective Cartier divisor.
* The Stacks Project, [Lemma 54.16.8](https://stacks.math.columbia.edu/tag/0C2M), whose proof uses
  the sections of `L(nE)` vanishing exactly off an exceptional curve `E`.
* The twisting of sections away from `E` follows `exists_twisted_sections` in
  [QPainleve's global generation from an ample Cartier restriction](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/EffectiveCartierDivisor/GlobalGeneration.lean)
  (Apache-2.0).
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

namespace Scheme.CartierDivisor

variable {X : Scheme.{u}} [IsIntegral X] {D : CartierDivisor X}

/-- The **canonical section** `s_D` of the line bundle `𝒪_X(D)` of an effective Cartier divisor:
the image of the constant function `1` under the inclusion `𝒪_X ⟶ 𝒪_X(D)`. As a rational
function it is `1` (`IsEffective.rationalFunctionsEquiv_sheafι_app_map_canonicalSection`). -/
def IsEffective.canonicalSection (hD : D.IsEffective) : Γ(D.sheaf, ⊤) :=
  Scheme.Modules.Hom.app (D.unitToSheaf hD) ⊤ (1 : Γ(X, ⊤))

/-- The canonical section of `𝒪_X(D)` is the image of `1` under `𝒪_X ⟶ 𝒪_X(D)`. -/
theorem IsEffective.canonicalSection_def (hD : D.IsEffective) :
    hD.canonicalSection = Scheme.Modules.Hom.app (D.unitToSheaf hD) ⊤ (1 : Γ(X, ⊤)) :=
  (rfl)

/-- Read as a rational function over a nonempty open `U`, the canonical section of `𝒪_X(D)` is
the constant function `1`. -/
theorem IsEffective.rationalFunctionsEquiv_sheafι_app_map_canonicalSection (hD : D.IsEffective)
    (U : X.Opens) [Nonempty U] :
    rationalFunctionsEquiv U (Scheme.Modules.Hom.app D.sheafι U
      (D.sheaf.presheaf.map (homOfLE le_top : U ⟶ ⊤).op hD.canonicalSection)) = 1 := by
  -- The restriction of `s_D` to `U` is the image of the function `1` on `U`.
  have hres : D.sheaf.presheaf.map (homOfLE le_top : U ⟶ ⊤).op hD.canonicalSection =
      Scheme.Modules.Hom.app (D.unitToSheaf hD) U (1 : Γ(X, U)) := by
    have h := (Scheme.Modules.Hom.mapPresheaf (D.unitToSheaf hD)).naturality_apply
      (homOfLE le_top : U ⟶ ⊤).op (1 : Γ(X, ⊤))
    -- The restriction maps of the unit module are those of the structure sheaf.
    change Scheme.Modules.Hom.app (D.unitToSheaf hD) U (X.presheaf.map _ 1) = _ at h
    rw [map_one] at h
    exact h.symm
  have hι : Scheme.Modules.Hom.app D.sheafι U
      (Scheme.Modules.Hom.app (D.unitToSheaf hD) U (1 : Γ(X, U))) =
        Scheme.Modules.Hom.app (Scheme.toRationalFunctions X) U (1 : Γ(X, U)) :=
    congrArg (fun φ : SheafOfModules.unit X.ringCatSheaf ⟶ rationalFunctions X ↦
      Scheme.Modules.Hom.app φ U (1 : Γ(X, U))) (D.unitToSheaf_ι hD)
  rw [hres, hι, Scheme.rationalFunctionsEquiv_toRationalFunctions_app, map_one]

/-- **The canonical section does not vanish at the generic point.** For an effective Cartier
divisor `D` on an integral scheme, the generic point lies in the nonvanishing locus of the
canonical section of `𝒪_X(D)`, which is therefore a dense open subset. -/
theorem IsEffective.genericPoint_mem_nonvanishingLocus (hD : D.IsEffective) :
    genericPoint X ∈ D.sheaf.nonvanishingLocus hD.canonicalSection := by
  obtain ⟨V, t, hV⟩ := Scheme.Modules.exists_mem_trivialization D.sheaf
    (genericPoint X)
  have : Nonempty V := ⟨⟨_, hV⟩⟩
  let i : V ⟶ ⊤ := homOfLE le_top
  let s := D.sheaf.presheaf.map i.op hD.canonicalSection
  -- Over `V`, the section `s_D` is `r` times the basis section, with `r ≠ 0` because `s_D` is the
  -- rational function `1`; hence the basic open set of `r` is a nonempty part of `X_{s_D}`.
  set r := Scheme.Modules.trivializationCoordinate D.sheaf t (𝟙 V) s with hr_def
  have hr : r ≠ 0 := by
    intro hr0
    have hs : s = 0 := by
      rw [Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        D.sheaf t (𝟙 V) s, ← hr_def, hr0, zero_smul]
    have h1 := hD.rationalFunctionsEquiv_sheafι_app_map_canonicalSection V
    -- `s` is by definition the restriction of `s_D` to `V` in `𝒪_X(D) = D.sheaf`.
    change rationalFunctionsEquiv V (Scheme.Modules.Hom.app D.sheafι V s) = 1 at h1
    rw [hs, map_zero, map_zero] at h1
    exact zero_ne_one h1
  have hne : X.basicOpen r ≠ ⊥ := fun h ↦ hr ((basicOpen_eq_bot_iff r).mp h)
  have hmem : genericPoint X ∈ X.basicOpen r := by
    by_contra h
    exact hne (Scheme.eq_bot_of_genericPoint_notMem h)
  rw [← Scheme.Modules.nonvanishingLocus_eq_basicOpen t (𝟙 V) s,
    Scheme.Modules.nonvanishingLocus_map] at hmem
  exact hmem.2

/-- **Local equations are units where the canonical section does not vanish.** Let `D` be an
effective Cartier divisor on an integral scheme and `x` a point of the nonvanishing locus of the
canonical section of `𝒪_X(D)`. Then the inverse of every local equation `f` of `D` at `x` is
regular at `x`; as `f` itself is regular there, `f` is a unit of the local ring `𝒪_{X,x}`. -/
theorem IsEffective.inv_mem_range_of_mem_nonvanishingLocus (hD : D.IsEffective) {x : X}
    (hx : x ∈ D.sheaf.nonvanishingLocus hD.canonicalSection)
    {f : X.functionFieldˣ} (hf : D.IsLocalEquationAt x f) :
    ((f⁻¹ : X.functionFieldˣ) : X.functionField) ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  obtain ⟨V, hxV, hV⟩ := isLocalEquationAt_iff.mp hf
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  let W : X.Opens := V ⊓ D.sheaf.nonvanishingLocus hD.canonicalSection
  have hxW : x ∈ W := ⟨hxV, hx⟩
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  -- Over `W`, the rational function `f⁻¹` is a section of `𝒪_X(D) = f⁻¹ 𝒪_X`.
  let g : Γ(rationalFunctions X, W) := (rationalFunctionsEquiv W).symm ↑(f⁻¹)
  have hg : g ∈ D.sections W := by
    refine (mem_sections_iff_of_rationalUnitClass_eq inf_le_left hV).mpr ⟨1, ?_⟩
    rw [map_one, LinearEquiv.apply_symm_apply, Units.mul_inv]
  -- Since `s_D` generates `𝒪_X(D)` over `W`, the section `f⁻¹` is a regular multiple `a • s_D`.
  let j : W ⟶ ⊤ := homOfLE le_top
  have hW : W ≤ D.sheaf.nonvanishingLocus
      (D.sheaf.presheaf.map j.op hD.canonicalSection) := by
    rw [Scheme.Modules.nonvanishingLocus_map]
    exact le_inf le_rfl inf_le_right
  obtain ⟨a, ha⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hW (sectionMk g hg)
  have ha' := congrArg (fun t ↦ rationalFunctionsEquiv W (Scheme.Modules.Hom.app D.sheafι W t)) ha
  -- Read in rational functions, `a • s_D = f⁻¹` says that `a` is the rational function `f⁻¹`.
  simp only [Scheme.Modules.Hom.app_smul, map_smul, sheafι_app_sectionMk, g,
    LinearEquiv.apply_symm_apply] at ha'
  rw [hD.rationalFunctionsEquiv_sheafι_app_map_canonicalSection, Algebra.smul_def, mul_one,
    RingHom.algebraMap_toAlgebra] at ha'
  rw [← ha', ← Scheme.algebraMap_germ_eq_germToFunctionField X hxW]
  exact RingHom.mem_range_self _ _

/-! ### The nonvanishing locus of the canonical section -/

/-- Reading a section of `𝒪_X(D)` as a rational function commutes with restriction. -/
private lemma rationalFunctionsEquiv_sheafι_app_map {U W : X.Opens} [Nonempty U] [Nonempty W]
    (j : W ⟶ U) (t : Γ(D.sheaf, U)) :
    rationalFunctionsEquiv W (Scheme.Modules.Hom.app D.sheafι W (D.sheaf.presheaf.map j.op t)) =
      rationalFunctionsEquiv U (Scheme.Modules.Hom.app D.sheafι U t) := by
  have h : Scheme.Modules.Hom.app D.sheafι W (D.sheaf.presheaf.map j.op t) =
      (rationalFunctions X).presheaf.map j.op (Scheme.Modules.Hom.app D.sheafι U t) := by
    simpa only [Scheme.Modules.mapPresheaf_app, unop_op] using
      (Scheme.Modules.Hom.mapPresheaf D.sheafι).naturality_apply j.op t
  rw [h, rationalFunctionsEquiv_map]

/-- **The canonical section near a regular equation.** Let `a` be a regular function on a nonempty
open `U` whose rational function `f` is an equation of `D` over `U`. Then `𝒪_X(D) = f⁻¹ 𝒪_X` over
`U` and `s_D = a · f⁻¹` there, so on `U` the canonical section vanishes exactly where `a` does:
`U ∩ X_{s_D} = D(a)`. -/
theorem IsEffective.inf_nonvanishingLocus_canonicalSection (hD : D.IsEffective) {U : X.Opens}
    [Nonempty U] {f : X.functionFieldˣ}
    (hf : Scheme.rationalUnitClass X U (Additive.ofMul f) = D |_ U) {a : Γ(X, U)}
    (ha : X.germToFunctionField U a = f) :
    U ⊓ D.sheaf.nonvanishingLocus hD.canonicalSection = X.basicOpen a := by
  -- The rational function `f⁻¹` is a section `e` of `𝒪_X(D) = f⁻¹ 𝒪_X` over `U`.
  let g : Γ(rationalFunctions X, U) := (rationalFunctionsEquiv U).symm ↑(f⁻¹)
  have hg : g ∈ D.sections U := by
    refine (mem_sections_iff_of_rationalUnitClass_eq le_rfl hf).mpr ⟨1, ?_⟩
    rw [map_one, LinearEquiv.apply_symm_apply, Units.mul_inv]
  let e : Γ(D.sheaf, U) := sectionMk g hg
  have hρe {W : X.Opens} [Nonempty W] (j : W ⟶ U) :
      rationalFunctionsEquiv W
        (Scheme.Modules.Hom.app D.sheafι W (D.sheaf.presheaf.map j.op e)) = ↑(f⁻¹) := by
    rw [rationalFunctionsEquiv_sheafι_app_map, sheafι_app_sectionMk, LinearEquiv.apply_symm_apply]
  -- Over every open `W ⊆ U`, each section of `𝒪_X(D)` is a unique regular multiple of `e`.
  have he : U ≤ D.sheaf.nonvanishingLocus e := by
    refine (Scheme.Modules.le_nonvanishingLocus_iff e (𝟙 U)).mpr fun W j ↦ ?_
    rw [Category.comp_id]
    rcases isEmpty_or_nonempty W with hW | hW
    · obtain rfl : W = ⊥ := Opens.coe_eq_empty.mp (Set.isEmpty_coe_sort.mp hW)
      have : Subsingleton Γ(D.sheaf, ⊥) := Module.subsingleton Γ(X, ⊥) _
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    · have hsmul (r : Γ(X, W)) : rationalFunctionsEquiv W (Scheme.Modules.Hom.app D.sheafι W
          (r • D.sheaf.presheaf.map j.op e)) = X.germToFunctionField W r * ↑(f⁻¹) := by
        rw [Scheme.Modules.Hom.app_smul, map_smul, hρe, Algebra.smul_def,
          RingHom.algebraMap_toAlgebra]
      refine ⟨fun r r' hrr' ↦ ?_, fun t ↦ ?_⟩
      · have h := congrArg (fun t ↦ rationalFunctionsEquiv W (Scheme.Modules.Hom.app D.sheafι W t))
          hrr'
        simp only [hsmul] at h
        exact X.germToFunctionField_injective W (mul_right_cancel₀ (Units.ne_zero _) h)
      · -- A section `t` of `f⁻¹ 𝒪_X` is `b f⁻¹` for the regular function `b = f t`.
        obtain ⟨b, hb⟩ := (mem_sections_iff_of_rationalUnitClass_eq j.le hf).mp
          (D.sheafι_app_mem W t)
        refine ⟨b, D.sheafι_app_injective W ((rationalFunctionsEquiv W).injective ?_)⟩
        rw [hsmul, hb, mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  -- The canonical section is `a • e` over `U`, as both are the rational function `1`.
  have hs : a • e = D.sheaf.presheaf.map (homOfLE le_top : U ⟶ ⊤).op hD.canonicalSection := by
    refine D.sheafι_app_injective U ((rationalFunctionsEquiv U).injective ?_)
    rw [hD.rationalFunctionsEquiv_sheafι_app_map_canonicalSection, Scheme.Modules.Hom.app_smul,
      map_smul, sheafι_app_sectionMk, LinearEquiv.apply_symm_apply, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra, ha, Units.mul_inv]
  exact (Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus _ _ he hs).symm

/-- **The canonical section vanishes exactly on the divisor.** For an effective Cartier divisor `D`
on an integral scheme, the nonvanishing locus of the canonical section `s_D` of `𝒪_X(D)` is the
complement of the support of the closed subscheme cut out by `D`. -/
@[simp]
theorem IsEffective.nonvanishingLocus_canonicalSection (hD : D.IsEffective) :
    D.sheaf.nonvanishingLocus hD.canonicalSection = hD.idealSheaf.support.compl := by
  ext x
  -- Near `x`, the ideal of `D` is generated by a regular equation `a` on an affine open `U`.
  obtain ⟨U, hxU, a, ha, hUa⟩ :=
    (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp hD.isEffectiveCartier_idealSheaf x
  have : Nonempty U.val := ⟨⟨x, hxU⟩⟩
  have hDU := hD.isEffectiveCartier_idealSheaf.toCartierDivisor_restrict U
    ha.isLeftRegular.ne_zero hUa
  rw [hD.toCartierDivisor_idealSheaf] at hDU
  -- On `U`, both sides are the basic open `D(a)`.
  have key := (hD.inf_nonvanishingLocus_canonicalSection hDU.symm rfl).trans
    (hD.idealSheaf.inf_support_compl_eq_basicOpen hUa).symm
  simpa only [SetLike.mem_coe, Opens.mem_inf, hxU, true_and] using SetLike.ext_iff.mp key x

section Curve

variable [NoetherianSpace X] (hX : ∀ x : X, Order.coheight x ≤ 1)
include hX

/-- At a point `y` other than the generic point of a scheme of dimension at most one, some
effective Cartier divisor has a local equation at `y` whose inverse is not regular at `y`: the
divisor of a regular function on an affine neighbourhood of `y` that vanishes at `y` but not at
the generic point. -/
private lemma exists_isEffective_isLocalEquationAt_inv_notMem {y : X}
    (hy : y ≠ genericPoint X) :
    ∃ G : CartierDivisor X, G.IsEffective ∧ ∃ f : X.functionFieldˣ, G.IsLocalEquationAt y f ∧
      ((f⁻¹ : X.functionFieldˣ) : X.functionField) ∉
        (algebraMap (X.presheaf.stalk y) X.functionField).range := by
  have hdim : topologicalKrullDim X ≤ 1 :=
    TauCeti.topologicalKrullDim_le_of_forall_coheight_le hX
  obtain ⟨A, hA, hyA, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  have : Nonempty A := ⟨⟨y, hyA⟩⟩
  have hηA : genericPoint X ∈ A := Scheme.genericPoint_mem A
  -- The point `y` is closed, so `A ∖ {y}` is an open neighbourhood of the generic point, and
  -- contains a basic open neighbourhood `D(b)` of it.
  let W : X.Opens := A ⊓ ⟨{y}ᶜ, (Scheme.isClosed_singleton_of_ne_genericPoint hdim hy).isOpen_compl⟩
  obtain ⟨b, hbW, hηb⟩ := hA.exists_basicOpen_le (V := W) ⟨genericPoint X, hηA, hy.symm⟩ hηA
  have hb0 : X.germToFunctionField A b ≠ 0 :=
    ((X.mem_basicOpen b _ hηA).mp hηb).ne_zero
  obtain ⟨G, hG, hGA⟩ := exists_isEffective_restrict_eq hX b (Units.mk0 _ hb0) rfl
  refine ⟨G, hG, Units.mk0 _ hb0, isLocalEquationAt_of_rationalUnitClass_eq hGA.symm hyA, ?_⟩
  -- If `b⁻¹` were regular at `y`, the germ of `b` at `y` would be a unit, so `y ∈ D(b) ⊆ W`.
  rintro ⟨c, hc⟩
  have hunit : IsUnit (X.presheaf.germ A y hyA b) := by
    refine IsUnit.of_mul_eq_one c (IsFractionRing.injective (X.presheaf.stalk y)
      X.functionField ?_)
    simp [hc, Scheme.algebraMap_germ_eq_germToFunctionField, hb0]
  exact (hbW ((X.mem_basicOpen b y hyA).mpr hunit)).2 rfl

/-- **Effective divisors with prescribed nonvanishing locus.** On an integral scheme whose
underlying space is Noetherian and all of whose points have codimension at most one, for instance
a proper integral curve over a field, every nonempty open subset `V` contains the nonvanishing
locus of the canonical section of `𝒪_X(D)` for some effective Cartier divisor `D`. That locus
contains the generic point (`IsEffective.genericPoint_mem_nonvanishingLocus`), so it is a nonempty
open subset of `V`. -/
theorem exists_isEffective_nonvanishingLocus_le (V : X.Opens) [Nonempty V] :
    ∃ (D : CartierDivisor X) (hD : D.IsEffective),
      D.sheaf.nonvanishingLocus hD.canonicalSection ≤ V := by
  classical
  have hdim : topologicalKrullDim X ≤ 1 :=
    TauCeti.topologicalKrullDim_le_of_forall_coheight_le hX
  have hηV : genericPoint X ∈ V := Scheme.genericPoint_mem V
  -- The complement of `V` is a finite set of points other than the generic point.
  have hZ : ((V : Set X)ᶜ).Finite :=
    Scheme.finite_of_isClosed_of_genericPoint_notMem hdim V.isOpen.isClosed_compl
      fun h ↦ h hηV
  have hne (y : X) (hy : y ∉ V) : y ≠ genericPoint X := fun h ↦ hy (h ▸ hηV)
  choose G hG f hf hfinv using fun (y : X) (hy : y ∉ V) ↦
    exists_isEffective_isLocalEquationAt_inv_notMem hX (hne y hy)
  let G' (y : X) : CartierDivisor X := if hy : y ∈ V then 0 else G y hy
  have hG' (y : X) : (G' y).IsEffective := by
    by_cases hy : y ∈ V
    · simp only [G', hy, ↓reduceDIte]
      exact isEffective_zero
    · simp only [G', hy, ↓reduceDIte]
      exact hG y hy
  have hsum (t : Finset X) : (∑ y ∈ t, G' y).IsEffective :=
    (mem_effectiveSubmonoid _).mp <|
      (effectiveSubmonoid X).sum_mem fun y _ ↦ (mem_effectiveSubmonoid _).mpr (hG' y)
  refine ⟨∑ y ∈ hZ.toFinset, G' y, hsum _, fun x hx ↦ ?_⟩
  by_contra hxV
  -- At a point `x` outside `V`, a local equation of the sum is `f · e`, with `f` the chosen
  -- equation of `G x` and `e` a regular local equation of the other summands.
  have hxZ : x ∈ hZ.toFinset := hZ.mem_toFinset.mpr hxV
  obtain ⟨e, he, her⟩ := isEffective_iff_exists.mp (hsum (hZ.toFinset.erase x)) x
  have hfx : (G' x).IsLocalEquationAt x (f x hxV) := by
    simp only [G', hxV, ↓reduceDIte]
    exact hf x hxV
  have hloc := hfx.mul he
  rw [Finset.add_sum_erase _ _ hxZ] at hloc
  have hinv := (hsum _).inv_mem_range_of_mem_nonvanishingLocus hx hloc
  -- Then `f⁻¹ = (f e)⁻¹ · e` would be regular at `x`.
  refine hfinv x hxV ?_
  have heq : ((f x hxV)⁻¹ : X.functionFieldˣ).val =
      ((f x hxV * e)⁻¹ : X.functionFieldˣ).val * e := by
    rw [← Units.val_mul]
    simp
  rw [heq]
  exact Subring.mul_mem _ hinv her

end Curve

end Scheme.CartierDivisor

end

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

universe u

variable {X : Scheme.{u}} [IsIntegral X] {I : X.IdealSheafData}

/-- **Twisting sections away from an effective Cartier divisor.** Let `E` be the effective Cartier
divisor cut out by `I` on an integral scheme, so that `𝒪_X(E)` has the class `[I]⁻¹`. Let `t` be a
section over `U` of a line bundle `L` and `n > 0`. Every line bundle `M` in the class of the twist
`L(nE) = L ⊗ 𝒪_X(E)^{⊗ n}` has a section over `U` whose nonvanishing locus is exactly `X_t ∖ E`:
the product of `t` with the `n`-th power of the canonical section of `𝒪_X(E)`. -/
theorem IsEffectiveCartier.exists_nonvanishingLocus_eq_inf_support_compl
    (hI : I.IsEffectiveCartier) {L M : InvertibleSheaf X} {n : ℕ} (hn : 0 < n)
    (hM : LineBundleClass.mk M =
      LineBundleClass.mk L * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ^ n)
    {U : X.Opens} (t : Γ(L.obj, U)) :
    ∃ s : Γ(M.obj, U), M.obj.nonvanishingLocus s = L.obj.nonvanishingLocus t ⊓ I.support.compl := by
  let D := hI.toCartierDivisor
  have hD : D.IsEffective := hI.isEffective_toCartierDivisor
  -- The line bundle `𝒪_X(E)`, with underlying sheaf `D.sheaf`.
  let O : InvertibleSheaf X := ⟨D.sheaf, inferInstance⟩
  -- The `n`-th power of the canonical section of `𝒪_X(E)` vanishes nowhere exactly off `E`.
  obtain ⟨σ, hσ⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow
    (L₀ := O) (L := TauCeti.tensorPow O n) hn (LineBundleClass.mk_tensorPow _ n)
    (D.sheaf.presheaf.map (homOfLE le_top : U ⟶ ⊤).op hD.canonicalSection)
  have hclass : LineBundleClass.mk (L.tensorProduct (TauCeti.tensorPow O n)) =
      LineBundleClass.mk M := by
    have hO : LineBundleClass.mk O = (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ :=
      (toLineBundleClass_eq_mk_iff.mpr ⟨Iso.refl _⟩).symm.trans
        hI.toLineBundleClass_toCartierDivisor
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorPow, hO, hM]
  obtain ⟨φ⟩ := LineBundleClass.mk_eq_mk_iff.mp hclass
  refine ⟨φ.hom.app U ((L.tensorProductObjIso _).symm.hom.app U
    (Scheme.Modules.tmulRight L.obj σ t)), ?_⟩
  rw [Scheme.Modules.nonvanishingLocus_hom_app, Scheme.Modules.nonvanishingLocus_hom_app,
    Scheme.Modules.nonvanishingLocus_tmulRight, hσ, Scheme.Modules.nonvanishingLocus_map,
    hD.nonvanishingLocus_canonicalSection, hI.idealSheaf_toCartierDivisor, ← inf_assoc,
    inf_eq_left.mpr (Scheme.Modules.nonvanishingLocus_le t)]

end AlgebraicGeometry.Scheme.IdealSheafData
