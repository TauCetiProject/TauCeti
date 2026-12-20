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
`t ⊗ s_E^{⊗ n}` of the twist `L(nE)`, vanishing along `E`, whose nonvanishing locus is `X_t ∖ E`;
when `X_t` is affine, so is `X_t ∖ E`
(`IdealSheafData.isAffineOpen_inf_support_compl_of_locallyPrincipal`, applied to
`IsEffectiveCartier.locallyPrincipal`). In the contraction of an exceptional curve `E` of the first
kind, the twists of the sections defining an initial projective embedding, together with a section
of `L(nE)` generating it along `E`, define a morphism to projective space; the first map in its
Stein factorization is the contraction.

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
* The Stacks Project, *Divisors*, [Definition 31.15.1](https://stacks.math.columbia.edu/tag/01WX),
  the canonical section of the invertible sheaf of an effective Cartier divisor, and
  [Lemma 31.15.10](https://stacks.math.columbia.edu/tag/01X0), identifying its zero scheme with the
  divisor.
* The Stacks Project, [Lemma 54.16.8](https://stacks.math.columbia.edu/tag/0C2M), whose proof uses
  sections of `L(nE)` that vanish along an exceptional curve `E` and whose nonvanishing loci away
  from `E` are those of the original sections, `X_t ∖ E`.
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

/-- **The canonical section near a regular equation.** Let `a` be a regular function on a nonempty
open `U` whose rational function `f` is an equation of `D` over `U`. Then `𝒪_X(D) = f⁻¹ 𝒪_X` over
`U` and `s_D = a · f⁻¹` there, so on `U` the canonical section vanishes exactly where `a` does:
`U ∩ X_{s_D} = D(a)`. -/
theorem IsEffective.inf_nonvanishingLocus_canonicalSection (hD : D.IsEffective) {U : X.Opens}
    [Nonempty U] {f : X.functionFieldˣ}
    (hf : Scheme.rationalUnitClass X U (Additive.ofMul f) = D |_ U) {a : Γ(X, U)}
    (ha : X.germToFunctionField U a = f) :
    U ⊓ D.sheaf.nonvanishingLocus hD.canonicalSection = X.basicOpen a := by
  -- Over `U`, the chart `unitOverIsoSheafOver` trivializes `𝒪_X(D)` by multiplication by `f⁻¹`;
  -- in it, the coordinate of a section `t` is the regular function `f t`.
  let τ : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ D.sheaf.over U :=
    TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over U) ≪≫ D.unitOverIsoSheafOver hf
  have hcoord (t : Γ(D.sheaf, U)) :
      Scheme.Modules.Hom.app (toRationalFunctions X) U
          (Scheme.Modules.trivializationCoordinate D.sheaf τ (𝟙 U) t) =
        Scheme.Modules.Hom.app (rationalFunctionsMul X ((f : X.functionFieldˣ) : X.functionField))
          U (Scheme.Modules.Hom.app D.sheafι U t) := by
    have hτ : Scheme.Modules.trivializationCoordinateIso D.sheaf τ =
        (D.unitOverIsoSheafOver hf).symm :=
      Scheme.Modules.trivializationCoordinateIso_freePUnitIsoUnit_trans _ _
    rw [Scheme.Modules.trivializationCoordinate_apply, hτ, Iso.symm_hom]
    exact D.toRationalFunctions_app_unitOverIsoSheafOver_inv_app hf (𝟙 U) t
  -- The canonical section is the rational function `1`, so its coordinate is `a`.
  have hs : Scheme.Modules.trivializationCoordinate D.sheaf τ (𝟙 U)
      (D.sheaf.presheaf.map (homOfLE le_top : U ⟶ ⊤).op hD.canonicalSection) = a := by
    refine X.germToFunctionField_injective U ?_
    have h := congrArg (rationalFunctionsEquiv U)
      (hcoord (D.sheaf.presheaf.map (homOfLE le_top : U ⟶ ⊤).op hD.canonicalSection))
    rwa [rationalFunctionsEquiv_toRationalFunctions_app,
      rationalFunctionsEquiv_rationalFunctionsMul_app,
      hD.rationalFunctionsEquiv_sheafι_app_map_canonicalSection, mul_one, ← ha] at h
  rw [← Scheme.Modules.nonvanishingLocus_map,
    Scheme.Modules.nonvanishingLocus_eq_basicOpen τ (𝟙 U), hs]

/-- A Cartier divisor with a regular equation on `U` and trivial on `W`, where `U ⊔ W = ⊤`, is
effective, and its canonical section vanishes exactly where the equation does. -/
theorem exists_isEffective_nonvanishingLocus_eq {X : Scheme.{u}} [IsIntegral X]
    {U W : X.Opens} [Nonempty U] [Nonempty W] (hUW : U ⊔ W = ⊤) {D : CartierDivisor X}
    {f : X.functionFieldˣ} {a : Γ(X, U)} (ha : X.germToFunctionField U a = f)
    (hDU : D |_ U = rationalUnitClass X U (Additive.ofMul f)) (hDW : D |_ W = 0) :
    ∃ hD : D.IsEffective, D.sheaf.nonvanishingLocus hD.canonicalSection = X.basicOpen a ⊔ W := by
  have hDW' : rationalUnitClass X W (Additive.ofMul 1) = D |_ W := by
    rw [hDW, ofMul_one, map_zero]
  have hD := isEffective_of_restrict_eq_zero hUW ha hDU hDW
  refine ⟨hD, ?_⟩
  have hU := hD.inf_nonvanishingLocus_canonicalSection hDU.symm ha
  have hW := hD.inf_nonvanishingLocus_canonicalSection hDW' (a := 1) (by simp)
  rw [X.basicOpen_one] at hW
  calc D.sheaf.nonvanishingLocus hD.canonicalSection
      = (U ⊔ W) ⊓ D.sheaf.nonvanishingLocus hD.canonicalSection := by rw [hUW, top_inf_eq]
    _ = X.basicOpen a ⊔ W := by rw [inf_sup_right, hU, hW]

/-- **The divisors of zeros and of poles.** Let `U` and `W` be open subsets covering an integral
scheme, and `f` a rational function regular on `U` whose inverse is regular on `W`. Then
`div f = P - N` for effective Cartier divisors `P` and `N`, whose canonical sections vanish exactly
at the zeros of `f` on `U` and at the zeros of `f⁻¹` on `W` respectively. -/
theorem exists_isEffective_eq_add_principalCartierDivisor {X : Scheme.{u}} [IsIntegral X]
    {U W : X.Opens} [Nonempty U] [Nonempty W] (hUW : U ⊔ W = ⊤) {f : X.functionFieldˣ}
    {a : Γ(X, U)} (ha : X.germToFunctionField U a = f) {b : Γ(X, W)}
    (hb : X.germToFunctionField W b = ((f⁻¹ : X.functionFieldˣ) : X.functionField)) :
    ∃ (P N : CartierDivisor X) (hP : P.IsEffective) (hN : N.IsEffective),
      P = N + principalCartierDivisor X f ∧
      P.sheaf.nonvanishingLocus hP.canonicalSection = X.basicOpen a ⊔ W ∧
      N.sheaf.nonvanishingLocus hN.canonicalSection = X.basicOpen b ⊔ U := by
  have : Nonempty (U ⊓ W : X.Opens) := ⟨⟨_, genericPoint_mem U, genericPoint_mem W⟩⟩
  -- On `U ⊓ W` the function `f` is a unit, with inverse `b`.
  have hfUW : rationalUnitClass X (U ⊓ W) (Additive.ofMul f) = 0 := by
    let iU : U ⊓ W ⟶ U := homOfLE inf_le_left
    let iW : U ⊓ W ⟶ W := homOfLE inf_le_right
    have ha' : X.germToFunctionField (U ⊓ W) (X.presheaf.map iU.op a) = f :=
      (X.presheaf.germ_res_apply _ _ _ a).trans ha
    have hb' : X.germToFunctionField (U ⊓ W) (X.presheaf.map iW.op b) =
        ((f⁻¹ : X.functionFieldˣ) : X.functionField) :=
      (X.presheaf.germ_res_apply _ _ _ b).trans hb
    have hab : X.presheaf.map iU.op a * X.presheaf.map iW.op b = 1 :=
      X.germToFunctionField_injective (U ⊓ W) (by rw [map_mul, ha', hb', map_one, Units.mul_inv])
    convert rationalUnitClass_germToFunctionField_eq_zero X (U ⊓ W)
      ⟨_, _, hab, by rw [mul_comm, hab]⟩ using 2
    exact congrArg Additive.ofMul (Units.ext ha'.symm)
  obtain ⟨P, hPU, hPW⟩ := CartierDivisor.exists_restrict_eq_and_restrict_eq_zero hUW f hfUW
  have hNU : (P - principalCartierDivisor X f) |_ U = 0 := by
    have h := principalCartierDivisor_restrict X f U
    simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_sub] at hPU h ⊢
    rw [hPU, h, sub_self]
  have hNW : (P - principalCartierDivisor X f) |_ W =
      rationalUnitClass X W (Additive.ofMul f⁻¹) := by
    have h := principalCartierDivisor_restrict X f W
    simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_sub] at hPW h ⊢
    rw [hPW, h, zero_sub, ofMul_inv, map_neg]
  obtain ⟨hP, hXP⟩ := exists_isEffective_nonvanishingLocus_eq hUW ha hPU hPW
  obtain ⟨hN, hXN⟩ := exists_isEffective_nonvanishingLocus_eq ((sup_comm W U).trans hUW) hb hNW hNU
  exact ⟨P, _, hP, hN, (sub_add_cancel _ _).symm, hXP, hXN⟩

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

/-- **The canonical section does not vanish at the generic point.** For an effective Cartier
divisor `D` on an integral scheme, the generic point lies in the nonvanishing locus of the
canonical section of `𝒪_X(D)`, which is therefore a dense open subset. -/
theorem IsEffective.genericPoint_mem_nonvanishingLocus (hD : D.IsEffective) :
    genericPoint X ∈ D.sheaf.nonvanishingLocus hD.canonicalSection := by
  -- Near the generic point, the ideal of `D` is generated by a nonzero regular function `a`,
  -- whose basic open set is nonempty and so contains the generic point.
  obtain ⟨U, hηU, a, ha, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp
    hD.isEffectiveCartier_idealSheaf (genericPoint X)
  have : Nonempty U.val := ⟨⟨_, hηU⟩⟩
  have hne : X.basicOpen a ≠ ⊥ := fun h ↦
    ha.isLeftRegular.ne_zero ((basicOpen_eq_bot_iff a).mp h)
  have hη : genericPoint X ∈ X.basicOpen a := by
    by_contra h
    exact hne (Scheme.eq_bot_of_genericPoint_notMem h)
  rw [← hD.idealSheaf.inf_support_compl_eq_basicOpen hUa] at hη
  rw [hD.nonvanishingLocus_canonicalSection]
  exact hη.2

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
the product of `t` with the `n`-th power of the canonical section of `𝒪_X(E)`, a section of
`L(nE)`, transported to `M` along a chosen isomorphism `L(nE) ≅ M`. -/
theorem IsEffectiveCartier.exists_nonvanishingLocus_eq_inf_support_compl
    (hI : I.IsEffectiveCartier) {L M : InvertibleSheaf X} {n : ℕ} (hn : 0 < n)
    (hM : LineBundleClass.mk M =
      LineBundleClass.mk L * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ^ n)
    {U : X.Opens} (t : Γ(L.obj, U)) :
    ∃ s : Γ(M.obj, U), M.obj.nonvanishingLocus s = L.obj.nonvanishingLocus t ⊓ I.support.compl := by
  let D := hI.toCartierDivisor
  have hD : D.IsEffective := hI.isEffective_toCartierDivisor
  -- The line bundle `𝒪_X(E)`, with underlying sheaf `D.sheaf`, so that the canonical section is
  -- one of its sections (the body of `Scheme.CartierDivisor.toInvertibleSheaf` is not exposed).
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
  simp only [Scheme.Modules.nonvanishingLocus_hom_app, Scheme.Modules.nonvanishingLocus_tmulRight,
    hσ]
  -- `O.obj` is `D.sheaf` only up to unfolding `O`, which `simp` does not do.
  rw [Scheme.Modules.nonvanishingLocus_map, hD.nonvanishingLocus_canonicalSection,
    hI.idealSheaf_toCartierDivisor, ← inf_assoc,
    inf_eq_left.mpr (Scheme.Modules.nonvanishingLocus_le t)]

end AlgebraicGeometry.Scheme.IdealSheafData
