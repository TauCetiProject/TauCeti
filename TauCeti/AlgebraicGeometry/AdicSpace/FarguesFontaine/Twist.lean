/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.TensorProduct
public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.PreAdicSpace

/-!
# The Frobenius twists `𝒪(n)` on the adic Fargues–Fontaine curve

Let `𝒴 = D(p) ∩ D([ϖ]) ⊆ Spa(𝕎 R, 𝕎 R)` and let `q : 𝒴 → 𝒳 = 𝒴 / φ^ℤ` be the projection to the
adic Fargues–Fontaine curve, both formed with the coefficient field `ℚ_p`. For an integer `n` the
twist `𝒪(n)` is the sheaf of `𝒪_𝒳`-modules whose sections over an open `U ⊆ 𝒳` are the functions
`f ∈ 𝒪_𝒴(q⁻¹ U)` with

```text
φ f = pⁿ f.
```

It is the descent to `𝒳` of the free module of rank one on `𝒴` with the Frobenius `p⁻ⁿ φ`: the
descended sections are those fixed by `p⁻ⁿ φ`. So a section of `𝒪(1)` is multiplied by `p` under
Frobenius, although the Frobenius of the descended module carries the multiplier `p⁻¹`.

The file proves that `𝒪(n)` is invertible, that `𝒪(0)` is the structure sheaf, that multiplication
of functions is an isomorphism `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)`, and that the dual of `𝒪(n)` is `𝒪(-n)`.
All of this is the general theory of eigensheaves in
`TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.TensorProduct`, applied to the inclusion of `𝒪_𝒳`
into `q_* 𝒪_𝒴` as the subsheaf of Frobenius-invariant functions. Its input is that locally on `𝒳`
there is an invertible function `u` on `𝒴` with `φ u = pⁿ u`: over the image `q V` of an open
`V ⊆ 𝒴` meeting none of its nontrivial Frobenius translates, `u` is `p⁻ᵏⁿ` on `φ⁻ᵏ V`. For the same
reason `𝒪(n)(q V)` is `𝒪_𝒴(V)`, by restriction.

The sheaf condition on `𝒪_𝒴` is a hypothesis; `TauCeti.FarguesFontaine.isSheaf_spaYPresheaf` proves
it when `R` is the ring of integers of a valuation on a field.

## Main definitions

* `TauCeti.FarguesFontaine.spaXRingSheaf` and `TauCeti.FarguesFontaine.pushforwardSpaYRingSheaf`:
  `𝒪_𝒳` and `q_* 𝒪_𝒴` as sheaves of commutative rings on `𝒳`.
* `TauCeti.FarguesFontaine.twist`: the sheaf of `𝒪_𝒳`-modules `𝒪(n)`.
* `TauCeti.FarguesFontaine.twistZeroIso`: `𝒪_𝒳 ≅ 𝒪(0)`.
* `TauCeti.FarguesFontaine.twistTensorIso`: `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)`, the multiplication of
  functions by `coe_twistTensorIso_hom_app_forget_μ_app_tmul`.
* `TauCeti.FarguesFontaine.twistTensorNegIso`: `𝒪(n) ⊗ 𝒪(-n) ≅ 𝒪_𝒳`.
* `TauCeti.FarguesFontaine.twistDualIso`: the dual of `𝒪(n)` is `𝒪(-n)`.
* `TauCeti.FarguesFontaine.twistRestrict`: restriction of sections of `𝒪(n)` over `q V` to
  functions on `V`.

## Main results

* `TauCeti.FarguesFontaine.isEigensection_natCastUnit_zpow_iff`, with versions for `n` and `-n`
  where `n` is a natural number: the equation `φ f = pⁿ f` defining the sections of `𝒪(n)`.
* `TauCeti.FarguesFontaine.isInvertible_twist`: `𝒪(n)` is an invertible sheaf of modules.
* `TauCeti.FarguesFontaine.bijective_twistRestrict`: `𝒪(n)(q V) → 𝒪_𝒴(V)` is bijective when `V`
  meets none of its nontrivial Frobenius translates.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), §II.2.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Proposition 8.2.6.
* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Arizona Winter School 2017 notes, §3.1.
-/

public section

noncomputable section

universe v

namespace TauCeti.FarguesFontaine

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open _root_.TopologicalSpace Topology
open TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.SheafOfModules _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type v} [CommRing R] [TopologicalSpace (WittVector p R)]
  [IsTopologicalRing (WittVector p R)] [CharP R p] [PerfectRing R p] {ϖ : R}
  (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
  (h : (spaYPresheaf P ϖ).IsSheaf)

/-! ### The structure sheaves as sheaves of rings -/

/-- The structure sheaf `𝒪_𝒳` of the adic Fargues–Fontaine curve, as a sheaf of commutative
rings. -/
@[expose] def spaXRingSheaf : TopCat.Sheaf CommRingCat.{v} (TopCat.of (spaX hI)) :=
  ⟨spaXPresheaf P hI ⋙ TopCommRingCat.isCompleteSeparated.ι ⋙
      forget₂ _root_.TopCommRingCat CommRingCat,
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ (isSheaf_spaXPresheaf P hI h)⟩

/-- The direct image `q_* 𝒪_𝒴` of the structure sheaf of `𝒴`, as a sheaf of commutative rings on
`𝒳`. -/
@[expose] def pushforwardSpaYRingSheaf : TopCat.Sheaf CommRingCat.{v} (TopCat.of (spaX hI)) :=
  ⟨(TopCat.Presheaf.pushforward _ (quotientTopHom hI)).obj (spaYPresheaf P ϖ) ⋙
      TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ _root_.TopCommRingCat CommRingCat,
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ (TopCat.Sheaf.pushforward_sheaf_of_sheaf _ h)⟩

/-- The inclusion of `𝒪_𝒳` into `q_* 𝒪_𝒴`. -/
def spaXRingSheafι : spaXRingSheaf P hI h ⟶ pushforwardSpaYRingSheaf P hI h :=
  ⟨Functor.whiskerRight (spaXPresheafι P hI) _⟩

/-- On sections, `spaXRingSheafι` is the inclusion `spaXPresheafι` of the structure presheaves. -/
theorem spaXRingSheafι_hom_app_apply {U : (Opens (spaX hI))ᵒᵖ}
    (r : (spaXRingSheaf P hI h).obj.obj U) :
    (spaXRingSheafι P hI h).hom.app U r = ((spaXPresheafι P hI).app U).hom.val r :=
  -- the forgetful functors to commutative rings do not change the underlying function
  (rfl)

/-- Witt Frobenius on `q_* 𝒪_𝒴`. -/
def pushforwardSpaYRingSheafFrobenius :
    pushforwardSpaYRingSheaf P hI h ⟶ pushforwardSpaYRingSheaf P hI h :=
  ⟨Functor.whiskerRight (pushforwardSpaYPresheafFrobenius P hI) _⟩

/-- On sections, `pushforwardSpaYRingSheafFrobenius` is `pushforwardSpaYPresheafFrobenius`. -/
theorem pushforwardSpaYRingSheafFrobenius_hom_app_apply {U : (Opens (spaX hI))ᵒᵖ}
    (s : (pushforwardSpaYRingSheaf P hI h).obj.obj U) :
    (pushforwardSpaYRingSheafFrobenius P hI h).hom.app U s =
      ((pushforwardSpaYPresheafFrobenius P hI).app U).hom.val s :=
  -- the forgetful functors to commutative rings do not change the underlying function
  (rfl)

/-- Restriction of functions from `q⁻¹(q V)` to `V`, for an open `V ⊆ 𝒴`: the restriction map of
`𝒪_𝒴`, on the sections of `q_* 𝒪_𝒴` over `q V`. -/
def pushforwardSpaYRingSheafRestrict (V : Opens (spaY p ϖ)) :
    (pushforwardSpaYRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V)) →+*
      ((spaYPresheaf P ϖ).obj (op V)).obj :=
  ((spaYPresheaf P ϖ).map ((IsOpenMap.adjunction (f := quotientTopHom hI)
    (isOpenQuotientMap_quotientMap hI).isOpenMap).unit.app V).op).hom.val

/-- `pushforwardSpaYRingSheafRestrict` is the restriction map of `𝒪_𝒴` from `q⁻¹(q V)` to `V`. -/
theorem pushforwardSpaYRingSheafRestrict_apply (V : Opens (spaY p ϖ))
    (s : (pushforwardSpaYRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    pushforwardSpaYRingSheafRestrict P hI h V s =
      ((spaYPresheaf P ϖ).map ((IsOpenMap.adjunction (f := quotientTopHom hI)
        (isOpenQuotientMap_quotientMap hI).isOpenMap).unit.app V).op).hom.val s :=
  (rfl)

/-- The restriction `spaXPresheafRestrict` from `𝒪_𝒳(q V)` to `𝒪_𝒴(V)`, as a ring homomorphism on the
sections of `spaXRingSheaf`. -/
-- It has a name because maps of modules over sections of `spaXRingSheaf`, such as `twistRestrict`,
-- cannot be semilinear over `(spaXPresheafRestrict P hI V).hom.val` itself: the domain of that map is
-- the same ring only after unfolding `spaXRingSheaf`, which instance search does not do.
def spaXRingSheafRestrict (V : Opens (spaY p ϖ)) :
    (spaXRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V)) →+*
      ((spaYPresheaf P ϖ).obj (op V)).obj :=
  (spaXPresheafRestrict P hI V).hom.val

/-- `spaXRingSheafRestrict` is `spaXPresheafRestrict` on sections. -/
theorem spaXRingSheafRestrict_apply (V : Opens (spaY p ϖ))
    (r : (spaXRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    spaXRingSheafRestrict P hI h V r = (spaXPresheafRestrict P hI V).hom.val r :=
  (rfl)

/-- `spaXRingSheafRestrict` is the inclusion of `𝒪_𝒳` into `q_* 𝒪_𝒴` followed by restriction to
`V`. -/
theorem pushforwardSpaYRingSheafRestrict_spaXRingSheafι (V : Opens (spaY p ϖ))
    (r : (spaXRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    pushforwardSpaYRingSheafRestrict P hI h V ((spaXRingSheafι P hI h).hom.app _ r) =
      spaXRingSheafRestrict P hI h V r := by
  rw [pushforwardSpaYRingSheafRestrict_apply, spaXRingSheafι_hom_app_apply,
    spaXRingSheafRestrict_apply, spaXPresheafRestrict_def]
  -- a composite of morphisms of topological rings is evaluated one morphism at a time
  rfl

/-- `𝒪_𝒳` is the sheaf of Frobenius-invariant sections of `q_* 𝒪_𝒴`. -/
theorem isFixedSubsheaf_spaXRingSheafι :
    IsFixedSubsheaf (spaXRingSheafι P hI h) (pushforwardSpaYRingSheafFrobenius P hI h) where
  injective U := by
    rw [funext (spaXRingSheafι_hom_app_apply P hI h)]
    exact (isClosedEmbedding_spaXPresheafι_app P hI U).injective
  range_eq U := by
    rw [funext (spaXRingSheafι_hom_app_apply P hI h)]
    simp only [pushforwardSpaYRingSheafFrobenius_hom_app_apply]
    exact range_spaXPresheafι_app P hI U

/-! ### The twists -/

/-- The prime `p` as a unit of the ring of global functions on `𝒳`. -/
def natCastUnit : ((spaXRingSheaf P hI h).obj.obj (op ⊤))ˣ :=
  (isUnit_natCast_spaX hI ⊤).unit

@[simp]
theorem coe_natCastUnit : (natCastUnit P hI h : (spaXRingSheaf P hI h).obj.obj (op ⊤)) = p := (rfl)

/-- **The Frobenius twist `𝒪(n)`** on the adic Fargues–Fontaine curve: the sheaf of `𝒪_𝒳`-modules
whose sections over `U` are the functions `f ∈ 𝒪_𝒴(q⁻¹ U)` with `φ f = pⁿ f`. -/
abbrev twist (n : ℤ) : _root_.SheafOfModules.{v} (ringCatSheaf (spaXRingSheaf P hI h)) :=
  eigenSheaf.{v} (spaXRingSheafι P hI h) (pushforwardSpaYRingSheafFrobenius P hI h)
    (isFixedSubsheaf_spaXRingSheafι P hI h).comp_eq isTerminalTop ↑(natCastUnit P hI h ^ n)

variable {P hI h}

/-- `p` is a unit in the sections of `q_* 𝒪_𝒴`. -/
theorem isUnit_natCast_pushforwardSpaYRingSheaf (U : (Opens (spaX hI))ᵒᵖ) :
    IsUnit (p : (pushforwardSpaYRingSheaf P hI h).obj.obj U) :=
  -- by definition the sections of `q_* 𝒪_𝒴` over `U` are the ring `𝒪_𝒴(q⁻¹U)`
  isUnit_natCast_spaY hI ((Opens.map (quotientTopHom hI)).obj U.unop)

/-- **The sections of `𝒪(n)`** are the functions `f` with `φ f = pⁿ f`. -/
theorem isEigensection_natCastUnit_zpow_iff {n : ℤ} {U : (Opens (spaX hI))ᵒᵖ}
    {s : (pushforwardSpaYRingSheaf P hI h).obj.obj U} :
    IsEigensection (spaXRingSheafι P hI h) (pushforwardSpaYRingSheafFrobenius P hI h)
        isTerminalTop ↑(natCastUnit P hI h ^ n) s ↔
      (pushforwardSpaYRingSheafFrobenius P hI h).hom.app U s =
        ↑((isUnit_natCast_pushforwardSpaYRingSheaf (h := h) U).unit ^ n) * s := by
  let ψ : (spaXRingSheaf P hI h).obj.obj (op ⊤) →+* (pushforwardSpaYRingSheaf P hI h).obj.obj U :=
    ((spaXRingSheafι P hI h).hom.app U).hom.comp
      ((spaXRingSheaf P hI h).obj.map (isTerminalTop.from U.unop).op).hom
  have hψ : Units.map ψ.toMonoidHom (natCastUnit P hI h) =
      (isUnit_natCast_pushforwardSpaYRingSheaf U).unit := Units.ext (map_natCast ψ p)
  rw [isEigensection_iff, ← hψ, ← map_zpow]
  -- the two sides involve `ψ (pⁿ)`, as a composite and through `Units.map ψ`
  rfl

/-- For a natural number `n` the sections of `𝒪(n)` are the functions `f` with `φ f = pⁿ f`. In
particular those of `𝒪(1)` are multiplied by `p`, not by its inverse. -/
theorem isEigensection_natCastUnit_zpow_natCast_iff {n : ℕ} {U : (Opens (spaX hI))ᵒᵖ}
    {s : (pushforwardSpaYRingSheaf P hI h).obj.obj U} :
    IsEigensection (spaXRingSheafι P hI h) (pushforwardSpaYRingSheafFrobenius P hI h)
        isTerminalTop ↑(natCastUnit P hI h ^ (n : ℤ)) s ↔
      (pushforwardSpaYRingSheafFrobenius P hI h).hom.app U s = (p : _) ^ n * s := by
  rw [isEigensection_natCastUnit_zpow_iff, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]

/-- For a natural number `n` the sections of `𝒪(-n)` are the functions `f` with `pⁿ φ f = f`. -/
theorem isEigensection_natCastUnit_zpow_neg_natCast_iff {n : ℕ} {U : (Opens (spaX hI))ᵒᵖ}
    {s : (pushforwardSpaYRingSheaf P hI h).obj.obj U} :
    IsEigensection (spaXRingSheafι P hI h) (pushforwardSpaYRingSheafFrobenius P hI h)
        isTerminalTop ↑(natCastUnit P hI h ^ (-n : ℤ)) s ↔
      (p : (pushforwardSpaYRingSheaf P hI h).obj.obj U) ^ n *
        (pushforwardSpaYRingSheafFrobenius P hI h).hom.app U s = s := by
  rw [isEigensection_natCastUnit_zpow_iff, zpow_neg, zpow_natCast, Units.eq_inv_mul_iff_mul_eq,
    Units.val_pow_eq_pow_val, IsUnit.unit_spec]

/-! ### Invertibility -/

/-- **Eigenunits over the image of a wandering open.** Let `V ⊆ 𝒴` be an open set meeting none of its
nontrivial integer Frobenius translates. For every invertible global function `c` on `𝒳` there is an
invertible function `u` on `q⁻¹(q V)` with `φ u = c u` that restricts to `1` on `V`. -/
theorem exists_isUnit_isEigensection_spaXRingSheafι
    (c : ((spaXRingSheaf P hI h).obj.obj (op ⊤))ˣ) {V : Opens (spaY p ϖ)}
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(frobeniusHomeomorph hI ^ k) ⁻¹' (V : Set (spaY p ϖ))) V) :
    ∃ u : (pushforwardSpaYRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
        (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V)), IsUnit u ∧
      IsEigensection (spaXRingSheafι P hI h) (pushforwardSpaYRingSheafFrobenius P hI h)
        isTerminalTop (c : (spaXRingSheaf P hI h).obj.obj (op ⊤)) u ∧
      pushforwardSpaYRingSheafRestrict P hI h V u = 1 := by
  obtain ⟨u, hu, hφ, hu1⟩ := exists_isUnit_pushforwardSpaYPresheafFrobenius_eq_mul P hI h hV
    (c.isUnit.map ((spaXRingSheaf P hI h).obj.map (isTerminalTop.from _).op).hom)
  exact ⟨u, hu, isEigensection_iff.mpr <|
    (pushforwardSpaYRingSheafFrobenius_hom_app_apply P hI h u).trans <| hφ.trans <|
      congrArg (· * u) (spaXRingSheafι_hom_app_apply P hI h _).symm,
    (pushforwardSpaYRingSheafRestrict_apply P hI h V u).trans hu1⟩

/-- **Local eigenunits.** For every invertible global function `c` on `𝒳` there are, locally on `𝒳`,
invertible functions `u` on `𝒴` with `φ u = c u`. -/
theorem hasLocalEigenunits_spaXRingSheafι (c : ((spaXRingSheaf P hI h).obj.obj (op ⊤))ˣ) :
    HasLocalEigenunits (spaXRingSheafι P hI h) (pushforwardSpaYRingSheafFrobenius P hI h)
      isTerminalTop (c : (spaXRingSheaf P hI h).obj.obj (op ⊤)) := by
  -- the images of the wandering opens cover `𝒳`
  choose V hV hy using exists_wandering_open_mem hI
  let W (y : spaY p ϖ) : Opens (spaX hI) := (IsOpenMap.functor (f := quotientTopHom hI)
    (isOpenQuotientMap_quotientMap hI).isOpenMap).obj (V y)
  have hW : (Opens.grothendieckTopology (spaX hI)).CoversTop W := by
    refine (Opens.coversTop_iff _ W).mpr (top_unique fun x _ ↦ ?_)
    obtain ⟨y, rfl⟩ := (isOpenQuotientMap_quotientMap hI).surjective x
    exact Opens.mem_iSup.mpr ⟨y, y, hy y, rfl⟩
  refine .of_coversTop hW fun y ↦ ?_
  obtain ⟨u, hu, hφ, -⟩ := exists_isUnit_isEigensection_spaXRingSheafι c (hV y)
  exact ⟨u, hu, hφ⟩

variable (P hI h)

/-- **`𝒪(n)` is an invertible sheaf** of `𝒪_𝒳`-modules. -/
instance isInvertible_twist (n : ℤ) : SheafOfModules.IsInvertible.{v} (twist P hI h n) :=
  isInvertible_eigenSheaf.{v} (isFixedSubsheaf_spaXRingSheafι P hI h)
    (hasLocalEigenunits_spaXRingSheafι _)

/-! ### The zero twist, tensor products and duals -/

/-- **The zero twist** is the structure sheaf: `𝒪_𝒳 ≅ 𝒪(0)`. -/
def twistZeroIso : _root_.SheafOfModules.unit.{v} (ringCatSheaf (spaXRingSheaf P hI h)) ≅
    twist P hI h 0 :=
  unitIsoEigenSheafOne.{v} (isFixedSubsheaf_spaXRingSheafι P hI h).comp_eq isTerminalTop
      (isFixedSubsheaf_spaXRingSheafι P hI h) ≪≫
    eigenSheafCongr.{v} _ _ _ _ (congrArg Units.val (zpow_zero (natCastUnit P hI h))).symm

/-- **Twists add under tensor products**: multiplication of functions is an isomorphism
`𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)`. -/
def twistTensorIso (m n : ℤ) : twist P hI h m ⊗ twist P hI h n ≅ twist P hI h (m + n) :=
  eigenSheafTensorIso.{v} (isFixedSubsheaf_spaXRingSheafι P hI h).comp_eq
      ↑(natCastUnit P hI h ^ n) (isFixedSubsheaf_spaXRingSheafι P hI h)
      (hasLocalEigenunits_spaXRingSheafι (natCastUnit P hI h ^ m)) ≪≫
    eigenSheafCongr.{v} _ _ _ _ (congrArg Units.val (zpow_add (natCastUnit P hI h) m n)).symm

variable {P hI h} in
/-- The eigenvalues `pⁿ` and `p⁻ⁿ` are inverse to each other. -/
theorem natCastUnit_zpow_mul_zpow_neg (n : ℤ) :
    (↑(natCastUnit P hI h ^ n) * ↑(natCastUnit P hI h ^ (-n)) :
      (spaXRingSheaf P hI h).obj.obj (op ⊤)) = 1 := by
  rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]

/-- Multiplication of functions is an isomorphism of `𝒪(n) ⊗ 𝒪(-n)` with the structure sheaf. -/
def twistTensorNegIso (n : ℤ) : twist P hI h n ⊗ twist P hI h (-n) ≅
    _root_.SheafOfModules.unit.{v} (ringCatSheaf (spaXRingSheaf P hI h)) :=
  eigenSheafTensorUnitIso.{v} (isFixedSubsheaf_spaXRingSheafι P hI h).comp_eq
    (natCastUnit_zpow_mul_zpow_neg n) (isFixedSubsheaf_spaXRingSheafι P hI h)
    (hasLocalEigenunits_spaXRingSheafι (natCastUnit P hI h ^ n))

/-- **The dual of `𝒪(n)` is `𝒪(-n)`.** -/
def twistDualIso (n : ℤ) : (twist P hI h n).dual ≅ twist P hI h (-n) :=
  eigenSheafDualIso.{v} (isFixedSubsheaf_spaXRingSheafι P hI h).comp_eq
    (natCastUnit_zpow_mul_zpow_neg n) (isFixedSubsheaf_spaXRingSheafι P hI h)
    (hasLocalEigenunits_spaXRingSheafι (natCastUnit P hI h ^ n))

/-- The duality between `𝒪(n)` and `𝒪(-n)` is given by multiplication of functions. -/
theorem twistDualIso_inv (n : ℤ) :
    (twistDualIso P hI h n).inv = MonoidalClosed.curry (twistTensorNegIso P hI h n).hom :=
  eigenSheafDualIso_inv.{v} _ _ _

variable {P hI h}

/-- `twistZeroIso` is the inclusion of `𝒪_𝒳` into `q_* 𝒪_𝒴`. -/
@[simp]
theorem coe_twistZeroIso_hom_app {U : (Opens (spaX hI))ᵒᵖ}
    (r : (spaXRingSheaf P hI h).obj.obj U) :
    eigenSheaf.coe ((twistZeroIso P hI h).hom.val.app U r) =
      (spaXRingSheafι P hI h).hom.app U r :=
  (coe_eigenSheafCongr_hom_app.{v} _ _).trans (coe_unitIsoEigenSheafOne_hom_app _ r)

/-- `twistTensorIso` is the multiplication of eigensections for `pᵐ` and `pⁿ`, followed by the
identification of `pᵐ * pⁿ` with `pᵐ⁺ⁿ`. -/
theorem twistTensorIso_hom (m n : ℤ) : (twistTensorIso P hI h m n).hom =
    eigenSheafMul.{v} (spaXRingSheafι P hI h) (pushforwardSpaYRingSheafFrobenius P hI h)
        (isFixedSubsheaf_spaXRingSheafι P hI h).comp_eq isTerminalTop
        ↑(natCastUnit P hI h ^ m) ↑(natCastUnit P hI h ^ n) ≫
      (eigenSheafCongr.{v} _ _ _ _
        (congrArg Units.val (zpow_add (natCastUnit P hI h) m n)).symm).hom :=
  congrArg (· ≫ _) (eigenSheafTensorIso_hom.{v} (isFixedSubsheaf_spaXRingSheafι P hI h)
    (hasLocalEigenunits_spaXRingSheafι (natCastUnit P hI h ^ m)))

/-- **`twistTensorIso` multiplies functions**: the image in `𝒪(m) ⊗ 𝒪(n)` of an elementary tensor
`s ⊗ t` of sections is sent to `s * t`. -/
theorem coe_twistTensorIso_hom_app_forget_μ_app_tmul {m n : ℤ} {U : (Opens (spaX hI))ᵒᵖ}
    (s : (twist P hI h m).val.obj U) (t : (twist P hI h n).val.obj U) :
    eigenSheaf.coe ((twistTensorIso P hI h m n).hom.val.app U
      ((Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget
        (ringCatSheaf (spaXRingSheaf P hI h))) (twist P hI h m) (twist P hI h n)).app U
          (s ⊗ₜ[(spaXRingSheaf P hI h).obj.obj U] t))) =
      eigenSheaf.coe s * eigenSheaf.coe t :=
  have h₁ (x : (twist P hI h m ⊗ twist P hI h n).val.obj U) :
      eigenSheaf.coe.{v} ((twistTensorIso P hI h m n).hom.val.app U x) =
        eigenSheaf.coe.{v} ((eigenSheafMul.{v} (spaXRingSheafι P hI h)
          (pushforwardSpaYRingSheafFrobenius P hI h) (isFixedSubsheaf_spaXRingSheafι P hI h).comp_eq
          isTerminalTop ↑(natCastUnit P hI h ^ m) ↑(natCastUnit P hI h ^ n)).val.app U x) := by
    rw [twistTensorIso_hom]
    exact coe_eigenSheafCongr_hom_app.{v} _ _
  (h₁ _).trans (coe_eigenSheafMul_app_forget_μ_app_tmul _ _ _ _ s t)

/-- **`twistTensorNegIso` multiplies functions**: the image in `𝒪(n) ⊗ 𝒪(-n)` of an elementary
tensor `s ⊗ t` of sections is sent to the function on `𝒳` whose pullback to `𝒴` is `s * t`. -/
theorem app_twistTensorNegIso_hom_app_forget_μ_app_tmul {n : ℤ} {U : (Opens (spaX hI))ᵒᵖ}
    (s : (twist P hI h n).val.obj U) (t : (twist P hI h (-n)).val.obj U) :
    (spaXRingSheafι P hI h).hom.app U ((twistTensorNegIso P hI h n).hom.val.app U
      ((Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget
        (ringCatSheaf (spaXRingSheaf P hI h))) (twist P hI h n) (twist P hI h (-n))).app U
          (s ⊗ₜ[(spaXRingSheaf P hI h).obj.obj U] t))) =
      eigenSheaf.coe s * eigenSheaf.coe t :=
  app_eigenSheafTensorUnitIso_hom_app_forget_μ_app_tmul _ _ _ s t

/-- The inverse of `twistZeroIso` sends a Frobenius-invariant function on `𝒴` to the function on `𝒳`
it comes from. -/
@[simp]
theorem app_twistZeroIso_inv_app {U : (Opens (spaX hI))ᵒᵖ} (s : (twist P hI h 0).val.obj U) :
    (spaXRingSheafι P hI h).hom.app U ((twistZeroIso P hI h).inv.val.app U s) =
      eigenSheaf.coe s :=
  (app_unitIsoEigenSheafOne_inv_app.{v} _ _).trans (coe_eigenSheafCongr_inv_app.{v} _ s)

/-! ### Restriction to opens of `𝒴` -/

variable (P hI h) in
/-- **Restriction of sections of `𝒪(n)` from `q V` to `V`**, for an open `V ⊆ 𝒴`: a section of
`𝒪(n)` over `q V` is a function on `q⁻¹(q V) ⊇ V`. It is semilinear over `𝒪_𝒳(q V) → 𝒪_𝒴(V)`. -/
def twistRestrict (n : ℤ) (V : Opens (spaY p ϖ)) :
    (twist P hI h n).val.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V)) →ₛₗ[spaXRingSheafRestrict P hI h V]
      ((spaYPresheaf P ϖ).obj (op V)).obj where
  toFun s := pushforwardSpaYRingSheafRestrict P hI h V (eigenSheaf.coe.{v} s)
  map_add' s t := by rw [eigenSheaf.coe_add.{v}, map_add]
  map_smul' r s := by
    rw [eigenSheaf.coe_smul.{v}, map_mul, pushforwardSpaYRingSheafRestrict_spaXRingSheafι,
      smul_eq_mul]

@[simp]
theorem twistRestrict_apply (n : ℤ) (V : Opens (spaY p ϖ)) (s : (twist P hI h n).val.obj
    (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    twistRestrict P hI h n V s = pushforwardSpaYRingSheafRestrict P hI h V (eigenSheaf.coe.{v} s) :=
  (rfl)

/-- Restriction of sections of `𝒪(n)` to `V` is compatible with shrinking `V`. -/
theorem map_twistRestrict (n : ℤ) {V V' : Opens (spaY p ϖ)} (i : V' ⟶ V)
    (s : (twist P hI h n).val.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    ((spaYPresheaf P ϖ).map i.op).hom.val (twistRestrict P hI h n V s) =
      twistRestrict P hI h n V' ((twist P hI h n).val.map
        ((IsOpenMap.functor (f := quotientTopHom hI)
          (isOpenQuotientMap_quotientMap hI).isOpenMap).map i).op s) := by
  let W := IsOpenMap.functor (f := quotientTopHom hI) (isOpenQuotientMap_quotientMap hI).isOpenMap
  let adj := IsOpenMap.adjunction (f := quotientTopHom hI)
    (isOpenQuotientMap_quotientMap hI).isOpenMap
  refine Eq.trans ?_ ((twistRestrict_apply n V' _).trans <|
    congrArg (pushforwardSpaYRingSheafRestrict P hI h V')
      (eigenSheaf.coe_map.{v} (W.map i).op s)).symm
  rw [twistRestrict_apply, pushforwardSpaYRingSheafRestrict_apply]
  refine Eq.trans ?_ (pushforwardSpaYRingSheafRestrict_apply P hI h V' _).symm
  -- both sides restrict a function on `q⁻¹(q V)` to `V'`
  have e : (spaYPresheaf P ϖ).map (adj.unit.app V).op ≫ (spaYPresheaf P ϖ).map i.op =
      (spaYPresheaf P ϖ).map ((Opens.map (quotientTopHom hI)).map (W.map i)).op ≫
        (spaYPresheaf P ϖ).map (adj.unit.app V').op := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Subsingleton.elim _ _)
  exact congrArg (fun m ↦ m.hom.val (eigenSheaf.coe.{v} s)) e

/-- **Local triviality of `𝒪(n)` on opens of `𝒴`**: when `V ⊆ 𝒴` meets none of its nontrivial
integer Frobenius translates, restriction `𝒪(n)(q V) → 𝒪_𝒴(V)` is bijective. -/
theorem bijective_twistRestrict (n : ℤ) {V : Opens (spaY p ϖ)}
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(frobeniusHomeomorph hI ^ k) ⁻¹' (V : Set (spaY p ϖ))) V) :
    Function.Bijective (twistRestrict P hI h n V) := by
  -- the sections of `𝒪(n)` over `q V` are the multiples of `u`, and `u` restricts to `1`
  obtain ⟨u, hu, hφ, hu1⟩ :=
    exists_isUnit_isEigensection_spaXRingSheafι (natCastUnit P hI h ^ n) hV
  refine (Function.Bijective.of_comp_iff _ (bijective_smul_eigenSheaf_mk.{v}
    (hφ := (isFixedSubsheaf_spaXRingSheafι P hI h).comp_eq)
    (isFixedSubsheaf_spaXRingSheafι P hI h) hu hφ)).mp ?_
  have hcomp : ⇑(twistRestrict P hI h n V) ∘ (fun r ↦ r • eigenSheaf.mk.{v} u hφ) =
      spaXRingSheafRestrict P hI h V := funext fun r ↦ by
    rw [Function.comp_apply, map_smulₛₗ, twistRestrict_apply, eigenSheaf.coe_mk.{v}, hu1, smul_eq_mul,
      mul_one]
  rw [hcomp, funext (spaXRingSheafRestrict_apply P hI h V)]
  have := isIso_spaXPresheafRestrict P hI h hV
  exact ConcreteCategory.bijective_of_isIso (spaXPresheafRestrict P hI V)

end TauCeti.FarguesFontaine
