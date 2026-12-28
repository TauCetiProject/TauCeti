/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.Zpow
public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.WindowSections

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
`TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.Zpow`, applied to the inclusion of `𝒪_𝒳`
into `q_* 𝒪_𝒴` as the subsheaf of Frobenius-invariant functions. Its input is that locally on `𝒳`
there is an invertible function `u` on `𝒴` with `φ u = pⁿ u`: over the image `q V` of an open
`V ⊆ 𝒴` meeting none of its nontrivial Frobenius translates, `u` is `p⁻ᵏⁿ` on `φ⁻ᵏ V`. For the same
reason `𝒪(n)(q V)` is `𝒪_𝒴(V)`, by restriction.

The sheaf condition on `𝒪_𝒴` is a hypothesis; `TauCeti.FarguesFontaine.isSheaf_spaYPresheaf` proves
it when `R` is the ring of integers of a valuation on a field.

## Main definitions

* `TauCeti.FarguesFontaine.twist`: the sheaf of `𝒪_𝒳`-modules `𝒪(n)`.
* `TauCeti.FarguesFontaine.twistZeroIso`: `𝒪_𝒳 ≅ 𝒪(0)`.
* `TauCeti.FarguesFontaine.twistTensorIso`: `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)`, the multiplication of
  functions by `TauCeti.SheafOfModules.coe_zpowEigensheafTensorIso_hom_app_forget_μ_app_tmul`.
* `TauCeti.FarguesFontaine.twistTensorNegIso`: `𝒪(n) ⊗ 𝒪(-n) ≅ 𝒪_𝒳`.
* `TauCeti.FarguesFontaine.twistDualIso`: the dual of `𝒪(n)` is `𝒪(-n)`.
* `TauCeti.FarguesFontaine.twistRestrict`: restriction of sections of `𝒪(n)` over `q V` to
  functions on `V`.

## Main results

* `TauCeti.FarguesFontaine.isEigensection_primeUnit_zpow_iff`, with versions for `n` and `-n`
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

/-! ### The twists -/

/-- `𝒪_𝒳` is the sheaf of Frobenius-invariant sections of `q_* 𝒪_𝒴`. -/
theorem isFixedSubsheaf_spaXRingSheafι :
    IsFixedSubsheaf (spaXRingSheafι P hI h) (pushforwardSpaYRingSheafFrobenius P hI h) where
  -- the sections of `spaXRingSheaf` and `pushforwardSpaYRingSheaf` are by definition those of
  -- `spaXPresheaf` and of the direct image of `spaYPresheaf`
  injective U := by
    rw [funext (spaXRingSheafι_hom_app_apply P hI h)]
    exact (isClosedEmbedding_spaXPresheafι_app P hI U).injective
  range_eq U := by
    rw [funext (spaXRingSheafι_hom_app_apply P hI h)]
    simp only [pushforwardSpaYRingSheafFrobenius_hom_app_apply]
    exact range_spaXPresheafι_app P hI U

/-- The prime `p` as a unit of the ring of global functions on `𝒳`. -/
def primeUnit : ((spaXRingSheaf P hI h).obj.obj (op ⊤))ˣ :=
  (isUnit_natCast_p_spaXRingSheaf _).unit

@[simp]
theorem coe_primeUnit : (primeUnit P hI h : (spaXRingSheaf P hI h).obj.obj (op ⊤)) = p := (rfl)

/-- **The Frobenius twist `𝒪(n)`** on the adic Fargues–Fontaine curve: the sheaf of `𝒪_𝒳`-modules
whose sections over `U` are the functions `f ∈ 𝒪_𝒴(q⁻¹ U)` with `φ f = pⁿ f`. -/
abbrev twist (n : ℤ) : _root_.SheafOfModules.{v} (ringCatSheaf (spaXRingSheaf P hI h)) :=
  zpowEigensheaf.{v} (isFixedSubsheaf_spaXRingSheafι P hI h) isTerminalTop (primeUnit P hI h) n

variable {P hI h}

/-- The pullback of `p` to `q_* 𝒪_𝒴` over `U` is `p`. -/
private theorem spaXRingSheafι_hom_app_primeUnit (U : (Opens (spaX hI))ᵒᵖ) :
    (spaXRingSheafι P hI h).hom.app U ((spaXRingSheaf P hI h).obj.map (isTerminalTop.from U.unop).op
      (primeUnit P hI h)) = p := by
  rw [coe_primeUnit, map_natCast, map_natCast]

/-- **The sections of `𝒪(n)`** are the functions `f` with `φ f = pⁿ f`. -/
theorem isEigensection_primeUnit_zpow_iff {n : ℤ} {U : (Opens (spaX hI))ᵒᵖ}
    {s : (pushforwardSpaYRingSheaf P hI h).obj.obj U} :
    IsEigensection (spaXRingSheafι P hI h) (pushforwardSpaYRingSheafFrobenius P hI h)
        isTerminalTop ↑(primeUnit P hI h ^ n) s ↔
      (pushforwardSpaYRingSheafFrobenius P hI h).hom.app U s =
        ↑((isUnit_natCast_p_pushforwardSpaYRingSheaf (h := h) U).unit ^ n) * s :=
  isEigensection_zpow_iff ((IsUnit.unit_spec _).trans (spaXRingSheafι_hom_app_primeUnit U).symm)

/-- For a natural number `n` the sections of `𝒪(n)` are the functions `f` with `φ f = pⁿ f`. In
particular those of `𝒪(1)` are multiplied by `p`, not by its inverse. -/
theorem isEigensection_primeUnit_zpow_natCast_iff {n : ℕ} {U : (Opens (spaX hI))ᵒᵖ}
    {s : (pushforwardSpaYRingSheaf P hI h).obj.obj U} :
    IsEigensection (spaXRingSheafι P hI h) (pushforwardSpaYRingSheafFrobenius P hI h)
        isTerminalTop ↑(primeUnit P hI h ^ (n : ℤ)) s ↔
      (pushforwardSpaYRingSheafFrobenius P hI h).hom.app U s = (p : _) ^ n * s := by
  rw [isEigensection_zpow_natCast_iff, spaXRingSheafι_hom_app_primeUnit]

/-- For a natural number `n` the sections of `𝒪(-n)` are the functions `f` with `pⁿ φ f = f`. -/
theorem isEigensection_primeUnit_zpow_neg_natCast_iff {n : ℕ} {U : (Opens (spaX hI))ᵒᵖ}
    {s : (pushforwardSpaYRingSheaf P hI h).obj.obj U} :
    IsEigensection (spaXRingSheafι P hI h) (pushforwardSpaYRingSheafFrobenius P hI h)
        isTerminalTop ↑(primeUnit P hI h ^ (-n : ℤ)) s ↔
      (p : (pushforwardSpaYRingSheaf P hI h).obj.obj U) ^ n *
        (pushforwardSpaYRingSheafFrobenius P hI h).hom.app U s = s := by
  rw [isEigensection_zpow_neg_natCast_iff, spaXRingSheafι_hom_app_primeUnit]

/-! ### Invertibility -/

/-- **Eigenunits over the image of a wandering open.** Let `V ⊆ 𝒴` be an open set meeting none of
its nontrivial integer Frobenius translates. For every invertible global function `c` on `𝒳` there
is an invertible function `u` on `q⁻¹(q V)` with `φ u = c u` that restricts to `1` on `V`. -/
theorem exists_isUnit_isEigensection_spaXRingSheafι
    (c : ((spaXRingSheaf P hI h).obj.obj (op ⊤))ˣ) {V : Opens (spaY p ϖ)}
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(frobeniusHomeomorph hI ^ k) ⁻¹' (V : Set (spaY p ϖ))) V) :
    ∃ u : (pushforwardSpaYRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
        (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V)), IsUnit u ∧
      IsEigensection (spaXRingSheafι P hI h) (pushforwardSpaYRingSheafFrobenius P hI h)
        isTerminalTop (c : (spaXRingSheaf P hI h).obj.obj (op ⊤)) u ∧
      pushforwardSpaYRingSheafRestrict P hI h V u = 1 := by
  -- the sections of `spaXRingSheaf` and `pushforwardSpaYRingSheaf` are by definition those of
  -- `spaXPresheaf` and of the direct image of `spaYPresheaf`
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
  isInvertible_eigensheaf.{v} (isFixedSubsheaf_spaXRingSheafι P hI h)
    (hasLocalEigenunits_spaXRingSheafι _)

/-! ### The zero twist, tensor products and duals -/

/-- **The zero twist** is the structure sheaf: `𝒪_𝒳 ≅ 𝒪(0)`. -/
abbrev twistZeroIso : _root_.SheafOfModules.unit.{v} (ringCatSheaf (spaXRingSheaf P hI h)) ≅
    twist P hI h 0 :=
  zpowEigensheafZeroIso.{v} _ _ _

/-- **Twists add under tensor products**: multiplication of functions is an isomorphism
`𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)`. -/
abbrev twistTensorIso (m n : ℤ) : twist P hI h m ⊗ twist P hI h n ≅ twist P hI h (m + n) :=
  zpowEigensheafTensorIso.{v} _ (hasLocalEigenunits_spaXRingSheafι (primeUnit P hI h)) m n

/-- Multiplication of functions is an isomorphism of `𝒪(n) ⊗ 𝒪(-n)` with the structure sheaf. -/
abbrev twistTensorNegIso (n : ℤ) : twist P hI h n ⊗ twist P hI h (-n) ≅
    _root_.SheafOfModules.unit.{v} (ringCatSheaf (spaXRingSheaf P hI h)) :=
  zpowEigensheafTensorNegIso.{v} _ (hasLocalEigenunits_spaXRingSheafι (primeUnit P hI h)) n

/-- **The dual of `𝒪(n)` is `𝒪(-n)`.** -/
abbrev twistDualIso (n : ℤ) : (twist P hI h n).dual ≅ twist P hI h (-n) :=
  zpowEigensheafDualIso.{v} _ (hasLocalEigenunits_spaXRingSheafι (primeUnit P hI h)) n

/-! ### Restriction to opens of `𝒴` -/

/-- **Restriction of sections of `𝒪(n)` from `q V` to `V`**, for an open `V ⊆ 𝒴`: a section of
`𝒪(n)` over `q V` is a function on `q⁻¹(q V) ⊇ V`. It is semilinear over `𝒪_𝒳(q V) → 𝒪_𝒴(V)`. -/
def twistRestrict (n : ℤ) (V : Opens (spaY p ϖ)) :
    (twist P hI h n).val.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V)) →ₛₗ[spaXRingSheafRestrict P hI h V]
      ((spaYPresheaf P ϖ).obj (op V)).obj where
  toFun s := pushforwardSpaYRingSheafRestrict P hI h V (eigensheaf.coe.{v} s)
  map_add' s t := by rw [eigensheaf.coe_add.{v}, map_add]
  map_smul' r s := by
    rw [eigensheaf.coe_smul.{v}, map_mul, pushforwardSpaYRingSheafRestrict_spaXRingSheafι,
      smul_eq_mul]

variable {P hI h}

@[simp]
theorem twistRestrict_apply (n : ℤ) (V : Opens (spaY p ϖ)) (s : (twist P hI h n).val.obj
    (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    twistRestrict P hI h n V s = pushforwardSpaYRingSheafRestrict P hI h V (eigensheaf.coe.{v} s) :=
  (rfl)

/-- Restriction of sections of `𝒪(n)` to `V` is compatible with shrinking `V`. -/
theorem map_twistRestrict (n : ℤ) {V V' : Opens (spaY p ϖ)} (i : V' ⟶ V)
    (s : (twist P hI h n).val.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    ((spaYPresheaf P ϖ).map i.op).hom.val (twistRestrict P hI h n V s) =
      twistRestrict P hI h n V' ((twist P hI h n).val.map
        ((IsOpenMap.functor (f := quotientTopHom hI)
          (isOpenQuotientMap_quotientMap hI).isOpenMap).map i).op s) := by
  rw [twistRestrict_apply, map_pushforwardSpaYRingSheafRestrict]
  -- `rw` cannot be used on the right, where the restriction maps of `𝒪(n)` take values in a
  -- restriction of scalars of the module of sections
  exact ((twistRestrict_apply n V' _).trans <|
    congrArg (pushforwardSpaYRingSheafRestrict P hI h V') (eigensheaf.coe_map.{v} _ s)).symm

/-- **Local triviality of `𝒪(n)` on opens of `𝒴`**: when `V ⊆ 𝒴` meets none of its nontrivial
integer Frobenius translates, restriction `𝒪(n)(q V) → 𝒪_𝒴(V)` is bijective. -/
theorem bijective_twistRestrict (n : ℤ) {V : Opens (spaY p ϖ)}
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(frobeniusHomeomorph hI ^ k) ⁻¹' (V : Set (spaY p ϖ))) V) :
    Function.Bijective (twistRestrict P hI h n V) := by
  -- the sections of `𝒪(n)` over `q V` are the multiples of `u`, and `u` restricts to `1`
  obtain ⟨u, hu, hφ, hu1⟩ :=
    exists_isUnit_isEigensection_spaXRingSheafι (primeUnit P hI h ^ n) hV
  refine (Function.Bijective.of_comp_iff _ (bijective_smul_eigensheaf_mk.{v}
    (hφ := (isFixedSubsheaf_spaXRingSheafι P hI h).comp_eq)
    (isFixedSubsheaf_spaXRingSheafι P hI h) hu hφ)).mp ?_
  have hcomp : ⇑(twistRestrict P hI h n V) ∘ (fun r ↦ r • eigensheaf.mk.{v} u hφ) =
      spaXRingSheafRestrict P hI h V := funext fun r ↦ by
    rw [Function.comp_apply, map_smulₛₗ, twistRestrict_apply, eigensheaf.coe_mk.{v}, hu1,
      smul_eq_mul, mul_one]
  rw [hcomp, funext (spaXRingSheafRestrict_apply P hI h V)]
  have := isIso_spaXPresheafRestrict P hI h hV
  -- by definition the sections of `spaXRingSheaf` are those of `spaXPresheaf`, and the function of
  -- a morphism of complete separated topological rings is that of its ring homomorphism
  exact ConcreteCategory.bijective_of_isIso (spaXPresheafRestrict P hI V)

end TauCeti.FarguesFontaine
