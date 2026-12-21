/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.AlternatingConst
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.Algebra.Homology.Ext.Projective.Resolution

/-!
# `Extⁿ` over the dual numbers is free of rank one in every degree

Let `k` be a commutative ring, let `A = k[ε]` be the dual numbers `k[ε]/(ε²)`, and let `S = A/(ε)`
be the residue module of `A` -- its residue field when `k` is a field -- viewed as an `A`-module
through the constant-term projection. The multiplications

```text
⋯ ⟶ A --ε--> A --ε--> A ⟶ S ⟶ 0
```

form a projective resolution of `S`, and every differential of `Hom_A(-, S)` applied to it is
zero, because `ε` annihilates `S`. Hence `Extⁿ_A(S, S) ≅ k` as a `k`-module, for **every** `n`.
The free and residue modules, quotient map, and finite-generation instance work over arbitrary
rings.

## Main definitions

* `TauCeti.dualNumberFree` and `TauCeti.dualNumberResidue`: the rank-one free module `A` and the
  residue module `S = A/(ε)`, as objects of `ModuleCat A`.
* `TauCeti.dualNumberProjectiveResolution`: the `ε`-periodic projective resolution of `S`, whose
  terms are identified with `A` by `TauCeti.dualNumberProjectiveResolutionXIso`.
* `TauCeti.extDualNumberResidueSuccEquiv`: the `k`-linear equivalence
  `Hom_A(A, S) ≃ₗ[k] Extⁿ⁺¹(S, S)` read off that resolution.
* `TauCeti.extDualNumberResidueEquiv`: the `k`-linear equivalence `Extⁿ(S, S) ≃ₗ[k] k`, for
  every `n`.
* `TauCeti.finrank_ext_dualNumberResidue`: over a commutative ring, every `Extⁿ(S, S)` has rank one.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Section 2.5 and Chapter 4.
-/

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TrivSqZeroExt DualNumber

open scoped ModuleCat.Algebra

public section

namespace TauCeti

universe u

section Ring

variable (k : Type u) [Ring k]

/-! ### The two modules -/

/-- The rank-one free module over the dual numbers `k[ε]`. -/
noncomputable abbrev dualNumberFree : ModuleCat.{u} (DualNumber k) :=
  ModuleCat.of _ (DualNumber k)

/-- The quotient `k[ε]/(ε)` of the dual numbers, as a `k[ε]`-module: the underlying `k`-module
is `k`, and `ε` acts by zero. When `k` is a field this is the residue field of `k[ε]`. -/
noncomputable abbrev dualNumberResidue : ModuleCat.{u} (DualNumber k) :=
  (ModuleCat.restrictScalars
    { toFun := TrivSqZeroExt.fst
      map_one' := TrivSqZeroExt.fst_one
      map_mul' := TrivSqZeroExt.fst_mul
      map_zero' := TrivSqZeroExt.fst_zero
      map_add' := TrivSqZeroExt.fst_add }).obj (ModuleCat.of k k)

/-- The quotient `k[ε]/(ε)` is `k` as a `k`-module. -/
noncomputable def dualNumberResidueEquiv : dualNumberResidue k ≃ₗ[k] k where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identification of `k[ε]/(ε)` with `k` is the identity on the underlying elements. -/
@[simp]
theorem dualNumberResidueEquiv_apply (x : dualNumberResidue k) :
    dualNumberResidueEquiv k x = x :=
  (rfl)

/-- The inverse identification of `k` with `k[ε]/(ε)` is also the identity on elements. -/
@[simp]
theorem dualNumberResidueEquiv_symm_apply (x : k) :
    (dualNumberResidueEquiv k).symm x = x :=
  (rfl)

/-- The `k[ε]`-action on `k[ε]/(ε)` is multiplication by the constant term. -/
-- This is a named rewrite lemma rather than a simp lemma: simp first reduces the restricted-scalar
-- action on its left-hand side.
theorem dualNumberResidueEquiv_smul (a : DualNumber k) (x : dualNumberResidue k) :
    dualNumberResidueEquiv k (a • x) = fst a * dualNumberResidueEquiv k x :=
  (rfl)

/-- `ε` annihilates `k[ε]/(ε)`. -/
-- Here too simp first reduces the restricted-scalar action, this time to the action of zero.
theorem eps_smul_dualNumberResidue (x : dualNumberResidue k) : (ε : DualNumber k) • x = 0 :=
  (dualNumberResidueEquiv k).injective (by
    rw [dualNumberResidueEquiv_smul, fst_eps, zero_mul, map_zero])

/-- The quotient map `k[ε] ↠ k[ε]/(ε)`. -/
noncomputable def dualNumberProj : dualNumberFree k ⟶ dualNumberResidue k :=
  ModuleCat.ofHom (X := dualNumberFree k) (Y := dualNumberResidue k)
    { toFun := TrivSqZeroExt.fst
      map_add' := fun _ _ => rfl
      map_smul' := TrivSqZeroExt.fst_mul }

/-- The quotient map is the constant-term map. -/
@[simp]
theorem dualNumberProj_apply (x : DualNumber k) :
    (dualNumberProj k).hom x = fst x :=
  (rfl)

/-- The quotient map kills exactly the dual numbers with vanishing constant term. -/
private theorem mem_ker_dualNumberProj_iff {x : DualNumber k} :
    x ∈ LinearMap.ker (dualNumberProj k).hom ↔ fst x = 0 := by
  rw [LinearMap.mem_ker, ← (dualNumberResidueEquiv k).map_eq_zero_iff,
    dualNumberResidueEquiv_apply, dualNumberProj_apply]

/-- The quotient map `k[ε] ↠ k[ε]/(ε)` is surjective. -/
theorem dualNumberProj_surjective : Function.Surjective (dualNumberProj k).hom := fun x => by
  obtain ⟨y, hy⟩ := TrivSqZeroExt.fst_surjective (R := k) (M := k) (dualNumberResidueEquiv k x)
  exact ⟨y, (dualNumberResidueEquiv k).injective (by rw [dualNumberProj_apply]; exact hy)⟩

/-- The residue module `k[ε]/(ε)` is a finitely generated `k[ε]`-module. -/
instance : Module.Finite (DualNumber k) (dualNumberResidue k) :=
  .of_surjective _ (dualNumberProj_surjective k)

/-- The quotient map `k[ε] ↠ k[ε]/(ε)` is an epimorphism; this is what makes precomposition
with it injective on `End(k[ε]/(ε))`. -/
instance epi_dualNumberProj : Epi (dualNumberProj k) :=
  (ModuleCat.epi_iff_surjective _).2 (dualNumberProj_surjective k)

end Ring

section CommRing

variable (k : Type u) [CommRing k]

/-! ### The periodic resolution -/

/-- Multiplication by `ε` on the rank-one free module. -/
noncomputable def dualNumberEpsSmul : dualNumberFree k ⟶ dualNumberFree k :=
  ModuleCat.ofHom (LinearMap.mulLeft (DualNumber k) (ε : DualNumber k))

/-- Multiplication by `ε` is left multiplication by `ε` as a linear map. -/
@[simp]
theorem dualNumberEpsSmul_hom :
    (dualNumberEpsSmul k).hom = LinearMap.mulLeft (DualNumber k) (ε : DualNumber k) :=
  (rfl)

/-- `ε² = 0`, so multiplication by `ε` squares to zero. -/
@[simp]
theorem dualNumberEpsSmul_comp_dualNumberEpsSmul_eq_zero :
    dualNumberEpsSmul k ≫ dualNumberEpsSmul k = 0 :=
  ModuleCat.hom_ext (by
    simp [dualNumberEpsSmul, ← LinearMap.mulLeft_mul])

private theorem dualNumberEpsSmul_comp_apply (f : dualNumberFree k ⟶ dualNumberResidue k)
    (x : dualNumberFree k) :
    ((dualNumberEpsSmul k ≫ f).hom) x = (ε : DualNumber k) • f.hom x := by
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, dualNumberEpsSmul_hom,
    LinearMap.mulLeft_apply, ← smul_eq_mul, map_smul]

/-- Every map from the free module to `k[ε]/(ε)` kills multiplication by `ε`: this is
the statement that `Hom_A(-, S)` turns the periodic resolution into a complex with zero
differentials. -/
@[simp]
theorem dualNumberEpsSmul_comp_eq_zero (f : dualNumberFree k ⟶ dualNumberResidue k) :
    dualNumberEpsSmul k ≫ f = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x =>
    (dualNumberEpsSmul_comp_apply k f x).trans (eps_smul_dualNumberResidue k (f.hom x)))

/-- The image of multiplication by `ε` is the set of dual numbers with vanishing constant term.
This is `DualNumber.fst_eq_zero_iff_eps_dvd` read as a statement about a linear map. -/
private theorem mem_range_dualNumberEpsSmul_iff {x : DualNumber k} :
    x ∈ LinearMap.range (dualNumberEpsSmul k).hom ↔ fst x = 0 := by
  rw [fst_eq_zero_iff_eps_dvd]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩

/-- Multiplication by `ε` is annihilated exactly by the dual numbers with vanishing constant
term. -/
private theorem mem_ker_dualNumberEpsSmul_iff {x : DualNumber k} :
    x ∈ LinearMap.ker (dualNumberEpsSmul k).hom ↔ fst x = 0 := by
  rw [LinearMap.mem_ker, dualNumberEpsSmul_hom, LinearMap.mulLeft_apply]
  constructor
  · intro hx
    simpa [TrivSqZeroExt.snd_mul] using congrArg TrivSqZeroExt.snd hx
  · intro hx
    obtain ⟨y, rfl⟩ := fst_eq_zero_iff_eps_dvd.1 hx
    rw [← mul_assoc, eps_mul_eps, zero_mul]

/-- Exactness of the periodic complex away from degree zero. -/
private theorem range_dualNumberEpsSmul_eq_ker :
    LinearMap.range (dualNumberEpsSmul k).hom = LinearMap.ker (dualNumberEpsSmul k).hom :=
  SetLike.ext fun _ ↦
    (mem_range_dualNumberEpsSmul_iff k).trans (mem_ker_dualNumberEpsSmul_iff k).symm

/-- Exactness of the augmented periodic complex in degree zero. -/
private theorem range_dualNumberEpsSmul_eq_ker_proj :
    LinearMap.range (dualNumberEpsSmul k).hom = LinearMap.ker (dualNumberProj k).hom :=
  SetLike.ext fun _ ↦
    (mem_range_dualNumberEpsSmul_iff k).trans (mem_ker_dualNumberProj_iff k).symm

section Field

variable (F : Type u) [Field F]

/-- The kernel of the quotient map `F[ε] ↠ F[ε]/(ε)` is the maximal ideal of `F[ε]`. -/
@[simp]
theorem ker_dualNumberProj :
    LinearMap.ker (dualNumberProj F).hom = IsLocalRing.maximalIdeal (DualNumber F) := by
  have hmax : (RingHom.ker (fstHom F F F : DualNumber F →+* F)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun x ↦ ⟨inl x, fst_inl F x⟩
  rw [← IsLocalRing.eq_maximalIdeal hmax]
  ext x
  rw [LinearMap.mem_ker, RingHom.mem_ker, dualNumberProj_apply, RingHom.coe_coe, fstHom_apply]
  -- the zero of `F[ε]/(ε)` is the zero of `F` only up to unfolding the restriction of scalars
  exact Iff.rfl

/-- The quotient of `F[ε]` by its maximal ideal is the residue module `F[ε]/(ε)`. -/
private noncomputable def quotMaximalIdealEquivDualNumberResidue :
    (DualNumber F ⧸ IsLocalRing.maximalIdeal (DualNumber F)) ≃ₗ[DualNumber F]
      dualNumberResidue F :=
  (Submodule.quotEquivOfEq _ _ (ker_dualNumberProj F).symm).trans
    ((dualNumberProj F).hom.quotKerEquivOfSurjective (dualNumberProj_surjective F))

/-- The residue module `F[ε]/(ε)` is a simple `F[ε]`-module. -/
instance : IsSimpleModule (DualNumber F) (dualNumberResidue F) :=
  isSimpleModule_iff_quot_maximal.mpr ⟨_, IsLocalRing.maximalIdeal.isMaximal _,
    ⟨(quotMaximalIdealEquivDualNumberResidue F).symm⟩⟩

end Field

/-- The `ε`-periodic complex `⋯ ⟶ A --ε--> A --ε--> A` of free modules over the dual numbers. -/
private noncomputable def dualNumberComplex : ChainComplex (ModuleCat.{u} (DualNumber k)) ℕ :=
  HomologicalComplex.alternatingConst (dualNumberFree k)
    (φ := dualNumberEpsSmul k) (ψ := dualNumberEpsSmul k)
    (dualNumberEpsSmul_comp_dualNumberEpsSmul_eq_zero k)
    (dualNumberEpsSmul_comp_dualNumberEpsSmul_eq_zero k)
    fun _ _ => ComplexShape.down_nat_odd_add

/-- Every differential of the periodic complex is multiplication by `ε`. -/
private theorem dualNumberComplex_d (n : ℕ) :
    (dualNumberComplex k).d (n + 1) n = dualNumberEpsSmul k := by
  simp only [dualNumberComplex, HomologicalComplex.alternatingConst_d]
  split_ifs with h1 h2 <;> first | rfl | exact absurd rfl h1

/-- The augmentation of the periodic complex by the residue module. -/
private noncomputable def dualNumberComplexπ :
    dualNumberComplex k ⟶ (ChainComplex.single₀ (ModuleCat.{u} (DualNumber k))).obj
      (dualNumberResidue k) :=
  ((dualNumberComplex k).toSingle₀Equiv (dualNumberResidue k)).symm
    ⟨dualNumberProj k, by
      rw [dualNumberComplex_d]; exact dualNumberEpsSmul_comp_eq_zero k (dualNumberProj k)⟩

/-- The augmentation is the quotient map in degree zero. -/
private theorem dualNumberComplexπ_f_zero : (dualNumberComplexπ k).f 0 = dualNumberProj k :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The `ε`-periodic projective resolution `⋯ ⟶ A --ε--> A --ε--> A ⟶ S ⟶ 0` of `k[ε]/(ε)`. -/
noncomputable def dualNumberProjectiveResolution :
    ProjectiveResolution (dualNumberResidue k) where
  complex := dualNumberComplex k
  projective _ := inferInstanceAs (Projective (dualNumberFree k))
  π := dualNumberComplexπ k
  quasiIso := by
    constructor
    intro m
    induction m with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      refine ⟨?_, ?_⟩
      · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        simpa [dualNumberComplex_d, dualNumberComplexπ_f_zero] using!
          range_dualNumberEpsSmul_eq_ker_proj k
      · rw [ModuleCat.epi_iff_surjective]
        exact dualNumberProj_surjective k
    | succ m _ =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff_range_eq_ker]
      simpa [dualNumberComplex_d] using! range_dualNumberEpsSmul_eq_ker k

/-- Every term of the periodic resolution is the rank-one free module `A`. -/
noncomputable def dualNumberProjectiveResolutionXIso (n : ℕ) :
    (dualNumberProjectiveResolution k).complex.X n ≅ dualNumberFree k :=
  Iso.refl _

/-- Every differential of the periodic resolution is multiplication by `ε`, read through
`TauCeti.dualNumberProjectiveResolutionXIso`. -/
@[simp]
theorem dualNumberProjectiveResolution_complex_d (n : ℕ) :
    (dualNumberProjectiveResolution k).complex.d (n + 1) n =
      (dualNumberProjectiveResolutionXIso k (n + 1)).hom ≫ dualNumberEpsSmul k ≫
        (dualNumberProjectiveResolutionXIso k n).inv :=
  -- the two isomorphisms are identities, so the right-hand side is the differential itself
  dualNumberComplex_d k n

/-- The augmentation of the periodic resolution is the quotient map `k[ε] ↠ k[ε]/(ε)`, read
through `TauCeti.dualNumberProjectiveResolutionXIso`. -/
@[simp]
theorem dualNumberProjectiveResolution_π_f_zero :
    (dualNumberProjectiveResolutionXIso k 0).inv ≫ (dualNumberProjectiveResolution k).π.f 0 =
      dualNumberProj k :=
  -- the isomorphism is an identity, so the left-hand side is the augmentation itself
  dualNumberComplexπ_f_zero k

/-- Every differential of the periodic resolution dies against the residue module. -/
@[simp]
theorem dualNumberProjectiveResolution_comp_eq_zero (p q : ℕ)
    (f : (dualNumberProjectiveResolution k).complex.X q ⟶ dualNumberResidue k) :
    (dualNumberProjectiveResolution k).complex.d p q ≫ f = 0 := by
  by_cases h : (ComplexShape.down ℕ).Rel p q
  · obtain rfl : p = q + 1 := (by simpa using h : q + 1 = p).symm
    rw [dualNumberProjectiveResolution_complex_d, Category.assoc, Category.assoc,
      dualNumberEpsSmul_comp_eq_zero, comp_zero]
  · rw [(dualNumberProjectiveResolution k).complex.shape p q h, zero_comp]

/-! ### The `Hom` spaces -/

/-- `Hom_A(A, S)` is isomorphic to `k` as a `k`-module, by evaluation at `1`. -/
noncomputable def homDualNumberFreeEquiv :
    (dualNumberFree k ⟶ dualNumberResidue k) ≃ₗ[k] k :=
  ModuleCat.homLinearEquiv ≪≫ₗ LinearMap.ringLmapEquivSelf (DualNumber k) k _ ≪≫ₗ
    dualNumberResidueEquiv k

/-- Evaluation at `1`, read through `TauCeti.dualNumberResidueEquiv`, is what the composite does. -/
@[simp]
theorem homDualNumberFreeEquiv_apply (f : dualNumberFree k ⟶ dualNumberResidue k) :
    homDualNumberFreeEquiv k f = dualNumberResidueEquiv k (f.hom 1) :=
  (rfl)

private theorem homDualNumberFreeEquiv_dualNumberProj :
    homDualNumberFreeEquiv k (dualNumberProj k) = 1 := by
  rw [homDualNumberFreeEquiv_apply, dualNumberResidueEquiv_apply, dualNumberProj_apply, fst_one]

/-- `End_A(S)` is isomorphic to `k` as a `k`-module. -/
noncomputable def homDualNumberResidueEquiv :
    (dualNumberResidue k ⟶ dualNumberResidue k) ≃ₗ[k] k :=
  LinearEquiv.ofBijective ((homDualNumberFreeEquiv k).toLinearMap ∘ₗ
      Linear.leftComp k (dualNumberResidue k) (dualNumberProj k))
    ⟨fun g g' h => (cancel_epi (dualNumberProj k)).1
        ((homDualNumberFreeEquiv k).injective h),
      fun c => ⟨c • 𝟙 (dualNumberResidue k), by
        simp only [LinearMap.comp_apply, Linear.leftComp_apply, Category.comp_id,
          LinearEquiv.coe_toLinearMap, map_smul, homDualNumberFreeEquiv_dualNumberProj, smul_eq_mul,
          mul_one]⟩⟩

/-- `TauCeti.homDualNumberResidueEquiv` reads an endomorphism of `S` off its value on the class
of `1`, through `TauCeti.dualNumberResidueEquiv`: precomposing with `A ↠ S` and evaluating at `1`
is the same data as evaluating at the class of `1`. -/
@[simp]
theorem homDualNumberResidueEquiv_apply (f : dualNumberResidue k ⟶ dualNumberResidue k) :
    homDualNumberResidueEquiv k f =
      dualNumberResidueEquiv k (f.hom ((dualNumberProj k).hom 1)) :=
  (rfl)

/-- The inclusion `k[ε]/(ε) ⟶ k[ε]`, `x ↦ x ε`, onto the ideal generated by `ε`. -/
noncomputable def dualNumberResidueToFree :
    dualNumberResidue k →ₗ[DualNumber k] DualNumber k where
  toFun x := inr (dualNumberResidueEquiv k x)
  map_add' _ _ := by rw [map_add, inr_add]
  map_smul' a x := by
    rw [dualNumberResidueEquiv_smul]
    ext <;> simp [-dualNumberResidueEquiv_apply, mul_comm]

/-- The inclusion sends a residue class to its multiple of `ε`. -/
@[simp]
theorem dualNumberResidueToFree_apply (x : dualNumberResidue k) :
    dualNumberResidueToFree k x = inr (dualNumberResidueEquiv k x) :=
  (rfl)

/-- The inclusion of the residue module into the dual numbers is injective. -/
theorem dualNumberResidueToFree_injective :
    Function.Injective (dualNumberResidueToFree k) :=
  fun x y h ↦ (dualNumberResidueEquiv k).injective <| inr_injective <| by
    rwa [dualNumberResidueToFree_apply, dualNumberResidueToFree_apply] at h

/-- The sequence `0 ⟶ k[ε]/(ε) --ε--> k[ε] ⟶ k[ε]/(ε) ⟶ 0` is exact in the middle. -/
theorem exact_dualNumberResidueToFree_dualNumberProj :
    Function.Exact (dualNumberResidueToFree k) (dualNumberProj k).hom := fun y ↦ by
  rw [← LinearMap.mem_ker, mem_ker_dualNumberProj_iff]
  refine ⟨fun hy ↦ ⟨(dualNumberResidueEquiv k).symm (snd y), ?_⟩, ?_⟩
  · rw [dualNumberResidueToFree_apply, LinearEquiv.apply_symm_apply]
    exact ext (by rw [fst_inr, hy]) (snd_inr k _)
  · rintro ⟨x, rfl⟩
    rw [dualNumberResidueToFree_apply, fst_inr]

/-- A linear map from the residue module to the dual numbers takes values in `ε k[ε]`. -/
theorem fst_homDualNumberResidue_eq_zero
    (f : dualNumberResidue k →ₗ[DualNumber k] DualNumber k) (x : dualNumberResidue k) :
    (f x).fst = 0 := by
  have h : DualNumber.eps * f x = 0 := by
    rw [← smul_eq_mul, ← map_smul, eps_smul_dualNumberResidue, map_zero]
  simpa using congrArg TrivSqZeroExt.snd h

/-- `Hom_A(S, A)` is isomorphic to `k` as a `k`-module: a map is read off from the coefficient
of `ε` in the image of the residue class of `1`. -/
noncomputable def homDualNumberResidueToFreeEquiv :
    (dualNumberResidue k ⟶ dualNumberFree k) ≃ₗ[k] k :=
  LinearEquiv.ofBijective
    { toFun := fun f ↦ (f.hom ((dualNumberProj k).hom 1) : DualNumber k).snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } <| by
    constructor
    · intro f g hfg
      apply (cancel_epi (dualNumberProj k)).1
      apply (ModuleCat.homSelfLinearEquiv k (dualNumberFree k)).injective
      rw [ModuleCat.homSelfLinearEquiv_apply, ModuleCat.homSelfLinearEquiv_apply]
      exact TrivSqZeroExt.ext
        ((fst_homDualNumberResidue_eq_zero k f.hom _).trans
          (fst_homDualNumberResidue_eq_zero k g.hom _).symm) hfg
    · intro c
      refine ⟨ModuleCat.ofHom (X := dualNumberResidue k) (Y := dualNumberFree k)
        ((inl c : DualNumber k) • dualNumberResidueToFree k), ?_⟩
      have hone : dualNumberResidueEquiv k ((dualNumberProj k).hom 1) = 1 :=
        (dualNumberResidueEquiv_apply k _).trans <|
          Eq.trans (dualNumberProj_apply k (1 : DualNumber k)) (fst_one (R := k))
      -- Evaluation followed by `snd` extracts the coefficient used to construct the map.
      change (((inl c : DualNumber k) • dualNumberResidueToFree k)
        ((dualNumberProj k).hom 1) : DualNumber k).snd = c
      rw [LinearMap.smul_apply, dualNumberResidueToFree_apply, hone]
      simp

/-- The equivalence takes the coefficient of `ε` in the image of the residue class of `1`. -/
@[simp]
theorem homDualNumberResidueToFreeEquiv_apply (f : dualNumberResidue k ⟶ dualNumberFree k) :
    homDualNumberResidueToFreeEquiv k f =
      (f.hom ((dualNumberProj k).hom 1) : DualNumber k).snd :=
  (rfl)

/-! ### The `Ext` groups -/

/-- In every positive degree the periodic resolution identifies `Extⁿ⁺¹_A(S, S)` with the
`Hom`-space `Hom_A(A, S)`: no cocycle condition and no coboundary survives. -/
noncomputable def extDualNumberResidueSuccEquiv (n : ℕ) :
    (dualNumberFree k ⟶ dualNumberResidue k) ≃ₗ[k]
      Ext.{u} (dualNumberResidue k) (dualNumberResidue k) (n + 1) :=
  (Linear.homCongr k (dualNumberProjectiveResolutionXIso k (n + 1))
        (Iso.refl (dualNumberResidue k))).symm.trans
    ((dualNumberProjectiveResolution k).extLinearEquiv n
      (dualNumberProjectiveResolution_comp_eq_zero k _ _)
      (dualNumberProjectiveResolution_comp_eq_zero k _ _))

/-- The class attached to `f : A ⟶ S` is the one `CategoryTheory.ProjectiveResolution.extMk`
builds out of `f`, transported to the degree `n + 1` term of the resolution. -/
@[simp]
theorem extDualNumberResidueSuccEquiv_apply (n : ℕ)
    (f : dualNumberFree k ⟶ dualNumberResidue k) :
    extDualNumberResidueSuccEquiv k n f =
      (dualNumberProjectiveResolution k).extMk
        ((dualNumberProjectiveResolutionXIso k (n + 1)).hom ≫ f) (n + 2) rfl
        (dualNumberProjectiveResolution_comp_eq_zero k _ _ _) := by
  simp only [extDualNumberResidueSuccEquiv, LinearEquiv.trans_apply,
    Linear.homCongr_symm_apply, Iso.refl_inv, Category.comp_id,
    ProjectiveResolution.extLinearEquiv_apply]

/-- **`Extⁿ_A(S, S) ≅ k` for every `n`**, where `A = k[ε]` is the ring of dual numbers and
`S = A/(ε)`: the periodic resolution of `S` has zero `Hom(-, S)`-differentials. -/
noncomputable def extDualNumberResidueEquiv :
    ∀ n : ℕ, Ext.{u} (dualNumberResidue k) (dualNumberResidue k) n ≃ₗ[k] k
  | 0 => Ext.linearEquiv₀.trans (homDualNumberResidueEquiv k)
  | (n + 1) => (extDualNumberResidueSuccEquiv k n).symm.trans (homDualNumberFreeEquiv k)

/-- In degree `0` the equivalence is the identification `Ext⁰(S, S) ≅ End_A(S) ≅ k`. -/
@[simp]
theorem extDualNumberResidueEquiv_zero
    (α : Ext.{u} (dualNumberResidue k) (dualNumberResidue k) 0) :
    extDualNumberResidueEquiv k 0 α =
      homDualNumberResidueEquiv k (Ext.linearEquiv₀ (R := k) α) := by
  rw [extDualNumberResidueEquiv, LinearEquiv.trans_apply]

/-- In positive degree the equivalence reads a class off the cocycle representing it, through
`TauCeti.homDualNumberFreeEquiv`. -/
@[simp]
theorem extDualNumberResidueEquiv_succ (n : ℕ)
    (α : Ext.{u} (dualNumberResidue k) (dualNumberResidue k) (n + 1)) :
    extDualNumberResidueEquiv k (n + 1) α =
      homDualNumberFreeEquiv k ((extDualNumberResidueSuccEquiv k n).symm α) := by
  rw [extDualNumberResidueEquiv, LinearEquiv.trans_apply]

/-- Over a commutative ring `k`, every `Extⁿ(S, S)` of the residue module `S = k` of `k[ε]` has
rank one. -/
@[simp]
theorem finrank_ext_dualNumberResidue {k : Type u} [CommRing k] (n : ℕ) :
    Module.finrank k (Ext.{u} (dualNumberResidue k) (dualNumberResidue k) n) = 1 := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · exact Module.finrank_subsingleton
  · rw [(extDualNumberResidueEquiv k n).finrank_eq, Module.finrank_self]

end CommRing

end TauCeti
