/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.Algebra.Category.FiniteIsocrystal.Induction
public import TauCeti.Algebra.Category.FiniteIsocrystal.RestrictScalars

/-!
# Coefficient extension and induction of finite isocrystals

Let `L'/L` be a finite field extension with automorphisms `σ'` and `σ` such that `σ'` restricts to
`σ ^ f` on `L`. A finite isocrystal `(D, Φ)` over `(L, σ)` gives the finite isocrystal
`(L' ⊗[L] D, σ' ⊗ Φ ^ f)` over `(L', σ')`, its *coefficient pull*. In the other direction, a finite
isocrystal over `(L', σ')` can be restricted to `(L, σ ^ f)` and then induced cyclically to
`(L, σ)`; this is its *coefficient induction*. Coefficient induction is right adjoint to coefficient
pull if `f > 0`, and it is also left adjoint to it if in addition `L'/L` is separable.

The motivating case is a finite extension `E'/E` of nonarchimedean local fields with residue degree
`f` and ramification index `e`. Let `L` and `L'` be the completions of the maximal unramified
extensions of `E` and `E'`, with the arithmetic Frobenii `σ` and `σ'`. Then `σ'` restricts to
`σ ^ f` and `L'/L` is totally ramified of degree `e`. The two functors are the coefficient
extension and the induction of isocrystals along `E'/E`. With `n = e * f = [E' : E]`, pull preserves
the rank and multiplies slopes by `n`, and induction multiplies the rank by `n` and divides slopes
by `n`. This file works with the pair `L'/L` and does not construct it from `E'/E`.

Both functors and both adjunctions are composites of the ones for the two extreme cases: the pull
and cyclic induction along `σ ^ f` (`TauCeti.FiniteIsocrystal.pull`, `TauCeti.FiniteIsocrystal.ind`)
and the extension and restriction of scalars along `L'/L`
(`TauCeti.FiniteIsocrystal.extendScalars`, `TauCeti.FiniteIsocrystal.restrictScalars`). The second
adjunction uses the trace form of `L'/L` and does not divide by a degree. In particular it holds if
the characteristic of `L` divides `f * [L' : L]`, and then the composite `D ⟶ D` of the unit of the
first adjunction and the counit of the second is zero.

## Main definitions

* `TauCeti.FiniteIsocrystal.coeffPull`: the functor `(D, Φ) ↦ (L' ⊗[L] D, σ' ⊗ Φ ^ f)`.
* `TauCeti.FiniteIsocrystal.coeffInd`: restriction of scalars to `L`, followed by cyclic induction.
* `TauCeti.FiniteIsocrystal.coeffPullIndAdjunction`: pull is left adjoint to induction.
* `TauCeti.FiniteIsocrystal.coeffIndPullAdjunction`: induction is left adjoint to pull if `L'/L` is
  separable.
* `TauCeti.FiniteIsocrystal.coeffPullId` and `TauCeti.FiniteIsocrystal.coeffIndId`: for `L' = L` and
  `f = 1` both functors are isomorphic to the identity.

## Main results

* `TauCeti.FiniteIsocrystal.finrank_coeffPull` and `TauCeti.FiniteIsocrystal.finrank_coeffInd`:
  pull preserves the rank and induction multiplies it by `f * [L' : L]`.
* `TauCeti.FiniteIsocrystal.hasNewtonSlopes_coeffPull` and
  `TauCeti.FiniteIsocrystal.hasNewtonSlopes_coeffInd`: pull multiplies Newton slopes by `e * f`, and
  induction divides them by `e * f` and repeats each of them `f * [L' : L]` times.
* `TauCeti.FiniteIsocrystal.coeffPullIndAdjunction_unit_app_comp_coeffIndPullAdjunction_counit_app`:
  the composite `D ⟶ ind (pull D) ⟶ D` is multiplication by `f * [L' : L]`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, after Proposition 8.2.8.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), proof of Theorem 13.5.7.
-/

public noncomputable section

open CategoryTheory Function TensorProduct

universe u v w

namespace TauCeti.FiniteIsocrystal

section Functor

variable {E E' L : Type*} {L' : Type v} [CommRing E] [CommRing E'] [Field L] [Field L']
  [Algebra E L] [Algebra E' L'] [Algebra L L'] {σ : L ≃ₐ[E] L} {σ' : L' ≃ₐ[E'] L'} {f : ℕ}
  (hσ : ∀ a, σ' (algebraMap L L' a) = algebraMap L L' ((σ ^ f) a))

/-! ### The functors -/

/-- The **coefficient pull** of finite isocrystals along an extension `L'/L` and an automorphism
`σ'` of `L'` that restricts to `σ ^ f`: it sends `(D, Φ)` to `(L' ⊗[L] D, σ' ⊗ Φ ^ f)`. -/
abbrev coeffPull : FiniteIsocrystal.{w} σ ⥤ FiniteIsocrystal.{max v w} σ' :=
  pull (σ.toRingHom_pow f) ⋙ extendScalars hσ

/-- The Frobenius of the coefficient pull is `σ' ⊗ Φ ^ f`. -/
theorem coeffPull_obj_frobenius_tmul (D : FiniteIsocrystal.{w} σ) (a : L') (x : D) :
    ((coeffPull hσ).obj D).frobenius (a ⊗ₜ[L] x) = σ' a ⊗ₜ[L] D.frobenius^[f] x :=
  (extendScalars_obj_frobenius_tmul hσ ((pull (σ.toRingHom_pow f)).obj D) a x).trans
    (congrArg (σ' a ⊗ₜ[L] ·) (pull_obj_frobenius (σ.toRingHom_pow f) D x))

/-- **Coefficient pull preserves the rank.** -/
theorem finrank_coeffPull (D : FiniteIsocrystal.{w} σ) :
    Module.finrank L' ((coeffPull hσ).obj D) = Module.finrank L D :=
  (finrank_extendScalars hσ _).trans (finrank_pull (σ.toRingHom_pow f) D)

variable [FiniteDimensional L L']

/-- The **coefficient induction** of finite isocrystals along a finite extension `L'/L` and an
automorphism `σ'` of `L'` that restricts to `σ ^ f`: the scalars are restricted to `L`, which gives
a finite isocrystal over `(L, σ ^ f)`, and the result is induced cyclically to `(L, σ)`. -/
abbrev coeffInd : FiniteIsocrystal.{u} σ' ⥤ FiniteIsocrystal.{u} σ :=
  restrictScalars hσ ⋙ ind (σ.toRingHom_pow f)

/-- **Coefficient induction multiplies the rank by `f * [L' : L]`.** -/
theorem finrank_coeffInd (D' : FiniteIsocrystal.{u} σ') :
    Module.finrank L ((coeffInd hσ).obj D') =
      f * Module.finrank L L' * Module.finrank L' D' := by
  rw [Functor.comp_obj, finrank_ind, finrank_restrictScalars, mul_assoc]

/-! ### Newton slopes -/

variable {ι : Type*} {π : L} {ϖ u : L'} {e : ℕ} {s : ι → ℚ}

omit [FiniteDimensional L L'] in
/-- **Coefficient pull multiplies Newton slopes by `e * f`** when the parameter changes from `π` to
`ϖ` with `π = u * ϖ ^ e`. The hypothesis `hu` says that the factor `u` can be removed by rescaling
a basis, as in `TauCeti.FiniteIsocrystal.hasNewtonSlopes_extendScalars_of_eq_mul_pow`. -/
theorem hasNewtonSlopes_coeffPull {D : FiniteIsocrystal.{w} σ} (h : D.frobenius.HasNewtonSlopes π s)
    (hσπ : σ π = π) (hπ : algebraMap L L' π = u * ϖ ^ e)
    (hu : ∀ n : ℕ, 0 < n → ∃ z : L', z ≠ 0 ∧ σ'^[n] z = u * z) :
    ((coeffPull hσ).obj D).frobenius.HasNewtonSlopes ϖ fun i => e * f * s i := by
  simp only [mul_assoc]
  exact hasNewtonSlopes_extendScalars_of_eq_mul_pow hσ (hasNewtonSlopes_pull _ hσπ h) hπ hu

/-- **Coefficient induction divides Newton slopes by `e * f`** when the parameter changes from `ϖ`
to `π` with `π = u * ϖ ^ e`, and repeats each of them `f * [L' : L]` times. The hypothesis `hper`
holds if `L'` is generated over `L` by elements which are periodic under `σ'`, for example by a
uniformizer fixed by `σ'` if `L'/L` is totally ramified, see
`RingHom.span_periodicPts_eq_top_of_adjoin_eq_top`. -/
theorem hasNewtonSlopes_coeffInd {D' : FiniteIsocrystal.{u} σ'}
    (h : D'.frobenius.HasNewtonSlopes ϖ s) (hper : Submodule.span L (periodicPts σ') = ⊤)
    (hσπ : σ π = π) (hσϖ : σ' ϖ = ϖ) (he : e ≠ 0) (hπ : algebraMap L L' π = u * ϖ ^ e)
    (hu : ∀ n : ℕ, 0 < n → ∃ z : L', z ≠ 0 ∧ σ'^[n] z = u * z) :
    ((coeffInd hσ).obj D').frobenius.HasNewtonSlopes π
      fun p : Fin f × Fin (Module.finrank L L') × ι => s p.2.2 / (e * f) := by
  simp only [← div_div]
  exact hasNewtonSlopes_ind (σ.toRingHom_pow f) hσπ
    (hasNewtonSlopes_restrictScalars_of_eq_mul_pow hσ hper h hσϖ he hπ hu)

/-! ### The adjunctions -/

variable [NeZero f]

/-- **Coefficient pull is left adjoint to coefficient induction.** A morphism `g : pull D ⟶ D'`
corresponds to the morphism `D ⟶ ind D'` whose copy of index `i` is `x ↦ g (1 ⊗ Φ⁻ⁱ x)`. -/
def coeffPullIndAdjunction : coeffPull.{v, max v w} hσ ⊣ coeffInd.{max v w} hσ :=
  (pullIndAdjunction (σ.toRingHom_pow f)).comp (extendRestrictScalarsAdj.{v, w} hσ)

/-- The copy of index `i` of the morphism `D ⟶ ind D'` that corresponds to `g : pull D ⟶ D'` is
`x ↦ g (1 ⊗ Φ⁻ⁱ x)`. -/
theorem coeffPullIndAdjunction_homEquiv_apply_hom_apply {D : FiniteIsocrystal.{max v w} σ}
    {D' : FiniteIsocrystal.{max v w} σ'} (g : (coeffPull hσ).obj D ⟶ D') (x : D) (i : Fin f) :
    DFunLike.coe (F := IndSpace σ f D') (((coeffPullIndAdjunction hσ).homEquiv D D' g).hom x) i =
      g.hom ((1 : L') ⊗ₜ[L] D.frobeniusEquiv.symm^[i] x) := by
  rw [coeffPullIndAdjunction, Adjunction.comp_homEquiv]
  refine (pullIndAdjunction_homEquiv_apply (σ.toRingHom_pow f)
    ((extendRestrictScalarsAdj hσ).homEquiv ((pull (σ.toRingHom_pow f)).obj D) D' g) x i).trans ?_
  exact extendRestrictScalarsAdj_homEquiv_apply_hom_apply hσ g _

/-- The morphism `pull D ⟶ D'` that corresponds to `h : D ⟶ ind D'` sends `a ⊗ x` to `a` times the
copy of index `0` of `h x`. -/
theorem coeffPullIndAdjunction_homEquiv_symm_apply_hom_tmul {D : FiniteIsocrystal.{max v w} σ}
    {D' : FiniteIsocrystal.{max v w} σ'} (h : D ⟶ (coeffInd hσ).obj D') (a : L') (x : D) :
    (((coeffPullIndAdjunction hσ).homEquiv D D').symm h).hom (a ⊗ₜ[L] x : L' ⊗[L] D) =
      a • (DFunLike.coe (F := IndSpace σ f D') (h.hom x) 0 : D') := by
  rw [coeffPullIndAdjunction, Adjunction.comp_homEquiv]
  refine (extendRestrictScalarsAdj_homEquiv_symm_apply_hom_tmul hσ
    (((pullIndAdjunction (σ.toRingHom_pow f)).homEquiv D ((restrictScalars hσ).obj D')).symm h)
      a x).trans ?_
  exact congrArg (fun y : D' => a • y) (pullIndAdjunction_homEquiv_symm_apply _ h x)

variable [Algebra.IsSeparable L L']

/-- **Coefficient induction is left adjoint to coefficient pull**, for a finite separable extension
`L'/L`. The counit sends `a ⊗ x` in the copy of index `i` of `ind (pull D)` to `Φ ^ i (Tr a • x)`.
The degree `f * [L' : L]` may be divisible by the characteristic. -/
def coeffIndPullAdjunction : coeffInd.{max v w} hσ ⊣ coeffPull.{v, max v w} hσ :=
  (restrictExtendScalarsTraceAdj.{v, w} hσ).comp (indPullAdjunction (σ.toRingHom_pow f))

/-- The morphism `D' ⟶ pull D` that corresponds to `h : ind D' ⟶ D` sends `y` to the sum of the
`b' j ⊗ h (b j • y)` with `b j • y` in the copy of index `0`, for any basis `b` of `L'/L` with
trace-dual basis `b'`. -/
theorem coeffIndPullAdjunction_homEquiv_apply_hom_apply {D' : FiniteIsocrystal.{max v w} σ'}
    {D : FiniteIsocrystal.{max v w} σ} (h : (coeffInd hσ).obj D' ⟶ D) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (b : Module.Basis κ L L') (y : D') :
    (((coeffIndPullAdjunction hσ).homEquiv D' D) h).hom y =
      ∑ j, b.traceDual j ⊗ₜ[L] h.hom (IndSpace.single 0 (b j • y)) := by
  rw [coeffIndPullAdjunction, Adjunction.comp_homEquiv]
  refine (restrictExtendScalarsTraceAdj_homEquiv_apply_hom_apply hσ
    ((indPullAdjunction (σ.toRingHom_pow f)).homEquiv ((restrictScalars hσ).obj D') D h)
      b y).trans ?_
  exact Finset.sum_congr rfl fun j _ => congrArg (b.traceDual j ⊗ₜ[L] ·)
    (indPullAdjunction_homEquiv_apply (σ.toRingHom_pow f) h (b j • y))

/-- The counit `ind (pull D) ⟶ D` sends `a ⊗ x` in the copy of index `i` to `Φ ^ i (Tr a • x)`. -/
theorem coeffIndPullAdjunction_counit_app_hom_single_tmul (D : FiniteIsocrystal.{max v w} σ)
    (i : Fin f) (a : L') (x : D) :
    ((coeffIndPullAdjunction hσ).counit.app D).hom (IndSpace.single i (a ⊗ₜ[L] x : L' ⊗[L] D)) =
      D.frobenius^[i] (Algebra.trace L L' a • x) := by
  rw [coeffIndPullAdjunction, Adjunction.comp_counit_app]
  refine (congrArg ((indPullAdjunction (σ.toRingHom_pow f)).counit.app D).hom
    (IndSpace.map_single _ i _)).trans ?_
  refine (indPullAdjunction_counit_app_hom_single (σ.toRingHom_pow f) D i _).trans ?_
  exact congrArg D.frobenius^[i] (restrictExtendScalarsTraceAdj_counit_app_hom_tmul hσ
    ((pull (σ.toRingHom_pow f)).obj D) a x)

/-- The unit `D ⟶ ind (pull D)` followed by the counit `ind (pull D) ⟶ D` is multiplication by
`f * [L' : L]`. -/
theorem coeffPullIndAdjunction_unit_app_comp_coeffIndPullAdjunction_counit_app
    (D : FiniteIsocrystal.{max v w} σ) :
    (coeffPullIndAdjunction hσ).unit.app D ≫ (coeffIndPullAdjunction hσ).counit.app D =
      (f * Module.finrank L L') • 𝟙 D := by
  rw [coeffPullIndAdjunction, coeffIndPullAdjunction, Adjunction.comp_unit_app,
    Adjunction.comp_counit_app, Category.assoc, ← Functor.map_comp_assoc,
    extendRestrictScalarsAdj_unit_app_comp_restrictExtendScalarsTraceAdj_counit_app]
  -- The scalar `[L' : L]` comes out of the induction and of the composition.
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Category.id_comp,
    Preadditive.comp_nsmul]
  rw [pullIndAdjunction_unit_app_comp_indPullAdjunction_counit_app, smul_smul, mul_comm]

end Functor

/-! ### The trivial extension -/

section Id

variable {E : Type*} {L : Type v} [CommRing E] [Field L] [Algebra E L] (σ : L ≃ₐ[E] L)

private theorem lid_coeffPull_frobenius (D : FiniteIsocrystal.{w} σ) (x : L ⊗[L] D) :
    TensorProduct.lid L D (((coeffPull (σ := σ) (σ' := σ) (f := 1)
      (fun _ => by simp)).obj D).frobenius x) =
        D.frobenius (TensorProduct.lid L D x) := by
  induction x with
  | tmul a x =>
    rw [coeffPull_obj_frobenius_tmul, iterate_one]
    simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Coefficient pull along the trivial extension is isomorphic to the identity functor, through
`a ⊗ x ↦ a • x`. -/
def coeffPullId :
    coeffPull.{v, max v w} (σ := σ) (σ' := σ) (f := 1) (fun _ => by simp) ≅
      𝟭 (FiniteIsocrystal.{max v w} σ) :=
  NatIso.ofComponents
    (fun D => isoMk (TensorProduct.lid L D) (lid_coeffPull_frobenius σ D))
    fun φ => hom_ext (TensorProduct.AlgebraTensorModule.ext fun a x => by simp)

@[simp]
theorem coeffPullId_hom_app_hom (D : FiniteIsocrystal.{max v w} σ) :
    ((coeffPullId.{v, w} σ).hom.app D).hom = (TensorProduct.lid L D).toLinearMap := by
  simp [coeffPullId]

@[simp]
theorem coeffPullId_inv_app_hom (D : FiniteIsocrystal.{max v w} σ) :
    ((coeffPullId.{v, w} σ).inv.app D).hom = (TensorProduct.lid L D).symm.toLinearMap := by
  simp [coeffPullId]

/-- Coefficient induction along the trivial extension is isomorphic to the identity functor, through
the copy of index `0`. -/
def coeffIndId :
    coeffInd.{max v w} (σ := σ) (σ' := σ) (f := 1) (fun _ => by simp) ≅
      𝟭 (FiniteIsocrystal.{max v w} σ) :=
  ((coeffPullIndAdjunction.{v, w} _).ofNatIsoLeft (coeffPullId.{v, w} σ)).rightAdjointUniq
    Adjunction.id

/-- The isomorphism from the coefficient induction along the trivial extension sends `y` to its copy
of index `0`. -/
theorem coeffIndId_hom_app_hom_apply (D : FiniteIsocrystal.{max v w} σ) (y : IndSpace σ 1 D) :
    ((coeffIndId.{v, w} σ).hom.app D).hom y = y 0 := by
  -- The isomorphism is the counit of the adjunction it is constructed from.
  have h : (coeffIndId.{v, w} σ).hom.app D = (coeffPullId.{v, w} σ).inv.app _ ≫
      ((coeffPullIndAdjunction.{v, w} _).homEquiv _ D).symm (𝟙 _) := by
    rw [← Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.homEquiv_symm_id, coeffIndId,
      ← Adjunction.homEquiv_symm_rightAdjointUniq_hom_app _ Adjunction.id,
      Adjunction.homEquiv_counit]
    -- The counit of `Adjunction.id` is the identity, by definition.
    exact (Category.comp_id _).symm
  rw [h, hom_comp, coeffPullId_inv_app_hom]
  -- By definition, `(TensorProduct.lid L _).symm y` is `1 ⊗ y`, see `TensorProduct.lid_symm_apply`.
  exact (coeffPullIndAdjunction_homEquiv_symm_apply_hom_tmul _ (𝟙 _) 1 y).trans (one_smul L _)

/-- The inverse isomorphism sends `x` to `x` in the copy of index `0`. -/
theorem coeffIndId_inv_app_hom_apply (D : FiniteIsocrystal.{max v w} σ) (x : D) :
    ((coeffIndId.{v, w} σ).inv.app D).hom x = IndSpace.single 0 x := by
  have h : ((coeffIndId.{v, w} σ).hom.app D).hom (((coeffIndId.{v, w} σ).inv.app D).hom x) = x := by
    rw [← LinearMap.comp_apply, ← hom_comp, Iso.inv_hom_id_app, hom_id, LinearMap.id_apply]
  have hx : (IndSpace.single 0 x : IndSpace σ 1 D) 0 = x := by simp
  refine IndSpace.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  exact (coeffIndId_hom_app_hom_apply σ D _).symm.trans (h.trans hx.symm)

end Id

end TauCeti.FiniteIsocrystal
