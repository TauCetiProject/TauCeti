/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ArithmeticForm.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ScalarExtension
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Arithmetic modular forms and extension of the base field

Let `K ⊆ K'` be fields in which `N ≥ 1` is invertible. Extension of scalars of weak arithmetic
modular forms (`TauCeti.weakArithmeticForms.extendScalars`) respects the conditions at the cusps, in
both directions: a weak form over `K` is an arithmetic modular form, or an arithmetic cusp form,
exactly when its extension to `K'` is one. This file proves that the resulting maps

`K' ⊗ M(N, K) → M(N, K')` and `K' ⊗ S(N, K) → S(N, K')`

are isomorphisms, for the spaces `M` of arithmetic modular forms and `S` of arithmetic cusp forms of
weight `k` (`TauCeti.arithmeticForms.baseChangeEquiv`,
`TauCeti.arithmeticCuspForms.baseChangeEquiv`). For cusp forms over fields of characteristic zero
this is the isomorphism of Deligne and Serre, (2.6.1). In particular finite dimensionality and the
dimension do not depend on the base field.

## The proof

For weak forms the isomorphism is `TauCeti.weakArithmeticForms.baseChangeEquiv`. Over the cyclotomic
field `L = K(ζ_N)` the conditions at the cusps say that certain coefficients of the values at the
marked Tate curves over `L⸨X⸩` vanish. So the forms over `K` which satisfy them are the common
kernel of `K`-linear maps from the weak forms to `L`, and over a field extension of scalars commutes
with kernels and with arbitrary intersections. It remains to see that a form over `K'` has vanishing
coefficients in `K' ⊗ L`. This ring need not be a field, but it is reduced, since `L` is separable
over `K`, and the coefficients vanish in each of its residue fields by the condition at the cusps.

No hypothesis on the characteristic is needed beyond the invertibility of `N`, and all levels
`N ≥ 1` are allowed.

## Main declarations

The declarations in the namespace `TauCeti.arithmeticForms` have analogues for cusp forms in the
namespace `TauCeti.arithmeticCuspForms`.

* `TauCeti.IsWeakArithmeticForm.isArithmeticForm_extendScalarsRule_iff`,
  `TauCeti.IsWeakArithmeticForm.isArithmeticCuspForm_extendScalarsRule_iff`: the conditions at the
  cusps may be checked after extension of the base field.
* `TauCeti.arithmeticForms.extendScalars`: extension of scalars, as a semilinear map.
* `TauCeti.arithmeticForms.baseChangeEquiv`: the isomorphism `K' ⊗ M(N, K) ≃ M(N, K')`.
* `TauCeti.arithmeticForms.extendScalars_induction`: statements compatible with linear combinations
  may be checked on the forms which come from `K`.
* `TauCeti.arithmeticForms.finite_iff`, `TauCeti.arithmeticForms.finrank_eq`: finite dimensionality
  and the dimension are independent of the base field.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2.6, equation (2.6.1).
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §§1.6 and 1.7.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry WeierstrassCurve
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme TauCeti.LaurentSeries TauCeti.WeierstrassCurve
open TauCeti.weakArithmeticForms
open scoped LaurentSeries PowerSeries MatrixGroups TensorProduct

universe u

namespace TauCeti

variable {K : Type u} [Field K] {N : ℕ} [NeZero N] {k : ℤ}

/-! ### Forms with bounded Tate expansions -/

/-- All Tate expansions of the rule `f` have order at least `m`. For weak forms and `m = 0` this is
the condition on arithmetic modular forms, and for `m = 1` the condition on cusp forms. -/
private def TateBound (m : ℤ) (f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A) :
    Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L]
    {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X} (hξ : IsPrimitiveSection ξ)
    (u : L⸨X⸩ˣ) (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N),
    (m : WithTop ℤ) ≤ HahnSeries.orderTop (f (.of K L⸨X⸩) (tateMarkedCurve hξ N u hu))

section Bound

variable {m : ℤ} {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}

private theorem isArithmeticForm_iff_tateBound [NeZero (N : K)] (hf : IsWeakArithmeticForm k f) :
    IsArithmeticForm k f ↔ TateBound 0 f :=
  ⟨fun h ↦ h.zero_le_orderTop, fun h ↦ ⟨hf, h⟩⟩

private theorem isArithmeticCuspForm_iff_tateBound [NeZero (N : K)]
    (hf : IsWeakArithmeticForm k f) : IsArithmeticCuspForm k f ↔ TateBound 1 f := by
  have h (x : WithTop ℤ) : ((1 : ℤ) : WithTop ℤ) ≤ x ↔ 0 < x := by
    cases x with
    | top => simp
    | coe a => norm_cast
  exact ⟨fun h' L _ _ _ hξ u hu ↦ (h _).mpr (h'.zero_lt_orderTop L hξ u hu),
    fun h' ↦ ⟨hf, fun L _ _ _ hξ u hu ↦ (h _).mp (h' L hξ u hu)⟩⟩

/-- The order of the Tate expansions may be bounded after extension of the base field. -/
private theorem tateBound_extendScalarsRule_iff (K' : Type u) [Field K'] [Algebra K K']
    (hf : IsWeakArithmeticForm k f) : TateBound m (extendScalarsRule K' f) ↔ TateBound m f := by
  refine ⟨fun h L _ _ ξ hξ u hu ↦ ?_, fun h L _ _ ξ hξ u hu ↦ ?_⟩
  · -- a field `F` which contains `K'` and `L`
    obtain ⟨I, hI⟩ := Ideal.exists_maximal (K' ⊗[K] L)
    let _ : Field ((K' ⊗[K] L) ⧸ I) := Ideal.Quotient.field I
    let σ : L →ₐ[K] (K' ⊗[K] L) ⧸ I :=
      (Ideal.Quotient.mkₐ K I).comp Algebra.TensorProduct.includeRight
    let φ : L⸨X⸩ →+* ((K' ⊗[K] L) ⧸ I)⸨X⸩ := HahnSeries.mapRingHom (σ : L →+* (K' ⊗[K] L) ⧸ I)
    have h' := h ((K' ⊗[K] L) ⧸ I) (hξ.pullback (Spec.map (CommRingCat.ofHom φ))) _
        ((orderOf_mk_tateParameter_map φ φ.injective (by simp [φ]) u).trans hu)
    rwa [hf.extendScalarsRule_of, ← map_tateMarkedCurve hξ N hu (σ : L →+* (K' ⊗[K] L) ⧸ I) _ rfl,
      hf.apply_map_mapRingHom,
      HahnSeries.orderTop_mapRingHom_of_injective _ (σ : L →+* (K' ⊗[K] L) ⧸ I).injective] at h'
  · let _ : Algebra K L := .compHom L (algebraMap K K')
    have : IsScalarTower K K' L := .of_algebraMap_eq' rfl
    rw [hf.extendScalarsRule_of]
    exact h L hξ u hu

/-- The bound on the order of the Tate expansions, at the marked Tate curve of a cusp. -/
private theorem TateBound.le_orderTop_cuspTateMarkedCurve (h : TateBound m f) {L : Type u} [Field L]
    [Algebra K L] {ζ : L} (hζ : IsPrimitiveRoot ζ N) (γ : SL(2, ℤ)) :
    (m : WithTop ℤ) ≤ HahnSeries.orderTop (f (.of K L⸨X⸩) (cuspTateMarkedCurve hζ γ)) :=
  cuspTateMarkedCurve_def hζ γ ▸ h L _ _ _

end Bound

section BaseChange

variable (K N k) in
/-- The weak forms all of whose Tate expansions have order at least `m`. -/
private def boundedForms (m : ℤ) : Submodule K (weakArithmeticForms K N k) where
  carrier := {f | TateBound m f.val}
  zero_mem' L _ _ _ _ _ _ := by simp
  add_mem' hf hg L _ _ _ hξ u hu :=
    (le_min (hf L hξ u hu) (hg L hξ u hu)).trans HahnSeries.min_orderTop_le_orderTop_add
  smul_mem' a f hf L _ _ _ hξ u hu := by
    rw [SetLike.val_smul, smul_apply_laurentSeries]
    exact (hf L hξ u hu).trans (HahnSeries.orderTop_le_orderTop_smul a _)

variable {K' : Type u} [Field K'] [Algebra K K'] {m : ℤ}

private theorem mem_boundedForms {f : weakArithmeticForms K N k} :
    f ∈ boundedForms K N k m ↔ TateBound m f.val := Iff.rfl

private theorem extendScalars_mem_boundedForms_iff {f : weakArithmeticForms K N k} :
    extendScalars K' k f ∈ boundedForms K' N k m ↔ f ∈ boundedForms K N k m := by
  rw [mem_boundedForms, mem_boundedForms, coe_extendScalars]
  exact tateBound_extendScalarsRule_iff K' (mem_weakArithmeticForms.mp f.property)

/-- The coefficient of `X ^ n` in the value at a marked curve over `A⸨X⸩`, as a linear map. -/
private noncomputable def coeffEval {A : Type u} [CommRing A] [Algebra K A]
    (X : MuMarkedWeierstrassCurve A⸨X⸩ N) (n : ℤ) : weakArithmeticForms K N k →ₗ[K] A :=
  HahnSeries.coeff.linearMap n ∘ₗ X.evalLaurentSeries K k

private theorem coeffEval_apply {A : Type u} [CommRing A] [Algebra K A]
    (X : MuMarkedWeierstrassCurve A⸨X⸩ N) (n : ℤ) (f : weakArithmeticForms K N k) :
    coeffEval X n f = HahnSeries.coeff (f.val (.of K A⸨X⸩) X) n := by
  simp [coeffEval]

/-- Taking a coefficient of the value at a marked curve commutes with extension of scalars. -/
private theorem coeffEval_baseChangeEquiv (hN : IsUnit (N : K)) {A : Type u} [CommRing A]
    [Algebra K A] (X : MuMarkedWeierstrassCurve A⸨X⸩ N) (n : ℤ)
    (t : K' ⊗[K] weakArithmeticForms K N k) :
    coeffEval (X.map (HahnSeries.mapRingHom
      ((Algebra.TensorProduct.includeRight : A →ₐ[K] K' ⊗[K] A) : A →+* K' ⊗[K] A))) n
        (baseChangeEquiv K' hN k t) = (coeffEval X n).baseChange K' t := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f =>
    have hf := mem_weakArithmeticForms.mp f.property
    simp [coeffEval_apply, hf.extendScalarsRule_of, hf.apply_map_mapRingHom,
      TensorProduct.smul_tmul']

/-- If `L` contains a primitive `N`-th root of unity, the bound on the order of the Tate expansions
is the vanishing of coefficients at the marked Tate curves of the cusps over `L⸨X⸩`. -/
private theorem boundedForms_eq_iInf {L : Type u} [Field L] [Algebra K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) : boundedForms K N k m =
      ⨅ i : SL(2, ℤ) × Set.Iio m, LinearMap.ker (coeffEval (cuspTateMarkedCurve hζ i.1) i.2) := by
  ext f
  have hf := mem_weakArithmeticForms.mp f.property
  have hL := hf.extendScalars L
  have hord (γ : SL(2, ℤ)) : (m : WithTop ℤ) ≤
      HahnSeries.orderTop (extendScalarsRule L f.val (.of L L⸨X⸩) (cuspTateMarkedCurve hζ γ)) ↔
        ∀ n < m, coeffEval (cuspTateMarkedCurve hζ γ) n f = 0 := by
    rw [hf.extendScalarsRule_of, HahnSeries.le_orderTop_iff_forall]
    simp only [WithTop.coe_lt_coe, coeffEval_apply]
  rw [mem_boundedForms, ← tateBound_extendScalarsRule_iff L hf]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Prod.forall, Subtype.forall, Set.mem_Iio,
    ← hord]
  refine ⟨fun h γ ↦ h.le_orderTop_cuspTateMarkedCurve hζ γ, fun h F _ _ ξ hξ u hu ↦ ?_⟩
  obtain ⟨γ, he⟩ := hL.exists_orderTop_apply_tateMarkedCurve_eq hζ F hξ hu
  exact he ▸ h γ

/-- **The weak forms with bounded Tate expansions commute with extension of the base field.** The
bound is the vanishing of a family of `K`-linear maps to `K(ζ_N)`, and extension of scalars commutes
with arbitrary intersections of subspaces. -/
private theorem map_baseChange_boundedForms (hN : IsUnit (N : K)) :
    ((boundedForms K N k m).baseChange K').map (baseChangeEquiv K' hN k).toLinearMap =
      boundedForms K' N k m := by
  refine le_antisymm ?_ fun g hg ↦ ?_
  · rw [Submodule.map_le_iff_le_comap, Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    simpa [extendScalars_mem_boundedForms_iff] using hf
  obtain ⟨t, rfl⟩ := (baseChangeEquiv K' hN k).surjective g
  refine ⟨t, ?_, rfl⟩
  have : NeZero (N : K) := ⟨hN.ne_zero⟩
  have hζ := IsCyclotomicExtension.zeta_spec N K (CyclotomicField N K)
  have := IsCyclotomicExtension.isSeparable {N} K (CyclotomicField N K)
  rw [boundedForms_eq_iInf hζ, Submodule.baseChange_iInf_of_projective, SetLike.mem_coe,
    Submodule.mem_iInf]
  rintro ⟨γ, n, hn⟩
  rw [← LinearMap.ker_baseChange_of_flat, LinearMap.mem_ker, ← coeffEval_baseChangeEquiv hN]
  -- the coefficient vanishes in the reduced ring `K' ⊗ K(ζ)`, since it does in its residue fields
  refine IsNilpotent.eq_zero (nilpotent_iff_mem_prime.mpr fun p _ ↦ ?_)
  let i : CyclotomicField N K →ₐ[K] K' ⊗[K] CyclotomicField N K :=
    Algebra.TensorProduct.includeRight
  let σ : K' ⊗[K] CyclotomicField N K →ₐ[K'] p.ResidueField := IsScalarTower.toAlgHom _ _ _
  let τ : CyclotomicField N K →+* p.ResidueField :=
    (σ : K' ⊗[K] CyclotomicField N K →+* p.ResidueField).comp
      (i : CyclotomicField N K →+* K' ⊗[K] CyclotomicField N K)
  have h := TateBound.le_orderTop_cuspTateMarkedCurve hg (hζ.map_of_injective τ.injective) γ
  rw [← map_cuspTateMarkedCurve hζ, HahnSeries.mapRingHom_comp, ← MuMarkedWeierstrassCurve.map_map,
    (mem_weakArithmeticForms.mp (baseChangeEquiv K' hN k t).property).apply_map_mapRingHom] at h
  have h0 := HahnSeries.le_orderTop_iff_forall.mp h n (WithTop.coe_lt_coe.mpr hn)
  rw [HahnSeries.coeff_mapRingHom, RingHom.coe_coe, IsScalarTower.coe_toAlgHom',
    Ideal.algebraMap_residueField_eq_zero] at h0
  rwa [coeffEval_apply]

variable (K') in
/-- Base change for submodules `P` of the weak forms over `K` and `P'` of those over `K'`. -/
private noncomputable def submoduleBaseChangeEquiv (hN : IsUnit (N : K))
    {P : Submodule K (∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A)}
    {P' : Submodule K' (∀ A : CommAlgCat.{u} K', MuMarkedWeierstrassCurve A N → A)}
    (hP : P ≤ weakArithmeticForms K N k) (hP' : P' ≤ weakArithmeticForms K' N k)
    (h : ((P.comap (weakArithmeticForms K N k).subtype).baseChange K').map
      (baseChangeEquiv K' hN k).toLinearMap = P'.comap (weakArithmeticForms K' N k).subtype) :
    K' ⊗[K] P ≃ₗ[K'] P' :=
  (Submodule.comapSubtypeEquivOfLe hP).symm.baseChange K K' _ _ ≪≫ₗ
    Submodule.toBaseChange.toLinearEquiv K' _ ≪≫ₗ
    (baseChangeEquiv K' hN k).ofSubmodules _ _ h ≪≫ₗ Submodule.comapSubtypeEquivOfLe hP'

variable (K') in
private theorem coe_submoduleBaseChangeEquiv_tmul (hN : IsUnit (N : K))
    {P : Submodule K (∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A)}
    {P' : Submodule K' (∀ A : CommAlgCat.{u} K', MuMarkedWeierstrassCurve A N → A)}
    (hP : P ≤ weakArithmeticForms K N k) (hP' : P' ≤ weakArithmeticForms K' N k)
    (h : ((P.comap (weakArithmeticForms K N k).subtype).baseChange K').map
      (baseChangeEquiv K' hN k).toLinearMap = P'.comap (weakArithmeticForms K' N k).subtype)
    (a : K') (f : P) :
    (submoduleBaseChangeEquiv K' hN hP hP' h (a ⊗ₜ f)).val = a • extendScalarsRule K' f.val := by
  simp [submoduleBaseChangeEquiv]

section ExtendScalars

variable {P : Submodule K (∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A)}
  {P' : Submodule K' (∀ A : CommAlgCat.{u} K', MuMarkedWeierstrassCurve A N → A)} {e : P → P'}

/-- Extension of scalars is injective on every submodule `P` of the weak forms. -/
private theorem injective_of_coe_eq_extendScalarsRule (hN : IsUnit (N : K))
    (hP : P ≤ weakArithmeticForms K N k) (he : ∀ f, (e f).val = extendScalarsRule K' f.val) :
    Function.Injective e := fun f g h ↦ by
  have h' := extendScalars_injective K' hN (a₁ := ⟨f.val, hP f.property⟩)
    (a₂ := ⟨g.val, hP g.property⟩)
    (Subtype.ext (by rw [coe_extendScalars, coe_extendScalars, ← he, ← he, h]))
  exact Subtype.ext (Subtype.mk.inj h')

/-- Let `P` and `P'` be submodules of the weak forms over `K` and `K'` such that membership in `P`
may be checked after extension of scalars. A form in `P'` comes from `P` if and only if it comes
from a weak form over `K`. -/
private theorem mem_range_iff_of_coe_eq_extendScalarsRule (hP : P ≤ weakArithmeticForms K N k)
    (hP' : P' ≤ weakArithmeticForms K' N k) (he : ∀ f, (e f).val = extendScalarsRule K' f.val)
    (h : ∀ f ∈ weakArithmeticForms K N k, extendScalarsRule K' f ∈ P' → f ∈ P) {g : P'} :
    g ∈ Set.range e ↔ (⟨g.val, hP' g.property⟩ : weakArithmeticForms K' N k) ∈
      Set.range (weakArithmeticForms.extendScalars (K := K) K' k) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    exact ⟨⟨f.val, hP f.property⟩, Subtype.ext (by rw [coe_extendScalars, he])⟩
  · rintro ⟨f, hf⟩
    have hfg : extendScalarsRule K' f.val = g.val := by simpa using congrArg Subtype.val hf
    exact ⟨⟨f.val, h _ f.property (hfg ▸ g.property)⟩, Subtype.ext ((he _).trans hfg)⟩

end ExtendScalars

end BaseChange

/-! ### Arithmetic modular forms and cusp forms -/

section Forms

variable {K' : Type u} [Field K'] [Algebra K K'] [NeZero (N : K)] [NeZero (N : K')]

section Rule

variable {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}

/-- **The conditions at the cusps may be checked after extension of the base field**: a weak form
over `K` is an arithmetic modular form exactly when its extension of scalars to `K'` is one. -/
theorem IsWeakArithmeticForm.isArithmeticForm_extendScalarsRule_iff
    (hf : IsWeakArithmeticForm k f) :
    IsArithmeticForm k (extendScalarsRule K' f) ↔ IsArithmeticForm k f := by
  rw [isArithmeticForm_iff_tateBound (hf.extendScalars K'), isArithmeticForm_iff_tateBound hf,
    tateBound_extendScalarsRule_iff K' hf]

variable (K') in
/-- Extension of the base field preserves arithmetic modular forms and their weight. -/
theorem IsArithmeticForm.extendScalars (hf : IsArithmeticForm k f) :
    IsArithmeticForm k (extendScalarsRule K' f) :=
  hf.toIsWeakArithmeticForm.isArithmeticForm_extendScalarsRule_iff.mpr hf

/-- **The conditions at the cusps may be checked after extension of the base field**: a weak form
over `K` is an arithmetic cusp form exactly when its extension of scalars to `K'` is one. -/
theorem IsWeakArithmeticForm.isArithmeticCuspForm_extendScalarsRule_iff
    (hf : IsWeakArithmeticForm k f) :
    IsArithmeticCuspForm k (extendScalarsRule K' f) ↔ IsArithmeticCuspForm k f := by
  rw [isArithmeticCuspForm_iff_tateBound (hf.extendScalars K'),
    isArithmeticCuspForm_iff_tateBound hf, tateBound_extendScalarsRule_iff K' hf]

variable (K') in
/-- Extension of the base field preserves arithmetic cusp forms and their weight. -/
theorem IsArithmeticCuspForm.extendScalars (hf : IsArithmeticCuspForm k f) :
    IsArithmeticCuspForm k (extendScalarsRule K' f) :=
  hf.toIsWeakArithmeticForm.isArithmeticCuspForm_extendScalarsRule_iff.mpr hf

end Rule

private theorem comap_subtype_arithmeticForms :
    (arithmeticForms K N k).comap (weakArithmeticForms K N k).subtype = boundedForms K N k 0 :=
  Submodule.ext fun f ↦ by
    rw [Submodule.mem_comap, Submodule.subtype_apply, mem_arithmeticForms, mem_boundedForms,
      isArithmeticForm_iff_tateBound (mem_weakArithmeticForms.mp f.property)]

private theorem comap_subtype_arithmeticCuspForms :
    (arithmeticCuspForms K N k).comap (weakArithmeticForms K N k).subtype = boundedForms K N k 1 :=
  Submodule.ext fun f ↦ by
    rw [Submodule.mem_comap, Submodule.subtype_apply, mem_arithmeticCuspForms, mem_boundedForms,
      isArithmeticCuspForm_iff_tateBound (mem_weakArithmeticForms.mp f.property)]

variable (K')

namespace arithmeticForms

/-- **Extension of scalars** of arithmetic modular forms along `K → K'`, as a semilinear map. -/
noncomputable def extendScalars (k : ℤ) :
    arithmeticForms K N k →ₛₗ[algebraMap K K'] arithmeticForms K' N k where
  toFun f := ⟨extendScalarsRule K' f.val,
    mem_arithmeticForms.mpr ((mem_arithmeticForms.mp f.property).extendScalars K')⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' a f := Subtype.ext (extendScalarsRule_smul K' a f.val)

@[simp]
theorem coe_extendScalars (f : arithmeticForms K N k) :
    (extendScalars K' k f : ∀ A : CommAlgCat.{u} K', MuMarkedWeierstrassCurve A N → A) =
      extendScalarsRule K' f.val :=
  (rfl)

/-- Extension of scalars of an arithmetic modular form is that of the underlying weak form. -/
@[simp]
theorem inclusion_extendScalars (f : arithmeticForms K N k) :
    Submodule.inclusion arithmeticForms_le_weakArithmeticForms (extendScalars K' k f) =
      weakArithmeticForms.extendScalars K' k
        (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f) :=
  Subtype.ext (by simp)

/-- Extension of scalars along the identity of `K` is the identity. -/
@[simp]
theorem extendScalars_self (f : arithmeticForms K N k) : extendScalars K k f = f :=
  Subtype.ext <| by
    rw [coe_extendScalars, (mem_arithmeticForms.mp f.property).extendScalarsRule_self]

/-- Extension of scalars is transitive in towers `K → K' → K''`. -/
@[simp]
theorem extendScalars_extendScalars (K'' : Type u) [Field K''] [Algebra K K''] [Algebra K' K'']
    [IsScalarTower K K' K''] [NeZero (N : K'')] (f : arithmeticForms K N k) :
    extendScalars K'' k (extendScalars K' k f) = extendScalars K'' k f :=
  Subtype.ext <| by
    rw [coe_extendScalars, coe_extendScalars, coe_extendScalars,
      (mem_arithmeticForms.mp f.property).extendScalarsRule_extendScalarsRule K' K'']

/-- Extension of scalars of arithmetic modular forms is injective. -/
theorem extendScalars_injective :
    Function.Injective (extendScalars (K := K) (N := N) K' k) :=
  injective_of_coe_eq_extendScalarsRule (NeZero.ne (N : K)).isUnit
    arithmeticForms_le_weakArithmeticForms (coe_extendScalars K')

variable {K'} in
/-- An arithmetic modular form over `K'` comes from one over `K` if and only if it comes from a weak
form over `K`. -/
theorem mem_range_extendScalars_iff_weak {g : arithmeticForms K' N k} :
    g ∈ Set.range (extendScalars (K := K) K' k) ↔
      (⟨g.val, arithmeticForms_le_weakArithmeticForms g.property⟩ : weakArithmeticForms K' N k) ∈
        Set.range (weakArithmeticForms.extendScalars (K := K) K' k) :=
  mem_range_iff_of_coe_eq_extendScalarsRule arithmeticForms_le_weakArithmeticForms
    arithmeticForms_le_weakArithmeticForms (coe_extendScalars K') fun _ hf hf' ↦
      mem_arithmeticForms.mpr <|
        (mem_weakArithmeticForms.mp hf).isArithmeticForm_extendScalarsRule_iff.mp
          (mem_arithmeticForms.mp hf')

/-- **Arithmetic modular forms commute with extension of the base field**: for fields `K ⊆ K'` in
which `N` is invertible, `K' ⊗ M(N, K) ≃ M(N, K')` for the spaces of arithmetic modular forms of
weight `k`, by `a ⊗ f ↦ a • f` (`baseChangeEquiv_tmul`). -/
noncomputable def baseChangeEquiv (k : ℤ) :
    K' ⊗[K] arithmeticForms K N k ≃ₗ[K'] arithmeticForms K' N k :=
  submoduleBaseChangeEquiv K' (NeZero.ne (N : K)).isUnit arithmeticForms_le_weakArithmeticForms
    arithmeticForms_le_weakArithmeticForms
    (by rw [comap_subtype_arithmeticForms, comap_subtype_arithmeticForms,
      map_baseChange_boundedForms])

@[simp]
theorem baseChangeEquiv_tmul (a : K') (f : arithmeticForms K N k) :
    baseChangeEquiv K' k (a ⊗ₜ f) = a • extendScalars K' k f :=
  Subtype.ext (coe_submoduleBaseChangeEquiv_tmul K' _ _ _ _ a f)

/-- The inverse of `baseChangeEquiv` sends the forms which come from `K` to `1 ⊗ f`. -/
@[simp]
theorem baseChangeEquiv_symm_extendScalars (f : arithmeticForms K N k) :
    (baseChangeEquiv K' k).symm (extendScalars K' k f) = 1 ⊗ₜ f := by
  rw [LinearEquiv.symm_apply_eq, baseChangeEquiv_tmul, one_smul]

variable (K) {K'} in
/-- To prove a statement about all arithmetic modular forms over `K'` which is compatible with
linear combinations, it suffices to consider the forms which come from `K`. -/
@[elab_as_elim]
theorem extendScalars_induction {P : arithmeticForms K' N k → Prop}
    (extendScalars : ∀ f : arithmeticForms K N k, P (extendScalars K' k f))
    (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (a : K') f, P f → P (a • f))
    (f : arithmeticForms K' N k) : P f := by
  obtain ⟨t, rfl⟩ := (baseChangeEquiv (K := K) K' k).surjective f
  induction t with
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | tmul a f => rw [baseChangeEquiv_tmul]; exact smul _ _ (extendScalars f)

variable (K N k) in
/-- The space of arithmetic modular forms over `K'` is finite dimensional exactly when the one over
`K` is. -/
theorem finite_iff :
    Module.Finite K' (arithmeticForms K' N k) ↔ Module.Finite K (arithmeticForms K N k) := by
  rw [← Module.Finite.equiv_iff (baseChangeEquiv (K := K) (N := N) K' k)]
  exact ⟨fun _ ↦ .of_finite_tensorProduct_of_faithfullyFlat K', fun _ ↦ inferInstance⟩

variable (K N k) in
/-- The dimension of the space of arithmetic modular forms does not change under extension of the
base field. -/
theorem finrank_eq :
    Module.finrank K' (arithmeticForms K' N k) = Module.finrank K (arithmeticForms K N k) := by
  rw [← (baseChangeEquiv (K := K) (N := N) K' k).finrank_eq, Module.finrank_baseChange]

end arithmeticForms

namespace arithmeticCuspForms

/-- **Extension of scalars** of arithmetic cusp forms along `K → K'`, as a semilinear map. -/
noncomputable def extendScalars (k : ℤ) :
    arithmeticCuspForms K N k →ₛₗ[algebraMap K K'] arithmeticCuspForms K' N k where
  toFun f := ⟨extendScalarsRule K' f.val,
    mem_arithmeticCuspForms.mpr ((mem_arithmeticCuspForms.mp f.property).extendScalars K')⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' a f := Subtype.ext (extendScalarsRule_smul K' a f.val)

@[simp]
theorem coe_extendScalars (f : arithmeticCuspForms K N k) :
    (extendScalars K' k f : ∀ A : CommAlgCat.{u} K', MuMarkedWeierstrassCurve A N → A) =
      extendScalarsRule K' f.val :=
  (rfl)

/-- Extension of scalars of an arithmetic cusp form is that of the underlying arithmetic modular
form. -/
@[simp]
theorem inclusion_extendScalars (f : arithmeticCuspForms K N k) :
    Submodule.inclusion arithmeticCuspForms_le_arithmeticForms (extendScalars K' k f) =
      arithmeticForms.extendScalars K' k
        (Submodule.inclusion arithmeticCuspForms_le_arithmeticForms f) :=
  Subtype.ext (by simp)

/-- Extension of scalars along the identity of `K` is the identity. -/
@[simp]
theorem extendScalars_self (f : arithmeticCuspForms K N k) : extendScalars K k f = f :=
  Subtype.ext <| by
    rw [coe_extendScalars, (mem_arithmeticCuspForms.mp f.property).extendScalarsRule_self]

/-- Extension of scalars is transitive in towers `K → K' → K''`. -/
@[simp]
theorem extendScalars_extendScalars (K'' : Type u) [Field K''] [Algebra K K''] [Algebra K' K'']
    [IsScalarTower K K' K''] [NeZero (N : K'')] (f : arithmeticCuspForms K N k) :
    extendScalars K'' k (extendScalars K' k f) = extendScalars K'' k f :=
  Subtype.ext <| by
    rw [coe_extendScalars, coe_extendScalars, coe_extendScalars,
      (mem_arithmeticCuspForms.mp f.property).extendScalarsRule_extendScalarsRule K' K'']

/-- Extension of scalars of arithmetic cusp forms is injective. -/
theorem extendScalars_injective :
    Function.Injective (extendScalars (K := K) (N := N) K' k) :=
  injective_of_coe_eq_extendScalarsRule (NeZero.ne (N : K)).isUnit
    arithmeticCuspForms_le_weakArithmeticForms (coe_extendScalars K')

variable {K'} in
/-- An arithmetic cusp form over `K'` comes from one over `K` if and only if it comes from a weak
form over `K`. -/
theorem mem_range_extendScalars_iff_weak {g : arithmeticCuspForms K' N k} :
    g ∈ Set.range (extendScalars (K := K) K' k) ↔
      (⟨g.val, arithmeticCuspForms_le_weakArithmeticForms g.property⟩ :
        weakArithmeticForms K' N k) ∈
          Set.range (weakArithmeticForms.extendScalars (K := K) K' k) :=
  mem_range_iff_of_coe_eq_extendScalarsRule arithmeticCuspForms_le_weakArithmeticForms
    arithmeticCuspForms_le_weakArithmeticForms (coe_extendScalars K') fun _ hf hf' ↦
      mem_arithmeticCuspForms.mpr <|
        (mem_weakArithmeticForms.mp hf).isArithmeticCuspForm_extendScalarsRule_iff.mp
          (mem_arithmeticCuspForms.mp hf')

/-- **Arithmetic cusp forms commute with extension of the base field**: for fields `K ⊆ K'` in
which `N` is invertible, `K' ⊗ S(N, K) ≃ S(N, K')` for the spaces of arithmetic cusp forms of
weight `k`, by `a ⊗ f ↦ a • f` (`baseChangeEquiv_tmul`). -/
noncomputable def baseChangeEquiv (k : ℤ) :
    K' ⊗[K] arithmeticCuspForms K N k ≃ₗ[K'] arithmeticCuspForms K' N k :=
  submoduleBaseChangeEquiv K' (NeZero.ne (N : K)).isUnit arithmeticCuspForms_le_weakArithmeticForms
    arithmeticCuspForms_le_weakArithmeticForms
    (by rw [comap_subtype_arithmeticCuspForms, comap_subtype_arithmeticCuspForms,
      map_baseChange_boundedForms])

@[simp]
theorem baseChangeEquiv_tmul (a : K') (f : arithmeticCuspForms K N k) :
    baseChangeEquiv K' k (a ⊗ₜ f) = a • extendScalars K' k f :=
  Subtype.ext (coe_submoduleBaseChangeEquiv_tmul K' _ _ _ _ a f)

/-- The inverse of `baseChangeEquiv` sends the forms which come from `K` to `1 ⊗ f`. -/
@[simp]
theorem baseChangeEquiv_symm_extendScalars (f : arithmeticCuspForms K N k) :
    (baseChangeEquiv K' k).symm (extendScalars K' k f) = 1 ⊗ₜ f := by
  rw [LinearEquiv.symm_apply_eq, baseChangeEquiv_tmul, one_smul]

variable (K) {K'} in
/-- To prove a statement about all arithmetic cusp forms over `K'` which is compatible with linear
combinations, it suffices to consider the forms which come from `K`. -/
@[elab_as_elim]
theorem extendScalars_induction {P : arithmeticCuspForms K' N k → Prop}
    (extendScalars : ∀ f : arithmeticCuspForms K N k, P (extendScalars K' k f))
    (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (a : K') f, P f → P (a • f))
    (f : arithmeticCuspForms K' N k) : P f := by
  obtain ⟨t, rfl⟩ := (baseChangeEquiv (K := K) K' k).surjective f
  induction t with
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | tmul a f => rw [baseChangeEquiv_tmul]; exact smul _ _ (extendScalars f)

variable (K N k) in
/-- The space of arithmetic cusp forms over `K'` is finite dimensional exactly when the one over
`K` is. -/
theorem finite_iff :
    Module.Finite K' (arithmeticCuspForms K' N k) ↔
      Module.Finite K (arithmeticCuspForms K N k) := by
  rw [← Module.Finite.equiv_iff (baseChangeEquiv (K := K) (N := N) K' k)]
  exact ⟨fun _ ↦ .of_finite_tensorProduct_of_faithfullyFlat K', fun _ ↦ inferInstance⟩

variable (K N k) in
/-- The dimension of the space of arithmetic cusp forms does not change under extension of the base
field. -/
theorem finrank_eq :
    Module.finrank K' (arithmeticCuspForms K' N k) =
      Module.finrank K (arithmeticCuspForms K N k) := by
  rw [← (baseChangeEquiv (K := K) (N := N) K' k).finrank_eq, Module.finrank_baseChange]

end arithmeticCuspForms

end Forms

end TauCeti
