/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ArithmeticForm.ScalarExtension
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# The canonical Tate expansion over the base field

Let `K` be a field in which `N ≥ 1` is invertible, and let `f` be a weak arithmetic modular form on
`Γ₁(N)` over `K`. The Tate curve with parameter `q` and the canonical marking `μ_N ⊆ 𝔾_m` is
available in the form `TauCeti.canonicalTateMarkedCurveOfRoot` over the fields `L ⊇ K` which contain
a primitive `N`-th root of unity. This file proves that the value of `f` at it has coefficients in
`K`, and is the image of one Laurent series over `K`, the **canonical Tate expansion** of `f`
(`TauCeti.canonicalTateExpansion`, `TauCeti.mapRingHom_canonicalTateExpansion`).

The canonical Tate expansion is multiplicative (`TauCeti.canonicalTateExpansion_mul`). It commutes
with extension of the base field
(`TauCeti.canonicalTateExpansion_extendScalars`), and its injectivity does not depend on the base
field (`TauCeti.canonicalTateExpansion_injective_iff`). When it is injective, the forms over an
extension `K'` which come from `K` are those whose canonical Tate expansion has coefficients in `K`
(`TauCeti.weakArithmeticForms.mem_range_extendScalars_iff_coeff`, and the same for arithmetic
modular forms and cusp forms).

## Implementation notes

The embedding `μ_N ⊆ 𝔾_m` exists over `K` itself, so that the canonical Tate expansion is the value
of `f` at a marked curve over `K⸨X⸩`. That marked curve is not constructed here. Instead the
expansion is obtained by Galois descent from `K(ζ_N)`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2.6.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.6.
-/

public section

open CategoryTheory
open TauCeti.LaurentSeries TauCeti.weakArithmeticForms
open scoped LaurentSeries TensorProduct IntermediateField

universe u

namespace TauCeti

variable {K : Type u} [Field K] {N : ℕ} [NeZero N] {k : ℤ}

/-! ### Rationality -/

/-- **The canonical Tate expansion is rational over the base field.** Let `L` be a field over `K`
which contains a primitive `N`-th root of unity. The value of a weak form over `K` at the Tate curve
over `L⸨X⸩` with the canonical marking has coefficients in `K`: the marked curve is defined over
`K(ζ_N)` and does not depend on the choice of `ζ_N`, so the coefficients are fixed by the Galois
group of `K(ζ_N)` over `K`. -/
theorem IsWeakArithmeticForm.coeff_canonicalTateMarkedCurveOfRoot_mem_range
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}
    (hf : IsWeakArithmeticForm k f) {L : Type u} [Field L] [Algebra K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) (n : ℤ) :
    HahnSeries.coeff (f (.of K L⸨X⸩) (canonicalTateMarkedCurveOfRoot hζ)) n ∈
      Set.range (algebraMap K L) := by
  have : NeZero (N : K) := ⟨fun h ↦ hζ.neZero'.out (by simpa using congrArg (algebraMap K L) h)⟩
  let E := K⟮ζ⟯
  have := hζ.intermediateField_adjoin_isCyclotomicExtension K
  have := IsCyclotomicExtension.isGalois {N} K E
  have := IsCyclotomicExtension.finiteDimensional {N} K E
  have hη : IsPrimitiveRoot (IntermediateField.AdjoinSimple.gen K ζ) N :=
    .of_map_of_injective (f := algebraMap E L) (by simpa using hζ) (algebraMap E L).injective
  let x := f (.of K E⸨X⸩) (canonicalTateMarkedCurveOfRoot hη)
  have hx (σ : E →ₐ[K] E) : HahnSeries.mapRingHom (σ : E →+* E) x = x := by
    rw [← hf.apply_map_mapRingHom, map_canonicalTateMarkedCurveOfRoot,
      canonicalTateMarkedCurveOfRoot_eq_canonicalTateMarkedCurveOfRoot hη]
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (HahnSeries.coeff x n)).mpr
    fun σ ↦ by simpa using congrArg (fun y ↦ HahnSeries.coeff y n) (hx σ)
  refine ⟨a, ?_⟩
  have h := hf.apply_map_mapRingHom (IsScalarTower.toAlgHom K E L)
    (canonicalTateMarkedCurveOfRoot hη)
  rw [map_canonicalTateMarkedCurveOfRoot,
    canonicalTateMarkedCurveOfRoot_eq_canonicalTateMarkedCurveOfRoot hζ] at h
  rw [h, HahnSeries.coeff_mapRingHom, IsScalarTower.algebraMap_apply K E L, ha,
    IsScalarTower.coe_toAlgHom]

/-! ### The expansion -/

variable (K N k) in
/-- **The canonical Tate expansion** of weak arithmetic modular forms of weight `k` on `Γ₁(N)` over
`K`, as a linear map to the Laurent series over `K`. It is characterized by
`mapRingHom_canonicalTateExpansion`: over every field `L ⊇ K` which contains a primitive `N`-th root
of unity, the expansion of `f` becomes the value of `f` at the Tate curve with parameter `q` and the
canonical marking `μ_N ⊆ 𝔾_m`. -/
noncomputable def canonicalTateExpansion [NeZero (N : K)] :
    weakArithmeticForms K N k →ₗ[K] K⸨X⸩ :=
  LinearMap.codRestrictOfInjective
    ((canonicalTateMarkedCurveOfRoot
      (IsCyclotomicExtension.zeta_spec N K (CyclotomicField N K))).evalLaurentSeries K k)
    (HahnSeries.mapLinearMap (Algebra.linearMap K (CyclotomicField N K)))
    (HahnSeries.mapLinearMap_injective (algebraMap K (CyclotomicField N K)).injective)
    fun f ↦ by
      have hf := mem_weakArithmeticForms.mp f.property
      rw [LinearMap.mem_range, MuMarkedWeierstrassCurve.evalLaurentSeries_apply]
      simpa only [HahnSeries.mapLinearMap_algebraLinearMap_apply, HahnSeries.mapRingHom_apply]
        using HahnSeries.exists_map_eq_iff.mpr
        (hf.coeff_canonicalTateMarkedCurveOfRoot_mem_range
          (IsCyclotomicExtension.zeta_spec N K (CyclotomicField N K)))

variable [NeZero (N : K)]

/-- **The defining property of the canonical Tate expansion**: over a field `L ⊇ K` which contains a
primitive `N`-th root of unity, it is the value at the Tate curve with the canonical marking. -/
theorem mapRingHom_canonicalTateExpansion {L : Type u} [Field L] [Algebra K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) (f : weakArithmeticForms K N k) :
    HahnSeries.mapRingHom (algebraMap K L) (canonicalTateExpansion K N k f) =
      f.val (.of K L⸨X⸩) (canonicalTateMarkedCurveOfRoot hζ) := by
  have hf := mem_weakArithmeticForms.mp f.property
  have h0 : HahnSeries.mapRingHom (algebraMap K (CyclotomicField N K))
      (canonicalTateExpansion K N k f) = f.val (.of K (CyclotomicField N K)⸨X⸩)
        (canonicalTateMarkedCurveOfRoot (IsCyclotomicExtension.zeta_spec N K _)) := by
    rw [← HahnSeries.mapLinearMap_algebraLinearMap_apply, canonicalTateExpansion,
      LinearMap.codRestrictOfInjective_comp_apply,
      MuMarkedWeierstrassCurve.evalLaurentSeries_apply]
  have := IsCyclotomicExtension.finiteDimensional {N} K (CyclotomicField N K)
  -- compare the two values over a field which contains `L` and the cyclotomic field
  let i : CyclotomicField N K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let j : L →ₐ[K] AlgebraicClosure L := IsScalarTower.toAlgHom K L _
  apply HahnSeries.mapRingHom_injective (f := (j : L →+* AlgebraicClosure L)) j.injective
  have h (E : Type u) [Field E] [Algebra K E] (σ : E →ₐ[K] AlgebraicClosure L) (x : K⸨X⸩) :
      HahnSeries.mapRingHom (σ : E →+* AlgebraicClosure L)
        (HahnSeries.mapRingHom (algebraMap K E) x) =
          HahnSeries.mapRingHom (algebraMap K (AlgebraicClosure L)) x := by
    ext n
    simp
  -- both sides are the value of `f` at the canonical marked curve over that field
  have hL := hf.apply_map_mapRingHom j (canonicalTateMarkedCurveOfRoot hζ)
  have hC := hf.apply_map_mapRingHom i
    (canonicalTateMarkedCurveOfRoot (IsCyclotomicExtension.zeta_spec N K _))
  rw [map_canonicalTateMarkedCurveOfRoot] at hL hC
  rw [h L j, ← h _ i, h0, ← hC, ← hL,
    canonicalTateMarkedCurveOfRoot_eq_canonicalTateMarkedCurveOfRoot]

variable (K N) in
/-- The canonical Tate expansion of the constant form `1` is `1`. -/
@[simp]
theorem canonicalTateExpansion_one :
    canonicalTateExpansion K N 0 ⟨1, SetLike.GradedOne.one_mem⟩ = 1 := by
  apply HahnSeries.mapRingHom_injective (algebraMap K (CyclotomicField N K)).injective
  rw [mapRingHom_canonicalTateExpansion (IsCyclotomicExtension.zeta_spec N K _), map_one]
  simp

/-- The canonical Tate expansion of a product of weak forms is the product of the expansions. -/
@[simp]
theorem canonicalTateExpansion_mul {l : ℤ} (f : weakArithmeticForms K N k)
    (g : weakArithmeticForms K N l) :
    canonicalTateExpansion K N (k + l)
      ⟨f.val * g.val, SetLike.mul_mem_graded f.property g.property⟩ =
        canonicalTateExpansion K N k f * canonicalTateExpansion K N l g := by
  have hζ := IsCyclotomicExtension.zeta_spec N K (CyclotomicField N K)
  apply HahnSeries.mapRingHom_injective (algebraMap K (CyclotomicField N K)).injective
  rw [map_mul, mapRingHom_canonicalTateExpansion hζ, mapRingHom_canonicalTateExpansion hζ,
    mapRingHom_canonicalTateExpansion hζ]
  simp

/-- The canonical Tate expansion of an arithmetic modular form has no negative powers of `q`. -/
theorem IsArithmeticForm.zero_le_orderTop_canonicalTateExpansion {f : weakArithmeticForms K N k}
    (hf : IsArithmeticForm k f.val) : 0 ≤ (canonicalTateExpansion K N k f).orderTop := by
  have h := hf.zero_le_orderTop_canonicalTateMarkedCurveOfRoot _
    (IsCyclotomicExtension.zeta_spec N K (CyclotomicField N K))
  rwa [← mapRingHom_canonicalTateExpansion,
    HahnSeries.orderTop_mapRingHom_of_injective _ (algebraMap K _).injective] at h

/-- The canonical Tate expansion of an arithmetic cusp form has only positive powers of `q`. -/
theorem IsArithmeticCuspForm.zero_lt_orderTop_canonicalTateExpansion
    {f : weakArithmeticForms K N k} (hf : IsArithmeticCuspForm k f.val) :
    0 < (canonicalTateExpansion K N k f).orderTop := by
  have h := hf.zero_lt_orderTop_canonicalTateMarkedCurveOfRoot _
    (IsCyclotomicExtension.zeta_spec N K (CyclotomicField N K))
  rwa [← mapRingHom_canonicalTateExpansion,
    HahnSeries.orderTop_mapRingHom_of_injective _ (algebraMap K _).injective] at h

/-! ### Extension of the base field -/

variable (K' : Type u) [Field K'] [Algebra K K'] [NeZero (N : K')]

/-- The canonical Tate expansion commutes with extension of the base field. -/
@[simp]
theorem canonicalTateExpansion_extendScalars (f : weakArithmeticForms K N k) :
    canonicalTateExpansion K' N k (extendScalars K' k f) =
      HahnSeries.mapRingHom (algebraMap K K') (canonicalTateExpansion K N k f) := by
  have hζ := IsCyclotomicExtension.zeta_spec N K' (CyclotomicField N K')
  apply HahnSeries.mapRingHom_injective (algebraMap K' (CyclotomicField N K')).injective
  rw [mapRingHom_canonicalTateExpansion hζ, coe_extendScalars,
    (mem_weakArithmeticForms.mp f.property).extendScalarsRule_of,
    ← mapRingHom_canonicalTateExpansion hζ]
  ext n
  simp [IsScalarTower.algebraMap_apply K K' (CyclotomicField N K')]

variable (K N k) in
/-- The coefficients of the canonical Tate expansion, as a linear map. -/
private noncomputable def tateCoeff : weakArithmeticForms K N k →ₗ[K] ℤ → K :=
  LinearMap.pi fun n ↦ HahnSeries.coeff.linearMap n ∘ₗ canonicalTateExpansion K N k

private theorem tateCoeff_apply (f : weakArithmeticForms K N k) (n : ℤ) :
    tateCoeff K N k f n = (canonicalTateExpansion K N k f).coeff n := rfl

private theorem tateCoeff_injective_iff :
    Function.Injective (tateCoeff K N k) ↔ Function.Injective (canonicalTateExpansion K N k) := by
  have h : ⇑(tateCoeff K N k) = HahnSeries.coeff ∘ canonicalTateExpansion K N k :=
    funext₂ tateCoeff_apply
  rw [h, HahnSeries.coeff_injective.of_comp_iff]

private theorem tateCoeff_baseChangeEquiv (t : K' ⊗[K] weakArithmeticForms K N k) :
    tateCoeff K' N k (baseChangeEquiv K' (NeZero.ne (N : K)).isUnit k t) =
      ((Algebra.linearMap K K').compLeft ℤ ∘ₗ tateCoeff K N k).liftBaseChange K' t := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f =>
    ext n
    simp [tateCoeff_apply]

variable (K N k) in
/-- **Injectivity of the canonical Tate expansion does not depend on the base field.** For fields
`K ⊆ K'` in which `N` is invertible, the weak forms over `K'` are determined by their canonical Tate
expansions if and only if those over `K` are. -/
theorem canonicalTateExpansion_injective_iff :
    Function.Injective (canonicalTateExpansion K' N k) ↔
      Function.Injective (canonicalTateExpansion K N k) := by
  refine ⟨fun h f g hfg ↦ ?_, fun h ↦ ?_⟩
  · refine extendScalars_injective K' (NeZero.ne (N : K)).isUnit (h ?_)
    rw [canonicalTateExpansion_extendScalars, hfg, canonicalTateExpansion_extendScalars]
  · rw [← tateCoeff_injective_iff] at h ⊢
    have h' := LinearMap.liftBaseChange_comp_injective (A := K') h
      (LinearMap.liftBaseChange_compLeft_algebraLinearMap_injective K K' ℤ)
    refine (Function.Injective.of_comp_iff' _
      (baseChangeEquiv K' (NeZero.ne (N : K)).isUnit k).bijective).mp ?_
    convert h' using 1
    exact funext (tateCoeff_baseChangeEquiv K')

variable {K'} in
/-- **Descent of coefficients by the canonical Tate expansion.** Suppose that the weak forms over
`K` are determined by their canonical Tate expansions. Then a weak form over an extension `K'` comes
from `K` if and only if its canonical Tate expansion has coefficients in `K`. -/
theorem weakArithmeticForms.mem_range_extendScalars_iff_coeff
    (h : Function.Injective (canonicalTateExpansion K N k)) (g : weakArithmeticForms K' N k) :
    g ∈ Set.range (extendScalars (K := K) K' k) ↔
      ∀ n, (canonicalTateExpansion K' N k g).coeff n ∈ Set.range (algebraMap K K') := by
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨f, rfl⟩ n
    exact ⟨_, by rw [canonicalTateExpansion_extendScalars, HahnSeries.coeff_mapRingHom]⟩
  obtain ⟨t, rfl⟩ := (baseChangeEquiv K' (NeZero.ne (N : K)).isUnit k).surjective g
  choose c hc using hg
  obtain ⟨f, rfl⟩ := (LinearMap.liftBaseChange_comp_mem_range_iff (tateCoeff_injective_iff.mpr h)
    (LinearMap.liftBaseChange_compLeft_algebraLinearMap_injective K K' ℤ)).mp
      ⟨c, by rw [← tateCoeff_baseChangeEquiv]; exact funext hc⟩
  exact ⟨f, by simp⟩

variable {K'} in
/-- **Descent of coefficients for arithmetic modular forms.** Suppose that the weak forms over `K`
are determined by their canonical Tate expansions. Then an arithmetic modular form over an extension
`K'` comes from one over `K` if and only if its canonical Tate expansion has coefficients in `K`. -/
theorem arithmeticForms.mem_range_extendScalars_iff_coeff
    (h : Function.Injective (canonicalTateExpansion K N k)) (g : arithmeticForms K' N k) :
    g ∈ Set.range (arithmeticForms.extendScalars (K := K) K' k) ↔
      ∀ n, (canonicalTateExpansion K' N k
        ⟨g.val, arithmeticForms_le_weakArithmeticForms g.property⟩).coeff n ∈
          Set.range (algebraMap K K') := by
  rw [arithmeticForms.mem_range_extendScalars_iff_weak,
    weakArithmeticForms.mem_range_extendScalars_iff_coeff h]

variable {K'} in
/-- **Descent of coefficients for arithmetic cusp forms.** Suppose that the weak forms over `K` are
determined by their canonical Tate expansions. Then an arithmetic cusp form over an extension `K'`
comes from one over `K` if and only if its canonical Tate expansion has coefficients in `K`. -/
theorem arithmeticCuspForms.mem_range_extendScalars_iff_coeff
    (h : Function.Injective (canonicalTateExpansion K N k)) (g : arithmeticCuspForms K' N k) :
    g ∈ Set.range (arithmeticCuspForms.extendScalars (K := K) K' k) ↔
      ∀ n, (canonicalTateExpansion K' N k
        ⟨g.val, arithmeticCuspForms_le_weakArithmeticForms g.property⟩).coeff n ∈
          Set.range (algebraMap K K') := by
  rw [arithmeticCuspForms.mem_range_extendScalars_iff_weak,
    weakArithmeticForms.mem_range_extendScalars_iff_coeff h]

end TauCeti
