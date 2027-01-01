/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic
import TauCeti.Algebra.Module.Torsion.TateModule.Cokernel
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.SeparableDegree
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Fiber
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.BaseChange
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.FiniteKernel
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Isogeny
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Rank
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.SeparablyClosed
import TauCeti.GroupTheory.Index.Map
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.Determinant

/-!
# The degree of an endomorphism and its determinant on the Tate module

Let `f : A ⟶ B` be an isogeny of abelian varieties over a field `K` and `ℓ` a prime nonzero in `K`.
The image of `T_ℓ f : T_ℓ A → T_ℓ B` has index `ℓ ^ v_ℓ(deg f)`: over the algebraic closure `Ω` of
`K` the cokernel of `T_ℓ f` is the `ℓ`-primary part of the kernel of `A(Ω) → B(Ω)`, and the order of
this kernel is `deg f` up to a power of the characteristic exponent of `K`.

For an endomorphism `f` of `A`, the index of the image of `T_ℓ f` is the inverse of
`|det T_ℓ f|_ℓ`, so
```text
|det T_ℓ f|_ℓ = |deg f|_ℓ.
```
This holds for all endomorphisms, with both sides equal to `0` when `f` is not an isogeny: then
`T_ℓ f` is not injective.

## Main results

* `AbelianVariety.IsIsogeny.index_range_tateMap`: the image of `T_ℓ f` has index `ℓ ^ v_ℓ(deg f)`.
* `AbelianVariety.IsIsogeny.index_range_tateMap_eq_pow_factorization_natCard_ker`: over an
  algebraically closed field, and for every prime `ℓ`, this index is the `ℓ`-part of the order of
  the kernel of `A(K) → B(K)`.
* `AbelianVariety.tateMap_bijective_iff`: for every homomorphism `f`, `T_ℓ f` is bijective exactly
  when `ℓ` does not divide `deg f`.
* `AbelianVariety.norm_det_tateMap`: `|det T_ℓ f|_ℓ = |deg f|_ℓ` for every endomorphism `f`.
* `AbelianVariety.det_tateMap_baseChange`: `det T_ℓ f` does not change under extension of the ground
  field.
* `AbelianVariety.det_tateMap_ne_zero_iff`: an endomorphism `f` is an isogeny exactly when
  `det T_ℓ f ≠ 0`.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, proof of Proposition 10.20.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} {ℓ : ℕ} [Fact ℓ.Prime]

/-- Over an algebraically closed field, the image of the Tate map of an isogeny has as index the
`ℓ`-part of the order of the kernel on rational points. Here `ℓ` is any prime, possibly the
characteristic; for `ℓ` nonzero in the ground field the index is the `ℓ`-part of the degree, by
`IsIsogeny.index_range_tateMap`. -/
theorem IsIsogeny.index_range_tateMap_eq_pow_factorization_natCard_ker [IsAlgClosed K]
    {f : A ⟶ B} (hf : IsIsogeny f) :
    (LinearMap.range (tateMap ℓ f)).toAddSubgroup.index =
      ℓ ^ (Nat.card (Points.mapHom K f).ker).factorization ℓ := by
  have hℓ : ℓ.Prime := Fact.out
  have := hf.surjective
  have := hf.isFinite
  have := (A.isIsogeny_mulBy (Int.natCast_ne_zero.mpr hℓ.ne_zero)).surjective
  have := Points.finite_ker_mapHom f K
  have h := TateModule.index_range_map ℓ
    (f := (Points.mapHom K f).ker.subtype.toIntLinearMap)
    (g := (Points.mapHom K f).toIntLinearMap)
    (fun x ↦ by simp)
    (by rw [AddMonoidHom.coe_toIntLinearMap]; exact (Points.mapHom K f).ker.subtype_injective)
    (by rw [AddMonoidHom.coe_toIntLinearMap]; exact Points.mapHom_surjective_of_isAlgClosed f K)
    hℓ fun x ↦ by
      obtain ⟨y, hy⟩ := Points.mapHom_surjective_of_isAlgClosed (mulBy A ℓ) K x
      exact ⟨y, by rw [← hy, Points.mapHom_mulBy]⟩
  have hcoe : (Points.mapHom K f).toIntLinearMap.toAddMonoidHom = Points.mapHom K f :=
    AddMonoidHom.ext fun _ ↦ by simp
  rw [← h, hcoe, LinearMap.range_toAddSubgroup]
  exact (AddMonoidHom.index_range_eq_and_natCard_ker_eq_of_comp_addEquiv
    (A.tateModulePointsEquiv ℓ).toAddEquiv (B.tateModulePointsEquiv ℓ).toAddEquiv
    (AddMonoidHom.ext fun x ↦ by
      simpa [TateModule.mapLinearMap_apply] using
        tateModulePointsEquiv_mapLinearMap A ℓ f x)).1.symm

/-- **The index of the image of the Tate map of an isogeny.** For an isogeny `f` and a prime `ℓ`
nonzero in the ground field, the image of `T_ℓ f` has index `ℓ ^ v_ℓ(deg f)`. -/
theorem IsIsogeny.index_range_tateMap {f : A ⟶ B} (hf : IsIsogeny f) (hℓ : (ℓ : K) ≠ 0) :
    (LinearMap.range (tateMap ℓ f)).toAddSubgroup.index = ℓ ^ (deg f).factorization ℓ := by
  let Ω := AlgebraicClosure K
  let σ : SeparableClosure K →ₐ[K] SeparableClosure Ω := IsSepClosed.lift
  have hfΩ : IsIsogeny (Hom.baseChange f Ω) := (isIsogeny_baseChange_iff f Ω).mpr hf
  have := hfΩ.surjective
  have hℓΩ : (ℓ : Ω) ≠ 0 := by simpa using (algebraMap K Ω).injective.ne hℓ
  rw [← deg_baseChange f Ω, ← factorization_natCard_ker_mapHom_eq_factorization_deg _ Ω hℓΩ,
    ← hfΩ.index_range_tateMap_eq_pow_factorization_natCard_ker, LinearMap.range_toAddSubgroup,
    LinearMap.range_toAddSubgroup]
  exact (AddMonoidHom.index_range_eq_and_natCard_ker_eq_of_comp_addEquiv
    (A.tateModuleBaseChangeEquiv σ hℓ).toAddEquiv (B.tateModuleBaseChangeEquiv σ hℓ).toAddEquiv
    (AddMonoidHom.ext fun x ↦ by
      simpa using (tateMap_homBaseChange_tateModuleBaseChange ℓ f σ x).symm)).1

/-- **The Tate map of a homomorphism is bijective exactly when its degree is prime to `ℓ`**, for a
prime `ℓ` nonzero in the ground field. A homomorphism that is not an isogeny has degree `0`, and its
Tate map is not bijective. -/
theorem tateMap_bijective_iff (f : A ⟶ B) (hℓ : (ℓ : K) ≠ 0) :
    Function.Bijective (tateMap ℓ f) ↔ ¬ ℓ ∣ deg f := by
  refine ⟨fun h hd ↦ ?_, fun h ↦ IsIsogeny.tateMap_bijective ℓ
    (not_not.mp fun hf ↦ h ((deg_eq_zero_iff f).mpr hf ▸ dvd_zero ℓ)) h⟩
  have hp : ℓ.Prime := Fact.out
  have hf := (isIsogeny_iff_tateMap_injective_and_nsmul_mem_range f hℓ).mpr
    ⟨h.injective, fun y ↦ ⟨1, one_ne_zero, h.surjective _⟩⟩
  refine (Nat.one_lt_pow (hp.factorization_pos_of_dvd (deg_pos hf).ne' hd).ne' hp.one_lt).ne ?_
  rw [← hf.index_range_tateMap hℓ, LinearMap.range_eq_top.mpr h.surjective]
  simp

/-- **The determinant on the Tate module does not change under extension of the ground field**, for
a prime `ℓ` nonzero in the ground field. -/
theorem det_tateMap_baseChange (f : A ⟶ A) (L : Type u) [Field L] [Algebra K L]
    (hℓ : (ℓ : K) ≠ 0) :
    LinearMap.det (tateMap ℓ (Hom.baseChange f L)) = LinearMap.det (tateMap ℓ f) := by
  rw [tateMap_homBaseChange_eq_comp f IsSepClosed.lift hℓ]
  exact LinearMap.det_conj _ _

/-- **The determinant of an endomorphism on the Tate module and its degree have the same `ℓ`-adic
absolute value.** Here `ℓ` is a prime nonzero in the ground field and `f` any endomorphism of `A`;
both sides are `0` when `f` is not an isogeny. -/
theorem norm_det_tateMap (f : A ⟶ A) (hℓ : (ℓ : K) ≠ 0) :
    ‖LinearMap.det (tateMap ℓ f)‖ = ‖(deg f : ℤ_[ℓ])‖ := by
  have := A.finite_tateModule hℓ
  by_cases hf : IsIsogeny f
  · rw [LinearMap.norm_det_eq_inv_index_range, hf.index_range_tateMap hℓ]
    simp [norm_natCast_eq_inv_pow_factorization (p := ℓ) (deg_pos hf).ne', PadicInt.norm_def]
  · rw [(deg_eq_zero_iff f).mpr hf, Nat.cast_zero, LinearMap.det_eq_zero_iff_ker_ne_bot.mpr]
    rwa [Ne, LinearMap.ker_eq_bot, ← isIsogeny_iff_tateMap_injective f le_rfl hℓ]

/-- **An endomorphism is an isogeny exactly when its determinant on the Tate module is nonzero**,
for a prime `ℓ` nonzero in the ground field. -/
theorem det_tateMap_ne_zero_iff (f : A ⟶ A) (hℓ : (ℓ : K) ≠ 0) :
    LinearMap.det (tateMap ℓ f) ≠ 0 ↔ IsIsogeny f := by
  rw [← norm_ne_zero_iff, norm_det_tateMap f hℓ]
  simp [deg_eq_zero_iff]

end TauCeti.AlgebraicGeometry.AbelianVariety
