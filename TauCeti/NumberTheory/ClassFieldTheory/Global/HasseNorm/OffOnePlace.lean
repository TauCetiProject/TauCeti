/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.LocalNorm
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.LocalNorm
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.ProductFormula

/-!
# Local norms at all places but one

Let `L/K` be a finite abelian extension of number fields. An element `a ∈ Kˣ` is a local norm at a
place `v` of `K` exactly when its local Artin symbol at `v` is trivial
(`TauCeti.ClassFieldTheory.isFiniteLocalNorm_iff_localArtinAt_eq_one`). The product of the local
Artin symbols of `a` over all places is trivial by Artin reciprocity. So if `a` is a local norm at
every place except possibly one, it is a local norm at that place too. For a cyclic extension the
Hasse norm theorem then shows that `a` is a norm from `L`.

The exceptional place can be finite or infinite, and there is one statement for each case.

## Main results

* `TauCeti.ClassFieldTheory.isLocalNormEverywhere_of_forall_ne_finite`,
  `TauCeti.ClassFieldTheory.isLocalNormEverywhere_of_forall_ne_infinite`: for an abelian extension,
  a local norm at all places except possibly one is a local norm everywhere.
* `TauCeti.ClassFieldTheory.mem_normGroup_of_forall_ne_finite`,
  `TauCeti.ClassFieldTheory.mem_normGroup_of_forall_ne_infinite`: for a cyclic extension, such an
  element is a norm.

## References

* A. N. Skorobogatov, E. Sofos, *Schinzel Hypothesis on average and rational points*, Theorem 5.3
  and its proof.
* J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter V, §5.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

section Abelian

variable [IsMulCommutative Gal(L/K)]

/-- **Local norms at all places but one finite place.** For an abelian extension `L/K` of number
fields, an element of `Kˣ` that is a local norm at every infinite place and at every finite place
other than `v₀` is a local norm at every place. -/
theorem isLocalNormEverywhere_of_forall_ne_finite {a : Kˣ} (v₀ : HeightOneSpectrum (𝓞 K))
    (hfin : ∀ v ≠ v₀, IsFiniteLocalNorm K L v a) (hinf : ∀ v, IsInfiniteLocalNorm K L v a) :
    IsLocalNormEverywhere K L a := by
  refine (isLocalNormEverywhere_def a).2 ⟨fun v ↦ ?_, hinf⟩
  by_cases hv : v = v₀
  · have h := finprod_localArtinAt_mul_prod_infiniteLocalArtinAt_eq_one K L a
    rw [finprod_eq_single _ v₀ fun v hv ↦
        (isFiniteLocalNorm_iff_localArtinAt_eq_one v a).1 (hfin v hv),
      Finset.prod_eq_one fun v _ ↦
        (isInfiniteLocalNorm_iff_infiniteLocalArtinAt_eq_one v a).1 (hinf v), mul_one] at h
    exact hv ▸ (isFiniteLocalNorm_iff_localArtinAt_eq_one v₀ a).2 h
  · exact hfin v hv

/-- **Local norms at all places but one infinite place.** For an abelian extension `L/K` of number
fields, an element of `Kˣ` that is a local norm at every finite place and at every infinite place
other than `v₀` is a local norm at every place. -/
theorem isLocalNormEverywhere_of_forall_ne_infinite {a : Kˣ} (v₀ : InfinitePlace K)
    (hfin : ∀ v, IsFiniteLocalNorm K L v a) (hinf : ∀ v ≠ v₀, IsInfiniteLocalNorm K L v a) :
    IsLocalNormEverywhere K L a := by
  refine (isLocalNormEverywhere_def a).2 ⟨hfin, fun v ↦ ?_⟩
  by_cases hv : v = v₀
  · have h := finprod_localArtinAt_mul_prod_infiniteLocalArtinAt_eq_one K L a
    rw [finprod_eq_one_of_forall_eq_one fun v ↦
        (isFiniteLocalNorm_iff_localArtinAt_eq_one v a).1 (hfin v), one_mul,
      Fintype.prod_eq_single v₀ fun v hv ↦
        (isInfiniteLocalNorm_iff_infiniteLocalArtinAt_eq_one v a).1 (hinf v hv)] at h
    exact hv ▸ (isInfiniteLocalNorm_iff_infiniteLocalArtinAt_eq_one v₀ a).2 h
  · exact hinf v hv

end Abelian

section Cyclic

variable [IsCyclic Gal(L/K)]

/-- **The Hasse norm theorem off one finite place.** For a cyclic extension `L/K` of number fields,
an element of `Kˣ` that is a local norm at every infinite place and at every finite place other than
`v₀` is a norm from `L`. -/
theorem mem_normGroup_of_forall_ne_finite {a : Kˣ} (v₀ : HeightOneSpectrum (𝓞 K))
    (hfin : ∀ v ≠ v₀, IsFiniteLocalNorm K L v a) (hinf : ∀ v, IsInfiniteLocalNorm K L v a) :
    a ∈ normGroup K L :=
  (isGlobalNorm_iff_isLocalNormEverywhere K L a).2 <|
    isLocalNormEverywhere_of_forall_ne_finite v₀ hfin hinf

/-- **The Hasse norm theorem off one infinite place.** For a cyclic extension `L/K` of number
fields, an element of `Kˣ` that is a local norm at every finite place and at every infinite place
other than `v₀` is a norm from `L`. -/
theorem mem_normGroup_of_forall_ne_infinite {a : Kˣ} (v₀ : InfinitePlace K)
    (hfin : ∀ v, IsFiniteLocalNorm K L v a) (hinf : ∀ v ≠ v₀, IsInfiniteLocalNorm K L v a) :
    a ∈ normGroup K L :=
  (isGlobalNorm_iff_isLocalNormEverywhere K L a).2 <|
    isLocalNormEverywhere_of_forall_ne_infinite v₀ hfin hinf

end Cyclic

end TauCeti.ClassFieldTheory
