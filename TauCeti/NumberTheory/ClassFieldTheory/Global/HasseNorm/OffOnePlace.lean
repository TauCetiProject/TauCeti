/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.InfinitePlace
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.LocalNorm
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.ProductFormula

/-!
# Local norms at all places but one

Let `L/K` be a finite abelian extension of number fields. An element `a ∈ Kˣ` is a local norm at a
place `v` of `K` exactly when its local Artin symbol at `v` is trivial. The product of the local
Artin symbols of `a` over all places is trivial by Artin reciprocity. So if `a` is a local norm at
every place except possibly one, it is a local norm at that place too. For a cyclic extension the
Hasse norm theorem then shows that `a` is a norm from `L`.

The exceptional place can be finite or infinite, and there is one statement for each case.

## Main results

* `TauCeti.ClassFieldTheory.isFiniteLocalNorm_iff_localArtinAt_eq_one`,
  `TauCeti.ClassFieldTheory.isInfiniteLocalNorm_iff_infiniteLocalArtinAt_eq_one`: for an abelian
  extension, the local norms at a place are the elements with trivial local Artin symbol.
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
open scoped AdicCompletionExtension

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

section Abelian

variable [IsMulCommutative Gal(L/K)]

/-- **Local norms and the local Artin symbol at a finite place.** For an abelian extension `L/K`, an
element of `Kˣ` is a local norm at the finite place `v` exactly when its local Artin symbol at `v`
is trivial. -/
theorem isFiniteLocalNorm_iff_localArtinAt_eq_one (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    IsFiniteLocalNorm K L v a ↔
      localArtinAt K L v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a) = 1 := by
  classical
  let _ : Fintype {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} :=
    Fintype.ofFinite _
  rw [isFiniteLocalNorm_iff]
  constructor
  · rintro ⟨u, hu⟩
    rw [← hu, finprod_eq_prod_of_fintype, ← MonoidHom.mem_ker]
    refine Subgroup.prod_mem _ fun w _ ↦ ?_
    have := w.property
    exact normGroup_le_ker_localArtinAt v w.val (normUnits_mem_normGroup _ _ (u w))
  · intro h
    obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
    obtain ⟨y, hy⟩ := mem_normGroup_iff_exists_normUnits.1 <|
      (localArtinAt_eq_one_iff_mem_normGroup (w.under (𝓞 K)) w _).1 h
    refine ⟨Pi.mulSingle ⟨w, inferInstance⟩ y, ?_⟩
    rw [finprod_eq_single _ ⟨w, inferInstance⟩ fun w' hw' ↦ by
      rw [Pi.mulSingle_eq_of_ne hw', map_one], Pi.mulSingle_eq_same]
    exact hy

/-- **Local norms and the local Artin symbol at an infinite place.** For an abelian extension `L/K`,
an element of `Kˣ` is a local norm at the infinite place `v` exactly when its local Artin symbol at
`v` is trivial. -/
theorem isInfiniteLocalNorm_iff_infiniteLocalArtinAt_eq_one (v : InfinitePlace K) (a : Kˣ) :
    IsInfiniteLocalNorm K L v a ↔
      infiniteLocalArtinAt K L v (Units.map (algebraMap K v.Completion).toMonoidHom a) = 1 := by
  classical
  rw [isInfiniteLocalNorm_iff]
  constructor
  · rintro ⟨u, hu⟩
    rw [← hu, finprod_eq_prod_of_fintype, ← MonoidHom.mem_ker]
    refine Subgroup.prod_mem _ fun w _ ↦ ?_
    have := w.property
    exact normGroup_le_ker_infiniteLocalArtinAt v w.val (normUnits_mem_normGroup _ _ (u w))
  · intro h
    obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
    have hw : w.LiesOver (w.comap (algebraMap K L)) := ⟨rfl⟩
    obtain ⟨y, hy⟩ := mem_normGroup_iff_exists_normUnits.1 <|
      (infiniteLocalArtinAt_eq_one_iff_mem_normGroup (w.comap (algebraMap K L)) w _).1 h
    refine ⟨Pi.mulSingle ⟨w, hw⟩ y, ?_⟩
    rw [finprod_eq_single _ ⟨w, hw⟩ fun w' hw' ↦ by
      rw [Pi.mulSingle_eq_of_ne hw', map_one], Pi.mulSingle_eq_same]
    exact hy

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
