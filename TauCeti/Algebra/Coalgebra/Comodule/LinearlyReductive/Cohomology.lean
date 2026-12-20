/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Averaging
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Exact
public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
import TauCeti.Algebra.Coalgebra.Comodule.Transport

/-!
# Linear reductivity and the first cohomology

Let `G` be an affine group over a field, with coordinate ring `H`. This file proves that `G` is
linearly reductive if and only if `H¹(G, V) = 0` for every finite-dimensional representation `V`.
In this case `Hⁿ(G, V) = 0` for every representation `V` and every `n > 0`, by the library theorem
`TauCeti.Coalgebra.IsLinearlyReductive.isZero_cohomology_succ`.

The proof of the converse uses a surjective morphism `f : M → N` of finite-dimensional
representations. If `H¹(G, ker f) = 0`, then the long exact sequence shows that every invariant
vector of `N` is the image of an invariant vector of `M`. This lifting property characterizes
linear reductivity.

## Main results

* `TauCeti.Coalgebra.isLinearlyReductive_iff_forall_isZero_cohomology_one`: linear reductivity is
  equivalent to `H¹(G, V) = 0` for all finite-dimensional `V`.
* `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_of_forall_isZero_cohomology_one`: in this case
  `Hⁿ(G, V) = 0` for all `V` and all `n > 0`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2 and I.4.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 22.
-/

public section

open CategoryTheory Limits

universe u v w

namespace TauCeti

namespace Comodule.Hom

open Cohomology

/-- In a short exact sequence `0 → V₁ → V₂ → V₃ → 0` with `H¹(H, V₁) = 0`, every invariant vector of
`V₃` is the image of an invariant vector of `V₂`. -/
private theorem fixedMap_surjective_of_shortExact {k : Type u} [Field k] {H : Type v} [Ring H]
    [Bialgebra k H] {S : ShortComplex (ComoduleCat.{u, v, max v w} k H)} (hS : S.ShortExact)
    (h : IsZero (cohomology.{u, v, max v w} k H S.X₁ 1)) :
    Function.Surjective (Hom.fixedMap S.g) := by
  intro z
  have : Subsingleton (cohomology k H S.X₁ 1) := ModuleCat.isZero_iff_subsingleton.mp h
  exact (δ_zero_eq_zero_iff hS z).mp (Subsingleton.elim _ _)

/-- If `H¹(H, K) = 0` for all finite-dimensional comodules `K`, then a surjective morphism of
finite-dimensional comodules is surjective on the invariant vectors. -/
private theorem fixedMap_surjective_of_forall_isZero_cohomology {k : Type u} [Field k] {H : Type v}
    [Ring H] [Bialgebra k H] {M N : Type (max v w)} [AddCommGroup M] [Module k M] [Comodule k H M]
    [FiniteDimensional k M] [AddCommGroup N] [Module k N] [Comodule k H N] (f : Hom k H M N)
    (hf : Function.Surjective f) (h : ∀ K : ComoduleCat.{u, v, max v w} k H,
      FiniteDimensional k K → IsZero (cohomology.{u, v, max v w} k H K 1)) :
    Function.Surjective f.fixedMap := by
  have hker (x : f.ker) : f (f.ker.subtype x) = 0 := by
    simpa using Hom.mem_ker.mp x.property
  let S : ShortComplex (ComoduleCat.{u, v, max v w} k H) :=
    ShortComplex.mk (X₁ := ComoduleCat.of k H f.ker) (X₂ := ComoduleCat.of k H M)
      (X₃ := ComoduleCat.of k H N) f.ker.subtype f (Comodule.Hom.ext hker)
  have hS : S.ShortExact := ComoduleCat.shortComplex_shortExact S
    (fun x ↦ ⟨fun hx ↦ ⟨⟨x, Hom.mem_ker.mpr hx⟩, Subcomodule.subtype_apply _ _⟩,
      fun ⟨y, hy⟩ ↦ (congrArg f hy).symm.trans (hker y)⟩)
    (fun x y hxy ↦ Subtype.ext <| (Subcomodule.subtype_apply _ x).symm.trans
      (hxy.trans (Subcomodule.subtype_apply _ y))) hf
  exact fixedMap_surjective_of_shortExact.{u, v, w} hS
    (h S.X₁ (inferInstanceAs (FiniteDimensional k f.ker)))

end Comodule.Hom

namespace Coalgebra

open Comodule Comodule.Cohomology

/-- **An affine group `G` over a field is linearly reductive if and only if `H¹(G, V) = 0` for every
finite-dimensional representation `V`.** -/
theorem isLinearlyReductive_iff_forall_isZero_cohomology_one {k : Type u} [Field k]
    {H : Type (max u v)} [CommRing H] [HopfAlgebra k H] :
    IsLinearlyReductive.{u, max u v, u} k H ↔
      ∀ (V : Type (max u v)) [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V],
        IsZero (cohomology.{u, max u v, max u v} k H V 1) := by
  refine ⟨fun h V _ _ _ _ ↦ h.isZero_cohomology_succ V 0, fun h ↦ ?_⟩
  refine isLinearlyReductive_iff_forall_fixedMap_surjective_of_surjective.mpr fun M N f hf n ↦ ?_
  -- Move `M` and `N` to the universe of `H`, where the cohomology groups are defined.
  let eM : M ≃ₗ[k] ULift.{max u v} M := ULift.moduleEquiv.symm
  let eN : N ≃ₗ[k] ULift.{max u v} N := ULift.moduleEquiv.symm
  let _ : Comodule k H (ULift.{max u v} M) := Transport eM
  let _ : Comodule k H (ULift.{max u v} N) := Transport eN
  let f' : Hom k H (ULift.{max u v} M) (ULift.{max u v} N) := transportHom eM eN f.hom
  have hf' : Function.Surjective f' := fun y ↦ by
    obtain ⟨x, hx⟩ := hf (eN.symm y)
    exact ⟨eM x, (transportHom_apply eM eN f.hom _).trans (by
      rw [LinearEquiv.symm_apply_apply]
      exact (congrArg eN hx).trans (eN.apply_symm_apply y))⟩
  have : FiniteDimensional k (ULift.{max u v} M) := Module.Finite.equiv eM
  have hn := (transportToHom eN).mem_fixedSubcomodule n.property
  obtain ⟨m, hm⟩ := Comodule.Hom.fixedMap_surjective_of_forall_isZero_cohomology.{u, max u v, max
    u v}
    f' hf' (fun K _ ↦ h K) ⟨_, hn⟩
  refine ⟨⟨_, (transportInvHom eM).mem_fixedSubcomodule m.property⟩, Subtype.ext ?_⟩
  have hval : f' m = eN n.val := (Comodule.Hom.fixedMap_apply f' m).symm.trans
    ((congrArg Subtype.val hm).trans
      (LinearMap.congr_fun (transportToHom_toLinearMap eN) n.val))
  refine (Comodule.Hom.fixedMap_apply f.hom _).trans ?_
  refine (congrArg f.hom (LinearMap.congr_fun (transportInvHom_toLinearMap eM) m.val)).trans ?_
  exact eN.injective ((transportHom_apply eM eN f.hom m.val).symm.trans hval)

end Coalgebra

/-- If `H¹(G, V) = 0` for every finite-dimensional representation `V` of an affine group `G` over a
field, then `Hⁿ(G, M) = 0` for every representation `M` and every `n > 0`. -/
theorem Comodule.Cohomology.isZero_cohomology_succ_of_forall_isZero_cohomology_one {k : Type u}
    [Field k] {H : Type (max u v)} [CommRing H] [HopfAlgebra k H]
    (h : ∀ (V : Type (max u v)) [AddCommGroup V] [Module k V] [Comodule k H V]
      [FiniteDimensional k V], IsZero (cohomology.{u, max u v, max u v} k H V 1))
    (M : Type (max u v)) [AddCommGroup M] [Module k M] [Comodule k H M] (n : ℕ) :
    IsZero (cohomology.{u, max u v, max u v} k H M (n + 1)) :=
  (Coalgebra.isLinearlyReductive_iff_forall_isZero_cohomology_one.mpr h).isZero_cohomology_succ M n

end TauCeti
