/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
public import TauCeti.RepresentationTheory.Irreducible.Absolute
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.DoubleCommutant
import TauCeti.Algebra.Coalgebra.Comodule.Schur
import TauCeti.Algebra.Coalgebra.Subcomodule.Convolution
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange

/-!
# Absolutely simple comodules

A comodule `M` over a coalgebra `C` over a field `k` is *absolutely simple* if `K ⊗[k] M` is a
simple comodule over `K ⊗[k] C` for every field extension `K` of `k`. For the coordinate ring of an
affine group these are the absolutely simple rational representations.

This file proves that a simple comodule whose comodule endomorphisms are the scalars is absolutely
simple, and that its base changes again have only scalar endomorphisms. The convolution dual of `C`
acts on `M`. By the double commutant theorem, `M` is simple with only scalar endomorphisms if and
only if this representation is absolutely irreducible in Burnside's sense, that is, `M` is nonzero
and finite-dimensional and the convolution dual acts as every linear endomorphism of `M`
(`TauCeti.Comodule.isAbsolutelyIrreducible_convolutionAction_iff`). Burnside's criterion passes to
extensions of scalars, because the base change of a functional on `C` acts on `K ⊗[k] M` as the
base change of its action on `M`
(`TauCeti.Comodule.isAbsolutelyIrreducible_convolutionAction_baseChange`).

Over an algebraically closed field the endomorphisms of a simple comodule are scalars by Schur's
lemma, so every simple comodule is absolutely simple.

## Main results

* `TauCeti.Comodule.isAbsolutelyIrreducible_convolutionAction_iff`: the convolution action on `M`
  is absolutely irreducible if and only if `M` is simple with only scalar endomorphisms.
* `TauCeti.Comodule.isAbsolutelyIrreducible_convolutionAction_baseChange`: absolute irreducibility
  of the convolution action passes to `K ⊗[k] M`.
* `TauCeti.Comodule.isSimpleOrder_baseChange_of_forall_exists_eq_smul_id` and
  `TauCeti.Comodule.exists_eq_smul_id_baseChange_of_forall_exists_eq_smul_id`: if `M` is simple
  with only scalar endomorphisms, then so is `K ⊗[k] M`.
* `TauCeti.Comodule.isSimpleOrder_baseChange`: over an algebraically closed field, the base change
  of a simple comodule to any field extension is simple.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Springer, 2001, Theorem 7.5.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §§2.8–2.9.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 22.2 and 22.4–22.5.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

universe u v w x

variable {k : Type u} {C : Type v} {M : Type w} [Field k]
  [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup M] [Module k M] [Comodule k C M]

/-- **Burnside's criterion for comodules.** The representation of the convolution dual on a
comodule `M` over a field is absolutely irreducible if and only if `M` is simple and every
comodule endomorphism of `M` is a scalar. -/
theorem isAbsolutelyIrreducible_convolutionAction_iff :
    Representation.IsAbsolutelyIrreducible
        (convolutionAction (R := k) (C := C) (M := M) : WithConv (C →ₗ[k] k) →* Module.End k M) ↔
      IsSimpleOrder (Subcomodule k C M) ∧ ∀ f : Hom k C M M, ∃ c : k, f = c • Hom.id k C M := by
  refine ⟨fun h ↦ ⟨isIrreducible_convolutionAction_iff.mp h.isIrreducible, fun f ↦ ?_⟩,
    fun ⟨_, h⟩ ↦ ?_⟩
  · have := h.finiteDimensional
    obtain ⟨c, hc⟩ := Representation.exists_smul_eq_of_commute_of_span_range_eq_top
      h.span_range_eq_top (f := f.toLinearMap)
      fun g ↦ LinearMap.ext fun m ↦ f.map_convolutionAction g m
    exact ⟨c, Hom.toLinearMap_injective <| by
      rw [Hom.smul_toLinearMap, Hom.id_toLinearMap, ← hc, Module.End.one_eq_id]⟩
  · have : Module.Finite k M := finite_of_isSimpleOrder (C := C)
    have := nontrivial_of_isSimpleOrder k C M
    refine ⟨Module.finrank_pos, top_unique fun T _ ↦ ?_⟩
    obtain ⟨g, rfl⟩ := convolutionAction_surjective_of_forall_exists_eq_smul_id h T
    exact Submodule.subset_span ⟨g, rfl⟩

/-- Over an algebraically closed field, the convolution dual acts absolutely irreducibly on every
simple comodule. -/
theorem isAbsolutelyIrreducible_convolutionAction [IsAlgClosed k]
    [IsSimpleOrder (Subcomodule k C M)] :
    Representation.IsAbsolutelyIrreducible
      (convolutionAction (R := k) (C := C) (M := M) : WithConv (C →ₗ[k] k) →* Module.End k M) :=
  isAbsolutelyIrreducible_convolutionAction_iff.mpr ⟨inferInstance, Hom.exists_eq_smul_id⟩

variable (K : Type x) [Field K] [Algebra k K]

/-- **Absolute irreducibility of the convolution action is stable under extension of scalars.**
If the convolution dual of `C` acts absolutely irreducibly on `M`, then the convolution dual of
`K ⊗[k] C` acts absolutely irreducibly on `K ⊗[k] M`, for every field extension `K` of `k`: already
the base changes of the functionals on `C` span the endomorphisms of `K ⊗[k] M`. -/
theorem isAbsolutelyIrreducible_convolutionAction_baseChange
    (h : Representation.IsAbsolutelyIrreducible
      (convolutionAction (R := k) (C := C) (M := M) : WithConv (C →ₗ[k] k) →* Module.End k M)) :
    letI := Comodule.baseChange (R := k) (H := C) (M := M) K
    Representation.IsAbsolutelyIrreducible
      (convolutionAction (R := K) (C := K ⊗[k] C) (M := K ⊗[k] M) :
        WithConv (K ⊗[k] C →ₗ[K] K) →* Module.End K (K ⊗[k] M)) := by
  let _ := Comodule.baseChange (R := k) (H := C) (M := M) K
  have hK := (Representation.isAbsolutelyIrreducible_baseChange_iff (K := K)).mpr h
  refine ⟨hK.finrank_pos,
    top_le_iff.mp (hK.span_range_eq_top.ge.trans (Submodule.span_mono ?_))⟩
  rintro _ ⟨g, rfl⟩
  exact ⟨baseChangeDual K g, by
    rw [Representation.baseChange_apply]
    exact convolutionAction_baseChangeDual K g⟩

/-- **A simple comodule with only scalar endomorphisms is absolutely simple.** If `M` is a simple
comodule over a coalgebra `C` over a field `k` and every comodule endomorphism of `M` is a scalar,
then `K ⊗[k] M` is a simple comodule over `K ⊗[k] C` for every field extension `K` of `k`. -/
theorem isSimpleOrder_baseChange_of_forall_exists_eq_smul_id [IsSimpleOrder (Subcomodule k C M)]
    (h : ∀ f : Hom k C M M, ∃ c : k, f = c • Hom.id k C M) :
    letI := Comodule.baseChange (R := k) (H := C) (M := M) K
    IsSimpleOrder (Subcomodule K (K ⊗[k] C) (K ⊗[k] M)) :=
  letI := Comodule.baseChange (R := k) (H := C) (M := M) K
  (isAbsolutelyIrreducible_convolutionAction_iff.mp
    (isAbsolutelyIrreducible_convolutionAction_baseChange K
      (isAbsolutelyIrreducible_convolutionAction_iff.mpr ⟨inferInstance, h⟩))).1

/-- If `M` is a simple comodule over a coalgebra `C` over a field `k` and every comodule
endomorphism of `M` is a scalar, then every comodule endomorphism of `K ⊗[k] M` over `K ⊗[k] C` is
a scalar, for every field extension `K` of `k`. -/
theorem exists_eq_smul_id_baseChange_of_forall_exists_eq_smul_id
    [IsSimpleOrder (Subcomodule k C M)] (h : ∀ f : Hom k C M M, ∃ c : k, f = c • Hom.id k C M) :
    letI := Comodule.baseChange (R := k) (H := C) (M := M) K
    ∀ f : Hom K (K ⊗[k] C) (K ⊗[k] M) (K ⊗[k] M),
      ∃ c : K, f = c • Hom.id K (K ⊗[k] C) (K ⊗[k] M) :=
  letI := Comodule.baseChange (R := k) (H := C) (M := M) K
  (isAbsolutelyIrreducible_convolutionAction_iff.mp
    (isAbsolutelyIrreducible_convolutionAction_baseChange K
      (isAbsolutelyIrreducible_convolutionAction_iff.mpr ⟨inferInstance, h⟩))).2

/-- **Simple comodules over an algebraically closed field are absolutely simple.** If `M` is a
simple comodule over a coalgebra `C` over an algebraically closed field `k`, then `K ⊗[k] M` is a
simple comodule over `K ⊗[k] C` for every field extension `K` of `k`. -/
theorem isSimpleOrder_baseChange [IsAlgClosed k] [IsSimpleOrder (Subcomodule k C M)] :
    letI := Comodule.baseChange (R := k) (H := C) (M := M) K
    IsSimpleOrder (Subcomodule K (K ⊗[k] C) (K ⊗[k] M)) :=
  isSimpleOrder_baseChange_of_forall_exists_eq_smul_id K Hom.exists_eq_smul_id

end TauCeti.Comodule
