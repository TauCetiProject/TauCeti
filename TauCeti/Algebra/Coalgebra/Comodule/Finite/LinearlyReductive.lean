/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.CategoryTheory.Retract
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Splitting

/-!
# Linear reductivity and split exact sequences

A finite-dimensional comodule is completely reducible if and only if every monomorphism
into it splits. Consequently a coalgebra is linearly reductive if and only if every short
exact sequence of finite-dimensional comodules splits. For coordinate Hopf algebras, this
identifies the invariant-complement definition of linear reductivity with its categorical
formulation in the rational representation category. In particular all monomorphisms of
finite-dimensional comodules over a linearly reductive coalgebra split
(`TauCeti.Coalgebra.IsLinearlyReductive.splitMonoCategory`), and every subquotient of a completely
reducible finite comodule is a retract of it
(`TauCeti.FGComoduleCat.nonempty_retract_of_isCompletelyReducible`). So a
finite-dimensional comodule over a linearly reductive coalgebra is a direct summand of a finite
direct sum of members of a family exactly when its matrix coefficients lie in the span of theirs
(`TauCeti.Coalgebra.IsLinearlyReductive.matrixCoefficientSubmodule_le_iSup_iff_exists_retract`).

No Hopf algebra structure or finite-dimensionality of the coalgebra is required. The monomorphism
criterion and the middle-term splitting theorem hold more generally for finite comodules over a
flat coalgebra over a Noetherian commutative ring.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Section 3.2.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u v w

section

variable {k : Type u} [CommRing k]
variable {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]

namespace FGComoduleCat

variable [IsNoetherianRing k] [Module.Flat k C]

/-- Every monomorphism into a completely reducible finite comodule over a flat coalgebra over a
Noetherian ring admits a retraction. -/
theorem isSplitMono_of_isCompletelyReducible {M : FGComoduleCat.{u, v, w} k C}
    (hM : Comodule.IsCompletelyReducible k C M) {N : FGComoduleCat.{u, v, w} k C} (f : N ⟶ M)
    [Mono f] : IsSplitMono f := by
  exact (incl.isSplitMono_iff f).mp
    (ComoduleCat.isSplitMono_of_isCompletelyReducible hM (incl.map f))

/-- A finite comodule over a flat coalgebra over a Noetherian ring is completely reducible when
every monomorphism into it admits a retraction. -/
theorem isCompletelyReducible_of_forall_isSplitMono {M : FGComoduleCat.{u, v, w} k C}
    (hM : ∀ (N : FGComoduleCat.{u, v, w} k C) (f : N ⟶ M), Mono f → IsSplitMono f) :
    Comodule.IsCompletelyReducible k C M := by
  apply Comodule.isCompletelyReducible_iff_forall_exists_hom.mpr
  intro W
  let : Module.Finite k W := W.finite
  let i : of (R := k) (C := C) W ⟶ M := ofHom W.subtype
  have hi : Mono i := ConcreteCategory.mono_of_injective i fun x y hxy ↦ by
    apply Subtype.ext
    have h : W.subtype x = W.subtype y := hxy
    simpa only [Subcomodule.subtype_apply] using h
  obtain ⟨r, hr⟩ := (hM _ i hi).exists_splitMono
  let r' : Comodule.Hom k C M W := r.hom
  refine ⟨W.subtype.comp r', ?_, ?_⟩
  · intro x
    simpa only [Comodule.Hom.coe_toLinearMap, Comodule.Hom.comp_apply, Subcomodule.subtype_apply,
      Subcomodule.mem_toSubmodule] using (r' x).property
  · intro x hx
    have h : r' (W.subtype ⟨x, hx⟩) = ⟨x, hx⟩ :=
      congrArg (fun g : of (R := k) (C := C) W ⟶
        of (R := k) (C := C) W ↦ (g.hom : Comodule.Hom k C W W) ⟨x, hx⟩) hr
    simpa only [Comodule.Hom.coe_toLinearMap, Comodule.Hom.comp_apply,
      Subcomodule.subtype_apply] using congrArg Subtype.val h

/-- A finite comodule over a flat coalgebra over a Noetherian ring is completely reducible exactly
when every monomorphism into it admits a retraction. -/
theorem isCompletelyReducible_iff_forall_isSplitMono (M : FGComoduleCat.{u, v, w} k C) :
    Comodule.IsCompletelyReducible k C M ↔
      ∀ (N : FGComoduleCat.{u, v, w} k C) (f : N ⟶ M), Mono f → IsSplitMono f := by
  exact ⟨fun hM N f hf ↦ have := hf; isSplitMono_of_isCompletelyReducible hM f,
    isCompletelyReducible_of_forall_isSplitMono⟩

/-- A short exact sequence with completely reducible middle comodule splits. -/
theorem _root_.CategoryTheory.ShortComplex.nonempty_splitting_of_isCompletelyReducible
    (S : ShortComplex (FGComoduleCat.{u, v, w} k C)) (hS : S.ShortExact)
    (hM : Comodule.IsCompletelyReducible k C S.X₂) : Nonempty S.Splitting := by
  obtain ⟨r, hr⟩ :=
    ((isCompletelyReducible_iff_forall_isSplitMono S.X₂).mp hM S.X₁ S.f hS.mono_f).exists_splitMono
  exact ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hr hS.epi_g⟩

/-- A subquotient `Y` of a completely reducible finite comodule `X`, given by a monomorphism
`Z ⟶ X` and an epimorphism `Z ⟶ Y`, is a retract of `X`. -/
theorem nonempty_retract_of_isCompletelyReducible {X Y Z : FGComoduleCat.{u, v, w} k C}
    (hX : Comodule.IsCompletelyReducible k C X) (i : Z ⟶ X) (p : Z ⟶ Y) [Mono i] [Epi p] :
    Nonempty (Retract Y X) := by
  obtain ⟨s, hs⟩ := (isSplitMono_of_isCompletelyReducible hX i).exists_splitMono
  obtain ⟨r, hr⟩ := (isSplitMono_of_isCompletelyReducible hX (kernel.ι p ≫ i)).exists_splitMono
  let σ := ShortComplex.Splitting.ofExactOfRetraction (ShortComplex.kernelSequence p)
    (kernelSequence_shortExact p).exact (i ≫ r) ((Category.assoc _ _ _).symm.trans hr) ‹Epi p›
  obtain ⟨t, ht⟩ : ∃ t : Y ⟶ Z, t ≫ p = 𝟙 Y := ⟨σ.s, σ.s_g⟩
  exact ⟨{ i := t ≫ i, r := s ≫ p, retract := by rw [Category.assoc, reassoc_of% hs, ht] }⟩

end FGComoduleCat

end

namespace Coalgebra

variable {k : Type u} [Field k]
variable {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- Linear reductivity is equivalent to splitting every short exact sequence of
finite-dimensional comodules. It suffices to test comodules in the base field’s universe. -/
theorem isLinearlyReductive_iff_forall_nonempty_splitting :
    IsLinearlyReductive.{u, v, u} k C ↔
      ∀ S : ShortComplex (FGComoduleCat.{u, v, u} k C),
        S.ShortExact → Nonempty S.Splitting := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  constructor
  · intro h S hS
    exact S.nonempty_splitting_of_isCompletelyReducible hS h.isCompletelyReducible
  · intro h
    apply IsLinearlyReductive.of_forall_isCompletelyReducible
    intro V _ _ _ _
    apply (FGComoduleCat.isCompletelyReducible_iff_forall_isSplitMono
      (FGComoduleCat.of (R := k) (C := C) V)).mpr
    intro N f hf
    let : Mono f := hf
    obtain ⟨s⟩ := h (ShortComplex.cokernelSequence f) (cokernelSequence_shortExact f)
    exact s.isSplitMono_f

/-- Over a linearly reductive coalgebra, every monomorphism of finite-dimensional comodules splits,
in every carrier universe. -/
theorem IsLinearlyReductive.splitMonoCategory (h : IsLinearlyReductive.{u, v, u} k C) :
    SplitMonoCategory (FGComoduleCat.{u, v, w} k C) :=
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  ⟨fun f _ ↦ FGComoduleCat.isSplitMono_of_isCompletelyReducible h.isCompletelyReducible f⟩

/-- **Direct summands are detected by matrix coefficients.** Over a linearly reductive coalgebra,
the matrix coefficients of a finite-dimensional comodule `M` lie in the span of those of a family
`F` if and only if `M` is a direct summand of a finite direct sum of members of `F`, with
repetitions allowed. -/
theorem IsLinearlyReductive.matrixCoefficientSubmodule_le_iSup_iff_exists_retract
    (h : IsLinearlyReductive.{u, v, u} k C) {κ : Type} {M : FGComoduleCat.{u, v, w} k C}
    {F : κ → FGComoduleCat.{u, v, w} k C} :
    Comodule.matrixCoefficientSubmodule (R := k) (C := C) (M := M) ≤
        ⨆ i, Comodule.matrixCoefficientSubmodule (R := k) (C := C) (M := F i) ↔
      ∃ (ι : Type) (_ : Finite ι) (g : ι → κ), Nonempty (Retract M (⨁ fun j ↦ F (g j))) := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  rw [FGComoduleCat.matrixCoefficientSubmodule_le_iSup_iff_exists_mono_epi]
  constructor
  · rintro ⟨ι, hι, g, Z, i, p, _, _⟩
    exact ⟨ι, hι, g,
      FGComoduleCat.nonempty_retract_of_isCompletelyReducible h.isCompletelyReducible i p⟩
  · rintro ⟨ι, hι, g, ⟨r⟩⟩
    exact ⟨ι, hι, g, M, r.i, 𝟙 M, inferInstance, inferInstance⟩

end Coalgebra

end TauCeti
