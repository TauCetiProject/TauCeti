/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.BaseChange
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Iso
import TauCeti.Algebra.Coalgebra.Comodule.StableLattice
import TauCeti.Algebra.Coalgebra.Subcomodule.Noetherian
import TauCeti.RingTheory.PruferDomain.Dedekind
import TauCeti.RingTheory.PruferDomain.Projective

/-!
# Finite comodules over a localization

Let `C` be a flat coalgebra over a noetherian commutative ring `R`, and let `A` be a localization of
`R`. Every finitely generated comodule `M` over `A ⊗[R] C` is the scalar extension of a finitely
generated comodule over `C`, which can be found among the `C`-subcomodules of `M`. This also holds
for a projective coalgebra `C` over any commutative semiring `R`. If `R` is a
Dedekind domain with fraction field `A`, the comodule over `C` can be chosen to be projective over
`R`. So for a flat affine group scheme over a Dedekind domain, every finite-dimensional
representation of the generic fiber comes from a representation on a finitely generated projective
module.

For an arbitrary commutative `R`-algebra `A` and a projective coalgebra `C`, it is still true that
`M` is a quotient of a scalar extension: see `TauCeti.FGComoduleCat.exists_surjective_baseChange`.

The Dedekind hypothesis cannot be weakened to a noetherian domain of dimension one. Let
`R = k[s², s³]`, and let `C` be the dual of the algebra `R[x] / (x² - s²)`, which is free of rank
two over `R`. The fraction field `k(s)`, on which `x` acts by `s`, has no stable lattice that is
projective over `R`, because every stable lattice is a module over `R[s] = k[s]`.

## Main results

* `TauCeti.FGComoduleCat.exists_subcomodule_nonempty_baseChange_iso`: a finitely generated comodule
  over `A ⊗[R] C` is the scalar extension of one of its finitely generated `C`-subcomodules. The
  version with the suffix `_of_exists_mem` is for a flat `C` over any commutative semiring and a
  comodule in which each element lies in a finitely generated `C`-subcomodule.
* `TauCeti.FGComoduleCat.essSurj_baseChange_of_isLocalization`: scalar extension of finitely
  generated comodules to a localization is essentially surjective. The version with the suffix
  `_of_projective` is for a projective `C` over any commutative semiring.
* `TauCeti.FGComoduleCat.essSurj_isProjective_ι_comp_baseChange`: over a Dedekind domain, scalar
  extension of finite projective comodules to the fraction field is essentially surjective.

## References

* J.-P. Serre, *Groupe de Grothendieck des schémas en groupes réductifs déployés*, Publ. Math.
  IHÉS 34 (1968), §1.5 and §2.2.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.10.4.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w x

section Semiring

variable {R : Type u} [CommSemiring R] {A : Type x} [CommSemiring A] [Algebra R A]
  {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- **A finitely generated comodule over a localization comes from a subcomodule**, for a locally
finite comodule. Let `C` be a flat coalgebra over `R`, let `A` be the localization of `R` at `S`,
and `M` a finitely generated comodule over `A ⊗[R] C`, such that every element of `M` lies in a
`C`-subcomodule that is finitely generated over `R`. There is a `C`-subcomodule `L` of `M`, finitely
generated over `R`, whose scalar extension to `A` is isomorphic to `M`. The assumption on elements
holds if `C` is projective over `R` (`TauCeti.Subcomodule.exists_finite_subcomodule_mem`). -/
theorem exists_subcomodule_nonempty_baseChange_iso_of_exists_mem [Module.Flat R C]
    (M : FGComoduleCat.{x, max x v, max x w} A (A ⊗[R] C)) (S : Submonoid R) [IsLocalization S A]
    (hM : ∀ m : (ComoduleCat.restrictScalars R A C).obj M.obj,
      ∃ N : Subcomodule R C ((ComoduleCat.restrictScalars R A C).obj M.obj),
        Module.Finite R N.toSubmodule ∧ m ∈ N) :
    ∃ (L : Subcomodule R C ((ComoduleCat.restrictScalars R A C).obj M.obj))
      (_ : Module.Finite R L), Nonempty ((baseChange.{u, v, max x w, x} R C A).obj (of L) ≅ M) := by
  let : Module R M := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := .of_compHom R A M
  let := Comodule.restrictScalars (R := R) (A := A) (C := C) (M := M)
  -- The object `(ComoduleCat.restrictScalars R A C).obj M.obj` is `M` with these structures by
  -- definition.
  have hM' : ∀ m : M, ∃ N : Subcomodule R C M, Module.Finite R N.toSubmodule ∧ m ∈ N := hM
  obtain ⟨L, hL, -, hspan⟩ :=
    Subcomodule.exists_finite_le_span_eq_top_of_exists_mem (A := A) hM' Submodule.fg_bot
  have hL : Module.Finite R L := (Module.Finite.equiv_iff L.toSubmoduleEquiv).mpr hL
  let := Comodule.baseChange (R := R) (H := C) (M := L) A
  -- The object `(baseChange R C A).obj (of L)` is `A ⊗[R] L` by definition.
  exact ⟨L, hL, ⟨isoOfBijective (M := (baseChange R C A).obj (of L)) _
    (L.liftBaseChangeEquiv_subtype_bijective S hspan)⟩⟩

variable (C) in
/-- **Scalar extension of finitely generated comodules to a localization is essentially
surjective**, for a projective coalgebra. -/
theorem essSurj_baseChange_of_isLocalization_of_projective [Module.Projective R C]
    (S : Submonoid R) [IsLocalization S A] :
    (baseChange.{u, v, max x w, x} R C A).EssSurj where
  mem_essImage M :=
    have ⟨L, _, hL⟩ := exists_subcomodule_nonempty_baseChange_iso_of_exists_mem.{u, v, w, x} M S
      Subcomodule.exists_finite_subcomodule_mem
    ⟨of L, hL⟩

end Semiring

variable {R : Type u} [CommRing R]
  {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]

/-- **A finitely generated comodule over a localization comes from a subcomodule.** Let `C` be a
flat coalgebra over a noetherian ring `R`, let `A` be the localization of `R` at `S`, and `M` a
finitely generated comodule over `A ⊗[R] C`. There is a `C`-subcomodule `L` of `M`, finitely
generated over `R`, whose scalar extension to `A` is isomorphic to `M`. -/
theorem exists_subcomodule_nonempty_baseChange_iso [IsNoetherianRing R] {A : Type x}
    [CommSemiring A] [Algebra R A] (M : FGComoduleCat.{x, max x v, max x w} A (A ⊗[R] C))
    (S : Submonoid R) [IsLocalization S A] :
    ∃ (L : Subcomodule R C ((ComoduleCat.restrictScalars R A C).obj M.obj))
      (_ : Module.Finite R L), Nonempty ((baseChange.{u, v, max x w, x} R C A).obj (of L) ≅ M) :=
  exists_subcomodule_nonempty_baseChange_iso_of_exists_mem M S
    Subcomodule.exists_finite_subcomodule_mem_of_flat

variable (C) in
/-- **Scalar extension of finitely generated comodules to a localization is essentially
surjective**, for a flat coalgebra over a noetherian ring. -/
theorem essSurj_baseChange_of_isLocalization [IsNoetherianRing R] {A : Type x} [CommSemiring A]
    [Algebra R A] (S : Submonoid R) [IsLocalization S A] :
    (baseChange.{u, v, max x w, x} R C A).EssSurj where
  mem_essImage M :=
    have ⟨L, _, hL⟩ := exists_subcomodule_nonempty_baseChange_iso.{u, v, w, x} M S
    ⟨of L, hL⟩

/-- **Scalar extension of finite projective comodules to the fraction field of a Dedekind domain is
essentially surjective**, for a flat coalgebra: every finite-dimensional comodule over `K ⊗[R] C`
has a stable lattice that is projective over `R`. -/
instance essSurj_isProjective_ι_comp_baseChange [IsDedekindDomain R] {K : Type x} [Field K]
    [Algebra R K] [IsFractionRing R K] :
    ((isProjective.{u, v, max x w} R C).ι ⋙ baseChange.{u, v, max x w, x} R C K).EssSurj where
  mem_essImage M := by
    obtain ⟨L, _, hL⟩ := exists_subcomodule_nonempty_baseChange_iso.{u, v, w, x}
      M (nonZeroDivisors R)
    have : Module.IsTorsionFree R ((ComoduleCat.restrictScalars R K C).obj M.obj) := by
      let : Module R M := Module.compHom M (algebraMap R K)
      have : IsScalarTower R K M := .of_compHom R K M
      -- The object `(ComoduleCat.restrictScalars R K C).obj M.obj` is `M` with this `R`-module
      -- structure by definition.
      exact Module.IsTorsionFree.trans_faithfulSMul R K M
    -- `L` and `L.toSubmodule` are the same `R`-module by definition.
    have : Module.IsTorsionFree R L := inferInstanceAs (Module.IsTorsionFree R L.toSubmodule)
    exact ⟨⟨of L, (isProjective_iff _).mpr inferInstance⟩, hL⟩

end TauCeti.FGComoduleCat
