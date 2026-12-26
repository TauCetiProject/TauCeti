/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Functor.Basic
import TauCeti.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Pullbacks along an fpqc covering are jointly faithful

Morphisms of modules on a scheme are determined by their pullbacks along an fpqc covering family.
It follows that isomorphisms, exact sequences and short exact sequences of modules can be detected
on such a family. On the big site `Over S`, morphisms are therefore determined by their pullbacks to
any family of `S`-schemes covering it for a topology coarser than the fpqc topology
(`Hom.ext_of_coversTop`).

The modules are arbitrary: they need not be quasi-coherent. The members of the family need not be
flat: it is enough that the family is refined by an fpqc covering, whose members are flat. An
example is a torsor under a group scheme that is not flat. Pullback along a member that is not flat
reflects exactness jointly with the others, but need not preserve it.

## Main results

* `AlgebraicGeometry.Scheme.Modules.jointlyFaithful_pullback_of_mem_fpqcTopology`: pullbacks along
  an fpqc covering family are jointly faithful.
* `AlgebraicGeometry.Scheme.Modules.Hom.ext_of_fpqc` and
  `AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_fpqc`: equality of morphisms and isomorphisms are
  detected on the family.
* `AlgebraicGeometry.Scheme.Modules.exact_of_fpqc` and
  `AlgebraicGeometry.Scheme.Modules.shortExact_of_fpqc`: exact and short exact sequences are
  detected on the family.

## References

* The Stacks Project, Proposition 35.5.2 (023T): pullback to the descent data of an fpqc covering is
  fully faithful on quasi-coherent modules. Faithfulness is the case of `Hom.ext_of_fpqc` for
  quasi-coherent modules.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {ι : Type v} {X : ι → Scheme.{u}}

/-- **Pullbacks along an fpqc covering family are jointly faithful.** The modules need not be
quasi-coherent, and the members of the family need not be flat. -/
theorem jointlyFaithful_pullback_of_mem_fpqcTopology (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    JointlyFaithful fun i ↦ pullback (f i) where
  map_injective {M N} φ ψ h := by
    -- The flat arrows of the covering sieve are jointly surjective.
    choose Y g hflat hg hy using
      TauCeti.AlgebraicGeometry.Scheme.exists_flat_mem_range_of_mem_fpqcTopology hf
    refine (jointlyFaithful_pullback_of_flat g fun x ↦ ⟨x, hy x⟩).map_injective fun x ↦ ?_
    -- Pullback along such an arrow factors through pullback to a member of the family.
    obtain ⟨i, a, e⟩ := (Sieve.mem_ofArrows_iff X f (g x)).1 (hg x)
    rw [e, ← Functor.map_eq_map_iff_of_iso (pullbackComp a (f i)), Functor.comp_map,
      Functor.comp_map, h i]

/-- Morphisms of modules are equal if their pullbacks along an fpqc covering family are equal. -/
theorem Hom.ext_of_fpqc {M N : S.Modules} (φ ψ : M ⟶ N) (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i, (pullback (f i)).map φ = (pullback (f i)).map ψ) : φ = ψ :=
  (jointlyFaithful_pullback_of_mem_fpqcTopology f hf).map_injective h

/-- A morphism of modules is an isomorphism if it becomes an isomorphism on every member of an
fpqc covering family. -/
theorem Hom.isIso_of_fpqc {M N : S.Modules} (φ : M ⟶ N) (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i, IsIso ((pullback (f i)).map φ)) : IsIso φ :=
  ((jointlyFaithful_pullback_of_mem_fpqcTopology f hf).jointlyReflectsIsomorphisms.isIso_iff φ).2 h

/-- **Exactness is detected on an fpqc covering.** A sequence of modules is exact if its pullbacks
along an fpqc covering family are exact. -/
theorem exact_of_fpqc {K : ShortComplex S.Modules} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i, (K.map (pullback (f i))).Exact) : K.Exact :=
  (jointlyFaithful_pullback_of_mem_fpqcTopology f hf).exact h

/-- **Short exactness is detected on an fpqc covering.** A sequence of modules is short exact if its
pullbacks along an fpqc covering family are short exact. -/
theorem shortExact_of_fpqc {K : ShortComplex S.Modules} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (h : ∀ i, (K.map (pullback (f i))).ShortExact) : K.ShortExact :=
  (jointlyFaithful_pullback_of_mem_fpqcTopology f hf).shortExact h

/-- Morphisms of modules are equal if their pullbacks to a family of `S`-schemes covering the big
site of `S` for a topology coarser than the fpqc topology are equal. -/
theorem Hom.ext_of_coversTop {M N : S.Modules} {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ fpqcTopology) (φ ψ : M ⟶ N) {Y : ι → Over S} (hY : (J.over S).CoversTop Y)
    (h : ∀ i, (pullback (Y i).hom).map φ = (pullback (Y i).hom).map ψ) : φ = ψ :=
  -- `Over.mk (Y i).hom` is `Y i` by definition.
  have hY' : (J.over S).CoversTop fun i ↦ Over.mk (Y i).hom := hY
  Hom.ext_of_fpqc φ ψ (fun i ↦ (Y i).hom) (hJ _ ((J.coversTop_over_mk_iff _).mp hY')) h

end AlgebraicGeometry.Scheme.Modules
