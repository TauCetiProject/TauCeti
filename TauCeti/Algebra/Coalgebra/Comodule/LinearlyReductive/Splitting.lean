/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective
public import TauCeti.CategoryTheory.Abelian.Injective.Basic
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Splitting for completely reducible comodules

Completely reducible comodules split subobjects. Over a linearly reductive coalgebra,
comodules are injective and epimorphisms split.
-/

public section

open CategoryTheory Limits

universe su sv sw sy

namespace TauCeti.ComoduleCat

section Split

variable {k : Type su} [CommRing k] {D : Type sw} [AddCommMonoid D] [Module k D]
  [Coalgebra k D] [Module.Flat k D]

/-- A monomorphism into a completely reducible comodule has a retraction. -/
theorem isSplitMono_of_isCompletelyReducible {M N : ComoduleCat.{su, sw, sy} k D}
    (hM : Comodule.IsCompletelyReducible k D M) (i : N ⟶ M) [Mono i] : IsSplitMono i := by
  let : AddCommGroup D := Module.addCommMonoidToAddCommGroup k
  have hi := (ModuleCat.mono_iff_injective _).mp ((forget₂ _ (ModuleCat.{sy} k)).map_mono i)
  -- Expose the underlying linear map for forget₂_moduleCat_map.
  change Function.Injective ((forget₂ _ (ModuleCat k)).map i).hom at hi
  rw [forget₂_moduleCat_map] at hi
  obtain ⟨P, hP⟩ := Comodule.isCompletelyReducible_iff_forall_exists_hom.mp hM
    (Comodule.Hom.range (ComoduleCat.hom k D i))
  let r : M ⟶ N := ofHom (R := k) (C := D)
    (Comodule.Hom.codRestrictOfInjective P (ComoduleCat.hom k D i) hi fun m ↦
    LinearMap.mem_range.mpr (Comodule.Hom.mem_range.mp (hP.map_mem m)))
  refine ⟨⟨⟨r, ?_⟩⟩⟩
  ext n
  apply hi
  exact (Comodule.Hom.codRestrictOfInjective_comp_apply P (ComoduleCat.hom k D i) hi _ (i n)).trans
    (hP.map_id (i n) (Comodule.Hom.mem_range_self (ComoduleCat.hom k D i) n))

/-- An epimorphism from a completely reducible comodule has a section. -/
theorem isSplitEpi_of_isCompletelyReducible {V W : ComoduleCat.{su, sw, sy} k D}
    (hV : Comodule.IsCompletelyReducible k D V) (g : V ⟶ W) [Epi g] : IsSplitEpi g := by
  let : AddCommGroup D := Module.addCommMonoidToAddCommGroup k
  exact (TauCeti.kernelSequence_shortExact g).isSplitMono_f_iff_isSplitEpi_g.mp
    (isSplitMono_of_isCompletelyReducible hV (kernel.ι g))

end Split

section LinearlyReductive

variable {k : Type su} [Field k] {D : Type sw} [AddCommMonoid D] [Module k D]
  [Coalgebra k D]

/-- Every comodule over a linearly reductive coalgebra is injective. -/
theorem injective_of_isLinearlyReductive (hD : Coalgebra.IsLinearlyReductive.{su, sw, su} k D)
    (V : ComoduleCat.{su, sw, sy} k D) : Injective V := by
  let : AddCommGroup D := Module.addCommMonoidToAddCommGroup k
  exact (injective_iff_forall_isSplitMono V).2 fun _ i _ ↦
    isSplitMono_of_isCompletelyReducible hD.isCompletelyReducible i

/-- Every epimorphism of comodules over a linearly reductive coalgebra has a section. -/
theorem isSplitEpi_of_isLinearlyReductive (hD : Coalgebra.IsLinearlyReductive.{su, sw, su} k D)
    {V W : ComoduleCat.{su, sw, sy} k D} (g : V ⟶ W) [Epi g] : IsSplitEpi g := by
  let : AddCommGroup D := Module.addCommMonoidToAddCommGroup k
  exact isSplitEpi_of_isCompletelyReducible hD.isCompletelyReducible g

end LinearlyReductive

end TauCeti.ComoduleCat
