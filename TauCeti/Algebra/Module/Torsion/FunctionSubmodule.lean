/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Length
public import TauCeti.RingTheory.MatlisDuality.PrincipalIdealRing

/-!
# Torsion and length comparison for submodules of functions

Let `R` be a commutative semiring, `G` a type, and `f : M →ₗ[R] N` an `R`-linear map of
coefficient modules. When `f.compLeft G : (G → M) →ₗ[R] (G → N)` preserves and reflects membership
between submodules `W ≤ (G → M)` and `V ≤ (G → N)` and `LinearMap.range f` equals
`Submodule.torsionBySet R N s` (or `Submodule.torsionBy R N a`), the restriction of `f.compLeft G`
to `W →ₗ[R] V` has image equal to the corresponding torsion submodule of `V`. Over a commutative
ring, when `f` is injective, this identifies `Module.length R W` with the length of that torsion
submodule and bounds `Module.length R W ≤ Module.length R V`.

For an integral domain `O` with fraction field `K` and `a ≠ 0`, specializing `f` to
`TauCeti.divQuotient a` compares reflected function submodules with coefficients in
`O ⧸ Ideal.span {a}` and `K ⧸ O`. Since `LinearMap.range_compLeft_eq_torsionBySet` propagates the
range condition to `f.compLeft I`, all results apply directly to functions `G → I → M`.

## Provenance

Adapted and generalized from `New.Selmer.range_restrict_compLeft_eq_torsionBy` in
`src/Lib/General/Algebra/BlockFittingBound.lean` and `New.Selmer.range_selmerModuleMapOfInjective`,
`New.Selmer.length_torsionBy_selmerModule`,
`New.Selmer.length_torsionBy_selmerModule_divisibleQuot`, and
`New.Selmer.length_selmerModule_le_divisibleQuot` in
`src/Lib/GaloisRep/Main/DivisibleSelmerModules.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commits `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe` and
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

section Semiring

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- If `f` has image `torsionBySet R N s`, then `f.compLeft I` has image
`torsionBySet R (I → N) s`. -/
theorem LinearMap.range_compLeft_eq_torsionBySet (I : Type*) {f : M →ₗ[R] N} {s : Set R}
    (hf : LinearMap.range f = Submodule.torsionBySet R N s) :
    LinearMap.range (f.compLeft I) = Submodule.torsionBySet R (I → N) s := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨z, rfl⟩
    exact (Submodule.mem_torsionBySet_iff _ _).mpr fun r ↦ funext fun i ↦
      (Submodule.mem_torsionBySet_iff _ _).mp (hf ▸ LinearMap.mem_range_self f (z i)) r
  · choose z hz using fun i ↦ hf.symm ▸ (Submodule.mem_torsionBySet_iff _ _).mpr fun r ↦
      congrFun ((Submodule.mem_torsionBySet_iff _ _).mp hy r) i
    exact ⟨z, funext hz⟩

/-- If `f` has image `torsionBy R N a`, then `f.compLeft I` has image `torsionBy R (I → N) a`. -/
theorem LinearMap.range_compLeft_eq_torsionBy (I : Type*) {f : M →ₗ[R] N} {a : R}
    (hf : LinearMap.range f = Submodule.torsionBy R N a) :
    LinearMap.range (f.compLeft I) = Submodule.torsionBy R (I → N) a := by
  simpa only [Submodule.torsionBySet_singleton_eq] using
    LinearMap.range_compLeft_eq_torsionBySet I (s := {a}) (by simpa using hf)

namespace TauCeti

open Submodule

variable {G : Type*} {f : M →ₗ[R] N} {W : Submodule R (G → M)} {V : Submodule R (G → N)}

/-- If `f` has image `torsionBySet R N s` and `f.compLeft G` preserves and reflects membership
between `W` and `V`, then its restriction `W →ₗ[R] V` has image `torsionBySet R V s`. -/
theorem range_restrict_compLeft_eq_torsionBySet {s : Set R}
    (hf : LinearMap.range f = torsionBySet R N s)
    (hmem : ∀ z : G → M, f.compLeft G z ∈ V ↔ z ∈ W) :
    LinearMap.range ((f.compLeft G).restrict fun z hz ↦ (hmem z).mpr hz) =
      torsionBySet R V s := by
  ext ⟨y, hy⟩
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨z, hz⟩
    rw [← hz, mem_torsionBySet_iff]
    intro r
    exact Subtype.ext <| (mem_torsionBySet_iff _ _).mp
      (LinearMap.range_compLeft_eq_torsionBySet G hf ▸
        LinearMap.mem_range_self (f.compLeft G) z.val) r
  · have hy' : y ∈ torsionBySet R (G → N) s :=
      (mem_torsionBySet_iff _ _).mpr fun r ↦
        congrArg Subtype.val ((mem_torsionBySet_iff _ _).mp h r)
    obtain ⟨z, hz⟩ : y ∈ LinearMap.range (f.compLeft G) :=
      (LinearMap.range_compLeft_eq_torsionBySet G hf).symm ▸ hy'
    exact ⟨⟨z, (hmem z).mp (hz.symm ▸ hy)⟩, Subtype.ext hz⟩

/-- If `f` has image `torsionBy R N a` and `f.compLeft G` preserves and reflects membership
between `W` and `V`, then its restriction `W →ₗ[R] V` has image `torsionBy R V a`. -/
theorem range_restrict_compLeft_eq_torsionBy {a : R}
    (hf : LinearMap.range f = torsionBy R N a)
    (hmem : ∀ z : G → M, f.compLeft G z ∈ V ↔ z ∈ W) :
    LinearMap.range ((f.compLeft G).restrict fun z hz ↦ (hmem z).mpr hz) =
      torsionBy R V a := by
  simpa only [torsionBySet_singleton_eq] using
    range_restrict_compLeft_eq_torsionBySet (s := {a}) (by simpa using hf) hmem

end TauCeti

end Semiring

namespace TauCeti

open Submodule

section Length

variable {R M N G : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {f : M →ₗ[R] N}
  {W : Submodule R (G → M)} {V : Submodule R (G → N)}

/-- If `f` is injective with image `torsionBySet R N s` and `f.compLeft G` preserves and reflects
membership between `W` and `V`, then `torsionBySet R V s` has the same length as `W`. -/
theorem length_torsionBySet_eq_of_compLeft {s : Set R}
    (hf_inj : Function.Injective f) (hf_range : LinearMap.range f = torsionBySet R N s)
    (hmem : ∀ z : G → M, f.compLeft G z ∈ V ↔ z ∈ W) :
    Module.length R (torsionBySet R V s) = Module.length R W := by
  rw [← range_restrict_compLeft_eq_torsionBySet hf_range hmem]
  exact (LinearEquiv.ofInjective ((f.compLeft G).restrict fun z hz ↦ (hmem z).mpr hz)
    fun _ _ h ↦ Subtype.ext (hf_inj.comp_left (congrArg Subtype.val h))).length_eq.symm

/-- If `f` is injective with image `torsionBy R N a` and `f.compLeft G` preserves and reflects
membership between `W` and `V`, then `torsionBy R V a` has the same length as `W`. -/
theorem length_torsionBy_eq_of_compLeft {a : R}
    (hf_inj : Function.Injective f) (hf_range : LinearMap.range f = torsionBy R N a)
    (hmem : ∀ z : G → M, f.compLeft G z ∈ V ↔ z ∈ W) :
    Module.length R (torsionBy R V a) = Module.length R W := by
  rw [← range_restrict_compLeft_eq_torsionBy hf_range hmem]
  exact (LinearEquiv.ofInjective ((f.compLeft G).restrict fun z hz ↦ (hmem z).mpr hz)
    fun _ _ h ↦ Subtype.ext (hf_inj.comp_left (congrArg Subtype.val h))).length_eq.symm

/-- If `f` is injective and `f.compLeft G` maps `W` into `V`, then `length R W ≤ length R V`. -/
theorem length_le_of_compLeft (hf_inj : Function.Injective f)
    (hmem : ∀ z ∈ W, f.compLeft G z ∈ V) :
    Module.length R W ≤ Module.length R V :=
  Module.length_le_of_injective ((f.compLeft G).restrict hmem) fun _ _ h ↦
    Subtype.ext (hf_inj.comp_left (congrArg Subtype.val h))

end Length

section DivQuotient

variable {O K G : Type*} [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  {a : O} {W : Submodule O (G → O ⧸ Ideal.span {a})}
  {V : Submodule O (G → K ⧸ LinearMap.range (Algebra.linearMap O K))}

/-- For `a ≠ 0`, the `a`-torsion of `V ≤ (G → K ⧸ O)` has the same length as `W ≤ (G → O ⧸ (a))`
when `(divQuotient a).compLeft G` preserves and reflects membership. -/
theorem length_torsionBy_eq_of_compLeft_divQuotient (ha : a ≠ 0)
    (hmem : ∀ z : G → O ⧸ Ideal.span {a}, (divQuotient (K := K) a).compLeft G z ∈ V ↔ z ∈ W) :
    Module.length O (torsionBy O V a) = Module.length O W :=
  length_torsionBy_eq_of_compLeft (divQuotient_injective ha) (range_divQuotient ha) hmem

/-- For `a ≠ 0`, `length O W ≤ length O V` when `(divQuotient a).compLeft G` maps `W` into `V`. -/
theorem length_le_of_compLeft_divQuotient (ha : a ≠ 0)
    (hmem : ∀ z ∈ W, (divQuotient (K := K) a).compLeft G z ∈ V) :
    Module.length O W ≤ Module.length O V :=
  length_le_of_compLeft (divQuotient_injective ha) hmem

end DivQuotient

end TauCeti
