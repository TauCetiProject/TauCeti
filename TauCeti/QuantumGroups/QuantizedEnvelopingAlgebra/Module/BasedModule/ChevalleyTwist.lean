/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.BasedModule.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Crystal.ChevalleyTwist

/-!
# The Chevalley twist of a based module

Let `M` be a based module over a quantized enveloping algebra, with basis `b` and bar map `ψ`. Its
twist `^ωM` by the Chevalley involution `ω` is a based module with the same basis and the same bar
map, and conversely. Lusztig's operators `lusztigF` and `lusztigE` of `^ωM` are the operators
`lusztigE` and `lusztigF` of `M`. So if `M` is based for all simple roots and `q` is generic, the
crystal of `^ωM` is the dual of the crystal of `M`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule.chevalleyTwistStrictIso`: the strict isomorphism
  from the dual of the crystal of `M` to the crystal of `^ωM`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isBasedModule_chevalleyTwist_iff`: the twist is a based module
  if and only if `M` is one.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule.isCrystalBasis_univ`: the crystal basis of a
  module that is based for all simple roots, with operators indexed by the simple roots.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  3.1.3 and 27.1.2.
* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §7.4.
-/

public section

open _root_.Module Submodule

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {M I : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {A O : Type*} [CommSemiring A] [Algebra A K] [Module A M] [IsScalarTower A K M] [CommRing O]
  [IsLocalRing O] [Algebra O K] [Module O M] [IsScalarTower O K M] {σ : K →+* K} {ψ : M →ₛₗ[σ] M}
  {b : Basis I K M}

local notation "ω" => chevalleyTwist D q M

omit [DecidableEq ι] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] [IsLocalRing O] in
/-- The `O`-span of the basis `b`, transported to the twist. -/
private theorem map_span_range [Module O (ChevalleyTwist D q M)]
    [IsScalarTower O K (ChevalleyTwist D q M)] :
    (span O (Set.range b)).map ((ω).restrictScalars O).toLinearMap =
      span O (Set.range (b.map ω)) := by
  rw [map_span, b.coe_map, Set.range_comp]
  -- The restriction of `ω` to `O` is the same function as `ω`.
  rfl

section Twist

variable [Module A (ChevalleyTwist D q M)] [IsScalarTower A K (ChevalleyTwist D q M)]
  [Module O (ChevalleyTwist D q M)] [IsScalarTower O K (ChevalleyTwist D q M)]

/-- **The Chevalley twist of a based module.** Let `M` and its twist be integrable along `J`, with
`qᵢ` generic for `i ∈ J`. The basis `b` with the map `ψ` makes the twist a based module if and only
if it makes `M` one. Here `b` and `ψ` are transported along the identity map from `M` to its
twist. -/
theorem isBasedModule_chevalleyTwist_iff {J : Set ι} (hM : IsIntegrableAlong D q M J)
    (hM' : IsIntegrableAlong D q (ChevalleyTwist D q M) J)
    (hgen : ∀ i ∈ J, IsGenericQuantumParameter (q ^ D.symmetrizer i)) :
    IsBasedModule hM' hgen A O ((ω).toLinearMap.comp (ψ.comp (ω).symm.toLinearMap)) (b.map ω) ↔
      IsBasedModule hM hgen A O ψ b := by
  have hr : ω '' Set.range b = Set.range (b.map ω) := by rw [b.coe_map, Set.range_comp]
  have key := isCrystalBasis_chevalleyTwist_lusztig_iff (O := O) (L := span O (Set.range b))
    (B := Set.range b) (g := ((↑) : J → ι))
    (fun i => hM.mono (Set.singleton_subset_iff.mpr i.property))
    (fun i => hM'.mono (Set.singleton_subset_iff.mpr i.property)) fun i => hgen i i.property
  rw [map_span_range, hr] at key
  exact ⟨fun h => ⟨isBarBasis_chevalleyTwist_iff.mp h.toIsBarBasis, key.mp h.isCrystalBasis⟩,
    fun h => ⟨h.toIsBarBasis.chevalleyTwist, key.mpr h.isCrystalBasis⟩⟩

end Twist

/-! ### The crystal -/

section Crystal

variable (hM : IsIntegrable D q M) (hq : IsGenericQuantumParameter q)

/-- The crystal basis of a module that is based for all simple roots, for generic `q`, with
operators indexed by the simple roots. -/
theorem IsBasedModule.isCrystalBasis_univ
    (h : IsBasedModule (hM.isIntegrableAlong Set.univ) (fun i _ => hq.pow (D.symmetrizer_pos i))
      A O ψ b) :
    IsCrystalBasis
      (fun i => lusztigF D q M i (hM.isIntegrableAlong {i}) (hq.pow (D.symmetrizer_pos i)))
      (fun i => lusztigE D q M i (hM.isIntegrableAlong {i}) (hq.pow (D.symmetrizer_pos i)))
      (weightSpace D q M) (span O (Set.range b)) (Set.range b) :=
  h.isCrystalBasis.comp_index fun i => ⟨i, Set.mem_univ i⟩

variable [Module A (ChevalleyTwist D q M)] [IsScalarTower A K (ChevalleyTwist D q M)]
  [Module O (ChevalleyTwist D q M)] [IsScalarTower O K (ChevalleyTwist D q M)]

/-- **The Chevalley twist** of a module that is based for all simple roots, for generic `q`, is a
based module with the same basis and the same bar map. -/
theorem IsBasedModule.chevalleyTwist
    (h : IsBasedModule (hM.isIntegrableAlong Set.univ) (fun i _ => hq.pow (D.symmetrizer_pos i))
      A O ψ b) :
    IsBasedModule (hM.chevalleyTwist.isIntegrableAlong Set.univ)
      (fun i _ => hq.pow (D.symmetrizer_pos i)) A O
      ((ω).toLinearMap.comp (ψ.comp (ω).symm.toLinearMap)) (b.map ω) :=
  (isBasedModule_chevalleyTwist_iff _ _ _).mpr h

/-- **The crystal of the twist of a based module** is the dual of the crystal of the module, for a
module that is based for all simple roots and generic `q`. -/
noncomputable def IsBasedModule.chevalleyTwistStrictIso
    (h : IsBasedModule (hM.isIntegrableAlong Set.univ) (fun i _ => hq.pow (D.symmetrizer_pos i))
      A O ψ b) :
    KashiwaraCrystal.StrictIso (hM.lusztigCrystal hq (h.isCrystalBasis_univ hM hq)).dual
      (hM.chevalleyTwist.lusztigCrystal hq
        ((h.chevalleyTwist hM hq).isCrystalBasis_univ hM.chevalleyTwist hq)) :=
  hM.chevalleyTwistStrictIso hq (h.isCrystalBasis_univ hM hq)
    ((h.chevalleyTwist hM hq).isCrystalBasis_univ hM.chevalleyTwist hq)
    map_span_range fun x => by simp

/-- The strict isomorphism sends the vector `b j` of `M` to the vector `b j` of the twist. -/
@[simp]
theorem IsBasedModule.chevalleyTwistStrictIso_apply
    (h : IsBasedModule (hM.isIntegrableAlong Set.univ) (fun i _ => hq.pow (D.symmetrizer_pos i))
      A O ψ b)
    (x : Set.range b) :
    (h.chevalleyTwistStrictIso hM hq x : ChevalleyTwist D q M) = ω x :=
  hM.chevalleyTwistStrictIso_apply ..

end Crystal

end TauCeti.QuantizedEnvelopingAlgebra
