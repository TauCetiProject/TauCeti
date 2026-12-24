/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.RepresentationTheory.TorsionBy
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.NumberTheory.NumberField.Units.Torsion.Basic

/-!
# The Galois action on the torsion units modulo `p`

Let `L` be a number field and `G = Aut(L/K)` for a subfield `K`. The torsion units, that is, the
roots of unity of `L`, are the torsion subrepresentation of the representation of `G` on the
`ℤ`-module `(𝓞 L)ˣ`. This file describes them modulo a prime `p`, that is, after extending scalars
to a field `k` of characteristic `p`. If `L` has no primitive `p`-th root of unity they vanish. If
`L` contains a primitive `p`-th root of unity `ζ`, they form a line, spanned by the class of a
generator, on which `G` acts through its action on `ζ`, that is, through the cyclotomic character
`IsPrimitiveRoot.autToPow`.

## Main results

* `TauCeti.NumberField.Units.mem_torsionSubrepresentation_units`: the torsion subrepresentation of
  the units consists of the torsion units.
* `TauCeti.NumberField.Units.subsingleton_tensorProduct_torsion_units`: without `p`-th roots of
  unity, the torsion units vanish modulo `p`.
* `TauCeti.NumberField.Units.exists_span_eq_top_and_mem_charEigenspace_torsion_units`: with a
  primitive `p`-th root of unity, the torsion units modulo `p` are a line on which `Aut(L/K)` acts
  through the cyclotomic character.
-/

public section

open NumberField NumberField.Units Representation TensorProduct
open scoped Pointwise

namespace TauCeti.NumberField.Units

variable {K L k : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] [Field k] {p : ℕ}
  [Algebra (ZMod p) k]

omit [NumberField L] in
/-- A unit, written additively, lies in the torsion subrepresentation of the units exactly when it
is a torsion unit. -/
theorem mem_torsionSubrepresentation_units {u : Additive (𝓞 L)ˣ} :
    u ∈ (ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).torsionSubrepresentation.toSubmodule ↔
      u.toMul ∈ torsion L := by
  rw [toSubmodule_torsionSubrepresentation, ← ofMul_toMul u, ofMul_mem_torsion_int_iff,
    toMul_ofMul, torsion]

/-- **Without `p`-th roots of unity in `L`, the torsion units vanish modulo `p`**: they become zero
after extending scalars to a field `k` of characteristic `p`. -/
theorem subsingleton_tensorProduct_torsion_units (hp : p.Prime)
    (hroot : ¬ ∃ ζ : L, IsPrimitiveRoot ζ p) :
    Subsingleton (k ⊗[ℤ] (ofMulDistribMulAction (L ≃ₐ[K] L)
      (𝓞 L)ˣ).torsionSubrepresentation.toSubmodule) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x with
  | add x y hx hy => rw [hx, hy, add_zero]
  | tmul a t =>
    have htors := mem_torsionSubrepresentation_units.1 t.property
    obtain ⟨u, hu⟩ := (torsion_le_range_powMonoidHom_iff hp).2 hroot htors
    have hut : u ∈ torsion L := by
      rw [← hu, powMonoidHom_apply, torsion, CommGroup.mem_torsion, isOfFinOrder_pow] at htors
      exact (CommGroup.mem_torsion u).2 (htors.resolve_right hp.ne_zero)
    have ht : t = p • ⟨Additive.ofMul u, mem_torsionSubrepresentation_units.2 hut⟩ :=
      Subtype.ext <| by
        rw [AddSubmonoidClass.coe_nsmul, ← ofMul_pow, ← powMonoidHom_apply, hu, ofMul_toMul]
    have hpk : (p : k) = 0 := by
      rw [← map_natCast (algebraMap (ZMod p) k), ZMod.natCast_self, map_zero]
    rw [ht, TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul k, hpk, zero_smul]

/-- **With a primitive `p`-th root of unity `ζ` in `L`, the torsion units modulo `p` are a line**:
after extending scalars to a field `k` of characteristic `p`, they are spanned by one nonzero
vector, on which `Aut(L/K)` acts through its action on `ζ`. -/
theorem exists_span_eq_top_and_mem_charEigenspace_torsion_units [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) :
    ∃ v : k ⊗[ℤ] (ofMulDistribMulAction (L ≃ₐ[K] L)
        (𝓞 L)ˣ).torsionSubrepresentation.toSubmodule,
      v ≠ 0 ∧ Submodule.span k {v} = ⊤ ∧
        v ∈ ((ofMulDistribMulAction (L ≃ₐ[K] L)
          (𝓞 L)ˣ).torsionSubrepresentation.toRepresentation.baseChange k).charEigenspace
            ((Units.map (algebraMap (ZMod p) k : ZMod p →* k)).comp (hζ.autToPow K)) := by
  obtain ⟨μ, hμ⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq (torsion L)).1 inferInstance
  have hμt : μ ∈ torsion L := hμ.le (Subgroup.mem_zpowers μ)
  set T := (ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).torsionSubrepresentation
  let t₀ : T.toSubmodule := ⟨Additive.ofMul μ, mem_torsionSubrepresentation_units.2 hμt⟩
  refine ⟨1 ⊗ₜ t₀, fun h0 ↦ ?_, eq_top_iff.2 fun x _ ↦ ?_, ?_⟩
  · -- the class of `μ` is already nonzero in the units modulo `p`-th powers
    have h := congrArg (((p : ℤ) • ⊤ : Submodule ℤ (Additive (𝓞 L)ˣ)).mkQ ∘ₗ
      T.toSubmodule.subtype |>.lTensor k) h0
    rw [LinearMap.lTensor_tmul, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
      map_zero] at h
    exact one_tmul_mk_ne_zero_of_zpowers_eq_torsion hζ hμ h
  · induction x with
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | tmul a t =>
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1
        (hμ.ge (mem_torsionSubrepresentation_units.1 t.property))
      have ht : t = n • t₀ := Subtype.ext <| by
        rw [Submodule.coe_smul, ← ofMul_zpow, hn, ofMul_toMul]
      rw [ht, Submodule.mem_span_singleton]
      exact ⟨n • a, by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]⟩
  · rw [mem_charEigenspace_iff]
    intro g
    obtain ⟨n, hn⟩ : ∃ n : ℕ, μ ^ n = g • μ := by
      have hgμ : g • μ ∈ Subgroup.zpowers μ :=
        hμ.ge <| (CommGroup.mem_torsion _).2 <|
          (MulDistribMulAction.toMonoidHom (𝓞 L)ˣ g).isOfFinOrder ((CommGroup.mem_torsion μ).1 hμt)
      exact ((CommGroup.mem_torsion μ).1 hμt).mem_powers_iff_mem_zpowers.2 hgμ
    have hg : T.toRepresentation g t₀ = n • t₀ := Subtype.ext <| by
      rw [Subrepresentation.coe_toRepresentation_apply, ofMulDistribMulAction_apply_apply,
        toMul_ofMul, ← hn, ofMul_pow, AddSubmonoidClass.coe_nsmul]
    simp [hg, hζ.coe_autToPow_eq_natCast_of_smul_eq_pow hμ hn.symm, TensorProduct.tmul_smul,
      Nat.cast_smul_eq_nsmul]

end TauCeti.NumberField.Units
