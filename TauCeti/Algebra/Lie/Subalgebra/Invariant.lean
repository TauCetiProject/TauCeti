/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Quotient
import TauCeti.Algebra.Lie.Subalgebra.Automorphism
import TauCeti.LinearAlgebra.Eigenspace.Trace
import TauCeti.RepresentationTheory.Invariants.Semisimple

/-!
# Lie subalgebras stable under a semisimple group of automorphisms

Let a group `Γ` act on a finite-dimensional Lie algebra `L` over a field of characteristic zero by
automorphisms, such that `L` is a semisimple representation of `Γ`. Let `P` be a Lie subalgebra that
`Γ` preserves and that contains the eigenspaces of `ad d` for the nonnegative integers, for an
element `d` such that `ad d` is diagonalizable with integral eigenvalues. For example `L` can be the
Lie algebra of a reductive group and `P` that of a parabolic subgroup. If each vector of `P` that
`Γ` fixes is central in `L`, then `P = L`.

For the proof, let `χ` be the character of `P` that sends `x` to the trace of `ad x` on `L / P`.
It is invariant under `Γ`. If `P ≠ L`, then `χ d` is a sum of negative integers, so `χ ≠ 0`. As `L`
is semisimple, `d` is congruent modulo the kernel of `χ` to a vector `u` of `P` that `Γ` fixes. But
`u` is central, so `χ u = 0`.

## Main results

* `LieSubalgebra.eq_top_of_forall_mem_center`: the statement above.

## References

* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003–2004), for completely
  reducible subgroups of reductive groups and the parabolic subgroups that contain them.
-/

public section

open Module Module.End LieSubmodule.Quotient

namespace LieSubalgebra

/-- The trace of the action of `P` on `L / P` is invariant under a group of automorphisms of `L`
that preserves `P`. -/
private theorem trace_toEnd_quotient_map {k L Γ : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [Group Γ] {ρ : Representation k Γ L} (hρ : ∀ γ x y, ρ γ ⁅x, y⁆ = ⁅ρ γ x, ρ γ y⁆)
    {P : LieSubalgebra k L} (hP : ∀ γ, ∀ x ∈ P, ρ γ x ∈ P) (γ : Γ) (x : P) :
    LinearMap.trace k _
        (LieModule.toEnd k P (L ⧸ P.toLieSubmodule) ⟨ρ γ x, hP γ x x.property⟩) =
      LinearMap.trace k _ (LieModule.toEnd k P (L ⧸ P.toLieSubmodule) x) := by
  let e : L ≃ₗ⁅k⁆ L := LieEquiv.ofBijective { toLinearMap := ρ γ, map_lie' := hρ γ _ _ }
    (ρ.apply_bijective γ)
  have he (v : L) : e v = ρ γ v := LieEquiv.ofBijective_apply _ _ v
  have heP : P.map e = P := map_eq_of_mem e (fun x hx ↦ he x ▸ hP γ x hx) fun y hy ↦ by
    have : e.symm y = ρ γ⁻¹ y := by rw [e.symm_apply_eq, he, Representation.self_inv_apply]
    exact this ▸ hP γ⁻¹ y hy
  have hex : e.ofSubalgebras P P heP x = ⟨ρ γ x, hP γ x x.property⟩ :=
    Subtype.ext ((LieEquiv.ofSubalgebras_apply ..).trans (he x))
  rw [← e.trace_toEnd_quotient_ofSubalgebras heP x, hex]

variable {k L Γ : Type*} [Field k] [CharZero k] [LieRing L]
  [LieAlgebra k L] [FiniteDimensional k L] [Group Γ] {ρ : Representation k Γ L}

/-- **Lie subalgebras stable under a semisimple group with central invariants.** Let `L` be a
finite-dimensional Lie algebra in characteristic zero, with a semisimple action of a group `Γ` by
automorphisms. Let `P` be a Lie subalgebra that `Γ` preserves, and let `d` be an element such that
`L` is the sum of the eigenspaces of `ad d` for integers and `P` contains those for the nonnegative
integers. If each vector of `P` fixed by `Γ` is central in `L`, then `P = L`. -/
theorem eq_top_of_forall_mem_center
    [ρ.IsSemisimpleRepresentation] (hρ : ∀ γ x y, ρ γ ⁅x, y⁆ = ⁅ρ γ x, ρ γ y⁆)
    {P : LieSubalgebra k L} (hP : ∀ γ, ∀ x ∈ P, ρ γ x ∈ P) {d : L}
    (hd : ⨆ n : ℤ, eigenspace (LieAlgebra.ad k L d) (n : k) = ⊤)
    (hdP : ∀ n : ℤ, 0 ≤ n → eigenspace (LieAlgebra.ad k L d) (n : k) ≤ P.toSubmodule)
    (hc : ∀ x ∈ ρ.invariants, x ∈ P → x ∈ LieAlgebra.center k L) : P = ⊤ := by
  by_contra hne
  have hdP' : d ∈ P := hdP 0 le_rfl (by simp)
  let χ : P →ₗ[k] k := LinearMap.trace k _ ∘ₗ
    (LieModule.toEnd k P (L ⧸ P.toLieSubmodule) : P →ₗ[k] Module.End k (L ⧸ P.toLieSubmodule))
  have hχ (x : P) : χ x = LinearMap.trace k _ (LieModule.toEnd k P (L ⧸ P.toLieSubmodule) x) := by
    simp [χ]
  have hχρ (γ : Γ) (x : P) : χ ⟨ρ γ x, hP γ x x.property⟩ = χ x := by
    rw [hχ, hχ, trace_toEnd_quotient_map hρ hP]
  -- The action of `P` on `L / P` is induced by the bracket of `L`.
  have hmk (x : P) (y : L) : LieModule.toEnd k P (L ⧸ P.toLieSubmodule) x (mk' _ y) =
      mk' P.toLieSubmodule ⁅(x : L), y⁆ := by
    rw [LieModule.toEnd_apply_apply, ← LieModuleHom.map_lie, coe_bracket_of_module]
  have hχd : χ ⟨d, hdP'⟩ ≠ 0 := by
    have : Nontrivial (L ⧸ P.toLieSubmodule) :=
      Submodule.Quotient.nontrivial_iff.mpr fun h ↦ hne (toSubmodule_injective h)
    obtain ⟨n, hn, h⟩ := Module.End.exists_trace_eq_intCast_neg
        (f := LieModule.toEnd k P (L ⧸ P.toLieSubmodule) ⟨d, hdP'⟩) <| by
      rw [eq_top_iff, ← LinearMap.range_eq_top (f := (mk' P.toLieSubmodule : L →ₗ[k] _)).mpr
        (surjective_mk' _), LinearMap.range_eq_map, ← hd, Submodule.map_iSup]
      refine iSup_le fun n ↦ Submodule.map_le_iff_le_comap.mpr fun x hx ↦ ?_
      rw [Submodule.mem_comap, LieModuleHom.coe_toLinearMap]
      rcases lt_or_ge n 0 with hn | hn
      · refine Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn ?_)
        rw [mem_eigenspace_iff, hmk, ← LieAlgebra.ad_apply k, mem_eigenspace_iff.mp hx, map_smul]
      · rw [(mk_eq_zero _).mpr (hdP n hn hx)]
        exact zero_mem _
    rw [hχ, h]
    exact Int.cast_ne_zero.mpr hn.ne
  let W : Subrepresentation ρ :=
    { toSubmodule := (LinearMap.ker χ).map P.toSubmodule.subtype
      apply_mem_toSubmodule := by
        rintro γ _ ⟨x, hx, rfl⟩
        exact ⟨⟨ρ γ x, hP γ x x.property⟩, (hχρ γ x).trans hx, rfl⟩ }
  obtain ⟨u, hu, y, hy, hyd⟩ := W.exists_mem_invariants_sub_mem (v := d) fun γ ↦
    ⟨⟨ρ γ d, hP γ d hdP'⟩ - ⟨d, hdP'⟩, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hχρ γ ⟨d, hdP'⟩, rfl⟩
  -- The invariant vector `u` lies in `P`, and `χ` takes the same value there as at `d`.
  have huy : u = d - y := (sub_sub_cancel d u).symm.trans (congrArg (d - ·) hyd.symm)
  have huP : u ∈ P := huy ▸ sub_mem hdP' y.property
  have hu0 : χ ⟨u, huP⟩ = 0 := by
    have : LieModule.toEnd k P (L ⧸ P.toLieSubmodule) ⟨u, huP⟩ = 0 := by
      refine LinearMap.ext fun z ↦ ?_
      obtain ⟨z, rfl⟩ := surjective_mk' _ z
      rw [hmk, ← lie_skew, hc u hu huP z, neg_zero, map_zero, LinearMap.zero_apply]
    rw [hχ, this, map_zero]
  refine hχd ?_
  have : (⟨d, hdP'⟩ : P) = ⟨u, huP⟩ + y := Subtype.ext (by simp [huy])
  rw [this, map_add, hu0, LinearMap.mem_ker.mp hy, add_zero]

end LieSubalgebra
