/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.GaloisSet.Wreath
import TauCeti.GroupTheory.GroupAction.FibreLift.Stabilizer
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Counting wreath Galois sets with given base and fiber

Let `ρ₀` be a transitive Galois set of size `n` over `K`, let `L` be the field fixed by the
stabilizer of a label `i₀`, and let `χ` be a Galois set of size `m` over `L`. There are
`(m!) ^ (n - 1)` wreath Galois sets with base `ρ₀` in which the Galois group of `L` acts on the
fiber over `i₀` through `χ` (`TauCeti.WreathGaloisSet.natCard_base_fiber`). In terms of étale
algebras, a tower `M / L / K` with `L` a field is determined by `L / K` and `M / L`, and the count
is the number of ways to label the fibers over the other embeddings of `L`.

The group theory is the classification of the lifts of a transitive action with prescribed
action of a stabilizer (`TauCeti.fiberLiftEquiv`). The topological input is that every
such lift is continuous: a homomorphism to the permutations of `Fin n × Fin m` lifting a transitive
Galois set has open kernel as soon as its restriction to the fiber over one label does
(`TauCeti.WreathGaloisSet.isOpen_ker_of_isTransitive`).

## References

* M. M. Wood, *Mass formulas for local Galois representations to wreath products and cross
  products*, Algebra & Number Theory **2** (2008), 391–405, Lemma 2.2.
-/

public section

noncomputable section

namespace TauCeti

namespace WreathGaloisSet

open IntermediateField _root_.MulAction
open scoped Nat

universe u

variable {K : Type u} [Field K] {m n : ℕ} {ρ₀ : GaloisSet K n} {i₀ : Fin n}

/-- A permutation representation of the Galois group on `Fin n × Fin m` that lifts a transitive
Galois set `ρ₀` has open kernel if the Galois group of the fixed field of the stabilizer of `i₀`
acts on the fiber over `i₀` with open kernel. -/
theorem isOpen_ker_of_isTransitive (hρ₀ : ρ₀.IsTransitive)
    (χ : RelativeGaloisSet (letI := ρ₀.mulAction
      fixedField (stabilizer Gal(SeparableClosure K/K) i₀)) m)
    {ρ : Gal(SeparableClosure K/K) →* Equiv.Perm (Fin n × Fin m)}
    (hbase : ∀ σ x, (ρ σ x).1 = ρ₀.val σ x.1)
    (hfiber : ∀ σ j, ρ σ.val (i₀, j) = (i₀, χ.val σ j)) :
    IsOpen (ρ.ker : Set Gal(SeparableClosure K/K)) := by
  let := ρ₀.mulAction
  let := MulAction.compHom (Fin n × Fin m) ρ
  have hsmul (σ : Gal(SeparableClosure K/K)) (x : Fin n × Fin m) : σ • x = ρ σ x :=
    MulAction.compHom_smul_def ρ σ x
  have hL := ρ₀.fixingSubgroup_fixedField_stabilizer i₀
  -- The stabilizer of a point over `i₀` contains the kernel of `χ`, which is open.
  have h₀ (j : Fin m) :
      IsOpen (stabilizer Gal(SeparableClosure K/K) (i₀, j) : Set Gal(SeparableClosure K/K)) := by
    refine Subgroup.isOpen_mono (H₁ := χ.val.ker.map (Subgroup.subtype _)) ?_ ?_
    · rintro _ ⟨σ, hσ, rfl⟩
      rw [mem_stabilizer_iff, hsmul, Subgroup.subtype_apply, hfiber, MonoidHom.mem_ker.1 hσ,
        Equiv.Perm.one_apply]
    · refine Subgroup.isOpen_map_subtype ?_ χ.property
      rw [hL]
      exact ρ₀.isOpen_stabilizer i₀
  -- Every other point is a translate of one over `i₀`, so its stabilizer is a conjugate.
  have h (x : Fin n × Fin m) :
      IsOpen (stabilizer Gal(SeparableClosure K/K) x : Set Gal(SeparableClosure K/K)) := by
    obtain ⟨σ, hσ⟩ := (GaloisSet.isTransitive_iff _).1 hρ₀ x.1 i₀
    have hx : x = σ⁻¹ • (i₀, (ρ σ x).2) := by
      rw [eq_inv_smul_iff, hsmul, ← hσ, ← hbase]
    rw [hx, stabilizer_smul_eq_stabilizer_map_conj, MulEquiv.toMonoidHom_eq_coe,
      Subgroup.isOpen_map_conj_iff]
    exact h₀ _
  have := continuousSMul_iff_stabilizer_isOpen.2 h
  have hker : ρ.ker = (toPermHom Gal(SeparableClosure K/K) (Fin n × Fin m)).ker :=
    congrArg MonoidHom.ker <| MonoidHom.ext fun σ ↦ Equiv.ext fun x ↦ by
      rw [toPermHom_apply, toPerm_apply, hsmul]
  rw [hker]
  exact isOpen_ker_toPermHom Gal(SeparableClosure K/K) (Fin n × Fin m)

/-- **Wood's fiber count.** Let `ρ₀` be a transitive Galois set of size `n`, `L` the fixed field of
the stabilizer of a label `i₀`, and `χ` a Galois set of size `m` over `L`. The wreath Galois sets
with base `ρ₀` that act on the fiber over `i₀` through `χ` number `(m!) ^ (n - 1)`: one labelling
of each other fiber.

The condition on the fiber is stated pointwise, because `ρ.fiber i₀` is a Galois set over
`ρ.baseField i₀`, which is `L` only through the equation `ρ.base = ρ₀`. -/
theorem natCard_base_fiber [NeZero m] (hρ₀ : ρ₀.IsTransitive)
    (χ : RelativeGaloisSet (letI := ρ₀.mulAction
      fixedField (stabilizer Gal(SeparableClosure K/K) i₀)) m) :
    Nat.card {ρ : WreathGaloisSet K m n //
      ρ.base = ρ₀ ∧ ∀ σ j, ρ.val σ.val (i₀, j) = (i₀, χ.val σ j)} = m ! ^ (n - 1) := by
  let := ρ₀.mulAction
  have : IsPretransitive Gal(SeparableClosure K/K) (Fin n) := ρ₀.isTransitive_def.1 hρ₀
  have hL := ρ₀.fixingSubgroup_fixedField_stabilizer i₀
  -- Read `χ` as a representation of the stabilizer of `i₀`, and forget continuity.
  let χ' := χ.val.comp (MulEquiv.subgroupCongr hL.symm).toMonoidHom
  have hχ {ρ : Gal(SeparableClosure K/K) →* Equiv.Perm (Fin n × Fin m)} :
      (∀ (σ : stabilizer Gal(SeparableClosure K/K) i₀) j, ρ σ (i₀, j) = (i₀, χ' σ j)) ↔
        ∀ σ j, ρ σ.val (i₀, j) = (i₀, χ.val σ j) :=
    (MulEquiv.subgroupCongr hL.symm).toEquiv.forall_congr fun σ ↦ by
      simp only [χ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.toEquiv_eq_coe,
        EquivLike.coe_coe, MulEquiv.subgroupCongr_apply]
  have hbase (ρ : WreathGaloisSet K m n) :
      ρ.base = ρ₀ ↔ ∀ σ x, (ρ.val σ x).1 = σ • x.1 :=
    ⟨fun h σ x ↦ by rw [fst_val_apply, h, ρ₀.smul_def],
      fun h ↦ GaloisSet.ext fun σ i ↦ by rw [base_val_apply, h, ρ₀.smul_def]⟩
  have hcard := natCard_fiberLift χ'
  rw [Nat.card_fin, Nat.card_fin] at hcard
  rw [← hcard]
  exact Nat.card_congr
    { toFun ρ := ⟨ρ.val.val, (hbase _).1 ρ.property.1, hχ.2 ρ.property.2⟩
      invFun a :=
        have ha := hχ.1 a.property.2
        let ρ : WreathGaloisSet K m n := ⟨a.val,
          isOpen_ker_of_isTransitive hρ₀ χ
            (fun σ x ↦ by rw [a.property.1, ρ₀.smul_def]) ha,
          fun σ x y h ↦ by rw [a.property.1, a.property.1, h]⟩
        ⟨ρ, (hbase ρ).2 a.property.1, ha⟩
      left_inv _ := rfl
      right_inv _ := rfl }

end WreathGaloisSet

end TauCeti
