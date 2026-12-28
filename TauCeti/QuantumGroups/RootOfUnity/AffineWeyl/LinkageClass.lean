/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Base
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Symmetrizer
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction.LinkageClass
public import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl.Basic
public import TauCeti.QuantumGroups.RootOfUnity.TranslationLattice
import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction.BaseChange
import TauCeti.QuantumGroups.RootOfUnity.LevelPairing.BaseChange

/-!
# Linkage classes at level `ℓ`

Let `P` be a finite reduced root datum over `ℤ` with base `b`, weight lattice `M`, Weyl group `W`, a
symmetrizer `d` and a level `ℓ > 0`, and let `M_ℓ` be the lattice spanned by the multiples `ℓ_β β`
of the roots, where `ℓ_β = ℓ / gcd(ℓ, d_β)` (`RootPairing.levelLattice`). The linkage classes of
weights for `M_ℓ` (`RootPairing.linkageClass`) are defined in `M`, without the Weyl vector `ρ`. The
level-`ℓ` affine Weyl group `W_ℓ` acts on `K ⊗ M`, for a field `K` of characteristic zero, by the
dot action `f ⬝ v = f (v + ρ) - ρ`. This file shows that the linkage class of `x`
consists of the weights in the orbit of `x` under `W_ℓ`
(`RootPairing.mem_linkageClass_levelLattice_iff`).

## References

* H. H. Andersen, *The strong linkage principle for quantum groups at roots of 1*, J. Algebra 260
  (2003), §3.
-/

public section

open TauCeti TensorProduct

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} [Finite ι]
  [P.IsReduced] [Module.Free ℤ N] [Module.Finite ℤ N] {K : Type*} [Field K] [CharZero K] {d : ι → ℕ}
  (hd : (P.baseChange K).IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ] {b : P.Base}

/-- **The linkage classes at level `ℓ` are the dot orbits of the level-`ℓ` affine Weyl group** on
the weight lattice of a reduced root datum. The group acts on `K ⊗ M` for any field `K` of
characteristic zero. The symmetrizer `d` is given for the root pairing over `K`, which has the
same symmetrizers as `P` (`RootPairing.isSymmetrizer_baseChange_iff`). -/
theorem mem_linkageClass_levelLattice_iff {x y : M} :
    y ∈ linkageClass P b (P.levelLattice d ℓ) x ↔
      ∃ f ∈ ((P.baseChange K).levelPairing hd ℓ).affineWeylGroup,
        AffineEquiv.dotAction (weylVector (P.baseChange K) (b.baseChange K)) f (1 ⊗ₜ x) =
          1 ⊗ₜ y := by
  simp only [mem_linkageClass_iff, AffineEquiv.dotAction_apply, sub_eq_iff_eq_add]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨f, hf, -, hfx⟩ :=
      (P.baseChange K).exists_mem_affineWeylGroup_levelPairing_apply_eq_smul_add hd ℓ
        (weylGroupTensorEquiv P K w)
        (P.mem_span_rootLevel_smul_root_baseChange_iff.mpr ⟨_, neg_mem hw, rfl⟩)
    refine ⟨f, hf, ?_⟩
    rw [hfx, weylGroupTensorEquiv_smul_one_tmul_add_weylVector, add_right_comm, ← tmul_add, neg_sub,
      add_sub_cancel]
  · rintro ⟨f, hf, hfx⟩
    obtain ⟨hlin, h0⟩ := ((P.baseChange K).mem_affineWeylGroup_levelPairing_iff hd ℓ).mp hf
    rw [← range_weylGroup_weightHom] at hlin
    obtain ⟨v, hv⟩ := hlin
    obtain ⟨w, rfl⟩ := (weylGroupTensorEquiv P K).surjective v
    obtain ⟨t, ht, ht0⟩ := P.mem_span_rootLevel_smul_root_baseChange_iff.mp h0
    have hlin (z : K ⊗[ℤ] M) : f.linear z = weylGroupTensorEquiv P K w • z := by
      rw [← hv, MonoidHom.domRestrict_apply, Equiv.weightHom_apply_eq_smul, ← Subgroup.smul_def]
    have hy : (1 : K) ⊗ₜ[ℤ] (latticeDotAction P b w x + t) = 1 ⊗ₜ y := by
      rw [AffineEquiv.apply_eq_linear_add f, hlin,
        weylGroupTensorEquiv_smul_one_tmul_add_weylVector, ← ht0, add_right_comm] at hfx
      rw [tmul_add]
      exact add_right_cancel hfx
    refine ⟨w, ?_⟩
    rw [← P.tensorProduct_mk_injective K hy, sub_add_cancel_left]
    exact neg_mem ht

end RootPairing
