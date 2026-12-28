/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Algebra.Group.Pi.Lemmas
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.Algebra.Group.Subgroup.Pi
import TauCeti.GroupTheory.DerivedCentralQuotient

/-!
# Detecting a simple quotient on a direct factor

A surjection from a product onto a simple group that is nontrivial on a nonabelian simple
factor comes from that factor alone. The detection hypothesis matters for infinite products,
where the single-coordinate subgroups need not generate. For an isomorphism of direct powers
one can always detect a given input factor in some output coordinate.
-/

public section

namespace MonoidHom

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {S : Type*} [Group S]

/-- If a simple quotient detects a nonabelian simple direct factor, it is projection onto
that factor followed by an isomorphism. The other factors are arbitrary. -/
theorem exists_mulEquiv_apply_eq_of_mulSingle_ne_one [DecidableEq ι] [IsSimpleGroup S]
    (f : (∀ i, G i) →* S) (hf : Function.Surjective f) {i : ι} [IsSimpleGroup (G i)]
    (hi : ¬ IsMulCommutative (G i)) {x : G i} (hx : f (Pi.mulSingle i x) ≠ 1) :
    ∃ e : G i ≃* S, ∀ y, e (y i) = f y := by
  let p := Pi.evalMonoidHom G i
  have hp : Function.Surjective p := Function.surjective_eval i
  -- A full projection of the kernel would put the entire factor in the kernel.
  have hle : f.ker ≤ p.ker := by
    apply (Subgroup.map_eq_bot_iff _).mp
    refine ((f.normal_ker.map p hp).eq_bot_or_eq_top).resolve_right fun htop ↦ ?_
    have h := Subgroup.Normal.commutator_map_eval_le_comap_mulSingle f.ker i
    have := TauCeti.IsSimpleGroup.isPerfect_of_not_isMulCommutative hi
    rw [htop, ← commutator_def, Group.IsPerfect.commutator_eq_top] at h
    exact hx (h (Subgroup.mem_top x))
  obtain ⟨g, hg, -⟩ := (p.existsUnique_comp_eq_iff_ker_le f hf).mpr hle
  have hgf (y) : g (f y) = y i := DFunLike.congr_fun hg y
  have hsurj : Function.Surjective g :=
    Function.Surjective.of_comp (g := f) (by change Function.Surjective (g.comp f); rwa [hg])
  have hinj : Function.Injective g := by
    apply g.ker_eq_bot_iff.mp
    refine g.normal_ker.eq_bot_or_eq_top.resolve_right fun htop ↦ ?_
    obtain ⟨a, ha⟩ := exists_ne (1 : G i)
    obtain ⟨b, rfl⟩ := hsurj a
    exact ha (mem_ker.mp (htop ▸ Subgroup.mem_top b))
  exact ⟨(MulEquiv.ofBijective g ⟨hinj, hsurj⟩).symm, fun y ↦
    (MulEquiv.symm_apply_eq _).mpr (hgf y).symm⟩

end MonoidHom
