/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.Nielsen.Theorem
public import TauCeti.GroupTheory.Automorphism.Outer.Basic
import TauCeti.GroupTheory.FreeGroup.Basic

/-!
# Nielsen equivalence and automorphism orbits

Two finite tuples in a group are connected by elementary Nielsen transformations exactly
when their lifts lie in the same orbit under automorphisms of the free group
(`TauCeti.FreeGroup.reflTransGen_nielsenStep_iff_mem_orbit`). This uses Nielsen's generation
theorem and the convention that an automorphism acts by precomposition with its inverse.

For generating tuples the same test works on conjugacy classes under outer automorphisms
(`TauCeti.FreeGroup.reflTransGen_nielsenStep_iff_mem_outerAut_orbit`). Indeed, simultaneous
conjugation by any element of the generated subgroup is itself a sequence of Nielsen moves.
-/

public section

namespace TauCeti.FreeGroup

open _root_.FreeGroup Relation _root_.MulAction _root_.MonoidHom

variable {ι G : Type*} [DecidableEq ι] [Finite ι] [Group G] {t u : ι → G}

/-- Nielsen equivalence of finite tuples is orbit equivalence of the corresponding
homomorphisms under the based action of the free group's automorphism group. -/
theorem reflTransGen_nielsenStep_iff_mem_orbit :
    ReflTransGen NielsenStep t u ↔ lift u ∈ orbit (MulAut (FreeGroup ι)) (lift t) := by
  rw [reflTransGen_nielsenStep_iff_exists_mulAut, mem_orbit_iff]
  simp only [mulAut_smul_eq_comp_inv]
  exact inv_surjective.exists

/-- On finite tuples, without a generation hypothesis, the outer orbit test allows one
simultaneous conjugation in the target in addition to the elementary moves. -/
theorem mem_outerAut_orbit_iff_exists_reflTransGen_nielsenStep :
    (lift u).conjugacyClass ∈ orbit (OuterAut (FreeGroup ι)) (lift t).conjugacyClass ↔
      ∃ g : G, ReflTransGen NielsenStep t (fun i ↦ g * u i * g⁻¹) := by
  simp only [reflTransGen_nielsenStep_iff_mem_orbit, mem_orbit_iff]
  rw [QuotientGroup.mk_surjective.exists]
  simp only [ConjugacyClass.outerAut_coe_smul, ConjugacyClass.smul_conjugacyClass,
    MonoidHom.conjugacyClass_eq_iff, comp_lift, Function.comp_def, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  exact exists_comm

/-- For a generating tuple, passing to conjugacy classes and outer automorphisms preserves
and reflects Nielsen equivalence. Only the starting tuple needs to generate. -/
theorem reflTransGen_nielsenStep_iff_mem_outerAut_orbit
    (ht : Subgroup.closure (Set.range t) = ⊤) :
    ReflTransGen NielsenStep t u ↔
      (lift u).conjugacyClass ∈ orbit (OuterAut (FreeGroup ι)) (lift t).conjugacyClass := by
  rw [mem_orbit_symm, mem_outerAut_orbit_iff_exists_reflTransGen_nielsenStep]
  constructor
  · intro h
    exact ⟨1, by simpa using h.nielsenStep_symm⟩
  · rintro ⟨g, h⟩
    have hg : g ∈ Subgroup.closure (Set.range t) := ht.symm ▸ Subgroup.mem_top g
    exact (reflTransGen_nielsenStep_conj hg).trans h.nielsenStep_symm

end TauCeti.FreeGroup
