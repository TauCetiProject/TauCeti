/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Projective.Top

/-!
# Endomorphisms with projective image

A nonzero endomorphism of an indecomposable module over a semiprimary ring is bijective
if its image is projective. This criterion rules out nonzero radical endomorphisms of
`Ae` in the construction of heredity ideals.
-/

public section

open scoped Pointwise

namespace TauCeti

variable {A : Type*} [Ring A] [IsSemiprimaryRing A]

/-- A nonzero endomorphism of an indecomposable module over a semiprimary ring is
invertible if its image is projective. No finite generation hypothesis is required. -/
theorem IsIndecomposableModule.bijective_of_projective_range {P : Type*} [AddCommGroup P]
    [Module A P] (hP : IsIndecomposableModule A P)
    {f : Module.End A P} (hf : f ≠ 0) [Module.Projective A (LinearMap.range f)] :
    Function.Bijective f := by
  have := hP.nontrivial
  have : Nontrivial (LinearMap.range f) :=
    Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hf)
  -- Splitting the surjection onto the image also proves projectivity of the source.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    f.surjective_rangeRestrict
  have hb : Function.Bijective s := hP.bijective_of_bijective_comp (g := f.rangeRestrict)
    (by rw [hs]; exact Function.bijective_id)
  have : Module.Projective A P := Module.Projective.of_equiv' (LinearEquiv.ofBijective s hb)
  have hi : Function.Injective f := by
    rw [← LinearMap.injective_rangeRestrict_iff]
    exact Function.Injective.of_comp_right (g := s)
      (by rw [← LinearMap.coe_comp, hs]; exact Function.injective_id) hb.2
  refine ⟨hi, LinearMap.range_eq_top.mp ?_⟩
  -- A proper image would lie in the radical, making this injection nilpotent.
  by_contra hne
  have := isIndecomposableModule_iff_isSimpleModule_quotient_jacobson_smul_top.mp hP
  have h := (isProjectiveCover_mkQ_smul_top_of_isNilpotent
    (P := P) (IsSemiprimaryRing.isNilpotent (R := A))).le_ker_of_ne_top hne
  rw [Submodule.ker_mkQ] at h
  obtain ⟨n, hn⟩ := Ideal.isNilpotent_of_mem_ker_endMapQ (Ring.jacobson A) P
    IsSemiprimaryRing.isNilpotent ((Ideal.mem_ker_endMapQ_iff _ _).mpr h)
  have hin : Function.Injective ⇑(f ^ n) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact hi.iterate n
  exact LinearMap.ne_zero_of_injective hin hn

end TauCeti
