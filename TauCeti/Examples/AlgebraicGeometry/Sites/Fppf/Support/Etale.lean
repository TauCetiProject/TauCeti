/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Support.Etale

/-!
# Examples: étale excision for fppf cohomology with supports

Let `T` be a scheme over `S`, `Z ⊆ T` closed and `f : V ⟶ T` étale.

* If `f` is an isomorphism over `Z` with its reduced closed subscheme structure, then restriction
  along `f` is an isomorphism on fppf cohomology with supports in `Z`.
* In degree zero this says that a section over `V` that vanishes off `f⁻¹ Z` is the restriction of a
  unique section over `T` that vanishes off `Z`.
* The inclusion of an open `V ⊇ Z` satisfies the hypothesis: this is excision for opens.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Limits Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry.FppfEtaleExcisionExamples

universe u

variable {S : Scheme.{u}} (F : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}) {T V : Over S}
  (f : V ⟶ T) [Etale f.left] (Z : Closeds T.left)
  [IsIso (pullback.snd f.left (IdealSheafData.vanishingIdeal Z).subschemeι)]

/-- Étale excision for an étale morphism that is an isomorphism over the reduced closed subscheme
with underlying set `Z`. -/
theorem restrict_bijective_of_isIso_reduced (n : ℕ) :
    Function.Bijective (fppfCohomologyWithSupport.restrict F f (Z := Z)
      (Z' := Z.preimage f.left.continuous) (by simp) n) :=
  fppfCohomologyWithSupport.restrict_bijective_of_etale F f
    (IdealSheafData.vanishingIdeal Z).subschemeι (by simp) n

/-- A section over `V` vanishing off `f⁻¹ Z` is the restriction of a unique section over `T`
vanishing off `Z`. -/
theorem existsUnique_section_of_isIso_reduced (s : F.obj.obj (op V))
    (hs : F.obj.map (overOpensι V (Z.preimage f.left.continuous).compl).op s = 0) :
    ∃! t : F.obj.obj (op T), F.obj.map (overOpensι T Z.compl).op t = 0 ∧ F.obj.map f.op t = s := by
  let e := fppfCohomologyWithSupport.zeroEquiv F T Z
  let e' := fppfCohomologyWithSupport.zeroEquiv F V (Z.preimage f.left.continuous)
  have hb := restrict_bijective_of_isIso_reduced F f Z 0
  obtain ⟨x, hx⟩ := hb.surjective (e'.symm ⟨s, hs⟩)
  have hr (y) : F.obj.map f.op (e y) = s ↔
      fppfCohomologyWithSupport.restrict F f (by simp) 0 y = e'.symm ⟨s, hs⟩ := by
    rw [AddEquiv.eq_symm_apply, Subtype.ext_iff, fppfCohomologyWithSupport.coe_zeroEquiv_restrict]
  refine ⟨e x, ⟨(e x).property, (hr x).2 hx⟩, fun t ⟨ht, ht'⟩ ↦ ?_⟩
  obtain ⟨y, hy⟩ := e.surjective ⟨t, ht⟩
  have hty : t = e y := by rw [hy]
  rw [hty, hb.injective (((hr y).1 (hty ▸ ht')).trans hx.symm)]

omit [IsIso (pullback.snd f.left (IdealSheafData.vanishingIdeal Z).subschemeι)] in
/-- **Excision** for an open `V ⊆ T` containing `Z`: restriction `Hⁿ_Z(T, F) ⟶ Hⁿ_{Z ∩ V}(V, F)` is
bijective. The base change of the open immersion `V ⟶ T` along itself is an isomorphism. -/
theorem restrict_overOpensι_bijective (V : T.left.Opens) (hV : (Z : Set T.left) ⊆ V) (n : ℕ) :
    Function.Bijective (fppfCohomologyWithSupport.restrict F (overOpensι T V) (Z := Z)
      (Z' := Z.preimage V.ι.continuous) (preimage_overOpensι_subset Z V) n) :=
  fppfCohomologyWithSupport.restrict_bijective_of_etale F (overOpensι T V) (overOpensι T V).left
    (by simpa using hV) n

end TauCeti.AlgebraicGeometry.FppfEtaleExcisionExamples
