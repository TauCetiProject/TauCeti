/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Cohomology.Map
public import TauCeti.GroupTheory.GroupExtension.Pullback
import TauCeti.GroupTheory.GroupExtension.LiftObstruction

/-!
# The class of a change of quotient and coefficients

Let `S` be an extension of `G` by an abelian group `M`, let `q : H →* G`, let `H` act on `M`
through `q`, and let `f : M →* N` be equivariant for `H`. An extension `C` of `H` by `N`, with
middle group `E'`, together with a homomorphism `j : S.pullbackSubgroup q →* E'` over `H` which
restricts to `f` on the kernels, is a change of quotient and coefficients of `S`.
This file computes the class of `C`, and decides
for an extension `T` of `H` by `P` and an equivariant `g : P →* N` whether there is a homomorphism
`T → C` over `H` which restricts to `g` on the kernels.

## Main results

* `TauCeti.GroupExtension.map_cohomologyClass_factorSet_eq_of_pullback`: the class of `C` is the
  image under `f` of the pullback along `q` of the class of `S`.
* `TauCeti.GroupExtension.exists_hom_iff_map_cohomologyClass_eq_map_map`: the criterion for a
  homomorphism into `C`.
-/

public section

open CategoryTheory groupCohomology

namespace TauCeti.GroupExtension

open _root_.GroupExtension

variable {G H M N P : Type} [Group G] [Group H] [CommGroup M] [CommGroup N] [CommGroup P]
  [MulDistribMulAction G M] [MulDistribMulAction H M] [MulDistribMulAction H N]
  [MulDistribMulAction H P] {E E' D : Type*} [Group E] [Group E'] [Group D]
  {S : GroupExtension M E G} {C : GroupExtension N E' H} {T : GroupExtension P D H}

/-- **The class of a change of quotient and coefficients.** Let `H` act on `M` through
`q : H →* G`, and let `j` be a homomorphism over `H` from the pullback of `S` along `q` to `C`
which restricts to `f` on the kernels. Then the class of `C` is the image under `f` of the pullback
along `q` of the class of `S`. -/
theorem map_cohomologyClass_factorSet_eq_of_pullback (q : H →* G)
    (hq : ∀ (h : H) (m : M), h • m = q h • m) (f : M →*[H] N) (j : S.pullbackSubgroup q →* E')
    (hj : C.rightHom.comp j = (S.pullback q).rightHom)
    (hjf : j.comp (S.pullback q).inl = C.inl.comp f.toMonoidHom)
    (hS : S.InducesAction) (hC : C.InducesAction) (s : S.Section) (hs : s 1 = 1) (c : C.Section)
    (hc : c 1 = 1) :
    groupCohomology.map (MonoidHom.id H) f.toRepHom 2
        (groupCohomology.map q (Rep.resOfMulDistribMulActionHom q hq) 2
          (factorSet s hs hS).cohomologyClass) =
      (factorSet c hc hC).cohomologyClass := by
  have hP : (S.pullback q).InducesAction := hS.pullback_of_smul_eq q hq
  let t := normalizeSection (S.pullback q).surjInvRightHom
  have ht : t 1 = 1 := normalizeSection_one _
  rw [← S.liftObstruction_eq_map_cohomologyClass_factorSet q hS hP s hs,
    S.liftObstruction_eq_cohomologyClass_factorSet q hP t ht]
  exact (exists_hom_iff_map_cohomologyClass_eq f t c ht hc hP hC).1 ⟨j, hjf, hj⟩

/-- **Homomorphisms into a change of quotient and coefficients.** Let `H` act on `M` through
`q : H →* G`, and let `j` be a homomorphism over `H` from the pullback of `S` along `q` to `C`
which restricts to `f` on the kernels. There is a homomorphism `T → C` over `H` which restricts to
`g` on the kernels if and only if the image of the class of `T` under `g` is the image under `f` of
the pullback along `q` of the class of `S`. -/
theorem exists_hom_iff_map_cohomologyClass_eq_map_map (q : H →* G)
    (hq : ∀ (h : H) (m : M), h • m = q h • m) (f : M →*[H] N) (j : S.pullbackSubgroup q →* E')
    (hj : C.rightHom.comp j = (S.pullback q).rightHom)
    (hjf : j.comp (S.pullback q).inl = C.inl.comp f.toMonoidHom) (g : P →*[H] N)
    (hS : S.InducesAction) (hC : C.InducesAction) (hT : T.InducesAction) (s : S.Section)
    (hs : s 1 = 1) (t : T.Section) (ht : t 1 = 1) :
    (∃ θ : D →* E', θ.comp T.inl = C.inl.comp g.toMonoidHom ∧ C.rightHom.comp θ = T.rightHom) ↔
      groupCohomology.map (MonoidHom.id H) g.toRepHom 2 (factorSet t ht hT).cohomologyClass =
        groupCohomology.map (MonoidHom.id H) f.toRepHom 2
          (groupCohomology.map q (Rep.resOfMulDistribMulActionHom q hq) 2
            (factorSet s hs hS).cohomologyClass) := by
  let c := normalizeSection C.surjInvRightHom
  have hc : c 1 = 1 := normalizeSection_one _
  rw [map_cohomologyClass_factorSet_eq_of_pullback q hq f j hj hjf hS hC s hs c hc]
  exact exists_hom_iff_map_cohomologyClass_eq g t c ht hc hT hC

end TauCeti.GroupExtension

end
