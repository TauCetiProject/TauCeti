/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

/-!
# When singular homology sends an open cover to a pushout

For two open sets `U` and `V` covering `X`, the inclusion square of `U ∩ V`, `U`, `V` and `X`
becomes a pushout on `H₀`. On `Hₘ₊₁` it becomes a pushout exactly when the Mayer–Vietoris map
`(i_U, -i_V)` from `Hₘ(U ∩ V)` is mono. In particular either component being mono suffices.

This lets one compute the homology of the union by a universal property. For example, if
`U ∩ V ⟶ U` induces isomorphisms in all degrees, then so does `V ⟶ X`.

This open-cover argument adapts a Lean proof that arose from attempts to formalize the
[preprint by Ben Mares, Yuta Nozaki and Masaki Taniguchi](https://arxiv.org/abs/2609.15415).
It uses the exact sequence in `TopCat.mayerVietoris_exact₁` through `TopCat.mayerVietoris_exact₃`
and `CategoryTheory.CommSq.isColimitEquivIsColimitCokernelCofork`.
-/

public section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X : TopCat.{w}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

local notation "H" n:max => Functor.obj (singularHomologyFunctor C n) R

-- The singular homology maps are the corresponding simplicial homology maps
-- (`TauCeti.singularHomologyFunctor_obj_map`). Compare the two components before using exactness.
private lemma mayerVietorisToBiprod_eq_lift (m : ℕ) :
    SSet.mayerVietorisToBiprod R
      (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
      (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))) m =
    biprod.lift
      ((H m).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
      (-((H m).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))) :=
  biprod.hom_ext _ _
    ((SSet.mayerVietorisToBiprod_fst R _ _ m).trans (biprod.lift_fst _ _).symm)
    ((SSet.mayerVietorisToBiprod_snd R _ _ m).trans (biprod.lift_snd _ _).symm)

include hU hV hUV

-- Exactness at the biproduct leaves only the epimorphism condition for the cokernel.
private lemma isPushout_singularHomologyFunctor_map_iff_epi (n : ℕ) :
    IsPushout
      ((H n).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
      ((H n).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))
      ((H n).map (ofHom (ContinuousMap.subtypeVal U)))
      ((H n).map (ofHom (ContinuousMap.subtypeVal V))) ↔
    Epi (SSet.mayerVietorisFromBiprod R (toSSet.map (ofHom (ContinuousMap.subtypeVal U)))
      (toSSet.map (ofHom (ContinuousMap.subtypeVal V))) n) := by
  let sq := (commSq_ofHom_inter U V).map (H n)
  have e : sq.shortComplex ≅ ShortComplex.mk _ _
      (SSet.mayerVietorisToBiprod_fromBiprod R ((commSq_ofHom_inter U V).map toSSet) n) := by
    refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ <;>
      erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    · exact mayerVietorisToBiprod_eq_lift R n
    · exact biprod.hom_ext' _ _
        ((SSet.inl_mayerVietorisFromBiprod R _ _ n).trans (biprod.inl_desc _ _).symm)
        ((SSet.inr_mayerVietorisFromBiprod R _ _ n).trans (biprod.inr_desc _ _).symm)
  have h := ShortComplex.exact_and_epi_g_iff_of_iso e
  constructor
  · intro hp
    exact (h.mp ⟨hp.exact_shortComplex, hp.epi_shortComplex_g⟩).2
  · intro hepi
    obtain ⟨hex, _⟩ := h.mpr ⟨mayerVietoris_exact₂ R hU hV hUV n, hepi⟩
    exact IsPushout.of_isColimit' sq (sq.isColimitEquivIsColimitCokernelCofork.symm hex.gIsCokernel)

/-- Singular homology in degree zero sends the inclusion square of a binary open cover to a
pushout, with no connectedness assumptions. -/
theorem isPushout_singularHomologyFunctor_map_zero :
    IsPushout
      ((H 0).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
      ((H 0).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))
      ((H 0).map (ofHom (ContinuousMap.subtypeVal U)))
      ((H 0).map (ofHom (ContinuousMap.subtypeVal V))) :=
  (isPushout_singularHomologyFunctor_map_iff_epi R hU hV hUV 0).mpr
    (epi_mayerVietorisFromBiprod_zero R hUV)

/-- Singular homology in degree `m + 1` sends the inclusion square of a binary open cover to a
pushout if and only if the signed pair of inclusion maps in degree `m` is mono. -/
theorem isPushout_singularHomologyFunctor_map_succ_iff (m : ℕ) :
    IsPushout
      ((H (m + 1)).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
      ((H (m + 1)).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))
      ((H (m + 1)).map (ofHom (ContinuousMap.subtypeVal U)))
      ((H (m + 1)).map (ofHom (ContinuousMap.subtypeVal V))) ↔
    Mono (biprod.lift
      ((H m).map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
      (-((H m).map (ofHom (ContinuousMap.inclusion
        (Set.inter_subset_right (s := U) (t := V))))))) := by
  rw [isPushout_singularHomologyFunctor_map_iff_epi R hU hV hUV,
    ← mayerVietorisToBiprod_eq_lift R m]
  -- Both conditions are equivalent to vanishing of the same connecting morphism.
  exact (mayerVietoris_exact₃ R hU hV hUV (m + 1) m).epi_f_iff.trans
    (mayerVietoris_exact₁ R hU hV hUV (m + 1) m).mono_g_iff.symm

end TopCat
