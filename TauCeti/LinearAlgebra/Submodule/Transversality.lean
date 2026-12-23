/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# Transversality of submodules and higher Hasse–Witt maps

For two submodules `F, G : Submodule R M`, consider the canonical composite
`F.mkQ.comp G.subtype : G →ₗ[R] M ⧸ F`. Its kernel identifies with `F ⊓ G`
(`Submodule.ker_mkQ_comp_subtype`) and its image with `(F ⊔ G) / F`
(`Submodule.range_mkQ_comp_subtype`), so it is bijective if and only if `IsCompl F G`
(`Submodule.bijective_mkQ_comp_subtype_iff`).

Moreover, given nested submodules `F' ≤ F` and `G ≤ G'` such that `IsCompl F G`, projecting
`G'` onto `F` along `G` induces a canonical map
`Submodule.higherTransversalityMap : G' ⧸ G.comap G'.subtype →ₗ[R] F ⧸ F'.comap F.subtype`,
which is bijective if and only if `IsCompl F' G'`
(`Submodule.bijective_higherTransversalityMap_iff`).

These are the linear-algebraic criteria underlying Katz's classical and higher Hasse–Witt
operations on de Rham cohomology (Katz, Proposition 2.3.4.1.5 and Proposition 2.3.4.2.2).

## Main definitions

* `Submodule.higherTransversalityMap`: for `F' ≤ F`, `G ≤ G'`, and `IsCompl F G`, the induced
  map `G' ⧸ G.comap G'.subtype →ₗ[R] F ⧸ F'.comap F.subtype`.

## Main results

* `Submodule.ker_mkQ_comp_subtype`, `Submodule.range_mkQ_comp_subtype`: kernel and range of
  `G ↪ M ↠ M ⧸ F`.
* `Submodule.injective_mkQ_comp_subtype_iff`, `Submodule.surjective_mkQ_comp_subtype_iff`,
  `Submodule.bijective_mkQ_comp_subtype_iff`: `G → M ⧸ F` is injective, surjective, or bijective
  iff `Disjoint F G`, `Codisjoint F G`, or `IsCompl F G`.
* `Submodule.bijective_higherTransversalityMap_iff`: `higherTransversalityMap` is bijective iff
  `IsCompl F' G'`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Proposition 2.3.4.1.5 and Proposition 2.3.4.2.2.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

section Basic

variable (F G : Submodule R M)

/-- The kernel of `G ↪ M ↠ M ⧸ F` is the preimage of `F` in `G`. -/
@[simp]
theorem ker_mkQ_comp_subtype : LinearMap.ker (F.mkQ.comp G.subtype) = F.comap G.subtype := by
  ext x
  simp [Submodule.Quotient.mk_eq_zero]

/-- The image of `ker (G ↪ M ↠ M ⧸ F)` in `M` is `F ⊓ G`. -/
theorem map_subtype_ker_mkQ_comp_subtype :
    (LinearMap.ker (F.mkQ.comp G.subtype)).map G.subtype = F ⊓ G := by
  rw [ker_mkQ_comp_subtype, map_comap_subtype, inf_comm]

/-- The range of `G ↪ M ↠ M ⧸ F` is `(F ⊔ G).map F.mkQ`. -/
theorem range_mkQ_comp_subtype : LinearMap.range (F.mkQ.comp G.subtype) = (F ⊔ G).map F.mkQ := by
  rw [LinearMap.range_comp, range_subtype, map_sup, mkQ_map_self, bot_sup_eq]

/-- `G ↪ M ↠ M ⧸ F` is injective if and only if `F` and `G` are disjoint. -/
theorem injective_mkQ_comp_subtype_iff :
    Function.Injective (F.mkQ.comp G.subtype) ↔ Disjoint F G := by
  rw [← LinearMap.ker_eq_bot, ker_mkQ_comp_subtype, disjoint_iff, eq_bot_iff, eq_bot_iff]
  constructor
  · intro h x ⟨hxF, hxG⟩
    exact congrArg Subtype.val (h (x := ⟨x, hxG⟩) hxF)
  · intro h ⟨x, hxG⟩ hxF
    exact Subtype.ext (h ⟨hxF, hxG⟩)

/-- `G ↪ M ↠ M ⧸ F` is surjective if and only if `F ⊔ G = ⊤`. -/
theorem surjective_mkQ_comp_subtype_iff :
    Function.Surjective (F.mkQ.comp G.subtype) ↔ Codisjoint F G := by
  rw [← LinearMap.range_eq_top, range_mkQ_comp_subtype, codisjoint_iff]
  constructor
  · intro h
    rw [eq_top_iff]
    intro x _
    have hx : F.mkQ x ∈ (F ⊔ G).map F.mkQ := h.symm ▸ mem_top
    obtain ⟨y, hy, hyx⟩ := hx
    have hdiff : x - y ∈ F := (Submodule.Quotient.eq F).mp hyx.symm
    simpa only [sub_add_cancel] using add_mem ((le_sup_left : F ≤ F ⊔ G) hdiff) hy
  · intro h
    rw [h, map_top, range_mkQ]

/-- **Transversality criterion.** `G ↪ M ↠ M ⧸ F` is bijective iff `IsCompl F G`. -/
theorem bijective_mkQ_comp_subtype_iff :
    Function.Bijective (F.mkQ.comp G.subtype) ↔ IsCompl F G := by
  rw [Function.Bijective, injective_mkQ_comp_subtype_iff, surjective_mkQ_comp_subtype_iff,
    isCompl_iff]

end Basic

section Higher

variable {F F' G G' : Submodule R M}

/-- The projection `M →ₗ[R] F` along `G` determined by `IsCompl F G`. -/
private noncomputable def projFst (h : IsCompl F G) : M →ₗ[R] F :=
  (LinearMap.fst R F G).comp (F.prodEquivOfIsCompl G h).symm.toLinearMap

private theorem projFst_apply_left (h : IsCompl F G) (x : F) : projFst h x.val = x := by
  simp [projFst]

private theorem projFst_apply_right (h : IsCompl F G) (y : G) : projFst h y.val = 0 := by
  simp [projFst]

private theorem projFst_add_snd (h : IsCompl F G) (x : M) :
    (projFst h x : M) + (((F.prodEquivOfIsCompl G h).symm x).2 : M) = x := by
  have heq := (F.prodEquivOfIsCompl G h).apply_symm_apply x
  simpa [projFst, coe_prodEquivOfIsCompl'] using heq

/-- Given `F' ≤ F`, `G ≤ G'`, and a direct-sum decomposition `IsCompl F G`, the induced map
`G' ⧸ G → F ⧸ F'` obtained by projecting `G'` onto `F` along `G` and passing to quotients. -/
noncomputable def higherTransversalityMap (h : IsCompl F G) :
    (G' ⧸ G.comap G'.subtype) →ₗ[R] (F ⧸ F'.comap F.subtype) :=
  (G.comap G'.subtype).liftQ
    ((F'.comap F.subtype).mkQ.comp ((projFst h).comp G'.subtype))
    (fun ⟨x, _⟩ hxG ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, subtype_apply,
        projFst_apply_right h ⟨x, hxG⟩, map_zero])

@[simp]
theorem higherTransversalityMap_mk (h : IsCompl F G) (x : G') :
    higherTransversalityMap (F' := F') (G' := G') h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((F.prodEquivOfIsCompl G h).symm x.val).1 := by
  rfl

/-- `higherTransversalityMap` is injective if and only if `Disjoint F' G'`. -/
theorem injective_higherTransversalityMap_iff (hF : F' ≤ F) (hG : G ≤ G') (h : IsCompl F G) :
    Function.Injective (higherTransversalityMap (F' := F') (G' := G') h) ↔ Disjoint F' G' := by
  rw [← LinearMap.ker_eq_bot, disjoint_iff, eq_bot_iff, eq_bot_iff]
  constructor
  · intro hinj x ⟨hxF', hxG'⟩
    have hzero :
        higherTransversalityMap (F' := F') (G' := G') h (Submodule.Quotient.mk ⟨x, hxG'⟩) = 0 := by
      rw [higherTransversalityMap_mk, Submodule.Quotient.mk_eq_zero, mem_comap, subtype_apply]
      have hleft : ((F.prodEquivOfIsCompl G h).symm x).1 = ⟨x, hF hxF'⟩ :=
        projFst_apply_left h ⟨x, hF hxF'⟩
      rw [hleft]
      exact hxF'
    have hq0 : (Submodule.Quotient.mk ⟨x, hxG'⟩ : G' ⧸ G.comap G'.subtype) = 0 := hinj hzero
    rw [Submodule.Quotient.mk_eq_zero, mem_comap, subtype_apply] at hq0
    exact h.disjoint.le_bot ⟨hF hxF', hq0⟩
  · intro hdisj q hq
    obtain ⟨⟨x, hxG'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, higherTransversalityMap_mk, Submodule.Quotient.mk_eq_zero, mem_comap,
      subtype_apply] at hq
    have hdecomp := projFst_add_snd h x
    have hx_sub : (projFst h x : M) ∈ G' := by
      rw [← add_sub_cancel_right (projFst h x : M)
        (((F.prodEquivOfIsCompl G h).symm x).2 : M), hdecomp]
      exact sub_mem hxG' (hG ((F.prodEquivOfIsCompl G h).symm x).2.property)
    have hproj0 : (projFst h x : M) = 0 := hdisj ⟨hq, hx_sub⟩
    rw [mem_bot, Submodule.Quotient.mk_eq_zero, mem_comap, subtype_apply]
    change x ∈ G
    rw [hproj0, zero_add] at hdecomp
    rw [← hdecomp]
    exact ((F.prodEquivOfIsCompl G h).symm x).2.property

/-- `higherTransversalityMap` is surjective if and only if `Codisjoint F' G'`. -/
theorem surjective_higherTransversalityMap_iff (hF : F' ≤ F) (hG : G ≤ G') (h : IsCompl F G) :
    Function.Surjective (higherTransversalityMap (F' := F') (G' := G') h) ↔ Codisjoint F' G' := by
  rw [codisjoint_iff, eq_top_iff]
  constructor
  · intro hsurj x _
    obtain ⟨q, hq⟩ := hsurj (Submodule.Quotient.mk (projFst h x))
    obtain ⟨⟨y, hyG'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [higherTransversalityMap_mk, Submodule.Quotient.eq, mem_comap, subtype_apply,
      AddSubgroupClass.coe_sub] at hq
    change (projFst h y : M) - (projFst h x : M) ∈ F' at hq
    have h1 : x - y = (projFst h x : M) - (projFst h y : M) +
        ((((F.prodEquivOfIsCompl G h).symm x).2 : M) -
          (((F.prodEquivOfIsCompl G h).symm y).2 : M)) := by
      have hx := (projFst_add_snd h x).symm
      have hy := (projFst_add_snd h y).symm
      calc x - y = ((projFst h x : M) + (((F.prodEquivOfIsCompl G h).symm x).2 : M)) -
            ((projFst h y : M) + (((F.prodEquivOfIsCompl G h).symm y).2 : M)) := by
            rw [← hx, ← hy]
        _ = _ := by abel
    have hmem : x - y ∈ F' ⊔ G' := by
      rw [h1]
      refine add_mem ((le_sup_left : F' ≤ F' ⊔ G') ?_)
        ((le_sup_right : G' ≤ F' ⊔ G') (hG (sub_mem ((F.prodEquivOfIsCompl G h).symm x).2.property
          ((F.prodEquivOfIsCompl G h).symm y).2.property)))
      simpa only [neg_sub] using neg_mem hq
    simpa only [sub_add_cancel] using add_mem hmem ((le_sup_right : G' ≤ F' ⊔ G') hyG')
  · intro htop q
    obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨f', hf', g', hg', hfg⟩ := mem_sup.mp (htop trivial : f ∈ F' ⊔ G')
    refine ⟨Submodule.Quotient.mk ⟨g', hg'⟩, ?_⟩
    rw [higherTransversalityMap_mk, Submodule.Quotient.eq, mem_comap, subtype_apply,
      AddSubgroupClass.coe_sub]
    have hpf : (projFst h f : M) = f := congrArg Subtype.val (projFst_apply_left h ⟨f, hf⟩)
    have hpf' : (projFst h f' : M) = f' := congrArg Subtype.val (projFst_apply_left h ⟨f', hF hf'⟩)
    have hadd : (projFst h f : M) = (projFst h f' : M) + (projFst h g' : M) := by
      rw [← hfg, map_add, AddSubmonoid.coe_add]
    rw [hpf, hpf'] at hadd
    have hsub : (projFst h g' : M) - f = -f' := by rw [hadd]; abel
    rw [show (((F.prodEquivOfIsCompl G h).symm g').1 : M) = (projFst h g' : M) from rfl, hsub]
    exact neg_mem hf'

/-- **Higher transversality criterion** (Katz, Proposition 2.3.4.2.2). For `F' ≤ F`, `G ≤ G'`,
and `IsCompl F G`, the induced map `G' ⧸ G → F ⧸ F'` is bijective if and only if
`IsCompl F' G'`. -/
theorem bijective_higherTransversalityMap_iff (hF : F' ≤ F) (hG : G ≤ G') (h : IsCompl F G) :
    Function.Bijective (higherTransversalityMap (F' := F') (G' := G') h) ↔ IsCompl F' G' := by
  rw [Function.Bijective, injective_higherTransversalityMap_iff hF hG h,
    surjective_higherTransversalityMap_iff hF hG h, isCompl_iff]

end Higher

end Submodule
