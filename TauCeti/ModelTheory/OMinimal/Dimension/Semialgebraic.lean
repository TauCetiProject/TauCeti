/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic
public import TauCeti.ModelTheory.OMinimal.Dimension.Basic
import TauCeti.ModelTheory.OMinimal.Cell.Chart

/-!
# Definable dimension over the real numbers

For an o-minimal structure on `ℝ`, the dimension of a definable set `A`, which is defined through
the cells contained in `A`, agrees with its topological dimension `TauCeti.semialgebraicDim`: the
supremum of the `d` for which `A` contains a nonempty subset homeomorphic to an open subset of `ℝᵈ`.
So it does not depend on the o-minimal structure, and the results on `TauCeti.semialgebraicDim` for
topological manifolds apply to definable sets that are topological manifolds.

## Main results

* `TauCeti.OMinimalStructure.IsCell.semialgebraicDim_eq`: a cell of dimension `d` has topological
  dimension `d`.
* `TauCeti.OMinimalStructure.dim_eq_semialgebraicDim`: definable dimension is topological dimension.
-/

public section

open Set Topology

namespace TauCeti.OMinimalStructure

variable {S : OMinimalStructure ℝ} {n d : ℕ}

/-- A cell of dimension `d` in `ℝⁿ` has topological dimension `d`. -/
theorem IsCell.semialgebraicDim_eq {C : Set (Fin n → ℝ)} (h : S.IsCell n d C) :
    semialgebraicDim C = d := by
  obtain ⟨ι, -, -, hopen, g, -, hg, hgC⟩ := h.exists_isOpen_image_comp
  have hmaps : MapsTo g ((fun x => x ∘ ι) '' C) C := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [hgC x hx]
  -- The coordinate projection of the cell is a homeomorphism onto an open subset of `ℝᵈ`.
  let e : C ≃ₜ (fun x => x ∘ ι) '' C :=
    { toFun := fun x => ⟨x.val ∘ ι, mem_image_of_mem _ x.property⟩
      invFun := fun y => ⟨g y.val, hmaps y.property⟩
      left_inv := fun x => Subtype.ext (hgC x.val x.property)
      right_inv := by
        rintro ⟨_, x, hx, rfl⟩
        exact Subtype.ext (congrArg (· ∘ ι) (hgC x hx))
      continuous_toFun := ((Pi.continuous_precomp ι).comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := hg.mapsToRestrict hmaps }
  exact semialgebraicDim_eq_of_isOpenEmbedding h.nonempty
    (hopen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)

/-- **Definable dimension is topological dimension**: for every o-minimal structure on `ℝ`, the
dimension of a definable set `A` is the supremum of the `d` for which `A` contains a nonempty subset
homeomorphic to an open subset of `ℝᵈ`. -/
theorem dim_eq_semialgebraicDim (S : OMinimalStructure ℝ) {A : Set (Fin n → ℝ)}
    (hA : S.Definable n A) : S.dim A = semialgebraicDim A := by
  obtain ⟨𝒟, h𝒟, hsub⟩ := S.exists_isCellDecomposition fun _ : Unit => hA
  have hfin := h𝒟.finite.subset (sep_subset 𝒟 (· ⊆ A))
  rw [← h𝒟.sUnion_sep_subset fun C hC => hsub C hC (),
    semialgebraicDim_sUnion_of_isLocallyClosed hfin fun C hC =>
      let ⟨_, hd⟩ := h𝒟.exists_isCell hC.1; hd.isLocallyClosed,
    sUnion_eq_biUnion, dim_biUnion hfin fun C hC => h𝒟.definable hC.1]
  refine iSup_congr fun C => iSup_congr fun hC => ?_
  obtain ⟨d, hd⟩ := h𝒟.exists_isCell hC.1
  rw [hd.dim_eq, hd.semialgebraicDim_eq]

end TauCeti.OMinimalStructure
