/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.WeilGroup.Topology
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.LocalMap.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Continuity of the local Weil map

Let `F` be a field over a finite field `k`, let `L` be a nonarchimedean local field over `F`, and
let `j : E → Lᵃˡᵍ` be an embedding over `F` of a normal extension `E/F` with infinitely many
constants. The local Weil map `TauCeti.ClassFieldTheory.localWeilMap k j` has values in the subgroup
`TauCeti.weilSubgroup k F E` of `Gal(E/F)`. This file shows that it is continuous as a map to
`TauCeti.WeilGroup k F E`, which is the same group with the Weil topology. This is stronger than
continuity for the topology of `Gal(E/F)`, because the Weil topology is finer.

## Main definitions

* `TauCeti.ClassFieldTheory.continuousLocalWeilMap k j`: the local Weil map as a continuous
  homomorphism `W_L → W_F`.

## Main results

* `TauCeti.ClassFieldTheory.exists_continuousLocalWeilMap_eq_conj`: the effect of another choice of
  the embedding `j`.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and `L`-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Amer. Math. Soc., 1979, §1.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti.ClassFieldTheory

variable {F L E : Type*} [Field F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra F L] [Field E] [Algebra F E] [Normal F E]
  (k : Type*) [Field k] [Fintype k] [Algebra k E] [Algebra k F] [Infinite (algebraicClosure k E)]

/-- **The local Weil map as a continuous homomorphism** `W_L → W_F` for the Weil topologies. -/
def continuousLocalWeilMap (j : E →ₐ[F] AlgebraicClosure L) :
    WeilGroup L →ₜ* TauCeti.WeilGroup k F E where
  toMonoidHom := (WeilGroup.equivWeilSubgroup k F E).symm.toMonoidHom.comp (localWeilMap k j)
  continuous_toFun := by
    refine (WeilGroup.isEmbedding_toGal_prod_degree k F E).continuous_iff.2
      (Continuous.prodMk ?_ ?_)
    · simpa [Function.comp_def] using
        j.restrictAbsoluteGaloisGroup.continuous.comp (continuous_weilToAbsolute L)
    · -- The kernel of the degree pulls back to the inertia group, which is open.
      let f := (weilSubgroup.degree k F E).comp (localWeilMap k j)
      have hf : IsOpen (f.ker : Set (WeilGroup L)) := by
        rw [← MonoidHom.comap_ker, comap_localWeilMap_ker_degree, MonoidHom.coe_ker]
        exact (isOpen_discrete {1}).preimage (continuous_weilDegree L)
      simpa [Function.comp_def, f] using (f.isLocallyConstant_of_isOpen_ker hf).continuous

variable {k}

/-- The continuous local Weil map has the values of the local Weil map. -/
@[simp]
theorem equivWeilSubgroup_continuousLocalWeilMap (j : E →ₐ[F] AlgebraicClosure L)
    (w : WeilGroup L) :
    WeilGroup.equivWeilSubgroup k F E (continuousLocalWeilMap k j w) = localWeilMap k j w :=
  (WeilGroup.equivWeilSubgroup k F E).apply_symm_apply _

/-- The image in `Gal(E/F)` of a value of the local Weil map is the restriction along `j`. -/
@[simp]
theorem toGal_continuousLocalWeilMap (j : E →ₐ[F] AlgebraicClosure L) (w : WeilGroup L) :
    WeilGroup.toGal k F E (continuousLocalWeilMap k j w) =
      j.restrictAbsoluteGaloisGroup (weilToAbsolute L w) := by
  rw [← WeilGroup.coe_equivWeilSubgroup, equivWeilSubgroup_continuousLocalWeilMap,
    coe_localWeilMap]

/-- The degree of a value of the continuous local Weil map is that of the value of the local Weil
map. -/
@[simp]
theorem degree_continuousLocalWeilMap (j : E →ₐ[F] AlgebraicClosure L) (w : WeilGroup L) :
    WeilGroup.degree k F E (continuousLocalWeilMap k j w) =
      weilSubgroup.degree k F E (localWeilMap k j w) := by
  rw [← equivWeilSubgroup_continuousLocalWeilMap, ← WeilGroup.degree_equivWeilSubgroup_symm,
    MulEquiv.symm_apply_apply]

/-- **The dependence of the local Weil map on the embedding.** The local Weil maps along two
embeddings differ by conjugation by an element of `W_F` and one of `G_L`. -/
theorem exists_continuousLocalWeilMap_eq_conj (j j' : E →ₐ[F] AlgebraicClosure L) :
    ∃ (u : TauCeti.WeilGroup k F E) (g : Field.absoluteGaloisGroup L), ∀ w,
      continuousLocalWeilMap k j' w = u * continuousLocalWeilMap k j (weilConj L g w) * u⁻¹ := by
  obtain ⟨u, g, h⟩ := exists_localWeilMap_eq_conj_comp (k := k) j j'
  refine ⟨(WeilGroup.equivWeilSubgroup k F E).symm u, g, fun w ↦
    (WeilGroup.equivWeilSubgroup k F E).injective ?_⟩
  simp only [map_mul, map_inv, equivWeilSubgroup_continuousLocalWeilMap, MulEquiv.apply_symm_apply]
  simpa using DFunLike.congr_fun h w

end TauCeti.ClassFieldTheory
