/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.FieldTheory.WeilGroup.Topology
import TauCeti.FieldTheory.KrullTopology
import TauCeti.Topology.Algebra.Group.DenseRange

/-!
# The Weil group of a finite extension

Let `k` be a finite field with `q` elements, `F` a field, for instance the function field of a curve
over `k`, and `E` an extension of `F`, usually a separable or algebraic closure. Let `M` be an
extension of `F` contained in `E`, that is, a tower `F ⊆ M ⊆ E`, and `k'` a finite extension of `k`
of degree `f`, for instance the field of constants of `M`. The Weil group `W_M` of `M` over `k'` is
formed with the Frobenius `x ↦ x ^ (q ^ f)` of `k'`, and its degree is measured in powers of that
Frobenius.

The comparison of Weil degrees over `k'` and over `k`, and the independence of the Weil group of the
chosen finite field, are in `TauCeti.FieldTheory.WeilGroup.Basic`
(`TauCeti.hasWeilDegree_iff_hasWeilDegree_pow`,
`TauCeti.weilSubgroup_eq_weilSubgroup_of_isScalarTower`). This file compares `W_M` with the Weil
group `W_F` of `F` over `k`:

* Restriction of scalars maps `W_M` injectively into `W_F` (`TauCeti.WeilGroup.restrictScalars`),
  and onto `W_F ∩ Gal(E/M)` if `k'` is contained in `M`.
* If `E` has infinitely many constants, so that `W_F` and `W_M` carry their degree maps and Weil
  topologies, then the inclusion multiplies degrees by `f` and is continuous. If moreover `M / F`
  is algebraic, then `W_M` carries the topology induced from `W_F`, and if `M / F` is finite and
  `k'` is contained in `M`, then `W_M` is moreover open in `W_F`.
* If `F` has finitely many constants, `E / F` is normal and `M / F` is finite, then the map
  `W_F / (W_F ∩ Gal(E/M)) → Gal(E/F) / Gal(E/M)` is bijective. If `k'` is contained in `M`, then
  `W_F ∩ Gal(E/M)` is the image of `W_M`.

The subgroup `Gal(E/M)` of `Gal(E/F)` is `TauCeti.embeddingSubgroup F M E`.

## Main definitions

* `TauCeti.WeilGroup.restrictScalars`: the inclusion `W_M → W_F`.

## Main results

* `TauCeti.map_restrictScalarsHom_weilSubgroup`: `W_M = W_F ∩ Gal(E/M)` inside `Gal(E/F)`, if `k'`
  is contained in `M`.
* `TauCeti.WeilGroup.range_restrictScalars`: the same statement for the topological Weil groups.
* `TauCeti.WeilGroup.degree_restrictScalars`: if `E` has infinitely many constants, the degree over
  `F` is `f` times the degree over `M`.
* `TauCeti.WeilGroup.isEmbedding_restrictScalars` and
  `TauCeti.WeilGroup.isOpenEmbedding_restrictScalars`: if `E` has infinitely many constants and
  `M / F` is algebraic, then `W_M` is a topological subgroup of `W_F`; it is open if moreover
  `M / F` is finite and `k'` is contained in `M`.
* `TauCeti.WeilGroup.bijective_mapComap_toGal`: `W_F / (W_F ∩ Gal(E/M)) → Gal(E/F) / Gal(E/M)` is
  bijective if `F` has finitely many constants, `E / F` is normal and `M / F` is finite.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and `L`-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Amer. Math. Soc., 1979, Section 1.
* P. Deligne, *La conjecture de Weil II*, Publ. Math. IHÉS 52 (1980), 137–252, Section 1.1.
-/

public section

noncomputable section

open Topology

namespace TauCeti

/-! ### The Weil group of an extension as an intersection -/

section BaseField

variable (k k' F M E : Type*) [Field k] [Fintype k] [Field k'] [Fintype k'] [Algebra k k'] [Field F]
  [Field M] [Field E] [Algebra F M] [Algebra F E] [Algebra M E] [IsScalarTower F M E] [Algebra k E]
  [Algebra k' E] [Algebra k' M] [IsScalarTower k' M E]

/-- **The Weil group of an extension is the intersection** `W_M = W_F ∩ Gal(E/M)`: restriction of
scalars maps the Weil group of `M` over a finite extension `k'` of `k` contained in `M` onto the
automorphisms in the Weil group of `F` over `k` that fix `M`. -/
theorem map_restrictScalarsHom_weilSubgroup :
    (weilSubgroup k' M E).map (AlgEquiv.restrictScalarsHom F) =
      weilSubgroup k F E ⊓ embeddingSubgroup F M E := by
  rw [weilSubgroup_eq_weilSubgroup_of_isScalarTower k M E k',
    ← comap_restrictScalarsHom_weilSubgroup k F E M, Subgroup.map_comap_eq,
    range_restrictScalarsHom_eq_embeddingSubgroup F M E, inf_comm]

end BaseField

/-! ### The inclusion of Weil groups -/

namespace WeilGroup

variable (k k' F M E : Type*) [Field k] [Fintype k] [Field k'] [Fintype k'] [Algebra k k'] [Field F]
  [Field M] [Field E] [Algebra F M] [Algebra F E] [Algebra M E] [IsScalarTower F M E] [Algebra k E]
  [Algebra k' E]

/-- Restriction of scalars maps the Weil group of `M` over `k'` into the Weil group of `F` over
`k`. -/
@[simp]
theorem restrictScalars_toGal_mem_weilSubgroup (w : WeilGroup k' M E) :
    (toGal k' M E w).restrictScalars F ∈ weilSubgroup k F E := by
  obtain ⟨n, hn⟩ := mem_weilSubgroup_iff.1 (toGal_mem_weilSubgroup w)
  exact (hasWeilDegree_restrictScalars_iff.2
    (hasWeilDegree_iff_hasWeilDegree_pow.1 hn)).mem_weilSubgroup

/-- **The inclusion of the Weil group of an extension.** Let `M` be an extension of `F` inside `E`,
and `k'` a finite extension of `k`. Restriction of scalars from `M` to `F` maps the Weil group of
`M` over `k'` injectively into the Weil group of `F` over `k`. If `k'` is contained in `M`, the
image consists of the elements of the Weil group of `F` that fix `M` (`range_restrictScalars`). -/
def restrictScalars : WeilGroup k' M E →* WeilGroup k F E :=
  (equivWeilSubgroup k F E).symm.toMonoidHom.comp <|
    ((AlgEquiv.restrictScalarsHom F).comp (toGal k' M E)).codRestrict _
      (restrictScalars_toGal_mem_weilSubgroup k k' F M E)

variable {k k' F M E} in
/-- The image in `Gal(E/F)` of an element of the Weil group of `M` is its restriction of scalars. -/
@[simp]
theorem toGal_restrictScalars (w : WeilGroup k' M E) :
    toGal k F E (restrictScalars k k' F M E w) = (toGal k' M E w).restrictScalars F := by
  simp only [restrictScalars, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    toGal_equivWeilSubgroup_symm]
  exact congrArg Subtype.val (MonoidHom.codRestrict_apply _ _ _ w)

/-- The inclusion of the Weil group of an extension is injective. -/
theorem restrictScalars_injective : Function.Injective (restrictScalars k k' F M E) :=
  fun v w h ↦ toGal_injective k' M E <| AlgEquiv.restrictScalarsHom_injective F <| by
    simpa using congrArg (toGal k F E) h

/-- **The Weil group of an extension is the intersection** `W_M = W_F ∩ Gal(E/M)`: if `k'` is
contained in `M`, the image of the Weil group of `M` consists of the elements of the Weil group of
`F` that fix `M`. -/
theorem range_restrictScalars [Algebra k' M] [IsScalarTower k' M E] :
    (restrictScalars k k' F M E).range = (embeddingSubgroup F M E).comap (toGal k F E) := by
  have h : (toGal k F E).comp (restrictScalars k k' F M E) =
      (AlgEquiv.restrictScalarsHom F).comp (toGal k' M E) :=
    MonoidHom.ext toGal_restrictScalars
  apply Subgroup.map_injective (toGal_injective k F E)
  rw [MonoidHom.map_range, h, MonoidHom.range_comp, range_toGal,
    map_restrictScalarsHom_weilSubgroup k k' F M E, Subgroup.map_comap_eq, range_toGal]

/-- **Cosets of the Weil group of a finite extension.** If `F` has finitely many constants, `E / F`
is normal and `M / F` is finite, then the map `W_F / (W_F ∩ Gal(E/M)) → Gal(E/F) / Gal(E/M)` induced
by `toGal` is bijective. If a finite extension `k'` of `k` is contained in `M`, then
`W_F ∩ Gal(E/M)` is the image of the Weil group of `M` over `k'` (`range_restrictScalars`). -/
theorem bijective_mapComap_toGal [Algebra k F] [IsScalarTower k F E] [Normal F E]
    [FiniteDimensional k (algebraicClosure k F)] [FiniteDimensional F M] :
    Function.Bijective (QuotientGroup.mapComap (toGal k F E) (embeddingSubgroup F M E)) := by
  -- `Gal(E/M)` is open and `W_F` is dense.
  refine (denseRange_toGal k F E).bijective_mapComap ?_
  rw [← range_restrictScalarsHom_eq_embeddingSubgroup F M E]
  exact AlgEquiv.isOpen_range_restrictScalarsHom F M E

section Topology

variable [Infinite (algebraicClosure k E)] [Infinite (algebraicClosure k' E)]

variable {k k' F M E} in
/-- **The degree over `F` is `f` times the degree over `M`**, for `f` the degree of `k'` over
`k`. -/
@[simp]
theorem degree_restrictScalars (w : WeilGroup k' M E) :
    degree k F E (restrictScalars k k' F M E w) = degree k' M E w ^ Module.finrank k k' := by
  rw [degree_eq_iff, toGal_restrictScalars, hasWeilDegree_restrictScalars_iff,
    ← hasWeilDegree_iff_hasWeilDegree_pow]
  exact hasWeilDegree_degree w

/-- In the coordinates `w ↦ (w, deg w)`, the inclusion of Weil groups is restriction of scalars
times multiplication of degrees by `f`. -/
private theorem toGal_prod_degree_comp_restrictScalars :
    (toGal k F E).prod (degree k F E) ∘ restrictScalars k k' F M E =
      Prod.map (AlgEquiv.restrictScalarsHom F) (· ^ Module.finrank k k') ∘
        (toGal k' M E).prod (degree k' M E) := by
  ext w <;> simp

/-- The inclusion of the Weil group of an extension is continuous. -/
@[fun_prop]
theorem continuous_restrictScalars : Continuous (restrictScalars k k' F M E) := by
  rw [(isEmbedding_toGal_prod_degree k F E).continuous_iff,
    toGal_prod_degree_comp_restrictScalars]
  exact ((AlgEquiv.continuous_restrictScalarsHom F M E).prodMap continuous_of_discreteTopology).comp
    (isEmbedding_toGal_prod_degree k' M E).continuous

/-- **The Weil group of an algebraic extension is a topological subgroup**: if `M / F` is algebraic,
then the Weil topology of `W_M` is induced from that of `W_F`. -/
theorem isEmbedding_restrictScalars [Algebra.IsAlgebraic F M] :
    IsEmbedding (restrictScalars k k' F M E) := by
  -- Multiplication of degrees by `f` is an embedding of the discrete group `ℤ`.
  have hpow : IsEmbedding fun n : Multiplicative ℤ ↦ n ^ Module.finrank k k' :=
    (IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology
      (pow_left_injective Module.finrank_pos.ne') fun _ _ ↦ isClosed_discrete _).isEmbedding
  rw [← (isEmbedding_toGal_prod_degree k F E).of_comp_iff, toGal_prod_degree_comp_restrictScalars]
  exact ((AlgEquiv.isEmbedding_restrictScalarsHom F M E).prodMap hpow).comp
    (isEmbedding_toGal_prod_degree k' M E)

/-- **The Weil group of a finite extension is an open subgroup**: if `M / F` is finite and `k'` is
contained in `M`, then `W_M`, with its Weil topology, is an open topological subgroup of `W_F`. -/
theorem isOpenEmbedding_restrictScalars [Algebra k' M] [IsScalarTower k' M E]
    [FiniteDimensional F M] :
    IsOpenEmbedding (restrictScalars k k' F M E) := by
  refine ⟨isEmbedding_restrictScalars k k' F M E, ?_⟩
  rw [← MonoidHom.coe_range, range_restrictScalars, Subgroup.coe_comap,
    ← range_restrictScalarsHom_eq_embeddingSubgroup F M E]
  exact (AlgEquiv.isOpen_range_restrictScalarsHom F M E).preimage (continuous_toGal k F E)

end Topology

end WeilGroup

end TauCeti
