/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.FieldTheory.WeilGroup.Topology
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.KrullTopology
import TauCeti.Topology.Algebra.Group.DenseRange

/-!
# The Weil group of a finite extension

Let `k` be a finite field with `q` elements, `F` a field, for instance the function field of a curve
over `k`, and `E` an extension of `F`, usually a separable or algebraic closure. Let `M` be an
extension of `F` contained in `E`, that is, a tower `F ⊆ M ⊆ E`, and `k'` a finite extension of `k`
of degree `f` contained in `M`, for instance the field of constants of `M`. The Weil group `W_M` of
`M` over `k'` is formed with the Frobenius `x ↦ x ^ (q ^ f)` of `k'`, and its degree is measured in
powers of that Frobenius.

This file compares `W_M` with the Weil group `W_F` of `F` over `k`:

* An automorphism of `E` has Weil degree `n` over `k'` if and only if it has Weil degree `f n` over
  `k`. An automorphism of Weil degree `m` over `k` that fixes `k'` has `f ∣ m`. Hence the Weil group
  of `M` does not depend on which finite subfield of `M` it is formed with.
* Restriction of scalars maps `W_M` onto `W_F ∩ Gal(E/M)`, multiplying degrees by `f`
  (`TauCeti.WeilGroup.restrictScalars`).
* The inclusion `W_M → W_F` is continuous. If `M / F` is algebraic, then `W_M` carries the topology
  induced from `W_F`, and if `M / F` is finite, then `W_M` is moreover open in `W_F`.
* If `F` has finitely many constants, `E / F` is normal and `M / F` is finite, then the map
  `W_F / W_M → Gal(E/F) / Gal(E/M)` is bijective.

The subgroup `Gal(E/M)` of `Gal(E/F)` is `TauCeti.embeddingSubgroup F M E`.

## Main definitions

* `TauCeti.WeilGroup.restrictScalars`: the inclusion `W_M → W_F`.

## Main results

* `TauCeti.hasWeilDegree_iff_hasWeilDegree_pow`: change of the finite field in the Weil degree.
* `TauCeti.weilSubgroup_eq_weilSubgroup_of_isScalarTower`: the Weil group of `M` over `k'` is its
  Weil group over `k`.
* `TauCeti.map_restrictScalarsHom_weilSubgroup`: `W_M = W_F ∩ Gal(E/M)` inside `Gal(E/F)`.
* `TauCeti.WeilGroup.range_restrictScalars`: the same statement for the topological Weil groups.
* `TauCeti.WeilGroup.degree_restrictScalars`: the degree over `F` is `f` times the degree over `M`.
* `TauCeti.WeilGroup.isEmbedding_restrictScalars` and
  `TauCeti.WeilGroup.isOpenEmbedding_restrictScalars`: `W_M` is a topological subgroup of `W_F`,
  open if `M / F` is finite.
* `TauCeti.WeilGroup.bijective_mapComap_toGal`: `W_F / W_M → Gal(E/F) / Gal(E/M)` is bijective if
  `M / F` is finite.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and `L`-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Amer. Math. Soc., 1979, Section 1.
* P. Deligne, *La conjecture de Weil II*, Publ. Math. IHÉS 52 (1980), 137–252, Section 1.1.
-/

public section

noncomputable section

open Topology

namespace TauCeti

/-! ### Change of the finite field -/

section FiniteField

variable {k k' K E : Type*} [Field k] [Fintype k] [Field k'] [Fintype k'] [Algebra k k'] [Field K]
  [Field E] [Algebra K E] [Algebra k E] [Algebra k' E] [IsScalarTower k k' E]

/-- **Change of the finite field in the Weil degree.** An automorphism has Weil degree `n` over `k'`
if and only if it has Weil degree `f n` over `k`, for `f` the degree of `k'` over `k`. -/
theorem hasWeilDegree_iff_hasWeilDegree_pow {τ : E ≃ₐ[K] E} {n : Multiplicative ℤ} :
    HasWeilDegree k' τ n ↔ HasWeilDegree k τ (n ^ Module.finrank k k') := by
  have hA := algebraicClosure.eq_restrictScalars_of_isAlgebraic k k' E
  -- The constants over `k'` are the constants over `k`.
  let f : algebraicClosure k' E →* algebraicClosure k E :=
    (algebraMap (algebraicClosure k' E) E : algebraicClosure k' E →* E).codRestrict _ fun c ↦ by
      rw [hA]
      exact c.property
  have hf (c : algebraicClosure k' E) : (f c : E) = c := rfl
  have hf' : Function.Surjective f := fun c ↦ ⟨⟨c, by
    rw [← IntermediateField.mem_restrictScalars k, ← hA]
    exact c.property⟩, rfl⟩
  -- On the constants, the Frobenius of `k'` is the `f`-th power of the Frobenius of `k`.
  have hψ (x : algebraicClosure k E) :
      (FiniteField.frobeniusAlgEquivOfAlgebraic k (algebraicClosure k E) ^
        Module.finrank k k') x = x ^ Fintype.card k' := by
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Module.card_eq_pow_finrank (K := k) (V := k')]
  have key (c : algebraicClosure k' E) :
      ((FiniteField.frobeniusAlgEquivOfAlgebraic k' (algebraicClosure k' E) ^ (-n.toAdd)) c : E) =
        (FiniteField.frobeniusAlgEquivOfAlgebraic k (algebraicClosure k E) ^
          (-(n ^ Module.finrank k k').toAdd)) (f c) := by
    rw [← hf, FiniteField.map_zpow_apply_of_forall_apply_eq_pow
      (FiniteField.frobeniusAlgEquivOfAlgebraic_apply k' (algebraicClosure k' E)) hψ f (-n.toAdd) c,
      ← zpow_natCast, ← zpow_mul, toAdd_pow, nsmul_eq_mul, mul_neg]
  simp only [hasWeilDegree_def]
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := hf' c
    rw [hf, h c, key]
  · rw [key, ← h (f c), hf]

omit [Fintype k'] in
/-- **Weil degrees are divisible by the degree of a fixed finite subfield.** If an automorphism
has Weil degree `n` over `k` and fixes the image of `k'`, then the degree of `k'` over `k` divides
`n`. -/
theorem HasWeilDegree.finrank_dvd [Finite k'] {τ : E ≃ₐ[K] E} {n : Multiplicative ℤ}
    (h : HasWeilDegree k τ n) (hτ : ∀ x : k', τ (algebraMap k' E x) = algebraMap k' E x) :
    (Module.finrank k k' : ℤ) ∣ n.toAdd := by
  let g : k' →* algebraicClosure k E :=
    (algebraMap k' E : k' →* E).codRestrict _ fun x ↦ mem_algebraicClosure_iff'.2 <|
      (Algebra.IsIntegral.isIntegral x).map (IsScalarTower.toAlgHom k k' E)
  have hg (x : k') : (g x : E) = algebraMap k' E x := rfl
  -- The Frobenius of `k'` over `k` has order `f`, and its `(-n)`-th power is trivial.
  have h1 : FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ (-n.toAdd) = 1 :=
    AlgEquiv.ext fun x ↦ (algebraMap k' E).injective <| by
      rw [← hg, FiniteField.map_zpow_apply_of_forall_apply_eq_pow
        (FiniteField.frobeniusAlgEquivOfAlgebraic_apply k k')
        (FiniteField.frobeniusAlgEquivOfAlgebraic_apply k (algebraicClosure k E)) g (-n.toAdd) x,
        ← hasWeilDegree_def.1 h, hg, hτ, AlgEquiv.one_apply]
  rw [← orderOf_dvd_iff_zpow_eq_one, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] at h1
  exact dvd_neg.1 h1

variable (k k' K E) in
/-- **The Weil group does not depend on the finite field**, among the finite fields contained in the
base field: if `k'` is a finite extension of `k` contained in `K`, then the Weil groups of `K` over
`k'` and over `k` are equal. -/
theorem weilSubgroup_eq_weilSubgroup_of_isScalarTower [Algebra k' K] [IsScalarTower k' K E] :
    weilSubgroup k' K E = weilSubgroup k K E := by
  ext τ
  simp only [mem_weilSubgroup_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨_, hasWeilDegree_iff_hasWeilDegree_pow.1 hn⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := HasWeilDegree.finrank_dvd (k := k) (k' := k') hm fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k' K E, AlgEquiv.commutes]
  refine ⟨.ofAdd n, (hasWeilDegree_iff_hasWeilDegree_pow (k := k)).2 ?_⟩
  convert hm
  rw [← ofAdd_toAdd m, hn, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm]

end FiniteField

/-! ### Change of the base field -/

section BaseField

variable {k F M E : Type*} [Field k] [Fintype k] [Field F] [Field M] [Field E] [Algebra F M]
  [Algebra F E] [Algebra M E] [IsScalarTower F M E] [Algebra k E]

/-- Restriction of scalars does not change the Weil degree. -/
@[simp]
theorem hasWeilDegree_restrictScalars_iff {τ : E ≃ₐ[M] E} {n : Multiplicative ℤ} :
    HasWeilDegree k (τ.restrictScalars F) n ↔ HasWeilDegree k τ n := by
  simp [hasWeilDegree_def]

variable (k F M E)

/-- The Weil group of `M` over `k` is the preimage of the Weil group of `F` under restriction of
scalars. -/
theorem comap_restrictScalarsHom_weilSubgroup :
    (weilSubgroup k F E).comap (AlgEquiv.restrictScalarsHom F) = weilSubgroup k M E := by
  ext τ
  simp [mem_weilSubgroup_iff]

/-- **The Weil group of an extension is the intersection** `W_M = W_F ∩ Gal(E/M)`: restriction of
scalars maps the Weil group of `M` over a finite extension `k'` of `k` contained in `M` onto the
automorphisms in the Weil group of `F` over `k` that fix `M`. -/
theorem map_restrictScalarsHom_weilSubgroup (k' : Type*) [Field k'] [Fintype k'] [Algebra k k']
    [Algebra k' E] [IsScalarTower k k' E] [Algebra k' M] [IsScalarTower k' M E] :
    (weilSubgroup k' M E).map (AlgEquiv.restrictScalarsHom F) =
      weilSubgroup k F E ⊓ embeddingSubgroup F M E := by
  rw [weilSubgroup_eq_weilSubgroup_of_isScalarTower k k' M E,
    ← comap_restrictScalarsHom_weilSubgroup k F M E, Subgroup.map_comap_eq,
    range_restrictScalarsHom_eq_embeddingSubgroup F M E, inf_comm]

end BaseField

/-! ### The inclusion of Weil groups -/

namespace WeilGroup

variable (k k' F M E : Type*) [Field k] [Fintype k] [Field k'] [Fintype k'] [Algebra k k'] [Field F]
  [Field M] [Field E] [Algebra F M] [Algebra F E] [Algebra M E] [IsScalarTower F M E] [Algebra k E]
  [Algebra k' E] [IsScalarTower k k' E] [Algebra k' M] [IsScalarTower k' M E]

/-- Restriction of scalars maps the Weil group of `M` over `k'` into the Weil group of `F` over
`k`. -/
private theorem restrictScalars_toGal_mem_weilSubgroup (w : WeilGroup k' M E) :
    (toGal k' M E w).restrictScalars F ∈ weilSubgroup k F E := by
  rw [← AlgEquiv.restrictScalarsHom_apply, ← Subgroup.mem_comap,
    comap_restrictScalarsHom_weilSubgroup, ← weilSubgroup_eq_weilSubgroup_of_isScalarTower k k']
  exact toGal_mem_weilSubgroup w

/-- **The inclusion of the Weil group of an extension.** Let `M` be an extension of `F` inside `E`,
and `k'` a finite extension of `k` contained in `M`. Restriction of scalars from `M` to `F` maps the
Weil group of `M` over `k'` injectively onto the elements of the Weil group of `F` over `k` that fix
`M` (`range_restrictScalars`). -/
def restrictScalars : WeilGroup k' M E →* WeilGroup k F E :=
  (equivWeilSubgroup k F E).symm.toMonoidHom.comp <|
    ((AlgEquiv.restrictScalarsHom F).comp (toGal k' M E)).codRestrict _
      fun w ↦ by simpa using restrictScalars_toGal_mem_weilSubgroup k k' F M E w

variable {k k' F M E} in
/-- The image in `Gal(E/F)` of an element of the Weil group of `M` is its restriction of scalars. -/
@[simp]
theorem toGal_restrictScalars (w : WeilGroup k' M E) :
    toGal k F E (restrictScalars k k' F M E w) = (toGal k' M E w).restrictScalars F := by
  simp [restrictScalars]

/-- The inclusion of the Weil group of an extension is injective. -/
theorem restrictScalars_injective : Function.Injective (restrictScalars k k' F M E) :=
  fun v w h ↦ toGal_injective k' M E <| AlgEquiv.restrictScalarsHom_injective F <| by
    simpa using congrArg (toGal k F E) h

/-- **The Weil group of an extension is the intersection** `W_M = W_F ∩ Gal(E/M)`: the image of the
Weil group of `M` consists of the elements of the Weil group of `F` that fix `M`. -/
theorem range_restrictScalars :
    (restrictScalars k k' F M E).range = (embeddingSubgroup F M E).comap (toGal k F E) := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨v, rfl⟩
    simp
  · obtain ⟨τ, hτ⟩ : toGal k F E w ∈ (AlgEquiv.restrictScalarsHom F).range := by
      rwa [range_restrictScalarsHom_eq_embeddingSubgroup F M E]
    have hτW : τ ∈ weilSubgroup k' M E := by
      rw [weilSubgroup_eq_weilSubgroup_of_isScalarTower k k',
        ← comap_restrictScalarsHom_weilSubgroup k F M E, Subgroup.mem_comap, hτ]
      exact toGal_mem_weilSubgroup w
    exact ⟨(equivWeilSubgroup k' M E).symm ⟨τ, hτW⟩, WeilGroup.ext <| by simpa using hτ⟩

/-- **Cosets of the Weil group of a finite extension.** If `F` has finitely many constants, `E / F`
is normal and `M / F` is finite, then the map `W_F / W_M → Gal(E/F) / Gal(E/M)` induced by the
inclusion is bijective. Here `W_M` is the subgroup of the elements of `W_F` that fix `M`, which is
the image of `restrictScalars` (`range_restrictScalars`). -/
theorem bijective_mapComap_toGal [Algebra k F] [IsScalarTower k F E] [Normal F E]
    [FiniteDimensional k (algebraicClosure k F)] [FiniteDimensional F M] :
    Function.Bijective (QuotientGroup.mapComap (toGal k F E) (embeddingSubgroup F M E)) := by
  refine ⟨QuotientGroup.injective_mapComap _ _,
    (QuotientGroup.surjective_mapComap_iff _ _).2 fun γ ↦ ?_⟩
  -- `Gal(E/M)` is open and `W_F` is dense, so every coset of `Gal(E/M)` meets `W_F`.
  have hopen : IsOpen (embeddingSubgroup F M E : Set Gal(E/F)) := by
    rw [← range_restrictScalarsHom_eq_embeddingSubgroup F M E]
    exact AlgEquiv.isOpen_range_restrictScalarsHom F M E
  obtain ⟨w, u, hu, h⟩ := (denseRange_toGal k F E).exists_mul_eq hopen γ.out
  refine ⟨w, ?_⟩
  rw [Function.comp_apply, ← QuotientGroup.out_eq' γ, ← h, QuotientGroup.eq]
  simpa using hu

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
      (fun m n h ↦ Multiplicative.toAdd.injective <|
        mul_left_cancel₀ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
          (by simpa using congrArg Multiplicative.toAdd h))
      fun _ _ ↦ isClosed_discrete _).isEmbedding
  rw [← (isEmbedding_toGal_prod_degree k F E).of_comp_iff, toGal_prod_degree_comp_restrictScalars]
  exact ((AlgEquiv.isEmbedding_restrictScalarsHom F M E).prodMap hpow).comp
    (isEmbedding_toGal_prod_degree k' M E)

/-- **The Weil group of a finite extension is an open subgroup**: if `M / F` is finite, then `W_M`,
with its Weil topology, is an open topological subgroup of `W_F`. -/
theorem isOpenEmbedding_restrictScalars [FiniteDimensional F M] :
    IsOpenEmbedding (restrictScalars k k' F M E) := by
  refine ⟨isEmbedding_restrictScalars k k' F M E, ?_⟩
  rw [← MonoidHom.coe_range, range_restrictScalars, Subgroup.coe_comap,
    ← range_restrictScalarsHom_eq_embeddingSubgroup F M E]
  exact (AlgEquiv.isOpen_range_restrictScalarsHom F M E).preimage (continuous_toGal k F E)

end Topology

end WeilGroup

end TauCeti
