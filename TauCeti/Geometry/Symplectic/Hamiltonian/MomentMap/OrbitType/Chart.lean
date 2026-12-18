/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Level
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.OrbitPreimage
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.SubMulAction
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Maps.IsEmbedding

/-!
# Local charts of a singular reduced space

Let a Lie group `G` act smoothly and properly on a manifold `M`, preserving a closed two-form `σ`
with a coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `p ∈ M` be a point at which `σ` is
nondegenerate, with stabilizer `K = G_p` and moment value `ν = μ(p)` fixed by the coadjoint action
of `G`, for instance `ν = 0`. The singular reduced space at `ν` is the orbit space `μ⁻¹(ν) / G`,
here the orbit space of the preimage `μ⁻¹(O)` of the coadjoint orbit `O = {ν}`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitPreimageSubMulAction`). It is in general not
a manifold. This file shows that near the orbit of `p` it is modelled on the reduced space of the
symplectic slice: a neighbourhood of `G · p` in `μ⁻¹(ν) / G` is homeomorphic to a neighbourhood
of the origin in `μ_V⁻¹(0) / K`, where `V` is the symplectic slice at `p` and `μ_V` the quadratic
moment map of the linear action of `K` on it
(`TauCeti.CotangentBundle.exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction`).
The homeomorphism sends `G · p` to `K · 0` and preserves orbit types: if `G · x` goes to `K · v`,
then the stabilizer `G_x` is conjugate to the stabilizer `K_v`, so the chart carries the orbit-type
strata of the reduced space to those of the model.

**The model.** By the Marle–Guillemin–Sternberg normal form
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`), a
`G`-invariant open neighbourhood `U` of `p` is carried by a `G`-equivariant diffeomorphism `Φ` onto
an open subset of the local model `Y = G ×_K (𝔪* × V)`, intertwining `μ` with the moment map `μ_Y`
of the model. At a coadjoint-fixed value the level of `μ_Y` is `G ×_K ({0} × μ_V⁻¹(0))`
(`TauCeti.CotangentBundle.balancedProductInducedMomentMap_eq_iff`). The orbit space `Y / G` is
`(𝔪* × V) / K` (`TauCeti.BalancedProduct.orbitRelQuotientHomeomorphRightTranslation`), and
`v ↦ (0, v)` embeds `μ_V⁻¹(0) / K` into it (`MulActionHom.isEmbedding_orbitRelQuotientMap`). So
`[v] ↦ G · [1, 0, v]` embeds `μ_V⁻¹(0) / K` into `Y / G`, with image the orbits in the level of
`μ_Y`.

**The chart.** The `G`-invariant set `μ⁻¹(ν) ∩ U` maps into `Y / G` by `x ↦ G · Φ(x)`. This induces
an embedding of `(μ⁻¹(ν) ∩ U) / G` (`MulActionHom.isEmbedding_orbitRelQuotientMap`), whose image is
the part of the image of `μ_V⁻¹(0) / K` lying in the open set of orbits meeting `Φ(U)`. The two
embeddings therefore differ by an open embedding of `(μ⁻¹(ν) ∩ U) / G` into `μ_V⁻¹(0) / K`
(`Topology.IsEmbedding.isOpenEmbedding_invFun_comp`), and `(μ⁻¹(ν) ∩ U) / G` is an open subset of
`μ⁻¹(ν) / G` (`MulActionHom.isOpenEmbedding_orbitRelQuotientMap`). Composing the inverse of the
second with the first gives the chart.

**Orbit types.** `Φ` is injective and equivariant on `U`, so it preserves stabilizers
(`TauCeti.MulAction.stabilizer_eq_of_injective`), and the stabilizer of `[1, 0, v]` in `G` is that
of `(0, v)`, hence of `v`, in `K` (`TauCeti.BalancedProduct.stabilizer_eq_map_subtype_stabilizer`).

## Main results

* `TauCeti.CotangentBundle.exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction`:
  a chart of the singular reduced space `μ⁻¹(ν) / G` at `G · p` with values in the reduced space
  `μ_V⁻¹(0) / K` of the symplectic slice, sending `G · p` to `K · 0` and preserving orbit types.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Corollary 14 and Theorem 15 (the reduced space near an orbit is
  modelled on the reduced space of the symplectic slice).
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 2 (the local model of the zero level and its reduced space).
-/

public section

noncomputable section

open Function MulAction Set Topology
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.CotangentBundle

/-! ### The reduced space of the slice inside the orbit space of the model -/

section Model

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪] {V : Type*} [NormedAddCommGroup V]
  [DistribMulAction K V] [DistribMulAction K (StrongDual ℝ 𝔪)]

/-- The inclusion `v ↦ (0, v)` of a `K`-invariant subset of the slice `V` into `𝔪* × V`. -/
private def zeroProdInclusion (L : SubMulAction K V) : L →[K] StrongDual ℝ 𝔪 × V where
  toFun v := (0, v)
  map_smul' k v := by rw [Prod.smul_mk, smul_zero, SubMulAction.val_smul, id_eq]

/-- For a `K`-invariant subset `L` of the slice, the map `L / K → (G ×_K (𝔪* × V)) / G`,
`K · v ↦ G · [1, 0, v]`. -/
private def orbitRelQuotientZeroProd (L : SubMulAction K V) :
    orbitRel.Quotient K L →
      orbitRel.Quotient G (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) :=
  (BalancedProduct.orbitRelQuotientHomeomorphRightTranslation K (StrongDual ℝ 𝔪 × V)).symm ∘
    (zeroProdInclusion (𝔪 := 𝔪) L).orbitRelQuotientMap

private theorem orbitRelQuotientZeroProd_mk (L : SubMulAction K V) (v : L) :
    orbitRelQuotientZeroProd (𝔪 := 𝔪) (G := G) L (Quotient.mk _ v) =
      Quotient.mk (orbitRel G (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)))
        (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)) := by
  rw [orbitRelQuotientZeroProd, comp_apply, MulActionHom.orbitRelQuotientMap_mk,
    BalancedProduct.orbitRelQuotientHomeomorphRightTranslation_symm_mk]
  rfl

/-- `K · v ↦ G · [1, 0, v]` is a topological embedding of `L / K` into the orbit space of the
local model. -/
private theorem isEmbedding_orbitRelQuotientZeroProd
    [ContinuousConstSMul K (StrongDual ℝ 𝔪 × V)] (L : SubMulAction K V) :
    IsEmbedding (orbitRelQuotientZeroProd (𝔪 := 𝔪) (G := G) L) := by
  refine (Homeomorph.isEmbedding _).comp
    ((zeroProdInclusion (𝔪 := 𝔪) L).isEmbedding_orbitRelQuotientMap ?_ surjective_id)
  exact (isEmbedding_prodMkRight _).comp IsEmbedding.subtypeVal

omit [TopologicalSpace G] in
/-- The stabilizer of `[1, z]` in `G` is the stabilizer of `z` in `K`. -/
private theorem stabilizer_mk_toRightTranslation_one (z : StrongDual ℝ 𝔪 × V) :
    stabilizer G (BalancedProduct.mk K (K.toRightTranslation 1) z) =
      (stabilizer K z).map K.subtype := by
  -- `[1, z]` is the image of `z` under the `K`-equivariant map `ι = [1, ·]`, whose action map
  -- `[g, z] ↦ g • ι z = [g, z]` is the identity.
  let ι : StrongDual ℝ 𝔪 × V →ₑ[((↑) : K → G)]
      BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V) :=
    ⟨BalancedProduct.mk K (K.toRightTranslation 1), BalancedProduct.mk_toRightTranslation_one_smul⟩
  have hι (z : StrongDual ℝ 𝔪 × V) : ι z = BalancedProduct.mk K (K.toRightTranslation 1) z := rfl
  refine BalancedProduct.stabilizer_eq_map_subtype_stabilizer ι (W := univ) ?_ (mem_univ z)
  intro y _ y' _ h
  induction y using BalancedProduct.induction_on_toRightTranslation with | h g z =>
  induction y' using BalancedProduct.induction_on_toRightTranslation with | h g' z' =>
  simpa [hι, BalancedProduct.liftRightTranslation_mk] using h

end Model

/-! ### Transport along an equivariant partial homeomorphism into the model -/

section Transport

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪] {V : Type*} [NormedAddCommGroup V]
  [DistribMulAction K V] [DistribMulAction K (StrongDual ℝ 𝔪)]
  {M : Type*} [TopologicalSpace M] [MulAction G M]
  {Φ : OpenPartialHomeomorph M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V))}
  (hΦG : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x)

/-- The invariant source of `Φ`, as a `G`-invariant subset of `M`. -/
private def sourceSubMulAction : SubMulAction G M where
  carrier := Φ.source
  smul_mem' g _ hx := (hΦG g _ hx).1

/-- `Φ` on a `G`-invariant subset of its source, as a `G`-equivariant map. -/
private def restrictSourceHom (S : SubMulAction G M) (hS : (S : Set M) ⊆ Φ.source) :
    S →[G] BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V) where
  toFun x := Φ x
  map_smul' g x := (hΦG g x (hS x.property)).2

private theorem isEmbedding_restrictSourceHom (S : SubMulAction G M)
    (hS : (S : Set M) ⊆ Φ.source) : IsEmbedding (restrictSourceHom hΦG S hS) :=
  Φ.isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion hS)

/-- The orbits of the part of `Z` in the source of `Φ` form an open subset of `Z / G`. -/
private theorem isOpenEmbedding_orbitRelQuotientMap_inclusionOfLE_inf [ContinuousConstSMul G M]
    (Z : SubMulAction G M) :
    IsOpenEmbedding (SubMulAction.inclusionOfLE
      (inf_le_left : Z ⊓ sourceSubMulAction hΦG ≤ Z)).orbitRelQuotientMap := by
  refine MulActionHom.isOpenEmbedding_orbitRelQuotientMap _ ?_ surjective_id
  rw [SubMulAction.coe_inclusionOfLE]
  refine IsOpenEmbedding.inclusion inf_le_left ?_
  convert Φ.open_source.preimage continuous_subtypeVal using 1
  ext x
  exact and_iff_right x.property

variable {Z : SubMulAction G M} {L : SubMulAction K V}
  (hZ : ∀ x ∈ Φ.source, x ∈ Z ↔
    ∃ g : G, ∃ v ∈ L, Φ x = BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v))

include hZ in
/-- The orbits of the part of `Z` in the source of `Φ` are carried to the orbits of the model
which come from `L` and meet the target of `Φ`. -/
private theorem range_orbitRelQuotientMap_restrictSourceHom :
    range (restrictSourceHom hΦG (Z ⊓ sourceSubMulAction hΦG) inf_le_right).orbitRelQuotientMap =
      range (orbitRelQuotientZeroProd (𝔪 := 𝔪) (G := G) L) ∩
        Quotient.mk (orbitRel G _) '' Φ.target := by
  ext q
  induction q using Quotient.inductionOn with | h y =>
  constructor
  · rintro ⟨q', hq'⟩
    induction q' using Quotient.inductionOn with | h x =>
    rw [MulActionHom.orbitRelQuotientMap_mk] at hq'
    obtain ⟨hxZ, hxU⟩ := x.property
    obtain ⟨g, v, hv, hx⟩ := (hZ x hxU).1 hxZ
    refine ⟨⟨Quotient.mk _ ⟨v, hv⟩, ?_⟩, Φ x, Φ.map_source hxU, hq'⟩
    rw [orbitRelQuotientZeroProd_mk, ← hq']
    -- `[1, 0, v] = g⁻¹ • [g, 0, v] = g⁻¹ • Φ x`.
    refine Quotient.sound (orbitRel_apply.2 (mem_orbit_iff.2 ⟨g⁻¹, (?_ : g⁻¹ • Φ x = _)⟩))
    rw [hx, BalancedProduct.smul_mk_toRightTranslation, inv_mul_cancel]
  · rintro ⟨⟨q', hq'⟩, y', hy', hyy'⟩
    induction q' using Quotient.inductionOn with | h v =>
    rw [orbitRelQuotientZeroProd_mk, ← hyy'] at hq'
    -- `[1, 0, v]` is a translate of `y'`, so it lies in the invariant target of `Φ`.
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hq'))
    have hT : BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), (v : V)) ∈
        Φ.target := by
      rw [← hg, ← Φ.right_inv hy', ← (hΦG g _ (Φ.map_target hy')).2]
      exact Φ.map_source (hΦG g _ (Φ.map_target hy')).1
    have hx := Φ.map_target hT
    have hxZ : Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) (0, (v : V))) ∈ Z :=
      (hZ _ hx).2 ⟨1, v, v.property, Φ.right_inv hT⟩
    refine ⟨Quotient.mk _ ⟨_, hxZ, hx⟩, ?_⟩
    rw [MulActionHom.orbitRelQuotientMap_mk, ← hyy', ← hq']
    exact congrArg (Quotient.mk _) (Φ.right_inv hT)

include hΦG in
/-- **Orbit types along `Φ`.** If the orbit of a point `x` of the source of `Φ` is the image of
`K · v`, that is, `Φ x` is a translate of `[1, 0, v]`, then `G_x` is conjugate to `K_v`. -/
private theorem exists_stabilizer_eq_map_conj {x : M} (hx : x ∈ Φ.source) {v : L}
    (h : orbitRelQuotientZeroProd (𝔪 := 𝔪) (G := G) L (Quotient.mk _ v) = Quotient.mk _ (Φ x)) :
    ∃ g : G, stabilizer G x =
      ((stabilizer K (v : V)).map K.subtype).map (MulAut.conj g).toMonoidHom := by
  rw [orbitRelQuotientZeroProd_mk] at h
  obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h.symm))
  refine ⟨g, ?_⟩
  -- `Φ` is injective and equivariant on its invariant source, so it preserves stabilizers.
  have hstab : stabilizer G (Φ x) = stabilizer G x :=
    (TauCeti.MulAction.stabilizer_eq_of_injective _
      (isEmbedding_restrictSourceHom hΦG (sourceSubMulAction hΦG) fun _ ↦ id).injective
      (x := (⟨x, hx⟩ : sourceSubMulAction hΦG)) fun g ↦ map_smul _ g _).trans
      (SubMulAction.stabilizer_of_subMul (⟨x, hx⟩ : sourceSubMulAction hΦG))
  rw [← hstab, ← hg, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_mk_toRightTranslation_one]
  -- `K_(0, v) = K_v`.
  congr 2
  ext k
  simp [mem_stabilizer_iff]

include hΦG hZ in
/-- **Charts from an equivariant partial homeomorphism into the model.** If `Φ` carries the points
of `Z` in its source onto the classes `[g, 0, v]` with `v ∈ L`, and `p ∈ Z` to `[1, 0, 0]`, then
`Z / G` has a chart at `G · p` with values in `L / K`, sending `G · p` to `K · 0` and preserving
orbit types. -/
private theorem exists_openPartialHomeomorph_of_forall_mem_iff [IsTopologicalGroup G]
    [ContinuousConstSMul K (StrongDual ℝ 𝔪 × V)] [ContinuousConstSMul G M] {p : M}
    (hp : p ∈ Φ.source) (hpZ : p ∈ Z) (hΦp : Φ p = BalancedProduct.mk K (K.toRightTranslation 1) 0)
    (h0 : (0 : V) ∈ L) :
    ∃ χ : OpenPartialHomeomorph (orbitRel.Quotient G Z) (orbitRel.Quotient K L),
      (Quotient.mk _ ⟨p, hpZ⟩ ∈ χ.source ∧ χ (Quotient.mk _ ⟨p, hpZ⟩) = Quotient.mk _ ⟨0, h0⟩) ∧
      ∀ (x : M) (hx : x ∈ Z) (v : V) (hv : v ∈ L), Quotient.mk _ ⟨x, hx⟩ ∈ χ.source →
        χ (Quotient.mk _ ⟨x, hx⟩) = Quotient.mk _ ⟨v, hv⟩ →
          ∃ g : G, stabilizer G x =
            ((stabilizer K v).map K.subtype).map (MulAut.conj g).toMonoidHom := by
  have hZU : Z ⊓ sourceSubMulAction hΦG ≤ Z := inf_le_left
  set ψ := restrictSourceHom hΦG (Z ⊓ sourceSubMulAction hΦG) inf_le_right
  set a := orbitRelQuotientZeroProd (𝔪 := 𝔪) (G := G) L with ha_def
  have hpU : p ∈ Z ⊓ sourceSubMulAction hΦG := ⟨hpZ, hp⟩
  have : Nonempty (orbitRel.Quotient G ↥(Z ⊓ sourceSubMulAction hΦG)) :=
    ⟨Quotient.mk _ ⟨p, hpU⟩⟩
  have : Nonempty (orbitRel.Quotient K L) := ⟨Quotient.mk _ ⟨0, h0⟩⟩
  have ha := isEmbedding_orbitRelQuotientZeroProd (𝔪 := 𝔪) (G := G) L
  have hrange := range_orbitRelQuotientMap_restrictSourceHom hΦG hZ
  have he₁ := isOpenEmbedding_orbitRelQuotientMap_inclusionOfLE_inf hΦG Z
  -- `(Z ⊓ source) / G` and `L / K` embed in the orbit space of the model, with images differing
  -- by the open set of orbits meeting the target of `Φ`; so the first is open in the second.
  have he₂ : IsOpenEmbedding (invFun a ∘ ψ.orbitRelQuotientMap) :=
    ha.isOpenEmbedding_invFun_comp (ψ.isEmbedding_orbitRelQuotientMap
      (isEmbedding_restrictSourceHom hΦG _ _) surjective_id)
      (isOpenMap_quotient_mk'_mul _ Φ.open_target) hrange
  have hab (q) : a (invFun a (ψ.orbitRelQuotientMap q)) = ψ.orbitRelQuotientMap q :=
    invFun_eq (hrange.le (mem_range_self q)).1
  have he₁_mk (y : M) (hy : y ∈ Z ⊓ sourceSubMulAction hΦG) :
      (SubMulAction.inclusionOfLE hZU).orbitRelQuotientMap (Quotient.mk _ ⟨y, hy⟩) =
        Quotient.mk _ ⟨y, hy.1⟩ := by
    rw [MulActionHom.orbitRelQuotientMap_mk, SubMulAction.coe_inclusionOfLE]
  let χ := (he₁.toOpenPartialHomeomorph _).symm.trans (he₂.toOpenPartialHomeomorph _)
  have hsrc : χ.source = range (SubMulAction.inclusionOfLE hZU).orbitRelQuotientMap := by
    simp [χ]
  have hχ (q) : χ ((SubMulAction.inclusionOfLE hZU).orbitRelQuotientMap q) =
      invFun a (ψ.orbitRelQuotientMap q) := by
    simp [χ, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  refine ⟨χ, ⟨hsrc ▸ ⟨Quotient.mk _ ⟨p, hpU⟩, he₁_mk p hpU⟩, ?_⟩, fun x hx v hv hxχ hxv ↦ ?_⟩
  · -- `Φ p = [1, 0, 0]` is the image of `K · 0`.
    have hpa : ψ.orbitRelQuotientMap (Quotient.mk _ ⟨p, hpU⟩) = a (Quotient.mk _ ⟨0, h0⟩) := by
      rw [MulActionHom.orbitRelQuotientMap_mk, ha_def, orbitRelQuotientZeroProd_mk]
      exact congrArg (Quotient.mk _) (hΦp.trans (by rw [Prod.zero_eq_mk]))
    rw [← he₁_mk p hpU, hχ, hpa, leftInverse_invFun ha.injective]
  · -- `x` lies in the source of `Φ`, which is invariant.
    obtain ⟨q, hq⟩ := hsrc ▸ hxχ
    induction q using Quotient.inductionOn with | h x' =>
    rw [MulActionHom.orbitRelQuotientMap_mk, SubMulAction.coe_inclusionOfLE] at hq
    obtain ⟨g₁, hg₁⟩ := orbitRel_apply.1 (Quotient.exact hq.symm)
    have hxg : g₁ • (x' : M) = x := congrArg Subtype.val hg₁
    have hxU : x ∈ Φ.source := hxg ▸ (hΦG g₁ _ x'.property.2).1
    have hx' : x ∈ Z ⊓ sourceSubMulAction hΦG := ⟨hx, hxU⟩
    -- `G · Φ x` is the image of `K · v`.
    have h := hχ (Quotient.mk _ ⟨x, hx'⟩)
    rw [he₁_mk] at h
    have hv' := congrArg a (h.symm.trans hxv)
    rw [hab, MulActionHom.orbitRelQuotientMap_mk] at hv'
    exact exists_stabilizer_eq_map_conj hΦG hxU (v := ⟨v, hv⟩) hv'.symm

end Transport

/-! ### Charts of the reduced space near an orbit -/

section Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} [IsClosed (K : Set G)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪] [FiniteDimensional ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [DistribMulAction K (StrongDual ℝ 𝔪)]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M]
  {𝔮 : Submodule ℝ (GroupLieAlgebra I G)} {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G} {p : M}
  {ωV : SymplecticForm V} {ν : E →L[ℝ] ℝ} {P : E →L[ℝ] 𝔪}
  {R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}

variable
  (hf : ContMDiff 𝓘(ℝ, StrongDual ℝ 𝔪 × V) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (localModelMap ωV ν P R))
  (hfK : ∀ (k : K) (z : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • z) =
    localModelMap ωV ν P R z ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹)
  (hσK : ∀ k : K, SmoothForm.mpullback (fun z : StrongDual ℝ 𝔪 × V ↦ k • z)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) (localModelForm 𝔪 ωV) =
      localModelForm 𝔪 ωV)
  (hμ : (localModelForm 𝔪 ωV).IsMomentMap
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
    fun z ↦ (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)

include hf hfK hσK hμ in
/-- **Local charts of a singular reduced space** (Bates–Lerman). Under the hypotheses of the
Marle–Guillemin–Sternberg normal form at `p`
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`), let the
moment value `ν = μ(p)` be fixed by the coadjoint action of `G`. Then there is a homeomorphism `χ`
from an open neighbourhood of `G · p` in the reduced space `μ⁻¹(ν) / G` onto an open subset of the
reduced space `μ_V⁻¹(0) / K` of the symplectic slice `V`, where `μ_V` is the quadratic moment map
of the action of `K` on `V`. It sends `G · p` to `K · 0`, and whenever it sends `G · x` to `K · v`,
the stabilizer `G_x` is conjugate in `G` to the stabilizer `K_v`. The two reduced spaces are the
orbit spaces of the preimages of the coadjoint orbits `{ν}` and `{0}`. -/
theorem exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction
    {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμM : σ.IsEquivariantMomentMap μ) (hnd : (σ.bilinFormAt p).Nondegenerate)
    (hνp : μ p = (ν : E →ₗ[ℝ] ℝ))
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    (hK : (K : Set G) = stabilizer G p)
    (hj : ∀ m, P (j m) = m) (hP𝔮 : ∀ q ∈ 𝔮, P q = 0)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range (j.coprod 𝔮.subtype)))
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0)
    (e : ((𝔪 × Module.Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p)
    (he : ∀ x y, σ.eval₂ p (e x) (e y) = y.1.2 x.1.1 - x.1.2 y.1.1 +
      ν (⁅(x.2.1 : GroupLieAlgebra I G), y.2.1⁆ : GroupLieAlgebra I G) + ωV x.2.2 y.2.2)
    (he𝔪 : ∀ m, e ((m, 0), (0, 0)) = InfinitesimalAction.fundamental I G IM M (j m) p)
    (he𝔮 : ∀ q : 𝔮, e ((0, 0), (q, 0)) = InfinitesimalAction.fundamental I G IM M q p)
    (heK : ∀ (k : K) (a : StrongDual ℝ 𝔪) (v : V),
      e ((0, ((k • a : StrongDual ℝ 𝔪) : 𝔪 →ₗ[ℝ] ℝ)), (0, k • v)) =
        mfderiv IM IM (fun x : M ↦ (k : G) • x) p (e ((0, (a : 𝔪 →ₗ[ℝ] ℝ)), (0, v)))) :
    ∃ χ : OpenPartialHomeomorph
        (orbitRel.Quotient G (hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ)))
        (orbitRel.Quotient K ((ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F))
          fun k ↦ (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
          ).orbitPreimageSubMulAction 0)),
      (∀ (hp : p ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ))
        (h0 : (0 : V) ∈ (ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F))
          fun k ↦ (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
          ).orbitPreimageSubMulAction 0),
        Quotient.mk _ ⟨p, hp⟩ ∈ χ.source ∧ χ (Quotient.mk _ ⟨p, hp⟩) = Quotient.mk _ ⟨0, h0⟩) ∧
      ∀ (x : M) (hx : x ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ)) (v : V)
        (hv : v ∈ (ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F))
          fun k ↦ (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
          ).orbitPreimageSubMulAction 0),
        Quotient.mk _ ⟨x, hx⟩ ∈ χ.source → χ (Quotient.mk _ ⟨x, hx⟩) = Quotient.mk _ ⟨v, hv⟩ →
          ∃ g : G, stabilizer G x =
            ((stabilizer K v).map K.subtype).map (MulAut.conj g).toMonoidHom := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  obtain ⟨Φ, hp, hΦp, -, hΦG, -, hΦμ⟩ :=
    exists_partialDiffeomorph_balancedProductInducedMomentMap_eq (hf := hf) (hfK := hfK)
      (hσK := hσK) (hμ := hμ) hσc hσ hμM hnd hνp hK hj hP𝔮 hC hjν e he he𝔪 he𝔮 heK
  have hω (k : K) : ∀ u w : V, ωV (k • u) (k • w) = ωV u w :=
    (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul K (StrongDual ℝ 𝔪 × V) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  -- The two reduced spaces are those of the levels `μ = ν` and `μ_V = 0`.
  have hZ (x : M) : x ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ) ↔ μ x = (ν : E →ₗ[ℝ] ℝ) := by
    refine hμM.mem_orbitPreimageSubMulAction.trans
      ⟨fun ⟨g, hg⟩ ↦ hg ▸ hν g, fun h ↦ ⟨1, ?_⟩⟩
    rw [hν 1, h]
  have hL (v : V) : v ∈ (ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F))
      hω).orbitPreimageSubMulAction 0 ↔
        SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 := by
    rw [SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction]
    exact ⟨fun ⟨_, h⟩ ↦ by rw [← h, map_zero], fun h ↦ ⟨1, by rw [map_zero, h]⟩⟩
  -- Near `p`, the normal form carries the level `μ = ν` onto `G ×_K ({0} × μ_V⁻¹(0))`.
  have hlev (x : M) (hx : x ∈ Φ.source) : x ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ) ↔
      ∃ g : G, ∃ v ∈ (ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F))
        hω).orbitPreimageSubMulAction 0,
        Φ x = BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v) := by
    rw [hZ, ← hΦμ x hx, balancedProductInducedMomentMap_eq_iff hμ hω (fun m ↦ ⟨j m, hj m⟩) hν]
    simp only [hL]
  obtain ⟨χ, hχp, hχ⟩ := exists_openPartialHomeomorph_of_forall_mem_iff
    (Φ := Φ.toOpenPartialHomeomorph) hΦG hlev hp ((hZ p).2 hνp) hΦp
    ((hL 0).2 (SymplecticForm.linearActionMomentMap_zero _))
  exact ⟨χ, fun _ _ ↦ hχp, hχ⟩

end Manifold

end TauCeti.CotangentBundle
