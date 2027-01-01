/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Level
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.OrbitPreimage
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.OrbitPreimage
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.TwoForm.Pullback
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.SubMulAction
import TauCeti.Logic.Equiv.PartialEquiv
import TauCeti.Topology.Algebra.GroupAction.OpenPartialHomeomorph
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
a manifold. This file shows, under the hypotheses of the Marle–Guillemin–Sternberg normal form
at `p` (an adapted symplectic splitting of `T_pM` with complements `𝔪` and `𝔮` in the Lie
algebra, and the conditions on the moment map of the local model), that near the orbit of `p` it
is modelled on the reduced space of the symplectic slice: a neighbourhood of `G · p` in
`μ⁻¹(ν) / G` is homeomorphic to a neighbourhood of the origin in `μ_V⁻¹(0) / K`, where `V` is
the symplectic slice at `p` and `μ_V` the quadratic moment map of the linear action of `K` on it
(`TauCeti.CotangentBundle.exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction`).
The homeomorphism sends `G · p` to `K · 0` and preserves orbit types: if `G · x` goes to `K · v`,
then the stabilizer `G_x` is conjugate in `G` to the stabilizer `K_v`. So `G_x` and `K_v` have the
same conjugacy class in `G`, and a `G`-orbit-type stratum of the reduced space is carried into a
union of `K`-orbit-type strata of the model.

**The model.** By the Marle–Guillemin–Sternberg normal form
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`), a
`G`-invariant open neighbourhood `U` of `p` is carried by a `G`-equivariant diffeomorphism `Φ` onto
an open subset of the local model `Y = G ×_K (𝔪* × V)`, intertwining `μ` with the moment map `μ_Y`
of the model. At a coadjoint-fixed value the level of `μ_Y` is `G ×_K ({0} × μ_V⁻¹(0))`
(`TauCeti.CotangentBundle.balancedProductInducedMomentMap_eq_iff`). The orbit space `Y / G` is
`(𝔪* × V) / K` (`TauCeti.BalancedProduct.orbitRelQuotientHomeomorphRightTranslation`), and
`v ↦ (0, v)` embeds `μ_V⁻¹(0) / K` into it (`MulActionHom.isEmbedding_orbitRelQuotientMap`). So
`[v] ↦ G · [1, 0, v]` embeds `μ_V⁻¹(0) / K` into `Y / G`, with image the orbits in the level of
`μ_Y`. The inclusion `v ↦ [1, 0, v]` of the slice into `Y` is smooth and `K`-equivariant
(`TauCeti.CotangentBundle.contMDiff_mk_one_zero`,
`TauCeti.BalancedProduct.mk_toRightTranslation_one_zero_smul`).

**The chart.** The `G`-invariant set `μ⁻¹(ν) ∩ U` maps into `Y / G` by `x ↦ G · Φ(x)`. This induces
an embedding of `(μ⁻¹(ν) ∩ U) / G` (`MulActionHom.isEmbedding_orbitRelQuotientMap`), whose image is
the part of the image of `μ_V⁻¹(0) / K` lying in the open set of orbits meeting `Φ(U)`. The two
embeddings therefore differ by an open embedding of `(μ⁻¹(ν) ∩ U) / G` into `μ_V⁻¹(0) / K`
(`Topology.IsEmbedding.isOpenEmbedding_invFun_comp`), and `(μ⁻¹(ν) ∩ U) / G` is an open subset of
`μ⁻¹(ν) / G` (`MulActionHom.isOpenEmbedding_orbitRelQuotientMap`). Composing the inverse of the
second with the first gives the chart.

**Orbit types.** `Φ` is injective and equivariant on `U`, so it preserves stabilizers
(`TauCeti.MulAction.stabilizer_eq_of_injective`), and the stabilizer of `[1, 0, v]` in `G` is that
of `(0, v)`, hence of `v`, in `K` (`TauCeti.BalancedProduct.stabilizer_mk_toRightTranslation`).

## At a locally closed coadjoint orbit

When `ν` is not fixed by the coadjoint action, the reduced space is `μ⁻¹(O) / G` for the coadjoint
orbit `O` of `ν`. If `O` is locally closed in `𝔤*`, `G` is σ-compact and the model is chosen with
`R` vanishing on the complement `𝔮` (with `𝔤_ν + 𝔮 = 𝔤`), the normal form can be restricted so
that it carries `μ⁻¹(O)` onto the same set `G ×_K ({0} × μ_V⁻¹(0))` of the model
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_apply_mem_range_orbitMap_iff`). The chart
construction above only uses this description of the points of `μ⁻¹(O)` in the source of `Φ`, so
it gives a chart of `μ⁻¹(O) / G` at `G · p` with values in the same reduced space `μ_V⁻¹(0) / K`
of the slice, again preserving orbit types
(`exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction_of_isLocallyClosed`, in
the namespace `TauCeti.CotangentBundle`).

More generally the chart exists, together with the normal form that induces it, as soon as the
orbit map `[g] ↦ Ad*_g ν` of `G ⧸ G_ν` is a topological embedding
(`exists_partialDiffeomorph_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction`, in
the same namespace), with no condition on `R`. This covers both cases above: the orbit map of a
fixed value is that of a point, and that of a locally closed orbit of a σ-compact group is an
embedding (`Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_iff`).

## Main results

* `TauCeti.CotangentBundle.exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction`:
  a chart of the singular reduced space `μ⁻¹(ν) / G` at `G · p` with values in the reduced space
  `μ_V⁻¹(0) / K` of the symplectic slice, sending `G · p` to `K · 0` and preserving orbit types.
* `exists_partialDiffeomorph_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction`, in
  the namespace `TauCeti.CotangentBundle`: for an embedded coadjoint orbit `O` of `ν`, the chart of
  `μ⁻¹(O) / G` together with the normal form `Φ` that induces it, a symplectic partial
  diffeomorphism intertwining the momentum maps, so that statements about the local model can be
  carried to the reduced space. The module
  `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Poisson.Chart` shows that restriction
  of invariant functions along the slice map matches the vanishing ideals, is onto and matches
  Poisson brackets at the points of `μ⁻¹(O)`.
* `exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction_of_isLocallyClosed`, in
  the namespace `TauCeti.CotangentBundle`: the same chart of `μ⁻¹(O) / G` for a locally closed
  coadjoint orbit `O` of `ν`, which need not be fixed by the coadjoint action.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, p. 8 (reduction at a locally closed coadjoint orbit), Corollary 14 and
  Theorem 15 (the reduced space near an orbit is modelled on the reduced space of the symplectic
  slice).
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
  map_smul' k v := by simp

omit [TopologicalSpace G] in
private theorem zeroProdInclusion_apply (L : SubMulAction K V) (v : L) :
    zeroProdInclusion (𝔪 := 𝔪) L v = ((0 : StrongDual ℝ 𝔪), (v : V)) :=
  (rfl)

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
    BalancedProduct.orbitRelQuotientHomeomorphRightTranslation_symm_mk, zeroProdInclusion_apply]

/-- `K · v ↦ G · [1, 0, v]` is a topological embedding of `L / K` into the orbit space of the
local model. -/
private theorem isEmbedding_orbitRelQuotientZeroProd
    [ContinuousConstSMul K (StrongDual ℝ 𝔪 × V)] (L : SubMulAction K V) :
    IsEmbedding (orbitRelQuotientZeroProd (𝔪 := 𝔪) (G := G) L) := by
  refine (Homeomorph.isEmbedding _).comp
    ((zeroProdInclusion (𝔪 := 𝔪) L).isEmbedding_orbitRelQuotientMap ?_ surjective_id)
  exact (isEmbedding_prodMkRight _).comp IsEmbedding.subtypeVal

end Model

/-! ### Transport along an equivariant partial homeomorphism into the model -/

section Transport

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪] {V : Type*} [NormedAddCommGroup V]
  [DistribMulAction K V] [DistribMulAction K (StrongDual ℝ 𝔪)]
  {M : Type*} [TopologicalSpace M] [MulAction G M]
  {Φ : OpenPartialHomeomorph M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V))}
  (hΦs : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source)
  (hΦe : ∀ g : G, ∀ x ∈ Φ.source, Φ (g • x) = g • Φ x)

variable {Z : SubMulAction G M} {L : SubMulAction K V}
  (hZ : ∀ x ∈ Φ.source, x ∈ Z ↔
    ∃ g : G, ∃ v ∈ L, Φ x = BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v))

include hZ in
/-- The orbits of the part of `Z` in the source of `Φ` are carried to the orbits of the model
which come from `L` and meet the target of `Φ`. -/
private theorem range_orbitRelQuotientMap_restrictMulActionHom :
    range ((Z ⊓ Φ.sourceSubMulAction hΦs).restrictMulActionHom Φ
      fun g x hx ↦ hΦe g x (Φ.mem_sourceSubMulAction.1 hx.2)).orbitRelQuotientMap =
      range (orbitRelQuotientZeroProd (𝔪 := 𝔪) (G := G) L) ∩
        Quotient.mk (orbitRel G _) '' Φ.target := by
  ext q
  induction q using Quotient.inductionOn with | h y =>
  constructor
  · rintro ⟨q', hq'⟩
    induction q' using Quotient.inductionOn with | h x =>
    rw [MulActionHom.orbitRelQuotientMap_mk,
      SubMulAction.restrictMulActionHom_apply] at hq'
    obtain ⟨hxZ, hxU⟩ := x.property
    replace hxU := Φ.mem_sourceSubMulAction.1 hxU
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
        Φ.target :=
      hg ▸ (Φ.symm_map_of_intertwines (f := (g • ·)) (A := (g • ·))
        (fun x hx ↦ ⟨hΦs g x hx, hΦe g x hx⟩) hy').1
    have hx := Φ.map_target hT
    have hxZ : Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) (0, (v : V))) ∈ Z :=
      (hZ _ hx).2 ⟨1, v, v.property, Φ.right_inv hT⟩
    refine ⟨Quotient.mk _ ⟨_, hxZ, Φ.mem_sourceSubMulAction.2 hx⟩, ?_⟩
    rw [MulActionHom.orbitRelQuotientMap_mk, SubMulAction.restrictMulActionHom_apply, ← hyy',
      ← hq']
    exact congrArg (Quotient.mk _) (Φ.right_inv hT)

include hΦs hΦe in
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
  have hxS : x ∈ Φ.sourceSubMulAction hΦs := Φ.mem_sourceSubMulAction.2 hx
  have hstab := (TauCeti.MulAction.stabilizer_eq_of_injective _
    (Φ.isEmbedding_restrictMulActionHom (S := Φ.sourceSubMulAction hΦs)
      (fun _ ↦ Φ.mem_sourceSubMulAction.1) fun g x hx ↦ hΦe g x (Φ.mem_sourceSubMulAction.1 hx)
      ).injective (x := ⟨x, hxS⟩) fun g ↦ map_smul _ g _).trans
    (SubMulAction.stabilizer_of_subMul (⟨x, hxS⟩ : Φ.sourceSubMulAction hΦs))
  rw [SubMulAction.restrictMulActionHom_apply] at hstab
  rw [← hstab, ← hg, BalancedProduct.smul_mk_toRightTranslation, mul_one,
    BalancedProduct.stabilizer_mk_toRightTranslation]
  -- `K_(0, v) = K_v`.
  congr 2
  ext k
  simp [mem_stabilizer_iff]

include hΦs hΦe hZ in
/-- **The chart from an equivariant partial homeomorphism into the model.** If `Φ` carries the
points of `Z` in its source onto the classes `[g, 0, v]` with `v ∈ L`, there is a partial
homeomorphism `χ` from `Z / G` to `L / K` defined exactly on the orbits of the points of `Z` in the
source of `Φ`, with `G · [1, 0, v] = G · Φ x` whenever `χ` sends `G · x` to `K · v`. -/
private theorem exists_openPartialHomeomorph_orbitRelQuotientZeroProd [IsTopologicalGroup G]
    [ContinuousConstSMul K (StrongDual ℝ 𝔪 × V)] [ContinuousConstSMul G M]
    [Nonempty (orbitRel.Quotient G ↥(Z ⊓ Φ.sourceSubMulAction hΦs))]
    [Nonempty (orbitRel.Quotient K L)] :
    ∃ χ : OpenPartialHomeomorph (orbitRel.Quotient G Z) (orbitRel.Quotient K L),
      χ.source = range (SubMulAction.inclusionOfLE
        (inf_le_left : Z ⊓ Φ.sourceSubMulAction hΦs ≤ Z)).orbitRelQuotientMap ∧
      ∀ (x : M) (hx : x ∈ Z ⊓ Φ.sourceSubMulAction hΦs),
        orbitRelQuotientZeroProd (𝔪 := 𝔪) (G := G) L (χ (Quotient.mk _ ⟨x, hx.1⟩)) =
          Quotient.mk _ (Φ x) := by
  have hZU : Z ⊓ Φ.sourceSubMulAction hΦs ≤ Z := inf_le_left
  set ψ := (Z ⊓ Φ.sourceSubMulAction hΦs).restrictMulActionHom Φ
    (fun g x hx ↦ hΦe g x (Φ.mem_sourceSubMulAction.1 hx.2)) with hψ
  set a := orbitRelQuotientZeroProd (𝔪 := 𝔪) (G := G) L
  have ha := isEmbedding_orbitRelQuotientZeroProd (𝔪 := 𝔪) (G := G) L
  have hrange := range_orbitRelQuotientMap_restrictMulActionHom hΦs hΦe hZ
  have he₁ :=
    Z.isOpenEmbedding_orbitRelQuotientMap_inclusionOfLE_inf (Φ.isOpen_sourceSubMulAction hΦs)
  -- `(Z ⊓ source) / G` and `L / K` embed in the orbit space of the model, with images differing
  -- by the open set of orbits meeting the target of `Φ`; so the first is open in the second.
  have he₂ : IsOpenEmbedding (invFun a ∘ ψ.orbitRelQuotientMap) :=
    ha.isOpenEmbedding_invFun_comp (ψ.isEmbedding_orbitRelQuotientMap
      (Φ.isEmbedding_restrictMulActionHom (S := Z ⊓ Φ.sourceSubMulAction hΦs)
        (fun _ hx ↦ Φ.mem_sourceSubMulAction.1 hx.2) _) surjective_id)
      (isOpenMap_quotient_mk'_mul _ Φ.open_target) hrange
  have hab (q) : a (invFun a (ψ.orbitRelQuotientMap q)) = ψ.orbitRelQuotientMap q :=
    congrFun (comp_invFun_comp_of_range_subset (hrange.trans_le inter_subset_left)) q
  have he₁_mk (y : M) (hy : y ∈ Z ⊓ Φ.sourceSubMulAction hΦs) :
      (SubMulAction.inclusionOfLE hZU).orbitRelQuotientMap (Quotient.mk _ ⟨y, hy⟩) =
        Quotient.mk _ ⟨y, hy.1⟩ := by
    rw [MulActionHom.orbitRelQuotientMap_mk, SubMulAction.coe_inclusionOfLE]
  let χ := (he₁.toOpenPartialHomeomorph _).symm.trans (he₂.toOpenPartialHomeomorph _)
  have hχ (q) : χ ((SubMulAction.inclusionOfLE hZU).orbitRelQuotientMap q) =
      invFun a (ψ.orbitRelQuotientMap q) := by
    simp [χ, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  refine ⟨χ, by simp [χ], fun x hx ↦ ?_⟩
  rw [← he₁_mk x hx, hχ, hab, MulActionHom.orbitRelQuotientMap_mk, hψ,
    SubMulAction.restrictMulActionHom_apply]

include hΦs hΦe hZ in
/-- **Charts from an equivariant partial homeomorphism into the model.** If `Φ` carries the points
of `Z` in its source onto the classes `[g, 0, v]` with `v ∈ L`, and `p ∈ Z` to `[1, 0, 0]`, then
`Z / G` has a chart at `G · p` with values in `L / K`, sending `G · p` to `K · 0` and preserving
orbit types. Its source is the set of orbits meeting the source of `Φ`, and it sends the orbit of
`Φ⁻¹[1, 0, v]` to `K · v`. -/
private theorem exists_openPartialHomeomorph_of_forall_mem_iff [IsTopologicalGroup G]
    [ContinuousConstSMul K (StrongDual ℝ 𝔪 × V)] [ContinuousConstSMul G M] {p : M}
    (hp : p ∈ Φ.source) (hpZ : p ∈ Z) (hΦp : Φ p = BalancedProduct.mk K (K.toRightTranslation 1) 0)
    (h0 : (0 : V) ∈ L) :
    ∃ χ : OpenPartialHomeomorph (orbitRel.Quotient G Z) (orbitRel.Quotient K L),
      (Quotient.mk _ ⟨p, hpZ⟩ ∈ χ.source ∧ χ (Quotient.mk _ ⟨p, hpZ⟩) = Quotient.mk _ ⟨0, h0⟩) ∧
      (∀ (x : M) (hx : x ∈ Z), Quotient.mk _ ⟨x, hx⟩ ∈ χ.source ↔ x ∈ Φ.source) ∧
      (∀ (v : V) (hv : v ∈ L),
        BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈ Φ.target →
        ∀ hx : Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)) ∈ Z,
          χ (Quotient.mk _ ⟨_, hx⟩) = Quotient.mk _ ⟨v, hv⟩) ∧
      ∀ (x : M) (hx : x ∈ Z) (v : V) (hv : v ∈ L), Quotient.mk _ ⟨x, hx⟩ ∈ χ.source →
        χ (Quotient.mk _ ⟨x, hx⟩) = Quotient.mk _ ⟨v, hv⟩ →
          ∃ g : G, stabilizer G x =
            ((stabilizer K v).map K.subtype).map (MulAut.conj g).toMonoidHom := by
  have hpU : p ∈ Z ⊓ Φ.sourceSubMulAction hΦs := ⟨hpZ, Φ.mem_sourceSubMulAction.2 hp⟩
  have : Nonempty (orbitRel.Quotient G ↥(Z ⊓ Φ.sourceSubMulAction hΦs)) := ⟨Quotient.mk _ ⟨p, hpU⟩⟩
  have : Nonempty (orbitRel.Quotient K L) := ⟨Quotient.mk _ ⟨0, h0⟩⟩
  obtain ⟨χ, hsrc, haχ⟩ := exists_openPartialHomeomorph_orbitRelQuotientZeroProd hΦs hΦe hZ
  -- The orbit of `x ∈ Z` lies in the source of `χ` exactly when `x` lies in the invariant source
  -- of `Φ`.
  have hsrcx (x : M) (hx : x ∈ Z) : Quotient.mk _ ⟨x, hx⟩ ∈ χ.source ↔ x ∈ Φ.source := by
    rw [hsrc]
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hxU ↦ ⟨Quotient.mk _ ⟨x, hx, Φ.mem_sourceSubMulAction.2 hxU⟩,
      by rw [MulActionHom.orbitRelQuotientMap_mk, SubMulAction.coe_inclusionOfLE]⟩⟩
    induction q using Quotient.inductionOn with | h x' =>
    rw [MulActionHom.orbitRelQuotientMap_mk, SubMulAction.coe_inclusionOfLE] at hq
    obtain ⟨g₁, hg₁⟩ := orbitRel_apply.1 (Quotient.exact hq.symm)
    have hxg : g₁ • (x' : M) = x := congrArg Subtype.val hg₁
    exact hxg ▸ hΦs g₁ _ (Φ.mem_sourceSubMulAction.1 x'.property.2)
  -- A point `x` of `Z` in the source of `Φ` with `Φ x` in the orbit of `[1, 0, v]` goes to `K · v`.
  have hχa (x : M) (hx : x ∈ Z ⊓ Φ.sourceSubMulAction hΦs) (v : V) (hv : v ∈ L)
      (hv' : orbitRelQuotientZeroProd (𝔪 := 𝔪) (G := G) L (Quotient.mk _ ⟨v, hv⟩) =
        Quotient.mk _ (Φ x)) :
      χ (Quotient.mk _ ⟨x, hx.1⟩) = Quotient.mk _ ⟨v, hv⟩ :=
    (isEmbedding_orbitRelQuotientZeroProd L).injective ((haχ x hx).trans hv'.symm)
  refine ⟨χ, ⟨(hsrcx p hpZ).2 hp, hχa p hpU 0 h0 ?_⟩, hsrcx, fun v hv hT hx ↦ hχa _
    ⟨hx, Φ.mem_sourceSubMulAction.2 (Φ.map_target hT)⟩ v hv ?_, fun x hx v hv hxχ hxv ↦ ?_⟩
  · -- `Φ p = [1, 0, 0]` is the image of `K · 0`.
    rw [orbitRelQuotientZeroProd_mk]
    exact congrArg (Quotient.mk _) (hΦp.trans (by rw [Prod.zero_eq_mk])).symm
  · -- `Φ (Φ⁻¹ [1, 0, v]) = [1, 0, v]` is the image of `K · v`.
    rw [orbitRelQuotientZeroProd_mk, Φ.right_inv hT]
  · -- `x` lies in the source of `Φ`, and `G · Φ x` is the image of `K · v`.
    have hxU : x ∈ Φ.source := (hsrcx x hx).1 hxχ
    have hv' := haχ x ⟨hx, Φ.mem_sourceSubMulAction.2 hxU⟩
    rw [hxv] at hv'
    exact exists_stabilizer_eq_map_conj hΦs hΦe hxU (v := ⟨v, hv⟩) hv'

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

omit [CompleteSpace EM] [IM.Boundaryless] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M] in
include hf hfK hσK hμ in
/-- **Shrinking a normal form to where `σ` is nondegenerate.** A `G`-equivariant partial
diffeomorphism from `M` into the local model `Y = G ×_K (𝔪* × V)` with invariant source, pulling
the induced form `τ` of `Y` back to `σ` there and sending `p` to `[1, 0, 0]`, restricts to one with
the same properties on whose source `σ` is nondegenerate, if `σ` is nondegenerate at `p`. Its image
can be taken in a given `G`-invariant open neighbourhood `T` of `[1, 0, 0]`. -/
private theorem exists_restrOpen_nondegenerate {σ : SmoothTwoForm IM M}
    (hnd : (σ.bilinFormAt p).Nondegenerate) :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
      (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
    ∀ Φ₀ : PartialDiffeomorph IM
        𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) M
        (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) ∞,
      p ∈ Φ₀.source → Φ₀ p = BalancedProduct.mk K (K.toRightTranslation 1) 0 →
      (∀ g : G, ∀ x ∈ Φ₀.source, g • x ∈ Φ₀.source ∧ Φ₀ (g • x) = g • Φ₀ x) →
      σ.IsSymplecticMapOn (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ) Φ₀
        Φ₀.source →
      ∀ T : Set (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)), IsOpen T →
      BalancedProduct.mk K (K.toRightTranslation 1) 0 ∈ T → (∀ g : G, ∀ y ∈ T, g • y ∈ T) →
      ∃ Φ : PartialDiffeomorph IM
          𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) M
          (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) ∞,
        ⇑Φ = Φ₀ ∧ Φ.source ⊆ Φ₀.source ∧ p ∈ Φ.source ∧
        (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
        σ.IsSymplecticMapOn (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ) Φ
          Φ.source ∧
        (∀ x ∈ Φ.source, (σ.bilinFormAt x).Nondegenerate) ∧ MapsTo Φ Φ.source T := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  intro Φ₀ hp₀ hΦp hΦG₀ hΦσ₀ T hTo hT1 hTG
  -- `Φ₀` pulls `τ` back to `σ` with invertible differential, so `σ` is nondegenerate at `x` in the
  -- source exactly when `τ` is at `Φ₀ x`. Restrict `Φ₀` to the preimage of `W ∩ T`, for the open
  -- `G`-invariant set `W` where `τ` is nondegenerate, which contains `Φ₀ p`.
  have hnd_iff (x : M) (hx : x ∈ Φ₀.source) :=
    SmoothTwoForm.nondegenerate_bilinFormAt_iff_of_eval₂_mfderiv_eq
      (Φ₀.isInvertible_mfderiv (by simp) hx).bijective (hΦσ₀.apply hx)
  obtain ⟨W, hWo, hWG, hW1, hWτ⟩ :=
    exists_isOpen_nondegenerate_bilinFormAt_balancedProductInducedForm (n := 0)
      (hΦp ▸ (hnd_iff p hp₀).1 hnd)
  have hs := Φ₀.contMDiffOn.continuousOn.isOpen_inter_preimage Φ₀.open_source (hWo.inter hTo)
  have hsrc (x : M) := Φ₀.mem_restrOpen_inter_preimage_source hs (x := x)
  refine ⟨Φ₀.restrOpen _ hs, Φ₀.coe_restrOpen hs, fun x hx ↦ ((hsrc x).1 hx).1,
    (hsrc p).2 ⟨hp₀, hΦp ▸ ⟨hW1 1, hT1⟩⟩, Φ₀.restrOpen_inter_preimage_smul hΦG₀
      (t := W ∩ T) (fun g y hy ↦ ⟨hWG g y hy.1, hTG g y hy.2⟩) hs, ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [Φ₀.coe_restrOpen]
    exact hΦσ₀.mono fun x hx ↦ ((hsrc x).1 hx).1
  · obtain ⟨hx₀, hxW⟩ := (hsrc x).1 hx
    exact (hnd_iff x hx₀).2 (hWτ _ hxW.1)
  · rw [Φ₀.coe_restrOpen]
    exact ((hsrc x).1 hx).2.2

omit [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V] [CompleteSpace EM]
  [IM.Boundaryless] [IsManifold IM ∞ M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M] in
/-- **The classes over the slice of a partial diffeomorphism into the model.** For a
`G`-equivariant partial diffeomorphism `Φ₀` from `M` into the local model `Y = G ×_K (𝔪* × V)`
with invariant source, the classes `[g, a, v]` with `[1, 0, v]` in the target of `Φ₀` form an open
`G`-invariant set: the preimage under `[g, a, v] ↦ K · (a, v)` of the image of the open set of
`(a, v)` with `[1, 0, v]` in the target. -/
private theorem exists_isOpen_mk_mem_iff_mk_one_zero_mem_target :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    ∀ Φ₀ : PartialDiffeomorph IM
        𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) M
        (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) ∞,
      (∀ g : G, ∀ x ∈ Φ₀.source, g • x ∈ Φ₀.source ∧ Φ₀ (g • x) = g • Φ₀ x) →
      ∃ W : Set (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)), IsOpen W ∧
        (∀ (g : G) (y), y ∈ W → g • y ∈ W) ∧
        ∀ (g : G) (a : StrongDual ℝ 𝔪) (v : V),
          BalancedProduct.mk K (K.toRightTranslation g) (a, v) ∈ W ↔
            BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈
              Φ₀.target := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have : ContinuousSMul K (StrongDual ℝ 𝔪 × V) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) ∞
  intro Φ₀ hΦG₀
  obtain ⟨ι, hι⟩ : ∃ ι : V → BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V),
      ∀ u, ι u = BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), u) :=
    ⟨_, fun _ ↦ rfl⟩
  have hιc : Continuous ι := by
    simp only [funext hι]
    exact (contMDiff_mk_one_zero (I := I) (F := F)).continuous
  have hιK (k : K) (v : V) : ι (k • v) = (k : G) • ι v := by
    rw [hι, hι, BalancedProduct.mk_toRightTranslation_one_zero_smul]
  refine ⟨BalancedProduct.orbitProj ⁻¹'
      (Quotient.mk (orbitRel K (StrongDual ℝ 𝔪 × V)) '' (univ ×ˢ (ι ⁻¹' Φ₀.target))),
    BalancedProduct.continuous_orbitProj.isOpen_preimage _
      (isOpenMap_quotient_mk'_mul _ (isOpen_univ.prod (Φ₀.open_target.preimage hιc))),
    fun g y hy ↦ ?_, fun g a v ↦ ?_⟩
  · simpa only [mem_preimage, BalancedProduct.orbitProj_smul] using hy
  -- A representative `(a', v')` of `K · (a, v)` with `[1, 0, v']` in the target is `k • (a, v)`,
  -- and the target is `G`-invariant.
  simp only [mem_preimage, BalancedProduct.orbitProj_mk, mem_image, mem_prod, mem_univ, true_and]
  rw [← hι]
  refine ⟨fun ⟨z, hz, hz'⟩ ↦ ?_, fun hv ↦ ⟨(a, v), hv, rfl⟩⟩
  obtain ⟨k, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hz'))
  rw [Prod.smul_snd, hιK] at hz
  simpa using (Φ₀.toPartialEquiv.symm_map_of_intertwines (hΦG₀ (k : G)⁻¹) hz).1

omit [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V] [CompleteSpace EM]
  [IM.Boundaryless] [IsManifold IM ∞ M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M] in
/-- **Shrinking a normal form to the classes over its slice.** A `G`-equivariant partial
diffeomorphism `Φ₀` from `M` into the local model `Y = G ×_K (𝔪* × V)` with invariant source
restricts to one with the same properties whose target contains `[1, 0, v]` whenever it contains a
class `[g, a, v]`, and which is still defined at every point that `Φ₀` sends to some `[1, 0, v]`.
It is the restriction to the preimage of the open `G`-invariant set of classes `[g, a, v]` with
`[1, 0, v]` in the target of `Φ₀`. -/
private theorem exists_restrOpen_mk_one_zero_mem_target :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    ∀ Φ₀ : PartialDiffeomorph IM
        𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) M
        (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) ∞,
      (∀ g : G, ∀ x ∈ Φ₀.source, g • x ∈ Φ₀.source ∧ Φ₀ (g • x) = g • Φ₀ x) →
      ∃ Φ : PartialDiffeomorph IM
          𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) M
          (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) ∞,
        ⇑Φ = Φ₀ ∧ Φ.source ⊆ Φ₀.source ∧
        (∀ x ∈ Φ₀.source, ∀ v : V,
          Φ₀ x = BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) →
            x ∈ Φ.source) ∧
        (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
        ∀ (g : G) (a : StrongDual ℝ 𝔪) (v : V),
          BalancedProduct.mk K (K.toRightTranslation g) (a, v) ∈ Φ.target →
            BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈
              Φ.target := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  intro Φ₀ hΦG₀
  obtain ⟨W, hWo, hWG, hW⟩ := exists_isOpen_mk_mem_iff_mk_one_zero_mem_target Φ₀ hΦG₀
  have hs := Φ₀.contMDiffOn.continuousOn.isOpen_inter_preimage Φ₀.open_source hWo
  have hsrc (x : M) := Φ₀.mem_restrOpen_inter_preimage_source hs (x := x)
  have hΦ : ⇑(Φ₀.restrOpen _ hs) = Φ₀ := Φ₀.coe_restrOpen hs
  refine ⟨Φ₀.restrOpen _ hs, hΦ, fun x hx ↦ ((hsrc x).1 hx).1, fun x hx v hxv ↦
    (hsrc x).2 ⟨hx, ?_⟩, Φ₀.restrOpen_inter_preimage_smul hΦG₀ hWG hs, fun g a v hy ↦ ?_⟩
  · rw [hxv, hW, ← hxv]
    exact Φ₀.map_source hx
  -- `[g, a, v]` is the image of a point of the source, so it lies in `W`; so does `[1, 0, v]`.
  have hy' := (Φ₀.restrOpen _ hs).right_inv hy
  rw [hΦ] at hy'
  have hyW := ((hsrc _).1 ((Φ₀.restrOpen _ hs).map_target hy)).2
  rw [hy', hW] at hyW
  have hr : Φ₀ (Φ₀.symm (BalancedProduct.mk K (K.toRightTranslation 1)
      ((0 : StrongDual ℝ 𝔪), v))) =
      BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) :=
    Φ₀.right_inv hyW
  have hv : Φ₀.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)) ∈
      (Φ₀.restrOpen _ hs).source := by
    rw [hsrc, hr, hW]
    exact ⟨Φ₀.map_target hyW, hyW⟩
  have := (Φ₀.restrOpen _ hs).map_source hv
  rwa [hΦ, hr] at this

omit [I.Boundaryless] [IsClosed (K : Set G)] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [FiniteDimensional ℝ 𝔪] [IM.Boundaryless] [ProperSMul G M] in
/-- **The chart of the reduced space from a normal form.** Let `Φ` be a `G`-equivariant partial
homeomorphism from `M` into the local model with invariant source, sending `p` to `[1, 0, 0]`, such
that a point `x` of the source lies in the preimage `μ⁻¹(O)` of the coadjoint orbit `O` of `c`
exactly when `Φ x = [g, 0, v]` with `μ_V(v) = 0`. Then `μ⁻¹(O) / G` has a chart at `G · p` with
values in `μ_V⁻¹(0) / K`, defined on the orbits meeting the source of `Φ`, which sends `G · p` to
`K · 0` and the orbit of `Φ⁻¹[1, 0, v]` to `K · v`, and preserves orbit types. -/
private theorem exists_openPartialHomeomorph_orbitPreimageSubMulAction_of_forall_mem_iff
    {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    (hμM : σ.IsEquivariantMomentMap μ) {c : Module.Dual ℝ (GroupLieAlgebra I G)}
    {Φ : OpenPartialHomeomorph M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V))}
    (hΦG : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x)
    (hlev : ∀ x ∈ Φ.source, x ∈ hμM.orbitPreimageSubMulAction c ↔
      ∃ (g : G) (v : V), SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 ∧
        Φ x = BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v))
    (hp : p ∈ Φ.source) (hpc : p ∈ hμM.orbitPreimageSubMulAction c)
    (hΦp : Φ p = BalancedProduct.mk K (K.toRightTranslation 1) 0) :
    have hωK := fun k ↦ (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
    let hμV := ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F)) hωK
    ∃ χ : OpenPartialHomeomorph (orbitRel.Quotient G (hμM.orbitPreimageSubMulAction c))
        (orbitRel.Quotient K (hμV.orbitPreimageSubMulAction 0)),
      (∀ h0 : (0 : V) ∈ hμV.orbitPreimageSubMulAction 0,
        Quotient.mk _ ⟨p, hpc⟩ ∈ χ.source ∧ χ (Quotient.mk _ ⟨p, hpc⟩) = Quotient.mk _ ⟨0, h0⟩) ∧
      (∀ (x : M) (hx : x ∈ hμM.orbitPreimageSubMulAction c),
        Quotient.mk _ ⟨x, hx⟩ ∈ χ.source ↔ x ∈ Φ.source) ∧
      (∀ (v : V) (hv : v ∈ hμV.orbitPreimageSubMulAction 0),
        BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈ Φ.target →
        ∀ hx : Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)) ∈
          hμM.orbitPreimageSubMulAction c, χ (Quotient.mk _ ⟨_, hx⟩) = Quotient.mk _ ⟨v, hv⟩) ∧
      ∀ (x : M) (hx : x ∈ hμM.orbitPreimageSubMulAction c) (v : V)
        (hv : v ∈ hμV.orbitPreimageSubMulAction 0),
        Quotient.mk _ ⟨x, hx⟩ ∈ χ.source → χ (Quotient.mk _ ⟨x, hx⟩) = Quotient.mk _ ⟨v, hv⟩ →
          ∃ g : G, stabilizer G x =
            ((stabilizer K v).map K.subtype).map (MulAut.conj g).toMonoidHom := by
  intro hωK hμV
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul K (StrongDual ℝ 𝔪 × V) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have hL (v : V) : v ∈ hμV.orbitPreimageSubMulAction 0 ↔
      SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 :=
    hμV.mem_orbitPreimageSubMulAction_zero
  obtain ⟨χ, hχp, hχ⟩ := exists_openPartialHomeomorph_of_forall_mem_iff
    (L := hμV.orbitPreimageSubMulAction 0) (fun g x hx ↦ (hΦG g x hx).1)
    (fun g x hx ↦ (hΦG g x hx).2) (by simpa only [hL] using hlev) hp hpc hΦp
    ((hL 0).2 (SymplecticForm.linearActionMomentMap_zero _))
  exact ⟨χ, fun _ ↦ hχp, hχ⟩

include hf hfK hσK hμ in
/-- **The local charts of a singular reduced space come from the normal form** (Bates–Lerman). Under
the hypotheses of the Marle–Guillemin–Sternberg normal form at `p`
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`), let
`p ∈ μ⁻¹(O)` for the coadjoint orbit `O` of `c`, and let the orbit map `[g] ↦ Ad*_g ν` of the
momentum value `ν = μ(p)`, read in a basis `b` of `𝔤`, be a topological embedding: for instance `ν`
is fixed by the coadjoint action, or `O` is locally closed and `G` is σ-compact. Then there are a
normal form `Φ` at `p`, a `G`-equivariant partial diffeomorphism from `M` onto an open subset of the
local model `Y = G ×_K (𝔪* × V)` sending `p` to `[1, 0, 0]`, pulling the induced form `τ` of `Y`
back to `σ` and the momentum map `μ_Y` of `Y` back to `μ`, on whose source `σ` is nondegenerate and
whose target contains `[1, 0, v]` whenever it contains a class `[g, a, v]`, such that a point `x` of
the source lies in `μ⁻¹(O)` exactly when `Φ x = [g, 0, v]` with `μ_V(v) = 0`, and a homeomorphism
`χ` from an open subset of the reduced space `μ⁻¹(O) / G` onto an open subset of the reduced space
`μ_V⁻¹(0) / K` of the symplectic slice, such that `χ` is induced by `Φ`:
* the orbit of a point `x` of `μ⁻¹(O)` lies in the source of `χ` exactly when `x` lies in the
  source of `Φ`;
* `χ` sends the orbit of `Φ⁻¹[1, 0, v]` to `K · v`, for every `v ∈ μ_V⁻¹(0)` with `[1, 0, v]` in
  the target of `Φ`;
* whenever `χ` sends `G · x` to `K · v`, the stabilizer `G_x` is conjugate in `G` to `K_v`. -/
theorem exists_partialDiffeomorph_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction
    {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμM : σ.IsEquivariantMomentMap μ) (hnd : (σ.bilinFormAt p).Nondegenerate)
    (hνp : μ p = (ν : E →ₗ[ℝ] ℝ)) {c : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hpc : p ∈ hμM.orbitPreimageSubMulAction c)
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
        mfderiv IM IM (fun x : M ↦ (k : G) • x) p (e ((0, (a : 𝔪 →ₗ[ℝ] ℝ)), (0, v))))
    {κ : Type*} (b : Module.Basis κ ℝ (GroupLieAlgebra I G))
    (hO : IsEmbedding fun o : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer
        (ν : E →ₗ[ℝ] ℝ) ↦
      fun i ↦ (Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ) o (b i)) :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
      (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
    ∃ (Φ : PartialDiffeomorph IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
        M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) ∞)
      (χ : OpenPartialHomeomorph
        (orbitRel.Quotient G (hμM.orbitPreimageSubMulAction c))
        (orbitRel.Quotient K ((ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F))
          fun k ↦ (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
          ).orbitPreimageSubMulAction 0))),
      p ∈ Φ.source ∧ Φ p = BalancedProduct.mk K (K.toRightTranslation 1) 0 ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      σ.IsSymplecticMapOn (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ) Φ
        Φ.source ∧
      (∀ x ∈ Φ.source, balancedProductInducedMomentMap G hfK (Φ x) = μ x) ∧
      (∀ x ∈ Φ.source, (σ.bilinFormAt x).Nondegenerate) ∧
      (∀ (g : G) (a : StrongDual ℝ 𝔪) (v : V),
        BalancedProduct.mk K (K.toRightTranslation g) (a, v) ∈ Φ.target →
          BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈ Φ.target) ∧
      (∀ x ∈ Φ.source, x ∈ hμM.orbitPreimageSubMulAction c ↔
        ∃ (g : G) (v : V), SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 ∧
          Φ x = BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v)) ∧
      (∀ (x : M) (hx : x ∈ hμM.orbitPreimageSubMulAction c),
        Quotient.mk _ ⟨x, hx⟩ ∈ χ.source ↔ x ∈ Φ.source) ∧
      (∀ (v : V) (hv : v ∈ (ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F))
          fun k ↦ (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
          ).orbitPreimageSubMulAction 0),
        BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v) ∈ Φ.target →
        ∀ hx : Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), v)) ∈
          hμM.orbitPreimageSubMulAction c,
          χ (Quotient.mk _ ⟨_, hx⟩) = Quotient.mk _ ⟨v, hv⟩) ∧
      ∀ (x : M) (hx : x ∈ hμM.orbitPreimageSubMulAction c) (v : V)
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
  have hω (k : K) : ∀ u w : V, ωV (k • u) (k • w) = ωV u w :=
    (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
  obtain ⟨Φ₀, hp₀, hΦp, -, hΦG₀, hΦσ₀, hΦμ₀⟩ :=
    exists_partialDiffeomorph_balancedProductInducedMomentMap_eq (hf := hf) (hfK := hfK)
      (hσK := hσK) (hμ := hμ) hσc hσ hμM hnd hνp hK hj hP𝔮 hC hjν e he he𝔪 he𝔮 heK
  -- On an invariant open neighbourhood `T` of the zero orbit, the model meets the preimage of `O`
  -- along `G ×_K ({0} × μ_V⁻¹(0))`.
  obtain ⟨T, hTo, hT1, hTG, hTO⟩ :=
    exists_isOpen_forall_balancedProductInducedMomentMap_mem_range_orbitMap_iff_of_isEmbedding hμ b
      hO hω hj hjν
  obtain ⟨Φ₁, hΦ₁, hΦs₁, hp₁, hΦG₁, hΦσ₁, hΦnd₁, hΦT₁⟩ := exists_restrOpen_nondegenerate hf hfK
    hσK hμ hnd Φ₀ hp₀ hΦp hΦG₀ (SmoothTwoForm.isSymplecticMapOn_iff.2 hΦσ₀) T hTo hT1 hTG
  have hΦp₁ : Φ₁ p = BalancedProduct.mk K (K.toRightTranslation 1) 0 := by rw [hΦ₁, hΦp]
  obtain ⟨Φ, hΦ, hΦs, hpΦ, hΦG, hΦT⟩ := exists_restrOpen_mk_one_zero_mem_target Φ₁ hΦG₁
  have hp : p ∈ Φ.source := hpΦ p hp₁ 0 (hΦp₁.trans (by rw [Prod.zero_eq_mk]))
  have hΦμ (x : M) (hx : x ∈ Φ.source) : balancedProductInducedMomentMap G hfK (Φ x) = μ x := by
    rw [hΦ, hΦ₁]
    exact hΦμ₀ x (hΦs₁ (hΦs hx))
  have hlev (x : M) (hx : x ∈ Φ.source) : x ∈ hμM.orbitPreimageSubMulAction c ↔
      ∃ (g : G) (v : V), SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 ∧
        Φ x = BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v) := by
    rw [← hμM.orbitPreimageSubMulAction_apply_eq hpc]
    refine (Set.ext_iff.1 hμM.coe_orbitPreimageSubMulAction x).trans ?_
    rw [mem_preimage, hνp, ← hΦμ x hx]
    exact hTO _ (hΦ ▸ hΦT₁ (hΦs hx))
  obtain ⟨χ, -, hχs, hχv, hχ⟩ :=
    exists_openPartialHomeomorph_orbitPreimageSubMulAction_of_forall_mem_iff hσK hμM
      (Φ := Φ.toOpenPartialHomeomorph) hΦG hlev hp hpc ((congrFun hΦ p).trans hΦp₁)
  exact ⟨Φ, χ, hp, (congrFun hΦ p).trans hΦp₁, hΦG, hΦ ▸ hΦσ₁.mono hΦs, hΦμ,
    fun x hx ↦ hΦnd₁ x (hΦs hx), hΦT, hlev, hχs, hχv, hχ⟩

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
  -- The coadjoint orbit of `ν` is the point `ν`, and its orbit map is trivially an embedding.
  have : Subsingleton (G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer (ν : E →ₗ[ℝ] ℝ)) :=
    Representation.subsingleton_quotient_stabilizer_of_forall hν
  obtain ⟨Φ, χ, hp, hΦp, -, -, -, -, -, -, hχs, hχv, hχ⟩ :=
    exists_partialDiffeomorph_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction
      (hf := hf) (hfK := hfK) (hσK := hσK) (hμ := hμ) hσc hσ hμM hnd hνp
      ((hμM.mem_orbitPreimageSubMulAction_iff_of_forall_eq hν).2 hνp) hK hj hP𝔮 hC hjν e he
      he𝔪 he𝔮 heK (Module.finBasis ℝ (GroupLieAlgebra I G)) (.of_subsingleton _)
  -- `p = Φ⁻¹ [1, 0, 0]`, whose orbit `χ` sends to `K · 0`.
  have hT : BalancedProduct.mk K (K.toRightTranslation 1) ((0 : StrongDual ℝ 𝔪), (0 : V)) ∈
      Φ.target := by
    rw [← Prod.zero_eq_mk, ← hΦp]
    exact Φ.map_source hp
  have hpΦ : Φ.symm (BalancedProduct.mk K (K.toRightTranslation 1)
      ((0 : StrongDual ℝ 𝔪), (0 : V))) = p := by
    rw [← Prod.zero_eq_mk, ← hΦp]
    exact Φ.left_inv hp
  refine ⟨χ, fun hpZ h0 ↦ ⟨(hχs p hpZ).2 hp, ?_⟩, hχ⟩
  have h := hχv 0 h0 hT (hpΦ ▸ hpZ)
  -- The two classes are those of the same point `p`.
  convert h using 3
  exact Subtype.ext hpΦ.symm

include hf hfK hσK hμ in
/-- **Local charts of a singular reduced space at a locally closed coadjoint orbit**
(Bates–Lerman). Under the hypotheses of the Marle–Guillemin–Sternberg normal form at `p`
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`), with `G`
σ-compact, let the coadjoint orbit `O` of the moment value `ν = μ(p)` be locally closed in `𝔤*`,
let `𝔤_ν + 𝔮 = 𝔤`, and let `R` vanish on `𝔮`; the value `ν` need not be fixed by the coadjoint
action. Then there is a homeomorphism `χ` from an open neighbourhood of `G · p` in the reduced
space `μ⁻¹(O) / G` onto an open subset of the reduced space `μ_V⁻¹(0) / K` of the symplectic slice
`V`, where `μ_V` is the quadratic moment map of the action of `K` on `V`. It sends `G · p` to
`K · 0`, and whenever it sends `G · x` to `K · v`, the stabilizer `G_x` is conjugate in `G` to the
stabilizer `K_v`. -/
theorem exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction_of_isLocallyClosed
    [SigmaCompactSpace G] [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]
    {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμM : σ.IsEquivariantMomentMap μ) (hnd : (σ.bilinFormAt p).Nondegenerate)
    (hνp : μ p = (ν : E →ₗ[ℝ] ℝ))
    (hK : (K : Set G) = stabilizer G p)
    (hj : ∀ m, P (j m) = m) (hP𝔮 : ∀ q ∈ 𝔮, P q = 0) (hR𝔮 : ∀ q ∈ 𝔮, R q = 0)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range (j.coprod 𝔮.subtype)))
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0)
    (h𝔮 : Codisjoint (lieAnnihilator ℝ (GroupLieAlgebra I G)
      (M := Module.Dual ℝ (GroupLieAlgebra I G)) (ν : E →ₗ[ℝ] ℝ)).toSubmodule 𝔮)
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ))))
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
  -- Near the orbit of `p`, the normal form carries `μ⁻¹(O)` onto `G ×_K ({0} × μ_V⁻¹(0))`.
  obtain ⟨Φ, hp, hΦp, -, hΦG, -, -, hΦO⟩ := exists_partialDiffeomorph_apply_mem_range_orbitMap_iff
    (hf := hf) (hfK := hfK) (hσK := hσK) (hμ := hμ) hσc hσ hμM hnd hνp hK hj hP𝔮 hR𝔮 hC hjν h𝔮 hO
    e he he𝔪 he𝔮 heK
  obtain ⟨χ, hχp, -, -, hχ⟩ :=
    exists_openPartialHomeomorph_orbitPreimageSubMulAction_of_forall_mem_iff hσK hμM
      (Φ := Φ.toOpenPartialHomeomorph) hΦG
      (fun x hx ↦ (Set.ext_iff.1 hμM.coe_orbitPreimageSubMulAction x).trans (hΦO x hx)) hp
      (hμM.mem_orbitPreimageSubMulAction_of_mem_levelSubMulAction
        (hμM.mem_levelSubMulAction.2 hνp)) hΦp
  exact ⟨χ, fun _ ↦ hχp, hχ⟩

end Manifold

end TauCeti.CotangentBundle
