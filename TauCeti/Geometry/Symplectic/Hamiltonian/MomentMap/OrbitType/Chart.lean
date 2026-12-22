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

## Main results

* `TauCeti.CotangentBundle.exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction`:
  a chart of the singular reduced space `μ⁻¹(ν) / G` at `G · p` with values in the reduced space
  `μ_V⁻¹(0) / K` of the symplectic slice, sending `G · p` to `K · 0` and preserving orbit types.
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
  have hZU : Z ⊓ Φ.sourceSubMulAction hΦs ≤ Z := inf_le_left
  set ψ := (Z ⊓ Φ.sourceSubMulAction hΦs).restrictMulActionHom Φ
    (fun g x hx ↦ hΦe g x (Φ.mem_sourceSubMulAction.1 hx.2)) with hψ
  set a := orbitRelQuotientZeroProd (𝔪 := 𝔪) (G := G) L with ha_def
  have hpU : p ∈ Z ⊓ Φ.sourceSubMulAction hΦs := ⟨hpZ, Φ.mem_sourceSubMulAction.2 hp⟩
  have : Nonempty (orbitRel.Quotient G ↥(Z ⊓ Φ.sourceSubMulAction hΦs)) := ⟨Quotient.mk _ ⟨p, hpU⟩⟩
  have : Nonempty (orbitRel.Quotient K L) := ⟨Quotient.mk _ ⟨0, h0⟩⟩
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
  have hsrc : χ.source = range (SubMulAction.inclusionOfLE hZU).orbitRelQuotientMap := by
    simp [χ]
  have hχ (q) : χ ((SubMulAction.inclusionOfLE hZU).orbitRelQuotientMap q) =
      invFun a (ψ.orbitRelQuotientMap q) := by
    simp [χ, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  refine ⟨χ, ⟨hsrc ▸ ⟨Quotient.mk _ ⟨p, hpU⟩, he₁_mk p hpU⟩, ?_⟩, fun x hx v hv hxχ hxv ↦ ?_⟩
  · -- `Φ p = [1, 0, 0]` is the image of `K · 0`.
    have hpa : ψ.orbitRelQuotientMap (Quotient.mk _ ⟨p, hpU⟩) = a (Quotient.mk _ ⟨0, h0⟩) := by
      rw [MulActionHom.orbitRelQuotientMap_mk, hψ, SubMulAction.restrictMulActionHom_apply, ha_def,
        orbitRelQuotientZeroProd_mk]
      exact congrArg (Quotient.mk _) (hΦp.trans (by rw [Prod.zero_eq_mk]))
    rw [← he₁_mk p hpU, hχ, hpa, leftInverse_invFun ha.injective]
  · -- `x` lies in the source of `Φ`, which is invariant.
    obtain ⟨q, hq⟩ := hsrc ▸ hxχ
    induction q using Quotient.inductionOn with | h x' =>
    rw [MulActionHom.orbitRelQuotientMap_mk, SubMulAction.coe_inclusionOfLE] at hq
    obtain ⟨g₁, hg₁⟩ := orbitRel_apply.1 (Quotient.exact hq.symm)
    have hxg : g₁ • (x' : M) = x := congrArg Subtype.val hg₁
    have hxU : x ∈ Φ.source := hxg ▸ hΦs g₁ _ (Φ.mem_sourceSubMulAction.1 x'.property.2)
    have hx' : x ∈ Z ⊓ Φ.sourceSubMulAction hΦs := ⟨hx, Φ.mem_sourceSubMulAction.2 hxU⟩
    -- `G · Φ x` is the image of `K · v`.
    have hv' : a (Quotient.mk _ ⟨v, hv⟩) = Quotient.mk _ (Φ x) := by
      rw [← hxv, ← he₁_mk x hx', hχ, hab, MulActionHom.orbitRelQuotientMap_mk, hψ,
        SubMulAction.restrictMulActionHom_apply]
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
  have hZ (x : M) : x ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ) ↔ μ x = (ν : E →ₗ[ℝ] ℝ) :=
    hμM.mem_orbitPreimageSubMulAction_iff_of_forall_eq hν
  have hL (v : V) : v ∈ (ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F))
      hω).orbitPreimageSubMulAction 0 ↔
        SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 :=
    SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero _
  -- Near `p`, the normal form carries the level `μ = ν` onto `G ×_K ({0} × μ_V⁻¹(0))`.
  have hlev (x : M) (hx : x ∈ Φ.source) : x ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ) ↔
      ∃ g : G, ∃ v ∈ (ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F))
        hω).orbitPreimageSubMulAction 0,
        Φ x = BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v) := by
    rw [hZ, ← hΦμ x hx, balancedProductInducedMomentMap_eq_iff hμ hω (fun m ↦ ⟨j m, hj m⟩) hν]
    simp only [hL]
  obtain ⟨χ, hχp, hχ⟩ := exists_openPartialHomeomorph_of_forall_mem_iff
    (Φ := Φ.toOpenPartialHomeomorph) (fun g x hx ↦ (hΦG g x hx).1) (fun g x hx ↦ (hΦG g x hx).2)
    hlev hp ((hZ p).2 hνp) hΦp
    ((hL 0).2 (SymplecticForm.linearActionMomentMap_zero _))
  exact ⟨χ, fun _ _ ↦ hχp, hχ⟩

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
  have hω (k : K) : ∀ u w : V, ωV (k • u) (k • w) = ωV u w :=
    (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul K (StrongDual ℝ 𝔪 × V) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have hL (v : V) : v ∈ (ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F))
      hω).orbitPreimageSubMulAction 0 ↔
        SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 :=
    SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero _
  have hlev (x : M) (hx : x ∈ Φ.source) : x ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ) ↔
      ∃ g : G, ∃ v ∈ (ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F))
        hω).orbitPreimageSubMulAction 0,
        Φ x = BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v) := by
    refine (Set.ext_iff.1 hμM.coe_orbitPreimageSubMulAction x).trans ((hΦO x hx).trans ?_)
    simp only [hL]
  obtain ⟨χ, hχp, hχ⟩ := exists_openPartialHomeomorph_of_forall_mem_iff
    (Φ := Φ.toOpenPartialHomeomorph) (fun g x hx ↦ (hΦG g x hx).1) (fun g x hx ↦ (hΦG g x hx).2)
    hlev hp (hμM.mem_orbitPreimageSubMulAction_of_mem_levelSubMulAction
      (hμM.mem_levelSubMulAction.2 hνp))
    hΦp ((hL 0).2 (SymplecticForm.linearActionMomentMap_zero _))
  exact ⟨χ, fun _ _ ↦ hχp, hχ⟩

end Manifold

end TauCeti.CotangentBundle
