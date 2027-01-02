/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Conjugate
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Chart
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Cone.Basic
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Conical charts of a singular reduced space

Let a Lie group `G` act smoothly and properly on a manifold `M`, preserving a closed two-form `σ`
with a coadjoint-equivariant moment map `μ`, and let `p ∈ M` be a point at which `σ` is
nondegenerate, with stabilizer `K = G_p` and moment value `ν = μ(p)` fixed by the coadjoint action,
for instance `ν = 0`. Near `G · p`, the singular reduced space `μ⁻¹(ν) / G` is modelled on the
reduced space `μ_V⁻¹(0) / K` of the symplectic slice `V` at `p`
(`TauCeti.CotangentBundle.exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction`).
This file shows that it is locally a product of a vector space with an open cone over a compact
space, the orbit-type stratum of `p` being the product of the vector space with the apex. This is
the local conical structure of Sjamaar–Lerman's stratified spaces.

**The linear model.** Let `V^K` be the fixed vectors of `K` in `V`, `W = (V^K)^ω` and
`Z_W = μ_V⁻¹(0) ∩ W` the zero level of the normal representation. For a cone gauge `ρ` on `Z_W`,
with link `L = {w ∈ Z_W | ρ w = 1}`, the reduced space of the slice is
`μ_V⁻¹(0) / K ≃ₜ V^K × C(L / K)`
(`TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphProdOpenCone`), and the orbit of `v` lies
over the apex exactly when `v` is fixed by `K`
(`TauCeti.SymplecticForm.snd_linearActionZeroLevelHomeomorphProdOpenCone_mk_eq_apex_iff`).

**The conical chart.** Composing the slice chart with this homeomorphism gives a homeomorphism `χ`
from an open neighbourhood of `G · p` in `μ⁻¹(ν) / G` onto an open subset of `V^K × C(L / K)`, with
`χ (G · p) = (0, apex)`
(`TauCeti.CotangentBundle.exists_openPartialHomeomorph_orbitRelQuotient_prod_openCone`).
It carries the orbit-type stratum of `p` onto the part of its image over the apex: for `G · x` in
its source, `χ (G · x)` lies over the apex exactly when the stabilizer `G_x` is conjugate to `K`.
The slice chart sends `G · x` to an orbit `K · v` with `G_x` conjugate to `K_v`, and `K_v ≤ K`.
A compact subgroup of a Lie group is conjugate to no proper subgroup of itself
(`TauCeti.Lie.eq_of_le_of_map_conj_eq_map_conj`), and `K` is compact because the action is
proper, so `G_x` is conjugate to `K` exactly when `K_v = K`, that is, when `v` is fixed by `K`.
Off the apex, `χ` sends `G · x` to `(u, (t, [w]))` with `t > 0` and `w ∈ L`, and `G_x` is conjugate
to `K_(u + t w) = K_w`: the orbit type depends only on the point `[w]` of the link `L / K`.

**At a locally closed coadjoint orbit.** The value `ν` need not be fixed by the coadjoint action:
when its coadjoint orbit `O` is locally closed in `𝔤*` and `G` is σ-compact, the reduced space
`μ⁻¹(O) / G` has a slice chart onto an open subset of `μ_V⁻¹(0) / K` with the same two properties
(`TauCeti.CotangentBundle.exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction`,
since such an orbit is embedded),
and composing it with the same homeomorphism gives the conical chart of `μ⁻¹(O) / G` at `G · p`
(`TauCeti.CotangentBundle.`
`exists_openPartialHomeomorph_orbitRelQuotient_prod_openCone_of_isLocallyClosed`).

## Main results

* `TauCeti.CotangentBundle.exists_openPartialHomeomorph_orbitRelQuotient_prod_openCone`:
  the conical chart of the singular reduced space at `G · p`, carrying the orbit-type stratum of
  `p` to the apex.
* `TauCeti.CotangentBundle.`
  `exists_openPartialHomeomorph_orbitRelQuotient_prod_openCone_of_isLocallyClosed`: the conical
  chart of the reduced space `μ⁻¹(O) / G` at a locally closed coadjoint orbit `O`.

## References

* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 1 (cone-like stratified spaces) and Section 2 (the local model).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Corollary 14 and Theorem 15.
-/

public section

noncomputable section

open MulAction Set
open scoped Manifold

namespace TauCeti

/-! ### The conical chart of the reduced space near an orbit -/

namespace CotangentBundle

open scoped ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G}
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

omit [I.Boundaryless] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G] [ProperSMul G M] in
include I in
/-- Composing a slice chart of a reduced space with the homeomorphism
`μ_V⁻¹(0) / K ≃ₜ V^K × C(L / K)` gives a conical chart carrying the orbit-type stratum of `p` to
the apex, with constant orbit types along the rays of the cone, when the slice chart sends `G · p`
to `K · 0` and preserves orbit types. -/
private theorem exists_openPartialHomeomorph_prod_openCone_of_openPartialHomeomorph
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w) (hKc : IsCompact (K : Set G))
    {ρ : V → ℝ} (hρ : (SymplecticForm.normalZeroLevel 𝓘(ℝ, F) hω).IsConeGauge ρ)
    {Z : SubMulAction G M}
    (χ : OpenPartialHomeomorph (orbitRel.Quotient G Z) (orbitRel.Quotient K
      ((ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F))
        hω).orbitPreimageSubMulAction 0)))
    (hχp : ∀ (hp : p ∈ Z) (h0 : (0 : V) ∈ (ωV.isEquivariantMomentMap_linearActionMomentMap
        (I := 𝓘(ℝ, F)) hω).orbitPreimageSubMulAction 0),
      Quotient.mk _ ⟨p, hp⟩ ∈ χ.source ∧ χ (Quotient.mk _ ⟨p, hp⟩) = Quotient.mk _ ⟨0, h0⟩)
    (hχ : ∀ (x : M) (hx : x ∈ Z) (v : V) (hv : v ∈ (ωV.isEquivariantMomentMap_linearActionMomentMap
        (I := 𝓘(ℝ, F)) hω).orbitPreimageSubMulAction 0),
      Quotient.mk _ ⟨x, hx⟩ ∈ χ.source → χ (Quotient.mk _ ⟨x, hx⟩) = Quotient.mk _ ⟨v, hv⟩ →
        ∃ g : G, stabilizer G x =
          ((stabilizer K v).map K.subtype).map (MulAut.conj g).toMonoidHom) :
    ∃ χ' : OpenPartialHomeomorph (orbitRel.Quotient G Z)
        ((Representation.ofDistribMulAction ℝ K V).invariants ×
          OpenCone (orbitRel.Quotient K hρ.link)),
      (∀ hp : p ∈ Z,
        Quotient.mk _ ⟨p, hp⟩ ∈ χ'.source ∧ χ' (Quotient.mk _ ⟨p, hp⟩) = (0, OpenCone.apex _)) ∧
      ∀ (x : M) (hx : x ∈ Z), Quotient.mk _ ⟨x, hx⟩ ∈ χ'.source →
        ((χ' (Quotient.mk _ ⟨x, hx⟩)).2 = OpenCone.apex _ ↔
          ∃ g : G, stabilizer G x = K.map (MulAut.conj g).toMonoidHom) ∧
        ∀ (w : hρ.link) (t : NNReal), 0 < t →
          (χ' (Quotient.mk _ ⟨x, hx⟩)).2 = OpenCone.mk (Quotient.mk _ w) t →
            ∃ g : G, stabilizer G x =
              ((stabilizer K (w : V)).map K.subtype).map (MulAut.conj g).toMonoidHom := by
  have : ContinuousSMul K V := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, V)) ∞
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
  -- `V^K` is symplectic, as `K` is compact.
  have hfix := SymplecticForm.isSymplectic_invariants_ofDistribMulAction hω
  set Ψ := SymplecticForm.linearActionZeroLevelHomeomorphProdOpenCone 𝓘(ℝ, F) hω hfix hρ
  refine ⟨χ.transHomeomorph Ψ, fun hp ↦ ?_, fun x hx hxχ ↦ ?_⟩
  · have h0 := (SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero
      (ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F)) hω)).2
        (SymplecticForm.linearActionMomentMap_zero ωV)
    obtain ⟨hps, hp0⟩ := hχp hp h0
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.transHomeomorph_apply,
      Function.comp_apply, hp0, SymplecticForm.linearActionZeroLevelHomeomorphProdOpenCone_mk_zero]
    exact ⟨hps, rfl⟩
  · -- `χ` sends `G · x` to some `K · v`, with `G_x` conjugate to `K_v`.
    rw [OpenPartialHomeomorph.transHomeomorph_source] at hxχ
    rw [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply]
    obtain ⟨v, hv⟩ := Quotient.exists_rep (χ (Quotient.mk _ ⟨x, hx⟩))
    obtain ⟨g, hg⟩ := hχ x hx v v.property hxχ hv.symm
    rw [← hv]
    refine ⟨?_, fun w t ht hw ↦ ?_⟩
    · rw [SymplecticForm.snd_linearActionZeroLevelHomeomorphProdOpenCone_mk_eq_apex_iff]
      have hKv : ((stabilizer K (v : V)).map K.subtype = K ↔ stabilizer K (v : V) = ⊤) := by
        rw [← Subgroup.map_injective K.subtype_injective |>.eq_iff, ← MonoidHom.range_eq_map,
          Subgroup.range_subtype]
      refine ⟨fun htop ↦ ⟨g, by rw [hg, hKv.2 htop]⟩, fun ⟨g', hg'⟩ ↦ hKv.1 ?_⟩
      -- `K_v ≤ K` is conjugate to `K`, so it is all of `K`.
      refine Lie.eq_of_le_of_map_conj_eq_map_conj (I := I) hKc ?_ (hg.symm.trans hg')
      exact (Subgroup.map_le_range _ _).trans_eq (Subgroup.range_subtype K)
    · -- `K_v` is conjugate in `K` to the stabilizer of `w`.
      obtain ⟨k, hk⟩ := open SymplecticForm in
        exists_stabilizer_eq_map_conj_of_snd_linearActionZeroLevelHomeomorphProdOpenCone_mk_eq
          hω hfix hρ ht hw
      refine ⟨g * k, ?_⟩
      rw [hg, hk, Subgroup.map_map_conj, Subgroup.map_conj_map_conj, Subgroup.coe_subtype]

variable
  (hfK : ∀ (k : K) (z : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • z) =
    localModelMap ωV ν P R z ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹)
  (hσK : ∀ k : K, SmoothForm.mpullback (fun z : StrongDual ℝ 𝔪 × V ↦ k • z)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) (localModelForm 𝔪 ωV) =
      localModelForm 𝔪 ωV)
  (hμ : (localModelForm 𝔪 ωV).IsMomentMap
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
    fun z ↦ (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)

include hfK hσK hμ in
/-- **Conical charts of a singular reduced space** (Sjamaar–Lerman, Bates–Lerman). Under the
hypotheses of the Marle–Guillemin–Sternberg normal form at `p`
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`), let the
moment value `ν = μ(p)` be fixed by the coadjoint action of `G`, and let `ρ` be a cone gauge on the
zero level `Z_W` of the normal representation of `K = G_p` on the symplectic slice `V`, with link
`L = {w ∈ Z_W | ρ w = 1}`. Then there is a homeomorphism `χ` from an open neighbourhood of `G · p`
in the reduced space `μ⁻¹(ν) / G` onto an open subset of `V^K × C(L / K)`, with
`χ (G · p) = (0, apex)`. For `G · x` in its source, `χ (G · x)` lies over the apex exactly when the
stabilizer `G_x` is conjugate to `K`: `χ` carries the orbit-type stratum of `p` onto the part of
its image in `V^K × {apex}`. For `χ (G · x) = (u, (t, [w]))` with `t > 0`, the stabilizer `G_x` is
conjugate to the stabilizer `K_w` of the point `w` of the link: the orbit type depends neither on
`u` nor on `t`. Since `Z_W` is closed
(`TauCeti.SymplecticForm.isClosed_normalZeroLevel`), the orbit space `L / K` is compact
(`SubMulAction.IsConeGauge.compactSpace_orbitRelQuotient_link`). -/
theorem exists_openPartialHomeomorph_orbitRelQuotient_prod_openCone
    {ρ : V → ℝ} (hρ : (SymplecticForm.normalZeroLevel 𝓘(ℝ, F) fun k ↦
      (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)).IsConeGauge ρ)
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
        ((Representation.ofDistribMulAction ℝ K V).invariants ×
          OpenCone (orbitRel.Quotient K hρ.link)),
      (∀ hp : p ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ),
        Quotient.mk _ ⟨p, hp⟩ ∈ χ.source ∧ χ (Quotient.mk _ ⟨p, hp⟩) = (0, OpenCone.apex _)) ∧
      ∀ (x : M) (hx : x ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ)),
        Quotient.mk _ ⟨x, hx⟩ ∈ χ.source →
          ((χ (Quotient.mk _ ⟨x, hx⟩)).2 = OpenCone.apex _ ↔
            ∃ g : G, stabilizer G x = K.map (MulAut.conj g).toMonoidHom) ∧
          ∀ (w : hρ.link) (t : NNReal), 0 < t →
            (χ (Quotient.mk _ ⟨x, hx⟩)).2 = OpenCone.mk (Quotient.mk _ w) t →
              ∃ g : G, stabilizer G x =
                ((stabilizer K (w : V)).map K.subtype).map (MulAut.conj g).toMonoidHom := by
  have hω (k : K) : ∀ u w : V, ωV (k • u) (k • w) = ωV u w :=
    (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
  -- The stabilizer `K` of a point of a proper action is compact, hence closed.
  have hKc : IsCompact (K : Set G) := hK ▸ ProperSMul.isCompact_stabilizer p
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsClosed (K : Set G) := hKc.isClosed
  -- `ν` is fixed by `Ad*`, so it vanishes on brackets.
  have hjν (m : 𝔪) (ζ : GroupLieAlgebra I G) : ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0 :=
    apply_lie_eq_zero_of_lieAnnihilator_eq_top
      (Module.Dual.lieAnnihilator_eq_top_of_mem_invariants hν) (j m) ζ
  -- The coadjoint orbit of `ν` is the point `ν`, and its orbit map is trivially an embedding.
  have : Subsingleton (G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer (ν : E →ₗ[ℝ] ℝ)) :=
    Representation.subsingleton_quotient_stabilizer_of_forall hν
  obtain ⟨χ, hχp, hχ⟩ := exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction
    (hf := (contDiff_localModelMap ωV ν P R).contMDiff) (hfK := hfK) (hσK := hσK) (hμ := hμ)
    hσc hσ hμM hnd hνp ((hμM.mem_orbitPreimageSubMulAction_iff_of_forall_eq hν).2 hνp) hK hj hP𝔮
    hC hjν e he he𝔪 he𝔮 heK (Module.finBasis ℝ (GroupLieAlgebra I G)) (.of_subsingleton _)
  exact exists_openPartialHomeomorph_prod_openCone_of_openPartialHomeomorph (I := I) hω hKc hρ χ
    (fun _ ↦ hχp) hχ

include hfK hσK hμ in
/-- **Conical charts of a singular reduced space at a locally closed coadjoint orbit**
(Sjamaar–Lerman, Bates–Lerman). Under the hypotheses of the Marle–Guillemin–Sternberg normal form
at `p` (`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`),
with `G` σ-compact, let the coadjoint orbit `O` of the moment value `ν = μ(p)` be locally closed in
`𝔤*`; the value `ν` need not be fixed by the coadjoint action. Let `ρ` be a cone gauge on the zero
level `Z_W` of the normal representation of `K = G_p` on the symplectic slice `V`, with link
`L = {w ∈ Z_W | ρ w = 1}`. Then there is a
homeomorphism `χ` from an open neighbourhood of `G · p` in the reduced space `μ⁻¹(O) / G` onto an
open subset of `V^K × C(L / K)`, with `χ (G · p) = (0, apex)`. For `G · x` in its source,
`χ (G · x)` lies over the apex exactly when the stabilizer `G_x` is conjugate to `K`, and for
`χ (G · x) = (u, (t, [w]))` with `t > 0` it is conjugate to the stabilizer `K_w` of the point `w` of
the link. -/
theorem exists_openPartialHomeomorph_orbitRelQuotient_prod_openCone_of_isLocallyClosed
    [SigmaCompactSpace G] [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]
    {ρ : V → ℝ} (hρ : (SymplecticForm.normalZeroLevel 𝓘(ℝ, F) fun k ↦
      (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)).IsConeGauge ρ)
    {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμM : σ.IsEquivariantMomentMap μ) (hnd : (σ.bilinFormAt p).Nondegenerate)
    (hνp : μ p = (ν : E →ₗ[ℝ] ℝ))
    (hK : (K : Set G) = stabilizer G p)
    (hj : ∀ m, P (j m) = m) (hP𝔮 : ∀ q ∈ 𝔮, P q = 0)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range (j.coprod 𝔮.subtype)))
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0)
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
        ((Representation.ofDistribMulAction ℝ K V).invariants ×
          OpenCone (orbitRel.Quotient K hρ.link)),
      (∀ hp : p ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ),
        Quotient.mk _ ⟨p, hp⟩ ∈ χ.source ∧ χ (Quotient.mk _ ⟨p, hp⟩) = (0, OpenCone.apex _)) ∧
      ∀ (x : M) (hx : x ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ)),
        Quotient.mk _ ⟨x, hx⟩ ∈ χ.source →
          ((χ (Quotient.mk _ ⟨x, hx⟩)).2 = OpenCone.apex _ ↔
            ∃ g : G, stabilizer G x = K.map (MulAut.conj g).toMonoidHom) ∧
          ∀ (w : hρ.link) (t : NNReal), 0 < t →
            (χ (Quotient.mk _ ⟨x, hx⟩)).2 = OpenCone.mk (Quotient.mk _ w) t →
              ∃ g : G, stabilizer G x =
                ((stabilizer K (w : V)).map K.subtype).map (MulAut.conj g).toMonoidHom := by
  have hω (k : K) : ∀ u w : V, ωV (k • u) (k • w) = ωV u w :=
    (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
  -- The stabilizer `K` of a point of a proper action is compact, hence closed.
  have hKc : IsCompact (K : Set G) := hK ▸ ProperSMul.isCompact_stabilizer p
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsClosed (K : Set G) := hKc.isClosed
  -- A locally closed orbit of a σ-compact group is embedded, also in the coordinates of a basis.
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  obtain ⟨χ, hχp, hχ⟩ := exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction
    (hf := (contDiff_localModelMap ωV ν P R).contMDiff) (hfK := hfK) (hσK := hσK) (hμ := hμ)
    hσc hσ hμM hnd hνp (hμM.mem_orbitPreimageSubMulAction_of_mem_levelSubMulAction
      (hμM.mem_levelSubMulAction.2 hνp)) hK hj hP𝔮 hC hjν e he he𝔪 he𝔮 heK b
    ((Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_apply_basis_iff b _).2
      ((Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_iff _).2 hO))
  exact exists_openPartialHomeomorph_prod_openCone_of_openPartialHomeomorph (I := I) hω hKc hρ χ
    (fun _ ↦ hχp) hχ

end Manifold

end CotangentBundle

end TauCeti
