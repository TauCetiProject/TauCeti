/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.OrbitPreimage
public import TauCeti.Geometry.Symplectic.Invariants
public import TauCeti.Topology.Algebra.GroupAction.FixedSummand

/-!
# The reduced space of a linear symplectic representation splits off its fixed vectors

Let a Lie group `K` act smoothly and linearly on a finite-dimensional real symplectic vector space
`(V, ω)` by linear symplectomorphisms, with quadratic moment map `μ(v)(ξ) = ½ ω(ξ_V v, v)`
(`TauCeti.SymplecticForm.linearActionMomentMap`). Its reduced space at `0` is the orbit space
`μ⁻¹(0) / K`, written as the orbit space of the preimage of the coadjoint orbit `{0}`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitPreimageSubMulAction`). This is the local model
of singular symplectic reduction: near the orbit of a point `p` with stabilizer `K`, the singular
reduced space of a proper Hamiltonian action is modelled on the reduced space of the symplectic
slice `V` at `p`.

Suppose that the fixed vectors `V^K` form a symplectic subspace, as they do for a compact group
(`TauCeti.SymplecticForm.isSymplectic_invariants_ofDistribMulAction`), and let `W = (V^K)^ω` be
their symplectic complement, on which `K` acts by the normal representation
(`TauCeti.SymplecticForm.normalSubrepresentation`). Then `V = V^K ⊕ W`, the momentum map does not
change under translation by fixed vectors, `μ(u + w) = μ(w)`, and `k • (u + w) = u + k • w`. Hence
the reduced space is the product

`μ⁻¹(0) / K ≃ₜ V^K × (μ⁻¹(0) ∩ W) / K`,  `[u + w] ↦ (u, [w])`

(`TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphProd`), where `μ⁻¹(0) ∩ W` is the zero
level of the momentum map restricted to `W` (`TauCeti.SymplecticForm.normalZeroLevel`). The
homeomorphism preserves orbit types, since `K_{u + w} = K_w`
(`MulAction.stabilizer_add_eq_right_of_mem_fixedPoints`). The orbit `[0]` of the second factor is
its only point of orbit type `K`, because `W` has no nonzero fixed vector
(`TauCeti.SymplecticForm.IsSymplectic.invariants_normalSubrepresentation`), so the most singular
stratum `V^K` of the reduced space is `V^K × {[0]}`.

The momentum map is homogeneous of degree two, so the real dilations preserve `μ⁻¹(0) ∩ W` and,
commuting with `K`, descend to its orbit space; as the dilation factor goes from `1` to `0` they
contract the orbit space onto `[0]`. So the reduced space of the normal representation is
contractible (`TauCeti.SymplecticForm.contractibleSpace_orbitRelQuotient_normalZeroLevel`). This
file proves only the contractibility; that the second factor is a cone with vertex `[0]` is the
statement of Sjamaar–Lerman, Section 2, which is not formalised here.

## Main definitions

* `TauCeti.SymplecticForm.normalZeroLevel`: the zero level of the quadratic momentum map inside
  the symplectic complement of the fixed vectors, as a `K`-invariant subset of `V`.
* `TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphProd`: the homeomorphism
  `μ⁻¹(0) / K ≃ₜ V^K × (μ⁻¹(0) ∩ W) / K`.

## Main results

* `TauCeti.SymplecticForm.isClosed_normalZeroLevel`: the zero level of the normal representation is
  closed.
* `TauCeti.SymplecticForm.mem_orbitPreimageSubMulAction_zero_of_mem_invariants`: the fixed vectors
  lie on the zero level `μ⁻¹(0)`.
* `TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphProd_mk_add`,
  `TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphProd_symm_mk`: the homeomorphism on orbits,
  `[u + w] ↔ (u, [w])`.
* `TauCeti.SymplecticForm.fst_linearActionZeroLevelHomeomorphProd_mk`,
  `TauCeti.SymplecticForm.snd_linearActionZeroLevelHomeomorphProd_mk`: the two components of the
  image of an arbitrary orbit `[v]`, the projections of `v` onto `V^K` and onto `W`.
* `TauCeti.SymplecticForm.contractibleSpace_orbitRelQuotient_normalZeroLevel`: the reduced space
  of the normal representation is contractible, by the radial dilations.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Theorem 15 and the proof of Corollary 14 (the reduced space of the
  symplectic slice is the product of the fixed vectors and the reduced space of their symplectic
  complement, a cone).
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 2 (the local model and its conical structure).
-/

public section

noncomputable section

open MulAction Set
open scoped Manifold

namespace TauCeti

namespace SymplecticForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I (⊤ : ℕ∞) K]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) (⊤ : ℕ∞) K V]
  {ω : SymplecticForm V} (hω : ∀ (k : K) (u w : V), ω (k • u) (k • w) = ω u w)

/-! ### The zero level of the normal representation -/

variable (I) in
include hω in
/-- The **zero level of the normal representation**: the vectors of the symplectic complement
`(V^K)^ω` of the fixed vectors at which the quadratic momentum map
`μ(v)(ξ) = ½ ω(ξ_V v, v)` vanishes, as a `K`-invariant subset of `V`. -/
def normalZeroLevel : SubMulAction K V where
  carrier := {v | linearActionMomentMap I K ω v = 0 ∧
    v ∈ ω.orthogonal (Representation.ofDistribMulAction ℝ K V).invariants}
  smul_mem' k v hv := by
    refine ⟨?_, apply_mem_orthogonal (ρ := Representation.ofDistribMulAction ℝ K V) hω
      (fun g u hu ↦ by rwa [(Representation.mem_invariants _ u).1 hu g]) k hv.2⟩
    rw [(ω.isEquivariantMomentMap_linearActionMomentMap hω).apply_smul, hv.1, map_zero]

/-- A vector lies in the zero level of the normal representation exactly when the momentum map
vanishes there and it is `ω`-orthogonal to every fixed vector. -/
@[simp]
theorem mem_normalZeroLevel {v : V} :
    v ∈ normalZeroLevel I hω ↔ linearActionMomentMap I K ω v = 0 ∧
      v ∈ ω.orthogonal (Representation.ofDistribMulAction ℝ K V).invariants :=
  Iff.rfl

/-- The origin lies in the zero level of the normal representation. -/
theorem zero_mem_normalZeroLevel : (0 : V) ∈ normalZeroLevel I hω :=
  ⟨linearActionMomentMap_zero ω, Submodule.zero_mem _⟩

/-- The zero level of the normal representation is invariant under the real dilations, since the
momentum map is homogeneous of degree two. -/
theorem smul_mem_normalZeroLevel (t : ℝ) {v : V} (hv : v ∈ normalZeroLevel I hω) :
    t • v ∈ normalZeroLevel I hω :=
  ⟨by rw [linearActionMomentMap_real_smul, hv.1, smul_zero], Submodule.smul_mem _ t hv.2⟩

variable (I) in
/-- The zero level of the normal representation is closed in `V`: it is the intersection of the
zero level of the quadratic moment map with the subspace `(V^K)^ω`. -/
theorem isClosed_normalZeroLevel : IsClosed (normalZeroLevel I hω : Set V) := by
  have h : (normalZeroLevel I hω : Set V) = {v | linearActionMomentMap I K ω v = 0} ∩
      (ω.orthogonal (Representation.ofDistribMulAction ℝ K V).invariants : Set V) := by
    ext v
    exact mem_normalZeroLevel hω
  rw [h]
  exact (isClosed_setOf_linearActionMomentMap_eq_zero I K ω).inter
    (Submodule.isClosed_of_finiteDimensional _)

variable (I) in
/-- A vector fixed by `K` lies on the zero level `μ⁻¹(0)` of the quadratic moment map. -/
theorem mem_orbitPreimageSubMulAction_zero_of_mem_invariants {u : V}
    (hu : u ∈ (Representation.ofDistribMulAction ℝ K V).invariants) :
    u ∈ (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0 :=
  (SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero _).2
    (linearActionMomentMap_eq_zero_of_mem_fixedPoints ω
      fun k ↦ (Representation.mem_invariants _ u).1 hu k)

/-! ### The splitting of the reduced space -/

variable (I K V) in
include I in
omit [FiniteDimensional ℝ E] [LieGroup I (⊤ : ℕ∞) K] [FiniteDimensional ℝ V]
  [SMulCommClass K ℝ V] in
/-- The smooth action is continuous; the instance cannot be found by search, since the model `I`
does not appear in `ContinuousSMul K V`. -/
private theorem continuousSMul_of_contMDiffSMul : ContinuousSMul K V :=
  ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (⊤ : ℕ∞)

/-- Translation by a fixed vector preserves the zero level, since it does not change the
momentum map. -/
private theorem add_mem_orbitPreimageSubMulAction_zero {u : V}
    (hu : u ∈ (Representation.ofDistribMulAction ℝ K V).invariants) {v : V}
    (hv : v ∈
      (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0) :
    u + v ∈
      (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0 := by
  have h := linearActionMomentMap_add_smul_of_mem_fixedPoints (I := I) ω hω
    (fun k ↦ (Representation.mem_invariants _ u).1 hu k) 1 v
  rw [one_smul, one_pow, one_smul] at h
  simpa only [SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero, h] using hv

variable (I) in
/-- **The reduced space of a linear symplectic representation splits off its fixed vectors.** If
the fixed vectors `V^K` form a symplectic subspace, for instance for a compact group
(`TauCeti.SymplecticForm.isSymplectic_invariants_ofDistribMulAction`), the reduced space
`μ⁻¹(0) / K` is homeomorphic to `V^K` times the reduced space `(μ⁻¹(0) ∩ W) / K` of the
symplectic complement `W = (V^K)^ω`, by `[u + w] ↦ (u, [w])`. -/
def linearActionZeroLevelHomeomorphProd
    (hfix : ω.IsSymplectic (Representation.ofDistribMulAction ℝ K V).invariants) :
    orbitRel.Quotient K
        ((ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction
          0) ≃ₜ
      (Representation.ofDistribMulAction ℝ K V).invariants ×
        orbitRel.Quotient K (normalZeroLevel I hω) :=
  haveI := continuousSMul_of_contMDiffSMul I K V
  MulAction.orbitRelQuotientHomeomorphProdOfIsCompl hfix.isCompl
    (fun u hu k ↦ (Representation.mem_invariants _ u).1 hu k)
    (fun _ hu _ hv ↦ add_mem_orbitPreimageSubMulAction_zero hω hu hv)
    (fun v ↦ by
      rw [mem_normalZeroLevel,
        SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero])

/-- The inverse homeomorphism sends `(u, [w])` to `[u + w]`. -/
@[simp]
theorem linearActionZeroLevelHomeomorphProd_symm_mk
    (hfix : ω.IsSymplectic (Representation.ofDistribMulAction ℝ K V).invariants)
    (u : (Representation.ofDistribMulAction ℝ K V).invariants) (w : normalZeroLevel I hω)
    (h : linearActionMomentMap I K ω ((u : V) + w) = 0) :
    (linearActionZeroLevelHomeomorphProd I hω hfix).symm (u, Quotient.mk _ w) =
      Quotient.mk _
        ⟨_, (SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero _).2 h⟩ := by
  have := continuousSMul_of_contMDiffSMul I K V
  exact MulAction.orbitRelQuotientHomeomorphProdOfIsCompl_symm_mk _ _ _ _ u w _

/-- The homeomorphism sends `[u + w]` to `(u, [w])`. -/
@[simp]
theorem linearActionZeroLevelHomeomorphProd_mk_add
    (hfix : ω.IsSymplectic (Representation.ofDistribMulAction ℝ K V).invariants)
    (u : (Representation.ofDistribMulAction ℝ K V).invariants) (w : normalZeroLevel I hω)
    (h : linearActionMomentMap I K ω ((u : V) + w) = 0) :
    linearActionZeroLevelHomeomorphProd I hω hfix
        (Quotient.mk _
          ⟨_, (SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero _).2 h⟩) =
      (u, Quotient.mk _ w) := by
  have := continuousSMul_of_contMDiffSMul I K V
  exact MulAction.orbitRelQuotientHomeomorphProdOfIsCompl_mk_add _ _ _ _ u w _

/-- The `V^K`-component of the image of the orbit of `v` is the projection of `v` onto the fixed
vectors along their symplectic complement. -/
@[simp]
theorem fst_linearActionZeroLevelHomeomorphProd_mk
    (hfix : ω.IsSymplectic (Representation.ofDistribMulAction ℝ K V).invariants)
    (v : (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0) :
    (linearActionZeroLevelHomeomorphProd I hω hfix (Quotient.mk _ v)).1 =
      (Representation.ofDistribMulAction ℝ K V).invariants.projectionOnto _ hfix.isCompl v := by
  have := continuousSMul_of_contMDiffSMul I K V
  exact MulAction.fst_orbitRelQuotientHomeomorphProdOfIsCompl_mk _ _ _ _ v

/-- The second component of the image of the orbit of `v` is the orbit of the projection of `v`
onto the symplectic complement `W = (V^K)^ω` along the fixed vectors. -/
theorem snd_linearActionZeroLevelHomeomorphProd_mk
    (hfix : ω.IsSymplectic (Representation.ofDistribMulAction ℝ K V).invariants)
    (v : (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0)
    (h : (ω.orthogonal (Representation.ofDistribMulAction ℝ K V).invariants).projection _
      hfix.isCompl.symm v ∈ normalZeroLevel I hω) :
    (linearActionZeroLevelHomeomorphProd I hω hfix (Quotient.mk _ v)).2 = Quotient.mk _ ⟨_, h⟩ := by
  have := continuousSMul_of_contMDiffSMul I K V
  exact MulAction.snd_orbitRelQuotientHomeomorphProdOfIsCompl_mk _ _ _ _ v h

/-! ### The reduced space of the normal representation is contractible -/

/-- The dilation `[w] ↦ [t • w]` of the reduced space of the normal representation, jointly in
the factor `t` and the orbit. -/
private def dilate (p : ℝ × orbitRel.Quotient K (normalZeroLevel I hω)) :
    orbitRel.Quotient K (normalZeroLevel I hω) :=
  Quotient.lift (s := orbitRel K (normalZeroLevel I hω))
    (fun w ↦ Quotient.mk _ ⟨_, smul_mem_normalZeroLevel hω p.1 w.property⟩)
    (fun _ w h ↦ by
      obtain ⟨k, rfl⟩ := h
      exact Quotient.sound ⟨k, Subtype.ext (smul_comm k p.1 (w : V))⟩) p.2

/-- `dilate` on an orbit `[w]` is the orbit `[t • w]`; it unfolds the `Quotient.lift`. -/
private theorem dilate_mk (t : ℝ) (w : normalZeroLevel I hω) :
    dilate hω (t, Quotient.mk _ w) =
      Quotient.mk _ ⟨t • (w : V), smul_mem_normalZeroLevel hω t w.property⟩ :=
  rfl

private theorem continuous_dilate : Continuous (dilate (I := I) hω) := by
  have := continuousSMul_of_contMDiffSMul I K V
  rw [(IsOpenQuotientMap.id.prodMap (MulAction.isOpenQuotientMap_quotientMk (Γ := K)
    (T := normalZeroLevel I hω))).isQuotientMap.continuous_iff]
  exact (continuous_quot_mk.comp
    ((continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _)).congr
    fun p ↦ (dilate_mk hω p.1 p.2).symm

/-- **The reduced space of the normal representation is contractible.** The real dilations
`[w] ↦ [t • w]`, `t ∈ [0, 1]`, contract the orbit space of the zero level `μ⁻¹(0) ∩ (V^K)^ω` onto
the orbit of `0`. -/
theorem contractibleSpace_orbitRelQuotient_normalZeroLevel :
    ContractibleSpace (orbitRel.Quotient K (normalZeroLevel I hω)) := by
  refine (contractible_iff_id_nullhomotopic _).2
    ⟨Quotient.mk _ ⟨0, zero_mem_normalZeroLevel hω⟩, ⟨?_⟩⟩
  exact
    { toFun p := dilate hω (1 - (p.1 : ℝ), p.2)
      continuous_toFun := (continuous_dilate hω).comp
        ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd)
      map_zero_left q := by
        induction q using Quotient.inductionOn with
        | h w =>
          rw [dilate_mk]
          exact congrArg (Quotient.mk _) (Subtype.ext (by simp))
      map_one_left q := by
        induction q using Quotient.inductionOn with
        | h w =>
          rw [dilate_mk]
          exact congrArg (Quotient.mk _) (Subtype.ext (by simp)) }

end SymplecticForm

end TauCeti
