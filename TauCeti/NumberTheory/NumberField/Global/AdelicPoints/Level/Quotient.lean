/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.GroupTheory.GroupAction.Quotient.Hom
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
public import TauCeti.Topology.Algebra.Group.DoubleCoset
import TauCeti.GroupTheory.Index.Pi
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Level quotients

Let `R` be a Dedekind domain with fraction field `K` and let `G = Spec H` be an affine group over
`K`. A level is a subgroup `U` of the finite adelic points `G(𝔸_{K,f})`, typically compact and
open, and an archimedean level is a subgroup `K_∞` of the infinite points `G(K_∞)`, for instance a
maximal compact subgroup times the connected real points of the split centre, or the trivial group.
The **level quotient** is the double quotient

`X_U = G(K)\G(𝔸_K)/K_∞U = TauCeti.AdelicPoints.LevelQuotient U K_∞`

of the adelic points by the rational points `G(K)`, acting on the left through the diagonal, and
the subgroup `K_∞ × U` (`TauCeti.AdelicPoints.levelSubgroup U K_∞`), acting on the right, with the
quotient topology. For `G` connected reductive over a number field and `K_∞` a maximal compact
subgroup times the split centre, these are the arithmetic locally symmetric spaces, whose
cohomology carries Hecke operators.

The level quotients form a system with two kinds of maps:

* the **level maps** `X_{U'} → X_U`, `[x] ↦ [x]`, for `U' ≤ U` (and `K_∞' ≤ K_∞`)
  (`TauCeti.AdelicPoints.LevelQuotient.levelMap`), which are open surjections;
* the **Hecke translations** `X_{g U g⁻¹} ≃ X_U`, `[x] ↦ [x g]`, for `g ∈ G(𝔸_{K,f})`
  (`TauCeti.AdelicPoints.LevelQuotient.translate`), which are homeomorphisms compatible with the
  level maps and with each other.

Forgetting the infinite component gives an open surjection from `X_U` onto the finite double coset
space `G(K)\G(𝔸_{K,f})/U`, the class set of the level (`TauCeti.AdelicPoints.ClassSet U`)
(`TauCeti.AdelicPoints.LevelQuotient.toClassSet`). It is a homeomorphism when `K_∞` is all of
`G(K_∞)` (`TauCeti.AdelicPoints.LevelQuotient.classSetHomeomorph`). For a smaller `K_∞` the level
quotient keeps the archimedean topology: for `SL₂` over `ℚ` at `U = SL₂(ℤ̂)` and `K_∞ = 1` the
class set is a point, while `X_U` is `SL₂(ℤ)\SL₂(ℝ)`.

## Main declarations

* `TauCeti.AdelicPoints.levelSubgroup U K_∞`: the subgroup `K_∞ × U` of `G(𝔸_K)`. It is closed or
  compact when `K_∞` and `U` are (`TauCeti.AdelicPoints.isClosed_levelSubgroup`,
  `TauCeti.AdelicPoints.isCompact_levelSubgroup`), and
  `[K_∞ × U : K_∞' × U'] = [K_∞ : K_∞'] [U : U']`
  (`TauCeti.AdelicPoints.relIndex_levelSubgroup`). It is compact modulo `K_∞' × U'`, or contains it
  as an open subgroup, when this holds in both factors
  (`TauCeti.AdelicPoints.compactSpace_quotient_subgroupOf_levelSubgroup`,
  `TauCeti.AdelicPoints.isOpen_subgroupOf_levelSubgroup`).
* `TauCeti.AdelicPoints.LevelQuotient U K_∞`: the double quotient `G(K)\G(𝔸_K)/K_∞U`.
* `TauCeti.AdelicPoints.LevelQuotient.mk`: the projection `G(𝔸_K) → X_U`, an open quotient map,
  with `TauCeti.AdelicPoints.LevelQuotient.mk_diagonal_mul`: `[γ x] = [x]` for `γ ∈ G(K)`, and
  `TauCeti.AdelicPoints.LevelQuotient.mk_eq_mk_iff_projection`, the description of the fibres in
  components.
* `TauCeti.AdelicPoints.instMulActionRational`: the action of `G(K)` on `G(𝔸_K)` by left
  multiplication through the diagonal. It descends to every coset space of `G(𝔸_K)`.
* `TauCeti.AdelicPoints.LevelQuotient.orbitRelQuotientHomeomorph`: `X_U` is the orbit space of
  `G(K)` on `G(𝔸_K)/K_∞U`.
* `TauCeti.AdelicPoints.LevelQuotient.levelMap`: the level map `X_{U'} → X_U`. On orbit spaces it is
  induced by the projection `G(𝔸_K)/K_∞'U' → G(𝔸_K)/K_∞U`
  (`TauCeti.AdelicPoints.LevelQuotient.levelMap_eq_comp_orbitRelQuotientMap`).
* `TauCeti.AdelicPoints.LevelQuotient.translate`: the Hecke translation `X_{g U g⁻¹} ≃ₜ X_U`.
* `TauCeti.AdelicPoints.LevelQuotient.toClassSet`,
  `TauCeti.AdelicPoints.LevelQuotient.classSetHomeomorph`: the map to the class set
  `G(K)\G(𝔸_{K,f})/U`, and the homeomorphism when `K_∞ = G(K_∞)`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5, p. 57
  (footnote 40) and Lemma 5.13, p. 57.
* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §2, pp. 11–13.
-/

public section

open IsDedekindDomain MulAction

namespace TauCeti.AdelicPoints

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]

/-! ### The subgroup `K_∞ × U` -/

/-- The subgroup `K_∞ × U` of the adelic points `G(𝔸_K)` attached to a level
`U ≤ G(𝔸_{K,f})` and an archimedean level `K_∞ ≤ G(K_∞)`: the adelic points whose infinite
component lies in `K_∞` and whose finite component lies in `U`. -/
noncomputable def levelSubgroup (U : Subgroup (FiniteAdelicPoints R K H))
    (Kinf : Subgroup (InfinitePoints K H)) : Subgroup (AdelicPoints R K H) :=
  Kinf.comap (infiniteProjection R K H) ⊓ U.comap (finiteProjection R K H)

variable {U U' U'' : Subgroup (FiniteAdelicPoints R K H)}
  {Kinf Kinf' Kinf'' : Subgroup (InfinitePoints K H)}

/-- An adelic point lies in `K_∞ × U` exactly when its infinite component lies in `K_∞` and its
finite component lies in `U`. -/
@[simp]
theorem mem_levelSubgroup_iff {x : AdelicPoints R K H} :
    x ∈ levelSubgroup U Kinf ↔
      infiniteProjection R K H x ∈ Kinf ∧ finiteProjection R K H x ∈ U :=
  Iff.rfl

/-- The subgroup `K_∞ × U` is monotone in both levels. -/
@[gcongr]
theorem levelSubgroup_mono (hU : U' ≤ U) (hK : Kinf' ≤ Kinf) :
    levelSubgroup U' Kinf' ≤ levelSubgroup U Kinf :=
  fun _ hx ↦ mem_levelSubgroup_iff.2
    ⟨hK (mem_levelSubgroup_iff.1 hx).1, hU (mem_levelSubgroup_iff.1 hx).2⟩

/-- The splitting `G(𝔸_K) ≃ G(K_∞) × G(𝔸_{K,f})` identifies `K_∞ × U` with the product of `K_∞` and
`U`. -/
theorem coe_levelSubgroup (U : Subgroup (FiniteAdelicPoints R K H))
    (Kinf : Subgroup (InfinitePoints K H)) :
    (levelSubgroup U Kinf : Set (AdelicPoints R K H)) =
      prodContinuousMulEquiv R K H ⁻¹' ((Kinf : Set _) ×ˢ (U : Set _)) := by
  ext x
  simp

variable (R Kinf) in
/-- At the trivial finite level, `K_∞ × 1` is the image of `K_∞` under `G(K_∞) → G(𝔸_K)`. -/
theorem levelSubgroup_bot_eq_map :
    levelSubgroup ⊥ Kinf = Kinf.map (infiniteEmbed R K H) := by
  ext x
  rw [mem_levelSubgroup_iff, Subgroup.mem_bot, Subgroup.mem_map]
  constructor
  · rintro ⟨hx, hx'⟩
    exact ⟨_, hx, ext_projection (by simp) (by simp [hx'])⟩
  · rintro ⟨y, hy, rfl⟩
    simpa using hy

/-- The closure of `K_∞ × U` is the product of the closures of `K_∞` and `U`. -/
theorem topologicalClosure_levelSubgroup :
    (levelSubgroup U Kinf).topologicalClosure =
      levelSubgroup U.topologicalClosure Kinf.topologicalClosure := by
  refine SetLike.coe_injective ?_
  rw [Subgroup.topologicalClosure_coe, coe_levelSubgroup, coe_levelSubgroup,
    Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe, ← closure_prod_eq]
  exact ((prodContinuousMulEquiv R K H).toHomeomorph.preimage_closure _).symm

/-- `K_∞ × U` is closed when `K_∞` and `U` are. -/
theorem isClosed_levelSubgroup (hU : IsClosed (U : Set (FiniteAdelicPoints R K H)))
    (hK : IsClosed (Kinf : Set (InfinitePoints K H))) :
    IsClosed (levelSubgroup U Kinf : Set (AdelicPoints R K H)) :=
  coe_levelSubgroup U Kinf ▸ (hK.prod hU).preimage (prodContinuousMulEquiv R K H).continuous

/-- `K_∞ × U` is compact when `K_∞` and `U` are. -/
theorem isCompact_levelSubgroup (hU : IsCompact (U : Set (FiniteAdelicPoints R K H)))
    (hK : IsCompact (Kinf : Set (InfinitePoints K H))) :
    IsCompact (levelSubgroup U Kinf : Set (AdelicPoints R K H)) :=
  coe_levelSubgroup U Kinf ▸
    (prodContinuousMulEquiv R K H).toHomeomorph.isCompact_preimage.2 (hK.prod hU)

/-- The splitting `G(𝔸_K) ≃ G(K_∞) × G(𝔸_{K,f})` identifies `K_∞ × U` with the product of `K_∞` and
`U`, as subgroups. -/
private theorem levelSubgroup_eq_comap_prod (U : Subgroup (FiniteAdelicPoints R K H))
    (Kinf : Subgroup (InfinitePoints K H)) : levelSubgroup U Kinf =
      (Kinf.prod U).comap (prodContinuousMulEquiv R K H : AdelicPoints R K H →* _) := by
  ext
  simp [Subgroup.mem_prod]

/-- The index of `K_∞' × U'` in `K_∞ × U` is the product of the indices of `K_∞'` in `K_∞` and of
`U'` in `U`, with infinite index read as `0`. -/
theorem relIndex_levelSubgroup (U U' : Subgroup (FiniteAdelicPoints R K H))
    (Kinf Kinf' : Subgroup (InfinitePoints K H)) :
    (levelSubgroup U' Kinf').relIndex (levelSubgroup U Kinf) =
      Kinf'.relIndex Kinf * U'.relIndex U := by
  rw [levelSubgroup_eq_comap_prod, levelSubgroup_eq_comap_prod, Subgroup.relIndex_comap,
    Subgroup.map_comap_eq_self_of_surjective (prodContinuousMulEquiv R K H).surjective,
    Subgroup.relIndex_prod]

/-- `K_∞' × U'` is open in `K_∞ × U` when `K_∞'` is open in `K_∞` and `U'` is open in `U`. None of
the groups need be open in the points of `G`. -/
theorem isOpen_subgroupOf_levelSubgroup (hU : IsOpen (U'.subgroupOf U : Set U))
    (hK : IsOpen (Kinf'.subgroupOf Kinf : Set Kinf)) :
    IsOpen ((levelSubgroup U' Kinf').subgroupOf (levelSubgroup U Kinf) :
      Set (levelSubgroup U Kinf (R := R))) := by
  -- It is the intersection of the preimages of the two open subgroups under the projections.
  have hi : Continuous fun x : levelSubgroup U Kinf ↦
      (⟨infiniteProjection R K H x, (mem_levelSubgroup_iff.1 x.property).1⟩ : Kinf) :=
    (continuous_infiniteProjection.comp continuous_subtypeVal).subtype_mk _
  have hf : Continuous fun x : levelSubgroup U Kinf ↦
      (⟨finiteProjection R K H x, (mem_levelSubgroup_iff.1 x.property).2⟩ : U) :=
    (continuous_finiteProjection.comp continuous_subtypeVal).subtype_mk _
  convert (hK.preimage hi).inter (hU.preimage hf) using 1
  ext x
  simp [Subgroup.mem_subgroupOf, mem_levelSubgroup_iff]

/-- `K_∞ × U` is compact modulo `K_∞' × U'` when `K_∞` is compact modulo `K_∞'` and `U` is compact
modulo `U'`. -/
theorem compactSpace_quotient_subgroupOf_levelSubgroup
    [CompactSpace (U ⧸ U'.subgroupOf U)] [CompactSpace (Kinf ⧸ Kinf'.subgroupOf Kinf)] :
    CompactSpace (levelSubgroup U Kinf ⧸
      (levelSubgroup U' Kinf').subgroupOf (levelSubgroup U Kinf)) := by
  have := Subgroup.compactSpace_quotient_prod (Kinf'.subgroupOf Kinf) (U'.subgroupOf U)
  let e : Kinf × U ≃ₜ* levelSubgroup U Kinf := (Subgroup.prodContinuousMulEquiv Kinf U).symm.trans
    ((prodContinuousMulEquiv R K H).symm.ofSubgroups _ _ <| by
      rw [levelSubgroup_eq_comap_prod]
      exact Subgroup.map_equiv_eq_comap_symm (prodContinuousMulEquiv R K H).symm.toMulEquiv _)
  have he (x : Kinf × U) : prodContinuousMulEquiv R K H (e x) = (↑x.1, ↑x.2) := by
    simp [e]
  have := Subgroup.compactSpace_quotient_map ((Kinf'.subgroupOf Kinf).prod (U'.subgroupOf U))
    (f := (e : Kinf × U →* levelSubgroup U Kinf)) e.continuous e.surjective
  refine Subgroup.compactSpace_quotient_of_le (Subgroup.map_le_iff_le_comap.2 fun x hx ↦ ?_)
    (H := ((Kinf'.subgroupOf Kinf).prod (U'.subgroupOf U)).map
      (e : Kinf × U →* levelSubgroup U Kinf))
  rw [levelSubgroup_eq_comap_prod U']
  simpa [Subgroup.mem_subgroupOf, he, Subgroup.mem_prod] using hx

/-! ### The rational action on the adelic points -/

/-- The rational points `G(K)` act on the adelic points `G(𝔸_K)` by left multiplication through the
rational diagonal. -/
noncomputable instance instMulActionRational :
    MulAction (WithConv (H →ₐ[K] K)) (AdelicPoints R K H) :=
  MulAction.compHom _ (diagonal R K H)

/-- A rational point acts on the adelic points by multiplication with its diagonal image. -/
@[simp]
theorem rational_smul_eq_diagonal_mul (γ : WithConv (H →ₐ[K] K)) (x : AdelicPoints R K H) :
    γ • x = diagonal R K H γ * x :=
  (rfl)

/-- The action of the rational points descends to the coset spaces of `G(𝔸_K)`. -/
instance (L : Subgroup (AdelicPoints R K H)) : QuotientAction (WithConv (H →ₐ[K] K)) L :=
  ⟨fun γ a a' h ↦ by simpa [mul_assoc] using h⟩

/-- On a coset space of `G(𝔸_K)` a rational point `γ` sends the coset `x L` to `γ x L`. -/
theorem rational_smul_quotientGroup_mk (L : Subgroup (AdelicPoints R K H))
    (γ : WithConv (H →ₐ[K] K)) (x : AdelicPoints R K H) :
    γ • (x : AdelicPoints R K H ⧸ L) =
      ((diagonal R K H γ * x : AdelicPoints R K H) : AdelicPoints R K H ⧸ L) := by
  rw [Quotient.smul_coe, rational_smul_eq_diagonal_mul]

instance : ContinuousConstSMul (WithConv (H →ₐ[K] K)) (AdelicPoints R K H) :=
  ⟨fun γ ↦ by simpa using continuous_const_mul (diagonal R K H γ)⟩

instance (L : Subgroup (AdelicPoints R K H)) :
    ContinuousConstSMul (WithConv (H →ₐ[K] K)) (AdelicPoints R K H ⧸ L) :=
  ⟨fun γ ↦ (continuous_const_smul (diagonal R K H γ)).congr <|
    QuotientGroup.mk_surjective.forall.2 fun x ↦ by
      rw [rational_smul_quotientGroup_mk, Quotient.smul_coe, smul_eq_mul]⟩

/-- A rational point `γ` fixes the coset `x L` exactly when `x⁻¹ γ x ∈ L`. -/
theorem mem_stabilizer_quotientGroup_mk_iff {L : Subgroup (AdelicPoints R K H)}
    {x : AdelicPoints R K H} {γ : WithConv (H →ₐ[K] K)} :
    γ ∈ stabilizer (WithConv (H →ₐ[K] K)) (x : AdelicPoints R K H ⧸ L) ↔
      x⁻¹ * diagonal R K H γ * x ∈ L := by
  rw [mem_stabilizer_iff, rational_smul_quotientGroup_mk, eq_comm, QuotientGroup.eq, mul_assoc]

/-! ### The level quotient -/

variable (U Kinf) in
/-- **The level quotient** `X_U = G(K)\G(𝔸_K)/K_∞U` of the adelic points of `G = Spec H` by the
rational points `G(K)` on the left, through the diagonal, and by `K_∞ × U` on the right, with the
quotient topology. -/
abbrev LevelQuotient : Type _ :=
  DoubleCoset.Quotient ((diagonal R K H).range : Set (AdelicPoints R K H)) (levelSubgroup U Kinf)

namespace LevelQuotient

variable (U Kinf) in
/-- The class `[x] ∈ X_U = G(K)\G(𝔸_K)/K_∞U` of an adelic point `x`. -/
noncomputable def mk (x : AdelicPoints R K H) : LevelQuotient U Kinf :=
  DoubleCoset.mk (diagonal R K H).range (levelSubgroup U Kinf) x

variable (U Kinf) in
/-- The class of `x` in the level quotient is its double coset. -/
theorem mk_def (x : AdelicPoints R K H) :
    mk U Kinf x = DoubleCoset.mk (diagonal R K H).range (levelSubgroup U Kinf) x :=
  (rfl)

variable (U Kinf) in
/-- Every point of the level quotient is the class of an adelic point. -/
theorem mk_surjective : Function.Surjective (mk U Kinf (R := R)) :=
  fun q ↦ q.inductionOn fun x ↦ ⟨x, rfl⟩

variable (U Kinf) in
/-- The projection `G(𝔸_K) → X_U` is an open quotient map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk U Kinf (R := R)) :=
  DoubleCoset.isOpenQuotientMap_mk _ _

variable (U Kinf) in
/-- The projection `G(𝔸_K) → X_U` is continuous. -/
@[fun_prop]
theorem continuous_mk : Continuous (mk U Kinf (R := R)) :=
  (isOpenQuotientMap_mk U Kinf).continuous

/-- Two adelic points have the same class in `X_U` exactly when they differ by a rational point
on the left and an element of `K_∞ × U` on the right. -/
theorem mk_eq_mk_iff {x y : AdelicPoints R K H} :
    mk U Kinf x = mk U Kinf y ↔
      ∃ γ : WithConv (H →ₐ[K] K), ∃ k ∈ levelSubgroup U Kinf, y = diagonal R K H γ * x * k := by
  rw [mk_def, mk_def, DoubleCoset.eq]
  constructor
  · rintro ⟨_, ⟨γ, rfl⟩, k, hk, rfl⟩
    exact ⟨γ, k, hk, rfl⟩
  · rintro ⟨γ, k, hk, rfl⟩
    exact ⟨_, ⟨γ, rfl⟩, k, hk, rfl⟩

/-- **The fibres of `G(𝔸_K) → X_U` in components**: two adelic points have the same class exactly
when some rational point `γ`, some `k ∈ K_∞` and some `u ∈ U` satisfy `y_∞ = γ x_∞ k` and
`y_f = γ x_f u`. -/
theorem mk_eq_mk_iff_projection {x y : AdelicPoints R K H} :
    mk U Kinf x = mk U Kinf y ↔
      ∃ γ : WithConv (H →ₐ[K] K), ∃ k ∈ Kinf, ∃ u ∈ U,
        infiniteProjection R K H y = infiniteDiagonal K H γ * infiniteProjection R K H x * k ∧
          finiteProjection R K H y = finiteDiagonal R K H γ * finiteProjection R K H x * u := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨γ, k, hk, rfl⟩
    exact ⟨γ, _, (mem_levelSubgroup_iff.1 hk).1, _, (mem_levelSubgroup_iff.1 hk).2, by simp,
      by simp⟩
  · rintro ⟨γ, k, hk, u, hu, hinf, hf⟩
    refine ⟨γ, (diagonal R K H γ * x)⁻¹ * y, mem_levelSubgroup_iff.2 ⟨?_, ?_⟩, by group⟩
    · simpa [hinf, mul_assoc] using hk
    · simpa [hf, mul_assoc] using hu

/-- **Rational points act trivially**: the class of `γ x` is the class of `x` for every rational
point `γ ∈ G(K)`. -/
@[simp]
theorem mk_diagonal_mul (γ : WithConv (H →ₐ[K] K)) (x : AdelicPoints R K H) :
    mk U Kinf (diagonal R K H γ * x) = mk U Kinf x :=
  DoubleCoset.mk_mem_mul (H := (diagonal R K H).range) ⟨_, γ, rfl⟩ x

/-- Right multiplication by an element of `K_∞ × U` does not change the class. -/
theorem mk_mul_of_mem {x k : AdelicPoints R K H} (hk : k ∈ levelSubgroup U Kinf) :
    mk U Kinf (x * k) = mk U Kinf x :=
  DoubleCoset.mk_mul_mem (K := levelSubgroup U Kinf) ⟨k, hk⟩ x

/-- Right multiplication by an element `u ∈ U`, with trivial infinite component, does not change
the class. -/
theorem mk_mul_finiteEmbed_of_mem {x : AdelicPoints R K H} {u : FiniteAdelicPoints R K H}
    (hu : u ∈ U) : mk U Kinf (x * finiteEmbed R K H u) = mk U Kinf x :=
  mk_mul_of_mem (by simp [hu, Kinf.one_mem])

/-- Right multiplication by an element `k ∈ K_∞`, with trivial finite component, does not change
the class. -/
theorem mk_mul_infiniteEmbed_of_mem {x : AdelicPoints R K H} {k : InfinitePoints K H}
    (hk : k ∈ Kinf) : mk U Kinf (x * infiniteEmbed R K H k) = mk U Kinf x :=
  mk_mul_of_mem (by simp [hk, U.one_mem])

/-! ### The level quotient as an orbit space -/

variable (U Kinf) in
/-- **The level quotient as an orbit space**: `X_U = G(K)\G(𝔸_K)/K_∞U` is homeomorphic to the
orbit space of `G(K)` on `G(𝔸_K)/K_∞U`. -/
noncomputable def orbitRelQuotientHomeomorph :
    LevelQuotient U Kinf ≃ₜ
      orbitRel.Quotient (WithConv (H →ₐ[K] K)) (AdelicPoints R K H ⧸ levelSubgroup U Kinf) :=
  doubleCosetRangeHomeomorphOrbitRelQuotient (diagonal R K H) (rational_smul_quotientGroup_mk _)

/-- The class of `x` in the level quotient corresponds to the orbit of the coset `x K_∞U`. -/
@[simp]
theorem orbitRelQuotientHomeomorph_mk (x : AdelicPoints R K H) :
    orbitRelQuotientHomeomorph U Kinf (mk U Kinf x) =
      Quotient.mk _ (x : AdelicPoints R K H ⧸ levelSubgroup U Kinf) :=
  mk_def U Kinf x ▸
    doubleCosetRangeHomeomorphOrbitRelQuotient_mk _ (rational_smul_quotientGroup_mk _) x

/-- The orbit of the coset `x K_∞U` corresponds to the class of `x` in the level quotient. -/
@[simp]
theorem orbitRelQuotientHomeomorph_symm_mk (x : AdelicPoints R K H) :
    (orbitRelQuotientHomeomorph U Kinf).symm
        (Quotient.mk _ (x : AdelicPoints R K H ⧸ levelSubgroup U Kinf)) = mk U Kinf x := by
  rw [Homeomorph.symm_apply_eq, orbitRelQuotientHomeomorph_mk]

/-! ### Level maps -/

/-- **The level map** `X_{U'} → X_U`, `[x] ↦ [x]`, for levels `U' ≤ U` and archimedean levels
`K_∞' ≤ K_∞`. -/
noncomputable def levelMap (hU : U' ≤ U) (hK : Kinf' ≤ Kinf) :
    LevelQuotient U' Kinf' → LevelQuotient U Kinf :=
  DoubleCoset.quotientMapOfLERight _ (levelSubgroup_mono hU hK)

/-- The level map is the map of double cosets induced by `K_∞' × U' ≤ K_∞ × U`. -/
theorem levelMap_def (hU : U' ≤ U) (hK : Kinf' ≤ Kinf) :
    levelMap hU hK (R := R) =
      DoubleCoset.quotientMapOfLERight (diagonal R K H).range (levelSubgroup_mono hU hK) :=
  (rfl)

/-- The level map sends the class of `x` to the class of `x`. -/
@[simp]
theorem levelMap_mk (hU : U' ≤ U) (hK : Kinf' ≤ Kinf) (x : AdelicPoints R K H) :
    levelMap hU hK (mk U' Kinf' x) = mk U Kinf x :=
  DoubleCoset.quotientMapOfLERight_apply_mk _ _ x

/-- In terms of the orbit spaces of the rational points, the level map is induced by the projection
`G(𝔸_K)/K_∞'U' → G(𝔸_K)/K_∞U` of coset spaces. -/
theorem levelMap_eq_comp_orbitRelQuotientMap (hU : U' ≤ U) (hK : Kinf' ≤ Kinf) :
    levelMap hU hK (R := R) = (orbitRelQuotientHomeomorph U Kinf).symm ∘
      (Subgroup.quotientMapOfLEMulActionHom (WithConv (H →ₐ[K] K))
        (levelSubgroup_mono hU hK)).orbitRelQuotientMap ∘ orbitRelQuotientHomeomorph U' Kinf' := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective U' Kinf' q
  simp

/-- The level map of the identity inclusions is the identity. -/
@[simp]
theorem levelMap_refl (q : LevelQuotient U Kinf) : levelMap le_rfl le_rfl q = q := by
  obtain ⟨x, rfl⟩ := mk_surjective U Kinf q
  exact levelMap_mk _ _ x

/-- Level maps compose along inclusions of levels. -/
@[simp]
theorem levelMap_levelMap (hU : U'' ≤ U') (hK : Kinf'' ≤ Kinf') (hU' : U' ≤ U)
    (hK' : Kinf' ≤ Kinf) (q : LevelQuotient U'' Kinf'') :
    levelMap hU' hK' (levelMap hU hK q) = levelMap (hU.trans hU') (hK.trans hK') q := by
  obtain ⟨x, rfl⟩ := mk_surjective U'' Kinf'' q
  simp only [levelMap_mk]

/-- Level maps are open quotient maps. -/
theorem isOpenQuotientMap_levelMap (hU : U' ≤ U) (hK : Kinf' ≤ Kinf) :
    IsOpenQuotientMap (levelMap hU hK (R := R)) :=
  DoubleCoset.isOpenQuotientMap_quotientMapOfLERight _ _

/-- Level maps are continuous. -/
@[fun_prop]
theorem continuous_levelMap (hU : U' ≤ U) (hK : Kinf' ≤ Kinf) :
    Continuous (levelMap hU hK (R := R)) :=
  (isOpenQuotientMap_levelMap hU hK).continuous

/-- Level maps are surjective. -/
theorem levelMap_surjective (hU : U' ≤ U) (hK : Kinf' ≤ Kinf) :
    Function.Surjective (levelMap hU hK (R := R)) :=
  (isOpenQuotientMap_levelMap hU hK).surjective

/-! ### Hecke translations -/

/-- If `U' = g U g⁻¹`, given on elements, then `K_∞ × U' = g (K_∞ × U) g⁻¹`, for `g` viewed as an
adelic point with trivial infinite component. -/
private theorem mem_levelSubgroup_iff_of_forall_mem_iff {g : FiniteAdelicPoints R K H}
    (hg : ∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U) {k : AdelicPoints R K H} :
    k ∈ levelSubgroup U' Kinf ↔
      (finiteEmbed R K H g)⁻¹ * k * finiteEmbed R K H g ∈ levelSubgroup U Kinf := by
  simp [hg]

/-- **The Hecke translation** by a finite adelic point `g`: the homeomorphism `X_{U'} ≃ X_U`,
`[x] ↦ [x g]`, for `U' = g U g⁻¹` (given on elements, so that no particular form of the
conjugate level is fixed), of right multiplication by `g`, viewed as an adelic point with trivial
infinite component. -/
noncomputable def translate (g : FiniteAdelicPoints R K H) (hg : ∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U) :
    LevelQuotient U' Kinf ≃ₜ LevelQuotient U Kinf :=
  DoubleCoset.quotientMulRightHomeomorph _ (finiteEmbed R K H g) fun _ ↦
    mem_levelSubgroup_iff_of_forall_mem_iff hg

/-- The Hecke translation by `g` sends the class of `x` to the class of `x g`. -/
@[simp]
theorem translate_mk (g : FiniteAdelicPoints R K H) (hg : ∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U)
    (x : AdelicPoints R K H) :
    translate (Kinf := Kinf) g hg (mk U' Kinf x) = mk U Kinf (x * finiteEmbed R K H g) :=
  DoubleCoset.quotientMulRightHomeomorph_apply_mk _ _ _ x

/-- The inverse of the Hecke translation by `g` sends the class of `x` to the class of `x g⁻¹`. -/
@[simp]
theorem translate_symm_mk (g : FiniteAdelicPoints R K H) (hg : ∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U)
    (x : AdelicPoints R K H) :
    (translate (Kinf := Kinf) g hg).symm (mk U Kinf x) =
      mk U' Kinf (x * (finiteEmbed R K H g)⁻¹) :=
  DoubleCoset.quotientMulRightHomeomorph_symm_apply_mk _ _ _ x

/-- The Hecke translation by `1` is the identity. -/
@[simp]
theorem translate_one (h : ∀ u, u ∈ U ↔ 1⁻¹ * u * 1 ∈ U) :
    translate (Kinf := Kinf) 1 h = Homeomorph.refl (LevelQuotient U Kinf) := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective _ _ q
  simp

/-- **Hecke translations compose**: translating by `g` and then by `h` is translating by `g h`. -/
theorem translate_trans {g h : FiniteAdelicPoints R K H} (hg : ∀ u, u ∈ U'' ↔ g⁻¹ * u * g ∈ U')
    (hh : ∀ u, u ∈ U' ↔ h⁻¹ * u * h ∈ U) :
    (translate (Kinf := Kinf) g hg).trans (translate h hh) =
      translate (g * h) fun u ↦ (hg u).trans <| (hh _).trans <| by
        simp only [mul_inv_rev, mul_assoc] := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective _ _ q
  simp [mul_assoc]

/-- **Hecke translations commute with level maps.** -/
theorem translate_levelMap {g : FiniteAdelicPoints R K H}
    {V V' : Subgroup (FiniteAdelicPoints R K H)}
    (hV : V' ≤ V) (hU : U' ≤ U) (hK : Kinf' ≤ Kinf) (hg : ∀ u, u ∈ V ↔ g⁻¹ * u * g ∈ U)
    (hg' : ∀ u, u ∈ V' ↔ g⁻¹ * u * g ∈ U') (q : LevelQuotient V' Kinf') :
    translate g hg (levelMap hV hK q) = levelMap hU hK (translate g hg' q) := by
  obtain ⟨x, rfl⟩ := mk_surjective _ _ q
  simp only [levelMap_mk, translate_mk]

/-! ### The class set -/

variable (U Kinf) in
/-- The map from the level quotient `X_U = G(K)\G(𝔸_K)/K_∞U` onto the class set
`G(K)\G(𝔸_{K,f})/U`, forgetting the infinite component. -/
noncomputable def toClassSet :
    LevelQuotient U Kinf → ClassSet U :=
  DoubleCoset.quotientMap (finiteProjection R K H)
    (fun _ ⟨γ, hγ⟩ ↦ ⟨γ, by rw [← hγ, finiteProjection_diagonal]⟩) inf_le_right

/-- The map to the class set sends the class of `x` to the double coset of its finite
component. -/
@[simp]
theorem toClassSet_mk (x : AdelicPoints R K H) :
    toClassSet U Kinf (mk U Kinf x) =
      DoubleCoset.mk (finiteDiagonal R K H).range U (finiteProjection R K H x) :=
  DoubleCoset.quotientMap_apply_mk _ _ x

variable (U Kinf) in
/-- The map from the level quotient to the class set is an open quotient map. -/
theorem isOpenQuotientMap_toClassSet : IsOpenQuotientMap (toClassSet U Kinf (R := R)) :=
  DoubleCoset.isOpenQuotientMap_quotientMap (isOpenQuotientMap_finiteProjection) _ _

variable (U Kinf) in
/-- The map from the level quotient to the class set is continuous. -/
@[fun_prop]
theorem continuous_toClassSet : Continuous (toClassSet U Kinf (R := R)) :=
  (isOpenQuotientMap_toClassSet U Kinf).continuous

variable (U Kinf) in
/-- The map from the level quotient to the class set is surjective. -/
theorem toClassSet_surjective : Function.Surjective (toClassSet U Kinf (R := R)) :=
  (isOpenQuotientMap_toClassSet U Kinf).surjective

/-- The map to the class set is compatible with the level maps. -/
theorem toClassSet_levelMap (hU : U' ≤ U) (hK : Kinf' ≤ Kinf) (q : LevelQuotient U' Kinf') :
    toClassSet U Kinf (levelMap hU hK q) =
      DoubleCoset.quotientMapOfLERight _ hU (toClassSet U' Kinf' q) := by
  obtain ⟨x, rfl⟩ := mk_surjective _ _ q
  rw [levelMap_mk, toClassSet_mk, toClassSet_mk, DoubleCoset.quotientMapOfLERight_apply_mk]

variable (U) in
/-- When the archimedean level is all of `G(K_∞)`, the map to the class set is injective. -/
theorem toClassSet_top_injective : Function.Injective (toClassSet U ⊤ (R := R)) := by
  intro p q hpq
  obtain ⟨x, rfl⟩ := mk_surjective _ _ p
  obtain ⟨y, rfl⟩ := mk_surjective _ _ q
  rw [toClassSet_mk, toClassSet_mk] at hpq
  obtain ⟨_, ⟨γ, rfl⟩, u, hu, h⟩ := DoubleCoset.eq.1 hpq
  refine mk_eq_mk_iff.2 ⟨γ, (diagonal R K H γ * x)⁻¹ * y, mem_levelSubgroup_iff.2
    ⟨Subgroup.mem_top _, ?_⟩, by group⟩
  simpa [h, mul_assoc] using hu

variable (U) in
/-- **The level quotient for `K_∞ = G(K_∞)` is the class set**: forgetting the infinite component
is a homeomorphism `G(K)\G(𝔸_K)/G(K_∞)U ≃ G(K)\G(𝔸_{K,f})/U`. -/
noncomputable def classSetHomeomorph :
    LevelQuotient U ⊤ ≃ₜ ClassSet U :=
  (Equiv.ofBijective _ ⟨toClassSet_top_injective U,
    toClassSet_surjective U ⊤⟩).toHomeomorphOfContinuousOpen
    (continuous_toClassSet U ⊤) (isOpenQuotientMap_toClassSet U ⊤).isOpenMap

/-- The homeomorphism with the class set is the map forgetting the infinite component. -/
@[simp]
theorem classSetHomeomorph_apply (q : LevelQuotient U ⊤) :
    classSetHomeomorph U q = toClassSet U ⊤ q :=
  (rfl)

/-- The inverse of the homeomorphism with the class set sends the double coset of a finite adelic
point `x` to the class of `x`, viewed as an adelic point with trivial infinite component. -/
@[simp]
theorem classSetHomeomorph_symm_mk (x : FiniteAdelicPoints R K H) :
    (classSetHomeomorph U).symm (DoubleCoset.mk (finiteDiagonal R K H).range U x) =
      mk U ⊤ (finiteEmbed R K H x) := by
  rw [Homeomorph.symm_apply_eq, classSetHomeomorph_apply, toClassSet_mk,
    finiteProjection_finiteEmbed]

end LevelQuotient

end TauCeti.AdelicPoints
