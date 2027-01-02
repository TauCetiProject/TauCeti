/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import TauCeti.Dynamics.Flow.Diffeomorph
public import TauCeti.Geometry.Diffeomorphism.Action
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.Quotient.Descent
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Topology.MappingTorus.Basic
import TauCeti.LinearAlgebra.Basis.Fin
import TauCeti.Topology.MappingTorus.LocalProduct

/-!
# The smooth mapping torus of a diffeomorphism

For a `C^n` diffeomorphism `φ : M ≃ₘ^n⟮I, I⟯ M` of a manifold, the mapping torus
`Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` is the orbit space of the action of
`Multiplicative ℤ` on `ℝ × M` by `k • (t, x) = (t + k, φ ^ (-k) x)`. This action is free and
properly discontinuous, because it translates the real coordinate, and it acts by the `C^n` maps
built from the iterates of `φ`. So when `M` is a locally compact Hausdorff `C^n` manifold,
`MulAction.instIsManifoldQuotient` makes `Y_φ` a Hausdorff `C^n` manifold modelled on
`𝓘(ℝ).prod I` and the orbit projection is a `C^n` local diffeomorphism; `Y_φ` is second countable
when `M` is. No compactness of `M` is needed.

So that `ℝ × M` does not acquire a `φ`-dependent action of `Multiplicative ℤ`, the action lives on
the type synonym `TauCeti.SmoothMappingTorus.Cover φ` of `ℝ × M`, which carries the topology and
the manifold structure of `ℝ × M`; `TauCeti.SmoothMappingTorus.Cover.ofProd φ` identifies the two.

The class `TauCeti.SmoothMappingTorus.mk φ t x` of `(t, x)` satisfies `[t + 1, x] = [t, φ x]`, so
flowing the real coordinate for time one from the fibre at height `t` returns to that fibre by `φ`.
The projection `TauCeti.SmoothMappingTorus.proj φ : Y_φ → UnitAddCircle` sends `[t, x]` to the class
of `t`. It is `C^n`, and for each real `t` the map `x ↦ [t, x]` is an injective `C^n` map of `M`
onto the fibre over the class of `t`. Two choices of the lift `t` differ by an integer `k`, and the
corresponding inclusions differ by `φ ^ k`.

Translating the real coordinate, `[t, x] ↦ [t + s, x]`, is the suspension flow
`TauCeti.SmoothMappingTorus.flow φ`, a complete flow on `Y_φ` that is jointly `C^n` in time and
space when `M` is a locally compact Hausdorff `C^n` manifold. It covers the rotation of the
circle, and its time-one map returns the fibre at height `t` to itself by `φ`. So its closed orbits
are those through the periodic points of `φ`, and the orbit through a point of least period `d`
has least period `d`.

Tau Ceti's topological mapping torus `TauCeti.MappingTorus` of a homeomorphism `ψ` identifies
`(ψ x, t + 1)` with `(x, t)`. The smooth mapping torus of `φ` is homeomorphic to the topological
mapping torus of `φ⁻¹` (`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`), compatibly with the
projections to the circle, so the topological results for `TauCeti.MappingTorus` apply to `Y_φ`;
for instance, `Y_φ` is path-connected when `M` is
(`TauCeti.SmoothMappingTorus.instPathConnectedSpace`).

## Main definitions

* `TauCeti.SmoothMappingTorus.Cover φ`: the product `ℝ × M`, with the action of
  `Multiplicative ℤ` by `k • (t, x) = (t + k, φ ^ (-k) x)`.
* `TauCeti.SmoothMappingTorus φ`: the orbit space of this action, the smooth mapping torus.
* `TauCeti.SmoothMappingTorus.mk φ t x`: the class of `(t, x)`.
* `TauCeti.SmoothMappingTorus.proj φ`: the projection to the circle `UnitAddCircle`.
* `TauCeti.SmoothMappingTorus.flow φ`: the suspension flow `[t, x] ↦ [t + s, x]`.
* `TauCeti.SmoothMappingTorus.flowDiffeomorph φ s`: its time-`s` map, as a diffeomorphism.
* `TauCeti.SmoothMappingTorus.homeomorphMappingTorus φ`: the homeomorphism with the topological
  mapping torus of `φ⁻¹`.

## Main results

* `TauCeti.SmoothMappingTorus.Cover.instProperlyDiscontinuousSMul`,
  `TauCeti.SmoothMappingTorus.Cover.instIsCancelSMul`,
  `TauCeti.SmoothMappingTorus.Cover.instContMDiffConstSMul`: the action is properly
  discontinuous, free and by `C^n` maps, so `SmoothMappingTorus φ` is a `C^n` manifold.
* `TauCeti.SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk`: the quotient map `ℝ × M → Y_φ` is a
  `C^n` local diffeomorphism.
* `TauCeti.SmoothMappingTorus.mk_eq_mk_iff`, `TauCeti.SmoothMappingTorus.mk_add_intCast`: when two
  points of `ℝ × M` have the same class.
* `TauCeti.SmoothMappingTorus.uncurry_mk_image_Icc_prod_univ`,
  `TauCeti.SmoothMappingTorus.exists_mem_Icc_mk_eq`: every point is the class of a point
  of `[0, 1] × M`, so the mapping torus of a diffeomorphism of a compact manifold is compact.
* `TauCeti.SmoothMappingTorus.contMDiff_proj`, `TauCeti.SmoothMappingTorus.range_mk`: the
  projection is `C^n`, and its fibres are the images of the fibre inclusions. It is continuous
  with no smoothness hypotheses (`TauCeti.SmoothMappingTorus.continuous_proj`).
* `TauCeti.SmoothMappingTorus.isClosedEmbedding_mk`: each fibre inclusion `x ↦ [t, x]` is a closed
  embedding onto the fibre over the class of `t`.
* `TauCeti.SmoothMappingTorus.tendsto_of_tendsto_mk`: convergence of `[t, γ σ]` to `[s, x]`, with
  `x` fixed by `φ`, is convergence of `γ σ` to `x`.
* `TauCeti.SmoothMappingTorus.homotopic_fiberInclusion_comp`: the inclusion of the fibre at
  height zero (`TauCeti.SmoothMappingTorus.fiberInclusion`) is homotopic to its composite with `φ`.
* `TauCeti.SmoothMappingTorus.flow_one_mk`: the time-one map of the suspension flow is `φ` on
  each fibre.
* `TauCeti.SmoothMappingTorus.isFixedPt_flow_mk_iff`: `[t, x]` is fixed by the time-`s` map
  exactly when `s` is an integer `k` and `x` is a fixed point of `φ ^ k`.
* `TauCeti.SmoothMappingTorus.isFixedPt_flow_mk_iff_mem_zmultiples`: the periods of the orbit
  through `[t, x]` are the integer multiples of the minimal period of `x` under `φ`.
* `TauCeti.SmoothMappingTorus.mk_eq_mk_iff_sub_mem_zmultiples`: `[t, x] = [s, x]` exactly when
  `t - s` is a multiple of the least period of `x`.
* `TauCeti.SmoothMappingTorus.contMDiff_uncurry_flow`: the suspension flow is jointly `C^n`.
* `TauCeti.SmoothMappingTorus.mfderiv_mk_apply`,
  `TauCeti.SmoothMappingTorus.mfderiv_proj_mfderiv_uncurry_mk`: the differential of a fibre
  inclusion, and of the projection, in the coordinates `(t, x)`.
* `TauCeti.SmoothMappingTorus.injective_mfderiv_mk`: the differential of a fibre inclusion is
  injective.
* `TauCeti.SmoothMappingTorus.exists_basis_mfderiv_mk`: a basis of `T_x M` extends by the time
  direction `∂_t` to a basis of the tangent space of the mapping torus at `[t, x]`.
* `TauCeti.SmoothMappingTorus.range_mfderiv_mk`: the tangent space of the fibre through `[t, x]`
  is the kernel of the differential of the projection.
* `TauCeti.SmoothMappingTorus.mfderiv_mk_add_intCast`: the seam identity
  `d(ι_(t + k)) = d(ι_t) ∘ dφ^k` for the differentials of the fibre inclusions `ι_t : x ↦ [t, x]`.
  At a fixed point `x` of `φ`, where `[t + 1, x] = [t, x]`
  (`TauCeti.SmoothMappingTorus.mk_add_one_eq_mk_iff`), it reads `d(ι_(t + 1))_x = d(ι_t)_x ∘ dφ_x`
  (`TauCeti.SmoothMappingTorus.mfderiv_mk_add_one_of_apply_eq`).
* `TauCeti.SmoothMappingTorus.mfderiv_mk_add_one_mfderiv_symm`: the seam identity
  `d(ι_(t + 1))_(φ⁻¹ x) ∘ dφ⁻¹_x = d(ι_t)_x`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 21 (quotients by discrete group actions).
* Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.2 (mapping
  tori).
-/

public noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

namespace SmoothMappingTorus

/-- The infinite cyclic cover `ℝ × M` of the mapping torus of `φ`: a type synonym of `ℝ × M`
carrying the action of `Multiplicative ℤ` by `k • (t, x) = (t + k, φ ^ (-k) x)`. -/
@[expose] def Cover (_φ : M ≃ₘ^n⟮I, I⟯ M) : Type _ := ℝ × M

namespace Cover

variable (φ : M ≃ₘ^n⟮I, I⟯ M)

instance : TopologicalSpace (Cover φ) := inferInstanceAs (TopologicalSpace (ℝ × M))

instance [T2Space M] : T2Space (Cover φ) := inferInstanceAs (T2Space (ℝ × M))

instance [LocallyCompactSpace M] : LocallyCompactSpace (Cover φ) :=
  inferInstanceAs (LocallyCompactSpace (ℝ × M))

instance [SecondCountableTopology M] : SecondCountableTopology (Cover φ) :=
  inferInstanceAs (SecondCountableTopology (ℝ × M))

instance : ChartedSpace (ModelProd ℝ H) (Cover φ) :=
  inferInstanceAs (ChartedSpace (ModelProd ℝ H) (ℝ × M))

instance {m : ℕ∞ω} [IsManifold I m M] : IsManifold (𝓘(ℝ).prod I) m (Cover φ) :=
  inferInstanceAs (IsManifold (𝓘(ℝ).prod I) m (ℝ × M))

/-- The identification of `ℝ × M` with the cover of the mapping torus of `φ`. -/
def ofProd : ℝ × M ≃ Cover φ := Equiv.refl _

/-- The identification `ofProd φ` is the identity of `ℝ × M`, of which `Cover φ` is a type
synonym. -/
theorem ofProd_apply (p : ℝ × M) : ofProd φ p = p := (rfl)

/- `Cover φ` carries the topology and the manifold structure of `ℝ × M`, and `ofProd φ` is the
identity of `ℝ × M`, so its regularity is that of the identity map. -/

/-- The identification of `ℝ × M` with the cover is continuous. -/
theorem continuous_ofProd : Continuous (ofProd φ) := continuous_id

/-- The identification of the cover with `ℝ × M` is continuous. -/
theorem continuous_ofProd_symm : Continuous (ofProd φ).symm := continuous_id

/-- The identification of `ℝ × M` with the cover is `C^m` for every `m`. -/
theorem contMDiff_ofProd (m : ℕ∞ω) :
    ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) m (ofProd φ) :=
  contMDiff_id

/-- The identification of the cover with `ℝ × M` is `C^m` for every `m`. -/
theorem contMDiff_ofProd_symm (m : ℕ∞ω) :
    ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) m (ofProd φ).symm :=
  contMDiff_id

/-- The identification of `ℝ × M` with the cover, as a `C^m` diffeomorphism for every `m`. -/
def ofProdDiffeomorph (m : ℕ∞ω) : (ℝ × M) ≃ₘ^m⟮𝓘(ℝ).prod I, 𝓘(ℝ).prod I⟯ Cover φ where
  toEquiv := ofProd φ
  contMDiff_toFun := contMDiff_ofProd φ m
  contMDiff_invFun := contMDiff_ofProd_symm φ m

/-- The diffeomorphism `ofProdDiffeomorph φ m` is the identification `ofProd φ`. -/
@[simp]
theorem coe_ofProdDiffeomorph (m : ℕ∞ω) : ⇑(ofProdDiffeomorph φ m) = ofProd φ := (rfl)

/-- The inverse of the diffeomorphism `ofProdDiffeomorph φ m` is the identification
`(ofProd φ).symm`. -/
@[simp]
theorem coe_ofProdDiffeomorph_symm (m : ℕ∞ω) :
    ⇑(ofProdDiffeomorph φ m).symm = (ofProd φ).symm := (rfl)

/-- The identification of `ℝ × M` with the cover is a local diffeomorphism. -/
theorem isLocalDiffeomorph_ofProd (m : ℕ∞ω) :
    IsLocalDiffeomorph (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) m (ofProd φ) :=
  (ofProdDiffeomorph φ m).isLocalDiffeomorph

/-- The identification of the cover with `ℝ × M` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_ofProd_symm (m : ℕ∞ω) :
    IsLocalDiffeomorph (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) m (ofProd φ).symm :=
  (ofProdDiffeomorph φ m).symm.isLocalDiffeomorph

/-! ### The action of `Multiplicative ℤ` -/

instance : SMul (Multiplicative ℤ) (Cover φ) where
  smul k z := ofProd φ (((ofProd φ).symm z).1 + k.toAdd, (φ ^ (-k.toAdd)) ((ofProd φ).symm z).2)

/-- The integer `k` acts on the cover by `(t, x) ↦ (t + k, φ ^ (-k) x)`. -/
theorem smul_def (k : Multiplicative ℤ) (z : Cover φ) :
    k • z = ofProd φ (((ofProd φ).symm z).1 + k.toAdd,
      (φ ^ (-k.toAdd)) ((ofProd φ).symm z).2) := (rfl)

/-- The integer `k` acts on the cover by `(t, x) ↦ (t + k, φ ^ (-k) x)`, read in `ℝ × M`. -/
@[simp]
theorem ofProd_symm_smul (k : Multiplicative ℤ) (z : Cover φ) :
    (ofProd φ).symm (k • z) = (((ofProd φ).symm z).1 + k.toAdd,
      (φ ^ (-k.toAdd)) ((ofProd φ).symm z).2) := (rfl)

/-- The integer `k` acts on the cover by `(t, x) ↦ (t + k, φ ^ (-k) x)`, read in `ℝ × M`. -/
@[simp]
theorem smul_ofProd (k : Multiplicative ℤ) (t : ℝ) (x : M) :
    k • ofProd φ (t, x) = ofProd φ (t + k.toAdd, (φ ^ (-k.toAdd)) x) := (rfl)

/-- `Multiplicative ℤ` acts on the cover by `k • (t, x) = (t + k, φ ^ (-k) x)`. -/
instance : MulAction (Multiplicative ℤ) (Cover φ) where
  one_smul z := by simp [smul_def]
  mul_smul j k z := by
    simp only [smul_def, toAdd_mul, Int.cast_add, neg_add, zpow_add, Diffeomorph.mul_apply,
      Equiv.symm_apply_apply]
    congr 2
    ring

/-- The action is by homeomorphisms. -/
instance : ContinuousConstSMul (Multiplicative ℤ) (Cover φ) where
  continuous_const_smul k := by
    simp_rw [smul_def]
    exact (continuous_ofProd φ).comp
      ((((continuous_ofProd_symm φ).fst).add continuous_const).prodMk
        ((φ ^ (-k.toAdd)).continuous.comp (continuous_ofProd_symm φ).snd))

/-- The action is by `C^n` maps. -/
instance instContMDiffConstSMul :
    ContMDiffConstSMul (𝓘(ℝ).prod I) n (Multiplicative ℤ) (Cover φ) where
  contMDiff_const_smul k := by
    simp_rw [smul_def]
    exact (contMDiff_ofProd φ n).comp
      (((contMDiff_fst.add contMDiff_const).prodMk
        ((φ ^ (-k.toAdd)).contMDiff.comp contMDiff_snd)).comp (contMDiff_ofProd_symm φ n))

/-- The action is free: a nontrivial element translates the real coordinate by a nonzero
integer. -/
instance instIsCancelSMul : IsCancelSMul (Multiplicative ℤ) (Cover φ) where
  left_cancel' k _ _ h := smul_left_cancel k h
  right_cancel' j k z h := by
    have h' : (j.toAdd : ℝ) = k.toAdd := by
      simpa using congrArg (fun w ↦ ((ofProd φ).symm w).1) h
    exact Multiplicative.toAdd.injective (by exact_mod_cast h')

/-- The action is properly discontinuous: only finitely many integers translate a compact set to
meet another compact set. -/
instance instProperlyDiscontinuousSMul :
    ProperlyDiscontinuousSMul (Multiplicative ℤ) (Cover φ) where
  finite_disjoint_inter_image {K L} hK hL := by
    -- If `k • z ∈ L` for some `z ∈ K`, then `k` is the difference of the real coordinates of a
    -- point of `L` and a point of `K`, which lies in a compact set.
    have hC : IsCompact
        ((fun w : Cover φ × Cover φ ↦ ((ofProd φ).symm w.1).1 - ((ofProd φ).symm w.2).1) ''
          L ×ˢ K) :=
      (hL.prod hK).image
        (((continuous_ofProd_symm φ).fst.comp continuous_fst).sub
          ((continuous_ofProd_symm φ).fst.comp continuous_snd))
    have hfin := tendsto_cofinite_cocompact_iff.mp Int.tendsto_coe_cofinite _ hC
    refine (hfin.preimage Multiplicative.toAdd.injective.injOn).subset fun k hk ↦ ?_
    obtain ⟨_, ⟨z, hz, rfl⟩, hkz⟩ := hk
    exact ⟨(k • z, z), ⟨hkz, hz⟩, by simp⟩

end Cover

end SmoothMappingTorus

/-- The smooth mapping torus `(ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` of a `C^n` diffeomorphism `φ`:
the orbit space of the action of `Multiplicative ℤ` on `ℝ × M` by
`k • (t, x) = (t + k, φ ^ (-k) x)`. It is a `C^n` manifold modelled on `𝓘(ℝ).prod I` when `M` is
a locally compact Hausdorff `C^n` manifold. -/
abbrev SmoothMappingTorus (φ : M ≃ₘ^n⟮I, I⟯ M) : Type _ :=
  MulAction.orbitRel.Quotient (Multiplicative ℤ) (SmoothMappingTorus.Cover φ)

namespace SmoothMappingTorus

open Cover

variable (φ : M ≃ₘ^n⟮I, I⟯ M)

/-- The mapping torus of a diffeomorphism of a second countable manifold is second countable. -/
instance [SecondCountableTopology M] : SecondCountableTopology (SmoothMappingTorus φ) :=
  ContinuousConstSMul.secondCountableTopology

/-- The class `[t, x]` of `(t, x) ∈ ℝ × M` in the mapping torus. For fixed `t`, `mk φ t` is the
inclusion of `M` as the fibre over the class of `t` in the circle. -/
def mk (t : ℝ) (x : M) : SmoothMappingTorus φ :=
  Quotient.mk _ (ofProd φ (t, x))

/-- The class `[t, x]` is the orbit of `(t, x)`, read in the cover. -/
theorem mk_def (t : ℝ) (x : M) : mk φ t x = Quotient.mk _ (ofProd φ (t, x)) := (rfl)

/-- Every point of the mapping torus is the class of a point of `ℝ × M`. -/
theorem uncurry_mk_surjective : Function.Surjective (Function.uncurry (mk φ)) := fun z ↦ by
  obtain ⟨w, rfl⟩ := Quotient.mk_surjective z
  obtain ⟨⟨t, x⟩, rfl⟩ := (ofProd φ).surjective w
  exact ⟨(t, x), rfl⟩

/-- The quotient map `ℝ × M → SmoothMappingTorus φ` is continuous. -/
theorem continuous_uncurry_mk : Continuous (Function.uncurry (mk φ)) :=
  continuous_quot_mk.comp (continuous_ofProd φ)

/-- The mapping torus of a diffeomorphism of a `σ`-compact manifold is `σ`-compact: it is the
continuous image of `ℝ × M`. -/
instance [SigmaCompactSpace M] : SigmaCompactSpace (SmoothMappingTorus φ) := by
  rw [← isSigmaCompact_univ_iff, ← (uncurry_mk_surjective φ).range_eq]
  exact isSigmaCompact_range (continuous_uncurry_mk φ)

/-- Two points of `ℝ × M` have the same class in the mapping torus exactly when they differ by
the action of an integer. -/
theorem mk_eq_mk_iff {t s : ℝ} {x y : M} :
    mk φ t x = mk φ s y ↔ ∃ k : ℤ, t = s + k ∧ x = (φ ^ (-k)) y := by
  rw [mk, mk, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h := congrArg (ofProd φ).symm hk
    simp only [smul_ofProd, Equiv.symm_apply_apply, Prod.mk.injEq] at h
    exact ⟨k.toAdd, h.1.symm, h.2.symm⟩
  · rintro ⟨k, rfl, rfl⟩
    exact ⟨Multiplicative.ofAdd k, by simp⟩

/-- Moving the real coordinate by an integer `k` changes the fibre coordinate by `φ ^ k`. -/
@[simp]
theorem mk_add_intCast (t : ℝ) (k : ℤ) (x : M) : mk φ (t + k) x = mk φ t ((φ ^ k) x) :=
  (mk_eq_mk_iff φ).2 ⟨k, rfl, by simp⟩

/-- Moving the real coordinate by a natural number `j` changes the fibre coordinate by the iterate
`φ^[j]`. -/
@[simp]
theorem mk_add_natCast (t : ℝ) (j : ℕ) (y : M) : mk φ (t + j) y = mk φ t ((⇑φ)^[j] y) := by
  have h := mk_add_intCast φ t j y
  rwa [Int.cast_natCast, zpow_natCast, Diffeomorph.coe_pow] at h

/-- Moving the real coordinate once around the circle changes the fibre coordinate by `φ`. -/
@[simp]
theorem mk_add_one (t : ℝ) (x : M) : mk φ (t + 1) x = mk φ t (φ x) := by
  simpa using mk_add_intCast φ t 1 x

/-- The inclusion `x ↦ [t, x]` of the fibre at height `t` is injective. -/
theorem mk_injective (t : ℝ) : Function.Injective (mk φ t) := fun x y h ↦ by
  obtain ⟨k, hk, rfl⟩ := (mk_eq_mk_iff φ).1 h
  obtain rfl : k = 0 := by exact_mod_cast (add_eq_left.mp hk.symm)
  simp

/-- Going once around the circle returns `[t, x]` to itself exactly when `x` is a fixed point of
`φ`. -/
theorem mk_add_one_eq_mk_iff (t : ℝ) (x : M) : mk φ (t + 1) x = mk φ t x ↔ φ x = x := by
  rw [mk_add_one, (mk_injective φ t).eq_iff]

/-- Every point of the mapping torus is the class of a point of `[0, 1] × M`: shift the real
coordinate by its integer part. -/
theorem uncurry_mk_image_Icc_prod_univ :
    Function.uncurry (mk φ) '' (Icc (0 : ℝ) 1 ×ˢ univ) = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ z
  refine ⟨(Int.fract t, (φ ^ ⌊t⌋) x), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, trivial⟩, ?_⟩
  simp only [Function.uncurry_apply_pair]
  rw [← mk_add_intCast, Int.fract_add_floor]

/-- Every point of the mapping torus is `[t, x]` for some `t ∈ [0, 1]`. -/
theorem exists_mem_Icc_mk_eq (y : SmoothMappingTorus φ) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ x, mk φ t x = y := by
  obtain ⟨⟨t, x⟩, ⟨ht, -⟩, h⟩ := (uncurry_mk_image_Icc_prod_univ φ).symm.subset (mem_univ y)
  exact ⟨t, ht, x, h⟩

/-- The mapping torus of a diffeomorphism of a compact manifold is compact. -/
instance instCompactSpace [CompactSpace M] : CompactSpace (SmoothMappingTorus φ) :=
  ⟨uncurry_mk_image_Icc_prod_univ φ ▸
    (isCompact_Icc.prod isCompact_univ).image (continuous_uncurry_mk φ)⟩

section Manifold

variable [T2Space M] [LocallyCompactSpace M] [IsManifold I n M]

/-- The quotient map `ℝ × M → SmoothMappingTorus φ` is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_uncurry_mk :
    IsLocalDiffeomorph (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) n (Function.uncurry (mk φ)) := by
  -- By definition, `mk φ` is the orbit projection after the identification `ofProd φ`.
  have h : Function.uncurry (mk φ) =
      Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) (Cover φ)) ∘ ofProd φ := (rfl)
  rw [h]
  intro p
  have hq : IsLocalDiffeomorph (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) n
      (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) (Cover φ))) :=
    isLocalDiffeomorph_quotientMk
  exact (isLocalDiffeomorph_ofProd φ n p).comp _ _ (hq _)

/-- The quotient map `ℝ × M → SmoothMappingTorus φ` is `C^n`. -/
theorem contMDiff_uncurry_mk :
    ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) n (Function.uncurry (mk φ)) :=
  (isLocalDiffeomorph_uncurry_mk φ).contMDiff

/-- The inclusion `x ↦ [t, x]` of the fibre at height `t` is `C^n`. -/
theorem contMDiff_mk (t : ℝ) : ContMDiff I (𝓘(ℝ).prod I) n (mk φ t) :=
  (contMDiff_uncurry_mk φ).comp (contMDiff_const.prodMk contMDiff_id)

end Manifold

/-! ### The projection to the circle -/

/-- The projection `[t, x] ↦ [t]` of the mapping torus to the circle `UnitAddCircle`. -/
def proj : SmoothMappingTorus φ → UnitAddCircle :=
  MulAction.orbitRelQuotientLift (fun z ↦ (((ofProd φ).symm z).1 : UnitAddCircle))
    fun k z ↦ by simp

/-- The projection sends `[t, x]` to the class of `t`. -/
@[simp]
theorem proj_mk (t : ℝ) (x : M) : proj φ (mk φ t x) = t :=
  MulAction.orbitRelQuotientLift_mk _

/-- In the coordinates `(t, x)`, the projection `[t, x] ↦ [t]` is the first projection followed by
the quotient map `ℝ → ℝ / ℤ`. -/
theorem proj_comp_uncurry_mk :
    proj φ ∘ Function.uncurry (mk φ) = ((↑) : ℝ → UnitAddCircle) ∘ Prod.fst :=
  funext fun p ↦ proj_mk φ p.1 p.2

/-- The projection of the mapping torus of a diffeomorphism of a nonempty manifold to the circle
is surjective. -/
theorem proj_surjective [Nonempty M] : Function.Surjective (proj φ) := by
  intro θ
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact ⟨mk φ t (Classical.arbitrary M), proj_mk φ _ _⟩

/-- The fibre of the projection over the class of `t` is the image of the inclusion
`x ↦ [t, x]`. -/
theorem range_mk (t : ℝ) : range (mk φ t) = proj φ ⁻¹' {(t : UnitAddCircle)} := by
  refine Subset.antisymm (range_subset_iff.2 fun x ↦ proj_mk φ t x) fun z hz ↦ ?_
  obtain ⟨⟨s, y⟩, rfl⟩ := uncurry_mk_surjective φ z
  have hs : ((s : ℝ) : UnitAddCircle) = t := by simpa using hz
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hs)
  have ht : t = s + k := by rw [zsmul_one] at hk; linarith
  refine ⟨(φ ^ (-k)) y, ?_⟩
  rw [Function.uncurry_apply_pair, ht, mk_add_intCast]
  simp

/-- The projection of the mapping torus to the circle is `C^n`. -/
theorem contMDiff_proj [T2Space M] [LocallyCompactSpace M] [IsManifold I n M] :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (proj φ) :=
  (contMDiff_orbitRelQuotientLift_iff le_rfl).2
    ((AddCircle.contMDiff_coe 1 n).comp (contMDiff_fst.comp (contMDiff_ofProd_symm φ n)))

/-! ### The suspension flow -/

/-- The time-`s` map `[t, x] ↦ [t + s, x]` of the suspension flow, before it is bundled as a
flow. -/
private def translate (s : ℝ) : SmoothMappingTorus φ → SmoothMappingTorus φ :=
  MulAction.orbitRelQuotientLift
    (fun z ↦ mk φ (((ofProd φ).symm z).1 + s) ((ofProd φ).symm z).2) fun k z ↦ by
      rw [ofProd_symm_smul, add_right_comm, mk_add_intCast]
      simp

/-- The time-`s` map sends `[t, x]` to `[t + s, x]`. -/
private theorem translate_mk (s t : ℝ) (x : M) : translate φ s (mk φ t x) = mk φ (t + s) x := by
  rw [translate, mk, MulAction.orbitRelQuotientLift_mk, Equiv.symm_apply_apply]

/-- The suspension flow of `φ` on its mapping torus: the time-`s` map translates the real
coordinate, `[t, x] ↦ [t + s, x]` (`TauCeti.SmoothMappingTorus.flow_mk`). It covers the rotation
of the circle by `s` (`TauCeti.SmoothMappingTorus.proj_flow`), and its time-one map returns each
fibre to itself by `φ` (`TauCeti.SmoothMappingTorus.flow_one_mk`). -/
def flow : Flow ℝ (SmoothMappingTorus φ) where
  toFun := translate φ
  cont' := by
    -- `ℝ × Y_φ` is the open quotient of `ℝ × Cover φ`, where the flow is a translation.
    refine (IsOpenQuotientMap.id.prodMap (MulAction.isOpenQuotientMap_quotientMk
      (Γ := Multiplicative ℤ) (T := Cover φ))).continuous_comp_iff.1 ?_
    refine ((continuous_uncurry_mk φ).comp
      ((((continuous_ofProd_symm φ).fst.comp continuous_snd).add continuous_fst).prodMk
        ((continuous_ofProd_symm φ).snd.comp continuous_snd))).congr fun ⟨s, w⟩ ↦ ?_
    obtain ⟨⟨t, x⟩, rfl⟩ := (ofProd φ).surjective w
    exact (translate_mk φ s t x).symm
  map_add' s₁ s₂ z := by
    obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ z
    simp only [Function.uncurry_apply_pair, translate_mk, add_assoc, add_comm s₂]
  map_zero' z := by
    obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ z
    simp only [Function.uncurry_apply_pair, translate_mk, add_zero]

/-- The suspension flow translates the real coordinate: `[t, x] ↦ [t + s, x]`. -/
@[simp]
theorem flow_mk (s t : ℝ) (x : M) : flow φ s (mk φ t x) = mk φ (t + s) x :=
  translate_mk φ s t x

/-- The suspension flow covers the rotation of the circle: it moves the projection by `s`. -/
@[simp]
theorem proj_flow (s : ℝ) (z : SmoothMappingTorus φ) : proj φ (flow φ s z) = proj φ z + s := by
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ z
  simp

/-- In the coordinates `(t, x)`, the suspension flow lifts to the translation
`(t, x) ↦ (t + s, x)` of `ℝ × M`. -/
theorem flow_comp_uncurry_mk (s : ℝ) :
    flow φ s ∘ Function.uncurry (mk φ) = Function.uncurry (mk φ) ∘ Prod.map (· + s) id :=
  funext fun p ↦ flow_mk φ s p.1 p.2

/-- The suspension flow covers the rotation of the circle by `s`. -/
theorem proj_comp_flow (s : ℝ) : proj φ ∘ flow φ s = (· + (s : UnitAddCircle)) ∘ proj φ :=
  funext fun z ↦ proj_flow φ s z

/-- No point of the mapping torus is a rest point of the suspension flow: the time-`1 / 2` map
moves the projection to the base circle by `1 / 2`. -/
theorem exists_flow_ne {φ : M ≃ₘ^n⟮I, I⟯ M} (z : SmoothMappingTorus φ) : ∃ s, flow φ s z ≠ z := by
  refine ⟨1 / 2, fun h ↦ ?_⟩
  have hproj := congrArg (proj φ) h
  rw [proj_flow, add_eq_left, AddCircle.coe_eq_zero_iff] at hproj
  obtain ⟨k, hk⟩ := hproj
  rw [zsmul_eq_mul, mul_one] at hk
  have h2 : ((2 * k : ℤ) : ℝ) = 1 := by push_cast; rw [hk]; norm_num
  have h2' : 2 * k = 1 := by exact_mod_cast h2
  omega

/-- The time-`k` map of the suspension flow, for an integer `k`, returns each fibre to itself
by `φ ^ k`. -/
theorem flow_intCast_mk (k : ℤ) (t : ℝ) (x : M) : flow φ k (mk φ t x) = mk φ t ((φ ^ k) x) := by
  simp

/-- The time-one map of the suspension flow returns each fibre to itself by `φ`: it is the first
return map of the flow to the fibre at height `t`. -/
theorem flow_one_mk (t : ℝ) (x : M) : flow φ 1 (mk φ t x) = mk φ t (φ x) := by
  simp

/-- A point `[t, x]` is fixed by the time-`s` map of the suspension flow exactly when `s` is an
integer `k` and `x` is a fixed point of `φ ^ k`. So the closed orbits of the flow are those
through the periodic points of `φ`, with integer periods. -/
theorem isFixedPt_flow_mk_iff {s t : ℝ} {x : M} :
    Function.IsFixedPt (flow φ s) (mk φ t x) ↔
      ∃ k : ℤ, s = k ∧ Function.IsFixedPt (φ ^ k) x := by
  rw [Function.IsFixedPt, flow_mk, mk_eq_mk_iff]
  refine exists_congr fun k ↦ and_congr (add_right_inj t) ?_
  rw [Function.IsFixedPt, zpow_neg, eq_comm, Diffeomorph.inv_apply]
  exact ⟨fun h ↦ by rw [← h, Diffeomorph.apply_symm_apply, h],
    fun h ↦ by rw [← h, Diffeomorph.symm_apply_apply, h]⟩

/-- The periods of the orbit of the suspension flow through `[t, x]` are the integer multiples of
the minimal period of `x` under `φ`. So the orbit through a periodic point of least period `d` is
closed with least period `d`, and the orbit through a point that is not periodic is not closed. -/
theorem isFixedPt_flow_mk_iff_mem_zmultiples {s t : ℝ} {x : M} :
    Function.IsFixedPt (flow φ s) (mk φ t x) ↔
      s ∈ AddSubgroup.zmultiples (Function.minimalPeriod φ x : ℝ) := by
  have h := φ.isFixedPt_zpow_iff_minimalPeriod_dvd x
  rw [isFixedPt_flow_mk_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl, hk⟩
    obtain ⟨m, rfl⟩ := (h k).1 hk
    exact ⟨m, by push_cast; ring⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m * Function.minimalPeriod φ x, by push_cast; ring, (h _).2 (dvd_mul_left _ _)⟩

/-- Two points `[t, x]` and `[s, x]` of the mapping torus with the same fibre coordinate agree
exactly when `t - s` is an integer multiple of the least period of `x` under `φ`. -/
theorem mk_eq_mk_iff_sub_mem_zmultiples {t s : ℝ} {x : M} :
    mk φ t x = mk φ s x ↔ t - s ∈ AddSubgroup.zmultiples (Function.minimalPeriod φ x : ℝ) := by
  rw [← isFixedPt_flow_mk_iff_mem_zmultiples (t := s), Function.IsFixedPt, flow_mk,
    add_sub_cancel, eq_comm]

/-- Some point `[s, x]` equals `[t, y]` exactly when `y = (φ ^ k) x` for an integer `k`: the orbit
of the suspension flow through `[0, x]` meets the fibre at height `t` in the points
`[t, (φ ^ k) x]`. -/
theorem exists_mk_eq_mk_iff {t : ℝ} {x y : M} :
    (∃ s : ℝ, mk φ s x = mk φ t y) ↔ ∃ k : ℤ, (φ ^ k) x = y := by
  simp_rw [eq_comm (a := mk φ _ x), mk_eq_mk_iff]
  constructor
  · rintro ⟨s, k, -, rfl⟩
    exact ⟨-k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨t + k, -k, by push_cast; ring, by simp⟩

/-- If `x` is a periodic point of `φ` with period `d`, then `t ↦ [t, x]` is periodic with
period `d`. -/
theorem periodic_mk {φ : M ≃ₘ^n⟮I, I⟯ M} {d : ℕ} {x : M} (h : Function.IsPeriodicPt φ d x) :
    Function.Periodic (fun t ↦ mk φ t x) d := fun t ↦ by
  obtain ⟨c, hc⟩ := h.minimalPeriod_dvd
  rw [mk_eq_mk_iff_sub_mem_zmultiples, add_sub_cancel_left, AddSubgroup.mem_zmultiples_iff]
  exact ⟨c, by rw [hc, zsmul_eq_mul]; push_cast; ring⟩

section Manifold

variable [T2Space M] [LocallyCompactSpace M] [IsManifold I n M]

/-- The suspension flow is jointly `C^n` in time and space. -/
theorem contMDiff_uncurry_flow :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) n (Function.uncurry (flow φ)) := by
  -- Precomposed with the quotient map `ℝ × M → Y_φ` in the second factor, the flow is
  -- `(s, t, x) ↦ [t + s, x]`.
  rw [← (isLocalDiffeomorph_uncurry_mk φ).contMDiff_comp_prodMap_iff (uncurry_mk_surjective φ)
    le_rfl]
  have h : Function.uncurry (flow φ) ∘ Prod.map id (Function.uncurry (mk φ)) =
      Function.uncurry (mk φ) ∘ fun p : ℝ × ℝ × M ↦ (p.2.1 + p.1, p.2.2) := by
    funext ⟨s, t, x⟩
    simp
  rw [h]
  exact (contMDiff_uncurry_mk φ).comp
    (((contMDiff_fst.comp contMDiff_snd).add contMDiff_fst).prodMk
      (contMDiff_snd.comp contMDiff_snd))

/-- Each time-`s` map of the suspension flow is `C^n`. -/
theorem contMDiff_flow (s : ℝ) : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) n (flow φ s) :=
  (contMDiff_uncurry_flow φ).curry_right

/-- The time-`s` map of the suspension flow, as a `C^n` diffeomorphism of the mapping torus with
inverse the time-`(-s)` map. -/
def flowDiffeomorph (s : ℝ) :
    SmoothMappingTorus φ ≃ₘ^n⟮𝓘(ℝ).prod I, 𝓘(ℝ).prod I⟯ SmoothMappingTorus φ :=
  (flow φ).toDiffeomorph (contMDiff_flow φ) s

/-- The diffeomorphism `flowDiffeomorph φ s` is the time-`s` map of the suspension flow. -/
@[simp]
theorem coe_flowDiffeomorph (s : ℝ) : ⇑(flowDiffeomorph φ s) = flow φ s :=
  Flow.coe_toDiffeomorph _ s

/-- The inverse of the time-`s` map of the suspension flow is its time-`(-s)` map. -/
@[simp]
theorem flowDiffeomorph_symm (s : ℝ) : (flowDiffeomorph φ s).symm = flowDiffeomorph φ (-s) :=
  Flow.toDiffeomorph_symm _ s

/-- Composing the time-`s` and time-`r` maps of the suspension flow gives its time-`(r + s)`
map. -/
@[simp]
theorem flowDiffeomorph_trans (s r : ℝ) :
    (flowDiffeomorph φ s).trans (flowDiffeomorph φ r) = flowDiffeomorph φ (r + s) :=
  Flow.toDiffeomorph_trans _ r s

end Manifold

/-! ### Comparison with the topological mapping torus -/

/-- The smooth mapping torus of `φ` is homeomorphic to Tau Ceti's topological mapping torus
`TauCeti.MappingTorus` of `φ⁻¹`, by `[t, x] ↦ [x, t]`. -/
def homeomorphMappingTorus : SmoothMappingTorus φ ≃ₜ MappingTorus φ.toHomeomorph.symm where
  toFun := MulAction.orbitRelQuotientLift
    (fun z ↦ MappingTorus.mk _ ((ofProd φ).symm z).2 ((ofProd φ).symm z).1) fun k z ↦ by
      rw [ofProd_symm_smul, ← Diffeomorph.toHomeomorph_symm_zpow_apply]
      exact MappingTorus.mk_vadd _ _ _ _
  invFun := MappingTorus.lift _ (fun p ↦ mk φ p.2 p.1) fun k x t ↦ by
    rw [Diffeomorph.toHomeomorph_symm_zpow_apply, mk_add_intCast]
    simp
  left_inv z := by
    obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ z
    simp [mk, MulAction.orbitRelQuotientLift_mk]
  right_inv w := by
    obtain ⟨⟨x, t⟩, rfl⟩ := MappingTorus.mk_surjective _ w
    simp [mk, MulAction.orbitRelQuotientLift_mk]
  continuous_toFun := continuous_orbitRelQuotientLift_iff.2 <|
    (MappingTorus.continuous_mk _).comp
      ((continuous_ofProd_symm φ).snd.prodMk (continuous_ofProd_symm φ).fst)
  continuous_invFun := MappingTorus.continuous_lift _ _ <|
    (continuous_uncurry_mk φ).comp continuous_swap

/-- The homeomorphism with the topological mapping torus sends `[t, x]` to `[x, t]`. -/
@[simp]
theorem homeomorphMappingTorus_mk (t : ℝ) (x : M) :
    homeomorphMappingTorus φ (mk φ t x) = MappingTorus.mk _ x t :=
  MulAction.orbitRelQuotientLift_mk _

/-- The inverse of the homeomorphism with the topological mapping torus sends `[x, t]` to
`[t, x]`. -/
@[simp]
theorem homeomorphMappingTorus_symm_mk (x : M) (t : ℝ) :
    (homeomorphMappingTorus φ).symm (MappingTorus.mk _ x t) = mk φ t x :=
  MappingTorus.lift_mk _ _ _ x t

/-- The homeomorphism with the topological mapping torus lies over the circle. -/
@[simp]
theorem proj_homeomorphMappingTorus (z : SmoothMappingTorus φ) :
    MappingTorus.proj _ (homeomorphMappingTorus φ z) = proj φ z := by
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ z
  simp

/-- The mapping torus of a diffeomorphism of a path-connected manifold is path-connected. -/
instance instPathConnectedSpace [PathConnectedSpace M] :
    PathConnectedSpace (SmoothMappingTorus φ) :=
  (homeomorphMappingTorus φ).symm.surjective.pathConnectedSpace
    (homeomorphMappingTorus φ).symm.continuous

/-- The projection of the mapping torus to the circle is continuous. -/
theorem continuous_proj : Continuous (proj φ) := by
  have h : proj φ = MappingTorus.proj _ ∘ homeomorphMappingTorus φ :=
    funext fun z ↦ (proj_homeomorphMappingTorus φ z).symm
  rw [h]
  exact (MappingTorus.continuous_proj _).comp (homeomorphMappingTorus φ).continuous

/-- The fibre inclusion at height zero is a topological embedding: through the homeomorphism with
the topological mapping torus, it is the inclusion of the fibre over `0`. -/
private theorem isEmbedding_mk_zero : IsEmbedding (mk φ 0) := by
  have h : mk φ 0 = (homeomorphMappingTorus φ).symm ∘ MappingTorus.incl φ.toHomeomorph.symm :=
    funext fun x ↦ by
      rw [Function.comp_apply, MappingTorus.incl_apply, homeomorphMappingTorus_symm_mk]
  rw [h]
  exact (homeomorphMappingTorus φ).symm.isEmbedding.comp
    (MappingTorus.isEmbedding_incl φ.toHomeomorph.symm)

/-- For each real `t`, the fibre inclusion `x ↦ [t, x]` is a closed embedding of `M` onto the
fibre over the class of `t`. -/
theorem isClosedEmbedding_mk (t : ℝ) : IsClosedEmbedding (mk φ t) := by
  refine ⟨?_, ?_⟩
  · -- The fibre inclusion at height `t` is the one at height `0` followed by the time-`t` map.
    have h : (flow φ).toHomeomorph t ∘ mk φ 0 = mk φ t :=
      funext fun x ↦ by rw [Function.comp_apply, Flow.toHomeomorph_apply, flow_mk, zero_add]
    rw [← h]
    exact ((flow φ).toHomeomorph t).isEmbedding.comp (isEmbedding_mk_zero φ)
  · rw [range_mk]
    exact isClosed_singleton.preimage (continuous_proj φ)

/-- The inclusion `y ↦ [0, y]` of the fibre at height zero, as a continuous map. -/
def fiberInclusion : C(M, SmoothMappingTorus φ) :=
  ⟨mk φ 0, (isClosedEmbedding_mk φ 0).continuous⟩

variable {φ}

/-- If the points `[t, γ σ]` of the fibre over the class of `t` converge to a point `[s, x]` with
`x` fixed by `φ`, then `γ σ` converges to `x`: the limit lies in the closed fibre, at the point
`[t, (φ ^ k) x] = [t, x]`. -/
theorem tendsto_of_tendsto_mk {α : Type*} {l : Filter α} [l.NeBot] {γ : α → M} {t s : ℝ} {x : M}
    (hx : Function.IsFixedPt φ x) (h : Tendsto (fun σ ↦ mk φ t (γ σ)) l (𝓝 (mk φ s x))) :
    Tendsto γ l (𝓝 x) := by
  have he := isClosedEmbedding_mk φ t
  obtain ⟨y, hy⟩ := he.isClosed_range.mem_of_tendsto h (Eventually.of_forall fun σ ↦ ⟨γ σ, rfl⟩)
  obtain ⟨k, hk⟩ := (exists_mk_eq_mk_iff φ).1 ⟨s, hy.symm⟩
  have hkx : (φ ^ k) x = x := (φ.isFixedPt_zpow_iff_minimalPeriod_dvd x k).2 (by
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt.2 hx, Nat.cast_one]
    exact one_dvd k)
  rw [← hy, ← hk, hkx] at h
  exact he.isEmbedding.tendsto_nhds_iff.2 h

@[simp]
theorem fiberInclusion_apply (y : M) : fiberInclusion φ y = mk φ 0 y := (rfl)

/-- Through the homeomorphism with the topological mapping torus of `φ⁻¹`, the inclusion of the
fibre is the fibre inclusion `TauCeti.MappingTorus.incl` of the topological mapping torus. -/
theorem homeomorphMappingTorus_comp_fiberInclusion :
    (⟨homeomorphMappingTorus φ, (homeomorphMappingTorus φ).continuous⟩ :
      C(SmoothMappingTorus φ, MappingTorus φ.toHomeomorph.symm)).comp (fiberInclusion φ) =
      MappingTorus.incl φ.toHomeomorph.symm :=
  ContinuousMap.ext fun y ↦ by simp [homeomorphMappingTorus_mk]

/-- The inclusion of the fibre is homotopic to its composite with the monodromy, through
`(s, y) ↦ [s, y]`, since `[1, y] = [0, φ y]`. -/
theorem homotopic_fiberInclusion_comp :
    (fiberInclusion φ).Homotopic ((fiberInclusion φ).comp ⟨φ, φ.continuous⟩) :=
  ⟨{ toFun := fun z ↦ mk φ z.1 z.2
     continuous_toFun := (continuous_uncurry_mk φ).comp
       ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
     map_zero_left := fun y ↦ by simp
     map_one_left := fun y ↦ by simpa using mk_add_one φ 0 y }⟩

/-- Every point is a fixed point of the seam `φ⁻¹` of the mapping torus of the identity of `M`. -/
theorem isFixedPt_refl_symm (x : M) :
    Function.IsFixedPt (Diffeomorph.refl I M ∞).toHomeomorph.symm x := by
  rw [Diffeomorph.coe_toHomeomorph_symm, Diffeomorph.symm_refl, Diffeomorph.coe_refl]
  exact Function.isFixedPt_id x

end SmoothMappingTorus

/-! ### Differentials of the quotient map and the projection -/

namespace SmoothMappingTorus

section

variable [T2Space M] [LocallyCompactSpace M] [IsManifold I n M] (φ : M ≃ₘ^n⟮I, I⟯ M)

/-- The differential of the inclusion `x ↦ [t, x]` of a fibre is the differential of
`(t, x) ↦ [t, x]` on the tangent vectors `(0, v)`. -/
theorem mfderiv_mk_apply (hn : n ≠ 0) (t : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Function.uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm (0, v)) := by
  have hincl : HasMFDerivAt I (𝓘(ℝ).prod I) (fun x : M ↦ (t, x)) x
      ((0 : TangentSpace I x →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (TangentSpace I x))) :=
    (hasMFDerivAt_const t x).prodMk (hasMFDerivAt_id x)
  have h := mfderiv_comp_apply_of_eq x
    ((contMDiff_uncurry_mk φ (t, x)).mdifferentiableAt hn) hincl.mdifferentiableAt rfl v
  rw [hincl.mfderiv] at h
  rw [Manifold.tangentSpaceProdEquiv_symm_apply]
  -- `mk φ t` is `(t, x) ↦ [t, x]` composed with `x ↦ (t, x)`, whose differential sends `v` to
  -- `(0, v)`.
  exact h

/-- The differential of the fibre inclusion `x ↦ [t, x]` is injective: it is `v ↦ (0, v)` followed
by the invertible differential of the quotient map `(t, x) ↦ [t, x]`. -/
theorem injective_mfderiv_mk (hn : n ≠ 0) (t : ℝ) (x : M) :
    Function.Injective (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x) := by
  intro v w hvw
  rw [mfderiv_mk_apply φ hn, mfderiv_mk_apply φ hn] at hvw
  exact congrArg Prod.snd ((Manifold.tangentSpaceProdEquiv (t, x)).symm.injective
    (((isLocalDiffeomorph_uncurry_mk φ).isInvertible_mfderiv hn (t, x)).injective hvw))

/-- A basis `c` of `T_x M` extends to a basis of the tangent space of the mapping torus at `[t, x]`:
the time direction `∂_t` followed by the images of `c` under the differential of the fibre inclusion
`x ↦ [t, x]`. -/
theorem exists_basis_mfderiv_mk (hn : n ≠ 0) (t : ℝ) {x : M} {m : ℕ}
    (c : Module.Basis (Fin m) ℝ (TangentSpace I x)) :
    ∃ b : Module.Basis (Fin (1 + m)) ℝ (TangentSpace (𝓘(ℝ).prod I) (mk φ t x)),
      b (Fin.castAdd m 0) =
          mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Function.uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((1 : ℝ), 0)) ∧
        ∀ i, b (Fin.natAdd 1 i) = mfderiv I (𝓘(ℝ).prod I) (mk φ t) x (c i) := by
  obtain ⟨D, hD⟩ := (isLocalDiffeomorph_uncurry_mk φ).isInvertible_mfderiv hn (t, x)
  let L : (ℝ × TangentSpace I x) ≃ₗ[ℝ] TangentSpace (𝓘(ℝ).prod I) (mk φ t x) :=
    (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (t, x)).symm.toLinearEquiv.trans
      D.toLinearEquiv
  have hL (p : ℝ × TangentSpace I x) :
      L p = mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Function.uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm p) :=
    DFunLike.congr_fun hD _
  refine ⟨(((Module.Basis.singleton (Fin 1) ℝ).prod c).reindex finSumFinEquiv).map L, ?_,
    fun i ↦ ?_⟩
  · rw [Module.Basis.map_apply, Module.Basis.prod_reindex_finSumFinEquiv_castAdd,
      Module.Basis.singleton_apply]
    exact hL _
  · rw [Module.Basis.map_apply, Module.Basis.coe_prod_reindex_finSumFinEquiv, Fin.append_right,
      mfderiv_mk_apply φ hn]
    exact hL _

/-- The seam identity `[t + k, x] = [t, φ^k x]` for the differentials of the fibre inclusions:
`d(ι_(t + k))_x = d(ι_t)_(φ^k x) ∘ dφ^k_x`. -/
@[simp]
theorem mfderiv_mk_add_intCast (hn : n ≠ 0) (t : ℝ) (k : ℤ) (x : M) (v : TangentSpace I x) :
    mfderiv I (𝓘(ℝ).prod I) (mk φ (t + k)) x v =
      mfderiv I (𝓘(ℝ).prod I) (mk φ t) ((φ ^ k) x) (mfderiv I I (φ ^ k) x v) := by
  have h : mk φ (t + k) = mk φ t ∘ (φ ^ k) := funext fun y ↦ mk_add_intCast φ t k y
  rw [h]
  exact mfderiv_comp_apply_of_eq x ((contMDiff_mk φ t _).mdifferentiableAt hn)
    ((φ ^ k).mdifferentiable hn x) rfl v

/-- The seam identity `[t + j, x] = [t, φ^[j] x]` for the differentials of the fibre inclusions,
for a natural number `j`. -/
@[simp]
theorem mfderiv_mk_add_natCast (hn : n ≠ 0) (t : ℝ) (j : ℕ) (x : M) (v : TangentSpace I x) :
    mfderiv I (𝓘(ℝ).prod I) (mk φ (t + j)) x v =
      mfderiv I (𝓘(ℝ).prod I) (mk φ t) ((⇑φ)^[j] x) (mfderiv I I (⇑φ)^[j] x v) := by
  have h := mfderiv_mk_add_intCast φ hn t j x v
  rwa [Int.cast_natCast, zpow_natCast, Diffeomorph.coe_pow] at h

/-- The seam identity `[t + 1, x] = [t, φ x]` for the differentials of the fibre inclusions:
`d(ι_(t + 1))_x = d(ι_t)_(φ x) ∘ dφ_x`. -/
@[simp]
theorem mfderiv_mk_add_one (hn : n ≠ 0) (t : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv I (𝓘(ℝ).prod I) (mk φ (t + 1)) x v =
      mfderiv I (𝓘(ℝ).prod I) (mk φ t) (φ x) (mfderiv I I φ x v) := by
  have h := mfderiv_mk_add_natCast φ hn t 1 x v
  rwa [Nat.cast_one, Function.iterate_one] at h

/-- The seam identity at a fixed point `x` of `φ`, where `[t + 1, x] = [t, x]`: the differentials
of the fibre inclusions satisfy `d(ι_(t + 1))_x = d(ι_t)_x ∘ dφ_x`. -/
theorem mfderiv_mk_add_one_of_apply_eq (hn : n ≠ 0) {x : M} (hx : φ x = x) (t : ℝ)
    (v : TangentSpace I x) :
    mfderiv I (𝓘(ℝ).prod I) (mk φ (t + 1)) x v =
      mfderiv I (𝓘(ℝ).prod I) (mk φ t) x (mfderiv I I φ x v) :=
  (mfderiv_mk_add_one φ hn t x v).trans
    (congrArg (fun T : E →L[ℝ] ℝ × E ↦ T _) (mfderiv_congr_point hx))

/-- The seam identity `[t + 1, φ⁻¹ x] = [t, x]` for the differentials of the fibre inclusions:
`d(ι_(t + 1))_(φ⁻¹ x) ∘ dφ⁻¹_x = d(ι_t)_x`. -/
theorem mfderiv_mk_add_one_mfderiv_symm (hn : n ≠ 0) (t : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv I (𝓘(ℝ).prod I) (mk φ (t + 1)) (φ.symm x) (mfderiv I I φ.symm x v) =
      mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v := by
  have h : mk φ (t + 1) ∘ φ.symm = mk φ t := funext fun y ↦ by simp [mk_add_one]
  rw [← h]
  exact (mfderiv_comp_apply_of_eq x ((contMDiff_mk φ (t + 1) _).mdifferentiableAt hn)
    (φ.symm.mdifferentiable hn x) rfl v).symm

end

variable [T2Space M] [LocallyCompactSpace M] [IsManifold I ∞ M] (φ : M ≃ₘ⟮I, I⟯ M)

/-- Every tangent vector of the mapping torus at `[t, x]` is the image of a tangent vector `(b, v)`
of `ℝ × M` under the differential of `(t, x) ↦ [t, x]`. -/
theorem exists_mfderiv_uncurry_mk_eq (t : ℝ) (x : M)
    (w : TangentSpace (𝓘(ℝ).prod I) (mk φ t x)) :
    ∃ (b : ℝ) (v : TangentSpace I x),
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Function.uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)) = w := by
  obtain ⟨u, hu⟩ :=
    ((isLocalDiffeomorph_uncurry_mk φ).isInvertible_mfderiv (by simp) (t, x)).surjective w
  exact ⟨(Manifold.tangentSpaceProdEquiv (t, x) u).1, (Manifold.tangentSpaceProdEquiv (t, x) u).2,
    by rw [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply, hu]⟩

/-- The projection to the circle sends the image of `(b, v)` under the differential of
`(t, x) ↦ [t, x]` to its real component `b`. -/
theorem mfderiv_proj_mfderiv_uncurry_mk (t : ℝ) (x : M) (b : ℝ) (v : TangentSpace I x) :
    mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (mk φ t x)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Function.uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))) = b := by
  have h := mfderiv_comp_apply_of_eq (t, x)
    ((contMDiff_proj φ (mk φ t x)).mdifferentiableAt (by simp))
    ((contMDiff_uncurry_mk φ (t, x)).mdifferentiableAt (by simp)) rfl
    ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))
  rw [proj_comp_uncurry_mk, mfderiv_comp (t, x) (AddCircle.hasMFDerivAt_coe 1 t).mdifferentiableAt
    mdifferentiableAt_fst, AddCircle.mfderiv_coe, mfderiv_fst] at h
  -- The first projection sends `(b, v)` to `b`.
  exact h.symm.trans
    (congrArg Prod.fst (Manifold.tangentSpaceProdEquiv_symm_apply (t, x) (b, v)))

/-- The tangent space of the fibre through `[t, x]`, the range of the differential of the
inclusion `x ↦ [t, x]`, is the kernel of the differential of the projection to the circle. -/
theorem range_mfderiv_mk (t : ℝ) (x : M) :
    (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x).range =
      (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (mk φ t x)).ker := by
  ext w
  obtain ⟨b, v, rfl⟩ := exists_mfderiv_uncurry_mk_eq φ t x w
  have hb := mfderiv_proj_mfderiv_uncurry_mk φ t x b v
  constructor
  · rintro ⟨v', hv'⟩
    rw [ContinuousLinearMap.coe_coe, mfderiv_mk_apply φ (by simp)] at hv'
    -- Comparing the real components of `(0, v')` and `(b, v)`, which have the same image.
    have h := congrArg Prod.fst ((Manifold.tangentSpaceProdEquiv (t, x)).symm.injective
      (((isLocalDiffeomorph_uncurry_mk φ).isInvertible_mfderiv (by simp) (t, x)).injective hv'))
    exact LinearMap.mem_ker.2 (hb.trans h.symm)
  · intro hw
    obtain rfl : b = 0 := hb.symm.trans (LinearMap.mem_ker.1 hw)
    exact ⟨v, mfderiv_mk_apply φ (by simp) t x v⟩

end SmoothMappingTorus

end TauCeti
