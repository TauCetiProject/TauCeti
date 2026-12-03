/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.FramedGauge.RealChart
public import TauCeti.Analysis.Sobolev.Semiclassical.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basis
import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Real
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Classical derivative norms of the framed plane vortex fields

For an integer `k`, the continuous fields of `A_m^k = x_m + H^k(ℂ; iT*ℂ ⊕ ℂ)`
(`TauCeti.Vortex.SobolevFieldSpace`) are compared through the real coordinates of `x - x_m` in the
Bessel-potential space `H^k(ℂ)` (`TauCeti.Vortex.SobolevFieldSpace.realSubRef`). Fields assembled by
cutoffs and estimates in Taubes's gluing analysis come instead with *classical* norms: the sum

`‖y - x‖_{k,1} = ∑_{i ≤ k} ‖Dⁱ (y - x)‖₂`

of the `L²` norms of the classical derivatives through order `k`, the semiclassical Sobolev norm
at scale one (`TauCeti.semiclassicalSobolevNorm`). This file shows that the two agree up to
constants depending only on `k`.

* **Classical fields are Sobolev fields.** A `Cᵏ` field whose derivatives through order `k` are
  square integrable lies in `H^k(ℂ; ℝ⁴)` (`TauCeti.Vortex.mem_sobolevFields_of_contDiff`). So a
  `Cᵏ` field `y` whose difference from a continuous field `x` of `A_m^k` has square-integrable
  derivatives through order `k` is itself a continuous field of `A_m^k`
  (`TauCeti.Vortex.SobolevFieldSpace.ofContDiffSub`).
* **The classical norm bounds the coordinates.** There is `C`, depending only on `k`, such that
  `‖u_y - u_x‖ ≤ C ‖y - x‖_{k,1}` for the real coordinates `u_x`, `u_y` of such fields
  (`TauCeti.Vortex.SobolevFieldSpace.exists_norm_realSubRef_sub_le`).
* **The coordinates bound the classical norm.** Conversely, if `y - x` is `Cᵏ` then its
  derivatives through order `k` are square integrable and `‖y - x‖_{k,1} ≤ C ‖u_y - u_x‖`
  (`TauCeti.Vortex.SobolevFieldSpace.`
  `exists_memLp_iteratedFDeriv_and_semiclassicalSobolevNorm_sub_le`).

Both bounds are Calderón's identification of `H^k` with the weak-derivative Sobolev space
`W^{k,2}`, with equivalent norms (`TauCeti.Wkp.toRealSubmodule`), applied coordinate by coordinate,
together with the agreement of weak and classical derivatives of `Cᵏ` functions
(`TauCeti.Wkp.exists_value_ae_eq_and_norm_le`,
`TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn`).

**Fields close to a vortex in the classical norm.** Combined with the Lipschitz bound of the
section in the real coordinates, the first bound gives, for `k ≥ 2` and every `δ > 0`, a radius
`ε > 0` such that the norms of the sections of two fields within classical distance `ε` differ by
at most `δ` everywhere
(`TauCeti.Vortex.SobolevFieldSpace.`
`exists_pos_forall_abs_norm_sectionValue_sub_le_of_semiclassicalSobolevNorm_lt`). With
`δ = 1 / 4` and `x` the normalized vortex `y_c` of a window of divisors, this is the hypothesis
under which the field projection over the window
(`TauCeti.Vortex.SobolevFieldSpace.exists_contDiff_windowFieldProjection`) sends a vortex to the
normalized vortex with its divisor. So a field `y` on the plane built from a low-controlled
restriction, for instance by the exterior extension `ContDiffBump.exteriorExtension` with exterior
field `y_c`, is a field of `A_m^k` to which the field projection applies as soon as `y - y_c` is
`Cᵏ` with square-integrable derivatives through order `k`, and it satisfies that section condition
as soon as moreover its classical distance to `y_c` is below `ε`.

## Main definitions

* `TauCeti.Vortex.SobolevFieldSpace.ofContDiffSub`: a field differing from a field of `A_m^k` by a
  `Cᵏ` field with square-integrable derivatives through order `k`, as a field of `A_m^k`.

## Main results

* `TauCeti.Vortex.mem_sobolevFields_of_contDiff`: `Cᵏ` fields with square-integrable derivatives
  through order `k` lie in `H^k`.
* `TauCeti.Vortex.SobolevFieldSpace.exists_norm_realSubRef_sub_le`: the classical norm bounds the
  real coordinates.
* `TauCeti.Vortex.SobolevFieldSpace.`
  `exists_memLp_iteratedFDeriv_and_semiclassicalSobolevNorm_sub_le`: the real coordinates bound the
  classical norm.
* `TauCeti.Vortex.SobolevFieldSpace.`
  `exists_pos_forall_abs_norm_sectionValue_sub_le_of_semiclassicalSobolevNorm_lt`: fields close in
  the classical norm have sections close in norm.

## References

* A.-P. Calderón, *Lebesgue spaces of differentiable functions and distributions*, Proc. Sympos.
  Pure Math. **4** (1961), 33–49.
* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open MeasureTheory BesselPotentialSpace TemperedDistribution
open scoped BesselPotentialSpace ContDiff

variable {f : ContDiffBump (0 : ℝ)} {m k : ℕ}

/-! ### Coordinates of a field -/

section Coordinates

variable {g : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- The `j`-th coordinate of a `Cᵏ` field is `Cᵏ`. -/
private theorem contDiff_coord (hg : ContDiff ℝ k g) (j : Fin 4) :
    ContDiff ℝ k fun z ↦ g z j :=
  contDiff_euclidean.1 hg j

/-- The derivatives of a coordinate of a field are bounded by those of the field: the coordinate
is the postcomposition with the coordinate projection, of norm at most one. -/
private theorem norm_iteratedFDeriv_coord_le (hg : ContDiff ℝ k g) {i : ℕ} (hi : i ≤ k)
    (j : Fin 4) (z : ℂ) :
    ‖iteratedFDeriv ℝ i (fun z ↦ g z j) z‖ ≤ ‖iteratedFDeriv ℝ i g z‖ := by
  set P : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hfun : (fun z ↦ g z j) = P ∘ g := by
    funext z
    simp [P]
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [P] using PiLp.norm_apply_le v j
  have hle : ‖iteratedFDeriv ℝ i (P ∘ g) z‖ ≤ ‖P‖ * ‖iteratedFDeriv ℝ i g z‖ :=
    P.norm_iteratedFDeriv_comp_left hg.contDiffAt (by exact_mod_cast hi)
  rw [hfun]
  exact hle.trans (mul_le_of_le_one_left (norm_nonneg _) hP)

/-- The derivatives of a coordinate of a field with square-integrable derivatives are square
integrable, with `L²` norms bounded by those of the field. -/
private theorem memLp_iteratedFDeriv_coord_and_lpNorm_le (hg : ContDiff ℝ k g)
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2 volume) {i : ℕ} (hi : i ≤ k) (j : Fin 4) :
    MemLp (iteratedFDeriv ℝ i fun z ↦ g z j) 2 volume ∧
      lpNorm (iteratedFDeriv ℝ i fun z ↦ g z j) 2 volume ≤
        lpNorm (iteratedFDeriv ℝ i g) 2 volume := by
  have hm : MemLp (iteratedFDeriv ℝ i fun z ↦ g z j) 2 volume :=
    (hmem i hi).of_le (((contDiff_coord hg j).continuous_iteratedFDeriv
      (by exact_mod_cast hi)).aestronglyMeasurable)
      (.of_forall fun z ↦ norm_iteratedFDeriv_coord_le hg hi j z)
  exact ⟨hm, ENNReal.toReal_mono (hmem i hi).eLpNorm_ne_top
    (eLpNorm_mono hm.aestronglyMeasurable fun z ↦ norm_iteratedFDeriv_coord_le hg hi j z)⟩

/-- If the derivatives of every coordinate of a `Cᵏ` field are square integrable, so are those of
the field, with `L²` norms bounded by the sum of those of the coordinates. -/
private theorem memLp_iteratedFDeriv_and_lpNorm_le_sum_coord (hg : ContDiff ℝ k g) {i : ℕ}
    (hi : i ≤ k) (hmem : ∀ j : Fin 4, MemLp (iteratedFDeriv ℝ i fun z ↦ g z j) 2 volume) :
    MemLp (iteratedFDeriv ℝ i g) 2 volume ∧
      lpNorm (iteratedFDeriv ℝ i g) 2 volume ≤
        ∑ j, lpNorm (iteratedFDeriv ℝ i fun z ↦ g z j) 2 volume := by
  have hS : MemLp (fun z ↦ ∑ j, ‖iteratedFDeriv ℝ i (fun z ↦ g z j) z‖) 2 volume :=
    memLp_finsetSum _ fun j _ ↦ (hmem j).norm
  -- The derivatives of `g` are bounded by those of its coordinates in the standard basis.
  have hle : ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ ∑ j, ‖iteratedFDeriv ℝ i (fun z ↦ g z j) z‖ :=
    fun z ↦ by
      simpa using (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.norm_iteratedFDeriv_le_sum
        (hg.contDiffAt.of_le (by exact_mod_cast hi) : ContDiffAt ℝ i g z)
  refine ⟨hS.of_le (hg.continuous_iteratedFDeriv (by exact_mod_cast hi)).aestronglyMeasurable
    (.of_forall fun z ↦ (hle z).trans (Real.le_norm_self _)), ?_⟩
  refine (lpNorm_mono_real hS hle).trans ?_
  have hsum := lpNorm_sum_le (s := Finset.univ) (p := 2) (μ := volume)
    (f := fun j z ↦ ‖iteratedFDeriv ℝ i (fun z ↦ g z j) z‖) (fun j _ ↦ (hmem j).norm) one_le_two
  simp only [Finset.sum_fn] at hsum
  refine hsum.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact lpNorm_norm (hmem j).aestronglyMeasurable 2

end Coordinates

/-! ### Classical fields are Sobolev fields -/

/-- **`Cᵏ` fields with square-integrable derivatives are Sobolev fields.** A field of class `Cᵏ`
whose classical derivatives through order `k` are square integrable lies in
`H^k(ℂ; ℝ⁴)`, coordinate by coordinate. -/
theorem mem_sobolevFields_of_contDiff {g : ℂ → EuclideanSpace ℝ (Fin 4)} (hg : ContDiff ℝ k g)
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2 volume) : g ∈ sobolevFields k :=
  mem_sobolevFields.2 fun j ↦ mem_realSobolevFunctions_natCast_of_memLp_iteratedFDeriv
    ENNReal.one_lt_two ENNReal.ofNat_ne_top (contDiff_coord hg j)
    fun _ hi ↦ (memLp_iteratedFDeriv_coord_and_lpNorm_le hg hmem hi j).1

/-- A field of `A_m^k` plus a `Cᵏ` field with square-integrable derivatives through order `k` lies
in `A_m^k`. -/
theorem add_mem_framedFieldSpace_of_contDiff {x g : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ framedFieldSpace f m k) (hg : ContDiff ℝ k g)
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2 volume) :
    x + g ∈ framedFieldSpace f m k := by
  rw [mem_framedFieldSpace, add_sub_right_comm]
  exact add_mem (mem_framedFieldSpace.1 hx) (mem_sobolevFields_of_contDiff hg hmem)

namespace SobolevFieldSpace

/-- **A field differing from a field of `A_m^k` by a classical field.** If `x` is a continuous
field of `A_m^k` and `y - x` is a `Cᵏ` field whose derivatives through order `k` are square
integrable, then `y` is a continuous field of `A_m^k`. -/
def ofContDiffSub (x : SobolevFieldSpace f m k) (y : ℂ → EuclideanSpace ℝ (Fin 4))
    (hy : ContDiff ℝ k (y - ⇑x)) (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (y - ⇑x)) 2 volume) :
    SobolevFieldSpace f m k where
  toFun := y
  mem_framedFieldSpace' := by
    simpa using add_mem_framedFieldSpace_of_contDiff x.mem_framedFieldSpace hy hmem
  continuous' := by simpa using x.continuous.add hy.continuous

@[simp]
theorem coe_ofContDiffSub (x : SobolevFieldSpace f m k) (y : ℂ → EuclideanSpace ℝ (Fin 4))
    (hy : ContDiff ℝ k (y - ⇑x)) (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (y - ⇑x)) 2 volume) :
    ⇑(x.ofContDiffSub y hy hmem) = y :=
  (rfl)

/-! ### Comparison of the classical norm with the real coordinates -/

/-- The difference of the real coordinates of two fields of `A_m^k` is the image under
Calderón's identification `W^{k,2}(ℂ) ≃ H^k_ℝ(ℂ)` of any element of `W^{k,2}(ℂ)` representing the
corresponding coordinate of the difference of the fields. -/
private theorem toRealSubmodule_eq_realSubRef_sub (x y : SobolevFieldSpace f m k) (j : Fin 4)
    {u : Wkp (volume : Measure ℂ) ⊤ 2 k}
    (hu : (Wkp.value k u : ℂ → ℝ) =ᵐ[volume] fun z ↦ (⇑y - ⇑x) z j) :
    Wkp.toRealSubmodule k u =
      (y.realSubRef (Nat.cast_nonneg k) - x.realSubRef (Nat.cast_nonneg k)) j := by
  rw [Wkp.toRealSubmodule_eq_iff]
  filter_upwards [coeFn_inclusionLp_subRef_sub_subRef (Nat.cast_nonneg k) y x j, hu]
    with z h₁ h₂
  simp only [Pi.sub_apply, Submodule.coe_sub, coe_realSubRef] at h₁ h₂ ⊢
  rw [h₁, h₂]
  simp

/-- **The classical norm bounds the real coordinates.** For every order `k` there is `C ≥ 0` such
that, for continuous fields `x` and `y` of `A_m^k` whose difference is `Cᵏ` with square-integrable
derivatives through order `k`, the real coordinates in `(H^k_ℝ)⁴` satisfy
`‖u_y - u_x‖ ≤ C ∑_{i ≤ k} ‖Dⁱ (y - x)‖₂`, the right side being the semiclassical norm of `y - x`
at scale one. The constant depends neither on the cutoff `f` nor on the degree `m`. -/
theorem exists_norm_realSubRef_sub_le (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {f : ContDiffBump (0 : ℝ)} {m : ℕ} (x y : SobolevFieldSpace f m k),
      ContDiff ℝ k (⇑y - ⇑x) → (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (⇑y - ⇑x)) 2 volume) →
        ‖y.realSubRef (Nat.cast_nonneg k) - x.realSubRef (Nat.cast_nonneg k)‖ ≤
          C * semiclassicalSobolevNorm k 1 (⇑y - ⇑x) := by
  set T : Wkp (volume : Measure ℂ) ⊤ 2 k →L[ℝ] realSubmodule ℂ (Nat.cast_nonneg k) :=
    (Wkp.toRealSubmodule (E := ℂ) k).toContinuousLinearMap
  refine ⟨‖T‖, T.opNorm_nonneg, fun x y hg hmem ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg T.opNorm_nonneg
    (semiclassicalSobolevNorm_nonneg k zero_le_one (⇑y - ⇑x)))).2 fun j ↦ ?_
  obtain ⟨u, hu, hnorm⟩ := Wkp.exists_value_ae_eq_and_norm_le (mu := volume) (contDiff_coord hg j)
    fun i hi ↦ (memLp_iteratedFDeriv_coord_and_lpNorm_le hg hmem hi j).1
  rw [← toRealSubmodule_eq_realSubRef_sub x y j hu, semiclassicalSobolevNorm_one]
  calc ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
    _ ≤ ‖T‖ * ∑ i ∈ Finset.range (k + 1), lpNorm (iteratedFDeriv ℝ i (⇑y - ⇑x)) 2 volume := by
      refine mul_le_mul_of_nonneg_left (hnorm.trans (Finset.sum_le_sum fun i hi ↦ ?_))
        T.opNorm_nonneg
      exact (memLp_iteratedFDeriv_coord_and_lpNorm_le hg hmem
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) j).2

/-- If the difference of two fields of `A_m^k` is `Cᵏ`, the derivatives of each coordinate of
the difference through order `k` are square integrable, with `L²` norms bounded by the norm of the
inverse of Calderón's identification `W^{k,2}(ℂ) ≃ H^k_ℝ(ℂ)` times the norm of the corresponding
coordinate of the difference of the real coordinates. -/
private theorem memLp_iteratedFDeriv_coord_sub_and_lpNorm_le (x y : SobolevFieldSpace f m k)
    (hg : ContDiff ℝ k (⇑y - ⇑x)) (j : Fin 4) {i : ℕ} (hi : i ≤ k) :
    MemLp (iteratedFDeriv ℝ i fun z ↦ (⇑y - ⇑x) z j) 2 volume ∧
      lpNorm (iteratedFDeriv ℝ i fun z ↦ (⇑y - ⇑x) z j) 2 volume ≤
        ‖(Wkp.toRealSubmodule (E := ℂ) k).symm.toContinuousLinearMap‖ *
          ‖(y.realSubRef (Nat.cast_nonneg k) - x.realSubRef (Nat.cast_nonneg k)) j‖ := by
  set S : realSubmodule ℂ (Nat.cast_nonneg k) →L[ℝ] Wkp (volume : Measure ℂ) ⊤ 2 k :=
    (Wkp.toRealSubmodule (E := ℂ) k).symm.toContinuousLinearMap
  set F := y.realSubRef (Nat.cast_nonneg k) - x.realSubRef (Nat.cast_nonneg k)
  have hres : (volume : Measure ℂ).restrict ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ) = volume :=
    Measure.restrict_coe_opens_top volume
  -- The coordinate `j` of `y - x` represents the element `S (F j)` of `W^{k,2}(ℂ)`.
  have hu : (Wkp.value k (S (F j)) : ℂ → ℝ) =ᵐ[volume.restrict
      ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ)] fun z ↦ (⇑y - ⇑x) z j := by
    refine Filter.EventuallyEq.filter_mono ?_ ae_restrict_le
    filter_upwards [Wkp.value_toRealSubmodule_symm k (F j),
      coeFn_inclusionLp_subRef_sub_subRef (Nat.cast_nonneg k) y x j] with z h₁ h₂
    simp only [F, S, ContinuousLinearEquiv.coe_coe, Pi.sub_apply, Submodule.coe_sub,
      coe_realSubRef] at h₁ h₂ ⊢
    rw [h₁, h₂]
    simp
  have hm := Wkp.memLp_iteratedFDeriv_of_contDiffOn k (S (F j)) (contDiff_coord hg j).contDiffOn
    hu i hi
  have hle := Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn k (S (F j))
    (contDiff_coord hg j).contDiffOn hu i hi
  rw [hres] at hm hle
  exact ⟨hm, hle.trans (S.le_opNorm _)⟩

/-- **The real coordinates bound the classical norm.** For every order `k` there is `C ≥ 0` such
that, for continuous fields `x` and `y` of `A_m^k` whose difference is `Cᵏ`, the derivatives of
`y - x` through order `k` are square integrable and
`∑_{i ≤ k} ‖Dⁱ (y - x)‖₂ ≤ C ‖u_y - u_x‖` for the real coordinates in `(H^k_ℝ)⁴`. The constant
depends neither on the cutoff `f` nor on the degree `m`. -/
theorem exists_memLp_iteratedFDeriv_and_semiclassicalSobolevNorm_sub_le (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {f : ContDiffBump (0 : ℝ)} {m : ℕ} (x y : SobolevFieldSpace f m k),
      ContDiff ℝ k (⇑y - ⇑x) →
        (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (⇑y - ⇑x)) 2 volume) ∧
          semiclassicalSobolevNorm k 1 (⇑y - ⇑x) ≤
            C * ‖y.realSubRef (Nat.cast_nonneg k) - x.realSubRef (Nat.cast_nonneg k)‖ := by
  set S : realSubmodule ℂ (Nat.cast_nonneg k) →L[ℝ] Wkp (volume : Measure ℂ) ⊤ 2 k :=
    (Wkp.toRealSubmodule (E := ℂ) k).symm.toContinuousLinearMap
  refine ⟨(k + 1) * (4 * ‖S‖), by positivity, fun x y hg ↦ ?_⟩
  set F := y.realSubRef (Nat.cast_nonneg k) - x.realSubRef (Nat.cast_nonneg k)
  -- Each derivative of `y - x` is bounded by those of its four coordinates.
  have hvec : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (⇑y - ⇑x)) 2 volume ∧
      lpNorm (iteratedFDeriv ℝ i (⇑y - ⇑x)) 2 volume ≤ 4 * (‖S‖ * ‖F‖) := by
    intro i hi
    have hcoord := fun j ↦ memLp_iteratedFDeriv_coord_sub_and_lpNorm_le x y hg j hi
    obtain ⟨hm, hle⟩ := memLp_iteratedFDeriv_and_lpNorm_le_sum_coord hg hi fun j ↦ (hcoord j).1
    refine ⟨hm, hle.trans ?_⟩
    calc ∑ j, lpNorm (iteratedFDeriv ℝ i fun z ↦ (⇑y - ⇑x) z j) 2 volume
        ≤ ∑ _j : Fin 4, ‖S‖ * ‖F‖ := Finset.sum_le_sum fun j _ ↦ (hcoord j).2.trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm F j) S.opNorm_nonneg)
      _ = 4 * (‖S‖ * ‖F‖) := by simp
  refine ⟨fun i hi ↦ (hvec i hi).1, ?_⟩
  rw [semiclassicalSobolevNorm_one]
  calc ∑ i ∈ Finset.range (k + 1), lpNorm (iteratedFDeriv ℝ i (⇑y - ⇑x)) 2 volume
      ≤ ∑ _i ∈ Finset.range (k + 1), 4 * (‖S‖ * ‖F‖) :=
        Finset.sum_le_sum fun i hi ↦ (hvec i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).2
    _ = (k + 1) * (4 * ‖S‖) * ‖F‖ := by simp; ring

/-! ### Fields close to a field in the classical norm -/

/-- **Fields close in the classical norm have sections close in norm.** For `k ≥ 2` and every
`δ > 0` there is `ε > 0` such that, for continuous fields `x` and `y` of `A_m^k` whose difference
is `Cᵏ` with square-integrable derivatives through order `k` and
`∑_{i ≤ k} ‖Dⁱ (y - x)‖₂ < ε`, the norms of the sections of `x` and `y` differ by at most `δ` at
every point.

With `δ = 1 / 4` and `x` a normalized vortex `y_c`, `c ∈ S`, this is the hypothesis under which the
field projection over the window `S`
(`TauCeti.Vortex.SobolevFieldSpace.exists_contDiff_windowFieldProjection`) reads a vortex `y`
through its divisor. -/
theorem exists_pos_forall_abs_norm_sectionValue_sub_le_of_semiclassicalSobolevNorm_lt (hk : 1 < k)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ x y : SobolevFieldSpace f m k, ContDiff ℝ k (⇑y - ⇑x) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (⇑y - ⇑x)) 2 volume) →
        semiclassicalSobolevNorm k 1 (⇑y - ⇑x) < ε →
          ∀ z, |‖sectionValue y z‖ - ‖sectionValue x z‖| ≤ δ := by
  obtain ⟨A, hA, hsec⟩ := exists_forall_norm_sectionValue_sub_le_mul (f := f) (m := m)
    (h := Nat.cast_nonneg k) (Nat.one_lt_cast.2 hk)
  obtain ⟨B, hB, hcoord⟩ := exists_norm_realSubRef_sub_le k
  refine ⟨δ / ((A + 1) * (B + 1)), by positivity, fun x y hg hmem hlt z ↦ ?_⟩
  have hN := semiclassicalSobolevNorm_nonneg k zero_le_one (⇑y - ⇑x)
  rw [lt_div_iff₀ (by positivity)] at hlt
  calc |‖sectionValue y z‖ - ‖sectionValue x z‖|
      ≤ ‖sectionValue y z - sectionValue x z‖ := abs_norm_sub_norm_le _ _
    _ ≤ A * ‖y.realSubRef (Nat.cast_nonneg k) - x.realSubRef (Nat.cast_nonneg k)‖ := hsec y x z
    _ ≤ A * (B * semiclassicalSobolevNorm k 1 (⇑y - ⇑x)) :=
        mul_le_mul_of_nonneg_left (hcoord x y hg hmem) hA
    _ ≤ δ := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hN]

end SobolevFieldSpace

end TauCeti.Vortex
