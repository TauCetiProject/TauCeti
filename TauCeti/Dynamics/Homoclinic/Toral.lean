/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Dynamics.Ergodic.ToralEndomorphism
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Projection
import TauCeti.Analysis.Normed.Group.AddCircle.Basic
import TauCeti.Analysis.Normed.Operator.BoundedOrbit
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.Topology.Discrete
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# The homoclinic group of a hyperbolic toral automorphism

Let `A` be a square integer matrix and `f_A = TauCeti.toralEndomorphism A` the endomorphism of the
torus `UnitAddTorus ι = (ℝ / ℤ)^ι` that it induces. A point `x` of the torus is *homoclinic* (to
`0`) when its orbits under `f_A` and under `f_{A⁻¹}` both converge to `0`
(`TauCeti.homoclinicSet`). When `det A = ±1`, `f_{A⁻¹}` is the inverse of `f_A`, and these are the
points whose two-sided orbit under the toral automorphism of `A` is asymptotic to the fixed point
`0` in both time directions.

If moreover `A` is hyperbolic, that is no complex eigenvalue of `A` has modulus `1`, the homoclinic
points form a group isomorphic to `ℤ^ι`. Split `ℝ^ι = E^s ⊕ E^u` into the subspaces of vectors
whose orbits under `A` and under `A⁻¹` converge to `0`, let `P_s` be the projection onto `E^s`
along `E^u`, and let `π : ℝ^ι → UnitAddTorus ι` reduce each coordinate modulo one. Then the
homoclinic points are the points `π (P_s v)` for integer vectors `v`, and `v ↦ π (P_s v)` is
injective (`TauCeti.exists_injective_addMonoidHom_range_eq_homoclinicSet`).

The proof works with lifts to `ℝ^ι`. If the forward orbit of `π y` converges to `0`, write
`Aᵏ y = n k + e k` with integer vectors `n k` and `e k → 0`; the integer vectors
`n (k + 1) - A n k = A e k - e (k + 1)` converge to `0`, so they eventually vanish, and then
`y - A⁻ᴷ n K` has forward orbit `e k → 0`. So a homoclinic point lifts both to a vector of `E^s`
and to a vector of `E^u`, whose difference is an integer vector with stable component the first
lift. Injectivity holds because an integer vector of `E^s` (or of `E^u`) has integer orbit
converging to `0`, which is eventually `0`, and `A` is invertible over `ℤ`.

## Main definitions

* `TauCeti.homoclinicSet`: the points of the torus whose orbits under the toral endomorphisms of
  `A` and of `A⁻¹` both converge to `0`.

## Main results

* `TauCeti.add_mem_homoclinicSet`, `TauCeti.neg_mem_homoclinicSet` and
  `TauCeti.sub_mem_homoclinicSet`: the homoclinic set is closed under the group operations.
* `TauCeti.eq_zero_of_tendsto_pow_mulVecLin_map_intCast_apply`: for `det A = ±1`, an integer vector
  whose orbit under the real matrix of `A` converges to `0` is `0`.
* `TauCeti.exists_injective_addMonoidHom_range_eq_homoclinicSet`: for `det A = ±1` and `A`
  hyperbolic, the homoclinic set of `A` is the range of an injective additive map
  `ℤ^ι → UnitAddTorus ι`.

## References

* D. Lind, K. Schmidt and E. Verbitskiy, *Homoclinic points, atoral polynomials, and periodic
  points of algebraic `ℤ^d`-actions*, arXiv:1108.4989, Section 3 and Example 4.1.
-/

public section

open Filter Function Matrix Module Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **homoclinic set** of an integer matrix `A`: the points `x` of the torus
`UnitAddTorus ι = (ℝ / ℤ)^ι` whose orbits under the toral endomorphisms of `A` and of `A⁻¹` both
converge to `0`. When `det A = ±1` these are the points whose orbits under the toral automorphism
of `A` converge to `0` in both time directions. -/
def homoclinicSet (A : Matrix ι ι ℤ) : Set (UnitAddTorus ι) :=
  {x | Tendsto (fun k ↦ (toralEndomorphism A)^[k] x) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ (toralEndomorphism A⁻¹)^[k] x) atTop (𝓝 0)}

/-- A point is homoclinic for `A` when its orbits under the toral endomorphisms of `A` and of `A⁻¹`
both converge to `0`. -/
theorem mem_homoclinicSet_iff {A : Matrix ι ι ℤ} {x : UnitAddTorus ι} :
    x ∈ homoclinicSet A ↔ Tendsto (fun k ↦ (toralEndomorphism A)^[k] x) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (toralEndomorphism A⁻¹)^[k] x) atTop (𝓝 0) :=
  Iff.rfl

/-- The fixed point `0` is homoclinic. -/
@[simp]
theorem zero_mem_homoclinicSet (A : Matrix ι ι ℤ) : 0 ∈ homoclinicSet A := by
  simp [mem_homoclinicSet_iff, iterate_map_zero]

/-- For `det A = ±1`, the homoclinic set of `A⁻¹` is that of `A`. -/
theorem homoclinicSet_inv {A : Matrix ι ι ℤ} (hA : IsUnit A.det) :
    homoclinicSet A⁻¹ = homoclinicSet A := by
  ext x
  rw [mem_homoclinicSet_iff, mem_homoclinicSet_iff, nonsing_inv_nonsing_inv A hA, and_comm]

/-- The homoclinic set is closed under addition, since the toral endomorphisms are additive and
continuous. -/
theorem add_mem_homoclinicSet {A : Matrix ι ι ℤ} {x y : UnitAddTorus ι} (hx : x ∈ homoclinicSet A)
    (hy : y ∈ homoclinicSet A) : x + y ∈ homoclinicSet A := by
  refine ⟨?_, ?_⟩ <;> simp only [iterate_map_add]
  · simpa using hx.1.add hy.1
  · simpa using hx.2.add hy.2

/-- The homoclinic set is closed under negation. -/
theorem neg_mem_homoclinicSet {A : Matrix ι ι ℤ} {x : UnitAddTorus ι} (hx : x ∈ homoclinicSet A) :
    -x ∈ homoclinicSet A := by
  refine ⟨?_, ?_⟩ <;> simp only [iterate_map_neg]
  · simpa using hx.1.neg
  · simpa using hx.2.neg

/-- The homoclinic set is closed under subtraction. -/
theorem sub_mem_homoclinicSet {A : Matrix ι ι ℤ} {x y : UnitAddTorus ι} (hx : x ∈ homoclinicSet A)
    (hy : y ∈ homoclinicSet A) : x - y ∈ homoclinicSet A := by
  rw [sub_eq_add_neg]
  exact add_mem_homoclinicSet hx (neg_mem_homoclinicSet hy)

/-- An integer vector whose orbit under the real matrix of `A` converges to `0` is `0`, when
`det A = ±1`. -/
theorem eq_zero_of_tendsto_pow_mulVecLin_map_intCast_apply {A : Matrix ι ι ℤ}
    (hA : IsUnit A.det) {m : ι → ℤ}
    (h : Tendsto (fun k ↦ ((A.map ((↑) : ℤ → ℝ)).mulVecLin ^ k) fun i ↦ (m i : ℝ)) atTop (𝓝 0)) :
    m = 0 := by
  simp_rw [pow_mulVecLin_map_intCast_apply] at h
  obtain ⟨k, hk⟩ := h.eventually_eq_zero_of_intCast.exists
  have hAk : IsUnit (A ^ k).det := by
    rw [det_pow]
    exact hA.pow k
  rw [← one_mulVec m, ← nonsing_inv_mul _ hAk, ← mulVec_mulVec, hk, mulVec_zero]

/-- **Stable lifts.** If `det A = ±1` and the orbit of the image of `y` under the toral
endomorphism of `A` converges to `0`, then `y` differs by an integer vector from a vector whose
orbit under the real matrix of `A` converges to `0`. -/
private theorem exists_tendsto_pow_mulVecLin_apply_sub_intCast {A : Matrix ι ι ℤ}
    (hA : IsUnit A.det) {y : ι → ℝ}
    (h : Tendsto (fun k ↦ (toralEndomorphism A)^[k] fun i ↦ (y i : UnitAddCircle)) atTop (𝓝 0)) :
    ∃ m : ι → ℤ, Tendsto (fun k ↦ ((A.map ((↑) : ℤ → ℝ)).mulVecLin ^ k) (y - fun i ↦ (m i : ℝ)))
      atTop (𝓝 0) := by
  set f := (A.map ((↑) : ℤ → ℝ)).mulVecLin with hf
  -- Lift the orbit to vectors `t k → 0` and write `fᵏ y = t k + n k` with integer vectors `n k`.
  choose t ht _ htn using fun k ↦
    UnitAddTorus.exists_coe_pi_eq ((toralEndomorphism A)^[k] fun i ↦ (y i : UnitAddCircle))
  have ht0 : Tendsto t atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
    simpa only [htn] using h
  choose n hn using fun k ↦ UnitAddTorus.coe_eq_coe_iff.1
    ((ht k).trans ((toralEndomorphism_iterate_coe_pi A k y).trans (by rw [toLin'_apply'])))
  have hn' (k : ℕ) : (fun i ↦ (n k i : ℝ)) = (f ^ k) y - t k := by
    rw [hn k, add_sub_cancel_left]
  -- The integer vectors `n (k + 1) - A n k = f (t k) - t (k + 1)` converge to `0`, so they
  -- eventually vanish.
  have hd : Tendsto (fun k i ↦ ((n (k + 1) - A *ᵥ n k) i : ℝ)) atTop (𝓝 0) := by
    have hkey (k : ℕ) : (fun i ↦ ((n (k + 1) - A *ᵥ n k) i : ℝ)) = f (t k) - t (k + 1) := by
      have h1 := pow_mulVecLin_map_intCast_apply (K := ℝ) A 1 (n k)
      rw [pow_one, pow_one, hn' k, map_sub, ← mul_apply_eq_comp, ← pow_succ', ← hf] at h1
      have h2 := hn' (k + 1)
      ext i
      have h1i := congr_fun h1 i
      have h2i := congr_fun h2 i
      simp only [Pi.sub_apply, Int.cast_sub] at h1i h2i ⊢
      linarith
    rw [funext hkey]
    simpa using (((LinearMap.continuous_of_finiteDimensional f).tendsto 0).comp ht0).sub
      (ht0.comp (tendsto_add_atTop_nat 1))
  obtain ⟨K, hK⟩ := eventually_atTop.1 hd.eventually_eq_zero_of_intCast
  have hnK (j : ℕ) : n (K + j) = A ^ j *ᵥ n K := by
    induction j with
    | zero => simp
    | succ j ih => rw [← add_assoc, sub_eq_zero.1 (hK _ (by omega)), ih, pow_succ',
        mulVec_mulVec]
  -- The integer vector `m = A⁻ᴷ n K` makes `fᵏ (y - m) = t k` for `k ≥ K`.
  refine ⟨(A ^ K)⁻¹ *ᵥ n K, ht0.congr' ?_⟩
  filter_upwards [eventually_ge_atTop K] with k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hAK : IsUnit (A ^ K).det := by
    rw [det_pow]
    exact hA.pow K
  -- `Aᴷ⁺ʲ` maps the correction `A⁻ᴷ n K` to `Aʲ n K = n (K + j)`.
  have hm : A ^ (K + j) *ᵥ ((A ^ K)⁻¹ *ᵥ n K) = n (K + j) := by
    rw [hnK, pow_add, pow_mul_comm, mulVec_mulVec, mul_assoc, mul_nonsing_inv _ hAK, mul_one]
  rw [map_sub, pow_mulVecLin_map_intCast_apply, hm, hn', sub_sub_cancel]

/-! ### The stable component of an integer vector

Fix complementary subspaces `U` and `W` of `ι → ℝ` consisting of the vectors whose orbits under
the real matrices of `A` and of `A⁻¹`, respectively, converge to `0`. The map sending an integer
vector `v` to the image on the torus of its component in `U` along `W` is the parametrization of
the homoclinic set. -/

/-- The image on the torus of the `U`-component of an integer vector `v` is homoclinic: its forward
orbit is that of a vector of `U`, and it differs from the image of the `W`-component of `-v` by the
image of the integer vector `v`. -/
private theorem coe_projection_mem_homoclinicSet {A : Matrix ι ι ℤ} {U W : Submodule ℝ (ι → ℝ)}
    (hUW : IsCompl U W)
    (hU : ∀ x, x ∈ U ↔ Tendsto (fun k ↦ ((A.map ((↑) : ℤ → ℝ)).mulVecLin ^ k) x) atTop (𝓝 0))
    (hW : ∀ x, x ∈ W ↔ Tendsto (fun k ↦ ((A⁻¹.map ((↑) : ℤ → ℝ)).mulVecLin ^ k) x) atTop (𝓝 0))
    (v : ι → ℤ) :
    (fun i ↦ (U.projection W hUW (fun j ↦ (v j : ℝ)) i : UnitAddCircle)) ∈ homoclinicSet A := by
  have hπ0 : ((fun i ↦ ((0 : ι → ℝ) i : UnitAddCircle)) : UnitAddTorus ι) = 0 := by
    ext
    simp
  have hπ {t : ℕ → ι → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
      Tendsto (fun k i ↦ (t k i : UnitAddCircle)) atTop (𝓝 0) :=
    (UnitAddTorus.isOpenQuotientMap_coe.continuous.tendsto' 0 0 hπ0).comp ht
  have hs := Submodule.projection_apply_mem hUW (fun j ↦ (v j : ℝ))
  have hu := Submodule.projection_apply_mem hUW.symm (fun j ↦ (v j : ℝ))
  have hsum := Submodule.projection_add_projection_eq_self hUW (fun j ↦ (v j : ℝ))
  refine ⟨?_, ?_⟩ <;> simp_rw [toralEndomorphism_iterate_coe_pi, toLin'_apply']
  · exact hπ ((hU _).1 hs)
  · refine (hπ (by simpa using ((hW _).1 hu).neg)).congr' (Eventually.of_forall fun k ↦
      UnitAddTorus.coe_eq_coe_iff.2 ⟨A⁻¹ ^ k *ᵥ v, ?_⟩)
    rw [← pow_mulVecLin_map_intCast_apply, eq_sub_of_add_eq hsum, map_sub]
    abel

/-- If `det A = ±1`, an integer vector whose `U`-component has image `0` on the torus is `0`: that
component is an integer vector of `U`, hence `0`, so `v` is an integer vector of `W`. -/
private theorem eq_zero_of_coe_projection_eq_zero {A : Matrix ι ι ℤ} (hA : IsUnit A.det)
    {U W : Submodule ℝ (ι → ℝ)} (hUW : IsCompl U W)
    (hU : ∀ x, x ∈ U ↔ Tendsto (fun k ↦ ((A.map ((↑) : ℤ → ℝ)).mulVecLin ^ k) x) atTop (𝓝 0))
    (hW : ∀ x, x ∈ W ↔ Tendsto (fun k ↦ ((A⁻¹.map ((↑) : ℤ → ℝ)).mulVecLin ^ k) x) atTop (𝓝 0))
    {v : ι → ℤ} (hv : (fun i ↦ (U.projection W hUW (fun j ↦ (v j : ℝ)) i : UnitAddCircle)) = 0) :
    v = 0 := by
  have hπ0 : ((fun i ↦ ((0 : ι → ℝ) i : UnitAddCircle)) : UnitAddTorus ι) = 0 := by
    ext
    simp
  obtain ⟨m, hm⟩ := UnitAddTorus.coe_eq_coe_iff.1 (hv.trans hπ0.symm)
  have hPm : U.projection W hUW (fun j ↦ (v j : ℝ)) = fun j ↦ ((-m) j : ℝ) := by
    ext j
    have := congr_fun hm j
    simp only [Pi.zero_apply, Pi.add_apply] at this
    simp only [Pi.neg_apply, Int.cast_neg]
    linarith
  have hm0 := eq_zero_of_tendsto_pow_mulVecLin_map_intCast_apply hA
    ((hU _).1 (hPm ▸ Submodule.projection_apply_mem hUW _))
  have hvW : (fun j ↦ (v j : ℝ)) ∈ W := by
    rw [← Submodule.projection_apply_eq_zero_iff hUW, hPm, hm0]
    ext
    simp
  exact eq_zero_of_tendsto_pow_mulVecLin_map_intCast_apply (isUnit_nonsing_inv_det A hA)
    ((hW _).1 hvW)

/-- If `det A = ±1`, every homoclinic point is the image on the torus of the `U`-component of an
integer vector. A lift `y` of the point is congruent modulo integer vectors both to a vector `s` of
`U` and to a vector `u` of `W`, and `s` is the `U`-component of the integer vector `s - u`. -/
private theorem exists_coe_projection_eq {A : Matrix ι ι ℤ} (hA : IsUnit A.det)
    {U W : Submodule ℝ (ι → ℝ)} (hUW : IsCompl U W)
    (hU : ∀ x, x ∈ U ↔ Tendsto (fun k ↦ ((A.map ((↑) : ℤ → ℝ)).mulVecLin ^ k) x) atTop (𝓝 0))
    (hW : ∀ x, x ∈ W ↔ Tendsto (fun k ↦ ((A⁻¹.map ((↑) : ℤ → ℝ)).mulVecLin ^ k) x) atTop (𝓝 0))
    {x : UnitAddTorus ι} (hx : x ∈ homoclinicSet A) :
    ∃ v : ι → ℤ, (fun i ↦ (U.projection W hUW (fun j ↦ (v j : ℝ)) i : UnitAddCircle)) = x := by
  obtain ⟨y, rfl⟩ := UnitAddTorus.surjective_coe x
  obtain ⟨m₁, hm₁⟩ := exists_tendsto_pow_mulVecLin_apply_sub_intCast hA hx.1
  obtain ⟨m₂, hm₂⟩ := exists_tendsto_pow_mulVecLin_apply_sub_intCast (isUnit_nonsing_inv_det A hA)
    hx.2
  have hcast : (fun j ↦ ((m₂ - m₁) j : ℝ)) =
      (y - fun j ↦ (m₁ j : ℝ)) + -(y - fun j ↦ (m₂ j : ℝ)) := by
    ext
    simp
  refine ⟨m₂ - m₁, ?_⟩
  rw [hcast, map_add, Submodule.projection_apply_of_mem_left hUW ((hU _).2 hm₁),
    Submodule.projection_apply_of_mem_right hUW (W.neg_mem ((hW _).2 hm₂)), add_zero]
  exact UnitAddTorus.coe_eq_coe_iff.2 ⟨m₁, (sub_add_cancel _ _).symm⟩

/-- **The homoclinic group of a hyperbolic toral automorphism is `ℤ^ι`.** If `det A = ±1` and no
complex eigenvalue of the integer matrix `A` has modulus `1`, then the homoclinic set of `A` is the
range of an injective additive map `ℤ^ι → UnitAddTorus ι`. -/
theorem exists_injective_addMonoidHom_range_eq_homoclinicSet {A : Matrix ι ι ℤ}
    (hA : IsUnit A.det) (hhyp : ∀ z ∈ A.charpoly.aroots ℂ, ‖z‖ ≠ 1) :
    ∃ φ : (ι → ℤ) →+ UnitAddTorus ι, Injective φ ∧ Set.range φ = homoclinicSet A := by
  -- The stable and unstable subspaces of the real matrix of `A` are complementary.
  obtain ⟨U, W, hUW, hU, hW⟩ := LinearMap.exists_isCompl_tendsto_pow_apply_iff_of_hyperbolic
    (mulVecLin_map_intCast_mul_mulVecLin_map_intCast_nonsing_inv hA)
    (by rwa [charpoly_mulVecLin, aroots_charpoly_map_intCast])
  -- `φ v` is the image on the torus of the stable component of `v`.
  let φ : (ι → ℤ) →+ UnitAddTorus ι :=
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).compLeft ι).comp
      ((U.projection W hUW).toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft ι))
  refine ⟨φ, (injective_iff_map_eq_zero φ).2 fun v hv ↦
      eq_zero_of_coe_projection_eq_zero hA hUW hU hW hv,
    Set.Subset.antisymm ?_ fun x hx ↦ exists_coe_projection_eq hA hUW hU hW hx⟩
  rintro _ ⟨v, rfl⟩
  exact coe_projection_mem_homoclinicSet hUW hU hW v

end TauCeti
