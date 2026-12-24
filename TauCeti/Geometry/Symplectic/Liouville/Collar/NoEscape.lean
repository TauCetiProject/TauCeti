/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Collar.Step
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation
import TauCeti.Geometry.Symplectic.Manifold.FloerMaximumPrinciple

/-!
# No escape of Floer cylinders from a Liouville subdomain

Let `V ⊆ M` be a Liouville subdomain of a symplectic manifold with `ω = dα`, with Liouville field
`Z`, and let `ρ` be the radial coordinate of a collar `U` of its boundary
(`TauCeti.IsLiouvilleDomain.exists_collarRadialFunction`): `dρ(Z) = ρ` on `U`, and a point of `U`
lies in `V` exactly when `ρ ≤ 1`. The Viterbo transfer from the symplectic homology of a larger
Liouville domain to that of `V` uses a Hamiltonian which is a function `φ(ρ)` of `ρ` on a band
`{1 < ρ < b}` just outside `V`. The orbits lying outside `V` generate a subcomplex of its Floer
complex, and the differential of the quotient counts the Floer cylinders with both ends in `V`. This
quotient is a Floer complex of `V` because these cylinders do not leave `V`, which is what this file
proves.

A cylinder is a map `u : ℂ → M` periodic of period `I`, in the coordinate `w = s + i t`, and it
solves the Floer equation

`∂ₜu = J_w(u) ∂ₛu + X_{K_w}(u)`,

with the convention `ι_{X_K} ω = dK`, at the points which it maps outside `V`. Suppose that every
`J_w` is tamed by `ω` outside `V`, and that on the band `{1 < ρ < b}` it is of contact type,
`dρ ∘ J_w = -α`, and `K_w = κ(w) φ(ρ)`. If `K_w` does not decrease in `s` outside `V`, and
`(φ(r) - r φ'(r)) ∂ₛκ ≤ 0` on the band, then a cylinder whose two ends tend to `V` lies in `V`
(`TauCeti.IsLiouvilleDomain.mem_of_tendsto_nhdsSet_cylinder_ends`). For the Floer cylinders of a
Hamiltonian `H_t`, where `K_w = H_t` does not depend on `s` and `κ = 1`, there is no condition on
signs, so Floer cylinders between orbits in `V` lie in `V`
(`TauCeti.IsLiouvilleDomain.mem_of_tendsto_cylinder_ends`). In particular this holds for the
autonomous step Hamiltonians of the Viterbo transfer
(`TauCeti.IsLiouvilleDomain.mem_of_tendsto_cylinder_ends_stepHamiltonian`).

Beyond the band nothing is assumed about the Hamiltonians, apart from their monotonicity in `s`, or
about the almost complex structures, apart from tameness: they may be perturbed there, and need not
be functions of `ρ` or of contact type. For this reason the maximum principle of
`TauCeti/Geometry/Symplectic/Liouville/FloerNoEscape.lean`, which confines the Floer cylinders of
Hamiltonians radial on the whole cylindrical end of a completion, does not apply, and the proof uses
the integrated maximum principle of Abouzaid and Seidel
(`TauCeti.Pseudoholomorphic.comp_le_of_mfderiv_eq_add_of_band_of_comp_le_cylinder_ends`). That
theorem needs a radial function on all of `M`. It is obtained from `ρ` by truncation: composed with
a function which is `1` below `1`, constant above `b` and the identity on an interval `[a, c]` with
`1 < a < c < b`, the radial coordinate extends smoothly by constants. The cylinder then lies in
`{ρ ≤ a}` for every `a > 1`, and so in `V`.

## Main results

In the namespace `TauCeti.IsLiouvilleDomain`:

* `mem_of_tendsto_nhdsSet_cylinder_ends`: a cylinder solving the Floer equation of Hamiltonians
  `K_w` outside `V`, with ends tending to `V`, lies in `V`; this includes continuation cylinders.
* `mem_of_tendsto_cylinder_ends`: a Floer cylinder of a time-dependent Hamiltonian whose ends
  converge to loops in `V` lies in `V`.
* `mem_of_tendsto_cylinder_ends_stepHamiltonian`: the same for a step Hamiltonian of `V`.

## References

* M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol.
  **14** (2010), 627--718; arXiv:0712.3177v2, Lemma 7.2.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 7(7a) (the Viterbo transfer).
-/

public section

open Filter Function Set
open scoped Manifold Topology

namespace TauCeti

/-- **A smooth function that is the identity on an interval and constant away from it.** For
`c < a < b < d` there is a smooth function `χ : ℝ → ℝ` equal to `c` on `(-∞, c]`, to the identity on
`[a, b]` and to `d` on `[d, ∞)`, which maps `(-∞, a]` into itself and `[b, ∞)` into itself. -/
private theorem exists_contDiff_eq_self_of_mem_Icc {a b c d : ℝ} (hca : c < a) (hab : a < b)
    (hbd : b < d) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ r ≤ c, χ r = c) ∧ (∀ r, d ≤ r → χ r = d) ∧
      (∀ r ∈ Icc a b, χ r = r) ∧ (∀ r ≤ a, χ r ≤ a) ∧ ∀ r, b ≤ r → b ≤ χ r := by
  -- Truncate below between `c` and `a`, and then above between `b` and `d`.
  have hlow (r : ℝ) (hr : r ≤ a) : smoothLowerTruncation c a r ≤ a := by
    rcases hr.lt_or_eq with hr | rfl
    · exact (smoothLowerTruncation_lt_of_lt hca hr).le
    · exact (smoothLowerTruncation_of_right_le hca le_rfl).le
  have hup (r : ℝ) (hr : r ≤ b) : smoothLowerTruncation d b r = r :=
    smoothLowerTruncation_of_one_le_div
      ((one_le_div_of_neg (sub_neg.2 hbd)).2 (by linarith))
  have hupd (r : ℝ) (hr : d ≤ r) : smoothLowerTruncation d b r = d :=
    smoothLowerTruncation_of_div_nonpos
      (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  refine ⟨smoothLowerTruncation d b ∘ smoothLowerTruncation c a,
    (contDiff_smoothLowerTruncation d b).comp (contDiff_smoothLowerTruncation c a),
    fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [comp_apply, smoothLowerTruncation_of_le_left hca.le hr, hup c (hca.trans hab).le]
  · rw [comp_apply, smoothLowerTruncation_of_right_le hca ((hab.trans hbd).le.trans hr), hupd r hr]
  · rw [comp_apply, smoothLowerTruncation_of_right_le hca hr.1, hup r hr.2]
  · rw [comp_apply, hup _ ((hlow r hr).trans hab.le)]
    exact hlow r hr
  · rw [comp_apply, smoothLowerTruncation_of_right_le hca (hab.le.trans hr)]
    rcases le_total r d with _ | hrd
    · have hmem := smoothLowerTruncation_mem_uIcc_of_div_le_one (a := d) (b := b) (s := r)
        ((div_le_one_of_neg (sub_neg.2 hbd)).2 (by linarith))
      rw [uIcc_of_ge hbd.le] at hmem
      exact hmem.1
    · exact (hupd r hrd).ge.trans' hbd.le

/-- If `V ∩ U = {ρ ≤ 1}`, then for a point outside `V` there is a level `a` with `1 < a < b` below
the value of `ρ` at that point, should it lie in `U`. -/
private theorem exists_one_lt_lt_and_lt {X : Type*} {V U : Set X} {ρ : X → ℝ} {b : ℝ}
    (hUV : ∀ y ∈ U, y ∈ V ↔ ρ y ≤ 1) (hb : 1 < b) {x : X} (hx : x ∉ V) :
    ∃ a, 1 < a ∧ a < b ∧ (x ∈ U → a < ρ x) := by
  by_cases hxU : x ∈ U
  · obtain ⟨a, ha, hab⟩ := exists_between (lt_min hb (not_le.1 fun hle ↦ hx ((hUV _ hxU).2 hle)))
    exact ⟨a, ha, (lt_min_iff.1 hab).1, fun _ ↦ (lt_min_iff.1 hab).2⟩
  · obtain ⟨a, ha, hab⟩ := exists_between hb
    exact ⟨a, ha, hab, fun hxU' ↦ absurd hxU' hxU⟩

section Truncation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {V U : Set M} {ρ : M → ℝ}

/-- **A globally defined radial function near a band of the collar.** Let `ρ` be `Cⁿ` on an open
set `U ⊇ ∂V` with `V ∩ U = {ρ ≤ 1}`, and let the band `{x ∈ U | 1 ≤ ρ x ≤ d}` be closed. For
`1 < a < b < d` there is a `Cⁿ` function `r` on all of `M` which is `1` on `V` and agrees with `ρ`
near every point of `{a < r < b}`, a subset of `U` on which `a < ρ < b`; outside `V`, `r > a` except
at the points of `U` with `ρ ≤ a`. -/
private theorem exists_contMDiff_eventuallyEq_of_mem_Ioo {n : ℕ∞} {a b d : ℝ} (ha : 1 < a)
    (hab : a < b) (hbd : b < d) (hU : IsOpen U) (hρ : ContMDiffOn I 𝓘(ℝ) n ρ U) (hV : IsClosed V)
    (hfr : frontier V ⊆ U) (hUV : ∀ y ∈ U, y ∈ V ↔ ρ y ≤ 1)
    (hband : IsClosed {y | y ∈ U ∧ ρ y ∈ Icc 1 d}) :
    ∃ r : M → ℝ, ContMDiff I 𝓘(ℝ) n r ∧ (∀ x ∈ V, r x = 1) ∧
      (∀ x, a < r x → r x < b → x ∈ U ∧ a < ρ x ∧ ρ x < b ∧ r =ᶠ[𝓝 x] ρ) ∧
      ∀ x ∉ V, (x ∈ U → a < ρ x) → a < r x := by
  obtain ⟨χ, hχ, hχ1, hχd, hχid, hχa, hχb⟩ := exists_contDiff_eq_self_of_mem_Icc ha hab hbd
  have hd : 1 < d := ha.trans (hab.trans hbd)
  refine ⟨stepHamiltonian χ 1 d V U ρ, contMDiff_stepHamiltonian hU hρ (hχ.of_le (mod_cast le_top))
    (fun r hr ↦ by rw [hχ1 r hr, hχ1 1 le_rfl]) (fun r hr ↦ by rw [hχd r hr, hχd d le_rfl]) le_rfl
    hd.le hV hfr hUV hband, fun x hx ↦ ?_, fun x hxa hxb ↦ ?_, fun x hx hxU ↦ ?_⟩
  · by_cases hxU : x ∈ U
    · rw [stepHamiltonian_of_mem hxU, hχ1 _ ((hUV x hxU).1 hx)]
    · rw [stepHamiltonian_of_notMem_of_mem hxU hx, hχ1 1 le_rfl]
  · by_cases hxU : x ∈ U
    · rw [stepHamiltonian_of_mem hxU] at hxa hxb
      have hρa : a < ρ x := not_le.1 fun h ↦ (hχa _ h).not_gt hxa
      have hρb : ρ x < b := not_le.1 fun h ↦ (hχb _ h).not_gt hxb
      refine ⟨hxU, hρa, hρb, ?_⟩
      have hρc : ContinuousAt ρ x := (hρ.contMDiffAt (hU.mem_nhds hxU)).continuousAt
      filter_upwards [hU.mem_nhds hxU, hρc.eventually (Ioo_mem_nhds hρa hρb)] with y hyU hy
      rw [stepHamiltonian_of_mem hyU, hχid _ (Ioo_subset_Icc_self hy)]
    · exfalso
      by_cases hxV : x ∈ V
      · rw [stepHamiltonian_of_notMem_of_mem hxU hxV, hχ1 1 le_rfl] at hxa
        exact hxa.not_gt ha
      · rw [stepHamiltonian_of_notMem_of_notMem hxU hxV, hχd d le_rfl] at hxb
        exact hxb.not_gt hbd
  · by_cases hxU' : x ∈ U
    · rw [stepHamiltonian_of_mem hxU']
      rcases le_total (ρ x) b with h | h
      · rw [hχid _ ⟨(hxU hxU').le, h⟩]
        exact hxU hxU'
      · exact hab.trans_le (hχb _ h)
    · rw [stepHamiltonian_of_notMem_of_notMem hxU' hx, hχd d le_rfl]
      exact hab.trans hbd

end Truncation

namespace IsLiouvilleDomain

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {V U : Set M}
  {Z : (x : M) → TangentSpace I x} {ρ : M → ℝ} {b : ℝ} {φ : ℝ → ℝ}
  {J : ℂ → SmoothAlmostComplexStructure I M} {u : ℂ → M}

/-- For a Liouville domain with primitive `α`, `ι_{X_F} dα = dF`, written as
`dα(v, X_F) = -dF(v)`. -/
private theorem mextDeriv_hamiltonianVectorField (h : IsLiouvilleDomain ω α V) (F : M → ℝ) (x : M)
    (v : TangentSpace I x) :
    mextDeriv α.val x ![v, ω.hamiltonianVectorField F x] = -mvfderiv I F x v := by
  rw [h.mextDeriv_eq, ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_swap,
    h.isNondegenerate.eval₂_hamiltonianVectorField]

/-- **No escape from a Liouville subdomain.** Let `V` be a Liouville domain in `M`, with primitive
`α` of `ω` and Liouville field `Z`. Let `ρ` be a `C²` radial function of `Z`, `dρ(Z) = ρ`, on an
open neighbourhood `U` of `∂V`, with `V ∩ U = {ρ ≤ 1}`, and let `b > 1` be such that the band
`{x ∈ U | 1 ≤ ρ x ≤ b}` is closed in `M`
(`TauCeti.IsLiouvilleDomain.exists_contMDiff_stepHamiltonian` constructs such data). Let `K_w` be a
family of Hamiltonians, jointly `C¹` in the point `w = s + i t` of the plane and the point of `M`,
with `K_w = κ(w) φ(ρ)` where `1 < ρ < b`, for `C¹` functions `κ` and `φ`. Let `J_w` be almost
complex structures tamed by `ω` outside `V`, and of contact type, `dρ ∘ J_w = -α`, where
`1 < ρ < b`.

Let `u : ℂ → M` be a `C²` map, periodic of period `I`, a cylinder, which solves the Floer equation
`∂ₜu = J_w(u) ∂ₛu + X_{K_w}(u)` at the points it maps outside `V`. Suppose that at these points the
Hamiltonian does not decrease in `s`, `(∂ₛK_w)(u w) ≥ 0`, and `(φ(r) - r φ'(r)) ∂ₛκ(w) ≤ 0` for
every `r ∈ (1, b)`. If the two ends of the cylinder tend to `V`, that is if every neighbourhood of
`V` contains `u z` for `|ℜ z|` large, then the whole cylinder lies in `V`. -/
theorem mem_of_tendsto_nhdsSet_cylinder_ends (h : IsLiouvilleDomain ω α V)
    (hZ : RoughForm.interior Z ω.val = α.val) (hU : IsOpen U) (hfr : frontier V ⊆ U)
    (hρ : ContMDiffOn I 𝓘(ℝ) 2 ρ U) (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y)
    (hUV : ∀ y ∈ U, y ∈ V ↔ ρ y ≤ 1) (hb : 1 < b)
    (hband : IsClosed {y | y ∈ U ∧ ρ y ∈ Icc 1 b}) {K : ℂ → M → ℝ} {κ : ℂ → ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) 1 (uncurry K)) (hκ : ContDiff ℝ 1 κ)
    (hφ : ContDiff ℝ 1 φ)
    (hKφ : ∀ w, ∀ x ∈ U, 1 < ρ x → ρ x < b → K w x = κ w * φ (ρ x))
    (hJ : ∀ w, ∀ x ∈ U, 1 < ρ x → ρ x < b → ∀ v, mvfderiv I ρ x (J w x v) = -α.val x ![v])
    (htame : ∀ w, ∀ x ∉ V, ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hper : Periodic u Complex.I) (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hF : ∀ z, u z ∉ V → mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
      J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z))
    (hKs : ∀ z, u z ∉ V → 0 ≤ fderiv ℝ (fun w ↦ K w (u z)) z 1)
    (hκφ : ∀ z, u z ∉ V → ∀ r, 1 < r → r < b → (φ r - r * deriv φ r) * fderiv ℝ κ z 1 ≤ 0)
    (hends : Tendsto u (comap (fun z : ℂ ↦ |z.re|) atTop) (𝓝ˢ V)) (z : ℂ) : u z ∈ V := by
  by_contra hz
  -- Choose a band `{a < ρ < c}` below `u z`, and a global radial function `r` near it.
  obtain ⟨a, ha, hab, hau⟩ := exists_one_lt_lt_and_lt hUV hb hz
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨r, hr, hrV, hrband, hrV'⟩ := exists_contMDiff_eventuallyEq_of_mem_Ioo (n := 2) ha hac
    hcb hU hρ h.isClosed hfr hUV hband
  have hnot (x : M) (hx : a < r x) : x ∉ V := fun hxV ↦ by
    rw [hrV x hxV] at hx
    exact hx.not_gt ha
  -- The ends of `u` tend to `V`, so they lie in `{r ≤ a}`.
  obtain ⟨T, -, hT⟩ := ((atTop_basis (α := ℝ)).comap fun z : ℂ ↦ |z.re|).mem_iff.1
    (hends ((isOpen_lt hr.continuous continuous_const).mem_nhdsSet.2
      fun x hx ↦ (hrV x hx).trans_lt ha : {x | r x < a} ∈ 𝓝ˢ V))
  -- On the band, `r` is the radial coordinate and the field of `K_w` is `κ(w) φ'(r) X_r`.
  have hKr (w : ℂ) (x : M) (hxa : a < r x) (hxc : r x < c) :
      K w =ᶠ[𝓝 x] (fun s ↦ κ w * φ s) ∘ r := by
    obtain ⟨hxU, hρa, hρc, heq⟩ := hrband x hxa hxc
    have hρx : ContinuousAt ρ x := (hρ.contMDiffAt (hU.mem_nhds hxU)).continuousAt
    filter_upwards [heq, hU.mem_nhds hxU, hρx.eventually (Ioo_mem_nhds hρa hρc)] with y hy hyU hyρ
    rw [comp_apply, hy, hKφ w y hyU (ha.trans hyρ.1) (hyρ.2.trans hcb)]
  refine (hrV' (u z) hz hau).not_ge
    (Pseudoholomorphic.comp_le_of_mfderiv_eq_add_of_band_of_comp_le_cylinder_ends
      (X := ω.hamiltonianVectorField r) (Y := fun w ↦ ω.hamiltonianVectorField (K w))
      (h := φ) (T := T) hac hper hu (α.isSmoothForm.of_le (by simp)) hr hK hφ hκ
      (fun w hw ↦ hF w (hnot _ hw)) (fun w x _ v ↦ h.mextDeriv_hamiltonianVectorField (K w) x v)
      (fun w x hx v ↦ by
        rw [h.mextDeriv_eq, ← SmoothBundleForm.eval₂_apply]
        exact htame w x (hnot x hx) v)
      (fun w x hxa hxc ↦ (hKr w x hxa hxc).self_of_nhds) (fun w x hxa hxc ↦ ?_)
      (fun w x hxa hxc v ↦ ?_) (fun x hxa hxc ↦ ?_)
      (fun x _ _ v ↦ h.mextDeriv_hamiltonianVectorField r x v)
      (fun w hw ↦ hKs w (hnot _ hw))
      (fun w hw s hs hsc ↦ hκφ w (hnot _ hw) s (ha.trans hs) (hsc.trans hcb))
      (fun w hw ↦ (hT hw).le) z)
  · rw [(hKr w x hxa hxc).hamiltonianVectorField_eq, SmoothTwoForm.hamiltonianVectorField_comp
      ((hφ.differentiable one_ne_zero _).const_mul _) (hr.mdifferentiable two_ne_zero x),
      deriv_const_mul_field]
  · obtain ⟨hxU, hρa, hρc, heq⟩ := hrband x hxa hxc
    rw [heq.mvfderiv_eq]
    exact hJ w x hxU (ha.trans hρa) (hρc.trans hcb) v
  · obtain ⟨hxU, -, -, heq⟩ := hrband x hxa hxc
    have := h.isNondegenerate.apply_hamiltonianVectorField_of_eventuallyEq_comp (φ := id) hZ
      (hr.mdifferentiable two_ne_zero x)
      (by rw [heq.mvfderiv_eq, hρZ x hxU, heq.self_of_nhds]) (Eventually.of_forall fun _ ↦ rfl)
      differentiableAt_id
    simpa using this

/-- **Floer cylinders between loops in a Liouville subdomain stay in it.** Let `V`, `U`, `ρ` and
`b > 1` be as in `TauCeti.IsLiouvilleDomain.mem_of_tendsto_nhdsSet_cylinder_ends`. Let `H_t` be a
time-dependent Hamiltonian, jointly `C¹` in `t` and the point of `M`, equal to a `C¹` function
`φ(ρ)` of the radial coordinate where `1 < ρ < b`, and let `J_w` be almost complex structures tamed
by `ω` outside `V` and of contact type where `1 < ρ < b`. Let `u : ℂ → M` be a `C²` map, periodic of
period `I`, which solves the Floer equation `∂ₜu = J_w(u) ∂ₛu + X_{H_t}(u)`, `w = s + i t`, at the
points it maps outside `V`. If as `s → -∞` and `s → +∞` the loops `t ↦ u (s + i t)` converge,
jointly in `s` and `t ∈ [0, 1]`, to loops `p` and `q` in `V`, such as `1`-periodic orbits of `H_t`
in `V`, then the whole cylinder lies in `V`. -/
theorem mem_of_tendsto_cylinder_ends (h : IsLiouvilleDomain ω α V)
    (hZ : RoughForm.interior Z ω.val = α.val) (hU : IsOpen U) (hfr : frontier V ⊆ U)
    (hρ : ContMDiffOn I 𝓘(ℝ) 2 ρ U) (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y)
    (hUV : ∀ y ∈ U, y ∈ V ↔ ρ y ≤ 1) (hb : 1 < b)
    (hband : IsClosed {y | y ∈ U ∧ ρ y ∈ Icc 1 b}) {F : ℝ → M → ℝ}
    (hF : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry F)) (hφ : ContDiff ℝ 1 φ)
    (hFφ : ∀ t, ∀ x ∈ U, 1 < ρ x → ρ x < b → F t x = φ (ρ x))
    (hJ : ∀ w, ∀ x ∈ U, 1 < ρ x → ρ x < b → ∀ v, mvfderiv I ρ x (J w x v) = -α.val x ![v])
    (htame : ∀ w, ∀ x ∉ V, ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hper : Periodic u Complex.I) (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hFloer : ∀ z, u z ∉ V → mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
      J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (F z.im) (u z))
    {p q : ℝ → M} (hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ V) (hq : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ V)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t))) (z : ℂ) : u z ∈ V := by
  have him : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 1 Complex.im := Complex.imCLM.contDiff.contMDiff
  refine h.mem_of_tendsto_nhdsSet_cylinder_ends hZ hU hfr hρ hρZ hUV hb hband
    (K := fun w ↦ F w.im) (κ := fun _ ↦ 1) (hF.comp (him.prodMap contMDiff_id)) contDiff_const hφ
    (fun w x hxU h1 h2 ↦ by rw [hFφ _ x hxU h1 h2, one_mul]) hJ htame hper hu hFloer
    (fun w _ ↦ ?_) (fun _ _ _ _ _ ↦ by simp)
    (hper.tendsto_nhdsSet_of_tendsto_strip_ends hp hq hup huq) z
  -- `F_t` does not depend on `s`.
  have hFw : ContDiff ℝ 1 fun t ↦ F t (u w) :=
    contMDiff_iff_contDiff.1 (hF.comp (contMDiff_id.prodMk contMDiff_const))
  have := (hFw.differentiable one_ne_zero w.im).hasFDerivAt.comp w Complex.imCLM.hasFDerivAt
  have h0 : fderiv ℝ (fun w' : ℂ ↦ F w'.im (u w)) w 1 = 0 := by
    rw [show (fun w' : ℂ ↦ F w'.im (u w)) = (fun t ↦ F t (u w)) ∘ Complex.im from rfl, this.fderiv]
    simp
  exact h0.ge

/-- **Floer cylinders of a step Hamiltonian between loops in the subdomain stay in it.** Let `V`,
`U` and `ρ` be as in `TauCeti.IsLiouvilleDomain.mem_of_tendsto_nhdsSet_cylinder_ends`, and let `K`
be the step Hamiltonian (`TauCeti.stepHamiltonian`) of a `C¹` profile `φ` constant on `(-∞, a]` and
on `[c, ∞)`, with `a ≤ 1 < c`, such that the band `{x ∈ U | a ≤ ρ x ≤ c}` is closed in `M`. Let
`J_w` be almost complex structures tamed by `ω` outside `V` and of contact type where
`1 < ρ < c`. Then a `C²` cylinder which solves the Floer equation of `K` at the points it maps
outside `V`, and whose ends converge to loops in `V`, lies in `V`. -/
theorem mem_of_tendsto_cylinder_ends_stepHamiltonian (h : IsLiouvilleDomain ω α V)
    (hZ : RoughForm.interior Z ω.val = α.val) (hU : IsOpen U) (hfr : frontier V ⊆ U)
    (hρ : ContMDiffOn I 𝓘(ℝ) 2 ρ U) (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y)
    (hUV : ∀ y ∈ U, y ∈ V ↔ ρ y ≤ 1) {a c : ℝ} (ha : a ≤ 1) (hc : 1 < c)
    (hband : IsClosed {y | y ∈ U ∧ ρ y ∈ Icc a c}) (hφ : ContDiff ℝ 1 φ)
    (hφa : ∀ r ≤ a, φ r = φ a) (hφc : ∀ r, c ≤ r → φ r = φ c)
    (hJ : ∀ w, ∀ x ∈ U, 1 < ρ x → ρ x < c → ∀ v, mvfderiv I ρ x (J w x v) = -α.val x ![v])
    (htame : ∀ w, ∀ x ∉ V, ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hper : Periodic u Complex.I) (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hFloer : ∀ z, u z ∉ V → mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
      J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) +
        ω.hamiltonianVectorField (stepHamiltonian φ a c V U ρ) (u z))
    {p q : ℝ → M} (hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ V) (hq : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ V)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t))) (z : ℂ) : u z ∈ V := by
  -- The band `{1 ≤ ρ ≤ c}` is the complement in `{a ≤ ρ ≤ c}` of the open set `{x ∈ U | ρ x < 1}`.
  have hband' : IsClosed {y | y ∈ U ∧ ρ y ∈ Icc 1 c} := by
    convert hband.sdiff (hρ.continuousOn.isOpen_inter_preimage hU (isOpen_Iio (a := 1))) using 1
    ext y
    simp only [mem_ofPred_eq, mem_Icc, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_Iio,
      not_and, not_lt]
    exact ⟨fun hy ↦ ⟨⟨hy.1, ha.trans hy.2.1, hy.2.2⟩, fun _ ↦ hy.2.1⟩,
      fun hy ↦ ⟨hy.1.1, hy.2 hy.1.1, hy.1.2.2⟩⟩
  exact h.mem_of_tendsto_cylinder_ends hZ hU hfr hρ hρZ hUV hc hband'
    (F := fun _ ↦ stepHamiltonian φ a c V U ρ)
    ((contMDiff_stepHamiltonian hU (hρ.of_le one_le_two) hφ hφa hφc ha hc.le h.isClosed hfr hUV
      hband).comp contMDiff_snd) hφ (fun _ x hxU _ _ ↦ stepHamiltonian_of_mem hxU) hJ htame hper hu
    hFloer hp hq hup huq z

end IsLiouvilleDomain

end TauCeti
