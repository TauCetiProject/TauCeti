/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.AlmostComplex.Radial
public import TauCeti.Geometry.Symplectic.Liouville.CylindricalEnd

/-!
# Almost complex structures of contact type on a Liouville completion

Let `M` be a completion of the Liouville domain `W ⊆ M` (`TauCeti.IsLiouvilleCompletion`) for the
form `ω` with primitive `α`, let `Z` be its Liouville field (`ι_Z ω = α`), and let
`r = TauCeti.liouvilleRadialCoordinate Z W` be the radial coordinate of its cylindrical end
`M \ W`. An almost complex structure `J` is of **contact type** on a region of the end when
`dr ∘ J = -α` there. For such `J` the function `r ∘ u` is subharmonic along `J`-holomorphic curves
`u`, so holomorphic strips and their continuation families cannot escape into the end
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_strip_boundary_of_le_ends`):
Floer theory of exact Lagrangians in a Liouville completion is set up with compatible almost
complex structures of contact type at infinity.

This file shows that they exist, relative to a prescribed structure on a compact region. Given a
smooth almost complex structure `J₀` compatible with `ω` and `1 < R < R'`, there is a smooth
compatible `J` which equals `J₀` on `{r ≤ R}` and is of contact type on `{r ≥ R'}`, where moreover
`J Z = -X_r` for the Hamiltonian vector field `X_r` of `r`
(`TauCeti.IsLiouvilleCompletion.exists_compatible_eq_and_mvfderiv_apply_eq_neg`). In particular,
there is, for every `R > 1`, a compatible `J` of contact type on `{r > R}`
(`TauCeti.IsLiouvilleCompletion.exists_compatible_mvfderiv_apply_eq_neg`). The structure `J` is not
claimed to be invariant under the Liouville flow.

Both are the case of the radial coordinate `r`, on the cylindrical end, of the construction for a
radial function of the Liouville field in
`TauCeti.Geometry.Symplectic.Liouville.AlmostComplex.Radial`.

The same structure can also be made of contact type on a compact band of any radial function `ρ`
of the Liouville field, `dρ ∘ J = -α` there: the structure of contact type at infinity is changed
on the band only, and the band, being compact, lies below some level of `r`
(`TauCeti.IsLiouvilleCompletion.exists_compatible_mvfderiv_apply_eq_neg_band`). This is what the
maximum principle on a collar of a Liouville subdomain `V ⊆ M` needs, alongside the one at
infinity. For the collar of `∂V`, take `ε`, `U` and `ρ` from
`TauCeti.IsLiouvilleDomain.exists_collarRadialFunction`, which keeps every property of the collar
for the same `ρ`. Its bands `{x ∈ U | a ≤ ρ x ≤ b}` with `e^{-ε} < a` and `b < e^ε` are compact, so
for `e^{-ε} < c ≤ d < e^ε`, choosing `a` and `b` with `e^{-ε} < a < c` and `d < b < e^ε`,
`exists_compatible_mvfderiv_apply_eq_neg_band` gives a compatible `J` of contact type on the band
`{c ≤ ρ ≤ d}` of the collar and at infinity.

## Main results

* `TauCeti.IsLiouvilleCompletion.exists_compatible_eq_and_mvfderiv_apply_eq_neg`: a compatible
  almost complex structure equal to a given one on `{r ≤ R}` and of contact type on `{r ≥ R'}`.
* `TauCeti.IsLiouvilleCompletion.exists_compatible_mvfderiv_apply_eq_neg`: a compatible almost
  complex structure of contact type on `{r > R}`.
* `TauCeti.IsLiouvilleCompletion.exists_compatible_mvfderiv_apply_eq_neg_band`: a compatible almost
  complex structure of contact type on a compact band of a radial function `ρ`, and at infinity.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (almost complex structures of contact type on Liouville completions).
* M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol.
  **14** (2010), 627--718; arXiv:0712.3177v2, Section 7.
-/

public section

open Set
open scoped Manifold

namespace TauCeti.IsLiouvilleCompletion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W U : Set M} {Z : (x : M) → TangentSpace I x}
  {ρ : M → ℝ} {R R' : ℝ}

/-- **Compatible almost complex structures of contact type on a Liouville completion.** Let `r`
be the radial coordinate of a completion of the Liouville domain `W`, and let `J₀` be a smooth
almost complex structure compatible with `ω`. For `1 < R < R'` there is a smooth almost complex
structure `J` compatible with `ω` which equals `J₀` on `{r ≤ R}` and is of contact type on
`{r ≥ R'}`: there `dr ∘ J = -α`, and `J` sends the Liouville field `Z` to `-X_r`, minus the
Hamiltonian vector field of `r`. -/
theorem exists_compatible_eq_and_mvfderiv_apply_eq_neg (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : ω.Compatible J₀) (hR : 1 < R) (hRR' : R < R') :
    ∃ J : SmoothAlmostComplexStructure I M, ω.Compatible J ∧
      (∀ x, liouvilleRadialCoordinate Z W x ≤ R → ∀ v, J x v = J₀ x v) ∧
      (∀ x, R' ≤ liouvilleRadialCoordinate Z W x →
        J x (Z x) = -ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W) x) ∧
      ∀ x, R' ≤ liouvilleRadialCoordinate Z W x → ∀ v,
        mvfderiv I (liouvilleRadialCoordinate Z W) x (J x v) = -α.val x ![v] := by
  -- The cut-off `ψ(r)`, for a smooth transition `ψ` from `0` on `r ≤ R` to `1` on `r ≥ R'`.
  set ψ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - R) / (R' - R))
  have hψ0 (t : ℝ) (ht : t ≤ R) : ψ t = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hψ1 (t : ℝ) (ht : R' ≤ t) : ψ t = 1 := Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  -- Its support lies in `{r ≥ R}`, in the cylindrical end.
  have hsupp : tsupport (ψ ∘ liouvilleRadialCoordinate Z W) ⊆ Wᶜ := by
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_le continuous_const
      (h.continuous_liouvilleRadialCoordinate hZ))).trans fun x (hx : R ≤ _) ↦
        (h.one_lt_liouvilleRadialCoordinate_iff hZ).1 (hR.trans_le hx)
    exact (not_le.1 fun hle ↦ hx (hψ0 _ hle)).le
  obtain ⟨J, hJ, hJ0, hJZ, hJr⟩ := hJ₀.exists_compatible_eq_and_mvfderiv_apply_eq_neg hZ
    h.isClosed.isOpen_compl (h.contMDiffOn_liouvilleRadialCoordinate hZ)
    (fun x _ ↦ liouvilleRadialCoordinate_pos Z W x)
    (fun _ hx ↦ h.mvfderiv_liouvilleRadialCoordinate_apply hZ hx)
    (h.contMDiff_comp_liouvilleRadialCoordinate hZ hψ hR fun s hs ↦
      (hψ0 s hs.2).trans (hψ0 1 hR.le).symm) hsupp
  exact ⟨J, hJ, fun x hx ↦ hJ0 x (hψ0 _ hx), fun x hx ↦ hJZ x (hψ1 _ hx),
    fun x hx ↦ hJr x (hψ1 _ hx)⟩

/-- **Existence of compatible almost complex structures of contact type at infinity.** On a
completion of the Liouville domain `W`, with radial coordinate `r`, for every `R > 1` there is a
smooth almost complex structure `J` compatible with `ω` which is of contact type on `{r > R}`,
`dr ∘ J = -α`. Such structures satisfy the hypotheses of the no-escape theorem
`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_strip_boundary_of_le_ends`. -/
theorem exists_compatible_mvfderiv_apply_eq_neg
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 < R) :
    ∃ J : SmoothAlmostComplexStructure I M, ω.Compatible J ∧
      ∀ x, R < liouvilleRadialCoordinate Z W x → ∀ v,
        mvfderiv I (liouvilleRadialCoordinate Z W) x (J x v) = -α.val x ![v] := by
  have := h.sigmaCompactSpace
  obtain ⟨J₀, hJ₀⟩ := h.isNondegenerate.exists_compatible
  obtain ⟨J, hJ, -, -, hJR⟩ := h.exists_compatible_eq_and_mvfderiv_apply_eq_neg hZ hJ₀
    (R := (1 + R) / 2) (R' := R) (by linarith) (by linarith)
  exact ⟨J, hJ, fun x hx ↦ hJR x hx.le⟩

/-- **Structures of contact type on a band and at infinity.** Let `M` be a completion of the
Liouville domain `W`, with radial coordinate `r`, and let `ρ` be a radial function of the Liouville
field `Z` on an open set `U`: it is smooth there and `dρ(Z) = ρ`. Let `0 < a < a'` and `b' < b`, and
let the band `{x ∈ U | a ≤ ρ x ≤ b}` be compact. Then for some `R > 1` there is a smooth almost
complex structure `J` compatible with `ω` which is of contact type for `ρ`, `dρ ∘ J = -α`, on
`{x ∈ U | a' ≤ ρ x ≤ b'}`, and of contact type for `r`, `dr ∘ J = -α`, on `{r > R}`. -/
theorem exists_compatible_mvfderiv_apply_eq_neg_band
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hU : IsOpen U)
    (hρ : ContMDiffOn I 𝓘(ℝ) (⊤ : ℕ∞) ρ U) (hρZ : ∀ x ∈ U, mvfderiv I ρ x (Z x) = ρ x)
    {a a' b' b : ℝ} (ha : 0 < a) (haa' : a < a') (hb'b : b' < b)
    (hband : IsCompact {x | x ∈ U ∧ ρ x ∈ Icc a b}) :
    ∃ R > 1, ∃ J : SmoothAlmostComplexStructure I M, ω.Compatible J ∧
      (∀ x ∈ U, ρ x ∈ Icc a' b' → ∀ v, mvfderiv I ρ x (J x v) = -α.val x ![v]) ∧
      ∀ x, R < liouvilleRadialCoordinate Z W x → ∀ v,
        mvfderiv I (liouvilleRadialCoordinate Z W) x (J x v) = -α.val x ![v] := by
  -- The band lies in `{r ≤ R}` for some `R > 1`.
  obtain ⟨C, hC⟩ := hband.bddAbove_image (h.continuous_liouvilleRadialCoordinate hZ).continuousOn
  have hR : 1 < max C 2 := one_lt_two.trans_le (le_max_right _ _)
  obtain ⟨J₀, hJ₀, hJ₀R⟩ := h.exists_compatible_mvfderiv_apply_eq_neg hZ hR
  obtain ⟨J, hJ, hJ0, -, hJρ⟩ := hJ₀.exists_compatible_eq_and_mvfderiv_apply_eq_neg_band hZ hU hρ
    hρZ ha haa' hb'b hband.isClosed
  refine ⟨max C 2, hR, J, hJ, hJρ, fun x hx v ↦ ?_⟩
  rw [hJ0 x (fun hxU hxρ ↦ hx.not_ge ?_) v, hJ₀R x hx]
  exact (hC (mem_image_of_mem _ ⟨hxU, Ioo_subset_Icc_self hxρ⟩)).trans (le_max_left _ _)

end TauCeti.IsLiouvilleCompletion
