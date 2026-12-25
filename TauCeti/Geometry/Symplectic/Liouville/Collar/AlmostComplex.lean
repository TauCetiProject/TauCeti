/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.AlmostComplex
public import TauCeti.Geometry.Symplectic.Liouville.Collar.Radial

/-!
# Almost complex structures of contact type on the collar of a Liouville subdomain

Let `M` be a completion of a Liouville domain for the form `ω` with primitive `α`
(`TauCeti.IsLiouvilleCompletion`), let `r` be the radial coordinate of its cylindrical end, and let
`V ⊆ M` be a second Liouville domain for the same `ω` and `α`, such as a Liouville subdomain. A
collar `U` of `∂V` carries a radial coordinate `ρ` of the Liouville field
(`TauCeti.IsLiouvilleDomain.exists_collarRadialFunction`). The Viterbo transfer map from the
symplectic homology of `M` to that of `V` counts Floer cylinders for Hamiltonians that are
functions of `ρ` on the collar and of `r` at infinity. Two maximum principles control these
cylinders: one at infinity, which keeps all of them in a compact set, and one on a band of the
collar just outside `V`, which keeps in `V` those with both ends in `V`. The first needs almost
complex structures with `dr ∘ J = -α` where `r` is large, the second needs `dρ ∘ J = -α` on the
band.

This file shows that one `ω`-compatible almost complex structure has both properties. The structure
of contact type at infinity is changed on the band only
(`TauCeti.SmoothTwoForm.Compatible.exists_compatible_eq_and_mvfderiv_apply_eq_neg_band`), and the
band, being compact, lies below some level of `r`.

## Main results

In the namespace `TauCeti.IsLiouvilleCompletion`:

* `exists_compatible_mvfderiv_apply_eq_neg_band`: a compatible almost complex structure of contact
  type on a compact band of a radial function `ρ`, and at infinity.
* `exists_collar_compatible_mvfderiv_apply_eq_neg`: the boundary of a Liouville domain `V ⊆ M` has a
  collar on every compact band of which this applies.

## References

* M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol.
  **14** (2010), 627--718; arXiv:0712.3177v2, Section 7.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Sections 3 and 7(7a).
-/

public section

open Function Set
open scoped Manifold

namespace TauCeti.IsLiouvilleCompletion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W V U : Set M}
  {Z : (x : M) → TangentSpace I x} {ρ : M → ℝ}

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

/-- **Structures of contact type on the collar of a Liouville subdomain and at infinity.** Let `M`
be a completion of the Liouville domain `W`, with radial coordinate `r`, and let `V ⊆ M` be a
Liouville domain for the same form `ω` and primitive `α`, whose boundary is the image of a smooth
injective immersion of a nonempty compact boundaryless manifold of one dimension less. Then for some
`ε > 0` the boundary of `V` has an open collar `U` with a radial function `ρ` of the Liouville field
`Z`, smooth on `U`, with `dρ(Z) = ρ`, `ρ = 1` on `∂V`, `V ∩ U = {ρ ≤ 1}` and compact bands
`{x ∈ U | c ≤ ρ x ≤ d}` for `e^{-ε} < c` and `d < e^ε`, such that for each such band there are
`R > 1` and a smooth almost complex structure `J` compatible with `ω` which is of contact type for
`ρ`, `dρ ∘ J = -α`, on the band, and of contact type for `r`, `dr ∘ J = -α`, on `{r > R}`. -/
theorem exists_collar_compatible_mvfderiv_apply_eq_neg
    {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'} [J'.Boundaryless] [TopologicalSpace S]
    [ChartedSpace H' S] [IsManifold J' (⊤ : ℕ∞) S] [Nonempty S] [CompactSpace S] {ι : S → M}
    (h : IsLiouvilleCompletion ω α W) (hV : IsLiouvilleDomain ω α V)
    (hZ : RoughForm.interior Z ω.val = α.val) (hι : ContMDiff J' I (⊤ : ℕ∞) ι)
    (hιs : ∀ s, Injective (mfderiv J' I ι s)) (hιi : Injective ι) (hιV : range ι = frontier V)
    (hdim : Module.finrank ℝ E' + 1 = Module.finrank ℝ E) :
    ∃ ε > 0, ∃ U : Set M, ∃ ρ : M → ℝ, IsOpen U ∧ frontier V ⊆ U ∧
      ContMDiffOn I 𝓘(ℝ) (⊤ : ℕ∞) ρ U ∧ (∀ x ∈ U, mvfderiv I ρ x (Z x) = ρ x) ∧
      (∀ x ∈ frontier V, ρ x = 1) ∧ (∀ x ∈ U, x ∈ V ↔ ρ x ≤ 1) ∧
      (∀ c d, Real.exp (-ε) < c → d < Real.exp ε → IsCompact {x | x ∈ U ∧ ρ x ∈ Icc c d}) ∧
      ∀ c d, Real.exp (-ε) < c → d < Real.exp ε →
        ∃ R > 1, ∃ J : SmoothAlmostComplexStructure I M, ω.Compatible J ∧
          (∀ x ∈ U, ρ x ∈ Icc c d → ∀ v, mvfderiv I ρ x (J x v) = -α.val x ![v]) ∧
          ∀ x, R < liouvilleRadialCoordinate Z W x → ∀ v,
            mvfderiv I (liouvilleRadialCoordinate Z W) x (J x v) = -α.val x ![v] := by
  obtain ⟨ε, hε, U, ρ, hU, hιU, hρ, hρZ, hρι, hUV, -, -, -, hband⟩ :=
    hV.exists_collarRadialFunction hZ hι hιs hιi (fun s ↦ hιV ▸ mem_range_self s) hdim
  refine ⟨ε, hε, U, ρ, hU, hιV ▸ hιU, hρ, hρZ, hιV ▸ forall_mem_range.2 hρι, hUV, hband,
    fun c d hc hd ↦ ?_⟩
  obtain ⟨a, hεa, hac⟩ := exists_between hc
  obtain ⟨b, hdb, hbε⟩ := exists_between hd
  exact h.exists_compatible_mvfderiv_apply_eq_neg_band hZ hU hρ hρZ ((Real.exp_pos _).trans hεa)
    hac hdb (hband a b hεa hbε)

end TauCeti.IsLiouvilleCompletion
