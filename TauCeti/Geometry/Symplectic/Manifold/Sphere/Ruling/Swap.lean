/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Moduli

/-!
# The factor swap of `S² × S²` exchanges the two ruling moduli spaces

Let `σ(x, y) = (y, x)` be the factor swap of `S² × S²`, for `S² = OnePoint ℂ` the Riemann sphere,
and `J` an almost complex structure on `S² × S²`. Composing a sphere `u` with `σ` exchanges its
two components, so it exchanges the two degrees of its bidegree, and it turns `J`-holomorphic
spheres into spheres which are holomorphic for the structure `σ^* J` (pulled back along `σ`, which
is its own inverse). On one-marked unparametrized spheres `[u, z]`, change of target along `σ`
(`TauCeti.MarkedUnparametrizedMap.mapHomeomorph`) therefore carries the one-marked moduli space of
bidegree `(m, n)` for `J` onto that of bidegree `(n, m)` for `σ^* J`
(`TauCeti.image_mapHomeomorph_prodComm_bidegreeMarkedSphereModuli`). In particular it carries the
spheres of the ruling class `A = [S² × pt]` for `J` onto those of the other ruling class
`B = [pt × S²]` for `σ^* J`. On the standard seeds this is the exchange of the marked horizontal
and vertical leaves (`TauCeti.MarkedUnparametrizedMap.mapHomeomorph_prodComm_horizontalLeaf`).

This is the target-change comparison of the ruling moduli spaces along the factor exchange, the
symplectomorphism of the equal-area `S² × S²` which generates the complement of Gromov's group
`G₀` (`TauCeti.SmoothTwoForm.isComplement'_homologicallyTrivialStabilizer_int_zpowers_prodComm`).
It transfers every statement about the moduli spaces of the class `A`, for all almost complex
structures at once, to the class `B`.

## Main results

* `TauCeti.mapHomeomorph_prodComm_mem_bidegreeMarkedSphereModuli_pullback_iff`: `[σ ∘ u, z]` lies
  in the moduli space of bidegree `(n, m)` for `σ^* J` exactly when `[u, z]` lies in that of
  bidegree `(m, n)` for `J`.
* `TauCeti.image_mapHomeomorph_prodComm_bidegreeMarkedSphereModuli`: the swap maps the moduli space
  of bidegree `(m, n)` for `J` onto that of bidegree `(n, m)` for `σ^* J`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.4 (the rulings of `S² × S²` and the equal-area
  symplectomorphism group).
-/

public section

noncomputable section

open Function
open scoped Manifold ContDiff MatrixGroups TauCeti.ComplexManifold

namespace TauCeti

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
  {m n : ℤ}

/-- **The swap exchanges the bidegree moduli spaces.** For the factor swap `σ` of `S² × S²`, the
class `[σ ∘ u, z]` lies in the one-marked moduli space of bidegree `(n, m)` for `σ^* J` exactly when
`[u, z]` lies in that of bidegree `(m, n)` for `J`. -/
theorem mapHomeomorph_prodComm_mem_bidegreeMarkedSphereModuli_pullback_iff
    {x : MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)} :
    MarkedUnparametrizedMap.mapHomeomorph PSL(2, ℂ) (OnePoint ℂ)
        (Homeomorph.prodComm (OnePoint ℂ) (OnePoint ℂ)) x ∈
        bidegreeMarkedSphereModuli
          (J.pullback (Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞)) n m ↔
      x ∈ bidegreeMarkedSphereModuli J m n := by
  set σ := Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞
  have hσ : ⇑σ = Prod.swap := Diffeomorph.coe_prodComm ..
  have hσσ : ⇑σ.symm = ⇑σ := by rw [Diffeomorph.prodComm_symm]
  -- `σ` is holomorphic from `J` to `σ^* J`, since its inverse `σ` is holomorphic back.
  have hhol : IsPseudoholomorphic J (J.pullback σ) σ := by
    simpa only [SmoothAlmostComplexStructure.pullback_symm_pullback, hσσ] using
      SmoothAlmostComplexStructure.isPseudoholomorphic_pullback σ.symm (J.pullback σ)
  induction x using Quotient.inductionOn with | h p =>
  obtain ⟨u, z⟩ := p
  have hcoe : ⇑(NonconstantMap.mapHomeomorph (OnePoint ℂ)
      (Homeomorph.prodComm (OnePoint ℂ) (OnePoint ℂ)) u) = σ ∘ u := by
    rw [hσ]
    exact funext fun _ ↦ by simp
  have hu : σ ∘ (σ ∘ u) = u := by
    rw [hσ]
    exact funext fun _ ↦ Prod.swap_swap _
  rw [MarkedUnparametrizedMap.mapHomeomorph_mk, mk_mem_bidegreeMarkedSphereModuli_iff,
    mk_mem_bidegreeMarkedSphereModuli_iff, hcoe, σ.contMDiff_diffeomorph_comp_iff le_rfl]
  refine and_congr_right fun _ ↦ and_congr ⟨fun h ↦ ?_, fun h ↦ hhol.comp h⟩ ?_
  · simpa only [← comp_assoc, hu] using
      (SmoothAlmostComplexStructure.isPseudoholomorphic_pullback σ J).comp h
  · -- The swap exchanges the components: `Prod.fst ∘ Prod.swap ∘ u = Prod.snd ∘ u` and back.
    simp only [hσ, comp_def, Prod.fst_swap, Prod.snd_swap]
    exact and_comm

/-- **The swap carries the moduli space of bidegree `(m, n)` onto that of bidegree `(n, m)`.**
Change of target along the factor swap `σ` of `S² × S²` maps the one-marked moduli space of
bidegree `(m, n)` for `J` onto the one-marked moduli space of bidegree `(n, m)` for `σ^* J`. For
`(m, n) = (1, 0)`, it carries the spheres of the class `A` for `J` onto those of the class `B` for
`σ^* J`. -/
theorem image_mapHomeomorph_prodComm_bidegreeMarkedSphereModuli :
    MarkedUnparametrizedMap.mapHomeomorph PSL(2, ℂ) (OnePoint ℂ)
        (Homeomorph.prodComm (OnePoint ℂ) (OnePoint ℂ)) '' bidegreeMarkedSphereModuli J m n =
      bidegreeMarkedSphereModuli
        (J.pullback (Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞)) n m := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨_, ?_, Homeomorph.apply_symm_apply _ y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact mapHomeomorph_prodComm_mem_bidegreeMarkedSphereModuli_pullback_iff.2 hx
  · rw [← mapHomeomorph_prodComm_mem_bidegreeMarkedSphereModuli_pullback_iff,
      Homeomorph.apply_symm_apply]
    exact hy

end TauCeti
