/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Residual
public import TauCeti.Analysis.PDE.Vortex.Graft

/-!
# The residual of the physical section at a moving initial vortex graft

Taubes's initial approximate Seiberg–Witten solution near a pseudoholomorphic curve is a moving
family of plane vortices inserted into the exterior vacuum of the normal disc by a cutoff. In a
flat chart `V = ℂ_base × ℂ_normal` this is the family of grafts

`Φ (w, z) = x_ref (z) + χ_R (z) (y_{σ w} (z) - x_ref (z))`,  `χ_R (z) = φ (z / R)`,

of the normalized plane vortices `y_{σ w}` with divisor coordinates `σ w` into the reference field
`x_ref`, the vacuum of winding `m` outside a disc (`TauCeti.Vortex.vortexGraft`), for a bump
function `φ` equal to one on the ball of radius `φ.rIn`. Its pair at scale `h = (2r)^(-1/2)`
(`TauCeti.SeibergWitten.scaledFamilyConnection`, `TauCeti.SeibergWitten.scaledFamilySpinor`) is
the vortex where `|z| ≤ φ.rIn R h` and the vacuum where `|z| ≥ φ.rOut R h`.

The slices of `Φ` are not vortices on the cutoff annulus, so the residual of the physical section
at the pair has, besides `h` times the defect of the base coupling `P = pairedBaseCoupling (D_w Φ)`,
the defect of the slices
(`TauCeti.SeibergWitten.flatPhysicalSection_scaledFamily_zero_zero_eq_add`). That defect is the
cutoff error of the graft, which is `O(exp (-c φ.rIn R))` for every rate `c < 1 / 2`, uniformly
over a bounded window of divisor coordinates
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_equation_vortexGraft_bump_comp_inv_smul_le_mul_exp`).
Hence, uniformly over the scale `h`, over the window and over the point,

`‖S_h(0, 0)(y) - h D_base (P (w(y), z(y) / h))‖ ≤ K exp (-c φ.rIn R)`

(`TauCeti.SeibergWitten.exists_norm_flatPhysicalSection_scaledFamily_vortexGraft_sub_le`): the
residual of the graft is that of the moving vortices, up to an error smaller than every power of
the radius `R` of the cutoff in vortex units.

## Main results

* `TauCeti.SeibergWitten.exists_norm_flatPhysicalSection_scaledFamily_vortexGraft_sub_le`: the
  residual of the moving initial vortex graft at scale `h` is `h` times the defect of its base
  coupling, up to an exponentially small error in the cutoff radius.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open exteriorPower CliffordAlgebra Module

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V} [Fact (finrank ℝ V = 4)]
  {m : ℕ}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-- A moving family of grafts of normalized vortices with differentiable divisor coordinates is
differentiable, for a differentiable cutoff. -/
private theorem differentiable_vortexGraft_family (f : ContDiffBump (0 : ℝ)) {χ : ℂ → ℝ}
    (hχ : Differentiable ℝ χ) {σ : ℂ → Fin m → ℂ} (hσ : Differentiable ℝ σ) :
    Differentiable ℝ fun p : ℂ × ℂ ↦ Vortex.vortexGraft f χ (σ p.1) p.2 := by
  have hx : Differentiable ℝ fun p : ℂ × ℂ ↦ Vortex.referenceField f m p.2 :=
    ((Vortex.contDiff_referenceField f m).differentiable (by simp)).comp differentiable_snd
  have hy : Differentiable ℝ fun p : ℂ × ℂ ↦ Vortex.normalizedVortex (σ p.1) p.2 :=
    (Vortex.contDiff_normalizedVortex_uncurry.differentiable (by simp)).comp
      ((hσ.comp differentiable_fst).prodMk differentiable_snd)
  simp only [Vortex.vortexGraft_apply]
  exact hx.add ((hχ.comp differentiable_snd).smul (hy.sub hx))

variable (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)
  (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
include hQ hkl he h₀ h₂ hρ hu₀

/-- **The residual of the moving initial vortex graft.** Let `m ≥ 1`, let `S` be a bounded set of
divisor coordinates, `φ` a bump function on `ℂ`, and `c < 1 / 2` a rate. There is `K` such that for
every radius `R > 0` with `f.rOut < (φ.rIn R)²`, every differentiable family `σ` of divisor
coordinates with values in `S`, every scale `h ≠ 0` and every point `y`, the physical section at
scale `h`, with no forcing, at the pair of the grafts `Φ (w, z)` of `y_{σ w}` with the cutoff
`z ↦ φ (z / R)` and the increments `(0, 0)` differs from `h` times the defect of the base coupling
`P = pairedBaseCoupling (D_w Φ)` at `(w(y), z(y) / h)` by at most `K exp (-c φ.rIn R)`. -/
theorem exists_norm_flatPhysicalSection_scaledFamily_vortexGraft_sub_le (hm : 0 < m)
    (f : ContDiffBump (0 : ℝ)) (φ : ContDiffBump (0 : ℂ)) {S : Set (Fin m → ℂ)}
    (hS : Bornology.IsBounded S) {c : ℝ} (hc : c < 1 / 2)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1) :
    ∃ K, ∀ R, 0 < R → f.rOut < (φ.rIn * R) ^ 2 → ∀ σ : ℂ → Fin m → ℂ, Differentiable ℝ σ →
      (∀ w, σ w ∈ S) → ∀ h, h ≠ 0 → ∀ y,
        ‖flatPhysicalSection o ρ e hkl h J.kahlerForm 0
            (scaledFamilyConnection e h fun p ↦
              Vortex.vortexGraft f (fun z ↦ φ (R⁻¹ • z)) (σ p.1) p.2)
            (scaledFamilySpinor e u₀ h fun p ↦
              Vortex.vortexGraft f (fun z ↦ φ (R⁻¹ • z)) (σ p.1) p.2) 0 0 y -
          h • baseCouplingDefect ρ e (u₀ : W) (pairedBaseCoupling (fderiv ℝ
            (fun w ↦ Vortex.vortexGraft f (fun z ↦ φ (R⁻¹ • z)) (σ w) (h⁻¹ • normalCoord e y))
            (baseCoord e y)))‖ ≤ K * Real.exp (-(c * (φ.rIn * R))) := by
  obtain ⟨K, hK⟩ :=
    Vortex.exists_norm_iteratedFDeriv_equation_vortexGraft_bump_comp_inv_smul_le_mul_exp hm f φ hS
      0 hc
  refine ⟨2 * K, fun R hR hrOut σ hσ hσS h hh y ↦ ?_⟩
  have hχ : Differentiable ℝ fun z : ℂ ↦ φ (R⁻¹ • z) :=
    ((φ.contDiff (n := 1)).differentiable one_ne_zero).comp (differentiable_id.const_smul R⁻¹)
  -- The residual is the slice defect plus `h` times the defect of the base coupling.
  rw [flatPhysicalSection_scaledFamily_zero_zero_eq_add hQ hkl he h₀ h₂ hρ hu₀ hh hW hu₀₁ 0
      (differentiable_vortexGraft_family f hχ hσ _),
    smul_zero, Prod.mk_zero_zero, Prod.mk_zero_zero, add_zero, add_sub_cancel_right]
  -- The slice defect is the cutoff error of the graft, which is exponentially small.
  have hE := hK R hR hrOut (σ (baseCoord e y)) (hσS _) (h⁻¹ • normalCoord e y)
  rw [norm_iteratedFDeriv_zero] at hE
  calc ‖sliceEquationDefect ρ e (u₀ : W) (Vortex.equation (fun z ↦
          Vortex.vortexGraft f (fun z ↦ φ (R⁻¹ • z)) (σ (baseCoord e y)) z)
          (h⁻¹ • normalCoord e y))‖
      ≤ 2 * ‖Vortex.equation (Vortex.vortexGraft f (fun z ↦ φ (R⁻¹ • z)) (σ (baseCoord e y)))
          (h⁻¹ • normalCoord e y)‖ :=
        norm_sliceEquationDefect_le hQ hρ (by simpa using hu₀₁) _
    _ ≤ 2 * (K * Real.exp (-(c * (φ.rIn * R)))) := by gcongr
    _ = 2 * K * Real.exp (-(c * (φ.rIn * R))) := by ring

end TauCeti.SeibergWitten
