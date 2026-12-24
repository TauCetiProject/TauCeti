/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.SignedFrame
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.Theta.Coordinates
public import TauCeti.Analysis.Matrix.Hermitian.PositiveBall
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Complex.AppellHumbert.PoincareSeries
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.NegReflection
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.PosDef

/-!
# Analytic families of theta tori

Let `D` be PEL data of rank `n` for a CM field `E` with CM type `Φ` (`TauCeti.PELData`), and let
`P` be a finite-dimensional complex normed space of parameters, such as `ℂⁿ⁻¹`. A polarized period
map `Y = (β_Y, Q, B)` for `(g, ℓ)` (`TauCeti.PolarizedPeriodMap`) is a *theta torus*
(`TauCeti.PolarizedPeriodMap.IsThetaTorus`) if `ℓ` is a negative reflection
(`Matrix.IsNegReflection`) and `B (c u, z) = B (u, conj c z)` for `c ∈ 𝓞_E`, acting on `V` through
`Q`. An *analytic family* (`TauCeti.PolarizedPeriodMap.AnalyticFamily`) consists of a nonempty
connected open domain `U ⊆ P`, a frame `g ∈ GL_n(𝔸_f)` and, for every `b ∈ P`, a complex matrix
`J_b` and a theta torus `Y_b = (β_Y, Q_b, B_b)` for `(g, J_b)` onto a fixed space `V`, such that

* `b ↦ Q_b w` is analytic on `U` for every `w ∈ (E ⊗ ℝ)ⁿ`;
* at `b ∈ U`, the derivative of `b ↦ Q_b` in a direction `v ≠ 0`, read on `V` through `Q_b`, is
  never complex linear;
* the matrix `β_Y` and the complex linear forms `B_b (Q_b w, ·)` do not depend on `b`;
* `Re B_b (u, u) > 0` for `u ≠ 0`.

**Sign convention.** The Riemann form `ContinuousLinearMap.riemannForm` of Tau Ceti is
`E (u, v) = Im (B (v, u) - B (u, v)) / 2π`, the negative of the form
`E_B (u, v) = Im (B (u, v) - B (v, u)) / 2π` for which the matrix of a theta torus gives signed
frames (`Φ_φ (β_Y)` positive definite away from `φ₀`, as `Im φ (ξ) > 0`). Positivity agrees,
`E (i u, u) = E_B (u, i u)`, but the trace identity `E (Q y, Q z) = Tr_{E/ℚ} (ξ zᴴ β y)` of
`TauCeti.PolarizedPeriodMap` then stores `β = -β_Y`. The matrix `β_Y` of a family is
`TauCeti.PolarizedPeriodMap.AnalyticFamily.betaY`, a matrix with frame `g`
(`TauCeti.PolarizedPeriodMap.AnalyticFamily.isFrameFor_betaY`) satisfying
`E_B (Q_b y, Q_b z) = Tr_{E/ℚ} (ξ zᴴ β_Y y)`
(`TauCeti.PolarizedPeriodMap.AnalyticFamily.neg_riemannForm_periodMap_vecEmbedding`).

**Points.** As the Riemann forms of the members are positive, `(g, J_b)` is a signed frame, with
`β_Y` as a matrix for it (`TauCeti.PolarizedPeriodMap.AnalyticFamily.isSignedFrame`, a special case
of `TauCeti.PolarizedPeriodMap.isSignedFrame`). So for marked vectors `p : ι → (E ⊗ ℝ)ⁿ` and a
parameter `q = (b, ζ) ∈ P × Vᶥ`, the *point* of the family at `q` for `p`
(`TauCeti.PolarizedPeriodMap.AnalyticFamily.point`) is the moduli point
`(g, J_b, (Q_b⁻¹ ζ_i + p_i)_i)` (`TauCeti.ModuliPoint`). It is defined for every `b ∈ P`, not
only on the domain.

**Analytic theta coordinates.** Fix `b₀ ∈ U` and write `Q = Q_b ∘ Q_{b₀}⁻¹`, so that `Q` carries
the lattices `Λ_S` of `Y_{b₀}` onto those of `Y_b`. Since `B_b (Q u, ·) = B_{b₀} (u, ·)` and the
Riemann forms satisfy `E_b (Q u, Q v) = E_{b₀} (u, v)` (both are the trace form on `Eⁿ`), the
Appell–Humbert data `(B_b, χ_D)` of the members, moved to `Λ_Λ` of `Y_{b₀}` by `Q`, have factors
`χ (m) exp (B_{b₀} (m, z) + B_{b₀} (m, Q m) / 2)` that are analytic in `b`. For a fixed entire
function `h`, the series `ϑ_b (z) = ∑_{l ∈ Λ_Λ(b)} e_l (z)⁻¹ h (z + l)` is a theta function of
`Y_b` whenever it converges locally uniformly. Taking for `h` the function
`exp (B₁ (u, u) / 2 + ξ u)` of the Poincaré series of `Y_{b₀}`
(`TauCeti.AppellHumbertData.poincareSeries`), with `B₁` the complex bilinear part of `B_{b₀}`, the
terms are dominated by a Gaussian uniformly for `b` near `b₀`, so `(b, z) ↦ ϑ_b (z)` is analytic,
and `ϑ_{b₀}` is a Poincaré series of `Y_{b₀}`, which does not vanish for a suitable `ξ`
(`TauCeti.AppellHumbertData.IsPositive.exists_poincareSeries_hermitianPart_ne_zero`). The theta
coordinates `θ_t = N_{a_t} ϑ_b` (`TauCeti.PolarizedPeriodMap.thetaCoord`) are then analytic in
`(b, z)`. As the theta functions of `Y_b` for `Λ_Λ` form a line, `ϑ_b` is `c (b)` times any chosen
generator, with `c (b) ≠ 0` near `b₀`.

## Main definitions

* `TauCeti.PolarizedPeriodMap.IsThetaTorus`: a polarized period map is a theta torus.
* `TauCeti.PolarizedPeriodMap.AnalyticFamily D P V`: analytic families of theta tori for `D` onto
  `V`, with parameters in `P`.
* `TauCeti.PolarizedPeriodMap.AnalyticFamily.betaY`: the matrix `β_Y` of a family, the negative
  of the stored matrix of its members.
* `TauCeti.PolarizedPeriodMap.AnalyticFamily.point`: the point `(g, J_b, (Q_b⁻¹ ζ_i + p_i)_i)` of
  a family at a parameter `(b, ζ)` for marked vectors `p`.

## Main results

* `TauCeti.PolarizedPeriodMap.AnalyticFamily.exists_analyticAt_thetaCoord`: near `b₀ ∈ U` there
  are nonzero theta functions `ϑ_b` of `Y_b` for `Λ_Λ` whose theta coordinates `θ_t (b, z)` are
  analytic in `(b, z)` at every `(b₀, z)`.
* `TauCeti.PolarizedPeriodMap.AnalyticFamily.exists_mul_analyticAt_thetaCoord`: for any
  generators `γ_b` of the lines of theta functions, `c (b) θ_t (γ_b) (z)` is analytic in `(b, z)`
  for some `c` with `c (b) ≠ 0` near `b₀`.
* `TauCeti.PolarizedPeriodMap.AnalyticFamily.isFrameFor_betaY`,
  `TauCeti.PolarizedPeriodMap.AnalyticFamily.neg_riemannForm_periodMap_vecEmbedding`: `g` is a
  frame for `β_Y`, and `E_B (Q_b y, Q_b z) = Tr_{E/ℚ} (ξ zᴴ β_Y y)` for `y, z ∈ Eⁿ`.
* `TauCeti.PolarizedPeriodMap.AnalyticFamily.isSignedFrame`: `(g, J_b)` is a signed frame, with
  `β_Y` as a matrix for it.
* `TauCeti.PolarizedPeriodMap.AnalyticFamily.exists_point_eq`: for a family over the positive ball
  of `H` whose matrix at `b` is `J_b = -R_b`, `R_b` the reflection in `star (e⁻¹ (1, b))`, with `H`
  nonpositive at the conjugates of the vectors of the hyperplane `e⁻¹ (0 × ℂᵐ)`, every moduli point
  with the frame of the family and `H J` positive definite is a point of the family.
* `TauCeti.PolarizedPeriodMap.AnalyticFamily.exists_point_eq_of_ne`: for `H = φ₀(β_Y)` and a CM type
  with a second embedding, every moduli point with the frame of the family is a point of it.

## References

* Compare `New.Variety.AnalyticFamily`, `New.Variety.AnalyticFamily.exists_analytic_thetaCoord`
  and `New.Variety.AnalyticFamily.exists_ballPoint_eq` in the folder `grh` of
  https://github.com/lsernau/grh-lean, file
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/Uniformisation/BallModel.lean
  (Apache 2.0, Copyright 2026 Anthropic, PBC). There the theta coordinates of a chosen generator
  are multiplied by a factor `c (b)`; here the theta function `ϑ_b` itself is chosen, which is the
  same up to that factor. The parameter space `ℂⁿ⁻¹` is replaced by any finite-dimensional complex
  normed space, and the convergence of the series is reduced to the Gaussian decay of the
  Poincaré series of `Y_{b₀}` rather than to a separate analytic theta series. In
  `exists_point_eq` the source takes the matrix of the moduli point to be the `β` of the family;
  here `H J` positive definite is assumed, as a frame determines its matrix only up to sign, and
  `exists_point_eq_of_ne` derives it from a second embedding of the CM type.
* G. Shimura, *On analytic families of polarized abelian varieties and automorphic functions*,
  Ann. of Math. 78 (1963), 149–192.
-/

public section

noncomputable section

open Complex Filter Metric Topology IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing Real

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n]

/-- A polarized period map `Y = (β_Y, Q, B)` for `(g, ℓ)` is a **theta torus** if `ℓ` is a
negative reflection (`Matrix.IsNegReflection`) and `B (c u, z) = B (u, conj c z)` for
`c ∈ 𝓞_E`, where `𝓞_E` acts on `V` through `Q` (`TauCeti.PolarizedPeriodMap.scalarAction`).
Complex coordinates `V ≅ ℂ × ℂⁿ⁻¹ × ∏_{φ ≠ φ₀} ℂⁿ` in which `c` acts by `φ₀ (c)`, `conj φ₀ (c)`
and `φ (c)` are not required: they exist as `Q` is a period map for a negative reflection, since
`i ℓ` is `i` on the line where `ℓ = 1` and `-i` on the complement where `ℓ = -1`
(`TauCeti.CMType.IsPeriodMap.exists_std_equiv`, applied to `x.isPeriodMap`). -/
structure IsThetaTorus {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]} {ℓ : Matrix n n ℂ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (x : PolarizedPeriodMap D g ℓ V) : Prop where
  /-- `ℓ` is a negative reflection, `1` on a line and `-1` on a complement. -/
  isNegReflection : ℓ.IsNegReflection
  /-- Multiplication by `conj c` is adjoint to multiplication by `c ∈ 𝓞_E` for `B`. -/
  form_scalarAction (c : 𝓞 E) (u z : V) :
    x.form (x.scalarAction (algebraMap (𝓞 E) E c) u) z =
      x.form u (x.scalarAction (star (algebraMap (𝓞 E) E c)) z)

/-- An **analytic family** of theta tori for PEL data `D`, with parameters in `P`: a nonempty
connected open domain `U ⊆ P`, a frame `g` and, for every `b ∈ P`, a matrix `J_b` and a theta
torus `Y_b = (β_Y, Q_b, B_b)` for `(g, J_b)` onto the fixed space `V`. The periods
`b ↦ Q_b w` are analytic on `U`, their derivative in a direction `v ≠ 0` is never complex linear
for the structure of `Q_b`, `β_Y` and the forms `B_b (Q_b w, ·)` do not depend on `b`, and
`Re B_b (u, u) > 0` for `u ≠ 0`. -/
structure AnalyticFamily (D : PELData E Φ φ₀ n) (P V : Type*) [NormedAddCommGroup P]
    [NormedSpace ℂ P] [NormedAddCommGroup V] [NormedSpace ℂ V] where
  /-- The domain `U` of the family. -/
  domain : Set P
  /-- The domain is open. -/
  isOpen_domain : IsOpen domain
  /-- The domain is nonempty and connected. -/
  isConnected_domain : IsConnected domain
  /-- The frame `g`, the same for all members. -/
  frame : GL n 𝔸ᶠ[E]
  /-- The matrix `J_b` of the member at `b`. -/
  reflection : P → Matrix n n ℂ
  /-- The member `Y_b` at `b`, a polarized period map for `(g, J_b)` onto `V`. -/
  torus (b : P) : PolarizedPeriodMap D frame (reflection b) V
  /-- Each member is a theta torus: `J_b` is a negative reflection and
  `B_b (c u, z) = B_b (u, conj c z)` for `c ∈ 𝓞_E`. -/
  isThetaTorus (b : P) : (torus b).IsThetaTorus
  /-- The periods `b ↦ Q_b w` are analytic on the domain. -/
  analyticAt_periodMap : ∀ b ∈ domain, ∀ w : Φ → n → ℂ,
    AnalyticAt ℂ (fun b' ↦ (torus b').periodMap w) b
  /-- At a point of the domain, the derivative of the periods in a direction `v`, read on `V`
  through `Q_b`, is complex linear only if `v = 0`. -/
  eq_zero_of_fderiv_I_smul : ∀ b ∈ domain, ∀ v : P,
    (∀ y : V, fderiv ℂ (fun b' ↦ (torus b').periodMap ((torus b).periodMap.symm (I • y))) b v =
      I • fderiv ℂ (fun b' ↦ (torus b').periodMap ((torus b).periodMap.symm y)) b v) → v = 0
  /-- The stored matrix of `Y_b` (`-β_Y` in the sign convention of `E_B`, see
  `TauCeti.PolarizedPeriodMap.AnalyticFamily.betaY`) does not depend on `b`. -/
  formMatrix_eq (b b' : P) : (torus b).formMatrix = (torus b').formMatrix
  /-- The complex linear forms `B_b (Q_b w, ·)` do not depend on `b`. -/
  form_periodMap_eq (b b' : P) (w : Φ → n → ℂ) :
    (torus b).form ((torus b).periodMap w) = (torus b').form ((torus b').periodMap w)
  /-- The real part of `B_b (u, u)` is positive for `u ≠ 0`. -/
  re_form_self_pos (b : P) {u : V} (hu : u ≠ 0) : 0 < ((torus b).form u u).re

namespace AnalyticFamily

variable {D : PELData E Φ φ₀ n} {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup V] [NormedSpace ℂ V] (f : AnalyticFamily D P V) (b₀ b : P)

/-! ### Reflections and the sign of `β_Y` -/

/-- The matrix `J_b` of each member is a negative reflection. -/
theorem isNegReflection : (f.reflection b).IsNegReflection :=
  (f.isThetaTorus b).isNegReflection

/-- The matrix `J_b` of each member is an involution. -/
theorem reflection_mul_self : f.reflection b * f.reflection b = 1 :=
  (f.isNegReflection b).mul_self

/-- The matrix `β_Y` of the family in the sign convention of the Riemann form
`E_B (u, v) = Im (B (u, v) - B (v, u)) / 2π`, the negative of `ContinuousLinearMap.riemannForm`:
the negative of the stored matrix of the members, which does not depend on the member
(`TauCeti.PolarizedPeriodMap.AnalyticFamily.betaY_eq`). -/
def betaY : Matrix n n E :=
  -(f.torus 0).formMatrix

/-- `β_Y` is the negative of the stored matrix of any member. -/
theorem betaY_eq : f.betaY = -(f.torus b).formMatrix := by
  rw [betaY, f.formMatrix_eq 0 b]

/-- The frame of the family is a frame for `β_Y`. -/
theorem isFrameFor_betaY : IsFrameFor E f.betaY f.frame :=
  (f.torus 0).isFrameFor.neg

open _root_.Matrix in
/-- With the Riemann form `E_B = -E` of `B_b`, the Riemann form of each member is the trace form
of `β_Y` on `Eⁿ`: `E_B (Q_b y, Q_b z) = Tr_{E/ℚ} (ξ zᴴ β_Y y)`. -/
theorem neg_riemannForm_periodMap_vecEmbedding (y z : n → E) :
    -(f.torus b).form.riemannForm ((f.torus b).periodMap (Φ.vecEmbedding y))
        ((f.torus b).periodMap (Φ.vecEmbedding z)) =
      Algebra.trace ℚ E (D.xi * (star z ⬝ᵥ f.betaY *ᵥ y)) := by
  rw [f.betaY_eq b, (f.torus b).riemannForm_periodMap_vecEmbedding, Matrix.neg_mulVec,
    dotProduct_neg, mul_neg, map_neg, Rat.cast_neg]

/-! ### Signed frames and the points of the family -/

/-- The frame of the family and the matrix `J_b` of each member form a signed frame
(`TauCeti.IsSignedFrame`); `β_Y` is a matrix for it
(`TauCeti.PolarizedPeriodMap.AnalyticFamily.isFrameFor_betaY`,
`TauCeti.PolarizedPeriodMap.posDef_map_neg_formMatrix_mul`,
`TauCeti.PolarizedPeriodMap.posDef_map_neg_formMatrix`). -/
theorem isSignedFrame : IsSignedFrame Φ φ₀ f.frame (f.reflection b) :=
  (f.torus b).isSignedFrame

/-- The **point** of the family at a parameter `q = (b, ζ) ∈ P × Vᶥ` for marked vectors
`p : ι → (E ⊗ ℝ)ⁿ`: the moduli point `(g, J_b, (Q_b⁻¹ ζ_i + p_i)_i)`. -/
def point {ι : Type*} (p : ι → Φ → n → ℂ) (q : P × (ι → V)) : ModuliPoint Φ φ₀ n ι where
  frame := f.frame
  reflection := f.reflection q.1
  markedPoint i := (f.torus q.1).periodMap.symm (q.2 i) + p i
  isSignedFrame := f.isSignedFrame q.1
  isNegReflection := f.isNegReflection q.1

/-- The frame of a point of the family is the frame `g` of the family. -/
@[simp]
theorem point_frame {ι : Type*} (p : ι → Φ → n → ℂ) (q : P × (ι → V)) :
    (f.point p q).frame = f.frame :=
  (rfl)

/-- The reflection of the point at `q = (b, ζ)` is the matrix `J_b`. -/
@[simp]
theorem point_reflection {ι : Type*} (p : ι → Φ → n → ℂ) (q : P × (ι → V)) :
    (f.point p q).reflection = f.reflection q.1 :=
  (rfl)

/-- The marked vectors of the point at `q = (b, ζ)` for `p` are the `Q_b⁻¹ ζ_i + p_i`. -/
@[simp]
theorem point_markedPoint {ι : Type*} (p : ι → Φ → n → ℂ) (q : P × (ι → V)) (i : ι) :
    (f.point p q).markedPoint i = (f.torus q.1).periodMap.symm (q.2 i) + p i :=
  (rfl)

/-- At a parameter `(b, 0)` the marked vectors of the point for `p` are the `p_i`. -/
@[simp]
theorem point_mk_zero_markedPoint {ι : Type*} (p : ι → Φ → n → ℂ) :
    (f.point p (b, 0)).markedPoint = p := by
  funext i
  simp

/-! ### Comparing the members of the family -/

/-- The comparison map `Q_b ∘ Q_{b₀}⁻¹` from the member at `b₀` to the member at `b`. -/
private def comparison : V ≃ₗ[ℝ] V :=
  (f.torus b₀).periodMap.symm.trans (f.torus b).periodMap

private theorem comparison_periodMap (w : Φ → n → ℂ) :
    f.comparison b₀ b ((f.torus b₀).periodMap w) = (f.torus b).periodMap w := by
  simp [comparison]

private theorem comparison_self (u : V) : f.comparison b₀ b₀ u = u := by
  simp [comparison]

private theorem comparison_periodPoint (y : n → E) :
    f.comparison b₀ b ((f.torus b₀).periodPoint y) = (f.torus b).periodPoint y := by
  rw [periodPoint_apply, periodPoint_apply, comparison_periodMap]

private theorem form_comparison (u : V) :
    (f.torus b).form (f.comparison b₀ b u) = (f.torus b₀).form u := by
  obtain ⟨w, rfl⟩ := (f.torus b₀).periodMap.surjective u
  rw [comparison_periodMap, f.form_periodMap_eq b b₀]

private theorem scalarAction_comparison (c : E) (u : V) :
    (f.torus b).scalarAction c (f.comparison b₀ b u) =
      f.comparison b₀ b ((f.torus b₀).scalarAction c u) := by
  obtain ⟨w, rfl⟩ := (f.torus b₀).periodMap.surjective u
  rw [comparison_periodMap, scalarAction_periodMap, scalarAction_periodMap, comparison_periodMap]

/-- The Riemann forms of the members agree through the periods: on `Eⁿ` both are the trace form of
`β_Y`, which spans. -/
private theorem riemannForm_periodMap (w w' : Φ → n → ℂ) :
    (f.torus b).form.riemannForm ((f.torus b).periodMap w) ((f.torus b).periodMap w') =
      (f.torus b₀).form.riemannForm ((f.torus b₀).periodMap w) ((f.torus b₀).periodMap w') := by
  rw [riemannForm_periodMap_eq_finsum, riemannForm_periodMap_eq_finsum, f.formMatrix_eq b b₀]

private theorem riemannForm_comparison (u v : V) :
    (f.torus b).form.riemannForm (f.comparison b₀ b u) (f.comparison b₀ b v) =
      (f.torus b₀).form.riemannForm u v := by
  obtain ⟨w, rfl⟩ := (f.torus b₀).periodMap.surjective u
  obtain ⟨w', rfl⟩ := (f.torus b₀).periodMap.surjective v
  rw [comparison_periodMap, comparison_periodMap, riemannForm_periodMap]

private theorem mem_latticeOver_iff {S : AddSubgroup (n → AdeleQuotient (𝓞 E) E)} (u : V) :
    u ∈ (f.torus b₀).latticeOver S ↔ f.comparison b₀ b u ∈ (f.torus b).latticeOver S := by
  simp only [mem_latticeOver]
  refine ⟨fun ⟨y, hy, hyu⟩ ↦ ⟨y, hy, by rw [← hyu, comparison_periodPoint]⟩,
    fun ⟨y, hy, hyu⟩ ↦ ⟨y, hy, (f.comparison b₀ b).injective ?_⟩⟩
  rw [comparison_periodPoint, hyu]

/-- The comparison map as a bijection between the lattices `Λ_Λ` of the two members. -/
private def latticeEquiv :
    (f.torus b₀).latticeOver D.lagrangian ≃ (f.torus b).latticeOver D.lagrangian :=
  (f.comparison b₀ b).toEquiv.subtypeEquiv (f.mem_latticeOver_iff b₀ b)

/-- The bijection `latticeEquiv` is the comparison map on the underlying vectors. -/
private theorem coe_latticeEquiv (m : (f.torus b₀).latticeOver D.lagrangian) :
    ((f.latticeEquiv b₀ b m : (f.torus b).latticeOver D.lagrangian) : V) = f.comparison b₀ b m :=
  rfl

/-- The factor of automorphy of the member at `b`, at the image of `m ∈ Λ_Λ(b₀)`, written with
the data of the member at `b₀`. -/
private theorem factor_latticeEquiv (m : (f.torus b₀).latticeOver D.lagrangian) (z : V) :
    ((f.torus b).appellHumbertData _ le_rfl).factor (f.latticeEquiv b₀ b m) z =
      ((f.torus b₀).appellHumbertData _ le_rfl).semichar m *
        exp ((f.torus b₀).form m z + (f.torus b₀).form m (f.comparison b₀ b m) / 2) := by
  rw [AppellHumbertData.factor_def, semichar_appellHumbertData_apply,
    semichar_appellHumbertData_apply, form_appellHumbertData, coe_latticeEquiv, form_comparison,
    scalarAction_comparison, riemannForm_comparison]

end AnalyticFamily

namespace AnalyticFamily

variable {D : PELData E Φ φ₀ n} {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup V] [NormedSpace ℂ V] (f : AnalyticFamily D P V) (b₀ : P)

/-! ### The deformed Poincaré series -/

/-- The term at `m ∈ Λ_Λ(b₀)` of the deformed Poincaré series of the member at `b`, written with
the data of the member at `b₀` and the comparison map. -/
private def deformedTerm (ξ : V →L[ℂ] ℂ) (b : P) (y : V)
    (m : (f.torus b₀).latticeOver D.lagrangian) : ℂ :=
  (((f.torus b₀).appellHumbertData _ le_rfl).semichar m : ℂ)⁻¹ *
    exp (-((f.torus b₀).form m y + (f.torus b₀).form m (f.comparison b₀ b m) / 2) +
      (((f.torus b₀).appellHumbertData _ le_rfl).complexBilinearPart
        (y + f.comparison b₀ b m) (y + f.comparison b₀ b m) / 2 + ξ (y + f.comparison b₀ b m)))

/-- The deformed Poincaré series `ϑ_b (y)`. -/
private def deformedSeries (ξ : V →L[ℂ] ℂ) (b : P) (y : V) : ℂ :=
  ∑' m, f.deformedTerm b₀ ξ b y m

/-- The deformed Poincaré series is the series `∑_l e_l (y)⁻¹ h (y + l)` over `Λ_Λ(b)` for the
datum of the member at `b`. -/
private theorem deformedSeries_eq_tsum (ξ : V →L[ℂ] ℂ) (b : P) (y : V) :
    f.deformedSeries b₀ ξ b y = ∑' l : (f.torus b).latticeOver D.lagrangian,
      (((f.torus b).appellHumbertData _ le_rfl).factor l y)⁻¹ *
        exp (((f.torus b₀).appellHumbertData _ le_rfl).complexBilinearPart (y + l) (y + l) / 2 +
          ξ (y + l)) := by
  rw [deformedSeries, ← (f.latticeEquiv b₀ b).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [factor_latticeEquiv, mul_inv, ← exp_neg, mul_assoc, ← exp_add, deformedTerm,
    coe_latticeEquiv]

/-- At `b₀` the deformed Poincaré series is the Poincaré series of the member at `b₀`. -/
private theorem deformedSeries_self (ξ : V →L[ℂ] ℂ) :
    f.deformedSeries b₀ ξ b₀ = ((f.torus b₀).appellHumbertData _ le_rfl).poincareSeries ξ := by
  funext y
  rw [deformedSeries, AppellHumbertData.poincareSeries_def]
  refine tsum_congr fun m ↦ ?_
  rw [deformedTerm, comparison_self, AppellHumbertData.factor_def, form_appellHumbertData,
    mul_inv, ← exp_neg, mul_assoc, ← exp_add]

/-- The comparison map as a continuous real linear map. -/
private def comparisonCLM (b : P) : V →L[ℝ] V :=
  have := (f.torus b₀).finiteDimensional
  LinearMap.toContinuousLinearMap (f.comparison b₀ b).toLinearMap

private theorem comparisonCLM_apply (b : P) (u : V) :
    f.comparisonCLM b₀ b u = f.comparison b₀ b u :=
  rfl

private theorem analyticAt_comparison {b : P} (hb : b ∈ f.domain) (u : V) :
    AnalyticAt ℂ (fun b' ↦ f.comparison b₀ b' u) b :=
  f.analyticAt_periodMap b hb _

private theorem differentiableAt_deformedTerm (ξ : V →L[ℂ] ℂ) {b : P} (hb : b ∈ f.domain) (y : V)
    (m : (f.torus b₀).latticeOver D.lagrangian) :
    DifferentiableAt ℂ (fun p : P × V ↦ f.deformedTerm b₀ ξ p.1 p.2 m) (b, y) := by
  have hQ : DifferentiableAt ℂ (fun p : P × V ↦ f.comparison b₀ p.1 m) (b, y) :=
    DifferentiableAt.comp (g := fun b' ↦ f.comparison b₀ b' m) (b, y)
      (f.analyticAt_comparison b₀ hb m).differentiableAt differentiableAt_fst
  unfold deformedTerm
  fun_prop

/-- **Analyticity of the deformed Poincaré series**: on a neighbourhood `U` of `b₀`, the series
`(b, y) ↦ ϑ_b (y)` is analytic at every `(b, y)`. -/
private theorem exists_analyticAt_deformedSeries [FiniteDimensional ℂ P] (hb₀ : b₀ ∈ f.domain)
    (ξ : V →L[ℂ] ℂ) : ∃ U ∈ 𝓝 b₀, ∀ b ∈ U, ∀ y : V,
      AnalyticAt ℂ (fun p : P × V ↦ f.deformedSeries b₀ ξ p.1 p.2) (b, y) := by
  have := (f.torus b₀).finiteDimensional
  have := (f.torus b₀).discreteTopology_latticeOver D.lagrangian_le_dualTorsion
  obtain ⟨c, hc, δ, hδ, hK⟩ :=
    ((f.torus b₀).isPositive_appellHumbertData le_rfl).exists_norm_semichar_inv_mul_exp_le ξ
  have hcont : ContinuousOn (f.comparisonCLM b₀) f.domain :=
    continuousOn_clm_apply.mpr fun u b hb ↦
      (f.analyticAt_comparison b₀ hb u).continuousAt.continuousWithinAt
  set U := f.domain ∩ f.comparisonCLM b₀ ⁻¹' ball 1 δ
  have hU : IsOpen U := hcont.isOpen_inter_preimage f.isOpen_domain isOpen_ball
  have hb₀U : b₀ ∈ U := ⟨hb₀, by
    have : f.comparisonCLM b₀ b₀ = 1 := by ext u; exact f.comparison_self b₀ u
    simp [this, hδ]⟩
  refine ⟨U, hU.mem_nhds hb₀U, fun b hb y ↦ ?_⟩
  obtain ⟨K, hK⟩ := hK (‖y‖ + 1)
  set W := U ×ˢ ball (0 : V) (‖y‖ + 1)
  have hW : IsOpen W := hU.prod isOpen_ball
  have hu : Summable fun m : (f.torus b₀).latticeOver D.lagrangian ↦
      K * Real.exp (-c * ‖(m : V)‖ ^ 2) := by
    have h := ZLattice.summable_exp_neg_mul_norm_add_sq
      ((f.torus b₀).latticeOver D.lagrangian) hc (0 : V)
    simp only [zero_add] at h
    exact h.mul_left K
  have htend := tendstoUniformlyOn_tsum hu (s := W)
    (f := fun m (p : P × V) ↦ f.deformedTerm b₀ ξ p.1 p.2 m) fun m p hp ↦ by
      rw [deformedTerm]
      simpa only [form_appellHumbertData, comparisonCLM_apply] using
        hK (f.comparisonCLM b₀ p.1) (mem_ball_iff_norm.mp hp.1.2).le p.2
          (mem_ball_zero_iff.mp hp.2).le m
  have hdiff : DifferentiableOn ℂ (fun p : P × V ↦ f.deformedSeries b₀ ξ p.1 p.2) W :=
    htend.differentiableOn (.of_forall fun s ↦ DifferentiableOn.fun_sum fun m _ p hp ↦
      (f.differentiableAt_deformedTerm b₀ ξ hp.1.1 p.2 m).differentiableWithinAt) hW
  exact hdiff.analyticAt_of_finiteDimensional (hW.mem_nhds ⟨hb, by simp⟩)

/-! ### Analytic theta coordinates -/

/-- The theta coordinate of the member at `b`, written with the data of the member at `b₀`: a
constant times `exp (-(B_{b₀} (a, z) + B_{b₀} (a, Q a) / 2)) ϑ (z + Q a)`, for `a` the point over
`t` of the member at `b₀`, if `ϑ` is a theta function of the member at `b` for `Λ_Λ`. -/
private theorem thetaCoord_eq {b : P} {ϑ : V → ℂ}
    (hϑ : ϑ ∈ ((f.torus b).appellHumbertData _ le_rfl).thetaSpace) (t : D.dualTorsion) (z : V) :
    (f.torus b).thetaCoord ϑ t z =
      (Circle.exp (π * (f.torus b₀).form.riemannForm ((f.torus b₀).liftPoint t)
        ((f.torus b₀).scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)
          ((f.torus b₀).liftPoint t))) : ℂ)⁻¹ *
        (exp (-((f.torus b₀).form ((f.torus b₀).liftPoint t) z +
          (f.torus b₀).form ((f.torus b₀).liftPoint t)
            (f.comparison b₀ b ((f.torus b₀).liftPoint t)) / 2)) *
          ϑ (z + f.comparison b₀ b ((f.torus b₀).liftPoint t))) := by
  obtain ⟨y, hy, hya⟩ := (f.torus b₀).exists_periodPoint_eq_liftPoint t
  rw [thetaCoord_eq_normalizedTranslate (thetaSpace_appellHumbertData_le le_rfl
    ((f.torus b).latticeOver_mono bot_le) hϑ) hy, ← hya, ← comparison_periodPoint,
    AppellHumbertData.normalizedTranslate_apply, Pi.smul_apply, smul_eq_mul,
    AppellHumbertData.twistedTranslate_apply, riemannForm_appellHumbertData,
    form_appellHumbertData, form_comparison, scalarAction_comparison, riemannForm_comparison]

/-- If `(b, y) ↦ ϑ_b (y)` is analytic at every `(b₀, y)` and `ϑ_b` is a theta function of the
member at `b` for `Λ_Λ` for `b` near `b₀`, then the theta coordinates `(b, z) ↦ θ_t (b, z)` of the
`ϑ_b` are analytic at every `(b₀, z)`. -/
private theorem analyticAt_thetaCoord_of_analyticAt (hb₀ : b₀ ∈ f.domain) {ϑ : P → V → ℂ}
    (hϑ : ∀ y : V, AnalyticAt ℂ (fun p : P × V ↦ ϑ p.1 p.2) (b₀, y))
    (hmem : ∀ᶠ b in 𝓝 b₀, ϑ b ∈ ((f.torus b).appellHumbertData _ le_rfl).thetaSpace)
    (t : D.dualTorsion) (z : V) :
    AnalyticAt ℂ (fun p : P × V ↦ (f.torus p.1).thetaCoord (ϑ p.1) t p.2) (b₀, z) := by
  have ha := f.analyticAt_comparison b₀ hb₀ ((f.torus b₀).liftPoint t)
  have hg : AnalyticAt ℂ (fun p : P × V ↦
      (p.1, p.2 + f.comparison b₀ p.1 ((f.torus b₀).liftPoint t))) (b₀, z) :=
    analyticAt_fst.prod (analyticAt_snd.add (ha.comp_of_eq analyticAt_fst rfl))
  have hshift : AnalyticAt ℂ (fun p : P × V ↦ ϑ p.1
      (p.2 + f.comparison b₀ p.1 ((f.torus b₀).liftPoint t))) (b₀, z) :=
    (hϑ (z + (f.torus b₀).liftPoint t)).comp_of_eq hg (by simp [comparison_self])
  set a := (f.torus b₀).liftPoint t
  set C : ℂ := (Circle.exp (π * (f.torus b₀).form.riemannForm a
    ((f.torus b₀).scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) a)) : ℂ)⁻¹
  have hexp : AnalyticAt ℂ (fun p : P × V ↦ exp (-((f.torus b₀).form a p.2 +
      (f.torus b₀).form a (f.comparison b₀ p.1 a) / 2))) (b₀, z) :=
    (((((f.torus b₀).form a).analyticAt _).comp analyticAt_snd).add
      ((((f.torus b₀).form a).analyticAt _).comp
        (ha.comp_of_eq analyticAt_fst rfl)).div_const).neg.cexp
  refine AnalyticAt.congr (f := fun p : P × V ↦ C * (exp (-((f.torus b₀).form a p.2 +
      (f.torus b₀).form a (f.comparison b₀ p.1 a) / 2)) * ϑ p.1 (p.2 + f.comparison b₀ p.1 a)))
    (analyticAt_const.mul (hexp.mul hshift)) ?_
  filter_upwards [(continuous_fst.tendsto (b₀, z)).eventually hmem] with p hp
  exact (f.thetaCoord_eq b₀ hp t p.2).symm

/-- **Analytic theta coordinates.** For an analytic family and `b₀` in its
domain, there are theta functions `ϑ_b` of the members `Y_b` for `Λ_Λ`, nonzero for `b` near `b₀`,
whose theta coordinates `(b, z) ↦ θ_t (b, z)` are analytic at `(b₀, z)` for every `t ∈ T` and
every `z`. See `TauCeti.PolarizedPeriodMap.AnalyticFamily.exists_mul_analyticAt_thetaCoord` for
the form with a factor `c (b)` in front of the theta coordinates of given generators. -/
theorem exists_analyticAt_thetaCoord [FiniteDimensional ℂ P] {b₀ : P} (hb₀ : b₀ ∈ f.domain) :
    ∃ ϑ : P → V → ℂ,
      (∀ᶠ b in 𝓝 b₀, ϑ b ∈ ((f.torus b).appellHumbertData _ le_rfl).thetaSpace ∧ ϑ b ≠ 0) ∧
      ∀ (t : D.dualTorsion) (z : V),
        AnalyticAt ℂ (fun p : P × V ↦ (f.torus p.1).thetaCoord (ϑ p.1) t p.2) (b₀, z) := by
  have := (f.torus b₀).finiteDimensional
  have := (f.torus b₀).discreteTopology_latticeOver D.lagrangian_le_dualTorsion
  have := (f.torus b₀).isZLattice_latticeOver D.lagrangian_le_dualTorsion
  set A := (f.torus b₀).appellHumbertData _ le_rfl
  obtain ⟨y₀, hy₀⟩ :=
    ((f.torus b₀).isPositive_appellHumbertData le_rfl).exists_poincareSeries_hermitianPart_ne_zero
  obtain ⟨U, hU, hϑ⟩ := f.exists_analyticAt_deformedSeries b₀ hb₀ (A.hermitianPart y₀)
  set ϑ := f.deformedSeries b₀ (A.hermitianPart y₀)
  have hslice {b : P} (hb : b ∈ U) (y : V) : AnalyticAt ℂ (ϑ b) y :=
    (hϑ b hb y).comp₂ analyticAt_const analyticAt_id
  have hne : ∀ᶠ b in 𝓝 b₀, ϑ b y₀ ≠ 0 := by
    refine ((hϑ b₀ (mem_of_mem_nhds hU) y₀).comp₂ analyticAt_id analyticAt_const).continuousAt
      |>.eventually_ne ?_
    simpa [ϑ, deformedSeries_self] using hy₀
  have hmem : ∀ᶠ b in 𝓝 b₀,
      ϑ b ∈ ((f.torus b).appellHumbertData _ le_rfl).thetaSpace ∧ ϑ b ≠ 0 := by
    filter_upwards [hU, hne] with b hb hb'
    refine ⟨(AppellHumbertData.mem_thetaSpace_iff _).mpr ⟨fun y ↦ (hslice hb y).differentiableAt,
      fun l y ↦ ?_⟩, fun h ↦ hb' (congrFun h y₀)⟩
    simp only [ϑ, deformedSeries_eq_tsum]
    exact AppellHumbertData.tsum_factor_inv_mul_add _
      (fun u ↦ exp (A.complexBilinearPart u u / 2 + A.hermitianPart y₀ u)) y l
  exact ⟨ϑ, hmem, fun t z ↦ f.analyticAt_thetaCoord_of_analyticAt b₀ hb₀
    (hϑ b₀ (mem_of_mem_nhds hU)) (hmem.mono fun _ h ↦ h.1) t z⟩

/-- **Analytic theta coordinates of given generators.** Let `γ_b` be nonzero
theta functions of the members `Y_b` for `Λ_Λ`, for `b` near `b₀`; as these theta functions form a
line (`TauCeti.PolarizedPeriodMap.finrank_thetaSpace_appellHumbertData_lagrangian`), `γ_b` is a
generator. Then there is a function `c` with `c (b) ≠ 0` near `b₀` such that
`(b, z) ↦ c (b) θ_t (γ_b) (z)` is analytic at `(b₀, z)` for every `t ∈ T` and every `z`. -/
theorem exists_mul_analyticAt_thetaCoord [FiniteDimensional ℂ P] {b₀ : P} (hb₀ : b₀ ∈ f.domain)
    {γ : P → V → ℂ} (hγ : ∀ᶠ b in 𝓝 b₀,
      γ b ∈ ((f.torus b).appellHumbertData _ le_rfl).thetaSpace ∧ γ b ≠ 0) :
    ∃ c : P → ℂ, (∀ᶠ b in 𝓝 b₀, c b ≠ 0) ∧ ∀ (t : D.dualTorsion) (z : V),
      AnalyticAt ℂ (fun p : P × V ↦ c p.1 * (f.torus p.1).thetaCoord (γ p.1) t p.2) (b₀, z) := by
  obtain ⟨ϑ, hϑ, han⟩ := f.exists_analyticAt_thetaCoord hb₀
  -- Where `γ b` and `ϑ b` lie in the line of theta functions and `γ b ≠ 0`, `ϑ b = c b • γ b`.
  have hex (b : P) : ∃ c : ℂ, (γ b ∈ ((f.torus b).appellHumbertData _ le_rfl).thetaSpace ∧
      γ b ≠ 0 ∧ ϑ b ∈ ((f.torus b).appellHumbertData _ le_rfl).thetaSpace) → c • γ b = ϑ b := by
    by_cases h : γ b ∈ ((f.torus b).appellHumbertData _ le_rfl).thetaSpace ∧
        γ b ≠ 0 ∧ ϑ b ∈ ((f.torus b).appellHumbertData _ le_rfl).thetaSpace
    · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨γ b, h.1⟩ : _)
        (by simpa [Subtype.ext_iff] using h.2.1)).mp
          ((f.torus b).finrank_thetaSpace_appellHumbertData_lagrangian) ⟨ϑ b, h.2.2⟩
      exact ⟨c, fun _ ↦ congrArg Subtype.val hc⟩
    · exact ⟨1, fun h' ↦ absurd h' h⟩
  choose c hc using hex
  have heq : ∀ᶠ b in 𝓝 b₀, c b • γ b = ϑ b := by
    filter_upwards [hγ, hϑ] with b h₁ h₂
    exact hc b ⟨h₁.1, h₁.2, h₂.1⟩
  refine ⟨c, ?_, fun t z ↦ (han t z).congr ?_⟩
  · filter_upwards [heq, hϑ] with b h₁ h₂ hc₀
    exact h₂.2 (by rw [← h₁, hc₀, zero_smul])
  · filter_upwards [(continuous_fst.tendsto (b₀, z)).eventually heq] with p hp
    rw [← hp, thetaCoord_smul, Pi.smul_apply, smul_eq_mul]

end AnalyticFamily

namespace AnalyticFamily

variable {D : PELData E Φ φ₀ n} {m V : Type*} [Fintype m] [NormedAddCommGroup V]
  [NormedSpace ℂ V]

open Matrix

variable (f : AnalyticFamily D (m → ℂ) V) {e : (n → ℂ) ≃ₗ[ℂ] ℂ × (m → ℂ)} {ι : Type*}

open scoped ComplexOrder in
/-- **Every moduli point with the frame of a ball family and `H J` positive definite is a point of
the family.** Let `f` be an analytic family with parameters in `ℂᵐ` whose domain contains the
positive ball of a Hermitian `H` for coordinates `e`, with `H` nonpositive at the conjugates of the
vectors of the hyperplane `e⁻¹ (0 × ℂᵐ)`, and whose matrix at `b` in the ball is `J_b = -R_b` for
the reflection `R_b` in `star (e⁻¹ (1, b))`. Then a moduli point `a` with the frame of `f` and
`H J_a` positive definite is the point of `f` for the marked vectors `p` at some parameter `(b, ζ)`
with `b` in the domain. For `H = φ₀(β_Y)` and a CM type with a second embedding the positivity of
`H J_a` is automatic: see `exists_point_eq_of_ne`. -/
theorem exists_point_eq {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hneg : ∀ d : m → ℂ, RCLike.re (e.symm (0, d) ⬝ᵥ H *ᵥ star (e.symm (0, d))) ≤ 0)
    (hU : H.positiveBall e ⊆ f.domain)
    (hℓ : ∀ b ∈ H.positiveBall e, f.reflection b =
      -((unitaryGroupOf.reflection hH (star (e.symm (1, b))) : GL n ℂ) : Matrix n n ℂ))
    (p : ι → Φ → n → ℂ) (a : ModuliPoint Φ φ₀ n ι) (ha : a.frame = f.frame)
    (hJ : (H * a.reflection).PosDef) :
    ∃ q ∈ f.domain ×ˢ Set.univ, f.point p q = a := by
  obtain ⟨u, hu, hJu⟩ := a.isNegReflection.exists_eq_neg_val_reflection hH hJ
  -- the line of `star u` is `e⁻¹ (1, b)` for some `b` in the ball
  obtain ⟨b, hb, c, hc, hbc⟩ := exists_mem_positiveBall_symm_eq_smul hneg (x := star u)
    (by simpa using (Complex.pos_iff.mp hu).1)
  refine ⟨(b, fun i ↦ (f.torus b).periodMap (a.markedPoint i - p i)), ⟨hU hb, trivial⟩, ?_⟩
  ext1
  · rw [point_frame, ha]
  · rw [point_reflection, hℓ b hb, hJu, hbc, star_smul, star_star,
      unitaryGroupOf.reflection_smul hH u (star_ne_zero.2 hc)]
  · funext i
    simp

/-- **Every moduli point with the frame of a ball family is a point of the family**, for a CM type
with an embedding `φ₁ ≠ φ₀`. Let the domain of `f` contain the positive ball of `H = φ₀(β_Y)`, let
`H` be nonpositive at the conjugates of the vectors of the hyperplane `e⁻¹ (0 × ℂᵐ)`, and let the
matrix at `b` in the ball be `J_b = -R_b` for the reflection `R_b` in `star (e⁻¹ (1, b))`. A frame
determines its matrix up to sign, and positivity at `φ₁` fixes the sign, so `exists_point_eq`
applies to every moduli point with the frame of `f`. -/
theorem exists_point_eq_of_ne {φ₁ : Φ} (hφ₁ : φ₁ ≠ φ₀)
    (hneg : ∀ d : m → ℂ,
      RCLike.re (e.symm (0, d) ⬝ᵥ f.betaY.map φ₀ *ᵥ star (e.symm (0, d))) ≤ 0)
    (hU : (f.betaY.map φ₀).positiveBall e ⊆ f.domain)
    (hℓ : ∀ b ∈ (f.betaY.map φ₀).positiveBall e, f.reflection b =
      -((unitaryGroupOf.reflection (f.isFrameFor_betaY.isHermitian.map (φ₀ : E →+* ℂ)
        (IsCMField.complexEmbedding_complexConj E φ₀)) (star (e.symm (1, b))) : GL n ℂ) :
          Matrix n n ℂ))
    (p : ι → Φ → n → ℂ) (a : ModuliPoint Φ φ₀ n ι) (ha : a.frame = f.frame) :
    ∃ q ∈ f.domain ×ˢ Set.univ, f.point p q = a := by
  obtain ⟨β, hβ, hβ₀, hβφ⟩ := isSignedFrame_iff.1 a.isSignedFrame
  have hY := (f.torus 0).posDef_map_neg_formMatrix hφ₁
  rw [← f.betaY_eq] at hY
  -- `β` and `β_Y` have the same frame and are both positive definite at `φ₁`
  obtain rfl : β = f.betaY := f.isFrameFor_betaY.eq_of_posDef (ha ▸ hβ) (φ := φ₁) (J := 1)
    (by rwa [Matrix.mul_one]) (by simpa using hβφ φ₁ hφ₁)
  exact f.exists_point_eq _ hneg hU hℓ p a ha hβ₀

end AnalyticFamily

end TauCeti.PolarizedPeriodMap
