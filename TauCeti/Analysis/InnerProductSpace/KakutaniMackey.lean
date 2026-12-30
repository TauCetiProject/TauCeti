/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import TauCeti.Analysis.InnerProductSpace.Variational.EnergySpace
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.Ring.Hom
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Operator.HyperplanePreserving
import TauCeti.LinearAlgebra.LinearIndependent.Sequence
import TauCeti.LinearAlgebra.Projectivization.FundamentalTheorem
import TauCeti.LinearAlgebra.QuadraticForm.Complex
import TauCeti.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Reflexive
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.Topology.Algebra.Module.ClosedSubmodule

/-!
# The Kakutani–Mackey Hilbertization theorems

Let `B` be a Banach space over `ℝ` or `ℂ`, and suppose `perp` is an order-reversing involution on
the lattice `ClosedSubmodule 𝕜 B` of closed subspaces of `B` with trivial intersections
`X ∩ perp X = {0}`. This file proves that `perp` is the orthogonal complement of a complete
inner-product structure on `B` whose norm is equivalent to the given one:

* `TauCeti.kakutaniMackey_complex`: the complex theorem, for any infinite-dimensional complex
  Banach space `B`.
* `TauCeti.kakutaniMackey_real`: the real theorem, for any real Banach space `B` with
  `3 ≤ Module.rank ℝ B` (finite- or infinite-dimensional).
* `TauCeti.exists_orthocomplementation_not_inner_fin_two`: sharpness of the rank hypothesis in
  the real case — `ℝ²` carries an order-reversing involution with trivial intersections that is
  not induced by any inner product.

The proof also exports the two reusable pieces of the polarity argument:

* `TauCeti.image_eq_orthogonalBilin_perp`: if a surjective semilinear map `S : B →ₛₗ[σ] B*`
  satisfies `S x y = 0 ↔ y ∈ perp (𝕜 ∙ x)`, then `S '' X = (perp X)⁰` for every closed subspace
  `X`.
* `TauCeti.sqrt_re_apply_self_le_mul_norm`, `TauCeti.norm_apply_le_sqrt_opNorm_mul_sqrt_re`,
  `TauCeti.norm_le_opNorm_mul_sqrt_opNorm_mul_sqrt_re`, and
  `TauCeti.coerciveHermitianFormOfLeftInverse`: the equivalent-norm estimates with constants
  `√‖S‖` and `‖T‖ * √‖S‖` for a positive Hermitian operator `S : B →L⋆[𝕜] B*` with a continuous
  conjugate-linear left inverse `T : B* →L⋆[𝕜] B`, packaging `S` as a
  `TauCeti.CoerciveHermitianForm 𝕜 B`.

## Proof outline

The map sending a line `𝕜 ∙ x` to the line `((𝕜 ∙ x)⊥)⁰` in the continuous dual `B*` is a
line-preserving bijection `ℙ 𝕜 B ≃ ℙ 𝕜 B*`. By the fundamental theorem of projective geometry
(`Projectivization.PreservesLines.exists_map_eq`), it is induced by a bijective `σ`-semilinear
map `S : B →ₛₗ[σ] B*` satisfying `S x y = 0 ↔ y ∈ perp (𝕜 ∙ x)`. By
`TauCeti.image_eq_orthogonalBilin_perp`, `S` maps every closed hyperplane onto a closed
hyperplane, so the automatic-continuity lemmas in
`TauCeti.Analysis.Normed.Operator.HyperplanePreserving` show that `S` and `S⁻¹` are bounded, with
`σ = id` over `ℝ` and `σ ∈ {id, conj}` over `ℂ`. The polarity makes `(x, y) ↦ S x y` reflexive
and anisotropic. Over `ℂ`, `σ = id` is ruled out because any symmetric or alternating complex
bilinear form in dimension at least two has a nonzero isotropic vector. The Birkhoff–von Neumann
reflexive-form lemmas (`TauCeti.LinearAlgebra.SesquilinearForm.Reflexive`) rescale `S` to be
Hermitian, connectedness of the unit sphere makes its diagonal have constant sign, and the
equivalent-norm estimates produce the desired Hilbert space as the energy space of `±S`.

## References

* S. Kakutani, G. W. Mackey, *Two characterizations of real Hilbert space*, Ann. of Math. 45
  (1944), 50–58 (Theorems 1 and 2).
* S. Kakutani, G. W. Mackey, *Ring and lattice characterizations of complex Hilbert space*,
  Bull. Amer. Math. Soc. 52 (1946), 727–733.
* M. Pankov, *Wigner-type theorems for Hilbert Grassmannians*, London Mathematical Society
  Lecture Note Series 460, Cambridge University Press, 2020 (Theorem 3.16).
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization

universe u

namespace TauCeti

/-! ### Equivalent-norm estimates for a positive Hermitian dual map -/

section NormEstimates

variable {𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  {S : B →L⋆[𝕜] StrongDual 𝕜 B}

/-- The Hilbert seminorm `√(re (S x x))` of a positive Hermitian map `S : B →L⋆[𝕜] B*` is
bounded above by `√‖S‖ * ‖x‖`. -/
theorem sqrt_re_apply_self_le_mul_norm (x : B) :
    √(RCLike.re (S x x)) ≤ √‖S‖ * ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul' _ (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc RCLike.re (S x x) ≤ ‖S x x‖ := RCLike.re_le_norm _
    _ ≤ ‖S x‖ * ‖x‖ := (S x).le_opNorm x
    _ ≤ (‖S‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (S.le_opNorm x) (norm_nonneg x)
    _ = ‖S‖ * ‖x‖ ^ 2 := by ring

/-- Cauchy–Schwarz bound for a positive Hermitian map `S : B →L⋆[𝕜] B*`:
`‖S x‖ ≤ √‖S‖ * √(re (S x x))`. -/
theorem norm_apply_le_sqrt_opNorm_mul_sqrt_re (hS : ∀ x y, S x y = star (S y x))
    (hpos : ∀ x, 0 ≤ RCLike.re (S x x)) (x : B) :
    ‖S x‖ ≤ √‖S‖ * √(RCLike.re (S x x)) := by
  let core : PreInnerProductSpace.Core 𝕜 B :=
    { inner u v := S u v
      conj_inner_symm u v := by rw [starRingEnd_apply, ← hS]
      re_inner_nonneg := hpos
      add_left u v w := by simp
      smul_left u v r := by simp }
  refine ContinuousLinearMap.opNorm_le_bound (S x)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) fun y ↦ ?_
  have hcs : ‖S x y‖ ≤ √(RCLike.re (S x x)) * √(RCLike.re (S y y)) := by
    have hmul : ‖S x y‖ * ‖S y x‖ ≤ RCLike.re (S x x) * RCLike.re (S y y) :=
      @InnerProductSpace.Core.inner_mul_inner_self_le 𝕜 B _ _ _ core x y
    have hsymm : ‖S y x‖ = ‖S x y‖ := by rw [hS y x, norm_star]
    rw [hsymm, ← sq] at hmul
    rw [← Real.sqrt_mul (hpos x)]
    exact Real.le_sqrt_of_sq_le hmul
  calc ‖S x y‖ ≤ √(RCLike.re (S x x)) * √(RCLike.re (S y y)) := hcs
    _ ≤ √(RCLike.re (S x x)) * (√‖S‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (sqrt_re_apply_self_le_mul_norm y) (Real.sqrt_nonneg _)
    _ = √‖S‖ * √(RCLike.re (S x x)) * ‖y‖ := by ring

/-- Lower norm estimate for a positive Hermitian map `S : B →L⋆[𝕜] B*` with a continuous
conjugate-linear left inverse `T : B* →L⋆[𝕜] B`:
`‖x‖ ≤ ‖T‖ * √‖S‖ * √(re (S x x))`. -/
theorem norm_le_opNorm_mul_sqrt_opNorm_mul_sqrt_re (hS : ∀ x y, S x y = star (S y x))
    (hpos : ∀ x, 0 ≤ RCLike.re (S x x)) {T : StrongDual 𝕜 B →L⋆[𝕜] B}
    (hTS : ∀ x, T (S x) = x) (x : B) :
    ‖x‖ ≤ ‖T‖ * √‖S‖ * √(RCLike.re (S x x)) :=
  calc ‖x‖ = ‖T (S x)‖ := by rw [hTS]
    _ ≤ ‖T‖ * ‖S x‖ := T.le_opNorm (S x)
    _ ≤ ‖T‖ * (√‖S‖ * √(RCLike.re (S x x))) :=
        mul_le_mul_of_nonneg_left (norm_apply_le_sqrt_opNorm_mul_sqrt_re hS hpos x)
          (norm_nonneg T)
    _ = ‖T‖ * √‖S‖ * √(RCLike.re (S x x)) := by ring

/-- A positive Hermitian map `S : B →L⋆[𝕜] B*` with a continuous conjugate-linear left inverse
`T : B* →L⋆[𝕜] B` is coercive, hence defines a `CoerciveHermitianForm 𝕜 B`. -/
noncomputable def coerciveHermitianFormOfLeftInverse (S : B →L⋆[𝕜] StrongDual 𝕜 B)
    (hS : ∀ x y, S x y = star (S y x)) (hpos : ∀ x, 0 ≤ RCLike.re (S x x))
    (T : StrongDual 𝕜 B →L⋆[𝕜] B) (hTS : ∀ x, T (S x) = x) :
    CoerciveHermitianForm 𝕜 B where
  form := S
  form_apply_eq_star := hS
  exists_coercive := by
    by_cases hsub : Subsingleton B
    · exact ⟨1, one_pos, fun u ↦ by rw [Subsingleton.elim u 0]; simp⟩
    have : Nontrivial B := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : B)
    have hlow (u : B) := norm_le_opNorm_mul_sqrt_opNorm_mul_sqrt_re hS hpos hTS u
    have hKpos : 0 < ‖T‖ * √‖S‖ := by
      have h0 : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
      have h1 := hlow u₀
      by_contra hK
      push Not at hK
      have hK0 : ‖T‖ * √‖S‖ = 0 :=
        le_antisymm hK (mul_nonneg (norm_nonneg T) (Real.sqrt_nonneg _))
      rw [hK0, zero_mul] at h1
      linarith
    refine ⟨((‖T‖ * √‖S‖) ^ 2)⁻¹, by positivity, fun u ↦ ?_⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    have hsq := pow_le_pow_left₀ (norm_nonneg u) (hlow u) 2
    rwa [mul_pow, Real.sq_sqrt (hpos u)] at hsq

@[simp]
theorem coerciveHermitianFormOfLeftInverse_form (S : B →L⋆[𝕜] StrongDual 𝕜 B)
    (hS : ∀ x y, S x y = star (S y x)) (hpos : ∀ x, 0 ≤ RCLike.re (S x x))
    (T : StrongDual 𝕜 B →L⋆[𝕜] B) (hTS : ∀ x, T (S x) = x) :
    (coerciveHermitianFormOfLeftInverse S hS hpos T hTS).form = S :=
  (rfl)

end NormEstimates

/-! ### Constant sign on the unit sphere -/

private lemma exists_sign_forall_re_apply_self_pos {𝕜 B : Type*} [RCLike 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    (hrank : 1 < Module.rank ℝ B) {S : B →L⋆[𝕜] StrongDual 𝕜 B}
    (hS : ∀ x y, S x y = star (S y x)) (hdef : ∀ x, x ≠ 0 → S x x ≠ 0) :
    (∀ x, x ≠ 0 → 0 < RCLike.re (S x x)) ∨ (∀ x, x ≠ 0 → 0 < RCLike.re ((-S) x x)) := by
  let φ : B → ℝ := fun x ↦ RCLike.re (S x x)
  have hφ_cont : Continuous φ := RCLike.continuous_re.comp (S.continuous.clm_apply continuous_id)
  have hφ_ne {x : B} (hx : x ≠ 0) : φ x ≠ 0 := fun h0 ↦ hdef x hx <| by
    have him : RCLike.im (S x x) = 0 := by
      have := congrArg RCLike.im (hS x x); simp only [RCLike.star_def, RCLike.conj_im] at this
      linarith
    exact RCLike.ext (by simpa [φ] using h0) (by simpa using him)
  have hconn := isConnected_sphere hrank (0 : B) zero_le_one
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have hscale (x : B) (r : ℝ) : φ (r • x) = r ^ 2 * φ x := by
    have h1 : S (r • x) = (r : 𝕜) • S x := by
      rw [show r • x = (r : 𝕜) • x by rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul],
        map_smulₛₗ, RCLike.conj_ofReal]
    have h2 : S (r • x) (r • x) = ((r ^ 2 : ℝ) : 𝕜) * S x x := by
      rw [h1, show ((r : 𝕜) • S x) (r • x) = (r : 𝕜) * S x (r • x) from rfl,
        ← algebraMap_smul 𝕜 r x, map_smul, smul_eq_mul]
      simp [RCLike.algebraMap_eq_ofReal, pow_two, mul_assoc]
    simp only [φ, h2, RCLike.re_ofReal_mul]
  have hsign (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (hpos₀ : 0 < ε * φ x₀) (x : B) (hx : x ≠ 0) :
      0 < ε * φ x := by
    have hxu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : B) 1 := by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hu : 0 < ε * φ (‖x‖⁻¹ • x) := by
      by_contra hle; push Not at hle
      obtain ⟨z, hz, hz0⟩ := hconn.isPreconnected.intermediate_value hxu hx₀
        (continuous_const.mul hφ_cont).continuousOn ⟨hle, hpos₀.le⟩
      exact hφ_ne (by intro h; simp [h] at hz)
        ((mul_eq_zero.mp hz0).resolve_left (by rcases hε with rfl | rfl <;> norm_num))
    rw [show ε * φ (‖x‖⁻¹ • x) = (‖x‖⁻¹) ^ 2 * (ε * φ x) by rw [hscale]; ring] at hu
    exact pos_of_mul_pos_right hu (by positivity)
  by_cases h0 : 0 < φ x₀
  · exact Or.inl fun x hx ↦ by simpa using hsign 1 (Or.inl rfl) (by linarith) x hx
  · have hlt := lt_of_le_of_ne (not_lt.mp h0) (hφ_ne (by intro h; simp [h] at hx₀))
    exact Or.inr fun x hx ↦ by simpa [φ] using hsign (-1) (Or.inr rfl) (by linarith) x hx

/-! ### Polarity, collineation, and the image formula -/

section Polarity

variable {𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B] [NormedSpace 𝕜 B]

variable (𝕜) in
private def closedLine (x : B) : ClosedSubmodule 𝕜 B :=
  ⟨𝕜 ∙ x, Submodule.isClosed_of_finiteDimensional _⟩

variable (𝕜) in
private def closedPair (x y : B) : ClosedSubmodule 𝕜 B :=
  ⟨Submodule.span 𝕜 {x, y}, by
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({x, y} : Set B)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
    exact Submodule.isClosed_of_finiteDimensional _⟩

variable (𝕜) in
private def closedKer (f : StrongDual 𝕜 B) : ClosedSubmodule 𝕜 B :=
  (⊥ : ClosedSubmodule 𝕜 𝕜).comap f

private lemma mem_closedLine_iff {x y : B} : y ∈ closedLine 𝕜 x ↔ y ∈ 𝕜 ∙ x := Iff.rfl

private lemma mem_closedKer_iff {f : StrongDual 𝕜 B} {x : B} : x ∈ closedKer 𝕜 f ↔ f x = 0 :=
  Iff.rfl

private lemma closedLine_le_iff {x : B} {X : ClosedSubmodule 𝕜 B} :
    closedLine 𝕜 x ≤ X ↔ x ∈ X := by
  rw [← ClosedSubmodule.toSubmodule_le_toSubmodule]
  exact Submodule.span_singleton_le_iff_mem x X.toSubmodule

private lemma closedLine_eq_of_mem_of_ne_zero {x y : B} (hy : y ∈ closedLine 𝕜 x) (hy0 : y ≠ 0) :
    closedLine 𝕜 y = closedLine 𝕜 x :=
  ClosedSubmodule.toSubmodule_injective (Submodule.span_singleton_eq_of_mem_of_ne_zero hy hy0)

private lemma closedPair_eq_sup (x y : B) : closedPair 𝕜 x y = closedLine 𝕜 x ⊔ closedLine 𝕜 y := by
  apply le_antisymm
  · intro z hz
    have hle : Submodule.span 𝕜 {x, y} ≤ (closedLine 𝕜 x ⊔ closedLine 𝕜 y).toSubmodule :=
      Submodule.span_le.mpr (Set.pair_subset
        ((le_sup_left : closedLine 𝕜 x ≤ closedLine 𝕜 x ⊔ closedLine 𝕜 y)
          (Submodule.mem_span_singleton_self x))
        ((le_sup_right : closedLine 𝕜 y ≤ closedLine 𝕜 x ⊔ closedLine 𝕜 y)
          (Submodule.mem_span_singleton_self y)))
    exact hle hz
  · refine sup_le (closedLine_le_iff.mpr ?_) (closedLine_le_iff.mpr ?_)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)

/-- **Polarity image formula.** If `perp` is an order-reversing involution on the closed subspaces
of `B` and `S : B →ₛₗ[σ] B*` is a surjective semilinear map satisfying
`S x y = 0 ↔ y ∈ perp (𝕜 ∙ x)`, then `S` maps every closed subspace `X` onto the continuous
annihilator `(perp X)⁰`. -/
theorem image_eq_orthogonalBilin_perp {perp : ClosedSubmodule 𝕜 B → ClosedSubmodule 𝕜 B}
    (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X) (hinv : ∀ X, perp (perp X) = X)
    {σ : 𝕜 →+* 𝕜} {S : B →ₛₗ[σ] StrongDual 𝕜 B} (hSsurj : Function.Surjective S)
    (hSker : ∀ x y, S x y = 0 ↔ y ∈ perp ⟨𝕜 ∙ x, Submodule.isClosed_of_finiteDimensional _⟩)
    (X : ClosedSubmodule 𝕜 B) :
    S '' (X : Set B) =
      ((perp X).toSubmodule.orthogonalBilin (topDualPairing 𝕜 B).flip : Set (StrongDual 𝕜 B)) := by
  ext f
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine Submodule.mem_orthogonalBilin.mpr fun y hy ↦ ?_
    refine (hSker x y).mpr (hanti ⟨𝕜 ∙ x, Submodule.isClosed_of_finiteDimensional _⟩ X ?_ hy)
    exact closedLine_le_iff.mpr hx
  · intro hf
    obtain ⟨x, rfl⟩ := hSsurj f
    have hle : perp X ≤ perp (closedLine 𝕜 x) := fun y hy ↦
      (hSker x y).mp (Submodule.mem_orthogonalBilin.mp hf y hy)
    have hle' : closedLine 𝕜 x ≤ X := by
      rw [← hinv (closedLine 𝕜 x), ← hinv X]
      exact hanti _ _ hle
    exact ⟨x, closedLine_le_iff.mp hle', rfl⟩

variable {perp : ClosedSubmodule 𝕜 B → ClosedSubmodule 𝕜 B}

private lemma perp_le_perp_iff (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) {X Y : ClosedSubmodule 𝕜 B} :
    perp X ≤ perp Y ↔ Y ≤ X :=
  ⟨fun h ↦ by simpa [hinv] using hanti _ _ h, fun h ↦ hanti _ _ h⟩

private lemma le_perp_iff (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) {X Y : ClosedSubmodule 𝕜 B} :
    X ≤ perp Y ↔ Y ≤ perp X :=
  ⟨fun h ↦ by simpa [hinv] using hanti _ _ h, fun h ↦ by simpa [hinv] using hanti _ _ h⟩

private lemma perp_bot (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) : perp ⊥ = ⊤ :=
  eq_top_iff.mpr (by rw [← hinv ⊤]; exact hanti ⊥ (perp ⊤) bot_le)

private lemma perp_top (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) : perp ⊤ = ⊥ :=
  eq_bot_iff.mpr (by rw [← hinv ⊥]; exact hanti (perp ⊥) ⊤ le_top)

private lemma perp_closedPair (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (x y : B) :
    perp (closedPair 𝕜 x y) = perp (closedLine 𝕜 x) ⊓ perp (closedLine 𝕜 y) := by
  apply le_antisymm
  · rw [closedPair_eq_sup]
    exact le_inf (hanti _ _ le_sup_left) (hanti _ _ le_sup_right)
  · rw [le_perp_iff hanti hinv, closedPair_eq_sup]
    exact sup_le ((le_perp_iff hanti hinv).mp inf_le_left)
      ((le_perp_iff hanti hinv).mp inf_le_right)

private lemma exists_ne_zero_perp_closedKer (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0)
    {f : StrongDual 𝕜 B} (hf : f ≠ 0) :
    ∃ x : B, x ≠ 0 ∧ perp (closedKer 𝕜 f) = closedLine 𝕜 x := by
  have hne : perp (closedKer 𝕜 f) ≠ ⊥ := fun h ↦ hf <| by
    have htop : closedKer 𝕜 f = ⊤ := by
      rw [← hinv (closedKer 𝕜 f), h, perp_bot hanti hinv]
    ext y
    exact mem_closedKer_iff.mp (htop.symm ▸ ClosedSubmodule.mem_top)
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ perp (closedKer 𝕜 f), x ≠ 0 := by
    by_contra! h
    exact hne (eq_bot_iff.mpr fun v hv ↦ h v hv)
  have hfx : f x ≠ 0 := fun h0 ↦ hx0 (hdisj (closedKer 𝕜 f) x h0 hx)
  refine ⟨x, hx0, le_antisymm (fun y hy ↦ ?_) (closedLine_le_iff.mpr hx)⟩
  have hw_ker : y - (f y / f x) • x ∈ closedKer 𝕜 f := by
    rw [mem_closedKer_iff, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfx, sub_self]
  have hw_perp : y - (f y / f x) • x ∈ perp (closedKer 𝕜 f) :=
    sub_mem hy (Submodule.smul_mem _ _ hx)
  rw [sub_eq_zero.mp (hdisj _ _ hw_ker hw_perp)]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)

private lemma exists_dual_ker_eq_perp_line (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0)
    {x : B} (hx0 : x ≠ 0) :
    ∃ f : StrongDual 𝕜 B, f ≠ 0 ∧ perp (closedLine 𝕜 x) = closedKer 𝕜 f := by
  have hne : perp (closedLine 𝕜 x) ≠ ⊤ := fun h ↦ hx0 <| by
    have hbot : closedLine 𝕜 x = ⊥ := by
      rw [← hinv (closedLine 𝕜 x), h, perp_top hanti hinv]
    have hxmem : x ∈ closedLine 𝕜 x := Submodule.mem_span_singleton_self x
    rw [hbot] at hxmem
    exact ClosedSubmodule.mem_bot.mp hxmem
  obtain ⟨w, hw⟩ : ∃ w : B, w ∉ perp (closedLine 𝕜 x) := by
    by_contra! h; exact hne (eq_top_iff.mpr fun w _ ↦ h w)
  have hw' : w ∉ (perp (closedLine 𝕜 x)).toSubmodule.topologicalClosure := by
    rwa [(perp (closedLine 𝕜 x)).isClosed.submodule_topologicalClosure_eq]
  rw [Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero] at hw'
  push Not at hw'
  obtain ⟨f, hfv, hfw⟩ := hw'
  have hf : f ≠ 0 := fun h ↦ hfw (by simp [h])
  have hle : perp (closedLine 𝕜 x) ≤ closedKer 𝕜 f := fun y hy ↦ hfv y hy
  obtain ⟨z, hz0, hz⟩ := exists_ne_zero_perp_closedKer hanti hinv hdisj hf
  have hzx : closedLine 𝕜 z = closedLine 𝕜 x := by
    refine closedLine_eq_of_mem_of_ne_zero ?_ hz0
    rw [← hinv (closedLine 𝕜 x)]
    exact (hz ▸ hanti _ _ hle) (Submodule.mem_span_singleton_self z)
  exact ⟨f, hf, by rw [← hzx, ← hz, hinv]⟩

private noncomputable def polarityMap (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0)
    (x : ℙ 𝕜 B) : ℙ 𝕜 (StrongDual 𝕜 B) :=
  let h := exists_dual_ker_eq_perp_line hanti hinv hdisj x.rep_ne_zero
  Projectivization.mk 𝕜 h.choose h.choose_spec.1

private lemma polarityMap_ker (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0)
    (x : ℙ 𝕜 B) :
    perp (closedLine 𝕜 x.rep) = closedKer 𝕜 (polarityMap hanti hinv hdisj x).rep := by
  let h := exists_dual_ker_eq_perp_line hanti hinv hdisj x.rep_ne_zero
  let κx := polarityMap hanti hinv hdisj x
  have hspan : 𝕜 ∙ κx.rep = 𝕜 ∙ h.choose :=
    (Projectivization.submodule_eq κx).symm.trans
      (Projectivization.submodule_mk h.choose h.choose_spec.1)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_span_singleton_self _)
  have hc0 : c ≠ 0 := by rintro rfl; exact κx.rep_ne_zero (by simpa using hc.symm)
  rw [h.choose_spec.2]
  apply ClosedSubmodule.toSubmodule_injective
  ext y
  rw [ClosedSubmodule.mem_toSubmodule_iff, ClosedSubmodule.mem_toSubmodule_iff,
    mem_closedKer_iff, mem_closedKer_iff, ← hc]
  simp [mul_eq_zero, hc0]

private lemma rep_mem_closedLine_mk {x : B} (hx : x ≠ 0) :
    (Projectivization.mk 𝕜 x hx).rep ∈ closedLine 𝕜 x := by
  let p := Projectivization.mk 𝕜 x hx
  have hp : p.rep ∈ p.submodule :=
    Projectivization.submodule_eq p ▸ Submodule.mem_span_singleton_self _
  rwa [Projectivization.submodule_mk] at hp

private lemma polarityMap_surjective (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0) :
    Function.Surjective (polarityMap hanti hinv hdisj) := fun q ↦ by
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_perp_closedKer hanti hinv hdisj q.rep_ne_zero
  let p : ℙ 𝕜 B := Projectivization.mk 𝕜 x hx0
  have hp : closedLine 𝕜 p.rep = closedLine 𝕜 x :=
    closedLine_eq_of_mem_of_ne_zero (rep_mem_closedLine_mk hx0) p.rep_ne_zero
  have hker : closedKer 𝕜 (polarityMap hanti hinv hdisj p).rep = closedKer 𝕜 q.rep := by
    rw [← polarityMap_ker hanti hinv hdisj p, hp, ← hx, hinv]
  have hdual_eq (f : StrongDual 𝕜 B) :
      ((closedKer 𝕜 f).toSubmodule).orthogonalBilin (topDualPairing 𝕜 B).flip = 𝕜 ∙ f := by
    have : (𝕜 ∙ f).orthogonalBilin (topDualPairing 𝕜 B) = (closedKer 𝕜 f).toSubmodule := by
      ext y
      simp only [Submodule.mem_orthogonalBilin, topDualPairing_apply,
        Submodule.mem_span_singleton, forall_exists_index, forall_apply_eq_imp_iff]
      exact ⟨fun h ↦ by simpa [mem_closedKer_iff] using h 1,
        fun h c ↦ by simp [mem_closedKer_iff.mp h]⟩
    rw [← this]
    exact Submodule.orthogonalBilin_orthogonalBilin_topDualPairing_flip_eq_of_finiteDimensional _
  refine ⟨p, Projectivization.submodule_injective ?_⟩
  rw [Projectivization.submodule_eq, Projectivization.submodule_eq,
    ← hdual_eq (polarityMap hanti hinv hdisj p).rep, ← hdual_eq q.rep, hker]

private lemma polarityMap_preservesLines (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0) :
    Projectivization.PreservesLines (polarityMap hanti hinv hdisj) := by
  rw [Projectivization.preservesLines_iff]
  intro x y z
  let κ := polarityMap hanti hinv hdisj
  let W : Submodule 𝕜 (StrongDual 𝕜 B) := Submodule.span 𝕜 {(κ x).rep, (κ y).rep}
  have hW_eq : W = (κ x).submodule ⊔ (κ y).submodule := by
    rw [Projectivization.submodule_eq (κ x), Projectivization.submodule_eq (κ y)]
    exact Submodule.span_insert _ _
  have hW_orth : W.orthogonalBilin (topDualPairing 𝕜 B) =
      (perp (closedPair 𝕜 x.rep y.rep)).toSubmodule := by
    rw [perp_closedPair hanti hinv, polarityMap_ker hanti hinv hdisj x,
      polarityMap_ker hanti hinv hdisj y]
    ext v
    simp only [W, Submodule.mem_orthogonalBilin, ClosedSubmodule.toSubmodule_inf,
      Submodule.mem_inf, ClosedSubmodule.mem_toSubmodule_iff, mem_closedKer_iff,
      topDualPairing_apply]
    refine ⟨fun h ↦
        ⟨h _ (Submodule.subset_span (Set.mem_insert _ _)),
         h _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩,
      fun ⟨hx, hy⟩ g hg ↦ Submodule.span_induction (by rintro _ (rfl | rfl) <;> assumption)
        (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 ↦ by simp [h1]) hg⟩
  have hW_fd : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
  have hW_bip :=
    Submodule.orthogonalBilin_orthogonalBilin_topDualPairing_flip_eq_of_finiteDimensional W
  rw [Projectivization.submodule_eq z, Projectivization.submodule_eq x,
    Projectivization.submodule_eq y, Projectivization.submodule_eq (κ z), ← hW_eq,
    Submodule.span_singleton_le_iff_mem (m := (κ z).rep)]
  calc 𝕜 ∙ z.rep ≤ (𝕜 ∙ x.rep) ⊔ (𝕜 ∙ y.rep)
      ↔ closedLine 𝕜 z.rep ≤ closedPair 𝕜 x.rep y.rep := by
        rw [← ClosedSubmodule.toSubmodule_le_toSubmodule, ← Submodule.span_insert]; rfl
    _ ↔ perp (closedPair 𝕜 x.rep y.rep) ≤ perp (closedLine 𝕜 z.rep) :=
        (perp_le_perp_iff hanti hinv).symm
    _ ↔ ∀ v ∈ W.orthogonalBilin (topDualPairing 𝕜 B), (κ z).rep v = 0 := by
        rw [hW_orth, polarityMap_ker hanti hinv hdisj z]
        exact Iff.rfl
    _ ↔ (κ z).rep ∈ (W.orthogonalBilin (topDualPairing 𝕜 B)).orthogonalBilin
          (topDualPairing 𝕜 B).flip := by
        rw [Submodule.mem_orthogonalBilin]
        exact forall₂_congr fun _ _ ↦ Iff.rfl
    _ ↔ (κ z).rep ∈ W := by rw [hW_bip]

private lemma polarity_hyperplane (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X)
    (hinv : ∀ X, perp (perp X) = X) (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0)
    {σ : 𝕜 →+* 𝕜} {S : B →ₛₗ[σ] StrongDual 𝕜 B} (hSsurj : Function.Surjective S)
    (hSker : ∀ x y, S x y = 0 ↔ y ∈ perp (closedLine 𝕜 x)) (f : StrongDual 𝕜 B) (hf : f ≠ 0) :
    ∃ g : StrongDual 𝕜 (StrongDual 𝕜 B), S '' f.ker = g.ker := by
  obtain ⟨u, _, hu⟩ := exists_ne_zero_perp_closedKer hanti hinv hdisj hf
  refine ⟨ContinuousLinearMap.apply 𝕜 𝕜 u, ?_⟩
  have himg := image_eq_orthogonalBilin_perp hanti hinv hSsurj hSker (closedKer 𝕜 f)
  rw [hu] at himg
  ext ψ
  refine (Set.ext_iff.mp himg ψ).trans ?_
  rw [SetLike.mem_coe, Submodule.mem_orthogonalBilin, SetLike.mem_coe, LinearMap.mem_ker]
  refine ⟨fun h ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa [LinearMap.flip_apply, topDualPairing_apply] using
      h u (Submodule.mem_span_singleton_self u)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_smul, LinearMap.smul_apply, LinearMap.flip_apply, topDualPairing_apply, smul_eq_mul,
    show ψ u = 0 from h, mul_zero]

private lemma exists_polarity_semilinearEquiv (hrank : 3 ≤ Module.rank 𝕜 B)
    (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X) (hinv : ∀ X, perp (perp X) = X)
    (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0) :
    ∃ (σ : 𝕜 ≃+* 𝕜) (S : B →ₛₗ[(σ : 𝕜 →+* 𝕜)] StrongDual 𝕜 B),
      Function.Bijective S ∧
      (∀ x y, S x y = 0 ↔ y ∈ perp (closedLine 𝕜 x)) ∧
      (∀ x y, S x y = 0 → S y x = 0) ∧
      (∀ x, S x x = 0 ↔ x = 0) ∧
      (∀ f : StrongDual 𝕜 B, f ≠ 0 →
        ∃ g : StrongDual 𝕜 (StrongDual 𝕜 B), S '' f.ker = g.ker) := by
  let κ := polarityMap hanti hinv hdisj
  obtain ⟨σ, S, hSbij, hmap⟩ := (polarityMap_preservesLines hanti hinv hdisj).exists_map_eq
    (polarityMap_surjective hanti hinv hdisj) hrank
  have hSker (x y : B) : S x y = 0 ↔ y ∈ perp (closedLine 𝕜 x) := by
    by_cases hx : x = 0
    · subst hx
      have hbot : closedLine 𝕜 (0 : B) = ⊥ :=
        ClosedSubmodule.toSubmodule_injective (Submodule.span_singleton_eq_bot.mpr rfl)
      rw [hbot, perp_bot hanti hinv]; simp
    let p : ℙ 𝕜 B := Projectivization.mk 𝕜 x hx
    have hSp : 𝕜 ∙ S x = 𝕜 ∙ (κ p).rep := by
      have h1 : (Projectivization.map S hSbij.injective p).submodule = 𝕜 ∙ S x := by
        rw [Projectivization.map_mk, Projectivization.submodule_mk]
      exact h1.symm.trans ((congrArg Projectivization.submodule (congrFun hmap p)).trans
        (Projectivization.submodule_eq (κ p)))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hSp ▸ Submodule.mem_span_singleton_self _)
    have hc0 : c ≠ 0 := by
      rintro rfl; exact (map_ne_zero_iff S hSbij.injective).mpr hx (by simpa using hc.symm)
    have hpx : closedLine 𝕜 p.rep = closedLine 𝕜 x :=
      closedLine_eq_of_mem_of_ne_zero (rep_mem_closedLine_mk hx) p.rep_ne_zero
    rw [← hpx, polarityMap_ker hanti hinv hdisj p, mem_closedKer_iff, ← hc,
      show (c • (κ p).rep) y = c * (κ p).rep y from rfl, mul_eq_zero, or_iff_right hc0]
  have hrefl (x y : B) : S x y = 0 → S y x = 0 := fun h ↦ by
    rw [hSker] at h ⊢
    exact closedLine_le_iff.mp ((le_perp_iff hanti hinv).mp (closedLine_le_iff.mpr h))
  have hdef (x : B) : S x x = 0 ↔ x = 0 :=
    ⟨fun h ↦ hdisj (closedLine 𝕜 x) x (Submodule.mem_span_singleton_self x) ((hSker x x).mp h),
      fun h ↦ by simp [h]⟩
  exact ⟨σ, S, hSbij, hSker, hrefl, hdef,
    polarity_hyperplane hanti hinv hdisj hSbij.surjective hSker⟩

end Polarity

/-! ### Shared finish from a Hermitian dual map with a left inverse -/

private lemma exists_hilbert_of_hermitian_leftInverse {𝕜 : Type*} {B : Type u} [RCLike 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
    [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] (hrank : 1 < Module.rank ℝ B)
    {perp : ClosedSubmodule 𝕜 B → ClosedSubmodule 𝕜 B}
    (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X) (hinv : ∀ X, perp (perp X) = X)
    (S : B →L⋆[𝕜] StrongDual 𝕜 B) (T : StrongDual 𝕜 B →L⋆[𝕜] B)
    (hS : ∀ x y, S x y = star (S y x)) (hdef : ∀ x, x ≠ 0 → S x x ≠ 0)
    (hTS : ∀ x, T (S x) = x) (hker : ∀ u v, S u v = 0 ↔ v ∈ perp (closedLine 𝕜 u)) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H)
      (e : B ≃L[𝕜] H), ∀ (X : ClosedSubmodule 𝕜 B) (v : B),
        v ∈ perp X ↔ ∀ u ∈ X, inner 𝕜 (e u) (e v) = 0 := by
  have finish (S₀ : B →L⋆[𝕜] StrongDual 𝕜 B) (T₀ : StrongDual 𝕜 B →L⋆[𝕜] B)
      (hS₀ : ∀ x y, S₀ x y = star (S₀ y x)) (hpos : ∀ x, x ≠ 0 → 0 < RCLike.re (S₀ x x))
      (hTS₀ : ∀ x, T₀ (S₀ x) = x) (hker₀ : ∀ u v, S₀ u v = 0 ↔ v ∈ perp (closedLine 𝕜 u)) :
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H)
        (e : B ≃L[𝕜] H), ∀ (X : ClosedSubmodule 𝕜 B) (v : B),
          v ∈ perp X ↔ ∀ u ∈ X, inner 𝕜 (e u) (e v) = 0 := by
    let a := coerciveHermitianFormOfLeftInverse S₀ hS₀
      (fun x ↦ by
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · exact (hpos x hx).le) T₀ hTS₀
    refine ⟨a.EnergySpace, inferInstance, inferInstance, inferInstance, a.toEnergySpace,
      fun X v ↦ ?_⟩
    have hmem : v ∈ perp X ↔ ∀ u ∈ X, u ∈ perp (closedLine 𝕜 v) := by
      have := le_perp_iff hanti hinv (X := closedLine 𝕜 v) (Y := X)
      rwa [closedLine_le_iff] at this
    rw [hmem]
    refine forall₂_congr fun u _ ↦ ?_
    rw [a.inner_toEnergySpace, coerciveHermitianFormOfLeftInverse_form, ← hker₀ v u,
      hS₀ v u, star_eq_zero]
  obtain hpos | hneg := exists_sign_forall_re_apply_self_pos hrank hS hdef
  · exact finish S T hS hpos hTS hker
  · exact finish (-S) (-T)
      (fun x y ↦ by
        have h1 : (-S) x y = -(S x y) := rfl
        have h2 : (-S) y x = -(S y x) := rfl
        rw [h1, h2, hS x y, star_neg])
      hneg
      (fun x ↦ by
        have h1 : (-S) x = -(S x) := rfl
        have h2 : (-T) (-(S x)) = -(T (-(S x))) := rfl
        rw [h1, h2, map_neg, neg_neg, hTS])
      (fun u v ↦ by
        have h1 : (-S) u v = -(S u v) := rfl
        rw [h1, neg_eq_zero, hker u v])

/-! ### The complex Kakutani–Mackey theorem -/

private lemma rank_complex_le_rank_real (B : Type*) [AddCommGroup B] [Module ℂ B]
    [Module ℝ B] [IsScalarTower ℝ ℂ B] (hB : ¬ FiniteDimensional ℂ B) :
    1 < Module.rank ℝ B := by
  have hBℝ : ¬ FiniteDimensional ℝ B := fun _ ↦ hB (Module.Finite.of_restrictScalars_finite ℝ ℂ B)
  obtain ⟨v, hv⟩ := Module.exists_linearIndependent_nat_of_not_finite hBℝ
  exact lt_of_lt_of_le (by norm_num : (1 : Cardinal) < Cardinal.aleph0) hv.aleph0_le_rank

private lemma not_ringHom_id_of_anisotropic {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {σ : ℂ ≃+* ℂ} {S : B →ₛₗ[(σ : ℂ →+* ℂ)] StrongDual ℂ B}
    (hσid : (σ : ℂ →+* ℂ) = RingHom.id ℂ) (hrefl : ∀ x y, S x y = 0 → S y x = 0)
    (hdef : ∀ x, S x x = 0 ↔ x = 0) {v₀ : ℕ → B} (hv₀ : LinearIndependent ℂ v₀) : False := by
  let h : B →ₗ[ℂ] B →ₗ[ℂ] ℂ :=
    { toFun x := (S x).toLinearMap
      map_add' x y := by ext z; simp
      map_smul' c x := by
        ext z
        simp [hσid] }
  have hh_refl : h.IsRefl := hrefl
  rcases hh_refl.isSymm_or_isAlt with _ | hA
  · let W : Submodule ℂ B := Submodule.span ℂ {v₀ 0, v₀ 1}
    have hli : LinearIndependent ℂ ![v₀ 0, v₀ 1] := by
      have hcomp : v₀ ∘ (![0, 1] : Fin 2 → ℕ) = ![v₀ 0, v₀ 1] := by ext i; fin_cases i <;> rfl
      rw [← hcomp]
      exact hv₀.comp ![0, 1] (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    have hfin : Module.finrank ℂ W = 2 := by
      have hset : ({v₀ 0, v₀ 1} : Set B) = Set.range ![v₀ 0, v₀ 1] := by
        ext z
        exact ⟨fun h ↦ by
            rcases Set.mem_insert_iff.mp h with rfl | h'
            · exact ⟨0, rfl⟩
            · exact ⟨1, (Set.mem_singleton_iff.mp h').symm⟩,
          fun ⟨i, hi⟩ ↦ by
            fin_cases i
            · exact Set.mem_insert_iff.mpr (Or.inl hi.symm)
            · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr hi.symm)⟩
      rw [show W = Submodule.span ℂ (Set.range ![v₀ 0, v₀ 1]) by rw [← hset],
        finrank_span_eq_card hli, Fintype.card_fin]
    let Q : QuadraticForm ℂ W := (LinearMap.BilinMap.toQuadraticMap h).comp W.subtype
    have hnot := QuadraticForm.not_anisotropic_of_isAlgClosed Q (by omega)
    rw [QuadraticMap.not_anisotropic_iff_exists] at hnot
    obtain ⟨⟨w, _⟩, hwne, hww⟩ := hnot
    have hww' : S w w = 0 := hww
    exact hwne (Subtype.ext ((hdef w).mp hww'))
  · exact hv₀.ne_zero 0 ((hdef (v₀ 0)).mp (hA.self_eq_zero (v₀ 0)))

private lemma exists_hermitian_of_conjEquiv {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {perp : ClosedSubmodule ℂ B → ClosedSubmodule ℂ B}
    (E' : B ≃ₗ⋆[ℂ] StrongDual ℂ B) (hcont : Continuous E') (hcont_symm : Continuous E'.symm)
    (hker : ∀ x y, E' x y = 0 ↔ y ∈ perp (closedLine ℂ x))
    (hrefl : ∀ x y, E' x y = 0 → E' y x = 0) (hdef : ∀ x, E' x x = 0 ↔ x = 0) :
    ∃ (S₁ : B →L⋆[ℂ] StrongDual ℂ B) (T₁ : StrongDual ℂ B →L⋆[ℂ] B),
      (∀ x y, S₁ x y = star (S₁ y x)) ∧ (∀ x, x ≠ 0 → S₁ x x ≠ 0) ∧
      (∀ x, T₁ (S₁ x) = x) ∧ (∀ x y, S₁ x y = 0 ↔ y ∈ perp (closedLine ℂ x)) := by
  let h' : B →ₗ⋆[ℂ] B →ₗ[ℂ] ℂ :=
    { toFun x := (E' x).toLinearMap, map_add' _ _ := by ext; simp,
      map_smul' c x := by ext z; exact congrArg (fun f : StrongDual ℂ B ↦ f z) (E'.map_smulₛₗ c x) }
  have hconj_ne : starRingEnd ℂ ≠ RingHom.id ℂ := fun h ↦ by
    have := RingHom.congr_fun h Complex.I
    simp only [Complex.conj_I, RingHom.id_apply] at this
    exact Complex.I_ne_zero (by linear_combination -this / 2)
  obtain ⟨α, hα0, hαsymm⟩ := LinearMap.IsRefl.exists_smul_isSymm (star_involutive (R := ℂ))
    hconj_ne (by norm_num) (show h'.IsRefl from hrefl)
  refine ⟨α • ⟨E'.toLinearMap, hcont⟩, (star α)⁻¹ • ⟨E'.symm.toLinearMap, hcont_symm⟩,
    fun x y ↦ (LinearMap.isSymm_iff_eq_star (a := α • h')).mp hαsymm x y,
    fun x hx ↦ mul_ne_zero hα0 (mt (hdef x).mp hx), fun x ↦ ?_,
    fun x y ↦ by
      rw [show (α • ⟨E'.toLinearMap, hcont⟩ : B →L⋆[ℂ] StrongDual ℂ B) x y = α * E' x y from rfl,
        mul_eq_zero, or_iff_right hα0]
      exact hker x y⟩
  rw [show ((star α)⁻¹ • (⟨E'.symm.toLinearMap, hcont_symm⟩ : StrongDual ℂ B →L⋆[ℂ] B))
      ((α • (⟨E'.toLinearMap, hcont⟩ : B →L⋆[ℂ] StrongDual ℂ B)) x) =
      (star α)⁻¹ • E'.symm (α • E' x) from rfl,
    map_smulₛₗ, smul_smul, starRingEnd_apply, inv_mul_cancel₀ (star_ne_zero.mpr hα0),
    one_smul, E'.symm_apply_apply]

/-- **The complex Kakutani–Mackey theorem.** An order-reversing involution of the closed-subspace
lattice of an infinite-dimensional complex Banach space with trivial intersections is the
orthogonal complement of a complete complex inner-product structure transported along a continuous
linear equivalence. -/
theorem kakutaniMackey_complex {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [CompleteSpace B] (hB : ¬ FiniteDimensional ℂ B)
    (perp : ClosedSubmodule ℂ B → ClosedSubmodule ℂ B)
    (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X) (hinv : ∀ X, perp (perp X) = X)
    (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (e : B ≃L[ℂ] H), ∀ (X : ClosedSubmodule ℂ B) (v : B),
        v ∈ perp X ↔ ∀ u ∈ X, inner ℂ (e u) (e v) = 0 := by
  obtain ⟨v₀, hv₀⟩ := Module.exists_linearIndependent_nat_of_not_finite hB
  have hrank : 3 ≤ Module.rank ℂ B :=
    (by norm_num : (3 : Cardinal) ≤ Cardinal.aleph0).trans hv₀.aleph0_le_rank
  obtain ⟨σ, S, hSbij, hker, hrefl, hdef, hhyp⟩ :=
    exists_polarity_semilinearEquiv hrank hanti hinv hdisj
  have : RingHomInvPair (σ : ℂ →+* ℂ) (σ.symm : ℂ →+* ℂ) :=
    ⟨RingHom.ext fun x ↦ σ.symm_apply_apply x, RingHom.ext fun x ↦ σ.apply_symm_apply x⟩
  have : RingHomInvPair (σ.symm : ℂ →+* ℂ) (σ : ℂ →+* ℂ) :=
    ⟨RingHom.ext fun x ↦ σ.apply_symm_apply x, RingHom.ext fun x ↦ σ.symm_apply_apply x⟩
  let E : B ≃ₛₗ[(σ : ℂ →+* ℂ)] StrongDual ℂ B := LinearEquiv.ofBijective S hSbij
  obtain ⟨hσ, hcont, hcont_symm⟩ :=
    E.ringHom_eq_id_or_conj_and_continuous_and_continuous_symm hB hhyp
  have hσ_conj : (σ : ℂ →+* ℂ) = starRingEnd ℂ :=
    hσ.resolve_left fun hσid ↦ not_ringHom_id_of_anisotropic hσid hrefl hdef hv₀
  let E' : B ≃ₗ⋆[ℂ] StrongDual ℂ B :=
    { toFun := E, invFun := E.symm, left_inv := E.left_inv, right_inv := E.right_inv,
      map_add' := E.map_add',
      map_smul' c x := by
        ext z
        simpa [hσ_conj] using congrArg (fun f : StrongDual ℂ B ↦ f z) (E.map_smulₛₗ c x) }
  obtain ⟨S₁, T₁, hS₁_symm, hS₁_def, hTS₁, hS₁_ker⟩ :=
    exists_hermitian_of_conjEquiv E' hcont hcont_symm hker hrefl hdef
  exact exists_hilbert_of_hermitian_leftInverse (rank_complex_le_rank_real B hB) hanti hinv
    S₁ T₁ hS₁_symm hS₁_def hTS₁ hS₁_ker

/-! ### The real Kakutani–Mackey theorem -/

/-- **The real Kakutani–Mackey theorem.** An order-reversing involution of the closed-subspace
lattice of a real Banach space of rank at least three (finite- or infinite-dimensional) with
trivial intersections is the orthogonal complement of a complete real inner-product structure
transported along a continuous linear equivalence. -/
theorem kakutaniMackey_real {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (hB : 3 ≤ Module.rank ℝ B)
    (perp : ClosedSubmodule ℝ B → ClosedSubmodule ℝ B)
    (hanti : ∀ X Y, X ≤ Y → perp Y ≤ perp X) (hinv : ∀ X, perp (perp X) = X)
    (hdisj : ∀ X, ∀ v ∈ X, v ∈ perp X → v = 0) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (e : B ≃L[ℝ] H), ∀ (X : ClosedSubmodule ℝ B) (v : B),
        v ∈ perp X ↔ ∀ u ∈ X, inner ℝ (e u) (e v) = 0 := by
  obtain ⟨σ, S, hSbij, hker, hrefl, hdef, hhyp⟩ :=
    exists_polarity_semilinearEquiv hB hanti hinv hdisj
  have hσ_id : (σ : ℝ →+* ℝ) = RingHom.id ℝ := by
    rw [Subsingleton.elim σ (RingEquiv.refl ℝ), RingEquiv.toRingHom_refl]
  let E' : B ≃ₗ[ℝ] StrongDual ℝ B :=
    LinearEquiv.ofBijective
      { toFun := S, map_add' := S.map_add',
        map_smul' r x := by simp [hσ_id] } hSbij
  have hE'S (x : B) : E' x = S x := rfl
  have hE'_tr (f : StrongDual ℝ B) :
      ∃ g : StrongDual ℝ (StrongDual ℝ B), ∀ x, g (E'.toLinearMap x) = (RingHom.id ℝ) (f x) := by
    refine (LinearMap.exists_strongDual_apply_eq_iff_exists_apply_eq_zero_iff _ f).2 ?_
    by_cases hf : f = 0
    · exact ⟨0, fun x ↦ by simp [hf]⟩
    obtain ⟨g, hg⟩ := hhyp f hf
    refine ⟨g, fun x ↦ ?_⟩
    simpa [LinearMap.mem_ker, hE'S, hSbij.injective.mem_set_image] using
      (Set.ext_iff.mp hg (E' x)).symm
  have hcont : Continuous E' :=
    LinearMap.continuous_of_forall_exists_strongDual_apply_eq E'.toLinearMap continuous_id
      E'.surjective hE'_tr
  have hcont_symm : Continuous E'.symm :=
    E'.toEquiv.continuous_symm_iff.mpr
      (LinearMap.isOpenMap_of_forall_exists_strongDual_apply_eq E'.toLinearMap continuous_id
        E'.surjective hE'_tr)
  let h' : B →ₗ[ℝ] B →ₗ[ℝ] ℝ :=
    { toFun x := (E' x).toLinearMap, map_add' _ _ := by ext; simp, map_smul' _ _ := by ext; simp }
  have hsymm (x y : B) : E' x y = E' y x := by
    rcases (show h'.IsRefl from hrefl).isSymm_or_isAlt with hS | hA
    · exact hS.eq x y
    · obtain ⟨x₀, hx₀⟩ := rank_pos_iff_exists_ne_zero.mp (lt_of_lt_of_le (by norm_num) hB)
      exact (hx₀ ((hdef x₀).mp (hA.self_eq_zero x₀))).elim
  let S₁ : B →L⋆[ℝ] StrongDual ℝ B :=
    { toFun := E', map_add' := E'.map_add, map_smul' _ _ := by simp, cont := hcont }
  let T₁ : StrongDual ℝ B →L⋆[ℝ] B :=
    { toFun := E'.symm, map_add' := E'.symm.map_add, map_smul' _ _ := by simp, cont := hcont_symm }
  exact exists_hilbert_of_hermitian_leftInverse (lt_of_lt_of_le (by norm_num) hB) hanti hinv
    S₁ T₁ (fun x y ↦ by simpa [S₁] using hsymm x y) (fun x hx ↦ mt (hdef x).mp hx)
    (fun x ↦ E'.symm_apply_apply x) hker

/-! ### Sharpness of the rank hypothesis on `ℝ²` -/

section Sharpness

private abbrev R2 := Fin 2 → ℝ

private def euclidPerp (X : ClosedSubmodule ℝ R2) : ClosedSubmodule ℝ R2 where
  carrier := {v | ∀ u ∈ X, u 0 * v 0 + u 1 * v 1 = 0}
  add_mem' ha hb u hu := by
    have h1 := ha u hu; have h2 := hb u hu
    simp only [Pi.add_apply]; linear_combination h1 + h2
  zero_mem' _ _ := by simp
  smul_mem' c _ hv u hu := by
    have h1 := hv u hu
    simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * h1
  isClosed' := by
    have : {v : R2 | ∀ u ∈ X, u 0 * v 0 + u 1 * v 1 = 0} =
        ⋂ u ∈ (X : Set R2), {v : R2 | u 0 * v 0 + u 1 * v 1 = 0} := by ext v; simp
    rw [this]
    refine isClosed_biInter fun u _ ↦ isClosed_eq ?_ continuous_const
    exact (continuous_const.mul (continuous_apply 0)).add
      (continuous_const.mul (continuous_apply 1))

private lemma euclidPerp_disj (X : ClosedSubmodule ℝ R2) (v : R2) (hv : v ∈ X)
    (hvp : v ∈ euclidPerp X) : v = 0 := by
  have h := hvp v hv
  have h0 : v 0 = 0 := by nlinarith
  have h1 : v 1 = 0 := by nlinarith
  ext i; fin_cases i <;> assumption

private lemma euclidPerp_closedLine_eq {u w : R2} (hw0 : w ≠ 0)
    (horth : u 0 * w 0 + u 1 * w 1 = 0) (hu0 : u ≠ 0) :
    euclidPerp (closedLine ℝ u) = closedLine ℝ w := by
  refine le_antisymm (fun v hv ↦ ?_) (closedLine_le_iff.mpr fun z hz ↦ ?_)
  · have hvu : u 0 * v 0 + u 1 * v 1 = 0 := hv u (Submodule.mem_span_singleton_self u)
    refine Submodule.mem_span_singleton.mpr ?_
    by_cases h0 : w 0 ≠ 0
    · refine ⟨v 0 / w 0, ?_⟩
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ h0]
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        have hu1 : u 1 ≠ 0 := fun h1 ↦ by
          rw [h1, zero_mul, add_zero] at horth
          have hu00 : u 0 = 0 := (mul_eq_zero.mp horth).resolve_right h0
          exact hu0 (by ext j; fin_cases j <;> simp [hu00, h1])
        field_simp [h0]
        exact mul_left_cancel₀ hu1 (by linear_combination v 0 * horth - w 0 * hvu)
    · push Not at h0
      have h1 : w 1 ≠ 0 := fun h1 ↦ hw0 (by ext j; fin_cases j <;> simp [h0, h1])
      refine ⟨v 1 / w 1, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
        have hu0' : u 0 ≠ 0 := fun h0' ↦ by
          rw [h0', zero_mul, zero_add] at horth
          have hu10 : u 1 = 0 := (mul_eq_zero.mp horth).resolve_right h1
          exact hu0 (by ext j; fin_cases j <;> simp [h0', hu10])
        rw [h0, mul_zero, zero_add] at horth
        have hu10 : u 1 = 0 := (mul_eq_zero.mp horth).resolve_right h1
        rw [hu10, zero_mul, add_zero] at hvu
        exact ((mul_eq_zero.mp hvu).resolve_left hu0').symm
      · simp [div_mul_cancel₀ _ h1]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * horth

private lemma euclidPerp_inv (X : ClosedSubmodule ℝ R2) : euclidPerp (euclidPerp X) = X := by
  have hfin : Module.finrank ℝ R2 = 2 := by simp [R2]
  have hle : Module.finrank ℝ X.toSubmodule ≤ 2 := by
    simpa [hfin] using Submodule.finrank_mono (le_top : X.toSubmodule ≤ ⊤)
  interval_cases hd : Module.finrank ℝ X.toSubmodule
  · have hbot : X = ⊥ := ClosedSubmodule.toSubmodule_injective (Submodule.finrank_eq_zero.mp hd)
    subst hbot
    exact le_antisymm
      (fun v hv ↦ euclidPerp_disj (euclidPerp ⊥) v (fun u hu ↦ by
        rw [ClosedSubmodule.mem_bot.mp hu]; simp) hv)
      bot_le
  · obtain ⟨u, hu0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (by omega : 0 < Module.finrank ℝ X.toSubmodule)
    have hu_ne : u.val ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
    have hu_span : X = closedLine ℝ u.val := by
      apply ClosedSubmodule.toSubmodule_injective
      refine (Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem u.val X.toSubmodule).mpr u.property) ?_).symm
      rw [finrank_span_singleton hu_ne, hd]
    rw [hu_span]
    let w : R2 := ![-u.val 1, u.val 0]
    have hw0 : w ≠ 0 := fun h ↦ hu_ne (by
      have h0 : -u.val 1 = 0 := by simpa [w] using congrFun h 0
      have h1 : u.val 0 = 0 := by simpa [w] using congrFun h 1
      ext i; fin_cases i <;> simp [h1, neg_eq_zero.mp h0])
    rw [euclidPerp_closedLine_eq hw0 (by simp [w]; ring) hu_ne]
    exact euclidPerp_closedLine_eq hu_ne (by simp [w]; ring) hw0
  · have htop : X = ⊤ := ClosedSubmodule.toSubmodule_injective
      (Submodule.eq_top_of_finrank_eq (by rw [hd, hfin]))
    subst htop
    ext v
    exact ⟨fun _ ↦ ClosedSubmodule.mem_top, fun _ u hu ↦ by
      rw [euclidPerp_disj ⊤ u ClosedSubmodule.mem_top hu]; simp⟩

private lemma closedLine_ne_of_det {u v : R2} (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    closedLine ℝ u ≠ closedLine ℝ v := fun h ↦ by
  have hu : u ∈ closedLine ℝ v := by
    have : u ∈ closedLine ℝ u := Submodule.mem_span_singleton_self u
    rwa [h] at this
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
  have h0 : u 0 = c * v 0 := by simpa [Pi.smul_apply] using (congrFun hc 0).symm
  have h1 : u 1 = c * v 1 := by simpa [Pi.smul_apply] using (congrFun hc 1).symm
  exact hdet (by rw [h0, h1]; ring)

private noncomputable def twistedPerp (X : ClosedSubmodule ℝ R2) : ClosedSubmodule ℝ R2 := by
  classical
  exact
    if X = closedLine ℝ ![1, 0] then closedLine ℝ ![1, 1]
    else if X = closedLine ℝ ![1, 1] then closedLine ℝ ![1, 0]
    else if X = closedLine ℝ ![0, 1] then closedLine ℝ ![1, -1]
    else if X = closedLine ℝ ![1, -1] then closedLine ℝ ![0, 1]
    else euclidPerp X

private lemma twistedPerp_bot : twistedPerp ⊥ = ⊤ := by
  have hne {u : R2} (hu : u ≠ 0) : (⊥ : ClosedSubmodule ℝ R2) ≠ closedLine ℝ u := fun h ↦ by
    have hmem : u ∈ closedLine ℝ u := Submodule.mem_span_singleton_self u
    rw [← h] at hmem; exact hu (ClosedSubmodule.mem_bot.mp hmem)
  have h0 : (![1, 0] : R2) ≠ 0 := by intro h; simpa using congrFun h 0
  have h1 : (![1, 1] : R2) ≠ 0 := by intro h; simpa using congrFun h 0
  have h2 : (![0, 1] : R2) ≠ 0 := by intro h; simpa using congrFun h 1
  have h3 : (![1, -1] : R2) ≠ 0 := by intro h; simpa using congrFun h 0
  simp only [twistedPerp, hne h0, hne h1, hne h2, hne h3, ↓reduceIte]
  ext v; simp [euclidPerp]

private lemma twistedPerp_top : twistedPerp ⊤ = ⊥ := by
  have hne {u : R2} (hu : u ≠ 0) : (⊤ : ClosedSubmodule ℝ R2) ≠ closedLine ℝ u := fun h ↦ by
    have h1 : Module.finrank ℝ (closedLine ℝ u).toSubmodule = 1 := finrank_span_singleton hu
    have h2 : Module.finrank ℝ (⊤ : ClosedSubmodule ℝ R2).toSubmodule = 2 := by simp [R2]
    rw [h] at h2; omega
  have h0 : (![1, 0] : R2) ≠ 0 := by intro h; simpa using congrFun h 0
  have h1 : (![1, 1] : R2) ≠ 0 := by intro h; simpa using congrFun h 0
  have h2 : (![0, 1] : R2) ≠ 0 := by intro h; simpa using congrFun h 1
  have h3 : (![1, -1] : R2) ≠ 0 := by intro h; simpa using congrFun h 0
  simp only [twistedPerp, hne h0, hne h1, hne h2, hne h3, ↓reduceIte]
  ext v
  exact ⟨fun hv ↦ euclidPerp_disj ⊤ v ClosedSubmodule.mem_top hv,
    fun h u _ ↦ by simp [ClosedSubmodule.mem_bot.mp h]⟩

private lemma twistedPerp_inv (X : ClosedSubmodule ℝ R2) : twistedPerp (twistedPerp X) = X := by
  have n01 : closedLine ℝ (![1, 0] : R2) ≠ closedLine ℝ ![1, 1] :=
    closedLine_ne_of_det (by norm_num)
  have n02 : closedLine ℝ (![1, 0] : R2) ≠ closedLine ℝ ![0, 1] :=
    closedLine_ne_of_det (by norm_num)
  have n03 : closedLine ℝ (![1, 0] : R2) ≠ closedLine ℝ ![1, -1] :=
    closedLine_ne_of_det (by norm_num)
  have n12 : closedLine ℝ (![1, 1] : R2) ≠ closedLine ℝ ![0, 1] :=
    closedLine_ne_of_det (by norm_num)
  have n13 : closedLine ℝ (![1, 1] : R2) ≠ closedLine ℝ ![1, -1] :=
    closedLine_ne_of_det (by norm_num)
  have n23 : closedLine ℝ (![0, 1] : R2) ≠ closedLine ℝ ![1, -1] :=
    closedLine_ne_of_det (by norm_num)
  have e0 : euclidPerp (closedLine ℝ (![1, 0] : R2)) = closedLine ℝ ![0, 1] :=
    euclidPerp_closedLine_eq (by intro h; simpa using congrFun h 1) (by norm_num)
      (by intro h; simpa using congrFun h 0)
  have e2 : euclidPerp (closedLine ℝ (![0, 1] : R2)) = closedLine ℝ ![1, 0] :=
    euclidPerp_closedLine_eq (by intro h; simpa using congrFun h 0) (by norm_num)
      (by intro h; simpa using congrFun h 1)
  have e1 : euclidPerp (closedLine ℝ (![1, 1] : R2)) = closedLine ℝ ![1, -1] :=
    euclidPerp_closedLine_eq (by intro h; simpa using congrFun h 0) (by norm_num)
      (by intro h; simpa using congrFun h 0)
  have e3 : euclidPerp (closedLine ℝ (![1, -1] : R2)) = closedLine ℝ ![1, 1] :=
    euclidPerp_closedLine_eq (by intro h; simpa using congrFun h 0) (by norm_num)
      (by intro h; simpa using congrFun h 0)
  by_cases h0 : X = closedLine ℝ ![1, 0]
  · subst h0; simp only [twistedPerp, ↓reduceIte, n01.symm]
  by_cases h1 : X = closedLine ℝ ![1, 1]
  · subst h1; simp only [twistedPerp, n01.symm, ↓reduceIte]
  by_cases h2 : X = closedLine ℝ ![0, 1]
  · subst h2; simp only [twistedPerp, n02.symm, n12.symm, n03.symm, n13.symm, n23.symm, ↓reduceIte]
  by_cases h3 : X = closedLine ℝ ![1, -1]
  · subst h3; simp only [twistedPerp, n03.symm, n13.symm, n23.symm, n02.symm, n12.symm, ↓reduceIte]
  have hp : twistedPerp X = euclidPerp X := by simp only [twistedPerp, h0, h1, h2, h3, ↓reduceIte]
  have hp0 : euclidPerp X ≠ closedLine ℝ ![1, 0] := fun h ↦ h2 (by rw [← euclidPerp_inv X, h, e0])
  have hp1 : euclidPerp X ≠ closedLine ℝ ![1, 1] := fun h ↦ h3 (by rw [← euclidPerp_inv X, h, e1])
  have hp2 : euclidPerp X ≠ closedLine ℝ ![0, 1] := fun h ↦ h0 (by rw [← euclidPerp_inv X, h, e2])
  have hp3 : euclidPerp X ≠ closedLine ℝ ![1, -1] := fun h ↦ h1 (by rw [← euclidPerp_inv X, h, e3])
  rw [hp]; simp only [twistedPerp, hp0, hp1, hp2, hp3, ↓reduceIte, euclidPerp_inv]

private lemma twistedPerp_anti (X Y : ClosedSubmodule ℝ R2) (h : X ≤ Y) :
    twistedPerp Y ≤ twistedPerp X := by
  by_cases hX : X = ⊥
  · subst hX; rw [twistedPerp_bot]; exact le_top
  by_cases hY : Y = ⊤
  · subst hY; rw [twistedPerp_top]; exact bot_le
  have hXpos : 0 < Module.finrank ℝ X.toSubmodule :=
    Nat.pos_of_ne_zero fun h0 ↦ hX (ClosedSubmodule.toSubmodule_injective
      (Submodule.finrank_eq_zero.mp h0))
  have hYlt : Module.finrank ℝ Y.toSubmodule < 2 := by
    have hle : Module.finrank ℝ Y.toSubmodule ≤ 2 := by
      simpa [R2] using Submodule.finrank_mono (le_top : Y.toSubmodule ≤ ⊤)
    refine lt_of_le_of_ne hle fun h2 ↦ hY (ClosedSubmodule.toSubmodule_injective ?_)
    exact Submodule.eq_top_of_finrank_eq (by simpa [R2] using h2)
  have hle_fin := Submodule.finrank_mono (show X.toSubmodule ≤ Y.toSubmodule from h)
  rw [ClosedSubmodule.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq h (by omega))]

private lemma twistedPerp_disj (X : ClosedSubmodule ℝ R2) (v : R2) (hv : v ∈ X)
    (hvp : v ∈ twistedPerp X) : v = 0 := by
  have disj_pair {u w : R2} (hdet : u 0 * w 1 - u 1 * w 0 ≠ 0) (hu : v ∈ closedLine ℝ u)
      (hw : v ∈ closedLine ℝ w) : v = 0 := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hw
    have h0 : a * u 0 = b * w 0 := by simpa using (congrFun ha 0).trans (congrFun hb 0).symm
    have h1 : a * u 1 = b * w 1 := by simpa using (congrFun ha 1).trans (congrFun hb 1).symm
    have ha0 : a = 0 := by
      by_contra ha'
      exact hdet <| mul_left_cancel₀ ha' <| by linear_combination w 1 * h0 - w 0 * h1
    rw [← ha, ha0, zero_smul]
  have n01 : closedLine ℝ (![1, 0] : R2) ≠ closedLine ℝ ![1, 1] :=
    closedLine_ne_of_det (by norm_num)
  have n02 : closedLine ℝ (![1, 0] : R2) ≠ closedLine ℝ ![0, 1] :=
    closedLine_ne_of_det (by norm_num)
  have n12 : closedLine ℝ (![1, 1] : R2) ≠ closedLine ℝ ![0, 1] :=
    closedLine_ne_of_det (by norm_num)
  have n30 : closedLine ℝ (![1, -1] : R2) ≠ closedLine ℝ ![1, 0] :=
    closedLine_ne_of_det (by norm_num)
  have n31 : closedLine ℝ (![1, -1] : R2) ≠ closedLine ℝ ![1, 1] :=
    closedLine_ne_of_det (by norm_num)
  have n32 : closedLine ℝ (![1, -1] : R2) ≠ closedLine ℝ ![0, 1] :=
    closedLine_ne_of_det (by norm_num)
  by_cases h0 : X = closedLine ℝ ![1, 0]
  · subst h0; simp only [twistedPerp, ↓reduceIte] at hvp; exact disj_pair (by norm_num) hv hvp
  by_cases h1 : X = closedLine ℝ ![1, 1]
  · subst h1; simp only [twistedPerp, n01.symm, ↓reduceIte] at hvp
    exact disj_pair (by norm_num) hv hvp
  by_cases h2 : X = closedLine ℝ ![0, 1]
  · subst h2; simp only [twistedPerp, n02.symm, n12.symm, ↓reduceIte] at hvp
    exact disj_pair (by norm_num) hv hvp
  by_cases h3 : X = closedLine ℝ ![1, -1]
  · subst h3; simp only [twistedPerp, n30, n31, n32, ↓reduceIte] at hvp
    exact disj_pair (by norm_num) hv hvp
  simp only [twistedPerp, h0, h1, h2, h3, ↓reduceIte] at hvp
  exact euclidPerp_disj X v hv hvp

private lemma exists_ortho_map_fin_two {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : R2 ≃L[ℝ] H)
    (he : ∀ (X : ClosedSubmodule ℝ R2) (v : R2),
      v ∈ twistedPerp X ↔ ∀ u ∈ X, inner ℝ (e u) (e v) = 0) :
    ∃ J : R2 →ₗ[ℝ] R2,
      (∀ v, J v ∈ twistedPerp (closedLine ℝ v)) ∧ (∀ v, v ≠ 0 → J v ≠ 0) := by
  let e0 : R2 := ![1, 0]
  let e1 : R2 := ![0, 1]
  have expand (v : R2) : v = v 0 • e0 + v 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
  let J : R2 →ₗ[ℝ] R2 :=
    { toFun v := ![inner ℝ (e v) (e e1), -inner ℝ (e v) (e e0)]
      map_add' u v := by
        ext i; fin_cases i
        · simp [inner_add_left]
        · simp [inner_add_left, add_comm]
      map_smul' r v := by ext i; fin_cases i <;> simp [inner_smul_left] }
  refine ⟨J, fun v ↦ ?_, fun v hv h0 ↦ hv <| e.injective ?_⟩
  · rw [he]; intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul, inner_smul_left, expand (J v), map_add, map_smul, map_smul,
      inner_add_right, inner_smul_right, inner_smul_right]
    simp only [J, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.conj_to_real]; ring
  · have h1 : inner ℝ (e v) (e e1) = 0 := by simpa [J] using congrFun h0 0
    have h2 : inner ℝ (e v) (e e0) = 0 := by
      have h' : -inner ℝ (e v) (e e0) = 0 := by simpa [J] using congrFun h0 1
      exact neg_eq_zero.mp h'
    have hev : e v = v 0 • e e0 + v 1 • e e1 := by
      rw [← map_smul, ← map_smul, ← map_add, ← expand v]
    have hself : inner ℝ (e v) (e v) = 0 := by
      rw [hev, inner_add_right, inner_smul_right, inner_smul_right, ← hev, h1, h2]; simp
    simpa using inner_self_eq_zero.mp hself

private lemma not_realized_twistedPerp {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : R2 ≃L[ℝ] H)
    (he : ∀ (X : ClosedSubmodule ℝ R2) (v : R2),
      v ∈ twistedPerp X ↔ ∀ u ∈ X, inner ℝ (e u) (e v) = 0) : False := by
  obtain ⟨J, hJ_orth, hJ_ne⟩ := exists_ortho_map_fin_two e he
  let e0 : R2 := ![1, 0]
  let e1 : R2 := ![0, 1]
  have h01 : closedLine ℝ e0 ≠ closedLine ℝ (![1, 1] : R2) :=
    closedLine_ne_of_det (by norm_num [e0])
  have h10 : closedLine ℝ (![0, 1] : R2) ≠ closedLine ℝ ![1, 0] :=
    closedLine_ne_of_det (by norm_num)
  have h11 : closedLine ℝ (![0, 1] : R2) ≠ closedLine ℝ ![1, 1] :=
    closedLine_ne_of_det (by norm_num)
  have hJe0 : J e0 ∈ closedLine ℝ (![1, 1] : R2) := by
    have := hJ_orth e0; simpa only [twistedPerp, e0, ↓reduceIte] using this
  have hJe1 : J e1 ∈ closedLine ℝ (![1, -1] : R2) := by
    have := hJ_orth e1; simpa only [twistedPerp, e1, h10, h11, ↓reduceIte] using this
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hJe0
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hJe1
  have ha0 : a ≠ 0 := by
    rintro rfl; exact hJ_ne e0 (by intro h; simpa [e0] using congrFun h 0) (by simpa using ha.symm)
  have hsum : e0 + e1 = (![1, 1] : R2) := by ext i; fin_cases i <;> simp [e0, e1]
  have hJsum : J (![1, 1] : R2) ∈ closedLine ℝ e0 := by
    have := hJ_orth ![1, 1]; simpa only [twistedPerp, h01.symm, e0, ↓reduceIte] using this
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hJsum
  have hab : a = b := by
    have heq : a • (![1, 1] : R2) + b • (![1, -1] : R2) = c • e0 := by
      calc a • (![1, 1] : R2) + b • (![1, -1] : R2) = J e0 + J e1 := by rw [ha, hb]
        _ = J (e0 + e1) := (map_add J e0 e1).symm
        _ = J (![1, 1] : R2) := by rw [hsum]
        _ = c • e0 := hc.symm
    have h1 := congrFun heq 1; simp [e0] at h1; linarith
  have h12 : e0 + (2 : ℝ) • e1 = (![1, 2] : R2) := by ext i; fin_cases i <;> simp [e0, e1]
  have n0 : closedLine ℝ (![1, 2] : R2) ≠ closedLine ℝ ![1, 0] := closedLine_ne_of_det (by norm_num)
  have n1 : closedLine ℝ (![1, 2] : R2) ≠ closedLine ℝ ![1, 1] := closedLine_ne_of_det (by norm_num)
  have n2 : closedLine ℝ (![1, 2] : R2) ≠ closedLine ℝ ![0, 1] := closedLine_ne_of_det (by norm_num)
  have n3 : closedLine ℝ (![1, 2] : R2) ≠ closedLine ℝ ![1, -1] :=
    closedLine_ne_of_det (by norm_num)
  have hJ12 : J (![1, 2] : R2) ∈ euclidPerp (closedLine ℝ ![1, 2]) := by
    have := hJ_orth ![1, 2]; simpa only [twistedPerp, n0, n1, n2, n3, ↓reduceIte] using this
  have heq := hJ12 ![1, 2] (Submodule.mem_span_singleton_self _)
  have hJ12_val : J (![1, 2] : R2) = ![3 * a, -a] := by
    rw [← h12, map_add, map_smul, ← ha, ← hb, ← hab]; ext i; fin_cases i <;> simp <;> ring
  rw [hJ12_val] at heq; simp at heq; exact ha0 (by linarith)

/-- **Sharpness of the rank hypothesis in the real Kakutani–Mackey theorem.** On `ℝ²`, there
exists an order-reversing involution of the closed-subspace lattice with trivial intersections
that is not the orthogonal complement of any inner product. -/
theorem exists_orthocomplementation_not_inner_fin_two :
    ∃ (perp : ClosedSubmodule ℝ (Fin 2 → ℝ) → ClosedSubmodule ℝ (Fin 2 → ℝ)),
      (∀ X Y, X ≤ Y → perp Y ≤ perp X) ∧ (∀ X, perp (perp X) = X) ∧
      (∀ X, ∀ v ∈ X, v ∈ perp X → v = 0) ∧
      ¬ ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (e : (Fin 2 → ℝ) ≃L[ℝ] H), ∀ (X : ClosedSubmodule ℝ (Fin 2 → ℝ)) (v : Fin 2 → ℝ),
          v ∈ perp X ↔ ∀ u ∈ X, inner ℝ (e u) (e v) = 0 :=
  ⟨twistedPerp, twistedPerp_anti, twistedPerp_inv, twistedPerp_disj,
    fun ⟨_, _, _, _, e, he⟩ ↦ not_realized_twistedPerp e he⟩

end Sharpness

end TauCeti
