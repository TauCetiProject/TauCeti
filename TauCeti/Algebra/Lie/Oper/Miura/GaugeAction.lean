/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.BaseChange
public import TauCeti.Algebra.Lie.Oper.Miura.Basic
public import TauCeti.RingTheory.DifferentialPolynomial.Taylor
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Derivation.Gauge.Curvature
import TauCeti.Algebra.Lie.Oper.Miura.Regular
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.LinearSystem

/-!
# The infinitesimal gauge action on differential polynomials

Let `(h, e, f)` be an `sl₂` triple in a finite-dimensional Lie algebra `𝔤` over a field `K` of
characteristic zero such that `1` is not an eigenvalue of `ad h`. Let `𝔤₀` be the centralizer of `h`
with a basis `a`, and let `𝔫` be the span of the eigenspaces of `ad h` for the eigenvalues at least
`2`. For a principal triple, `𝔤₀` is a Cartan subalgebra and `𝔫` is the nilradical of a Borel
subalgebra.

A family `y` of power series over a commutative `K`-algebra `R` gives the connection
`d/dX + f + ∑ j, y j ⊗ a j`. An element `ξ ∈ R⟦X⟧ ⊗ 𝔫` changes it infinitesimally by
`ξ' + ⁅f + ∑ j, y j ⊗ a j, ξ⁆`, and this change is again tangent to the family of these connections
if it lies in `R⟦X⟧ ⊗ 𝔤₀`. **There is exactly one such `ξ` with a given value `ξ(0) ∈ R ⊗ 𝔫`**
(`IsSl2Triple.existsUnique_mem_layer_two_derivative_add_lie_mem`), by the theory of linear
differential equations.

We apply this to the generic connection, whose coefficients are the Taylor expansions of the
indeterminates `y j` over the algebra of differential polynomials
(`IsSl2Triple.genericMiuraConnection`). Every `z ∈ 𝔫` gives a derivation of this algebra
(`IsSl2Triple.gaugeDerivation`), and `z ↦ t.gaugeDerivation h1 a z` is an action of the Lie algebra
`𝔫` (`IsSl2Triple.gaugeDerivation_lie`). The derivations do not commute with the derivation of the
algebra of differential polynomials, since they depend on the choice of the point `X = 0`.

**An invariant differential polynomial is constant along the fibres of the Miura transformation**:
if the connections of `y` and `y'` have the same normal form, then `P(y)(0) = P(y')(0)` for all `P`
which are killed by the action of `𝔫` (`IsSl2Triple.constantCoeff_lift_eq_of_miura_eq`). Indeed, the
fibre is parametrized by `R ⊗ 𝔫` (`IsSl2Triple.miuraFiberEquiv`), naturally in `R`. So two points of
the fibre are joined by a path in the fibre with polynomial coefficients. By the chain rule
(`IsSl2Triple.apply_constantCoeff_lift_eq_sum_gaugeDerivation`) the derivative of `P` along this
path vanishes.

## Main definitions

* `IsSl2Triple.genericMiuraConnection`: the generic connection `f + ∑ j, y j ⊗ a j`.
* `IsSl2Triple.gaugeDerivation`: the derivation of the differential polynomials attached to `z ∈ 𝔫`.

## Main results

* `IsSl2Triple.existsUnique_mem_layer_two_derivative_add_lie_mem`: the infinitesimal gauge
  transformations that preserve the family of connections `d/dX + f + ∑ j, y j ⊗ a j`.
* `IsSl2Triple.gaugeDerivation_eq_iff`: the characterization of the derivation attached to `z`.
* `IsSl2Triple.gaugeDerivation_lie`: these derivations form an action of `𝔫`.
* `IsSl2Triple.apply_constantCoeff_lift_eq_sum_gaugeDerivation`: the chain rule.
* `IsSl2Triple.constantCoeff_lift_eq_of_miura_eq`: invariant differential polynomials are constant
  along the fibres of the Miura transformation.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §8.2.
-/

public section

open LieAlgebra TauCeti TauCeti.DifferentialPolynomial
open scoped TensorProduct PowerSeries

namespace IsSl2Triple

variable {K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] {h e f : 𝔤} (t : IsSl2Triple h e f)

section Horizontal

variable {R : Type*} [CommRing R] [Algebra K R]

include t in
/-- **The infinitesimal gauge transformations that preserve the generic Miura form.** Let `1` not be
an eigenvalue of `ad h` and let `u ∈ R⟦X⟧ ⊗ 𝔤₀`, where `𝔤₀` is the centralizer of `h`. Every
`x₀ ∈ R ⊗ 𝔤` of weight at least `2` is the value at `X = 0` of exactly one `x ∈ R⟦X⟧ ⊗ 𝔤` of weight
at least `2` such that `x' + ⁅f + u, x⁆` lies in `R⟦X⟧ ⊗ 𝔤₀`. -/
theorem existsUnique_mem_layer_two_derivative_add_lie_mem (h1 : (ad K 𝔤 h).eigenspace 1 = ⊥)
    {u : R⟦X⟧ ⊗[K] 𝔤} (hu : u ∈ ((ad K 𝔤 h).eigenspace 0).baseChange R⟦X⟧) {x₀ : R ⊗[K] 𝔤}
    (hx₀ : x₀ ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R) :
    ∃! x, x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R⟦X⟧ ∧
      ExtendScalars.map (PowerSeries.constantCoeffAlgHom K) LieHom.id x = x₀ ∧
      Lie.Derivation.ofDerivation 𝔤 (PowerSeries.derivative.restrictScalars K) x +
        ⁅1 ⊗ₜ f + u, x⁆ ∈ ((ad K 𝔤 h).eigenspace 0).baseChange R⟦X⟧ := by
  let := Algebra.compHom R (algebraMap ℚ K)
  have h12 : (LieFiltration.ofEigenspaceAd K h).layer (0 + 1) =
      (LieFiltration.ofEigenspaceAd K h).layer 2 := by
    rw [LieFiltration.ofEigenspaceAd_layer_eq_eigenspace_sup, zero_add, Int.cast_one, h1,
      bot_sup_eq, one_add_one_eq_two]
  have hcompl := t.isCompl_ofEigenspaceAd_layer_layer_neg (K := K) 0
  rw [h12] at hcompl
  have key := PowerSeries.existsUnique_mem_baseChange_derivative_add_mem hcompl
    (ad R⟦X⟧ (R⟦X⟧ ⊗[K] 𝔤) (1 ⊗ₜ f + u)) hx₀
  refine (existsUnique_congr fun x ↦ ?_).1 key
  refine and_congr_right fun hx ↦ ?_
  rw [ExtendScalars.map_lieHomId_eq_rTensor, ad_apply, add_lie, ← Lie.Derivation.ofDerivation_apply]
  refine and_congr_right fun _ ↦ ?_
  -- The element has nonnegative weight, so it has nonpositive weight only if it has weight `0`.
  have hfx : ⁅(1 : R⟦X⟧) ⊗ₜ[K] f, x⁆ ∈
      ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange R⟦X⟧ :=
    LieFiltration.lie_mem_baseChange_layer _ (by norm_num)
      (Submodule.tmul_mem_baseChange_of_mem 1 t.f_mem_ofEigenspaceAd_layer_neg_two) hx
  have hux : ⁅u, x⁆ ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange R⟦X⟧ :=
    LieFiltration.lie_mem_baseChange_layer _ (by norm_num) (Submodule.baseChange_mono _
      (LieFiltration.eigenspace_ad_zero_le_ofEigenspaceAd_layer_zero h) hu) hx
  have h0 := add_mem (Submodule.baseChange_mono R⟦X⟧
    ((LieFiltration.ofEigenspaceAd K h).antitone zero_le_two)
    (Lie.Derivation.ofDerivation_mem_baseChange (PowerSeries.derivative.restrictScalars K) hx))
    (add_mem hfx hux)
  have hinf := LieFiltration.ofEigenspaceAd_layer_inf_layer_neg (R := K) h 0
  rw [Int.cast_zero] at hinf
  rw [← hinf, Submodule.baseChange_inf_of_flat, Submodule.mem_inf, and_iff_right h0]

end Horizontal

section Action

variable {μ : Type*} [Fintype μ]

/-- The generic Miura connection `f + ∑ j, y j ⊗ a j`, whose coefficients are the Taylor expansions
of the indeterminates `y j`. -/
noncomputable def genericMiuraConnection (f : 𝔤) (a : μ → 𝔤) :
    (DifferentialPolynomial K μ)⟦X⟧ ⊗[K] 𝔤 :=
  sliceConnection f a fun j ↦ (deriv K μ).formalTaylor (MvPolynomial.X (j, 0))

omit [FiniteDimensional K 𝔤] in
/-- The generic Miura connection in terms of `TauCeti.sliceConnection`. -/
theorem genericMiuraConnection_def (f : 𝔤) (a : μ → 𝔤) :
    genericMiuraConnection (K := K) f a =
      sliceConnection f a fun j ↦ (deriv K μ).formalTaylor (MvPolynomial.X (j, 0)) :=
  (rfl)

omit [CharZero K] [FiniteDimensional K 𝔤] in
/-- The combinations of a basis of the centralizer of `h` have coefficients in it. -/
private theorem sum_tmul_mem {B : Type*} [CommRing B] [Algebra K B]
    (a : Module.Basis μ K ((ad K 𝔤 h).eigenspace 0)) (y : μ → B) :
    ∑ j, y j ⊗ₜ[K] (a j : 𝔤) ∈ ((ad K 𝔤 h).eigenspace 0).baseChange B :=
  sum_mem fun j _ ↦ Submodule.tmul_mem_baseChange_of_mem _ (a j).property

omit [CharZero K] [FiniteDimensional K 𝔤] in
/-- The coordinates in a basis of the centralizer of `h` are unique. -/
private theorem eq_of_sum_tmul_eq {B : Type*} [CommRing B] [Algebra K B]
    (a : Module.Basis μ K ((ad K 𝔤 h).eigenspace 0)) {y y' : μ → B}
    (hy : ∑ j, y j ⊗ₜ[K] (a j : 𝔤) = ∑ j, y' j ⊗ₜ[K] (a j : 𝔤)) : y = y' :=
  (Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange a (sum_tmul_mem a y)).unique rfl hy

variable (h1 : (ad K 𝔤 h).eigenspace 1 = ⊥) (a : Module.Basis μ K ((ad K 𝔤 h).eigenspace 0))

/-- `D` is the infinitesimal gauge transformation with the initial value `z`. -/
private def IsGauge (h f : 𝔤) (a : Module.Basis μ K ((ad K 𝔤 h).eigenspace 0)) (z : 𝔤)
    (D : Derivation K (DifferentialPolynomial K μ) (DifferentialPolynomial K μ)) : Prop :=
  ∃ x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange (DifferentialPolynomial K μ)⟦X⟧,
    ExtendScalars.map (PowerSeries.constantCoeffAlgHom K :
        (DifferentialPolynomial K μ)⟦X⟧ →ₐ[K] DifferentialPolynomial K μ) LieHom.id x = 1 ⊗ₜ z ∧
    Lie.Derivation.ofDerivation 𝔤 D.mapCoeffsPowerSeries
        (genericMiuraConnection f fun j ↦ (a j : 𝔤)) =
      Lie.Derivation.ofDerivation 𝔤 (PowerSeries.derivative.restrictScalars K) x +
        ⁅genericMiuraConnection (K := K) f fun j ↦ (a j : 𝔤), x⁆

include t h1 in
private theorem existsUnique_isGauge {z : 𝔤} (hz : z ∈ (LieFiltration.ofEigenspaceAd K h).layer 2) :
    ∃! D, IsGauge h f a z D := by
  obtain ⟨x, ⟨hx, hx0, hx'⟩, hxu⟩ := t.existsUnique_mem_layer_two_derivative_add_lie_mem h1
    (sum_tmul_mem a fun j ↦ (deriv K μ).formalTaylor (MvPolynomial.X (j, 0)))
    (Submodule.tmul_mem_baseChange_of_mem (1 : DifferentialPolynomial K μ) hz)
  rw [← sliceConnection_def, ← genericMiuraConnection_def] at hx'
  obtain ⟨g, hg, hgu⟩ := Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange a hx'
  obtain ⟨D, hD, hDu⟩ := existsUnique_mapCoeffsPowerSeries_formalTaylor_eq g
  refine ⟨D, ⟨x, hx, hx0, ?_⟩, fun D' ⟨y, hy, hy0, hyD⟩ ↦ hDu D' fun j ↦ ?_⟩
  · rw [hg, genericMiuraConnection_def, ofDerivation_sliceConnection]
    simp only [hD]
  · rw [genericMiuraConnection_def, ofDerivation_sliceConnection,
      ← genericMiuraConnection_def] at hyD
    have hyx : y = x := hxu y ⟨hy, hy0, by
      rw [← sliceConnection_def, ← genericMiuraConnection_def, ← hyD]
      exact sum_tmul_mem a _⟩
    exact congrFun (hgu _ (by rw [← hyx, ← hyD])) j

omit [CharZero K] [FiniteDimensional K 𝔤] in
private theorem map_constantCoeff_ofDerivation_mapCoeffs {R : Type*} [CommRing R] [Algebra K R]
    (D : Derivation K R R) (x : R⟦X⟧ ⊗[K] 𝔤) :
    ExtendScalars.map (PowerSeries.constantCoeffAlgHom K) LieHom.id
        (Lie.Derivation.ofDerivation 𝔤 D.mapCoeffsPowerSeries x) =
      Lie.Derivation.ofDerivation 𝔤 D
        (ExtendScalars.map (PowerSeries.constantCoeffAlgHom K) LieHom.id x) :=
  (Lie.Derivation.ofDerivation_map _ (fun _ ↦ by simp) _ x).symm

omit [CharZero K] [FiniteDimensional K 𝔤] in
private theorem lie_ofDerivation_derivative_mapCoeffs {R : Type*} [CommRing R] [Algebra K R]
    (D : Derivation K R R) :
    ⁅Lie.Derivation.ofDerivation 𝔤
        (PowerSeries.derivative.restrictScalars K : Derivation K R⟦X⟧ R⟦X⟧),
      Lie.Derivation.ofDerivation 𝔤 D.mapCoeffsPowerSeries⁆ = 0 := by
  rw [← LieHom.map_lie, show ⁅_, D.mapCoeffsPowerSeries⁆ = 0 from ?_, map_zero]
  ext1 F
  simp [Derivation.commutator_apply, D.mapCoeffsPowerSeries_derivative]

omit [FiniteDimensional K 𝔤] in
private theorem IsGauge.lie {z w : 𝔤}
    {D E : Derivation K (DifferentialPolynomial K μ) (DifferentialPolynomial K μ)}
    (hD : IsGauge h f a z D) (hE : IsGauge h f a w E) : IsGauge h f a ⁅z, w⁆ ⁅D, E⁆ := by
  obtain ⟨x, hx, hx0, hxD⟩ := hD
  obtain ⟨y, hy, hy0, hyE⟩ := hE
  refine ⟨Lie.Derivation.ofDerivation 𝔤 D.mapCoeffsPowerSeries y -
    Lie.Derivation.ofDerivation 𝔤 E.mapCoeffsPowerSeries x + ⁅x, y⁆,
    add_mem (sub_mem (Lie.Derivation.ofDerivation_mem_baseChange _ hy)
      (Lie.Derivation.ofDerivation_mem_baseChange _ hx))
      (LieFiltration.lie_mem_baseChange_layer _ (by norm_num) hx hy), ?_, ?_⟩
  · rw [map_add, map_sub, map_constantCoeff_ofDerivation_mapCoeffs,
      map_constantCoeff_ofDerivation_mapCoeffs, LieHom.map_lie, hx0, hy0]
    simp [Lie.Derivation.ofDerivation_apply]
  · rw [Derivation.mapCoeffsPowerSeries_lie, LieHom.map_lie]
    exact LieDerivation.lie_apply_eq_apply_add_lie (lie_ofDerivation_derivative_mapCoeffs D)
      (lie_ofDerivation_derivative_mapCoeffs E) hxD hyE

/-- **The infinitesimal gauge action on differential polynomials.** Let `1` not be an eigenvalue of
`ad h` and let `a` be a basis of the centralizer of `h`. To an element `z` of weight at least `2` we
attach the derivation `D` of the differential polynomials in the `y j` with
`D ω = x' + ⁅ω, x⁆`. Here `ω = f + ∑ j, y j ⊗ a j` is the generic Miura connection, and `x` is the
element of weight at least `2` with `x(0) = z` for which the right-hand side has coefficients in the
centralizer of `h`. See `IsSl2Triple.gaugeDerivation_eq_iff`. -/
noncomputable def gaugeDerivation : (LieFiltration.ofEigenspaceAd K h).layer 2 →ₗ[K]
    Derivation K (DifferentialPolynomial K μ) (DifferentialPolynomial K μ) where
  toFun z := (t.existsUnique_isGauge h1 a z.property).choose
  map_add' z w := by
    refine ((t.existsUnique_isGauge h1 a (z + w).property).choose_spec.2 _ ?_).symm
    obtain ⟨x, hx, hx0, hxD⟩ := (t.existsUnique_isGauge h1 a z.property).choose_spec.1
    obtain ⟨y, hy, hy0, hyE⟩ := (t.existsUnique_isGauge h1 a w.property).choose_spec.1
    refine ⟨x + y, add_mem hx hy, by rw [map_add, hx0, hy0, ← TensorProduct.tmul_add]; rfl, ?_⟩
    rw [Derivation.mapCoeffsPowerSeries_add, map_add, LieDerivation.add_apply, hxD, hyE, map_add,
      add_add_add_comm]
    exact congrArg _ (lie_add (genericMiuraConnection (K := K) f fun j ↦ (a j : 𝔤)) x y).symm
  map_smul' c z := by
    refine ((t.existsUnique_isGauge h1 a (c • z).property).choose_spec.2 _ ?_).symm
    obtain ⟨x, hx, hx0, hxD⟩ := (t.existsUnique_isGauge h1 a z.property).choose_spec.1
    refine ⟨c • x, Submodule.smul_of_tower_mem _ c hx, by
      rw [map_smul, hx0, ← TensorProduct.tmul_smul]; rfl, ?_⟩
    rw [RingHom.id_apply, Derivation.mapCoeffsPowerSeries_smul, map_smul, LieDerivation.smul_apply,
      hxD, map_smul, smul_add]
    exact congrArg _ (lie_smul c (genericMiuraConnection (K := K) f fun j ↦ (a j : 𝔤)) x).symm

private theorem isGauge_gaugeDerivation (z : (LieFiltration.ofEigenspaceAd K h).layer 2) :
    IsGauge h f a z (t.gaugeDerivation h1 a z) :=
  (t.existsUnique_isGauge h1 a z.property).choose_spec.1

/-- **The infinitesimal gauge action is characterized by its effect on the generic Miura
connection**: `D` is the derivation attached to `z` if and only if its coefficientwise action on the
generic Miura connection is the infinitesimal gauge transformation along some `x` of weight at least
`2` with `x(0) = z`. -/
theorem gaugeDerivation_eq_iff {z : (LieFiltration.ofEigenspaceAd K h).layer 2}
    {D : Derivation K (DifferentialPolynomial K μ) (DifferentialPolynomial K μ)} :
    t.gaugeDerivation h1 a z = D ↔
      ∃ x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange
          (DifferentialPolynomial K μ)⟦X⟧,
        ExtendScalars.map (PowerSeries.constantCoeffAlgHom K :
            (DifferentialPolynomial K μ)⟦X⟧ →ₐ[K] DifferentialPolynomial K μ) LieHom.id x =
          1 ⊗ₜ (z : 𝔤) ∧
        Lie.Derivation.ofDerivation 𝔤 D.mapCoeffsPowerSeries
            (genericMiuraConnection f fun j ↦ (a j : 𝔤)) =
          Lie.Derivation.ofDerivation 𝔤 (PowerSeries.derivative.restrictScalars K) x +
            ⁅genericMiuraConnection (K := K) f fun j ↦ (a j : 𝔤), x⁆ := by
  -- The right-hand side is `IsGauge h f a z D` by definition.
  refine ⟨fun hD ↦ hD ▸ t.isGauge_gaugeDerivation h1 a z, fun hD ↦ ?_⟩
  exact (t.existsUnique_isGauge h1 a z.property).unique (t.isGauge_gaugeDerivation h1 a z) hD

/-- **The infinitesimal gauge transformations form an action**: the bracket of elements of weight at
least `2` acts by the commutator of derivations. -/
theorem gaugeDerivation_lie (z w : (LieFiltration.ofEigenspaceAd K h).layer 2)
    (hzw : ⁅(z : 𝔤), (w : 𝔤)⁆ ∈ (LieFiltration.ofEigenspaceAd K h).layer 2) :
    t.gaugeDerivation h1 a ⟨⁅(z : 𝔤), (w : 𝔤)⁆, hzw⟩ =
      ⁅t.gaugeDerivation h1 a z, t.gaugeDerivation h1 a w⁆ :=
  (t.gaugeDerivation_eq_iff h1 a).2
    ((t.isGauge_gaugeDerivation h1 a z).lie a (t.isGauge_gaugeDerivation h1 a w))

variable {R : Type*} [CommRing R] [Algebra K R]

/-- The solution `x` in the definition of the derivation attached to `z`, moved to the point of the
differential polynomials given by a family `y` of power series. -/
private theorem exists_derivative_add_lie_eq (z : (LieFiltration.ofEigenspaceAd K h).layer 2)
    (y : μ → R⟦X⟧) : ∃ x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R⟦X⟧,
      ExtendScalars.map (PowerSeries.constantCoeffAlgHom K : R⟦X⟧ →ₐ[K] R) LieHom.id x =
        1 ⊗ₜ (z : 𝔤) ∧
      Lie.Derivation.ofDerivation 𝔤 (PowerSeries.derivative.restrictScalars K) x +
          ⁅(sliceConnection f (fun j ↦ (a j : 𝔤)) y : R⟦X⟧ ⊗[K] 𝔤), x⁆ =
        ∑ j, PowerSeries.map (PowerSeries.constantCoeff.comp
            (lift (PowerSeries.derivative.restrictScalars K) y :
              DifferentialPolynomial K μ →+* R⟦X⟧))
          ((t.gaugeDerivation h1 a z).mapCoeffsPowerSeries
            ((deriv K μ).formalTaylor (MvPolynomial.X (j, 0)))) ⊗ₜ (a j : 𝔤) := by
  let φ : DifferentialPolynomial K μ →ₐ[K] R :=
    (PowerSeries.constantCoeffAlgHom K).comp (lift (PowerSeries.derivative.restrictScalars K) y)
  have hφ (F : (DifferentialPolynomial K μ)⟦X⟧) : PowerSeries.mapAlgHom φ F = PowerSeries.map
      (PowerSeries.constantCoeff.comp (lift (PowerSeries.derivative.restrictScalars K) y :
        DifferentialPolynomial K μ →+* R⟦X⟧)) F := by
    ext n
    simp [φ, PowerSeries.mapAlgHom_apply]
  have hcomp : (PowerSeries.constantCoeffAlgHom K).comp (PowerSeries.mapAlgHom φ) =
      φ.comp (PowerSeries.constantCoeffAlgHom K) := by
    ext F
    simp [PowerSeries.mapAlgHom_apply]
  have hω : ExtendScalars.map (PowerSeries.mapAlgHom φ) LieHom.id
      (genericMiuraConnection f fun j ↦ (a j : 𝔤)) = sliceConnection f (fun j ↦ (a j : 𝔤)) y := by
    rw [genericMiuraConnection_def, map_sliceConnection]
    exact congrArg _ (funext fun j ↦ (hφ _).trans (map_formalTaylor_X y j))
  obtain ⟨x, hx, hx0, hxD⟩ := t.isGauge_gaugeDerivation h1 a z
  have hφx : ExtendScalars.map (PowerSeries.mapAlgHom φ) LieHom.id x ∈
      ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R⟦X⟧ :=
    ExtendScalars.map_mem_baseChange _ le_rfl hx
  refine ⟨_, hφx, ?_, ?_⟩
  · rw [ExtendScalars.map_map, hcomp, ← ExtendScalars.map_map, hx0]
    simp
  · rw [← hω, ← LieHom.map_lie, Lie.Derivation.ofDerivation_map _
      (PowerSeries.derivative_restrictScalars_mapAlgHom φ), ← map_add, ← hxD,
      genericMiuraConnection_def, ofDerivation_sliceConnection, map_sum]
    simp only [ExtendScalars.map_apply_tmul, LieHom.id_apply, hφ]

/-- **The chain rule for the infinitesimal gauge action.** Let `∂` be a derivation of `R` and let
`y` be a family of power series over `R` such that `∂` changes the connection
`d/dX + f + ∑ j, y j ⊗ a j` by the infinitesimal gauge transformation along an element `ξ` of weight
at least `2`. If `ξ(0) = ∑ c i ⊗ z i`, then `∂` acts on the values `P(y)(0)` of the differential
polynomials as the combination `∑ c i • t.gaugeDerivation h1 a (z i)`. -/
theorem apply_constantCoeff_lift_eq_sum_gaugeDerivation {y : μ → R⟦X⟧} (E : Derivation K R R)
    {ξ : R⟦X⟧ ⊗[K] 𝔤} (hξ : ξ ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R⟦X⟧)
    (hE : Lie.Derivation.ofDerivation 𝔤 E.mapCoeffsPowerSeries
        (sliceConnection f (fun j ↦ (a j : 𝔤)) y) =
      Lie.Derivation.ofDerivation 𝔤 (PowerSeries.derivative.restrictScalars K) ξ +
        ⁅(sliceConnection f (fun j ↦ (a j : 𝔤)) y : R⟦X⟧ ⊗[K] 𝔤), ξ⁆)
    {κ : Type*} (s : Finset κ) (c : κ → R) (z : κ → (LieFiltration.ofEigenspaceAd K h).layer 2)
    (hξ0 : ExtendScalars.map (PowerSeries.constantCoeffAlgHom K : R⟦X⟧ →ₐ[K] R) LieHom.id ξ =
      ∑ i ∈ s, c i ⊗ₜ (z i : 𝔤)) (P : DifferentialPolynomial K μ) :
    E (PowerSeries.constantCoeff (lift (PowerSeries.derivative.restrictScalars K) y P)) =
      ∑ i ∈ s, c i * PowerSeries.constantCoeff (lift (PowerSeries.derivative.restrictScalars K) y
        (t.gaugeDerivation h1 a (z i) P)) := by
  let δ : Derivation K R⟦X⟧ R⟦X⟧ := PowerSeries.derivative.restrictScalars K
  let ω : R⟦X⟧ ⊗[K] 𝔤 := sliceConnection f (fun j ↦ (a j : 𝔤)) y
  have hω : ω = 1 ⊗ₜ f + ∑ j, y j ⊗ₜ (a j : 𝔤) := sliceConnection_def _ _ _
  choose x hx hx0 hxD using fun i ↦ t.exists_derivative_add_lie_eq h1 a (z i) y
  have hsum : Lie.Derivation.ofDerivation 𝔤 δ (∑ i ∈ s, PowerSeries.C (c i) • x i) +
      ⁅ω, ∑ i ∈ s, PowerSeries.C (c i) • x i⁆ =
        ∑ i ∈ s, PowerSeries.C (c i) • (Lie.Derivation.ofDerivation 𝔤 δ (x i) + ⁅ω, x i⁆) := by
    rw [map_sum, lie_sum (L := R⟦X⟧ ⊗[K] 𝔤) (M := R⟦X⟧ ⊗[K] 𝔤), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Lie.Derivation.ofDerivation_leibniz, lie_smul (PowerSeries.C (c i)) ω (x i), smul_add]
    simp [δ]
  -- By uniqueness `ξ` is the corresponding combination of the `x i`.
  have hξx : ξ = ∑ i ∈ s, PowerSeries.C (c i) • x i := by
    refine (t.existsUnique_mem_layer_two_derivative_add_lie_mem h1 (sum_tmul_mem a y)
      (x₀ := ∑ i ∈ s, c i ⊗ₜ (z i : 𝔤)) (sum_mem fun i _ ↦
        Submodule.tmul_mem_baseChange_of_mem _ (z i).property)).unique
      ⟨hξ, hξ0, ?_⟩ ⟨sum_mem fun i _ ↦ Submodule.smul_mem _ _ (hx i), ?_, ?_⟩
    · rw [← hω, ← hE, ofDerivation_sliceConnection]
      exact sum_tmul_mem a _
    · simp [ExtendScalars.map_smulₛₗ, hx0, TensorProduct.smul_tmul']
    · rw [← hω, hsum]
      refine sum_mem fun i _ ↦ Submodule.smul_mem _ _ ?_
      rw [hxD]
      exact sum_tmul_mem a _
  refine apply_constantCoeff_lift_eq_sum E s c _ (fun j ↦ ?_) P
  rw [ofDerivation_sliceConnection, hξx, hsum] at hE
  simp only [ω, δ, hxD, Finset.smul_sum, TensorProduct.smul_tmul'] at hE
  rw [Finset.sum_comm] at hE
  simp only [← TensorProduct.sum_tmul] at hE
  simpa only [smul_eq_mul] using congrFun (eq_of_sum_tmul_eq a hE) j

/-- Let `P` be invariant under the infinitesimal gauge action. If a derivation `E` of `R` kills the
coefficients of the connection `d/dX + A`, then it kills the value `P(y)(0)` for every gauge
transform `d/dX + f + ∑ j, y j ⊗ a j` of this connection by an element of weight at least `2`. -/
private theorem apply_constantCoeff_lift_eq_zero {P : DifferentialPolynomial K μ}
    (hP : ∀ z, t.gaugeDerivation h1 a z P = 0) (E : Derivation K R R) {A x : R⟦X⟧ ⊗[K] 𝔤}
    (hA : Lie.Derivation.ofDerivation 𝔤 E.mapCoeffsPowerSeries A = 0)
    (hx : x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R⟦X⟧) {y : μ → R⟦X⟧}
    (hxy : (Lie.Derivation.ofDerivation 𝔤 (PowerSeries.derivative.restrictScalars K)).expGauge x A =
      sliceConnection f (fun j ↦ (a j : 𝔤)) y) :
    E (PowerSeries.constantCoeff (lift (PowerSeries.derivative.restrictScalars K) y P)) = 0 := by
  have hE := LieDerivation.apply_expGauge_of_apply_eq_zero _ _
    (lie_ofDerivation_derivative_mapCoeffs E) x hA
  rw [hxy] at hE
  have hξ : (Lie.Derivation.ofDerivation 𝔤 E.mapCoeffsPowerSeries).expGauge x 0 ∈
      ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R⟦X⟧ := by
    refine LieDerivation.expGauge_mem (S := (((LieFiltration.ofEigenspaceAd K h).layer 2
      ).baseChange R⟦X⟧).restrictScalars K) _
      (fun v hv ↦ LieFiltration.lie_mem_baseChange_layer _ (by norm_num) hx hv) (zero_mem _) ?_
    rw [lie_zero, zero_sub]
    exact neg_mem (Lie.Derivation.ofDerivation_mem_baseChange _ hx)
  have hξ0 : ExtendScalars.map (PowerSeries.constantCoeffAlgHom K : R⟦X⟧ →ₐ[K] R) LieHom.id
      ((Lie.Derivation.ofDerivation 𝔤 E.mapCoeffsPowerSeries).expGauge x 0) ∈
        ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R :=
    ExtendScalars.map_mem_baseChange _ le_rfl hξ
  obtain ⟨c, hc, -⟩ := Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange
    (Module.finBasis K ((LieFiltration.ofEigenspaceAd K h).layer 2)) hξ0
  simpa [hP] using
    t.apply_constantCoeff_lift_eq_sum_gaugeDerivation h1 a E hξ hE Finset.univ c _ hc P

/-- The value of an invariant differential polynomial at the two ends of a path in a fibre of the
Miura transformation is the same. The path has coefficients in an `R`-algebra `B` with a parameter
`s`, two homomorphisms `ε₀` and `ε₁` to `R` with `ε₀ s = 0` and `ε₁ s = 1`, and an `R`-linear
derivation `E` with `ε₀ = ε₁` on its kernel. -/
private theorem constantCoeff_lift_eq_of_path {B : Type*} [CommRing B] [Algebra K B]
    (ι : R →ₐ[K] B) (s : B) (ε₀ ε₁ : B →ₐ[K] R) (hι₀ : ε₀.comp ι = AlgHom.id K R)
    (hι₁ : ε₁.comp ι = AlgHom.id K R) (hs₀ : ε₀ s = 0) (hs₁ : ε₁ s = 1) (E : Derivation K B B)
    (hEι : ∀ b, E (ι b) = 0) (hE : ∀ b, E b = 0 → ε₀ b = ε₁ b) {P : DifferentialPolynomial K μ}
    (hP : ∀ z, t.gaugeDerivation h1 a z P = 0) {y y' : μ → R⟦X⟧}
    (hy : t.miura (PowerSeries.derivative.restrictScalars K) (∑ j, y j ⊗ₜ (a j : 𝔤)) =
      t.miura (PowerSeries.derivative.restrictScalars K) (∑ j, y' j ⊗ₜ (a j : 𝔤))) :
    PowerSeries.constantCoeff (lift (PowerSeries.derivative.restrictScalars K) y P) =
      PowerSeries.constantCoeff (lift (PowerSeries.derivative.restrictScalars K) y' P) := by
  let q := t.miura (PowerSeries.derivative.restrictScalars K) (∑ j, y j ⊗ₜ (a j : 𝔤))
  have hq : q ∈ (ad K 𝔤 e).ker.baseChange R⟦X⟧ := t.miura_mem_ker_ad_e _
    (Submodule.baseChange_mono _
      (LieFiltration.eigenspace_ad_zero_le_ofEigenspaceAd_layer_zero h) (sum_tmul_mem a y))
  -- The two points of the fibre over `q` correspond to elements `x₀` and `x₁`.
  obtain ⟨x₀, hx₀⟩ := (t.miuraFiberEquiv h1 hq).surjective ⟨_, sum_tmul_mem a y, rfl⟩
  obtain ⟨x₁, hx₁⟩ := (t.miuraFiberEquiv h1 hq).surjective ⟨_, sum_tmul_mem a y', hy.symm⟩
  -- The path is the point over `B` that corresponds to `x₀ + s (x₁ - x₀)`.
  have hqι : ExtendScalars.map (PowerSeries.mapAlgHom ι) LieHom.id q ∈
      (ad K 𝔤 e).ker.baseChange B⟦X⟧ := ExtendScalars.map_mem_baseChange _ le_rfl hq
  let xs : ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B :=
    ⟨ExtendScalars.map ι LieHom.id (x₀ : R ⊗[K] 𝔤) +
      s • ExtendScalars.map ι LieHom.id ((x₁ - x₀ : ((LieFiltration.ofEigenspaceAd K h).layer 2
        ).baseChange R) : R ⊗[K] 𝔤),
      add_mem (ExtendScalars.map_mem_baseChange ι le_rfl x₀.property)
        (Submodule.smul_mem _ _ (ExtendScalars.map_mem_baseChange ι le_rfl (x₁ - x₀).property))⟩
  obtain ⟨us, hus⟩ : ∃ us, t.miuraFiberEquiv h1 hqι xs = us := ⟨_, rfl⟩
  obtain ⟨ys, hys, -⟩ := Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange a us.property.1
  have hend (ε : B →ₐ[K] R) (hει : ε.comp ι = AlgHom.id K R)
      {v : ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange R} {w : μ → R⟦X⟧}
      (hw : ∑ j, w j ⊗ₜ (a j : 𝔤) = (t.miuraFiberEquiv h1 hq v : R⟦X⟧ ⊗[K] 𝔤))
      (hv : v = x₀ + ε s • (x₁ - x₀)) :
      PowerSeries.constantCoeff (lift (PowerSeries.derivative.restrictScalars K) w P) =
        ε (PowerSeries.constantCoeff (lift (PowerSeries.derivative.restrictScalars K) ys P)) := by
    have hειX : (PowerSeries.mapAlgHom ε).comp (PowerSeries.mapAlgHom ι) = AlgHom.id K R⟦X⟧ := by
      ext F n
      simpa [PowerSeries.mapAlgHom_apply] using DFunLike.congr_fun hει (PowerSeries.coeff n F)
    have h := t.map_miuraFiberEquiv h1 ε hqι hq (x₀ := xs) (x₀' := v)
      (by simp [ExtendScalars.map_map, hειX])
      (by simp [xs, hv, ExtendScalars.map_map, ExtendScalars.map_smulₛₗ, hει])
    rw [hus, hys, ← hw, map_sum] at h
    simp only [ExtendScalars.map_apply_tmul, LieHom.id_apply] at h
    rw [← eq_of_sum_tmul_eq a h, ← map_lift _ (PowerSeries.mapAlgHom ε) fun F ↦
      (PowerSeries.derivative_restrictScalars_mapAlgHom ε F).symm]
    simp [PowerSeries.mapAlgHom_apply]
  -- The value of `P` is constant on the path, since the connection `f + q` does not depend on `s`.
  obtain ⟨x, hx, -, hxu⟩ := (t.miuraFiberEquiv_eq_iff h1 hqι).1 hus
  rw [hys, ← sliceConnection_def] at hxu
  have hq0 : Lie.Derivation.ofDerivation 𝔤 E.mapCoeffsPowerSeries
      (1 ⊗ₜ f + ExtendScalars.map (PowerSeries.mapAlgHom ι) LieHom.id q) = 0 := by
    rw [map_add, Lie.Derivation.ofDerivation_map (d := 0) _ fun F ↦ ?_]
    · simp [Lie.Derivation.ofDerivation_apply]
    · ext1 n
      simp [hEι, PowerSeries.mapAlgHom_apply]
  rw [hend ε₀ hι₀ (v := x₀) (by rw [hx₀]) (by simp [hs₀]),
    hend ε₁ hι₁ (v := x₁) (by rw [hx₁]) (by simp [hs₁]),
    hE _ (t.apply_constantCoeff_lift_eq_zero h1 a hP E hq0 hx hxu)]

open Polynomial in
/-- **Differential polynomials that are invariant under the infinitesimal gauge action are constant
along the fibres of the Miura transformation.** Let `P` be killed by the derivations attached to all
elements of weight at least `2`, and let `y` and `y'` be families of power series such that
`∑ j, y j ⊗ a j` and `∑ j, y' j ⊗ a j` have the same Miura transform. Then the power series `P(y)`
and `P(y')` have the same constant coefficient. -/
theorem constantCoeff_lift_eq_of_miura_eq {P : DifferentialPolynomial K μ}
    (hP : ∀ z, t.gaugeDerivation h1 a z P = 0) {y y' : μ → R⟦X⟧}
    (hy : t.miura (PowerSeries.derivative.restrictScalars K) (∑ j, y j ⊗ₜ (a j : 𝔤)) =
      t.miura (PowerSeries.derivative.restrictScalars K) (∑ j, y' j ⊗ₜ (a j : 𝔤))) :
    PowerSeries.constantCoeff (lift (PowerSeries.derivative.restrictScalars K) y P) =
      PowerSeries.constantCoeff (lift (PowerSeries.derivative.restrictScalars K) y' P) := by
  let := Algebra.compHom R (algebraMap ℚ K)
  have : HasUniqueDiv R := .of_module_rat R
  refine t.constantCoeff_lift_eq_of_path h1 a (B := R[X]) Polynomial.CAlgHom X
    ((Polynomial.aeval 0).restrictScalars K) ((Polynomial.aeval 1).restrictScalars K)
    (by ext; simp) (by ext; simp) (by simp) (by simp) (Polynomial.derivative'.restrictScalars K)
    (fun b ↦ by simp) (fun F hF ↦ ?_) hP hy
  rw [Polynomial.eq_C_of_derivative_eq_zero (p := F) (by simpa using hF)]
  simp

end Action

end IsSl2Triple
