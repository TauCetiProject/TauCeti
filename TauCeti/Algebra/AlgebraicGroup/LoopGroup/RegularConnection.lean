/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.GaugeGroupoid
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Jet
-- API for users of this file: the instance that the 2-fibre products below are groupoids.
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.MapBase
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.TorsorDerivation
import TauCeti.CategoryTheory.Equivalence.Trans
import TauCeti.RingTheory.Derivation.FormalFlow
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.TensorProduct.Injective

/-!
# Regular connections and their isomorphisms over the punctured disc

Let `G` be the affine group over a commutative ring `k` with commutative coordinate Hopf algebra
`H`, and let `R` be a commutative `k`-algebra. A connection on the trivial `G`-torsor over the
formal disc `Spec R⟦t⟧` is `d + A dt` with `A` a tangent vector in `Lie(G)(R⟦t⟧)`. Its restriction
to the punctured disc `Spec R⸨t⸩` is a **regular** connection there. The positive loops
`g ∈ G(R⟦t⟧)` act on the former by gauge transformations, and all loops `g ∈ G(R⸨t⸩)` act on the
latter. No finiteness or smoothness is asked of `G`.

**Horizontal trivialisation.** Over a `ℚ`-algebra `R`, every connection on the disc is gauge
equivalent to the trivial one, by a gauge transformation with any prescribed value in `G(R)` at
`t = 0`. For `GL_n` one solves `g' = g A` recursively, coefficient by coefficient. For a general
affine group there are no matrices, and the solution is written down instead: `A` gives a
derivation `T` of the coordinate ring `R⟦t⟧ ⊗ H` of the trivial torsor, namely `d/dt` plus the
left-invariant field of `A` (`Derivation.torsorDerivation`). There is exactly one horizontal section
through a given point `ε` of the fibre at `t = 0`
(`Derivation.existsUnique_algHom_derivative_eq_and_constantCoeff_eq`), and it is the formal flow
`c ↦ ∑ ε (Tⁿ c) tⁿ / n!` (`PowerSeries.coeff_eq_smul_constantCoeff_of_derivative_eq`).

**Consequences.** The loops fixing the trivial connection are the constants, both for positive
loops and for all loops, so horizontal trivialisation of the source and of the target shows:

* a gauge transformation between two connections on the disc is determined by its value at
  `t = 0`, and over a `ℚ`-algebra every value in `G(R)` occurs exactly once;
* a gauge transformation between regular connections over the *punctured* disc has no pole: it
  extends to the disc, uniquely.

In terms of gauge groupoids, restriction from the disc to the punctured disc is fully faithful when
`R` has no additive torsion. Over a `ℚ`-algebra, the fibre at `t = 0` is an equivalence from the
connections on the disc to the one-object groupoid of `G(R)`, so the isomorphisms over the
punctured disc between two regular connections correspond to the elements of `G(R)`, the
isomorphisms of the fibres at `t = 0`, and composition corresponds to multiplication.

**Connections with a pole.** A connection `d + t ^ (-s) A dt` on the punctured disc, with `A` in
`Lie(G)(R⟦t⟧)`, is not regular in general. Positive loops still act on it through power series: they
transform `A` by the gauge action for the derivation `t ^ s d/dt` of `R⟦t⟧`. This holds for every
`R`.

**Hypotheses.** Uniqueness and extension hold when `R` has no additive torsion, by embedding `R`
in `R ⊗[ℤ] ℚ`. They fail over `𝔽_p`, where for `G = 𝔾ₘ` the loop `t ^ p` fixes the trivial
connection and does not extend to the disc, and `1 + t ^ p` fixes it and has the value `1` at
`t = 0`. The existence of horizontal trivialisations does need `R` to be a `ℚ`-algebra: over `ℤ`,
the equation `g' = g` for `𝔾ₘ` has no solution with `g(0) = 1`.

## Main definitions

* `TauCeti.HopfAlgebra.regularToPuncturedGaugeGroupoid k H R`: the functor restricting connections
  on the disc to the punctured disc.
* `TauCeti.HopfAlgebra.regularGaugeGroupoidFiber k H R`: the functor sending a gauge
  transformation over the disc to its value at `t = 0`.
* `TauCeti.HopfAlgebra.puncturedHomEquiv a b`: over a `ℚ`-algebra `R`, the isomorphisms over the
  punctured disc between two regular connections are the elements of `G(R)`. The same bijection for
  `CategoryTheory.Iso` is `TauCeti.HopfAlgebra.puncturedIsoEquiv a b`.
* `TauCeti.HopfAlgebra.puncturedPullbackEquivalence F F'`: over a `ℚ`-algebra `R`, for functors `F`
  and `F'` to connections on the disc, the 2-fibre product over the punctured disc is equivalent to
  that over the one-object groupoid of `G(R)`.

## Main results

* `TauCeti.HopfAlgebra.exists_pointGauge_eq_zero_and_positiveLoopEvalZero_eq`: horizontal
  trivialisation with prescribed value at `t = 0`.
* `TauCeti.HopfAlgebra.positiveLoopEvalZero_bijective_of_pointGauge_eq`: over a `ℚ`-algebra, the
  gauge transformations between two connections on the disc are the elements of `G(R)`.
* `TauCeti.HopfAlgebra.exists_mem_congruenceSubgroup_pointGauge_eq`: over a `ℚ`-algebra, any two
  connections on the disc are related by a gauge transformation in the congruence subgroup `K_1`.
* `TauCeti.HopfAlgebra.isIsomorphic_objEquiv_powerSeries`: over a `ℚ`-algebra, any two connections
  on the disc are isomorphic.
* `TauCeti.HopfAlgebra.relativeLaurentSeriesDerivation_pointGauge_single_smul_mapValue`: the gauge
  action of positive loops on connections with a pole, in terms of power series; the case without a
  pole is `TauCeti.HopfAlgebra.relativeLaurentSeriesDerivation_pointGauge_mapValue`.
* `TauCeti.HopfAlgebra.existsUnique_mapValue_eq_and_pointGauge_eq`: a gauge transformation over
  the punctured disc between regular connections extends uniquely to the disc.
* `TauCeti.HopfAlgebra.isIsomorphic_objEquiv_mapValue_ofPowerSeriesAlg` and
  `TauCeti.HopfAlgebra.nonempty_mulEquiv_aut_mapValue_ofPowerSeriesAlg`: over a `ℚ`-algebra, any two
  regular connections are isomorphic over the punctured disc, and the automorphism group of each is
  isomorphic to `G(R)`.
* `TauCeti.HopfAlgebra.full_regularToPuncturedGaugeGroupoid` and
  `TauCeti.HopfAlgebra.isEquivalence_regularGaugeGroupoidFiber`: the groupoid forms of these.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.4, Lemma 4.4.2, for the statement over `ℂ`. The proof here is by formal flows.
* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2.6, for the gauge action.
-/

public section

open CategoryTheory Limits WithConv PowerSeries TensorProduct
open scoped LaurentSeries CategoricalPullback

universe u v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {R : Type w} [CommRing R] [Algebra k R]

section Horizontal

/-- **Formal horizontal trivialisation.** Over a `ℚ`-algebra `R`, every connection `d + A dt` on the
trivial `G`-torsor over the formal disc is carried to the trivial connection by a gauge
transformation `g ∈ G(R⟦t⟧)`, whose value `g(0) ∈ G(R)` can be prescribed. -/
theorem exists_pointGauge_eq_zero_and_positiveLoopEvalZero_eq [Algebra ℚ R]
    (A : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)) (g₀ : WithConv (H →ₐ[k] R)) :
    ∃ g : WithConv (H →ₐ[k] R⟦X⟧),
      (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).pointGauge g A = 0 ∧
        positiveLoopEvalZero k H R g = g₀ := by
  set D : Derivation k R⟦X⟧ R⟦X⟧ := d⁄dX.restrictScalars k
  let ε : R⟦X⟧ ⊗[k] H →ₐ[k] R :=
    Algebra.TensorProduct.lift (constantCoeffAlgHom k) g₀.ofConv fun _ _ ↦ .all _ _
  have hε : (ε : R⟦X⟧ ⊗[k] H →+* R).comp (algebraMap R⟦X⟧ (R⟦X⟧ ⊗[k] H)) = constantCoeff := by
    ext b
    simp [ε, Algebra.TensorProduct.algebraMap_apply]
  obtain ⟨G, ⟨hGD, hGε⟩, -⟩ :=
    Derivation.existsUnique_algHom_derivative_eq_and_constantCoeff_eq (D.torsorDerivation A)
      (D.torsorDerivation_tmul_one A) (ε : R⟦X⟧ ⊗[k] H →+* R) hε
  refine ⟨toConv ((G.restrictScalars k).comp Algebra.TensorProduct.includeRight),
    (D.pointGauge_eq_zero_iff_forall_torsorDerivation A G).2 hGD,
    ofConv_injective (AlgHom.ext fun h ↦ ?_)⟩
  rw [ofConv_positiveLoopEvalZero_apply, ofConv_toConv, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, hGε]
  simp [ε]

end Horizontal

section Fiber

/-- **The horizontal positive loops are the constant loops** when `R` has no additive torsion: the
gauge transformations over the disc fixing the trivial connection are the elements of `G(R)`. -/
theorem pointGaugeStabilizer_derivative_zero [HasUniqueDiv R] :
    (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).pointGaugeStabilizer (H := H) 0 =
      (constantPositiveLoop k H R).range := by
  ext g
  rw [Derivation.mem_pointGaugeStabilizer_zero_iff, MonoidHom.mem_range]
  constructor
  · intro hg
    refine ⟨positiveLoopEvalZero k H R g, ofConv_injective (AlgHom.ext fun h ↦ ?_)⟩
    rw [ofConv_constantPositiveLoop_apply, ofConv_positiveLoopEvalZero_apply]
    refine derivative.ext ?_ (constantCoeff_C _)
    rw [derivative_C]
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, Derivation.coeFn_coe,
      Derivation.restrictScalars_apply, AlgHom.toLinearMap_apply] using
      (LinearMap.congr_fun hg h).symm
  · rintro ⟨c, rfl⟩
    ext1 h
    simp

/-- The case of a `ℚ`-algebra in `eq_of_pointGauge_eq_of_positiveLoopEvalZero_eq`. -/
private theorem eq_of_positiveLoopEvalZero_eq_of_rat [Algebra ℚ R]
    {A A' : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)} {g g' : WithConv (H →ₐ[k] R⟦X⟧)}
    (hg : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).pointGauge g A = A')
    (hg' : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).pointGauge g' A = A')
    (h : positiveLoopEvalZero k H R g = positiveLoopEvalZero k H R g') : g = g' := by
  set D : Derivation k R⟦X⟧ R⟦X⟧ := d⁄dX.restrictScalars k
  have := HasUniqueDiv.of_module_rat R
  obtain ⟨u, hu, -⟩ := exists_pointGauge_eq_zero_and_positiveLoopEvalZero_eq A 1
  -- Conjugating `g'⁻¹ g` to the trivial connection gives a horizontal loop, which is constant.
  have hs : u * (g'⁻¹ * g) * u⁻¹ ∈ D.pointGaugeStabilizer (H := H) 0 :=
    D.mul_mul_inv_mem_pointGaugeStabilizer
      (by rw [D.pointGauge_mul, hg, ← hg', D.pointGauge_inv_pointGauge]) hu hu
  rw [pointGaugeStabilizer_derivative_zero] at hs
  obtain ⟨c, hc⟩ := hs
  have hc₁ : c = 1 := by
    rw [← positiveLoopEvalZero_constantPositiveLoop c, hc]
    simp [h]
  -- So the conjugate `u (g'⁻¹ g) u⁻¹` is `1`, and hence `g'⁻¹ g` is.
  rw [hc₁, map_one, eq_comm, conj_eq_one_iff, inv_mul_eq_one] at hc
  exact hc.symm

/-- **A gauge transformation between connections on the disc is determined by its value at
`t = 0`** when `R` has no additive torsion. -/
theorem eq_of_pointGauge_eq_of_positiveLoopEvalZero_eq [HasUniqueDiv R]
    {A A' : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)} {g g' : WithConv (H →ₐ[k] R⟦X⟧)}
    (hg : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).pointGauge g A = A')
    (hg' : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).pointGauge g' A = A')
    (h : positiveLoopEvalZero k H R g = positiveLoopEvalZero k H R g') : g = g' := by
  -- Embed `R` in a `ℚ`-algebra `S`.
  obtain ⟨S, _, _, _, φ, hφ⟩ := exists_algHom_injective_of_hasUniqueDiv k R
  have key {p : WithConv (H →ₐ[k] R⟦X⟧)} (hp : (d⁄dX.restrictScalars k).pointGauge p A = A') :
      (d⁄dX.restrictScalars k : Derivation k S⟦X⟧ S⟦X⟧).pointGauge
        (AlgHom.mapValue (PowerSeries.mapAlgHom φ) p)
        (Derivation.mapValue (PowerSeries.mapAlgHom φ) A) =
          Derivation.mapValue (PowerSeries.mapAlgHom φ) A' := by
    rw [← Derivation.mapValue_pointGauge _ _ _ (derivative_restrictScalars_mapAlgHom φ), hp]
  refine AlgHom.mapValue_injective (φ := PowerSeries.mapAlgHom φ) (PowerSeries.map_injective _ hφ)
    (eq_of_positiveLoopEvalZero_eq_of_rat (key hg) (key hg') ?_)
  rw [positiveLoopEvalZero_naturality, positiveLoopEvalZero_naturality, h]

/-- **The gauge transformations between two connections on the disc are the elements of `G(R)`**,
by evaluation at `t = 0`, for a `ℚ`-algebra `R`. -/
theorem positiveLoopEvalZero_bijective_of_pointGauge_eq [Algebra ℚ R]
    (A A' : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)) :
    Function.Bijective fun g : {g : WithConv (H →ₐ[k] R⟦X⟧) //
        (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).pointGauge g A = A'} ↦
      positiveLoopEvalZero k H R g.val := by
  set D : Derivation k R⟦X⟧ R⟦X⟧ := d⁄dX.restrictScalars k
  have := HasUniqueDiv.of_module_rat R
  refine ⟨fun ⟨g, hg⟩ ⟨g', hg'⟩ h ↦
    Subtype.ext (eq_of_pointGauge_eq_of_positiveLoopEvalZero_eq hg hg' h), fun g₀ ↦ ?_⟩
  obtain ⟨u, hu, hu₀⟩ := exists_pointGauge_eq_zero_and_positiveLoopEvalZero_eq A g₀
  obtain ⟨u', hu', hu'₀⟩ := exists_pointGauge_eq_zero_and_positiveLoopEvalZero_eq A' 1
  exact ⟨⟨u'⁻¹ * u, by rw [D.pointGauge_mul, hu, ← hu', D.pointGauge_inv_pointGauge]⟩,
    by simp [hu₀, hu'₀]⟩

/-- Over a `ℚ`-algebra, any connection on the disc is carried to any other one by a gauge
transformation in the congruence subgroup `K_1`. -/
theorem exists_mem_congruenceSubgroup_pointGauge_eq [Algebra ℚ R]
    (A A' : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)) :
    ∃ g ∈ congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧)}),
      (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).pointGauge g A = A' := by
  obtain ⟨⟨g, hg⟩, hg₁⟩ := (positiveLoopEvalZero_bijective_of_pointGauge_eq A A').surjective 1
  exact ⟨g, by rwa [← ker_positiveLoopEvalZero, MonoidHom.mem_ker], hg⟩

/-- **Any two connections on the formal disc are isomorphic**, over a `ℚ`-algebra `R`. For `k = R`,
rewriting with `Derivation.restrictScalars_self` gives the statement for `d⁄dX` itself. -/
theorem isIsomorphic_objEquiv_powerSeries [Algebra ℚ R]
    (A A' : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)) :
    IsIsomorphic (Derivation.GaugeGroupoid.objEquiv (d⁄dX.restrictScalars k) A)
      (Derivation.GaugeGroupoid.objEquiv _ A') := by
  obtain ⟨⟨g, hg⟩, -⟩ := (positiveLoopEvalZero_bijective_of_pointGauge_eq A A').surjective 1
  exact Derivation.GaugeGroupoid.isIsomorphic_objEquiv_iff.mpr ⟨g, hg⟩

end Fiber

section Punctured

/-- **Connections with a pole.** Let `g` be a positive loop, and let `A` be a tangent vector with
power series coefficients. On the punctured disc, the gauge transform by `g` of
`d/dX + X ^ (-s) A` is `d/dX + X ^ (-s) A'`, where `A'` is the gauge transform of `A` by `g` for the
derivation `X ^ s d/dX` of `R⟦X⟧`. -/
theorem relativeLaurentSeriesDerivation_pointGauge_single_smul_mapValue (s : ℕ)
    (g : WithConv (H →ₐ[k] R⟦X⟧)) (A : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)) :
    (relativeLaurentSeriesDerivation k R).pointGauge
        (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g)
        (HahnSeries.single (-s : ℤ) (1 : R) •
          Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A) =
      HahnSeries.single (-s : ℤ) (1 : R) • Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)
        (((X : R⟦X⟧) ^ s • d⁄dX.restrictScalars k :
          Derivation k R⟦X⟧ R⟦X⟧).pointGauge g A) := by
  let ι : R⟦X⟧ →ₐ[k] R⸨X⸩ := HahnSeries.ofPowerSeriesAlg ℤ k
  let D := relativeLaurentSeriesDerivation k R
  have hu : HahnSeries.single (-s : ℤ) (1 : R) * ι ((X : R⟦X⟧) ^ s) = 1 := by
    simp [ι, HahnSeries.ofPowerSeries_X_pow]
  have hD : D = HahnSeries.single (-s : ℤ) (1 : R) • (ι ((X : R⟦X⟧) ^ s) • D) := by
    rw [smul_smul, hu, one_smul]
  rw [Derivation.mapValue_pointGauge _ ι (ι ((X : R⟦X⟧) ^ s) • D) (fun b ↦ ?_),
    ← Derivation.pointGauge_smul_smul, ← hD]
  rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
    relativeLaurentSeriesDerivation_ofPowerSeriesAlg, Derivation.restrictScalars_apply]

/-- The gauge action over the punctured disc extends the gauge action over the disc. -/
theorem relativeLaurentSeriesDerivation_pointGauge_mapValue
    (g : WithConv (H →ₐ[k] R⟦X⟧)) (A : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)) :
    (relativeLaurentSeriesDerivation k R).pointGauge
        (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g)
        (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A) =
      Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)
        ((d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).pointGauge g A) :=
  (Derivation.mapValue_pointGauge _ _ _
    (relativeLaurentSeriesDerivation_ofPowerSeriesAlg k R) g A).symm

/-- The case of a `ℚ`-algebra in `exists_mapValue_eq_of_pointGauge_mapValue_eq`. -/
private theorem exists_mapValue_eq_of_pointGauge_mapValue_eq_of_rat [Algebra ℚ R]
    {A A' : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)} {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : (relativeLaurentSeriesDerivation k R).pointGauge g
        (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A) =
      Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A') :
    ∃ p : WithConv (H →ₐ[k] R⟦X⟧), AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p = g := by
  have := HasUniqueDiv.of_module_rat R
  set D := relativeLaurentSeriesDerivation k R
  set ι : R⟦X⟧ →ₐ[k] R⸨X⸩ := HahnSeries.ofPowerSeriesAlg ℤ k
  obtain ⟨u, hu, -⟩ := exists_pointGauge_eq_zero_and_positiveLoopEvalZero_eq A 1
  obtain ⟨u', hu', -⟩ := exists_pointGauge_eq_zero_and_positiveLoopEvalZero_eq A' 1
  have key {B} {v : WithConv (H →ₐ[k] R⟦X⟧)} (hv : (d⁄dX.restrictScalars k).pointGauge v B = 0) :
      D.pointGauge (AlgHom.mapValue ι v) (Derivation.mapValue ι B) = 0 := by
    rw [relativeLaurentSeriesDerivation_pointGauge_mapValue, hv, map_zero]
  -- Between the horizontal trivialisations of `A` and `A'`, the loop `g` becomes constant.
  have hs : AlgHom.mapValue ι u' * g * (AlgHom.mapValue ι u)⁻¹ ∈
      D.pointGaugeStabilizer (H := H) 0 :=
    D.mul_mul_inv_mem_pointGaugeStabilizer hg (key hu) (key hu')
  rw [pointGaugeStabilizer_relativeLaurentSeriesDerivation_zero] at hs
  obtain ⟨c, hc⟩ := hs
  have hcι : AlgHom.mapValue ι (constantPositiveLoop k H R c) =
      AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) c := by
    ext h : 2
    simp [AlgHom.mapValue_apply, ι, HahnSeries.algebraMap_apply]
  refine ⟨u'⁻¹ * constantPositiveLoop k H R c * u, ?_⟩
  rw [map_mul, map_mul, hcι, hc, map_inv]
  group

/-- The existence part of `existsUnique_mapValue_eq_and_pointGauge_eq`: the loop `g` is positive. -/
private theorem exists_mapValue_eq_of_pointGauge_mapValue_eq [HasUniqueDiv R]
    {A A' : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)} {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : (relativeLaurentSeriesDerivation k R).pointGauge g
        (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A) =
      Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A') :
    ∃ p : WithConv (H →ₐ[k] R⟦X⟧), AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p = g := by
  -- Extend after embedding `R` in a `ℚ`-algebra `S`; positivity of a loop descends.
  obtain ⟨S, _, _, _, φ, hφ⟩ := exists_algHom_injective_of_hasUniqueDiv k R
  have hS := congrArg (Derivation.mapValue (HahnSeries.mapAlgHom φ)) hg
  rw [Derivation.mapValue_pointGauge _ _ _ (relativeLaurentSeriesDerivation_mapAlgHom φ),
    Derivation.mapValue_mapAlgHom_mapValue_ofPowerSeriesAlg,
    Derivation.mapValue_mapAlgHom_mapValue_ofPowerSeriesAlg] at hS
  obtain ⟨q, hq⟩ := exists_mapValue_eq_of_pointGauge_mapValue_eq_of_rat hS
  obtain ⟨p, hp⟩ := (map_mem_range_positiveLoopToLoop_app_iff (f := CommAlgCat.ofHom φ) hφ).1
    ⟨q, (positiveLoopToLoop_app_apply k H (.of k S) q).trans
      (hq.trans (loopGroup_map_apply k H (CommAlgCat.ofHom φ) g).symm)⟩
  exact ⟨p, (positiveLoopToLoop_app_apply k H (.of k R) p).symm.trans hp⟩

/-- **Isomorphisms of regular connections extend across the puncture.** Let `R` have no additive
torsion, and let `g ∈ G(R⸨t⸩)` be a gauge transformation over the punctured disc carrying the
restriction of `d + A dt` to that of `d + A' dt`, where `A` and `A'` are connections on the disc.
Then `g` comes from exactly one `p ∈ G(R⟦t⟧)`, and `p` carries `d + A dt` to `d + A' dt`. -/
theorem existsUnique_mapValue_eq_and_pointGauge_eq [HasUniqueDiv R]
    {A A' : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)} {g : WithConv (H →ₐ[k] R⸨X⸩)}
    (hg : (relativeLaurentSeriesDerivation k R).pointGauge g
        (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A) =
      Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A') :
    ∃! p : WithConv (H →ₐ[k] R⟦X⟧),
      AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p = g ∧
        (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).pointGauge p A = A' := by
  obtain ⟨p, rfl⟩ := exists_mapValue_eq_of_pointGauge_mapValue_eq hg
  refine ⟨p, ⟨rfl, ?_⟩, fun q hq ↦
    AlgHom.mapValue_injective HahnSeries.ofPowerSeries_injective hq.1⟩
  refine Derivation.mapValue_injective (phi := HahnSeries.ofPowerSeriesAlg ℤ k)
    HahnSeries.ofPowerSeries_injective ?_
  rw [← relativeLaurentSeriesDerivation_pointGauge_mapValue, hg]

end Punctured

section Groupoid

variable (k H R)

/-- **Restriction of connections from the disc to the punctured disc**, as a functor between gauge
groupoids: it sends `d + A dt` to its restriction along `R⟦t⟧ → R⸨t⸩`, and a positive loop to the
loop it defines. -/
noncomputable def regularToPuncturedGaugeGroupoid :
    (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H ⥤
      (relativeLaurentSeriesDerivation k R).GaugeGroupoid H :=
  Derivation.GaugeGroupoid.map (HahnSeries.ofPowerSeriesAlg ℤ k) _
    (relativeLaurentSeriesDerivation_ofPowerSeriesAlg k R)

variable {k H R}

/-- The restriction functor is base change along `R⟦t⟧ → R⸨t⸩`. -/
theorem regularToPuncturedGaugeGroupoid_eq_map :
    regularToPuncturedGaugeGroupoid k H R =
      Derivation.GaugeGroupoid.map (HahnSeries.ofPowerSeriesAlg ℤ k) _
        (relativeLaurentSeriesDerivation_ofPowerSeriesAlg k R) :=
  (rfl)

/-- The restriction functor restricts the tangent vector `A` of a connection `d + A dt`. -/
@[simp]
theorem regularToPuncturedGaugeGroupoid_obj_objEquiv
    (A : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)) :
    (regularToPuncturedGaugeGroupoid k H R).obj (Derivation.GaugeGroupoid.objEquiv _ A) =
      Derivation.GaugeGroupoid.objEquiv _
        (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A) :=
  Derivation.GaugeGroupoid.map_obj_objEquiv _ _ _ A

/-- The restriction functor restricts the tangent vector of a connection `a` on the disc. -/
@[simp]
theorem objEquiv_symm_regularToPuncturedGaugeGroupoid_obj
    (a : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H) :
    (Derivation.GaugeGroupoid.objEquiv _).symm ((regularToPuncturedGaugeGroupoid k H R).obj a) =
      Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)
        ((Derivation.GaugeGroupoid.objEquiv _).symm a) :=
  Derivation.GaugeGroupoid.objEquiv_symm_map_obj _ _ _ a

/-- The restriction functor sends a gauge transformation over the disc to the loop it defines. -/
@[simp]
theorem gauge_regularToPuncturedGaugeGroupoid_map
    {a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H} (f : a ⟶ b) :
    Derivation.GaugeGroupoid.gauge ((regularToPuncturedGaugeGroupoid k H R).map f) =
      AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) (Derivation.GaugeGroupoid.gauge f) :=
  Derivation.GaugeGroupoid.gauge_map _ _ _ f

/-- **Any two regular connections are isomorphic over the punctured disc**, for a `ℚ`-algebra
`R`. -/
theorem isIsomorphic_objEquiv_mapValue_ofPowerSeriesAlg [Algebra ℚ R]
    (A A' : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)) :
    IsIsomorphic
      (Derivation.GaugeGroupoid.objEquiv (relativeLaurentSeriesDerivation k R)
        (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A))
      (Derivation.GaugeGroupoid.objEquiv (relativeLaurentSeriesDerivation k R)
        (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A')) := by
  obtain ⟨i⟩ := isIsomorphic_objEquiv_powerSeries A A'
  have j := (regularToPuncturedGaugeGroupoid k H R).mapIso i
  rw [regularToPuncturedGaugeGroupoid_obj_objEquiv,
    regularToPuncturedGaugeGroupoid_obj_objEquiv] at j
  exact ⟨j⟩

/-- **The automorphisms of a regular connection over the punctured disc**, for a `ℚ`-algebra `R`,
form a group isomorphic to `G(R)`: the connection is isomorphic to the trivial one, whose
automorphisms are the constant loops. The isomorphism depends on the choice of such a
trivialization. -/
theorem nonempty_mulEquiv_aut_mapValue_ofPowerSeriesAlg [Algebra ℚ R]
    (A : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)) :
    Nonempty (WithConv (H →ₐ[k] R) ≃*
      Aut (Derivation.GaugeGroupoid.objEquiv (relativeLaurentSeriesDerivation k R)
        (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A))) := by
  have := HasUniqueDiv.of_module_rat R
  obtain ⟨i⟩ := isIsomorphic_objEquiv_mapValue_ofPowerSeriesAlg 0 A
  rw [map_zero] at i
  exact ⟨(constantLoopMulEquivAutZero R).trans (Aut.autMulEquivOfIso i)⟩

/-- Gauge transformations over the disc are determined by their restriction to the punctured
disc. -/
instance faithful_regularToPuncturedGaugeGroupoid :
    (regularToPuncturedGaugeGroupoid k H R).Faithful :=
  Derivation.GaugeGroupoid.faithful_map _ _ _ HahnSeries.ofPowerSeries_injective

/-- **Restriction to the punctured disc is full** when `R` has no additive torsion: isomorphisms of
regular connections over the punctured disc extend to the disc. -/
instance full_regularToPuncturedGaugeGroupoid [HasUniqueDiv R] :
    (regularToPuncturedGaugeGroupoid k H R).Full where
  map_surjective {a b} f := by
    obtain ⟨A, rfl⟩ := (Derivation.GaugeGroupoid.objEquiv _).surjective a
    obtain ⟨A', rfl⟩ := (Derivation.GaugeGroupoid.objEquiv _).surjective b
    have hf := Derivation.GaugeGroupoid.pointGauge_gauge f
    simp only [regularToPuncturedGaugeGroupoid_obj_objEquiv, Equiv.symm_apply_apply] at hf
    obtain ⟨p, ⟨hp, hpA⟩, -⟩ := existsUnique_mapValue_eq_and_pointGauge_eq hf
    exact ⟨Derivation.GaugeGroupoid.homMk p hpA, Derivation.GaugeGroupoid.hom_ext (by
      rw [gauge_regularToPuncturedGaugeGroupoid_map, Derivation.GaugeGroupoid.gauge_homMk, hp])⟩

variable (k H R) in
/-- **The fibre at `t = 0`**, as a functor from the gauge groupoid of connections on the disc to the
one-object groupoid of `G(R)`: it sends a gauge transformation `g ∈ G(R⟦t⟧)` to `g(0) ∈ G(R)`. -/
noncomputable def regularGaugeGroupoidFiber :
    (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H ⥤
      SingleObj (WithConv (H →ₐ[k] R)) where
  obj _ := SingleObj.star _
  map f := positiveLoopEvalZero k H R (Derivation.GaugeGroupoid.gauge f)
  map_id _ := by rw [Derivation.GaugeGroupoid.gauge_id, map_one, SingleObj.id_as_one]
  map_comp _ _ := by rw [Derivation.GaugeGroupoid.gauge_comp, map_mul, SingleObj.comp_as_mul]

/-- The fibre functor evaluates gauge transformations at `t = 0`. -/
@[simp]
theorem regularGaugeGroupoidFiber_map
    {a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H} (f : a ⟶ b) :
    (regularGaugeGroupoidFiber k H R).map f =
      positiveLoopEvalZero k H R (Derivation.GaugeGroupoid.gauge f) :=
  (rfl)

/-- An isomorphism of connections on the disc is determined by its fibre at `t = 0` when `R` has no
additive torsion. -/
instance faithful_regularGaugeGroupoidFiber [HasUniqueDiv R] :
    (regularGaugeGroupoidFiber k H R).Faithful where
  map_injective {_ _ f f'} h := Derivation.GaugeGroupoid.hom_ext <|
    eq_of_pointGauge_eq_of_positiveLoopEvalZero_eq (Derivation.GaugeGroupoid.pointGauge_gauge f)
      (Derivation.GaugeGroupoid.pointGauge_gauge f')
      (by rwa [regularGaugeGroupoidFiber_map, regularGaugeGroupoidFiber_map] at h)

/-- **Over a `ℚ`-algebra `R`, connections on the disc are equivalent to their fibres at `t = 0`**:
the gauge groupoid of connections on the disc is equivalent to the one-object groupoid of `G(R)`. -/
instance isEquivalence_regularGaugeGroupoidFiber [Algebra ℚ R] :
    (regularGaugeGroupoidFiber k H R).IsEquivalence where
  faithful := have := HasUniqueDiv.of_module_rat R; inferInstance
  full.map_surjective {a b} g₀ := by
    obtain ⟨A, rfl⟩ := (Derivation.GaugeGroupoid.objEquiv _).surjective a
    obtain ⟨A', rfl⟩ := (Derivation.GaugeGroupoid.objEquiv _).surjective b
    obtain ⟨⟨g, hg⟩, h⟩ := (positiveLoopEvalZero_bijective_of_pointGauge_eq A A').surjective g₀
    exact ⟨Derivation.GaugeGroupoid.homMk g hg, by
      rw [regularGaugeGroupoidFiber_map, Derivation.GaugeGroupoid.gauge_homMk]; exact h⟩
  essSurj.mem_essImage _ := ⟨Derivation.GaugeGroupoid.objEquiv _ 0, ⟨Iso.refl _⟩⟩

/-- The fibre at `t = 0` commutes with base change along a `k`-algebra map `φ : R → S`. -/
theorem regularGaugeGroupoidFiber_map_map {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    {a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H} (f : a ⟶ b) :
    (regularGaugeGroupoidFiber k H S).map
        ((Derivation.GaugeGroupoid.map (PowerSeries.mapAlgHom φ) _
          (derivative_restrictScalars_mapAlgHom φ)).map f) =
      AlgHom.mapValue φ ((regularGaugeGroupoidFiber k H R).map f) := by
  rw [regularGaugeGroupoidFiber_map, Derivation.GaugeGroupoid.gauge_map,
    positiveLoopEvalZero_naturality, regularGaugeGroupoidFiber_map]

/-- Restriction to the punctured disc commutes with base change along a `k`-algebra map
`φ : R → S`. -/
theorem regularToPuncturedGaugeGroupoid_comp_map {S : Type*} [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) :
    regularToPuncturedGaugeGroupoid k H R ⋙
        Derivation.GaugeGroupoid.map (HahnSeries.mapAlgHom φ) _
          (relativeLaurentSeriesDerivation_mapAlgHom φ) =
      Derivation.GaugeGroupoid.map (PowerSeries.mapAlgHom φ) _
          (derivative_restrictScalars_mapAlgHom φ) ⋙
        regularToPuncturedGaugeGroupoid k H S := by
  refine (Derivation.GaugeGroupoid.map_comp _ _ _ _ _ _).trans <|
    .trans ?_ (Derivation.GaugeGroupoid.map_comp _ _ _ _ _ _).symm
  simp only [HahnSeries.mapAlgHom_comp_ofPowerSeriesAlg]

/-- **Isomorphisms over the punctured disc between regular connections are the elements of `G(R)`**,
for a `ℚ`-algebra `R`: extend the isomorphism to the disc and take its value at `t = 0`. The
identity corresponds to `1` (`TauCeti.HopfAlgebra.puncturedHomEquiv_id`), composition to
multiplication in `G(R)` (`TauCeti.HopfAlgebra.puncturedHomEquiv_comp`) and the inverse isomorphism
to the inverse in `G(R)` (`TauCeti.HopfAlgebra.puncturedHomEquiv_inv`). -/
noncomputable def puncturedHomEquiv [Algebra ℚ R]
    (a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H) :
    ((regularToPuncturedGaugeGroupoid k H R).obj a ⟶
      (regularToPuncturedGaugeGroupoid k H R).obj b) ≃ WithConv (H →ₐ[k] R) :=
  have := HasUniqueDiv.of_module_rat R
  (Functor.FullyFaithful.ofFullyFaithful
    (regularToPuncturedGaugeGroupoid k H R)).homEquiv.symm.trans
    (Functor.FullyFaithful.ofFullyFaithful (regularGaugeGroupoidFiber k H R)).homEquiv

/-- The element of `G(R)` attached to the restriction of a gauge transformation over the disc is
its value at `t = 0`. -/
@[simp]
theorem puncturedHomEquiv_map [Algebra ℚ R]
    {a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H} (f : a ⟶ b) :
    puncturedHomEquiv a b ((regularToPuncturedGaugeGroupoid k H R).map f) =
      positiveLoopEvalZero k H R (Derivation.GaugeGroupoid.gauge f) := by
  simp [puncturedHomEquiv, Functor.FullyFaithful.homEquiv]

/-- The element of `G(R)` attached to an isomorphism `f` over the punctured disc is the value at
`t = 0` of any positive loop `p` defining `f`. -/
theorem puncturedHomEquiv_eq_of_mapValue_eq [Algebra ℚ R]
    {a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H}
    {f : (regularToPuncturedGaugeGroupoid k H R).obj a ⟶
      (regularToPuncturedGaugeGroupoid k H R).obj b} {p : WithConv (H →ₐ[k] R⟦X⟧)}
    (hp : AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p =
      Derivation.GaugeGroupoid.gauge f) :
    puncturedHomEquiv a b f = positiveLoopEvalZero k H R p := by
  have := HasUniqueDiv.of_module_rat R
  obtain ⟨f, rfl⟩ := (regularToPuncturedGaugeGroupoid k H R).map_surjective f
  rw [gauge_regularToPuncturedGaugeGroupoid_map] at hp
  rw [puncturedHomEquiv_map, AlgHom.mapValue_injective HahnSeries.ofPowerSeries_injective hp]

/-- The identity over the punctured disc corresponds to `1 ∈ G(R)`. -/
@[simp]
theorem puncturedHomEquiv_id [Algebra ℚ R]
    (a : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H) :
    puncturedHomEquiv a a (𝟙 _) = 1 := by
  rw [← CategoryTheory.Functor.map_id, puncturedHomEquiv_map, Derivation.GaugeGroupoid.gauge_id,
    map_one]

/-- Composition of isomorphisms over the punctured disc corresponds to multiplication in `G(R)`. -/
@[simp]
theorem puncturedHomEquiv_comp [Algebra ℚ R]
    {a b c : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H}
    (f : (regularToPuncturedGaugeGroupoid k H R).obj a ⟶
      (regularToPuncturedGaugeGroupoid k H R).obj b)
    (g : (regularToPuncturedGaugeGroupoid k H R).obj b ⟶
      (regularToPuncturedGaugeGroupoid k H R).obj c) :
    puncturedHomEquiv a c (f ≫ g) = puncturedHomEquiv b c g * puncturedHomEquiv a b f := by
  have := HasUniqueDiv.of_module_rat R
  obtain ⟨f, rfl⟩ := (regularToPuncturedGaugeGroupoid k H R).map_surjective f
  obtain ⟨g, rfl⟩ := (regularToPuncturedGaugeGroupoid k H R).map_surjective g
  rw [← Functor.map_comp, puncturedHomEquiv_map, puncturedHomEquiv_map, puncturedHomEquiv_map,
    Derivation.GaugeGroupoid.gauge_comp, map_mul]

/-- The inverse of an arrow over the punctured disc corresponds to the inverse in `G(R)`. -/
-- Every arrow is an isomorphism, but instance search does not find `IsIso f` over `R⸨t⸩`.
@[simp]
theorem puncturedHomEquiv_inv [Algebra ℚ R]
    {a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H}
    (f : (regularToPuncturedGaugeGroupoid k H R).obj a ⟶
      (regularToPuncturedGaugeGroupoid k H R).obj b) [IsIso f] :
    puncturedHomEquiv b a (inv f) = (puncturedHomEquiv a b f)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← puncturedHomEquiv_comp, IsIso.hom_inv_id, puncturedHomEquiv_id]

/-- The inverse of an isomorphism over the punctured disc corresponds to the inverse in `G(R)`. -/
@[simp]
theorem puncturedHomEquiv_iso_inv [Algebra ℚ R]
    {a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H}
    (i : (regularToPuncturedGaugeGroupoid k H R).obj a ≅
      (regularToPuncturedGaugeGroupoid k H R).obj b) :
    puncturedHomEquiv b a i.inv = (puncturedHomEquiv a b i.hom)⁻¹ := by
  rw [← puncturedHomEquiv_inv, IsIso.Iso.inv_hom]

/-- `TauCeti.HopfAlgebra.puncturedHomEquiv` as a bijection from the isomorphisms, in the sense of
category theory, between the restrictions of two connections on the disc to `G(R)`. -/
noncomputable def puncturedIsoEquiv [Algebra ℚ R]
    (a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H) :
    ((regularToPuncturedGaugeGroupoid k H R).obj a ≅
      (regularToPuncturedGaugeGroupoid k H R).obj b) ≃ WithConv (H →ₐ[k] R) :=
  (Groupoid.isoEquivHom ((regularToPuncturedGaugeGroupoid k H R).obj a)
    ((regularToPuncturedGaugeGroupoid k H R).obj b)).trans (puncturedHomEquiv a b)

@[simp]
theorem puncturedIsoEquiv_apply [Algebra ℚ R]
    {a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H}
    (i : (regularToPuncturedGaugeGroupoid k H R).obj a ≅
      (regularToPuncturedGaugeGroupoid k H R).obj b) :
    puncturedIsoEquiv a b i = puncturedHomEquiv a b i.hom :=
  (rfl)

@[simp]
theorem puncturedIsoEquiv_symm_apply_hom [Algebra ℚ R]
    (a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H)
    (g : WithConv (H →ₐ[k] R)) :
    ((puncturedIsoEquiv a b).symm g).hom = (puncturedHomEquiv a b).symm g :=
  (rfl)

@[simp]
theorem puncturedIsoEquiv_symm_apply_inv [Algebra ℚ R]
    (a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H)
    (g : WithConv (H →ₐ[k] R)) :
    ((puncturedIsoEquiv a b).symm g).inv = (puncturedHomEquiv b a).symm g⁻¹ := by
  rw [Equiv.eq_symm_apply, puncturedHomEquiv_iso_inv, puncturedIsoEquiv_symm_apply_hom,
    Equiv.apply_symm_apply]

section Pullback

variable {C : Type*} [Category* C] {E : Type*} [Category* E]
  (F : C ⥤ (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H)
  (F' : E ⥤ (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H)

/-- **Pairs of connections on the disc with an isomorphism over the punctured disc.** For a
`ℚ`-algebra `R` and functors `F`, `F'` to connections on the disc, the 2-fibre product of `F` and
`F'` over the gauge groupoid of the punctured disc is equivalent to their 2-fibre product over the
one-object groupoid of `G(R)`, formed with the fibres at `t = 0`. When `C` and `E` are groupoids, so
are both 2-fibre products, by `CategoryTheory.Limits.CategoricalPullback.isGroupoid`. -/
-- The components of the image of an object must reduce in the types of the lemmas below.
@[expose] noncomputable def puncturedPullbackEquivalence [Algebra ℚ R] :
    (F ⋙ regularToPuncturedGaugeGroupoid k H R) ⊡ (F' ⋙ regularToPuncturedGaugeGroupoid k H R) ≌
      (F ⋙ regularGaugeGroupoidFiber k H R) ⊡ (F' ⋙ regularGaugeGroupoidFiber k H R) :=
  have := HasUniqueDiv.of_module_rat R
  (CategoricalPullback.mapBaseEquivalence F F' (regularToPuncturedGaugeGroupoid k H R)).symm.trans
    (CategoricalPullback.mapBaseEquivalence F F' (regularGaugeGroupoidFiber k H R))

/-- The equivalence keeps the first component. -/
@[simp]
theorem puncturedPullbackEquivalence_functor_obj_fst [Algebra ℚ R]
    (x : (F ⋙ regularToPuncturedGaugeGroupoid k H R) ⊡
      (F' ⋙ regularToPuncturedGaugeGroupoid k H R)) :
    ((puncturedPullbackEquivalence F F').functor.obj x).fst = x.fst :=
  (rfl)

/-- The equivalence keeps the second component. -/
@[simp]
theorem puncturedPullbackEquivalence_functor_obj_snd [Algebra ℚ R]
    (x : (F ⋙ regularToPuncturedGaugeGroupoid k H R) ⊡
      (F' ⋙ regularToPuncturedGaugeGroupoid k H R)) :
    ((puncturedPullbackEquivalence F F').functor.obj x).snd = x.snd :=
  (rfl)

/-- The equivalence sends an isomorphism over the punctured disc to the element of `G(R)` given by
`TauCeti.HopfAlgebra.puncturedHomEquiv`: the value at `t = 0` of its extension to the disc. -/
@[simp]
theorem puncturedPullbackEquivalence_functor_obj_iso_hom [Algebra ℚ R]
    (x : (F ⋙ regularToPuncturedGaugeGroupoid k H R) ⊡
      (F' ⋙ regularToPuncturedGaugeGroupoid k H R)) :
    ((puncturedPullbackEquivalence F F').functor.obj x).iso.hom =
      puncturedHomEquiv (F.obj x.fst) (F'.obj x.snd) x.iso.hom := by
  have := HasUniqueDiv.of_module_rat R
  -- The equivalence is `liftBase` for the punctured disc followed by `mapBase` for the fibre.
  have h := puncturedHomEquiv_map
    ((regularToPuncturedGaugeGroupoid k H R).preimageIso (X := F.obj x.fst) (Y := F'.obj x.snd)
      x.iso).hom
  rw [← regularGaugeGroupoidFiber_map, Functor.preimageIso_hom, Functor.map_preimage] at h
  exact (congrArg Iso.hom <| (CategoricalPullback.mapBase_obj_iso F F' _ _).trans <|
    congrArg (regularGaugeGroupoidFiber k H R).mapIso
      (CategoricalPullback.liftBase_obj_iso F F' _ x)).trans h.symm

/-- The equivalence sends the inverse of an isomorphism over the punctured disc to the inverse in
`G(R)`. -/
@[simp]
theorem puncturedPullbackEquivalence_functor_obj_iso_inv [Algebra ℚ R]
    (x : (F ⋙ regularToPuncturedGaugeGroupoid k H R) ⊡
      (F' ⋙ regularToPuncturedGaugeGroupoid k H R)) :
    ((puncturedPullbackEquivalence F F').functor.obj x).iso.inv =
      (puncturedHomEquiv (F.obj x.fst) (F'.obj x.snd) x.iso.hom)⁻¹ := by
  rw [← puncturedPullbackEquivalence_functor_obj_iso_hom]
  exact (IsIso.Iso.inv_hom _).symm.trans (SingleObj.inv_as_inv _ _)

/-- The equivalence keeps the first component of a morphism. -/
@[simp]
theorem puncturedPullbackEquivalence_functor_map_fst [Algebra ℚ R]
    {x y : (F ⋙ regularToPuncturedGaugeGroupoid k H R) ⊡
      (F' ⋙ regularToPuncturedGaugeGroupoid k H R)} (f : x ⟶ y) :
    ((puncturedPullbackEquivalence F F').functor.map f).fst = f.fst :=
  (rfl)

/-- The equivalence keeps the second component of a morphism. -/
@[simp]
theorem puncturedPullbackEquivalence_functor_map_snd [Algebra ℚ R]
    {x y : (F ⋙ regularToPuncturedGaugeGroupoid k H R) ⊡
      (F' ⋙ regularToPuncturedGaugeGroupoid k H R)} (f : x ⟶ y) :
    ((puncturedPullbackEquivalence F F').functor.map f).snd = f.snd :=
  (rfl)

/-- The inverse equivalence keeps the first component. -/
@[simp]
theorem puncturedPullbackEquivalence_inverse_obj_fst [Algebra ℚ R]
    (y : (F ⋙ regularGaugeGroupoidFiber k H R) ⊡ (F' ⋙ regularGaugeGroupoidFiber k H R)) :
    ((puncturedPullbackEquivalence F F').inverse.obj y).fst = y.fst :=
  (rfl)

/-- The inverse equivalence keeps the second component. -/
@[simp]
theorem puncturedPullbackEquivalence_inverse_obj_snd [Algebra ℚ R]
    (y : (F ⋙ regularGaugeGroupoidFiber k H R) ⊡ (F' ⋙ regularGaugeGroupoidFiber k H R)) :
    ((puncturedPullbackEquivalence F F').inverse.obj y).snd = y.snd :=
  (rfl)

/-- The inverse equivalence sends an element `g ∈ G(R)` to the isomorphism over the punctured disc
given by `TauCeti.HopfAlgebra.puncturedIsoEquiv`: its extension to the disc has the value `g` at
`t = 0`. -/
@[simp]
theorem puncturedPullbackEquivalence_inverse_obj_iso [Algebra ℚ R]
    (y : (F ⋙ regularGaugeGroupoidFiber k H R) ⊡ (F' ⋙ regularGaugeGroupoidFiber k H R)) :
    ((puncturedPullbackEquivalence F F').inverse.obj y).iso =
      (puncturedIsoEquiv (F.obj y.fst) (F'.obj y.snd)).symm y.iso.hom := by
  have := HasUniqueDiv.of_module_rat R
  -- The inverse is `liftBase` for the fibre followed by `mapBase` for the punctured disc.
  have h : puncturedIsoEquiv (F.obj y.fst) (F'.obj y.snd)
      ((regularToPuncturedGaugeGroupoid k H R).mapIso
        ((regularGaugeGroupoidFiber k H R).preimageIso y.iso)) = y.iso.hom := by
    rw [puncturedIsoEquiv_apply, Functor.mapIso_hom, puncturedHomEquiv_map,
      ← regularGaugeGroupoidFiber_map, Functor.preimageIso_hom, Functor.map_preimage]
  exact ((CategoricalPullback.mapBase_obj_iso F F' _ _).trans <|
    congrArg (regularToPuncturedGaugeGroupoid k H R).mapIso
      (CategoricalPullback.liftBase_obj_iso F F' _ y)).trans ((Equiv.eq_symm_apply _).mpr h)

/-- The inverse equivalence keeps the first component of a morphism. -/
@[simp]
theorem puncturedPullbackEquivalence_inverse_map_fst [Algebra ℚ R]
    {x y : (F ⋙ regularGaugeGroupoidFiber k H R) ⊡ (F' ⋙ regularGaugeGroupoidFiber k H R)}
    (f : x ⟶ y) : ((puncturedPullbackEquivalence F F').inverse.map f).fst = f.fst :=
  (rfl)

/-- The inverse equivalence keeps the second component of a morphism. -/
@[simp]
theorem puncturedPullbackEquivalence_inverse_map_snd [Algebra ℚ R]
    {x y : (F ⋙ regularGaugeGroupoidFiber k H R) ⊡ (F' ⋙ regularGaugeGroupoidFiber k H R)}
    (f : x ⟶ y) : ((puncturedPullbackEquivalence F F').inverse.map f).snd = f.snd :=
  (rfl)

/-! The unit and the counit of the equivalence are the identity on both components. By
`CategoryTheory.Equivalence.trans_unit_app` and its analogues they are composites of those of the
two equivalences `CategoricalPullback.mapBaseEquivalence`, whose components are identities by
definition. -/

@[simp]
theorem puncturedPullbackEquivalence_unitIso_hom_app_fst [Algebra ℚ R]
    (x : (F ⋙ regularToPuncturedGaugeGroupoid k H R) ⊡
      (F' ⋙ regularToPuncturedGaugeGroupoid k H R)) :
    ((puncturedPullbackEquivalence F F').unitIso.hom.app x).fst = 𝟙 x.fst :=
  (congrArg CategoricalPullback.Hom.fst (Equivalence.trans_unit_app _ _ x)).trans
    (Category.comp_id (𝟙 x.fst))

@[simp]
theorem puncturedPullbackEquivalence_unitIso_hom_app_snd [Algebra ℚ R]
    (x : (F ⋙ regularToPuncturedGaugeGroupoid k H R) ⊡
      (F' ⋙ regularToPuncturedGaugeGroupoid k H R)) :
    ((puncturedPullbackEquivalence F F').unitIso.hom.app x).snd = 𝟙 x.snd :=
  (congrArg CategoricalPullback.Hom.snd (Equivalence.trans_unit_app _ _ x)).trans
    (Category.comp_id (𝟙 x.snd))

@[simp]
theorem puncturedPullbackEquivalence_unitIso_inv_app_fst [Algebra ℚ R]
    (x : (F ⋙ regularToPuncturedGaugeGroupoid k H R) ⊡
      (F' ⋙ regularToPuncturedGaugeGroupoid k H R)) :
    ((puncturedPullbackEquivalence F F').unitIso.inv.app x).fst = 𝟙 x.fst :=
  (congrArg CategoricalPullback.Hom.fst (Equivalence.trans_unitInv_app _ _ x)).trans
    (Category.comp_id (𝟙 x.fst))

@[simp]
theorem puncturedPullbackEquivalence_unitIso_inv_app_snd [Algebra ℚ R]
    (x : (F ⋙ regularToPuncturedGaugeGroupoid k H R) ⊡
      (F' ⋙ regularToPuncturedGaugeGroupoid k H R)) :
    ((puncturedPullbackEquivalence F F').unitIso.inv.app x).snd = 𝟙 x.snd :=
  (congrArg CategoricalPullback.Hom.snd (Equivalence.trans_unitInv_app _ _ x)).trans
    (Category.comp_id (𝟙 x.snd))

@[simp]
theorem puncturedPullbackEquivalence_counitIso_hom_app_fst [Algebra ℚ R]
    (y : (F ⋙ regularGaugeGroupoidFiber k H R) ⊡ (F' ⋙ regularGaugeGroupoidFiber k H R)) :
    ((puncturedPullbackEquivalence F F').counitIso.hom.app y).fst = 𝟙 y.fst :=
  (congrArg CategoricalPullback.Hom.fst (Equivalence.trans_counit_app _ _ y)).trans
    (Category.comp_id (𝟙 y.fst))

@[simp]
theorem puncturedPullbackEquivalence_counitIso_hom_app_snd [Algebra ℚ R]
    (y : (F ⋙ regularGaugeGroupoidFiber k H R) ⊡ (F' ⋙ regularGaugeGroupoidFiber k H R)) :
    ((puncturedPullbackEquivalence F F').counitIso.hom.app y).snd = 𝟙 y.snd :=
  (congrArg CategoricalPullback.Hom.snd (Equivalence.trans_counit_app _ _ y)).trans
    (Category.comp_id (𝟙 y.snd))

@[simp]
theorem puncturedPullbackEquivalence_counitIso_inv_app_fst [Algebra ℚ R]
    (y : (F ⋙ regularGaugeGroupoidFiber k H R) ⊡ (F' ⋙ regularGaugeGroupoidFiber k H R)) :
    ((puncturedPullbackEquivalence F F').counitIso.inv.app y).fst = 𝟙 y.fst :=
  (congrArg CategoricalPullback.Hom.fst (Equivalence.trans_counitInv_app _ _ y)).trans
    (Category.comp_id (𝟙 y.fst))

@[simp]
theorem puncturedPullbackEquivalence_counitIso_inv_app_snd [Algebra ℚ R]
    (y : (F ⋙ regularGaugeGroupoidFiber k H R) ⊡ (F' ⋙ regularGaugeGroupoidFiber k H R)) :
    ((puncturedPullbackEquivalence F F').counitIso.inv.app y).snd = 𝟙 y.snd :=
  (congrArg CategoricalPullback.Hom.snd (Equivalence.trans_counitInv_app _ _ y)).trans
    (Category.comp_id (𝟙 y.snd))

end Pullback

end Groupoid

end TauCeti.HopfAlgebra
