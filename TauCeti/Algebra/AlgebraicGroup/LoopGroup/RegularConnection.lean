/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.GaugeGroupoid
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Jet
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
import TauCeti.RingTheory.Derivation.BaseChange
import TauCeti.RingTheory.Derivation.FormalFlow
import TauCeti.RingTheory.PowerSeries.Derivative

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
affine group there are no matrices, and the solution is written down instead: `A`
gives a derivation `T` of the coordinate ring `R⟦t⟧ ⊗ H` of the trivial torsor, namely `d/dt` plus
the left-invariant field of `A`, and the horizontal section through the point `ε` of the fibre at
`t = 0` is its formal flow `c ↦ ∑ ε (Tⁿ c) tⁿ / n!`
(`Derivation.existsUnique_algHom_derivative_eq`).

**Consequences.** The loops fixing the trivial connection are the constants, both for positive
loops and for all loops, so horizontal trivialisation of the source and of the target shows:

* a gauge transformation between two connections on the disc is determined by its value at
  `t = 0`, and over a `ℚ`-algebra every value in `G(R)` occurs exactly once;
* a gauge transformation between regular connections over the *punctured* disc has no pole: it
  extends to the disc, uniquely.

In terms of gauge groupoids, restriction from the disc to the punctured disc is fully faithful,
and the fibre at `t = 0` is an equivalence from the connections on the disc to the one-object
groupoid of `G(R)`. So the groupoid of regular connections, with punctured isomorphisms as its
arrows, is the fibre product of two copies of the space of connections on the disc over the
groupoid of trivial `G`-torsors on `Spec R`: an isomorphism from `a` to `b` is the same as an
element of `G(R)`, the isomorphism of the fibres at `t = 0`.

**Hypotheses.** Uniqueness and extension hold when `R` has no additive torsion, by embedding `R`
in `R ⊗[ℤ] ℚ`. They fail over `𝔽_p`, where for `G = 𝔾ₘ` the loop `t ^ p` fixes the trivial
connection and does not extend to the disc, and `1 + t ^ p` fixes it and has the value `1` at
`t = 0`. The existence of horizontal trivialisations does need `R` to be a `ℚ`-algebra: over `ℤ`,
the equation `g' = g` for `𝔾ₘ` has no solution with `g(0) = 1`.

## Main definitions

* `TauCeti.HopfAlgebra.regularToPuncturedGaugeGroupoid k H R`: the functor restricting connections
  on the disc to the punctured disc.
* `TauCeti.HopfAlgebra.regularGaugeGroupoidFibre k H R`: the functor sending a gauge
  transformation over the disc to its value at `t = 0`.
* `TauCeti.HopfAlgebra.puncturedHomEquiv a b`: over a `ℚ`-algebra `R`, the isomorphisms over the
  punctured disc between two regular connections are the elements of `G(R)`.

## Main results

* `TauCeti.HopfAlgebra.exists_pointGauge_eq_zero_and_positiveLoopEvalZero_eq`: horizontal
  trivialisation with prescribed value at `t = 0`.
* `TauCeti.HopfAlgebra.bijective_positiveLoopEvalZero_of_pointGauge_eq`: over a `ℚ`-algebra, the
  gauge transformations between two connections on the disc are the elements of `G(R)`.
* `TauCeti.HopfAlgebra.existsUnique_mapValue_eq_and_pointGauge_eq`: a gauge transformation over
  the punctured disc between regular connections extends uniquely to the disc.
* `TauCeti.HopfAlgebra.full_regularToPuncturedGaugeGroupoid` and
  `TauCeti.HopfAlgebra.isEquivalence_regularGaugeGroupoidFibre`: the groupoid forms of these.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.4, Lemma 4.4.2, for the statement over `ℂ`. The proof here is by formal flows.
* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2.6, for the gauge action.
-/

public section

open CategoryTheory WithConv PowerSeries TensorProduct
open scoped LaurentSeries

universe u v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {R : Type w} [CommRing R] [Algebra k R]

section Horizontal

/-- The connection `d + A` as a derivation of the coordinate ring `B ⊗[k] H` of the trivial torsor
over `Spec B`: the derivation `D` of `B` plus the left-invariant field of `A`. -/
private noncomputable def torsorDerivation {B : Type*} [CommRing B] [Algebra k B]
    (D : Derivation k B B) (A : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    Derivation k (B ⊗[k] H) (B ⊗[k] H) :=
  ((D.baseChange H).restrictScalars k).conjAlgEquiv (Algebra.TensorProduct.comm k H B) +
    (Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv A)).restrictScalars k

/-- The derivation `torsorDerivation D A` lifts `D`. -/
private theorem torsorDerivation_tmul_one {B : Type*} [CommRing B] [Algebra k B]
    (D : Derivation k B B) (A : Derivation k H (Bialgebra.CounitAlgebra k H B)) (b : B) :
    torsorDerivation D A (b ⊗ₜ 1) = D b ⊗ₜ 1 := by
  have h : (b ⊗ₜ[k] (1 : H)) = algebraMap B (B ⊗[k] H) b := by
    simp [Algebra.TensorProduct.algebraMap_apply]
  simp only [torsorDerivation, add_apply, Derivation.conjAlgEquiv_apply,
    Derivation.restrictScalars_apply]
  rw [h, Derivation.map_algebraMap, ← h]
  simp

/-- On the coordinates of the group, a section `G` of the trivial torsor followed by the derivation
`torsorDerivation D A` is the convolution product `G ⋆ A`. -/
private theorem apply_torsorDerivation_one_tmul {B : Type*} [CommRing B] [Algebra k B]
    (D : Derivation k B B) (A : Derivation k H (Bialgebra.CounitAlgebra k H B))
    (G : B ⊗[k] H →ₐ[B] B) (h : H) :
    G (torsorDerivation D A (1 ⊗ₜ h)) =
      (toConv ((G.restrictScalars k).comp Algebra.TensorProduct.includeRight).toLinearMap *
        toConv ((Bialgebra.CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
          (A : H →ₗ[k] Bialgebra.CounitAlgebra k H B))).ofConv h := by
  simp only [torsorDerivation, add_apply, Derivation.conjAlgEquiv_apply,
    Derivation.restrictScalars_apply, Algebra.TensorProduct.comm_symm_tmul,
    Derivation.baseChange_tmul, Derivation.map_one_eq_zero, tmul_zero, map_zero, zero_add,
    Bialgebra.leftInvariantDerivation_apply, TensorProduct.comul_tmul, CommSemiring.comul_apply,
    LinearMap.convMul_apply]
  induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
      LinearMap.tensorComponent_tmul, LinearMap.comp_apply, Derivation.coeFn_coe,
      AlgEquiv.toLinearMap_apply, tangentBaseChangeLieEquiv_tmul, AlgEquiv.apply_symm_apply,
      one_mul, map_smul, smul_eq_mul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, mul_comm]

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
  obtain ⟨G, ⟨hGD, hGε⟩, -⟩ := Derivation.existsUnique_algHom_derivative_eq (torsorDerivation D A)
    (torsorDerivation_tmul_one D A) (ε : R⟦X⟧ ⊗[k] H →+* R) hε
  refine ⟨toConv ((G.restrictScalars k).comp Algebra.TensorProduct.includeRight), ?_, ?_⟩
  · -- `gauge g A = 0` says `g' = g ⋆ A`, that is, horizontality of the section `G` on `1 ⊗ H`.
    rw [Derivation.pointGauge_eq_iff]
    refine ofConv_injective (LinearMap.ext fun h ↦ ?_)
    simp only [Derivation.coe_zero_linearMap, LinearMap.comp_zero, toConv_zero, zero_mul, sub_zero]
    exact (hGD _).trans (apply_torsorDerivation_one_tmul D A G h)
  · refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
    rw [ofConv_positiveLoopEvalZero_apply]
    exact (hGε _).trans (by simp [ε])

end Horizontal

section Fibre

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
    exact (LinearMap.congr_fun hg h).symm
  · rintro ⟨c, rfl⟩
    ext1 h
    simp

variable (k R) in
/-- A `k`-algebra without additive torsion embeds in a `k`-algebra which is a `ℚ`-algebra. -/
private theorem exists_injective_algHom_algebra_rat [HasUniqueDiv R] :
    ∃ (S : Type w) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra ℚ S) (φ : R →ₐ[k] S),
      Function.Injective φ :=
  ⟨R ⊗[ℤ] ℚ, inferInstance, inferInstance, Algebra.TensorProduct.rightAlgebra,
    Algebra.TensorProduct.includeLeft,
    Algebra.TensorProduct.includeLeft_injective (algebraMap ℤ ℚ).injective_int⟩

/-- **Coefficient maps commute with `d/dX`**, as a `k`-derivation of power series over a
`k`-algebra. -/
theorem derivative_restrictScalars_mapAlgHom {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (f : R⟦X⟧) : d⁄dX.restrictScalars k (PowerSeries.mapAlgHom φ f) =
      PowerSeries.mapAlgHom φ (d⁄dX.restrictScalars k f) :=
  derivative_map f (φ : R →+* S)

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
  have hs : u * (g'⁻¹ * g) * u⁻¹ ∈ D.pointGaugeStabilizer (H := H) 0 := by
    rw [Derivation.mem_pointGaugeStabilizer_iff, D.pointGauge_mul, ← hu,
      D.pointGauge_inv_pointGauge, D.pointGauge_mul, D.pointGauge_mul, hg, ← hg',
      D.pointGauge_inv_pointGauge]
  rw [pointGaugeStabilizer_derivative_zero] at hs
  obtain ⟨c, hc⟩ := hs
  have hc₁ : c = 1 := by
    rw [← positiveLoopEvalZero_constantPositiveLoop c, hc]
    simp [h]
  rw [hc₁, map_one, eq_comm, mul_inv_eq_one, mul_eq_left, inv_mul_eq_one] at hc
  exact hc.symm

/-- **A gauge transformation between connections on the disc is determined by its value at
`t = 0`** when `R` has no additive torsion. -/
theorem eq_of_pointGauge_eq_of_positiveLoopEvalZero_eq [HasUniqueDiv R]
    {A A' : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)} {g g' : WithConv (H →ₐ[k] R⟦X⟧)}
    (hg : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).pointGauge g A = A')
    (hg' : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).pointGauge g' A = A')
    (h : positiveLoopEvalZero k H R g = positiveLoopEvalZero k H R g') : g = g' := by
  obtain ⟨S, _, _, _, φ, hφ⟩ := exists_injective_algHom_algebra_rat k R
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
by evaluation at `t = 0`, for a `ℚ`-algebra `R`. In particular any two connections on the disc are
gauge equivalent. -/
theorem bijective_positiveLoopEvalZero_of_pointGauge_eq [Algebra ℚ R]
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

end Fibre

section Punctured

/-- Coefficient maps commute with the inclusion of power series into Laurent series: the
naturality of `CommAlgCat.ofPowerSeries`. -/
private theorem mapAlgHom_comp_ofPowerSeriesAlg {S : Type w} [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) :
    (HahnSeries.mapAlgHom φ).comp (HahnSeries.ofPowerSeriesAlg ℤ k) =
      (HahnSeries.ofPowerSeriesAlg ℤ k : S⟦X⟧ →ₐ[k] S⸨X⸩).comp (PowerSeries.mapAlgHom φ) := by
  simpa using congrArg CommAlgCat.Hom.hom
    ((CommAlgCat.ofPowerSeries k).naturality (CommAlgCat.ofHom φ)).symm

/-- The case of a `ℚ`-algebra in `existsUnique_mapValue_eq_and_pointGauge_eq`, without the statement
about the connections: the loop `g` is positive. -/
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
    rw [← Derivation.mapValue_pointGauge (d⁄dX.restrictScalars k) ι D
      (relativeLaurentSeriesDerivation_ofPowerSeriesAlg k R), hv, map_zero]
  -- Between the horizontal trivialisations of `A` and `A'`, the loop `g` becomes constant.
  have hs : AlgHom.mapValue ι u' * g * (AlgHom.mapValue ι u)⁻¹ ∈
      D.pointGaugeStabilizer (H := H) 0 := by
    rw [Derivation.mem_pointGaugeStabilizer_iff, ← key hu, D.pointGauge_mul,
      D.pointGauge_inv_pointGauge, D.pointGauge_mul, hg, key hu', key hu]
  rw [pointGaugeStabilizer_relativeLaurentSeriesDerivation_zero] at hs
  obtain ⟨c, hc⟩ := hs
  have hcι : AlgHom.mapValue ι (constantPositiveLoop k H R c) =
      AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) c := by
    ext h : 2
    simp [AlgHom.mapValue_apply, ι, HahnSeries.algebraMap_apply]
  refine ⟨u'⁻¹ * constantPositiveLoop k H R c * u, ?_⟩
  rw [map_mul, map_mul, hcι, hc, map_inv]
  group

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
  obtain ⟨p, rfl⟩ : ∃ p : WithConv (H →ₐ[k] R⟦X⟧),
      AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p = g := by
    -- Extend after embedding `R` in a `ℚ`-algebra; positivity of a loop descends.
    obtain ⟨S, _, _, _, φ, hφ⟩ := exists_injective_algHom_algebra_rat k R
    have hcomp := mapAlgHom_comp_ofPowerSeriesAlg φ
    have hS := congrArg (Derivation.mapValue (HahnSeries.mapAlgHom φ)) hg
    rw [Derivation.mapValue_pointGauge _ _ _ (relativeLaurentSeriesDerivation_mapAlgHom φ),
      ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Derivation.mapValue_comp, hcomp,
      Derivation.mapValue_comp, LinearMap.comp_apply, LinearMap.comp_apply] at hS
    obtain ⟨q, hq⟩ := exists_mapValue_eq_of_pointGauge_mapValue_eq_of_rat hS
    obtain ⟨p, hp⟩ := (map_mem_range_positiveLoopToLoop_app_iff (f := CommAlgCat.ofHom φ) hφ).1
      ⟨q, (positiveLoopToLoop_app_apply k H (.of k S) q).trans hq⟩
    exact ⟨p, (positiveLoopToLoop_app_apply k H (.of k R) p).symm.trans hp⟩
  refine ⟨p, ⟨rfl, ?_⟩, fun q hq ↦
    AlgHom.mapValue_injective HahnSeries.ofPowerSeries_injective hq.1⟩
  refine Derivation.eq_of_forall_mapValue_eq
    (fun _ : Unit ↦ (HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩))
    (fun x y h ↦ HahnSeries.ofPowerSeries_injective (h ())) fun _ ↦ ?_
  rw [Derivation.mapValue_pointGauge _ _ _ (relativeLaurentSeriesDerivation_ofPowerSeriesAlg k R),
    hg]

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

/-- The restriction functor restricts the tangent vector `A` of a connection `d + A dt`. -/
@[simp]
theorem regularToPuncturedGaugeGroupoid_obj_objEquiv
    (A : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)) :
    (regularToPuncturedGaugeGroupoid k H R).obj (Derivation.GaugeGroupoid.objEquiv _ A) =
      Derivation.GaugeGroupoid.objEquiv _
        (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A) :=
  Derivation.GaugeGroupoid.map_obj_objEquiv _ _ _ A

/-- The restriction functor sends a gauge transformation over the disc to the loop it defines. -/
@[simp]
theorem gauge_regularToPuncturedGaugeGroupoid_map
    {a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H} (f : a ⟶ b) :
    Derivation.GaugeGroupoid.gauge ((regularToPuncturedGaugeGroupoid k H R).map f) =
      AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) (Derivation.GaugeGroupoid.gauge f) :=
  Derivation.GaugeGroupoid.gauge_map _ _ _ f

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
noncomputable def regularGaugeGroupoidFibre :
    (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H ⥤
      SingleObj (WithConv (H →ₐ[k] R)) where
  obj _ := SingleObj.star _
  map f := positiveLoopEvalZero k H R (Derivation.GaugeGroupoid.gauge f)
  map_id _ := by rw [Derivation.GaugeGroupoid.gauge_id, map_one, SingleObj.id_as_one]
  map_comp _ _ := by rw [Derivation.GaugeGroupoid.gauge_comp, map_mul, SingleObj.comp_as_mul]

/-- The fibre functor evaluates gauge transformations at `t = 0`. -/
@[simp]
theorem regularGaugeGroupoidFibre_map
    {a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H} (f : a ⟶ b) :
    (regularGaugeGroupoidFibre k H R).map f =
      positiveLoopEvalZero k H R (Derivation.GaugeGroupoid.gauge f) :=
  (rfl)

/-- An isomorphism of connections on the disc is determined by its fibre at `t = 0` when `R` has no
additive torsion. -/
instance faithful_regularGaugeGroupoidFibre [HasUniqueDiv R] :
    (regularGaugeGroupoidFibre k H R).Faithful where
  map_injective {_ _ f f'} h := Derivation.GaugeGroupoid.hom_ext <|
    eq_of_pointGauge_eq_of_positiveLoopEvalZero_eq (Derivation.GaugeGroupoid.pointGauge_gauge f)
      (Derivation.GaugeGroupoid.pointGauge_gauge f') h

/-- **Over a `ℚ`-algebra `R`, connections on the disc are equivalent to their fibres at `t = 0`**:
the gauge groupoid of connections on the disc is equivalent to the one-object groupoid of `G(R)`. -/
instance isEquivalence_regularGaugeGroupoidFibre [Algebra ℚ R] :
    (regularGaugeGroupoidFibre k H R).IsEquivalence where
  faithful := have := HasUniqueDiv.of_module_rat R; inferInstance
  full.map_surjective {a b} g₀ := by
    obtain ⟨A, rfl⟩ := (Derivation.GaugeGroupoid.objEquiv _).surjective a
    obtain ⟨A', rfl⟩ := (Derivation.GaugeGroupoid.objEquiv _).surjective b
    obtain ⟨⟨g, hg⟩, h⟩ := (bijective_positiveLoopEvalZero_of_pointGauge_eq A A').surjective g₀
    exact ⟨Derivation.GaugeGroupoid.homMk g hg, by
      rw [regularGaugeGroupoidFibre_map, Derivation.GaugeGroupoid.gauge_homMk]; exact h⟩
  essSurj.mem_essImage _ := ⟨Derivation.GaugeGroupoid.objEquiv _ 0, ⟨Iso.refl _⟩⟩

/-- The fibre at `t = 0` commutes with base change along a `k`-algebra map `φ : R → S`. -/
theorem regularGaugeGroupoidFibre_map_map {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    {a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H} (f : a ⟶ b) :
    (regularGaugeGroupoidFibre k H S).map
        ((Derivation.GaugeGroupoid.map (PowerSeries.mapAlgHom φ) _
          (derivative_restrictScalars_mapAlgHom φ)).map f) =
      AlgHom.mapValue φ ((regularGaugeGroupoidFibre k H R).map f) := by
  rw [regularGaugeGroupoidFibre_map, Derivation.GaugeGroupoid.gauge_map,
    positiveLoopEvalZero_naturality, regularGaugeGroupoidFibre_map]

/-- Restriction to the punctured disc commutes with base change along a `k`-algebra map
`φ : R → S`. -/
theorem regularToPuncturedGaugeGroupoid_comp_map {S : Type w} [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) :
    regularToPuncturedGaugeGroupoid k H R ⋙
        Derivation.GaugeGroupoid.map (HahnSeries.mapAlgHom φ) _
          (relativeLaurentSeriesDerivation_mapAlgHom φ) =
      Derivation.GaugeGroupoid.map (PowerSeries.mapAlgHom φ) _
          (derivative_restrictScalars_mapAlgHom φ) ⋙
        regularToPuncturedGaugeGroupoid k H S := by
  refine (Derivation.GaugeGroupoid.map_comp _ _ _ _ _ _).trans <|
    .trans ?_ (Derivation.GaugeGroupoid.map_comp _ _ _ _ _ _).symm
  simp only [mapAlgHom_comp_ofPowerSeriesAlg]

/-- **Isomorphisms over the punctured disc between regular connections are the elements of `G(R)`**,
for a `ℚ`-algebra `R`: extend the isomorphism to the disc and take its value at `t = 0`. This
identifies the groupoid of regular connections with the fibre product of two copies of the
connections on the disc over the one-object groupoid of `G(R)`; composition is multiplication in
`G(R)` (`TauCeti.HopfAlgebra.puncturedHomEquiv_comp`). -/
noncomputable def puncturedHomEquiv [Algebra ℚ R]
    (a b : (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).GaugeGroupoid H) :
    ((regularToPuncturedGaugeGroupoid k H R).obj a ⟶
      (regularToPuncturedGaugeGroupoid k H R).obj b) ≃ WithConv (H →ₐ[k] R) :=
  have := HasUniqueDiv.of_module_rat R
  (Functor.FullyFaithful.ofFullyFaithful
    (regularToPuncturedGaugeGroupoid k H R)).homEquiv.symm.trans
    (Functor.FullyFaithful.ofFullyFaithful (regularGaugeGroupoidFibre k H R)).homEquiv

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

end Groupoid

end TauCeti.HopfAlgebra
