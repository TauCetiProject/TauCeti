/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Laurent.Chart
public import TauCeti.Algebra.Cluster.Seed.Word

/-!
# Transport of Laurent representatives along mutation words

Classical Laurent representatives of the coordinates reached along a mutation word are transported
along a coefficient ring homomorphism `ψ : R →+* R'`: if `ψ` intertwines the scalar maps of the two
coefficient systems and the reached exchange data correspond, then mapping the coefficients of a
representative along `ψ` and evaluating in the initial Laurent chart of the target seed gives the
coordinate of the target seed reached along the same word
(`Seed.IsMutationWord.laurentChart_mapRingHom_coordinate`). The one-step case is
`Seed.IsMutation.laurentChart_mapRingHom_pivot`.
-/

public section

namespace TauCeti.Seed

open LaurentRing

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I}
  {𝕂' R' D : Type*} [CommMonoidWithZero 𝕂'] [CommSemiring R'] [Semiring D] [Algebra R' D]
  {c' : CoefficientSystem 𝕂' R'}

/-- Suppose `s₁` and `t₁` have corresponding exchange data under `μ` and `ψ` intertwines their
scalar maps. In the chart of `s₀`, let `x i` represent the coordinates of `s₁` and `x'` the
pivot coordinate of `s₂` after mutating at `k`. If mapping the coefficients of `x i` along `ψ`
gives representatives of the coordinates of `t₁` in the chart of `t₀`, then mapping the
coefficients of `x'` along `ψ` represents the pivot coordinate of `t₂` after the same mutation. -/
theorem IsMutation.laurentChart_mapRingHom_pivot
    {s₀ s₁ s₂ : Seed c row 1 B} {t₀ t₁ t₂ : Seed c' row 1 D} {k : K}
    (hmut_s : s₁.IsMutation k s₂) (ψ : R →+* R') (μ : 𝕂 →*₀ 𝕂')
    (hscalar : ψ.toMonoidWithZeroHom.comp c.toScalar = c'.toScalar.comp μ)
    (hstate : s₁.state.map μ = t₁.state) (hmut_t : t₁.IsMutation k t₂)
    {x : I → LaurentRing R I} {x' : LaurentRing R I}
    (hx : ∀ i, s₀.laurentChart (x i) = (s₁.chart.monomial (Finsupp.single i 1) : B))
    (hx' : s₀.laurentChart x' = (s₂.chart.monomial (Finsupp.single (row k) 1) : B))
    (ih : ∀ i, t₀.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ (x i)) =
      (t₁.chart.monomial (Finsupp.single i 1) : D)) :
    t₀.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ x') =
      (t₂.chart.monomial (Finsupp.single (row k) 1) : D) := by
  let g := AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
  have hmul : x' * x (row k) =
      MvPolynomial.aeval x (s₁.state.exchangeNumeratorPolynomial c k) := by
    apply s₀.laurentChart_injective
    rw [map_mul, hx', hx, hmut_s.coordinate_eq,
      s₁.exchangeElement_mul_coordinate_eq_laurentChart_toLaurent,
      s₁.map_aeval_eq_laurentChart_toLaurent s₀.laurentChart x hx]
  have hleft : t₀.laurentChart (g x') * (t₁.chart.monomial (Finsupp.single (row k) 1) : D) =
      (t₂.chart.monomial (Finsupp.single (row k) 1) : D) *
        t₁.chart.monomial (Finsupp.single (row k) 1) := by
    calc
      t₀.laurentChart (g x') * (t₁.chart.monomial (Finsupp.single (row k) 1) : D)
        = t₀.laurentChart (g (x' * x (row k))) := by rw [map_mul, map_mul, ih]
      _ = t₀.laurentChart (g (MvPolynomial.aeval x
            (s₁.state.exchangeNumeratorPolynomial c k))) := by
        rw [hmul]
      _ = t₀.laurentChart (MvPolynomial.aeval (fun i ↦ g (x i))
            (t₁.state.exchangeNumeratorPolynomial c' k)) := by
        dsimp only [g]
        rw [MvPolynomial.map_aeval_eq_aeval_map ψ _
          (AddMonoidAlgebra.mapRingHom_comp_algebraMap ψ).symm,
          ExchangeData.map_exchangeNumeratorPolynomial ψ hscalar, hstate]
      _ = _ := by
        rw [t₁.map_aeval_eq_laurentChart_toLaurent t₀.laurentChart _ ih,
          ← t₁.exchangeElement_mul_coordinate_eq_laurentChart_toLaurent, hmut_t.coordinate_eq]
  exact (t₁.chart.monomial (Finsupp.single (row k) 1)).isUnit.mul_right_cancel hleft

/-- Suppose `ψ` intertwines the scalar maps and the exchange data of seeds reached along
matching mutation words from `s₀` and `t₀` correspond under `μ`. If `rep` gives Laurent
representatives of the reached coordinates in the chart of `s₀`, then mapping the coefficients
of `rep w hw_s i` along `ψ` and evaluating in the chart of `t₀` gives coordinate `i` of the seed
reached from `t₀` along `w`. -/
theorem IsMutationWord.laurentChart_mapRingHom_coordinate
    (ψ : R →+* R') (μ : 𝕂 →*₀ 𝕂')
    (hscalar : ψ.toMonoidWithZeroHom.comp c.toScalar = c'.toScalar.comp μ)
    {s₀ : Seed c row 1 B} {t₀ : Seed c' row 1 D}
    (hstate : ∀ {w' : List K} {s₁ : Seed c row 1 B} {t₁ : Seed c' row 1 D},
      s₀.IsMutationWord w' s₁ → t₀.IsMutationWord w' t₁ → s₁.state.map μ = t₁.state)
    (rep : ∀ (w' : List K) {s₁ : Seed c row 1 B}, s₀.IsMutationWord w' s₁ → I → LaurentRing R I)
    (hrep : ∀ (w' : List K) {s₁ : Seed c row 1 B} (hw' : s₀.IsMutationWord w' s₁) (i : I),
      s₀.laurentChart (rep w' hw' i) = (s₁.chart.monomial (Finsupp.single i 1) : B))
    {w : List K} {s₁ : Seed c row 1 B} {t₁ : Seed c' row 1 D}
    (hw_s : s₀.IsMutationWord w s₁) (hw_t : t₀.IsMutationWord w t₁) (i : I) :
    t₀.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ (rep w hw_s i)) =
      (t₁.chart.monomial (Finsupp.single i 1) : D) := by
  induction w using List.reverseRecOn generalizing s₁ t₁ i with
  | nil =>
    obtain rfl := isMutationWord_nil_iff.mp hw_s
    obtain rfl := isMutationWord_nil_iff.mp hw_t
    have hX : rep [] hw_s i = LaurentRing.X i :=
      s₀.laurentChart_injective ((hrep [] hw_s i).trans (s₀.laurentChart_X i).symm)
    rw [hX, LaurentRing.mapRingHom_X, laurentChart_X]
  | append_singleton w k ih =>
    obtain ⟨s', hw_s', hkw_s⟩ := isMutationWord_append_iff.mp hw_s
    obtain ⟨t', hw_t', hkw_t⟩ := isMutationWord_append_iff.mp hw_t
    have hmut_s := isMutationWord_singleton_iff.mp hkw_s
    have hmut_t := isMutationWord_singleton_iff.mp hkw_t
    obtain rfl | hi := eq_or_ne i (row k)
    · exact hmut_s.laurentChart_mapRingHom_pivot ψ μ hscalar (hstate hw_s' hw_t')
        hmut_t (hrep w hw_s') (hrep (w ++ [k]) hw_s (row k)) (ih hw_s' hw_t')
    · have hrep_eq : rep (w ++ [k]) hw_s i = rep w hw_s' i :=
        s₀.laurentChart_injective ((hrep (w ++ [k]) hw_s i).trans
          ((congrArg Units.val (hmut_s.coordinate_eq_of_ne i hi)).trans (hrep w hw_s' i).symm))
      rw [hrep_eq, ih hw_s' hw_t' i, congrArg Units.val (hmut_t.coordinate_eq_of_ne i hi)]

end TauCeti.Seed
