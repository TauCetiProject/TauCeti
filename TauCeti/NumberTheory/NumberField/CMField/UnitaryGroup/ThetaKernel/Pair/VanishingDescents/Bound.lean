/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.RankOneMap
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortIsotropic.IsotropicSplitting
public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.ShortPair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ConstantTerm.ZeroTerm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Signed

/-!
# Theta minus its zero term along hyperbolic planes

Let `E` be a CM field containing primitive fourth and seventh roots of unity, `D` an isotropic
splitting of a framed hermitian space `V` of signs `s` over `V₀` along `p`, with isotropic frame
`k`, and `T` a framed hermitian space of signs `s′`. The splitting induces a splitting of
`Hom(V, T)` over `Hom(V₀, T)` (`TauCeti.IsotropicSplitting.homSource`), with zero term `ev` for a
probability measure `μ`. For a lattice-invariant functional `θ` on `Hom(V, T)` and a theta
functional `θ₀` on `Hom(V₀, T)`, this file bounds `ℓ = θ - θ₀ ∘ ev` on the theta kernel.

The form `ℓ` is invariant under the rational rank-one maps `z ⟨k_j, ·⟩_V` and has mean zero along
them, so it satisfies the invariance and mean-zero conditions in the definition of a short pair
(`TauCeti.WeilData.IsShortPair`) for the columns of `k`. It is controlled by the differences
`θ(f) - θ(ϱ(x⁻¹ k b) f)` (`TauCeti.IsotropicSplitting.norm_sub_apply_zeroTerm_le`), so
`ℓ(ω_{a,b}(g, h) f)` grows at most like a power of `ht_V(g) ht_T(h)`. When `D` splits a single
plane off `V`, the isotropic vector of the plane lies in the lattice of `V · γ g` with length
`ht_V(g)⁻¹` for a rational `γ`
(`TauCeti.IsotropicSplitting.exists_k_col_mem_lattice_rationalEmbedding_mul`); with a short basis
of the lattice of `T · h`, the decay of the theta kernel of a short pair
(`TauCeti.WeilData.exists_norm_apply_pairWeilRep_mul_pow_le`) then shows that
`ℓ(ω_{a,b}(γ g, h) F)` decays faster than any power of `ht_V(g)`, polynomially in `ht_T(h)`, for
the data `F = v ⊗ Ψ·f₀` with `Ψ` Schwartz–Bruhat above a set of places disjoint from its
conjugate. For `T` of height `1` everywhere, for instance `T` definite, the case `N = 0` is a
bound independent of `g` and `h`.

Integrated against a bounded function on `G(s′)` whose descents to `V₀` vanish, this bound is the
input for showing that its descent to `V₀` plus one plane is bounded; that consequence is not proved
here.

## Main results

* `TauCeti.IsotropicSplitting.apply_sub_zeroTerm_dataHeisenbergRep_sum_rankOneMap`: `ℓ` is
  invariant under the rational maps `∑_j z_j ⟨k_j, ·⟩_V`.
* `TauCeti.IsotropicSplitting.quotientMean_sub_zeroTerm_eq_zero`: `ℓ` has mean zero along the
  rank-one maps of `k`.
* `TauCeti.IsotropicSplitting.exists_norm_sub_zeroTerm_pairWeilRep_le`: polynomial growth
  `‖ℓ(ω_{a,b}(g, h) f)‖ ≤ Y ‖f‖ (ht_V(g) ht_T(h))^A`.
* `TauCeti.IsotropicSplitting.exists_norm_sub_zeroTerm_pairWeilRep_schrodingerOp_mul_pow_le`:
  along one plane and for the data `v ⊗ Ψ·f₀`,
  `‖ℓ(ω_{a,b}(γ g, h) (v ⊗ Ψ·f₀))‖ ht_V(g)^N ≤ K M_M(v) ht_T(h)^B` for a rational `γ`.

## References

Adapted from `New.SiegelWeil.theta_sub_zeroTerm_rho_ratMap`,
`New.SiegelWeil.subspaceMean_theta_sub_zeroTerm_eq_zero` and
`New.SiegelWeil.exists_norm_theta_sub_zeroTerm_le` in
`src/New/OneLift/FalseLifts/HyperbolicPlaneStep.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean. There `T` is definite with signs `1`, the
character `b` is trivial and the bound is uniform; here `T` is arbitrary and the bound carries the
height of `T` and any power of the height of `V`.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s')

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} (θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ)
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)

include hθ in
/-- **Theta minus its zero term is invariant along the rank-one maps of `k`**: for a form `θ`
invariant under the rational vectors of `Hom(V, T)`, the form `θ - θ₀ ∘ ev` is invariant under the
Heisenberg operators of the rational maps `∑_j z_j ⟨k_j, ·⟩_V`, where `ev` is the zero term of the
induced splitting of `Hom(V, T)`. -/
theorem apply_sub_zeroTerm_dataHeisenbergRep_sum_rankOneMap (z : p → n' → E)
    (f : W.spaceOfData (pairSigns s' s)) :
    (θ - θ₀ ∘L (D.homSource T).zeroTerm W μ θ θ₀) (W.dataHeisenbergRep (pairSigns s' s)
      ((V.hom T).rationalVectors (∑ j, V.rankOneMap (z j) (D.k.col j))) f) =
      (θ - θ₀ ∘L (D.homSource T).zeroTerm W μ θ θ₀) f := by
  have h_zero := (D.homSource T).apply_zeroTerm_dataHeisenbergRep_kVec_add_coreVec W μ θ₀ hθ
    (vec (T.gram * of fun i j ↦ z j i)ᵀ) 0 f
  rw [map_zero, map_zero, add_zero] at h_zero
  rw [_root_.sub_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, D.sum_rankOneMap_k_col, D.rationalVectors_hom_mul_lCoord,
    h_zero, ← D.rationalVectors_hom_mul_lCoord, dataHeisenbergRep_eq, hθ.apply_heisenbergRep]

section Mean

variable [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- **Theta minus its zero term has mean zero along the rank-one maps of `k`**: for a spanning
family `u` of `E^{n′}` and `Z` the span of the rank-one maps `u_i ⟨k_j, ·⟩_V`, the mean over
`Z(𝔸) / Z(E)` of `(θ - θ₀ ∘ ev)(ϱ(a) f)` is zero, where `ev` is the zero term of the induced
splitting of `Hom(V, T)` for a right-invariant probability measure `μ`. -/
theorem quotientMean_sub_zeroTerm_eq_zero {ι : Type*} {u : ι → n' → E}
    (hu : Submodule.span E (Set.range u) = ⊤) (f : W.spaceOfData (pairSigns s' s)) :
    (Submodule.span E (Set.range fun ij : ι × p ↦
        V.rankOneMap (u ij.1) (D.k.col ij.2))).rationalPoints.quotientMean
      (fun a ↦ (θ - θ₀ ∘L (D.homSource T).zeroTerm W μ θ θ₀) (W.dataHeisenbergRep
        (pairSigns s' s) ((V.hom T).frameCoords.symm a) f)) = 0 := by
  set Z := Submodule.span E (Set.range fun ij : ι × p ↦ V.rankOneMap (u ij.1) (D.k.col ij.2))
  set D' := D.homSource T
  have hZ : LinearMap.range D'.k.mulVecLin = Z := D.range_homSource_k_mulVecLin T hu
  have hiso : ∀ γ ∈ Z, ∀ η ∈ Z, (V.hom T).gramForm γ η = 0 := fun _ hγ _ hη ↦
    V.gramForm_hom_eq_zero_of_mem_span_rankOneMap T (.inr D.gramForm_k_col_k_col) hγ hη
  have hθZ : ∀ γ ∈ Z, ∀ f, θ (W.dataHeisenbergRep (pairSigns s' s)
      ((V.hom T).rationalVectors γ) f) = θ f := fun γ _ f ↦ by
    rw [dataHeisenbergRep_eq, hθ.apply_heisenbergRep]
  -- On `Z(𝔸)`, the vectors `x⁻¹ a` are the `x⁻¹ k b`, on which `θ₀ ∘ ev` is the mean along `k`.
  have h_const (a : Z.adelicPoints) : θ₀ (D'.zeroTerm W μ θ θ₀ (W.dataHeisenbergRep
      (pairSigns s' s) ((V.hom T).frameCoords.symm a) f)) = D'.kMean W μ hθ f := by
    have ha : (a : n' × n → 𝔸[E]) ∈ (LinearMap.range D'.k.mulVecLin).adelicPoints := by
      rw [hZ]
      exact a.property
    obtain ⟨b, hb⟩ := D'.mem_adelicPoints_range_k_iff.1 ha
    have h := D'.apply_dataHeisenbergRep_zeroTerm_eq_kMean W μ hθ h₄ h₇ hθ₀
      (W.dataHeisenbergRep (pairSigns s' s) (D'.kVec b) f) 0
    simp only [HeisenbergDatum.Representation.zero_apply, map_zero] at h
    rw [← hb, ContinuousAddEquiv.symm_apply_apply, h, D'.kMean_dataHeisenbergRep_kVec]
  let _ : MeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints) := borel _
  have : BorelSpace (Z.adelicPoints ⧸ Z.rationalPoints) := ⟨rfl⟩
  set ν : Measure (Z.adelicPoints ⧸ Z.rationalPoints) := Measure.addHaarMeasure ⊤
  rw [Z.rationalPoints.quotientMean_eq_integral_out ν]
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, h_const]
  rw [integral_sub ((V.hom T).integrable_apply_dataHeisenbergRep_out W hiso hθZ ν f)
    (integrable_const _), integral_const, probReal_univ, one_smul,
    ← (V.hom T).subspaceMean_apply W hiso hθZ ν f, D'.subspaceMean_eq_kMean W hZ hiso hθZ hθ ν μ,
    sub_self]

omit [μ.IsAddRightInvariant] in
include hθ h₄ h₇ hθ₀ in
/-- **Growth of theta minus its zero term**: there are `Y` and `A` with
`‖(θ - θ₀ ∘ ev)(ω_{a,b}(g, h) f)‖ ≤ Y ‖f‖ (ht_V(g) ht_T(h))^A` for all `g`, `h` and `f`. -/
theorem exists_norm_sub_zeroTerm_pairWeilRep_le (a b : normOneAutomorphicCharacters E) :
    ∃ (Y : ℝ) (A : ℕ), ∀ (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
      (f : W.spaceOfData (pairSigns s' s)),
      ‖(θ - θ₀ ∘L (D.homSource T).zeroTerm W μ θ θ₀) (W.pairWeilRep s s' a b h₄ h₇ (g, h) f)‖ ≤
        Y * ‖f‖ * (V.height g * T.height h) ^ A := by
  obtain ⟨C, A, hC⟩ := (W.pairThetaKernel a b h₄ h₇ hθ).exists_norm_theta_omega_le
  refine ⟨C + C, A, fun g h f ↦ ?_⟩
  have hC' (f' : W.spaceOfData (pairSigns s' s)) :
      ‖θ (W.pairWeilRep s s' a b h₄ h₇ (g, h) f')‖ ≤
        C * ‖f'‖ * (V.height g * T.height h) ^ A := by
    simpa [pairThetaKernel_omega, pairThetaKernel_theta] using hC g h f'
  rw [_root_.sub_apply, ContinuousLinearMap.comp_apply]
  refine (D.homSource T).norm_sub_apply_zeroTerm_le W μ hθ h₄ h₇ hθ₀ _ fun y ↦ ?_
  -- `ϱ(x⁻¹ k y)` moves past `ω(g, h)` as `ϱ((g, h)⁻¹ x⁻¹ k y)`.
  rw [← smul_inv_smul (adelicUnitaryGroup.onHom E s s' (g, h)) ((D.homSource T).kVec y),
    ← pairWeilRep_dataHeisenbergRep]
  refine (norm_sub_le _ _).trans ?_
  have h₁ := hC' f
  have h₂ := hC' (W.dataHeisenbergRep (pairSigns s' s)
    ((adelicUnitaryGroup.onHom E s s' (g, h))⁻¹ • (D.homSource T).kVec y) f)
  rw [HeisenbergDatum.Representation.norm_apply] at h₂
  linarith

end Mean

section OnePlane

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum

variable [DecidableEq (InfinitePlace E)] (D₁ : IsotropicSplitting V.gram V₀.gram Unit)
  (μ₁ : Measure (((n' × Unit → InfiniteAdeleRing E) × (n' × Unit → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × Unit)).rationalVectors.range))
  [IsProbabilityMeasure μ₁] [μ₁.IsAddRightInvariant]
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀) (a b : normOneAutomorphicCharacters E)

include hθ h₄ h₇ hθ₀ in
/-- **Decay of theta minus its zero term along one plane after a rational translation.** Let `D₁`
split one hyperbolic plane off `V`, and let `F = v ⊗ Ψ·f₀` be the datum made of a Fock vector `v`,
a Schwartz–Bruhat function `Ψ` above a set `P` of finite places disjoint from its conjugate, and
`f₀` in the finite part. For every `N` there are `M`, `B` and `K` such that for every `v` of finite
moment `M_M(v)` and every `g ∈ G(s)` there is a rational point `γ` with
`‖(θ - θ₀ ∘ ev)(ω_{a,b}(γ g, h) F)‖ ht_V(g)^N ≤ K M_M(v) ht_T(h)^B` for all `h ∈ G(s′)`. -/
theorem exists_norm_sub_zeroTerm_pairWeilRep_schrodingerOp_mul_pow_le
    {P : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove P Ψ)
    {f₀ : W.spaceOfData (pairSigns s' s)} (hf₀ : f₀ ∈ W.finitePart (pairSigns s' s)) (N : ℕ) :
    ∃ (M B : ℕ) (K : ℝ),
      ∀ (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))),
      Fock.moment M v ≠ ⊤ → ∀ g : adelicUnitaryGroup E s, ∃ γ : unitaryGroupOf V.gram,
        ∀ h : adelicUnitaryGroup E s',
          ‖(θ - θ₀ ∘L (D₁.homSource T).zeroTerm W μ₁ θ θ₀) (W.pairWeilRep s s' a b h₄ h₇
            (V.rationalEmbedding γ * g, h) (W.realIntegrated (pairSigns s' s) v
              (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩
                f₀)))‖ * V.height g ^ N ≤
            K * (Fock.moment M v).toReal * T.height h ^ B := by
  set ℓ := θ - θ₀ ∘L (D₁.homSource T).zeroTerm W μ₁ θ θ₀
  obtain ⟨Y, A, h_growth⟩ := D₁.exists_norm_sub_zeroTerm_pairWeilRep_le T W μ₁ hθ h₄ h₇ hθ₀ a b
  obtain ⟨Z, hZ, h_basis⟩ := T.exists_basis_mem_lattice_vectorLength_le_mul_height
  obtain ⟨C, h_decay⟩ := W.exists_norm_apply_pairWeilRep_mul_pow_le h₄ h₇ a b hc hΨ hf₀ N A Y Z
    n' Unit
  refine ⟨N + A, N + 2 * A, C, fun v hv g ↦ ?_⟩
  -- A rational point making the isotropic vector `k` short, when the height exceeds `1`.
  obtain ⟨γ, hγ⟩ : ∃ γ : unitaryGroupOf V.gram, 1 < V.height g →
      D₁.k.col () ∈ (MulOpposite.op (V.rationalEmbedding γ * g) • V).lattice ∧
        (MulOpposite.op (V.rationalEmbedding γ * g) • V).vectorLength (D₁.k.col ()) =
          (V.height g)⁻¹ := by
    by_cases hg : 1 < V.height g
    · obtain ⟨γ, hγ⟩ := D₁.exists_k_col_mem_lattice_rationalEmbedding_mul () hg
      exact ⟨γ, fun _ ↦ hγ⟩
    · exact ⟨1, fun h ↦ absurd h hg⟩
  refine ⟨γ, fun h ↦ ?_⟩
  set g' := V.rationalEmbedding γ * g
  have hH : V.height g' = V.height g := V.height_rationalEmbedding_mul γ g
  obtain ⟨d, hd⟩ := h_basis h
  have h_pair (hH2 : 2 < V.height g') : ∃ (d : n' → n' → E) (c : Unit → n → E) (x y : ℝ),
      W.IsShortPair V T g' h ℓ Ψ d c x y (Z * T.height h * (2 / V.height g')) := by
    have hg1 : 1 < V.height g := by linarith
    obtain ⟨hk_mem, hk_len⟩ := hγ hg1
    have hpos : 0 < V.height g := V.height_pos g
    refine ⟨d, D₁.k.col, Z * T.height h, (V.height g)⁻¹,
      { mem_lattice_target := fun i ↦ (hd i).1
        vectorLength_target_le := fun i ↦ (hd i).2
        mem_lattice_source := fun _ ↦ hk_mem
        vectorLength_source_le := fun _ ↦ hk_len.le
        mul_le := ?_
        isotropic := .inr D₁.gramForm_k_col_k_col
        invariant := fun z f ↦ D₁.apply_sub_zeroTerm_dataHeisenbergRep_sum_rankOneMap T W μ₁ θ₀ hθ
          z f
        support_or_mean_eq_zero := .inr fun f ↦ D₁.quotientMean_sub_zeroTerm_eq_zero T W μ₁ hθ h₄
          h₇ hθ₀ d.span_eq f }⟩
    have hZT : 0 ≤ Z * T.height h := mul_nonneg hZ (T.height_pos h).le
    rw [hH, mul_div_assoc', div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (inv_nonneg.2 hpos.le)
  have h_bound := h_decay V T v g' h ℓ (T.height h) (V.height g') hv (T.one_le_height h)
    (V.height_pos g') (fun f ↦ by rw [mul_comm (T.height h)]; exact h_growth g' h f) h_pair
  rwa [hH] at h_bound

end OnePlane

end IsotropicSplitting

end TauCeti
