/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Discriminant
public import TauCeti.RingTheory.FittingIdeal.Degree
import TauCeti.RingTheory.Discriminant.Regular
import TauCeti.RingTheory.FittingIdeal.Determinant
import Mathlib.RingTheory.Extension.Cotangent.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import TauCeti.RingTheory.Kaehler.Section
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.FittingIdeal
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Duality
import TauCeti.Algebra.HopfAlgebra.Cointegral.Basic
import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
import TauCeti.Algebra.HopfAlgebra.Cointegral.DualBasis
import TauCeti.Algebra.HopfAlgebra.Cointegral.Trace
import TauCeti.RingTheory.FittingIdeal.Cotangent

/-!
# The discriminant of a finite flat group scheme

Let `H` be a commutative and cocommutative Hopf algebra, finite and free of rank `n` over a
commutative ring `R`: the coordinate ring of a finite commutative group scheme `G` of order `n` over
`Spec R`. Its discriminant over `R`, the determinant of the trace form `(a, b) ↦ Tr_{H/R}(a b)` on a
basis of `H`, generates the `n`-th power of the zeroth Fitting ideal of the module of invariant
differentials `ω_G`:

`(disc H) = Fitt₀(ω_G) ^ n`.

Over the ring of integers of a valued field this says that the discriminant of `G` has valuation
`n · deg G`, for Fargues's degree `deg G` (`AddValuation.groupSchemeDegree`). It is how Fargues
compares the degrees of two groups related by a generic isomorphism: the discriminants of two
lattices in the same algebra differ by the square of the index of one in the other.

The proof uses integrals and cointegrals. For a left integral `t` and a right cointegral `φ`, the
trace form is `ε(t) / φ(t)` times the Frobenius form `(a, b) ↦ φ(a b)`
(`TauCeti.IsRightCointegral.apply_mul_trace`), and the dual basis formula `∑ φ(x t₁) S(t₂) = φ(t) x`
shows that the Gram determinant of the Frobenius form divides `φ(t) ^ n`. For `t` in the zeroth
Fitting ideal of the augmentation ideal, `ε(t)` lies in `Fitt₀(ω_G)`; and as `t` and `φ` range over
the zeroth Fitting ideals of the augmentation ideals of `H` and of its Cartier dual, the values
`φ(t)` generate the unit ideal
(`TauCeti.Bialgebra.span_apply_fittingIdeal_augmentationIdeal_eq_top`).

## Main results

* `TauCeti.Bialgebra.span_discr_eq_fittingIdeal_cotangentSpace_pow`:
  `(disc H) = Fitt₀(ω_G) ^ n` for a basis of `H` with `n` elements.

## References

* L. Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*,
  J. reine angew. Math. 645 (2010), 1–39, §1.3–§2.
* R. G. Larson and M. E. Sweedler, *An associative orthogonal bilinear form for Hopf algebras*,
  Amer. J. Math. 91 (1969), 75–94.
-/

public section

open Coalgebra
open scoped Coalgebra

namespace TauCeti.Bialgebra

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The endomorphism of `H` whose matrix in the basis `b` is the Gram matrix `(ψ (b i * b j))` of
the bilinear form `(x, y) ↦ ψ (x * y)`. -/
private noncomputable def gramEnd (b : Module.Basis ι R H) (ψ : Module.Dual R H) : H →ₗ[R] H :=
  b.toDualEquiv.symm.toLinearMap ∘ₗ (LinearMap.mul R H).compr₂ ψ

private theorem repr_gramEnd (b : Module.Basis ι R H) (ψ : Module.Dual R H) (x : H) (i : ι) :
    b.repr (gramEnd b ψ x) i = ψ (x * b i) := by
  rw [← b.toDual_apply_left, gramEnd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← b.toDualEquiv_apply, LinearEquiv.apply_symm_apply, LinearMap.compr₂_apply,
    LinearMap.mul_apply']

private theorem gramEnd_smul (b : Module.Basis ι R H) (c : R) (ψ : Module.Dual R H) :
    gramEnd b (c • ψ) = c • gramEnd b ψ := by
  ext x
  refine b.repr.injective (Finsupp.ext fun i ↦ ?_)
  simp [repr_gramEnd]

/-- The Gram endomorphism of the trace form has the discriminant as determinant. -/
private theorem det_gramEnd_trace (b : Module.Basis ι R H) :
    (gramEnd b (Algebra.trace R H)).det = Algebra.discr R b := by
  rw [← LinearMap.det_toMatrix b, Algebra.discr_def, ← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, repr_gramEnd, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply]

/-- For a right cointegral `φ` and a left integral `t`, the Gram determinant of the Frobenius form
`(x, y) ↦ φ (x * y)` divides `φ(t) ^ rank H`: by the dual basis formula `∑ φ(x t₁) S(t₂) = φ(t) x`,
the Gram endomorphism has a left inverse up to the scalar `φ(t)`. -/
private theorem exists_mul_det_gramEnd_eq_pow {φ : Module.Dual R H} (hφ : IsRightCointegral φ)
    {t : H} (ht : t ∈ leftIntegral R H) (b : Module.Basis ι R H) :
    ∃ c : R, c * (gramEnd b φ).det = φ t ^ Module.finrank R H := by
  classical
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  let r := ℛ R t
  let e : H →ₗ[R] H := ∑ k ∈ r.index,
    (b.toDual.flip (r.left k)).smulRight (HopfAlgebra.antipode R (r.right k))
  refine ⟨e.det, ?_⟩
  have he : e ∘ₗ gramEnd b φ = φ t • LinearMap.id := by
    ext x
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ← hφ.sum_apply_mul_smul_antipode ht r x, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.smulRight_apply, LinearMap.flip_apply, ← b.toDualEquiv_apply, gramEnd,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.compr₂_apply, LinearMap.mul_apply']
  rw [← LinearMap.det_comp, he, LinearMap.det_smul, LinearMap.det_id, mul_one]

/-- For a right cointegral `φ` and a left integral `t`,
`φ(t) ^ n disc(b) = ε(t) ^ n det(φ(b i b j))`, with `n` the rank of `H`. -/
private theorem pow_mul_discr_eq {φ : Module.Dual R H} (hφ : IsRightCointegral φ) {t : H}
    (ht : t ∈ leftIntegral R H) (b : Module.Basis ι R H) :
    φ t ^ Module.finrank R H * Algebra.discr R b =
      counit (R := R) t ^ Module.finrank R H * (gramEnd b φ).det := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have h : φ t • Algebra.trace R H = counit (R := R) t • φ := by
    ext a
    simpa using hφ.apply_mul_trace ht a
  rw [← det_gramEnd_trace, ← LinearMap.det_smul, ← LinearMap.det_smul, ← gramEnd_smul,
    ← gramEnd_smul, h]

/-- The counits of the elements of the zeroth Fitting ideal of the augmentation ideal, multiplied
by `ψ(t)` for a left integral `t`, are multiples of `ε(t)`: every such element `t'` is a left
integral, and `ε(t') t = t' t = ε(t) t'`. -/
private theorem map_fittingIdeal_augmentationIdeal_mul_span_le [Module.Finite R H]
    (ψ : Module.Dual R H) {t : H} (ht : t ∈ leftIntegral R H) :
    (fittingIdeal H (AugmentationIdeal R H) 0).map (_root_.Bialgebra.counitAlgHom R H : H →+* R) *
        Ideal.span {ψ t} ≤ Ideal.span {counit (R := R) t} := by
  refine Ideal.mul_le.2 fun r hr y hy ↦ ?_
  obtain ⟨t', ht', rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    fun r ↦ ⟨algebraMap R H r, by simp⟩).1 hr
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  have h := congrArg ψ (((mem_leftIntegral_iff.1 ht) t').symm.trans ((mul_comm _ _).trans
    ((mem_leftIntegral_iff.1 (mem_leftIntegral_of_mem_fittingIdeal_augmentationIdeal ht')) t)))
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  refine Ideal.mem_span_singleton'.2 ⟨a * ψ t', ?_⟩
  simp only [RingHom.coe_coe, _root_.Bialgebra.counitAlgHom_apply]
  linear_combination -a * h

variable [Coalgebra.IsCocomm R H]

/-- **The discriminant of a finite flat group scheme.** For a commutative and cocommutative Hopf
algebra `H` with a finite basis `b` over `R`, the discriminant of `b` generates the
`(card ι)`-th power of the zeroth Fitting ideal of the cotangent space `ω = I ⧸ I²` at the
identity. Over the ring of integers of a valued field, the discriminant of a finite flat group
scheme of order `n` thus has valuation `n` times its degree. -/
theorem span_discr_eq_fittingIdeal_cotangentSpace_pow [Module.Finite R H]
    (b : Module.Basis ι R H) :
    Ideal.span {Algebra.discr R b} =
      fittingIdeal R (CotangentSpace R H) 0 ^ Fintype.card ι := by
  nontriviality R
  have := Module.Free.of_basis b
  rw [← Module.finrank_eq_card_basis b,
    (_root_.Bialgebra.counitAlgHom R H).fittingIdeal_cotangent_ker_eq_map_fittingIdeal_ker]
  set n := Module.finrank R H
  set F := (fittingIdeal H (AugmentationIdeal R H) 0).map
    (_root_.Bialgebra.counitAlgHom R H : H →+* R)
  -- The values `φ(t)`, for `t` and `φ` in the zeroth Fitting ideals of the augmentation ideals of
  -- `H` and of its dual, generate the unit ideal; `t` is an integral and `φ` a cointegral.
  set s : Set R := {r | ∃ φ ∈ fittingIdeal (ConvolutionDual R H)
      (AugmentationIdeal R (ConvolutionDual R H)) 0,
    ∃ t ∈ fittingIdeal H (AugmentationIdeal R H) 0, φ.ofConv t = r}
  have hs : Ideal.span s = ⊤ := span_apply_fittingIdeal_augmentationIdeal_eq_top R H
  have hcoint {φ : ConvolutionDual R H}
      (hφ : φ ∈ fittingIdeal _ (AugmentationIdeal R (ConvolutionDual R H)) 0) :
      IsRightCointegral φ.ofConv := by
    rw [← toConv_mem_rightIntegral_iff]
    exact ((isUnimodular_iff _ _).1 (isUnimodular_of_commSemiring _ _)).le
      (mem_leftIntegral_of_mem_fittingIdeal_augmentationIdeal hφ)
  refine le_antisymm ?_ fun x hx ↦ ?_
  · -- `φ(t) ^ n disc = ε(t) ^ n det(φ(b i b j))` lies in `F ^ n`.
    rw [Ideal.span_singleton_le_iff_mem]
    refine Submodule.mem_of_span_top_of_smul_mem _ _ (Ideal.span_pow_eq_top s hs n) _ ?_
    rintro ⟨_, _, ⟨φ, hφ, t, ht, rfl⟩, rfl⟩
    rw [smul_eq_mul, pow_mul_discr_eq (hcoint hφ)
      (mem_leftIntegral_of_mem_fittingIdeal_augmentationIdeal ht)]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ ht) n)
  · -- `x φ(t) ^ (2 n)` is a multiple of `ε(t) ^ n φ(t) ^ n`, hence of the discriminant.
    refine Submodule.mem_of_span_top_of_smul_mem _ _ (Ideal.span_pow_eq_top s hs (2 * n)) _ ?_
    rintro ⟨_, _, ⟨φ, hφ, t, ht, rfl⟩, rfl⟩
    have ht' := mem_leftIntegral_of_mem_fittingIdeal_augmentationIdeal ht
    have hF := map_fittingIdeal_augmentationIdeal_mul_span_le φ.ofConv ht'
    have h1 : x * φ.ofConv t ^ n ∈ Ideal.span {counit (R := R) t ^ n} := by
      rw [← Ideal.span_singleton_pow]
      refine Ideal.pow_right_mono hF n ?_
      rw [mul_pow, Ideal.span_singleton_pow]
      exact Ideal.mul_mem_mul hx (Ideal.mem_span_singleton_self _)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
    obtain ⟨d, hd⟩ := exists_mul_det_gramEnd_eq_pow (hcoint hφ) ht' b
    have hdisc := pow_mul_discr_eq (hcoint hφ) ht' b
    rw [smul_eq_mul, Ideal.mem_span_singleton']
    refine ⟨c * d * φ.ofConv t ^ n, ?_⟩
    linear_combination (φ.ofConv t ^ n) * hc + c * d * hdisc + c * counit (R := R) t ^ n * hd

end TauCeti.Bialgebra

namespace AddValuation

open Module TauCeti.Bialgebra

variable {R : Type*} [CommRing R] [IsBezout R] {Γ : Type*} [LinearOrderedAddCommMonoidWithTop Γ]
  (v : AddValuation R Γ) {H : Type*} [CommRing H] [_root_.HopfAlgebra R H]
  [Coalgebra.IsCocomm R H]

/-- **The valuation of the discriminant.** Over a Bézout ring, such as a valuation ring, for `v`
nonnegative on `R`, the discriminant of a basis `b` of a commutative and cocommutative Hopf algebra
`H` has valuation `(card ι) • deg ω`, for Fargues's degree `deg ω = v(Fitt₀ ω)` of the cotangent
space `ω = I ⧸ I²` at the identity. -/
theorem apply_discr_eq_card_nsmul_fittingDegree_cotangentSpace (hv : ∀ x, 0 ≤ v x)
    [Module.Finite R H] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R H) :
    v (Algebra.discr R b) = Fintype.card ι • v.fittingDegree (CotangentSpace R H) := by
  have := Module.Free.of_basis b
  have : Module.FinitePresentation R H := Module.finitePresentation_of_projective R H
  obtain ⟨x, hx, hdeg⟩ :=
    v.exists_fittingIdeal_eq_span_and_fittingDegree_eq (M := CotangentSpace R H)
  have h := span_discr_eq_fittingIdeal_cotangentSpace_pow b
  rw [hx, Ideal.span_singleton_pow] at h
  rw [hdeg, ← v.map_pow]
  exact le_antisymm (map_le_map_of_dvd hv (Ideal.span_singleton_le_span_singleton.1 h.ge))
    (map_le_map_of_dvd hv (Ideal.span_singleton_le_span_singleton.1 h.le))

/-- **Fargues's degree along a generic isomorphism.** Over a Bézout ring, such as a valuation ring,
for `v` nonnegative on `R`, let `f : H' → H` be an injective algebra map between commutative and
cocommutative Hopf algebras, finite and free of the same rank `n`, for instance the comorphism of a
homomorphism `G → G'` of finite flat group schemes which is an isomorphism over the fraction field.
Then the degrees of the cotangent spaces `ω'` and `ω` satisfy
`n • deg ω' = n • deg ω + 2 • χ`, where `χ = deg (H ⧸ f(H'))` is the valuation of the zeroth
Fitting ideal of the cokernel of `f`, the index of the lattice `f(H')` in `H`. -/
theorem finrank_nsmul_fittingDegree_cotangentSpace_eq_add (hv : ∀ x, 0 ≤ v x)
    [Module.Free R H] [Module.Finite R H] {H' : Type*} [CommRing H'] [_root_.HopfAlgebra R H']
    [Coalgebra.IsCocomm R H'] [Module.Free R H'] [Module.Finite R H'] (f : H' →ₐ[R] H)
    (hf : Function.Injective f) (hrank : finrank R H' = finrank R H) :
    finrank R H • v.fittingDegree (CotangentSpace R H') =
      finrank R H • v.fittingDegree (CotangentSpace R H) +
        2 • v.fittingDegree (H ⧸ LinearMap.range f.toLinearMap) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · -- Over the zero ring every module is zero, of degree zero.
    have := Module.subsingleton R (CotangentSpace R H)
    have := Module.subsingleton R (CotangentSpace R H')
    have := Module.subsingleton R (H ⧸ LinearMap.range f.toLinearMap)
    simp only [v.fittingDegree_eq_zero_of_subsingleton hv, smul_zero, add_zero]
  let b := Module.finBasis R H
  let b' := Module.finBasisOfFinrankEq R H' hrank
  -- The cokernel of `f` is that of the endomorphism `f ∘ (b ↦ b')` of `H`, whose matrix in the
  -- basis `b` is the matrix `P` of `f ∘ b'`.
  let φ : H →ₗ[R] H := f.toLinearMap ∘ₗ (b.equiv b' (Equiv.refl _)).toLinearMap
  have hrange : LinearMap.range φ = LinearMap.range f.toLinearMap :=
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
  have hdet : φ.det = (b.toMatrix (f ∘ b')).det := by
    rw [← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    simp [φ, LinearMap.toMatrix_apply, Basis.toMatrix_apply]
  have hχ :
      v.fittingDegree (H ⧸ LinearMap.range f.toLinearMap) = v (b.toMatrix (f ∘ b')).det := by
    rw [← hrange, ← hdet]
    exact v.fittingDegree_eq_of_fittingIdeal_eq_span hv φ.fittingIdeal_coker_zero_eq_span_det
  -- The discriminants of `b'` and `b` differ by `det P ^ 2`.
  have hdisc := Algebra.regularDiscr_eq_det_toMatrix_comp_sq_mul f hf b' b
  rw [Algebra.regularDiscr_eq_discr, Algebra.regularDiscr_eq_discr] at hdisc
  have h := v.apply_discr_eq_card_nsmul_fittingDegree_cotangentSpace hv b
  have h' := v.apply_discr_eq_card_nsmul_fittingDegree_cotangentSpace hv b'
  rw [Fintype.card_fin] at h h'
  rw [← h', hdisc, v.map_mul, v.map_pow, h, hχ, add_comm]

end AddValuation
