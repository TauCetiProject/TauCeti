/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.Algebra.Group.MixedDifference
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Twist
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Combinatorics.Enumerative.Inversion
import TauCeti.Topology.KrullDimension.Basic

/-!
# Numerical intersection numbers in every dimension

Let `X` be a proper scheme over a field `k`, `M` a coherent `𝒪_X`-module and `(aᵢ)_{i ∈ ι}` a finite
family of classes of line bundles on `X`. If the support of `M` has dimension at most `|ι|`, the
Euler characteristic `χ(X, M ⊗ ∏ᵢ aᵢ^{nᵢ})` is a polynomial in the `nᵢ` of total degree at most
`|ι|` by Snapper's theorem. The *numerical intersection number* `(∏ᵢ aᵢ · M)` is its coefficient of
`∏ᵢ nᵢ`.

This coefficient is the mixed difference `∑_{s ⊆ ι} (-1)^{|ι| - |s|} χ(X, M ⊗ ∏_{i ∈ s} aᵢ)`, which
is the definition here: it makes sense for every `M` and is visibly an integer. Without the bound on
the dimension it need not be the coefficient of `∏ᵢ nᵢ`, and it has no geometric meaning. The
declarations are named `eulerIntersectionNumber` after these Euler characteristics, like
`LineBundleClass.eulerDegree`; `LineBundleClass.numericalIntersectionNumber` is the pairing of a
numerical equivalence class with a curve.

For a closed subscheme `i : Z ⟶ X` of dimension at most `|ι|`, the intersection number of the `aᵢ`
along `Z` is the numerical intersection number of the restrictions `i^* aᵢ` on `Z`
(`TauCeti.AlgebraicGeometry.LineBundleClass.eulerIntersectionNumber`, applied to
`fun j ↦ LineBundleClass.pullback i (a j)`). It is also `(∏ᵢ aᵢ · i_* 𝒪_Z)` on `X`, by
`AlgebraicGeometry.Scheme.Hom.eulerIntersectionNumber_pushforward`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.eulerIntersectionNumber`: the number `(∏ᵢ aᵢ · M)`.
* `AlgebraicGeometry.Scheme.Modules.coe_eulerIntersectionNumber_eq_coeff`: it is the coefficient of
  `∏ᵢ nᵢ` in the polynomial `χ(X, M ⊗ ∏ᵢ aᵢ^{nᵢ})`.
* `AlgebraicGeometry.Scheme.Modules.eulerIntersectionNumber_comp_equiv`: symmetry.
* `AlgebraicGeometry.Scheme.Modules.eulerIntersectionNumber_option`: adding the class of `L` to the
  family is the difference of the numbers with `M ⊗ L` and with `M`.
* `AlgebraicGeometry.Scheme.Modules.eulerIntersectionNumber_eq_zero_of_lt`: it vanishes if the
  support of `M` has dimension less than `|ι|`.
* `AlgebraicGeometry.Scheme.Modules.eulerIntersectionForm`: for `M` with support of dimension at
  most `|ι|`, the number as a `ℤ`-multilinear form on the Picard group.
* `AlgebraicGeometry.Scheme.Modules.coe_eulerIntersectionNumber_const_eq_factorial_mul_coeff`: the
  number `(a^{|ι|} · M)` is `|ι|!` times the coefficient of `n^{|ι|}` in `χ(X, M ⊗ aⁿ)`.
* `AlgebraicGeometry.Scheme.Modules.eulerIntersectionNumber_eq_add`: additivity in `M`.
* `AlgebraicGeometry.Scheme.Modules.eulerIntersectionNumber_eq_of_bijective_stalkₗ`: invariance
  under a morphism of coherent modules that is bijective on stalks off a set of dimension less than
  `|ι|`.
* `AlgebraicGeometry.Scheme.Hom.eulerIntersectionNumber_pushforward_of_isAffineHom`: for an affine
  morphism `f`, `(∏ᵢ aᵢ · f_* M) = (∏ᵢ f^* aᵢ · M)`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.eulerIntersectionNumber`: the number `(∏ᵢ aᵢ)` on `X`
  itself, the case `M = 𝒪_X`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.eulerIntersectionNumber_pullback_of_isIso`: invariance
  under isomorphisms over `k`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.exists_mvPolynomial_coeff_eq_eulerIntersectionNumber`:
  on a proper `X` of dimension at most `|ι|` it is the coefficient of `∏ᵢ nᵢ` in the polynomial
  `χ(X, ∏ᵢ aᵢ^{nᵢ})`.

## References

* [The Stacks Project, Section 33.45, Tag 0BEL](https://stacks.math.columbia.edu/tag/0BEL):
  Definition 33.45.3 (0BEP) and Lemma 33.45.5 (0BER).
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (k : Type u) [Field k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] (M : X.Modules)

/-- The **numerical intersection number** `(∏ᵢ aᵢ · M)` of a finite family of line-bundle classes
with a module `M`: the mixed difference `∑_{s ⊆ ι} (-1)^{|ι| - |s|} χ(X, M ⊗ ∏_{i ∈ s} aᵢ)`. For `X`
proper over `k` and `M` coherent with support of dimension at most `|ι|`, it is the coefficient of
`∏ᵢ nᵢ` in the polynomial `χ(X, M ⊗ ∏ᵢ aᵢ^{nᵢ})`; see
`AlgebraicGeometry.Scheme.Modules.coe_eulerIntersectionNumber_eq_coeff`. -/
@[stacks 0BEP "as a mixed difference"]
def eulerIntersectionNumber (a : ι → LineBundleClass X) : ℤ :=
  mixedDifference (twistedEulerChar k M) a

/-- The numerical intersection number is the alternating sum
`∑_{s ⊆ ι} (-1)^{|ι| - |s|} χ(X, M ⊗ ∏_{i ∈ s} aᵢ)`. -/
theorem eulerIntersectionNumber_eq_sum (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k M a = ∑ s : Finset ι,
      (-1) ^ (Fintype.card ι - s.card) * twistedEulerChar k M (∏ i ∈ s, a i) := by
  simp only [eulerIntersectionNumber, mixedDifference_eq_sum, smul_eq_mul]

/-- The numerical intersection number is the mixed difference of `c ↦ χ(X, M ⊗ c)`. -/
theorem eulerIntersectionNumber_def (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k M a = mixedDifference (twistedEulerChar k M) a :=
  (rfl)

variable {k M} in
/-- Isomorphic modules have the same numerical intersection numbers. -/
theorem eulerIntersectionNumber_congr {N : X.Modules} (e : M ≅ N) (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k M a = eulerIntersectionNumber k N a := by
  simp only [eulerIntersectionNumber_eq_sum, twistedEulerChar_congr e]

/-- **Symmetry.** Reindexing the family does not change the numerical intersection number. -/
@[simp]
theorem eulerIntersectionNumber_comp_equiv (a : ι → LineBundleClass X) (e : κ ≃ ι) :
    eulerIntersectionNumber k M (a ∘ e) = eulerIntersectionNumber k M a :=
  mixedDifference_comp_equiv _ a e

/-- The empty intersection number is the Euler characteristic. -/
@[simp]
theorem eulerIntersectionNumber_of_isEmpty [IsEmpty ι] (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k M a = lengthEulerChar k M := by
  rw [eulerIntersectionNumber_def, mixedDifference_of_isEmpty, twistedEulerChar_one]

/-- A trivial factor makes the numerical intersection number zero. -/
theorem eulerIntersectionNumber_eq_zero_of_eq_one {a : ι → LineBundleClass X} {i : ι}
    (hi : a i = 1) : eulerIntersectionNumber k M a = 0 :=
  mixedDifference_eq_zero_of_eq_one _ hi

/-- Adding the class of a line bundle `L` to the family takes the difference of the numerical
intersection numbers with `M ⊗ L` and with `M`. -/
theorem eulerIntersectionNumber_option (L : InvertibleSheaf X) (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k M (fun o : Option ι ↦ o.elim (.mk L) a) =
      eulerIntersectionNumber k (M ⊗ L.obj) a - eulerIntersectionNumber k M a := by
  rw [eulerIntersectionNumber_def, eulerIntersectionNumber_def,
    eulerIntersectionNumber_def, mixedDifference_option, mixedDifference_sub]
  simp only [← twistedEulerChar_tensor]

/-- **Free sheaves.** For a finite type `I`, the numerical intersection numbers with the free sheaf
`𝒪_X^I` are `|I|` times those with `𝒪_X`. -/
theorem eulerIntersectionNumber_free (I : Type u) [Fintype I] (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k (FiniteLocallyFreeSheaf.free X I).obj a =
      Fintype.card I * eulerIntersectionNumber k (InvertibleSheaf.trivial X).obj a := by
  simp only [eulerIntersectionNumber_eq_sum, twistedEulerChar_free, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable {M}

/-- **The numerical intersection number is the coefficient of `∏ᵢ nᵢ`.** If a polynomial `p` of
total degree at most `|ι|` satisfies `p(n) = χ(X, M ⊗ ∏ᵢ aᵢ^{nᵢ})` for all `n ∈ ℤ^ι`, then
`(∏ᵢ aᵢ · M)` is its coefficient of `∏ᵢ nᵢ`. For `X` proper and `M` coherent with support of
dimension at most `|ι|`, such a `p` exists by
`AlgebraicGeometry.Scheme.Modules.exists_mvPolynomial_eval_eq_twistedEulerChar`. -/
@[stacks 0BEP]
theorem coe_eulerIntersectionNumber_eq_coeff {a : ι → LineBundleClass X} {p : MvPolynomial ι ℚ}
    (hp : p.totalDegree ≤ Fintype.card ι)
    (hpa : ∀ v : ι → ℤ, p.eval (fun i ↦ (v i : ℚ)) = twistedEulerChar k M (∏ i, a i ^ v i)) :
    (eulerIntersectionNumber k M a : ℚ) = p.coeff (Finsupp.equivFunOnFinite.symm 1) := by
  classical
  rw [← sum_neg_one_pow_mul_latticeEval_indicator p hp, eulerIntersectionNumber_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [latticeEval_apply, hpa]
  congr 3
  rw [← Finset.prod_subset s.subset_univ fun i _ hi ↦ by simp [hi]]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]

/-- **The self-intersection number of one class is `|ι|!` times the coefficient of `X^{|ι|}`.** If a
polynomial `q` of degree at most `|ι|` satisfies `q(n) = χ(X, M ⊗ aⁿ)` for all `n ≤ |ι|`, then
`(a^{|ι|} · M)` is `|ι|!` times the coefficient of `X^{|ι|}` in `q`. For `X` proper and `M` coherent
with support of dimension at most `|ι|`, such a `q` exists by
`AlgebraicGeometry.Scheme.Modules.exists_polynomial_eval_eq_twistedEulerChar`. -/
theorem coe_eulerIntersectionNumber_const_eq_factorial_mul_coeff {a : LineBundleClass X}
    {q : Polynomial ℚ} (hq : q.natDegree ≤ Fintype.card ι)
    (hqa : ∀ n ≤ Fintype.card ι, q.eval (n : ℚ) = twistedEulerChar k M (a ^ n)) :
    (eulerIntersectionNumber k M (fun _ : ι ↦ a) : ℚ) =
      (Fintype.card ι).factorial * q.coeff (Fintype.card ι) := by
  classical
  -- The mixed difference of the constant family is the `|ι|`-th forward difference of `q` at `0`,
  -- which is `|ι|! q_{|ι|}`.
  rw [← Polynomial.fwdDiff_iter_eval_of_natDegree_le hq 0, fwdDiff_iter_eq_sum_shift,
    eulerIntersectionNumber_eq_sum]
  have h := Finset.sum_powerset_neg_one_pow_card_sdiff_smul (Finset.univ : Finset ι)
    fun j ↦ q.eval (j : ℚ)
  simp only [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.powerset_univ] at h
  simp only [zero_add, nsmul_one, ← h, Int.cast_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_const, hqa _ s.card_le_univ, zsmul_eq_mul, Int.cast_mul]

section Proper

variable [IsProper (X ↘ Spec (.of k))]

/-- **Additivity in the module.** The numerical intersection number is additive on short exact
sequences of coherent modules. -/
theorem eulerIntersectionNumber_eq_add {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsFinitePresentation] [S.X₂.IsFinitePresentation] (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k S.X₂ a =
      eulerIntersectionNumber k S.X₁ a + eulerIntersectionNumber k S.X₃ a := by
  simp only [eulerIntersectionNumber_eq_sum, twistedEulerChar_eq_add k hS, mul_add,
    Finset.sum_add_distrib]

variable [M.IsFinitePresentation]

/-- The numerical intersection number of more classes than the dimension of the support of `M` is
zero. -/
theorem eulerIntersectionNumber_eq_zero_of_lt
    (hM : topologicalKrullDim {x : X | Nontrivial (M.presheaf.stalk x)} < Fintype.card ι)
    (a : ι → LineBundleClass X) : eulerIntersectionNumber k M a = 0 := by
  rcases h : Fintype.card ι with _ | n
  · -- The support is empty, so `M` is zero.
    have hM0 : Limits.IsZero M := (isZero_iff_forall_subsingleton_stalk M).mpr fun x ↦ by
      by_contra hx
      rw [h] at hM
      exact absurd ((topologicalKrullDim_nonneg_iff.mpr
        ⟨⟨x, not_subsingleton_iff_nontrivial.mp hx⟩⟩).trans_lt hM) (lt_irrefl _)
    simp [eulerIntersectionNumber_eq_sum, twistedEulerChar_of_isZero k hM0]
  · rw [h] at hM
    obtain ⟨p, hp, hpa⟩ := exists_mvPolynomial_eval_eq_twistedEulerChar k M a (n := n)
      (ENat.WithBot.lt_add_one_iff.mp (by exact_mod_cast hM))
    have hcoeff := coe_eulerIntersectionNumber_eq_coeff k (hp.trans (by omega)) hpa
    rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt] at hcoeff
    · exact_mod_cast hcoeff
    · refine hp.trans_lt ?_
      have : (Finsupp.equivFunOnFinite.symm (1 : ι → ℕ)).support = Finset.univ := by
        ext
        simp
      simp [this, h]

/-- **Invariance under morphisms that are isomorphisms off a small set.** If a morphism
`φ : M ⟶ N` of coherent modules is bijective on stalks outside a set `Z` of dimension less than
`|ι|`, then `M` and `N` have the same numerical intersection numbers: the kernel and the cokernel
of `φ` are supported in `Z`. -/
theorem eulerIntersectionNumber_eq_of_bijective_stalkₗ {N : X.Modules} [N.IsFinitePresentation]
    (φ : M ⟶ N) {Z : Set X} (hZ : topologicalKrullDim Z < Fintype.card ι)
    (hφ : ∀ x ∉ Z, Function.Bijective (φ.stalkₗ x)) (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k M a = eulerIntersectionNumber k N a := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  -- A module whose stalks vanish outside `Z` has support of dimension less than `|ι|`.
  have hdim {P : X.Modules} (hP : ∀ x ∉ Z, Subsingleton (P.presheaf.stalk x)) :
      topologicalKrullDim {x : X | Nontrivial (P.presheaf.stalk x)} < Fintype.card ι := by
    have hsub : {x : X | Nontrivial (P.presheaf.stalk x)} ⊆ Z := fun x hx ↦ by
      by_contra hxZ
      exact not_subsingleton_iff_nontrivial.mpr hx (hP x hxZ)
    exact ((Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le).trans_lt hZ
  have hK := eulerIntersectionNumber_eq_zero_of_lt k
    (hdim fun x hx ↦ φ.subsingleton_stalk_kernel_of_injective_stalkₗ (hφ x hx).1) a
  have hC := eulerIntersectionNumber_eq_zero_of_lt k
    (hdim fun x hx ↦ φ.subsingleton_stalk_cokernel_of_surjective_stalkₗ (hφ x hx).2) a
  have h : twistedEulerChar k M = fun c ↦ (twistedEulerChar k N c +
      twistedEulerChar k (Limits.kernel φ) c) - twistedEulerChar k (Limits.cokernel φ) c := by
    ext c
    linarith [twistedEulerChar_add_cokernel k φ c]
  rw [eulerIntersectionNumber_def, h, mixedDifference_sub, mixedDifference_add,
    ← eulerIntersectionNumber_def, ← eulerIntersectionNumber_def, ← eulerIntersectionNumber_def,
    hK, hC, add_zero, sub_zero]

variable (hM : topologicalKrullDim {x : X | Nontrivial (M.presheaf.stalk x)} ≤ Fintype.card ι)

include hM

/-- **Additivity in each line bundle.** If the support of `M` has dimension at most `|ι|`, the
numerical intersection number is additive in each class. -/
@[stacks 0BER]
theorem eulerIntersectionNumber_update_mul [DecidableEq ι] (a : ι → LineBundleClass X) (i : ι)
    (b c : LineBundleClass X) :
    eulerIntersectionNumber k M (Function.update a i (b * c)) =
      eulerIntersectionNumber k M (Function.update a i b) +
        eulerIntersectionNumber k M (Function.update a i c) := by
  have h := eulerIntersectionNumber_eq_zero_of_lt k (ι := Option ι) (M := M)
    (hM.trans_lt (by rw [Fintype.card_option]; exact_mod_cast Nat.lt_succ_self _))
    fun o ↦ o.elim c (Function.update a i b)
  simp only [eulerIntersectionNumber_def] at h ⊢
  rw [mixedDifference_update_mul, h, add_zero]

/-- For a coherent module `M` whose support has dimension at most `|ι|` on a proper scheme over
`k`, the numerical intersection number `(∏ᵢ aᵢ · M)` as a multilinear form on the additively written
Picard group. -/
def eulerIntersectionForm :
    (ι → Additive (LineBundleClass X)) →ₘₗ[ℤ] ℤ :=
  have hadd [DecidableEq ι] (m : ι → Additive (LineBundleClass X)) (i : ι)
      (x y : Additive (LineBundleClass X)) :
      eulerIntersectionNumber k M (fun j ↦ (Function.update m i (x + y) j).toMul) =
        eulerIntersectionNumber k M (fun j ↦ (Function.update m i x j).toMul) +
          eulerIntersectionNumber k M fun j ↦ (Function.update m i y j).toMul := by
    simp only [Function.apply_update fun (_ : ι) (z : Additive (LineBundleClass X)) ↦ z.toMul,
      toMul_add, eulerIntersectionNumber_update_mul k hM]
  { toFun a := eulerIntersectionNumber k M fun i ↦ (a i).toMul
    map_update_add' := hadd
    map_update_smul' m i c x :=
      (AddMonoidHom.mk' (fun x ↦ eulerIntersectionNumber k M
        fun j ↦ (Function.update m i x j).toMul) (hadd m i)).map_zsmul c x }

@[simp]
theorem eulerIntersectionForm_apply (a : ι → Additive (LineBundleClass X)) :
    eulerIntersectionForm k hM a = eulerIntersectionNumber k M fun i ↦ (a i).toMul :=
  (rfl)

/-- Replacing a class by its `n`-th power multiplies the numerical intersection number by `n`. -/
theorem eulerIntersectionNumber_update_zpow [DecidableEq ι] (a : ι → LineBundleClass X) (i : ι)
    (b : LineBundleClass X) (n : ℤ) :
    eulerIntersectionNumber k M (Function.update a i (b ^ n)) =
      n * eulerIntersectionNumber k M (Function.update a i b) := by
  have h := (eulerIntersectionForm k hM).map_update_smul (fun j ↦ .ofMul (a j)) i n (.ofMul b)
  simpa only [eulerIntersectionForm_apply,
    Function.apply_update fun (_ : ι) (z : Additive (LineBundleClass X)) ↦ z.toMul, toMul_zsmul,
    toMul_ofMul, smul_eq_mul, RingHom.id_apply] using h

/-- Replacing a class by its inverse changes the sign of the numerical intersection number. -/
theorem eulerIntersectionNumber_update_inv [DecidableEq ι] (a : ι → LineBundleClass X) (i : ι)
    (b : LineBundleClass X) :
    eulerIntersectionNumber k M (Function.update a i b⁻¹) =
      -eulerIntersectionNumber k M (Function.update a i b) := by
  simpa using eulerIntersectionNumber_update_zpow k hM a i b (-1)

/-- Raising each class `aᵢ` to the power `nᵢ` multiplies the numerical intersection number by
`∏ᵢ nᵢ`. -/
theorem eulerIntersectionNumber_zpow (a : ι → LineBundleClass X) (n : ι → ℤ) :
    eulerIntersectionNumber k M (fun i ↦ a i ^ n i) =
      (∏ i, n i) * eulerIntersectionNumber k M a := by
  simpa only [eulerIntersectionForm_apply, toMul_zsmul, toMul_ofMul, smul_eq_mul,
    RingHom.id_apply] using (eulerIntersectionForm k hM).map_smul_univ n fun i ↦ .ofMul (a i)

end Proper

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {ι : Type*} [Fintype ι] (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] (i : X ⟶ Y) [IsClosedImmersion i]
  [i.IsOver (Spec (.of k))]

/-- For a closed immersion `i : X ⟶ Y`, intersecting classes on `Y` with `i_* M` is intersecting
their restrictions to `X` with `M`. -/
@[simp]
theorem eulerIntersectionNumber_pushforward (M : X.Modules) (a : ι → LineBundleClass Y) :
    Modules.eulerIntersectionNumber k ((Modules.pushforward i).obj M) a =
      Modules.eulerIntersectionNumber k M fun j ↦ LineBundleClass.pullback i (a j) := by
  simp only [Modules.eulerIntersectionNumber_eq_sum, twistedEulerChar_pushforward,
    ← LineBundleClass.pullbackHom_apply, map_prod]

/-- For an affine morphism `f : X ⟶ Y` over `k` and a quasi-coherent module `M` on `X`,
intersecting classes on `Y` with `f_* M` is intersecting their pullbacks along `f` with `M`. -/
@[simp]
theorem eulerIntersectionNumber_pushforward_of_isAffineHom (f : X ⟶ Y) [IsAffineHom f]
    [f.IsOver (Spec (.of k))] (M : X.Modules) [M.IsQuasicoherent] (a : ι → LineBundleClass Y) :
    Modules.eulerIntersectionNumber k ((Modules.pushforward f).obj M) a =
      Modules.eulerIntersectionNumber k M fun j ↦ LineBundleClass.pullback f (a j) := by
  simp only [Modules.eulerIntersectionNumber_eq_sum, twistedEulerChar_pushforward_of_isAffineHom,
    ← LineBundleClass.pullbackHom_apply, map_prod]

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]

/-- The **numerical intersection number** `(∏ᵢ aᵢ)_X` of a finite family of line-bundle classes on a
scheme `X` over a field `k`: the mixed difference `∑_{s ⊆ ι} (-1)^{|ι| - |s|} χ(X, ∏_{i ∈ s} aᵢ)`.
For `X` proper over `k` of dimension at most `|ι|` it is the coefficient of `∏ᵢ nᵢ` in the
polynomial `χ(X, ∏ᵢ aᵢ^{nᵢ})`; see
`TauCeti.AlgebraicGeometry.LineBundleClass.exists_mvPolynomial_coeff_eq_eulerIntersectionNumber`.
The intersection number of classes on `X` along a closed subscheme `i : Z ⟶ X` is the numerical
intersection number on `Z` of their pullbacks along `i`. -/
@[stacks 0BEP "as a mixed difference"]
def eulerIntersectionNumber (a : ι → LineBundleClass X) : ℤ :=
  (InvertibleSheaf.trivial X).obj.eulerIntersectionNumber k a

theorem eulerIntersectionNumber_def (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k a = (InvertibleSheaf.trivial X).obj.eulerIntersectionNumber k a :=
  (rfl)

/-- The numerical intersection number is the alternating sum
`∑_{s ⊆ ι} (-1)^{|ι| - |s|} χ(X, ∏_{i ∈ s} aᵢ)`. -/
theorem eulerIntersectionNumber_eq_sum (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k a = ∑ s : Finset ι, (-1) ^ (Fintype.card ι - s.card) *
      Scheme.Modules.twistedEulerChar k (InvertibleSheaf.trivial X).obj (∏ i ∈ s, a i) :=
  Scheme.Modules.eulerIntersectionNumber_eq_sum k _ a

/-- **Symmetry.** Reindexing the family does not change the numerical intersection number. -/
@[simp]
theorem eulerIntersectionNumber_comp_equiv (a : ι → LineBundleClass X) (e : κ ≃ ι) :
    eulerIntersectionNumber k (a ∘ e) = eulerIntersectionNumber k a :=
  Scheme.Modules.eulerIntersectionNumber_comp_equiv k _ a e

/-- The empty intersection number is the Euler characteristic of the structure sheaf. -/
@[simp]
theorem eulerIntersectionNumber_of_isEmpty [IsEmpty ι] (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k a =
      Scheme.Modules.lengthEulerChar k (InvertibleSheaf.trivial X).obj :=
  Scheme.Modules.eulerIntersectionNumber_of_isEmpty k _ a

/-- A trivial factor makes the numerical intersection number zero. -/
theorem eulerIntersectionNumber_eq_zero_of_eq_one {a : ι → LineBundleClass X} {i : ι}
    (hi : a i = 1) : eulerIntersectionNumber k a = 0 :=
  Scheme.Modules.eulerIntersectionNumber_eq_zero_of_eq_one k _ hi

/-- Adding the class of a line bundle `L` to the family takes the difference of the numerical
intersection numbers with `L` and with `𝒪_X`. -/
theorem eulerIntersectionNumber_option (L : InvertibleSheaf X) (a : ι → LineBundleClass X) :
    eulerIntersectionNumber k (fun o : Option ι ↦ o.elim (.mk L) a) =
      L.obj.eulerIntersectionNumber k a - eulerIntersectionNumber k a := by
  rw [eulerIntersectionNumber_def, eulerIntersectionNumber_def,
    Scheme.Modules.eulerIntersectionNumber_option, Scheme.Modules.eulerIntersectionNumber_congr
      (whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) L.obj ≪≫ λ_ L.obj)]

/-- **The self-intersection number of one class is `|ι|!` times the coefficient of `X^{|ι|}`.** If a
polynomial `q` of degree at most `|ι|` satisfies `q(n) = χ(X, aⁿ)` for all `n ≤ |ι|`, then
`(a^{|ι|})` is `|ι|!` times the coefficient of `X^{|ι|}` in `q`. -/
theorem coe_eulerIntersectionNumber_const_eq_factorial_mul_coeff {a : LineBundleClass X}
    {q : Polynomial ℚ} (hq : q.natDegree ≤ Fintype.card ι)
    (hqa : ∀ n ≤ Fintype.card ι, q.eval (n : ℚ) =
      Scheme.Modules.twistedEulerChar k (InvertibleSheaf.trivial X).obj (a ^ n)) :
    (eulerIntersectionNumber k (fun _ : ι ↦ a) : ℚ) =
      (Fintype.card ι).factorial * q.coeff (Fintype.card ι) :=
  Scheme.Modules.coe_eulerIntersectionNumber_const_eq_factorial_mul_coeff k hq hqa

/-- An isomorphism over `k` preserves numerical intersection numbers. -/
@[simp]
theorem eulerIntersectionNumber_pullback_of_isIso (f : X ⟶ Y) [IsIso f] [f.IsOver (Spec (.of k))]
    (a : ι → LineBundleClass Y) :
    eulerIntersectionNumber k (fun j ↦ pullback f (a j)) = eulerIntersectionNumber k a := by
  rw [eulerIntersectionNumber_def, eulerIntersectionNumber_def,
    ← f.eulerIntersectionNumber_pushforward k]
  have := f.isIso_unitToPushforwardObjUnit_of_isIso_app inferInstance
  exact Scheme.Modules.eulerIntersectionNumber_congr
    ((Scheme.Modules.pushforward f).mapIso (InvertibleSheaf.trivialObjIsoUnit X) ≪≫
      (asIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)).symm ≪≫
        (InvertibleSheaf.trivialObjIsoUnit Y).symm) a

section Proper

variable [IsProper (X ↘ Spec (.of k))]

/-- **The numerical intersection number is the coefficient of `∏ᵢ nᵢ`.** On a proper scheme `X` of
dimension at most `|ι|`, there is a polynomial of total degree at most `|ι|` whose value at every
`n ∈ ℤ^ι` is `χ(X, ∏ᵢ aᵢ^{nᵢ})`, and `(∏ᵢ aᵢ)_X` is its coefficient of `∏ᵢ nᵢ`. -/
@[stacks 0BEP]
theorem exists_mvPolynomial_coeff_eq_eulerIntersectionNumber
    (hX : topologicalKrullDim X ≤ Fintype.card ι) (a : ι → LineBundleClass X) :
    ∃ p : MvPolynomial ι ℚ, p.totalDegree ≤ Fintype.card ι ∧
      (∀ v : ι → ℤ, p.eval (fun i ↦ (v i : ℚ)) =
        Scheme.Modules.twistedEulerChar k (InvertibleSheaf.trivial X).obj (∏ i, a i ^ v i)) ∧
      p.coeff (Finsupp.equivFunOnFinite.symm 1) = eulerIntersectionNumber k a := by
  obtain ⟨p, hp, hpa⟩ := Scheme.Modules.exists_mvPolynomial_eval_eq_twistedEulerChar k
    (InvertibleSheaf.trivial X).obj a ((topologicalKrullDim_subspace_le X _).trans hX)
  exact ⟨p, hp, hpa, (Scheme.Modules.coe_eulerIntersectionNumber_eq_coeff k hp hpa).symm⟩

/-- The numerical intersection number of more classes than the dimension of `X` is zero. -/
theorem eulerIntersectionNumber_eq_zero_of_lt (hX : topologicalKrullDim X < Fintype.card ι)
    (a : ι → LineBundleClass X) : eulerIntersectionNumber k a = 0 :=
  Scheme.Modules.eulerIntersectionNumber_eq_zero_of_lt k
    ((topologicalKrullDim_subspace_le X _).trans_lt hX) a

/-- On a proper scheme of dimension at most `|ι|`, the numerical intersection number as a
multilinear form on the additively written Picard group. -/
def eulerIntersectionForm (hX : topologicalKrullDim X ≤ Fintype.card ι) :
    (ι → Additive (LineBundleClass X)) →ₘₗ[ℤ] ℤ :=
  Scheme.Modules.eulerIntersectionForm k (M := (InvertibleSheaf.trivial X).obj)
    ((topologicalKrullDim_subspace_le X _).trans hX)

@[simp]
theorem eulerIntersectionForm_apply (hX : topologicalKrullDim X ≤ Fintype.card ι)
    (a : ι → Additive (LineBundleClass X)) :
    eulerIntersectionForm k hX a = eulerIntersectionNumber k fun i ↦ (a i).toMul :=
  (rfl)

/-- **Additivity in each line bundle**, on a proper scheme of dimension at most `|ι|`. -/
@[stacks 0BER]
theorem eulerIntersectionNumber_update_mul [DecidableEq ι]
    (hX : topologicalKrullDim X ≤ Fintype.card ι) (a : ι → LineBundleClass X) (i : ι)
    (b c : LineBundleClass X) :
    eulerIntersectionNumber k (Function.update a i (b * c)) =
      eulerIntersectionNumber k (Function.update a i b) +
        eulerIntersectionNumber k (Function.update a i c) :=
  Scheme.Modules.eulerIntersectionNumber_update_mul k
    ((topologicalKrullDim_subspace_le X _).trans hX) a i b c

/-- Replacing a class by its `n`-th power multiplies the numerical intersection number by `n`. -/
theorem eulerIntersectionNumber_update_zpow [DecidableEq ι]
    (hX : topologicalKrullDim X ≤ Fintype.card ι) (a : ι → LineBundleClass X) (i : ι)
    (b : LineBundleClass X) (n : ℤ) :
    eulerIntersectionNumber k (Function.update a i (b ^ n)) =
      n * eulerIntersectionNumber k (Function.update a i b) :=
  Scheme.Modules.eulerIntersectionNumber_update_zpow k
    ((topologicalKrullDim_subspace_le X _).trans hX) a i b n

/-- Replacing a class by its inverse changes the sign of the numerical intersection number. -/
theorem eulerIntersectionNumber_update_inv [DecidableEq ι]
    (hX : topologicalKrullDim X ≤ Fintype.card ι) (a : ι → LineBundleClass X) (i : ι)
    (b : LineBundleClass X) :
    eulerIntersectionNumber k (Function.update a i b⁻¹) =
      -eulerIntersectionNumber k (Function.update a i b) :=
  Scheme.Modules.eulerIntersectionNumber_update_inv k
    ((topologicalKrullDim_subspace_le X _).trans hX) a i b

/-- Raising each class `aᵢ` to the power `nᵢ` multiplies the numerical intersection number by
`∏ᵢ nᵢ`, on a proper scheme of dimension at most `|ι|`. -/
theorem eulerIntersectionNumber_zpow (hX : topologicalKrullDim X ≤ Fintype.card ι)
    (a : ι → LineBundleClass X) (n : ι → ℤ) :
    eulerIntersectionNumber k (fun i ↦ a i ^ n i) = (∏ i, n i) * eulerIntersectionNumber k a :=
  Scheme.Modules.eulerIntersectionNumber_zpow k ((topologicalKrullDim_subspace_le X _).trans hX)
    a n

end Proper

end TauCeti.AlgebraicGeometry.LineBundleClass
