/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.Algebra.Group.MixedDifference
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Twist
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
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
the dimension it need not be the coefficient of `∏ᵢ nᵢ`, and it has no geometric meaning.

For a closed subscheme `i : Z ⟶ X` of dimension at most `|ι|`, the intersection number of the `aᵢ`
along `Z` is the numerical intersection number of the restrictions `i^* aᵢ` on `Z`
(`TauCeti.AlgebraicGeometry.LineBundleClass.numericalIntersection`, applied to
`fun j ↦ LineBundleClass.pullback i (a j)`). It is also `(∏ᵢ aᵢ · i_* 𝒪_Z)` on `X`, by
`AlgebraicGeometry.Scheme.Hom.numericalIntersection_pushforward`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.numericalIntersection`: the number `(∏ᵢ aᵢ · M)`.
* `AlgebraicGeometry.Scheme.Modules.coe_numericalIntersection_eq_coeff`: it is the coefficient of
  `∏ᵢ nᵢ` in the polynomial `χ(X, M ⊗ ∏ᵢ aᵢ^{nᵢ})`.
* `AlgebraicGeometry.Scheme.Modules.numericalIntersection_comp_equiv`: symmetry.
* `AlgebraicGeometry.Scheme.Modules.numericalIntersection_option`: adding the class of `L` to the
  family is the difference of the numbers with `M ⊗ L` and with `M`.
* `AlgebraicGeometry.Scheme.Modules.numericalIntersection_eq_zero_of_lt`: it vanishes if the support
  of `M` has dimension less than `|ι|`.
* `AlgebraicGeometry.Scheme.Modules.numericalIntersectionForm`: for `M` with support of dimension at
  most `|ι|`, the number as a `ℤ`-multilinear form on the Picard group.
* `AlgebraicGeometry.Scheme.Modules.numericalIntersection_eq_add`: additivity in `M`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.numericalIntersection`: the number `(∏ᵢ aᵢ)` on `X`
  itself, the case `M = 𝒪_X`.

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
`AlgebraicGeometry.Scheme.Modules.coe_numericalIntersection_eq_coeff`. -/
@[stacks 0BEP "as a mixed difference"]
def numericalIntersection (a : ι → LineBundleClass X) : ℤ :=
  mixedDifference (twistedEulerChar k M) a

theorem numericalIntersection_def (a : ι → LineBundleClass X) :
    numericalIntersection k M a = ∑ s : Finset ι,
      (-1) ^ (Fintype.card ι - s.card) * twistedEulerChar k M (∏ i ∈ s, a i) := by
  simp only [numericalIntersection, mixedDifference_def, smul_eq_mul]

/-- The numerical intersection number is the mixed difference of `c ↦ χ(X, M ⊗ c)`. -/
theorem numericalIntersection_eq_mixedDifference (a : ι → LineBundleClass X) :
    numericalIntersection k M a = mixedDifference (twistedEulerChar k M) a :=
  (rfl)

variable {k M} in
/-- Isomorphic modules have the same numerical intersection numbers. -/
theorem numericalIntersection_congr {N : X.Modules} (e : M ≅ N) (a : ι → LineBundleClass X) :
    numericalIntersection k M a = numericalIntersection k N a := by
  simp only [numericalIntersection_def, twistedEulerChar_congr e]

/-- **Symmetry.** Reindexing the family does not change the numerical intersection number. -/
@[simp]
theorem numericalIntersection_comp_equiv (a : ι → LineBundleClass X) (e : κ ≃ ι) :
    numericalIntersection k M (a ∘ e) = numericalIntersection k M a :=
  mixedDifference_comp_equiv _ a e

/-- The empty intersection number is the Euler characteristic. -/
@[simp]
theorem numericalIntersection_of_isEmpty [IsEmpty ι] (a : ι → LineBundleClass X) :
    numericalIntersection k M a = lengthEulerChar k M := by
  rw [numericalIntersection_eq_mixedDifference, mixedDifference_of_isEmpty, twistedEulerChar_one]

/-- A trivial factor makes the numerical intersection number zero. -/
theorem numericalIntersection_eq_zero_of_eq_one {a : ι → LineBundleClass X} {i : ι}
    (hi : a i = 1) : numericalIntersection k M a = 0 :=
  mixedDifference_eq_zero_of_eq_one _ hi

/-- Adding the class of a line bundle `L` to the family takes the difference of the numerical
intersection numbers with `M ⊗ L` and with `M`. -/
theorem numericalIntersection_option (L : InvertibleSheaf X) (a : ι → LineBundleClass X) :
    numericalIntersection k M (fun o : Option ι ↦ o.elim (.mk L) a) =
      numericalIntersection k (M ⊗ L.obj) a - numericalIntersection k M a := by
  rw [numericalIntersection_eq_mixedDifference, numericalIntersection_eq_mixedDifference,
    numericalIntersection_eq_mixedDifference, mixedDifference_option, mixedDifference_sub]
  simp only [← twistedEulerChar_tensor]

variable {M}

/-- **The numerical intersection number is the coefficient of `∏ᵢ nᵢ`.** If a polynomial `p` of
total degree at most `|ι|` satisfies `p(n) = χ(X, M ⊗ ∏ᵢ aᵢ^{nᵢ})` for all `n ∈ ℤ^ι`, then
`(∏ᵢ aᵢ · M)` is its coefficient of `∏ᵢ nᵢ`. For `X` proper and `M` coherent with support of
dimension at most `|ι|`, such a `p` exists by
`AlgebraicGeometry.Scheme.Modules.exists_mvPolynomial_eval_eq_twistedEulerChar`. -/
@[stacks 0BEP]
theorem coe_numericalIntersection_eq_coeff {a : ι → LineBundleClass X} {p : MvPolynomial ι ℚ}
    (hp : p.totalDegree ≤ Fintype.card ι)
    (hpa : ∀ v : ι → ℤ, p.eval (fun i ↦ (v i : ℚ)) = twistedEulerChar k M (∏ i, a i ^ v i)) :
    (numericalIntersection k M a : ℚ) = p.coeff (Finsupp.equivFunOnFinite.symm 1) := by
  classical
  rw [← sum_neg_one_pow_mul_latticeEval_indicator p hp, numericalIntersection_def]
  push_cast
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [latticeEval_apply, hpa]
  congr 3
  rw [← Finset.prod_subset s.subset_univ fun i _ hi ↦ by simp [hi]]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]

section Proper

variable [IsProper (X ↘ Spec (.of k))]

/-- **Additivity in the module.** The numerical intersection number is additive on short exact
sequences of coherent modules. -/
theorem numericalIntersection_eq_add {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsFinitePresentation] [S.X₂.IsFinitePresentation] (a : ι → LineBundleClass X) :
    numericalIntersection k S.X₂ a =
      numericalIntersection k S.X₁ a + numericalIntersection k S.X₃ a := by
  simp only [numericalIntersection_def, twistedEulerChar_eq_add k hS, mul_add,
    Finset.sum_add_distrib]

variable [M.IsFinitePresentation]

/-- The numerical intersection number of more classes than the dimension of the support of `M` is
zero. -/
theorem numericalIntersection_eq_zero_of_lt
    (hM : topologicalKrullDim {x : X | Nontrivial (M.presheaf.stalk x)} < Fintype.card ι)
    (a : ι → LineBundleClass X) : numericalIntersection k M a = 0 := by
  rcases h : Fintype.card ι with _ | n
  · -- The support is empty, so `M` is zero.
    have hM0 : Limits.IsZero M := (isZero_iff_forall_subsingleton_stalk M).mpr fun x ↦ by
      by_contra hx
      rw [h] at hM
      exact absurd ((topologicalKrullDim_nonneg_iff.mpr
        ⟨⟨x, not_subsingleton_iff_nontrivial.mp hx⟩⟩).trans_lt hM) (lt_irrefl _)
    simp [numericalIntersection_def, twistedEulerChar_of_isZero k hM0]
  · rw [h] at hM
    obtain ⟨p, hp, hpa⟩ := exists_mvPolynomial_eval_eq_twistedEulerChar k M a (n := n)
      (ENat.WithBot.lt_add_one_iff.mp (by exact_mod_cast hM))
    have hcoeff := coe_numericalIntersection_eq_coeff k (hp.trans (by omega)) hpa
    rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt] at hcoeff
    · exact_mod_cast hcoeff
    · refine hp.trans_lt ?_
      have : (Finsupp.equivFunOnFinite.symm (1 : ι → ℕ)).support = Finset.univ := by
        ext
        simp
      simp [this, h]

variable (hM : topologicalKrullDim {x : X | Nontrivial (M.presheaf.stalk x)} ≤ Fintype.card ι)

include hM

/-- **Additivity in each line bundle.** If the support of `M` has dimension at most `|ι|`, the
numerical intersection number is additive in each class. -/
@[stacks 0BER]
theorem numericalIntersection_update_mul [DecidableEq ι] (a : ι → LineBundleClass X) (i : ι)
    (b c : LineBundleClass X) :
    numericalIntersection k M (Function.update a i (b * c)) =
      numericalIntersection k M (Function.update a i b) +
        numericalIntersection k M (Function.update a i c) := by
  have h := numericalIntersection_eq_zero_of_lt k (ι := Option ι) (M := M)
    (hM.trans_lt (by rw [Fintype.card_option]; exact_mod_cast Nat.lt_succ_self _))
    fun o ↦ o.elim c (Function.update a i b)
  simp only [numericalIntersection_eq_mixedDifference] at h ⊢
  rw [mixedDifference_update_mul, h, add_zero]

/-- For a coherent module `M` whose support has dimension at most `|ι|` on a proper scheme over
`k`, the numerical intersection number `(∏ᵢ aᵢ · M)` as a multilinear form on the additively written
Picard group. -/
def numericalIntersectionForm :
    (ι → Additive (LineBundleClass X)) →ₘₗ[ℤ] ℤ :=
  have hadd [DecidableEq ι] (m : ι → Additive (LineBundleClass X)) (i : ι)
      (x y : Additive (LineBundleClass X)) :
      numericalIntersection k M (fun j ↦ (Function.update m i (x + y) j).toMul) =
        numericalIntersection k M (fun j ↦ (Function.update m i x j).toMul) +
          numericalIntersection k M fun j ↦ (Function.update m i y j).toMul :=
    numericalIntersection_update_mul k hM (fun j ↦ (m j).toMul) i x.toMul y.toMul
  { toFun a := numericalIntersection k M fun i ↦ (a i).toMul
    map_update_add' := hadd
    map_update_smul' m i c x :=
      (AddMonoidHom.mk' (fun x ↦ numericalIntersection k M
        fun j ↦ (Function.update m i x j).toMul) (hadd m i)).map_zsmul c x }

@[simp]
theorem numericalIntersectionForm_apply (a : ι → Additive (LineBundleClass X)) :
    numericalIntersectionForm k hM a = numericalIntersection k M fun i ↦ (a i).toMul :=
  (rfl)

/-- Replacing a class by its `n`-th power multiplies the numerical intersection number by `n`. -/
theorem numericalIntersection_update_zpow [DecidableEq ι] (a : ι → LineBundleClass X) (i : ι)
    (b : LineBundleClass X) (n : ℤ) :
    numericalIntersection k M (Function.update a i (b ^ n)) =
      n * numericalIntersection k M (Function.update a i b) :=
  (numericalIntersectionForm k hM).map_update_smul (fun j ↦ .ofMul (a j)) i n (.ofMul b)

/-- Replacing a class by its inverse changes the sign of the numerical intersection number. -/
theorem numericalIntersection_update_inv [DecidableEq ι] (a : ι → LineBundleClass X) (i : ι)
    (b : LineBundleClass X) :
    numericalIntersection k M (Function.update a i b⁻¹) =
      -numericalIntersection k M (Function.update a i b) := by
  simpa using numericalIntersection_update_zpow k hM a i b (-1)

end Proper

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {ι : Type*} [Fintype ι] (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] (i : X ⟶ Y) [IsClosedImmersion i]
  [i.IsOver (Spec (.of k))]

/-- For a closed immersion `i : X ⟶ Y`, intersecting classes on `Y` with `i_* M` is intersecting
their restrictions to `X` with `M`. -/
@[simp]
theorem numericalIntersection_pushforward (M : X.Modules) (a : ι → LineBundleClass Y) :
    Modules.numericalIntersection k ((Modules.pushforward i).obj M) a =
      Modules.numericalIntersection k M fun j ↦ LineBundleClass.pullback i (a j) := by
  simp only [Modules.numericalIntersection_def, twistedEulerChar_pushforward,
    ← LineBundleClass.pullbackHom_apply, map_prod]

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]

/-- The **numerical intersection number** `(∏ᵢ aᵢ)_X` of a finite family of line-bundle classes on a
scheme `X` over a field `k`: the mixed difference `∑_{s ⊆ ι} (-1)^{|ι| - |s|} χ(X, ∏_{i ∈ s} aᵢ)`.
For `X` proper over `k` of dimension at most `|ι|` it is the coefficient of `∏ᵢ nᵢ` in the
polynomial `χ(X, ∏ᵢ aᵢ^{nᵢ})`. The intersection number of classes on `X` along a closed subscheme
`i : Z ⟶ X` is the numerical intersection number on `Z` of their pullbacks along `i`. -/
@[stacks 0BEP "as a mixed difference"]
def numericalIntersection (a : ι → LineBundleClass X) : ℤ :=
  (InvertibleSheaf.trivial X).obj.numericalIntersection k a

theorem numericalIntersection_def (a : ι → LineBundleClass X) :
    numericalIntersection k a = (InvertibleSheaf.trivial X).obj.numericalIntersection k a :=
  (rfl)

/-- **Symmetry.** Reindexing the family does not change the numerical intersection number. -/
@[simp]
theorem numericalIntersection_comp_equiv (a : ι → LineBundleClass X) (e : κ ≃ ι) :
    numericalIntersection k (a ∘ e) = numericalIntersection k a :=
  Scheme.Modules.numericalIntersection_comp_equiv k _ a e

/-- The empty intersection number is the Euler characteristic of the structure sheaf. -/
@[simp]
theorem numericalIntersection_of_isEmpty [IsEmpty ι] (a : ι → LineBundleClass X) :
    numericalIntersection k a = Scheme.Modules.lengthEulerChar k (InvertibleSheaf.trivial X).obj :=
  Scheme.Modules.numericalIntersection_of_isEmpty k _ a

/-- A trivial factor makes the numerical intersection number zero. -/
theorem numericalIntersection_eq_zero_of_eq_one {a : ι → LineBundleClass X} {i : ι}
    (hi : a i = 1) : numericalIntersection k a = 0 :=
  Scheme.Modules.numericalIntersection_eq_zero_of_eq_one k _ hi

/-- Adding the class of a line bundle `L` to the family takes the difference of the numerical
intersection numbers with `L` and with `𝒪_X`. -/
theorem numericalIntersection_option (L : InvertibleSheaf X) (a : ι → LineBundleClass X) :
    numericalIntersection k (fun o : Option ι ↦ o.elim (.mk L) a) =
      L.obj.numericalIntersection k a - numericalIntersection k a := by
  rw [numericalIntersection_def, numericalIntersection_def,
    Scheme.Modules.numericalIntersection_option, Scheme.Modules.numericalIntersection_congr
      (whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) L.obj ≪≫ λ_ L.obj)]

omit [X.Over (Spec (.of k))] in
/-- The support of the structure sheaf has dimension at most that of the scheme. -/
private theorem topologicalKrullDim_support_trivial_le :
    topologicalKrullDim {x : X | Nontrivial ((InvertibleSheaf.trivial X).obj.presheaf.stalk x)} ≤
      topologicalKrullDim X :=
  Topology.IsInducing.subtypeVal.topologicalKrullDim_le

section Proper

variable [IsProper (X ↘ Spec (.of k))]

/-- The numerical intersection number of more classes than the dimension of `X` is zero. -/
theorem numericalIntersection_eq_zero_of_lt (hX : topologicalKrullDim X < Fintype.card ι)
    (a : ι → LineBundleClass X) : numericalIntersection k a = 0 :=
  Scheme.Modules.numericalIntersection_eq_zero_of_lt k
    (topologicalKrullDim_support_trivial_le.trans_lt hX) a

/-- On a proper scheme of dimension at most `|ι|`, the numerical intersection number as a
multilinear form on the additively written Picard group. -/
def numericalIntersectionForm (hX : topologicalKrullDim X ≤ Fintype.card ι) :
    (ι → Additive (LineBundleClass X)) →ₘₗ[ℤ] ℤ :=
  Scheme.Modules.numericalIntersectionForm k (M := (InvertibleSheaf.trivial X).obj)
    (topologicalKrullDim_support_trivial_le.trans hX)

@[simp]
theorem numericalIntersectionForm_apply (hX : topologicalKrullDim X ≤ Fintype.card ι)
    (a : ι → Additive (LineBundleClass X)) :
    numericalIntersectionForm k hX a = numericalIntersection k fun i ↦ (a i).toMul :=
  (rfl)

/-- **Additivity in each line bundle**, on a proper scheme of dimension at most `|ι|`. -/
@[stacks 0BER]
theorem numericalIntersection_update_mul [DecidableEq ι]
    (hX : topologicalKrullDim X ≤ Fintype.card ι) (a : ι → LineBundleClass X) (i : ι)
    (b c : LineBundleClass X) :
    numericalIntersection k (Function.update a i (b * c)) =
      numericalIntersection k (Function.update a i b) +
        numericalIntersection k (Function.update a i c) :=
  Scheme.Modules.numericalIntersection_update_mul k
    (topologicalKrullDim_support_trivial_le.trans hX) a i b c

/-- Replacing a class by its `n`-th power multiplies the numerical intersection number by `n`. -/
theorem numericalIntersection_update_zpow [DecidableEq ι]
    (hX : topologicalKrullDim X ≤ Fintype.card ι) (a : ι → LineBundleClass X) (i : ι)
    (b : LineBundleClass X) (n : ℤ) :
    numericalIntersection k (Function.update a i (b ^ n)) =
      n * numericalIntersection k (Function.update a i b) :=
  Scheme.Modules.numericalIntersection_update_zpow k
    (topologicalKrullDim_support_trivial_le.trans hX) a i b n

/-- Replacing a class by its inverse changes the sign of the numerical intersection number. -/
theorem numericalIntersection_update_inv [DecidableEq ι]
    (hX : topologicalKrullDim X ≤ Fintype.card ι) (a : ι → LineBundleClass X) (i : ι)
    (b : LineBundleClass X) :
    numericalIntersection k (Function.update a i b⁻¹) =
      -numericalIntersection k (Function.update a i b) :=
  Scheme.Modules.numericalIntersection_update_inv k
    (topologicalKrullDim_support_trivial_le.trans hX) a i b

end Proper

end TauCeti.AlgebraicGeometry.LineBundleClass
