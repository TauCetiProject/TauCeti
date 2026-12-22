/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix

/-!
# The constant term along an isotropic splitting

Let `E` be a CM field, `D` a rational isotropic splitting of a framed hermitian space `V` over `V₀`
along `p`, with adelic frame `k`, and `G(s)` the adelic unitary group of `V`. The stabiliser of the
line (for `p = Unit`) or of the `p`-dimensional isotropic subspace of `k` is the parabolic subgroup
whose Levi points are `m(a, g₀)` (`TauCeti.IsotropicSplitting.adelicLevi`), for `a ∈ GL_p(𝔸)` and
`g₀ ∈ G(s₀)`, and whose unipotent radical consists of the elements `n(c, b)`
(`TauCeti.IsotropicSplitting.adelicUnipotent`), for adelic matrices `c ∈ M_{n₀ × p}(𝔸)` and
`b ∈ M_p(𝔸)`. With `x₀` the adelic frame of `V₀`, the element `n(x₀⁻¹ c, b)` is a rational point
when `c` and `b` are matrices over `E`.

The **constant term** of a function `f` on `G(s)` along `D`, at the Levi point `m(a, g₀)`, is the
mean of `f(n(x₀⁻¹ c, b) m(a, g₀))` over `c ∈ M_{n₀ × p}(𝔸) / M_{n₀ × p}(E)` and
`b ∈ M_p(𝔸) / M_p(E)`, each for the Haar probability measure of the compact quotient
(`AddSubgroup.quotientMean`): the mean of `f` over the radical modulo its rational points, at the
Levi point. For `f` left invariant under the rational points of `V`, both integrands are periodic,
so the two means do not depend on coset representatives.

## Main definitions

* `TauCeti.IsotropicSplitting.constantTerm`: the constant term along `D` at a Levi point.

## Main results

* `TauCeti.IsotropicSplitting.apply_adelicUnipotent_add_mul` and
  `TauCeti.IsotropicSplitting.quotientMean_apply_adelicUnipotent_add_mul`: for `f` left invariant
  under the rational points, `f(n(c, b) g)` is periodic in `b`, and its mean over `b` at
  `n(x₀⁻¹ c, b) g` is periodic in `c`.
* `TauCeti.IsotropicSplitting.constantTerm_const`, `TauCeti.IsotropicSplitting.constantTerm_smul`,
  `TauCeti.IsotropicSplitting.constantTerm_neg`, `TauCeti.IsotropicSplitting.constantTerm_zero`:
  the constant term of a constant is that constant, and the constant term commutes with scalars
  and negation.

## References

Adapted from `New.Exchange.lineRadical` and `New.Exchange.radicalMeasure` in
`src/Lib/SiegelWeil/Tower/LineTerms.lean` and `src/Lib/SiegelWeil/Tower/ConstantTerm.lean`, and
from the integral defining `New.Exchange.planeConstantTerm` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the splitting is along a line, the
radical is parametrised by `(x₀⁻¹ q₁, 2 q₂)` and the mean is the integral against the product of
the quotient probability measures; here `p` is any finite type and the means are the iterated
means over the two compact quotients.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  {j : Eˣ} (hj : star (j : E) = -j)

/-- The **constant term** of `f` along `D` at the Levi point `m(a, g₀)`: the mean of
`f(n(x₀⁻¹ c, b) m(a, g₀))` over `c ∈ M_{n₀ × p}(𝔸) / M_{n₀ × p}(E)` and `b ∈ M_p(𝔸) / M_p(E)`,
that is the mean of `f` over the unipotent radical of the stabiliser of the isotropic frame of `D`,
modulo its rational points, at `m(a, g₀)`. Here `x₀` is the adelic frame of `V₀`; the factor `x₀⁻¹`
makes `n(x₀⁻¹ c, b)` a rational point for `c` and `b` over `E`
(`TauCeti.IsotropicSplitting.adelicUnipotent_mem_rationalPoints`). -/
def constantTerm (f : adelicUnitaryGroup E s → ℂ)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) : ℂ :=
  (GlobalNumberFields.principalMatrixProdSubgroup E n₀ p).quotientMean fun c ↦
    (GlobalNumberFields.principalMatrixProdSubgroup E p p).quotientMean fun b ↦
      f (D.adelicUnipotent hj
          ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.1,
            (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.2) b * D.adelicLevi x)

/-- The definition of the constant term along `D`. -/
theorem constantTerm_def (f : adelicUnitaryGroup E s → ℂ)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    D.constantTerm hj f x =
      (GlobalNumberFields.principalMatrixProdSubgroup E n₀ p).quotientMean fun c ↦
        (GlobalNumberFields.principalMatrixProdSubgroup E p p).quotientMean fun b ↦
          f (D.adelicUnipotent hj
              ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.1,
                (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.2) b * D.adelicLevi x) :=
  (rfl)

section Periodic

variable {X : Type*} {f : adelicUnitaryGroup E s → X}
  (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
include hΓ

/-- For `f` left invariant under the rational points, `f(n(c, b) g)` is unchanged when a matrix over
`E` is added to `b`: the element `n(0, r)` is a rational point for `r ∈ M_p(E)`. -/
theorem apply_adelicUnipotent_add_mul
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    {r : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]}
    (hr : r ∈ GlobalNumberFields.principalMatrixProdSubgroup E p p) (g : adelicUnitaryGroup E s) :
    f (D.adelicUnipotent hj c (b + r) * g) = f (D.adelicUnipotent hj c b * g) := by
  obtain ⟨q, rfl⟩ := (GlobalNumberFields.mem_principalMatrixProdSubgroup E).mp hr
  have hq := D.adelicUnipotent_mem_rationalPoints hj 0 q
  simp only [Matrix.map_zero _ (map_zero _), Matrix.mul_zero, ← Prod.zero_eq_mk] at hq
  rw [← hΓ _ hq (D.adelicUnipotent hj c b * g), ← mul_assoc, adelicUnipotent_mul_adelicUnipotent]
  obtain ⟨b₁, b₂⟩ := b
  simp [add_comm]

/-- For `f` left invariant under the rational points, the mean of `f(n(x₀⁻¹ c, b) g)` over
`b ∈ M_p(𝔸) / M_p(E)` is unchanged when a matrix `q` over `E` is added to `c`: the element
`n(x₀⁻¹ q, 0)` is a rational point, and multiplying by it translates `b`. So the outer mean in the
constant term does not depend on coset representatives. -/
theorem quotientMean_apply_adelicUnipotent_add_mul [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    {γ : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]}
    (hγ : γ ∈ GlobalNumberFields.principalMatrixProdSubgroup E n₀ p)
    (g : adelicUnitaryGroup E s) :
    ((GlobalNumberFields.principalMatrixProdSubgroup E p p).quotientMean fun b ↦
        f (D.adelicUnipotent hj
          ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * (c + γ).1,
            (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * (c + γ).2) b * g)) =
      (GlobalNumberFields.principalMatrixProdSubgroup E p p).quotientMean fun b ↦
        f (D.adelicUnipotent hj
          ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.1,
            (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.2) b * g) := by
  obtain ⟨q, rfl⟩ := (GlobalNumberFields.mem_principalMatrixProdSubgroup E).mp hγ
  have hq := D.adelicUnipotent_mem_rationalPoints hj q 0
  simp only [Matrix.map_zero _ (map_zero _), ← Prod.zero_eq_mk] at hq
  set X₁ := (V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹
  set X₂ := (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹
  -- Multiplying by the rational point `n(x₀⁻¹ q, 0)` adds `q` to `c` and a constant `β` to `b`.
  let β : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] :=
    (algebraMap E (InfiniteAdeleRing E) j • ((X₁ * q.map (algebraMap E (InfiniteAdeleRing E)))ᴴ *
        diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) * (X₁ * c.1)),
      algebraMap E 𝔸ᶠ[E] j • ((X₂ * q.map (algebraMap E 𝔸ᶠ[E]))ᴴ * (X₂ * c.2)))
  have hmul (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
      D.adelicUnipotent hj (X₁ * q.map (algebraMap E _), X₂ * q.map (algebraMap E _)) 0 *
        D.adelicUnipotent hj (X₁ * c.1, X₂ * c.2) b =
      D.adelicUnipotent hj (X₁ * (c + (q.map (algebraMap E _), q.map (algebraMap E _))).1,
        X₂ * (c + (q.map (algebraMap E _), q.map (algebraMap E _))).2) (β + b) := by
    rw [adelicUnipotent_mul_adelicUnipotent]
    congr 1
    · simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Prod.mk_add_mk, add_comm]
    · refine Prod.ext ?_ ?_ <;>
        simp only [β, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, zero_add]
  rw [← AddSubgroup.quotientMean_comp_add_left _
    (fun b r hr ↦ D.apply_adelicUnipotent_add_mul hj hΓ _ b hr g) β]
  congr with b
  rw [← hmul, mul_assoc, hΓ _ hq]

end Periodic

/-- The constant term of a constant function is its value. -/
@[simp]
theorem constantTerm_const (c : ℂ)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    D.constantTerm hj (fun _ ↦ c) x = c := by
  simp [constantTerm_def]

/-- The constant term commutes with scalar multiplication. -/
theorem constantTerm_smul (c : ℂ) (f : adelicUnitaryGroup E s → ℂ)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    D.constantTerm hj (c • f) x = c • D.constantTerm hj f x := by
  simp only [constantTerm_def]
  rw [← AddSubgroup.quotientMean_smul]
  congr 1
  ext c'
  rw [Pi.smul_apply, ← AddSubgroup.quotientMean_smul]
  congr 1

/-- The constant term commutes with negation. -/
theorem constantTerm_neg (f : adelicUnitaryGroup E s → ℂ)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    D.constantTerm hj (-f) x = -D.constantTerm hj f x := by
  simpa only [neg_one_smul] using D.constantTerm_smul hj (-1 : ℂ) f x

/-- The constant term of the function `0` is `0`. -/
@[simp]
theorem constantTerm_zero
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    D.constantTerm hj 0 x = 0 :=
  D.constantTerm_const hj 0 x

end IsotropicSplitting

end TauCeti
