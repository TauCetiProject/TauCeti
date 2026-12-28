/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Functional
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Dynamic subgroups and the weight filtration of a representation

Let `l : 𝔾ₘ → G` be a cocharacter of an affine group `G = Spec H` and `V` a representation of
`G`, a right `H`-comodule with coaction `v ↦ ∑ v₀ ⊗ v₁`. Restricting along `l` grades `V` by the
weight spaces `V_n` (`BialgHom.cocharacterWeightSpace`), on which `l(t)` acts by `tⁿ`. Write `pₙ`
for the projection onto `V_n` (`BialgHom.cocharacterWeightProj`).

The decreasing filtration `Fᵃ V = ⨁_{n ≥ a} V_n` (`BialgHom.weightFiltration`) consists of the
vectors whose components of weights below `a` vanish (`BialgHom.mem_weightFiltration_iff`).

For a point `g` of `G` and a vector `v` of weight `n`, the conjugate `l(t) g l(t)⁻¹` sends `v` to
`∑ₘ t^(m - n) pₘ(g v)`. Reading off the coefficient of `tʲ` for the universal point gives the
identity `∑ v₀ ⊗ cⱼ(v₁) = ∑ p₍ₙ₊ⱼ₎(v₀) ⊗ v₁`, where `cⱼ(h)` is the `j`-th coefficient of the
universal conjugation `H → H[T, T⁻¹]`, the linear map `TauCeti.Cocharacter.conjugationCoeff`
(`BialgHom.lTensor_conjugationCoeff_coact_of_mem_cocharacterWeightSpace`).
In particular, `cⱼ` sends the matrix coefficient of `v` against a functional `φ` to that of `v`
against `φ ∘ p₍ₙ₊ⱼ₎`
(`BialgHom.conjugationCoeff_matrixCoefficient_of_mem_cocharacterWeightSpace`).

The dynamic parabolic `P(l)` is cut out by the coefficients `cⱼ` with `j < 0`, and the dynamic
unipotent subgroup `U(l)` by these together with `c₀ - ε`. The identities give the following
consequences.

* `P(l)` preserves the filtration of `V` by the submodules `⨁_{m ≥ n} V_m`. For `v` of weight `n`
  and `m < n`, the weight `m` component of `g v` vanishes for `g` in `P(l)`
  (`BialgHom.map_cocharacterWeightProj_coact_eq_zero_of_lt`). For `v ∈ Fᵃ V` the component `pₐ(g v)`
  is the constant coefficient of the conjugate acting on `pₐ(v)`
  (`BialgHom.map_cocharacterWeightProj_coact_of_mem_weightFiltration`). So the points of `P(l)` act
  on the graded pieces through the limit `P(l) → Z(l)`
  (`BialgHom.cocharacterWeightProj_basePointsRepresentation`), and so does every linear functional
  on the coordinate algebra of `P(l)` (`BialgHom.cocharacterWeightProj_convolutionAction`). If
  `Fᵃ V = V` and the centralizer acts on `V_a` through a character, then `P(l)` acts through a
  character on the functionals that factor through `pₐ`
  (`BialgHom.comp_cocharacterWeightProj_mem_semiInvariantFunctionals`).
* `U(l)` acts trivially on the graded pieces of this filtration. For `v` of weight `n`, the
  weight `n` component of `g v` is `v` for `g` in `U(l)`
  (`BialgHom.map_cocharacterWeightProj_coact_eq_tmul_map_one`).
* `U(l)` fixes the vectors of highest weight. If `v` has weight `n` and no weight of `V` is above
  `n`, then `g v = v` for `g` in `U(l)`
  (`BialgHom.lTensor_coact_eq_tmul_map_one_of_forall_cocharacterWeightSpace_eq_bot`).
* Over a field, `U(l)` fixes the vectors of its stable lines: compare the components of lowest
  weight in `g v = χ(g) v` (`BialgHom.lTensor_coact_eq_tmul_map_one_of_eq_tmul`).

The results apply to linear maps `q` out of `H` that vanish on the defining ideal of `P(l)`
or of `U(l)`. These include the maps restricting functions to any of their subgroups.
For an arbitrary linear map `q`, the identity
`∑ p₍ₙ₊ⱼ₎(v₀) ⊗ q(v₁) = ∑ v₀ ⊗ q(cⱼ(v₁))` holds for a vector of weight `n`
(`BialgHom.map_cocharacterWeightProj_coact_of_mem_cocharacterWeightSpace`).

The generic point formulas in `TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points` hold over a
commutative semiring. The universal conjugation coefficients and the subgroup ideals here are
defined over commutative rings. No finiteness hypothesis is imposed on `G` or `V`.

## References

* SGA 3, Exposé I, Proposition 4.7.3 (revised edition, p. 31), for the correspondence
  between representations of a diagonalizable group and graded modules over a ring.
* J. S. Milne, *Algebraic Groups*, corrected printing (2022), p. 550, for the decreasing
  filtration attached to a cocharacter over a field.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §1.19.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter TauCeti.Comodule
open scoped TensorProduct LaurentPolynomial

namespace BialgHom

variable {R H V : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- **Conjugation by a cocharacter and the weight grading.** Let `v` be a vector of weight `n`
for the cocharacter `l`, with coaction `∑ v₀ ⊗ v₁`. For every `j`, applying the `j`-th coefficient
of universal conjugation to the coefficients `v₁` is the same as projecting the vectors `v₀` onto
the weight space of weight `n + j`, giving `∑ v₀ ⊗ cⱼ(v₁) = ∑ p₍ₙ₊ⱼ₎(v₀) ⊗ v₁`.

On points, the coefficient of `tʲ` in `l(t) g l(t)⁻¹ · v` is the component of `g · v` of weight
`n + j`. -/
theorem lTensor_conjugationCoeff_coact_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) (j : ℤ) :
    (conjugationCoeff l j).lTensor V (Comodule.coact v) =
      (l.cocharacterWeightProj V (n + j)).rTensor H (Comodule.coact v) := by
  -- Apply the formula for the weight components of `g · v` to the universal point.
  have h := l.baseChange_cocharacterWeightProj_endOfPoint_of_coeff_conjugate_eq
    (g := toConv (AlgHom.id R H)) (j := j) (f := conjugationCoeff l j)
    (fun h ↦ by simp [coeff_conjugate, -conjugate_apply]) hv
  apply (TensorProduct.comm R V H).injective
  simpa [LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_comm] using h.symm

/-- The `j`-th coefficient of universal conjugation sends the matrix coefficient of a vector `v` of
weight `n` against a functional `φ` to the matrix coefficient of `v` against `φ ∘ p₍ₙ₊ⱼ₎`, where
`p₍ₙ₊ⱼ₎` is the projection onto the weight space of weight `n + j`. -/
theorem conjugationCoeff_matrixCoefficient_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R) (φ : Module.Dual R V) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) (j : ℤ) :
    conjugationCoeff l j (Comodule.matrixCoefficient φ v) =
      Comodule.matrixCoefficient (φ ∘ₗ l.cocharacterWeightProj V (n + j)) v := by
  simp only [Comodule.matrixCoefficient_def, ← LinearMap.rTensor_def, LinearMap.rTensor_comp_apply,
    ← l.lTensor_conjugationCoeff_coact_of_mem_cocharacterWeightSpace hv,
    ← LinearMap.lTensor_rTensor_comm, LinearMap.lid_lTensor_apply]

/-- Let `h` be a function which has weight `n` under right translation and weight `m` under left
translation by the cocharacter. Conjugation by the cocharacter multiplies `h` by `t ^ (m - n)`, so
the only nonzero coefficient of the conjugation family of `h` is the one of degree `m - n`, which
is `h`. -/
theorem conjugationCoeff_of_mem_cocharacterWeightSpace_self
    (l : H →ₐc[R] LaurentPolynomial R) {m n : ℤ} {h : H}
    (hh : h ∈ l.cocharacterWeightSpace H n)
    (hm : l.toLinearMap.rTensor H (Coalgebra.comul h) = LaurentPolynomial.T m ⊗ₜ[R] h) (j : ℤ) :
    conjugationCoeff l j h = if n + j = m then h else 0 := by
  have key := l.conjugationCoeff_matrixCoefficient_of_mem_cocharacterWeightSpace
    (Coalgebra.counit (R := R) (A := H)) hh j
  rw [matrixCoefficient_counit_self] at key
  rw [key, matrixCoefficient_def, counit_comp_cocharacterWeightProj_self, instSelf_coact,
    ← LinearMap.rTensor_def, LinearMap.rTensor_comp_apply, hm]
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LaurentPolynomial.lcoeff_apply]
  split_ifs with hj <;> simp [LaurentPolynomial.T_apply, hj]

variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- **Conjugation by a cocharacter and the weight grading**, after a linear map `q` on the
coefficients. For a vector `v` of weight `n` with coaction `∑ v₀ ⊗ v₁`,
`∑ p₍ₙ₊ⱼ₎(v₀) ⊗ q(v₁) = ∑ v₀ ⊗ q(cⱼ(v₁))`. -/
theorem map_cocharacterWeightProj_coact_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R) (q : H →ₗ[R] N) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) (j : ℤ) :
    TensorProduct.map (l.cocharacterWeightProj V (n + j)) q (Comodule.coact v) =
      (q ∘ₗ conjugationCoeff l j).lTensor V (Comodule.coact v) := by
  rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply,
    ← l.lTensor_conjugationCoeff_coact_of_mem_cocharacterWeightSpace hv,
    ← LinearMap.lTensor_comp_apply]

/-- For a vector `v` of weight `n`, the components of the coaction of weights `m < n` vanish
after restriction to the dynamic parabolic `P(l)`. More generally, one can apply any linear map
`q` vanishing on the defining ideal of `P(l)` to the coefficients of the coaction. -/
theorem map_cocharacterWeightProj_coact_eq_zero_of_lt (l : H →ₐc[R] LaurentPolynomial R)
    {q : H →ₗ[R] N} (hq : ∀ h ∈ parabolicDefiningHopfIdeal l, q h = 0) {m n : ℤ} (hmn : m < n)
    {v : V} (hv : v ∈ l.cocharacterWeightSpace V n) :
    TensorProduct.map (l.cocharacterWeightProj V m) q (Comodule.coact v) = 0 := by
  have hq' : q ∘ₗ conjugationCoeff l (m - n) = 0 := LinearMap.ext fun h ↦ by
    rw [LinearMap.comp_apply, conjugationCoeff_apply, LinearMap.zero_apply]
    exact hq _ (coeff_conjugationAlgHom_mem_parabolicDefiningHopfIdeal l h (sub_neg.mpr hmn))
  have h := l.map_cocharacterWeightProj_coact_of_mem_cocharacterWeightSpace q hv (m - n)
  rwa [add_sub_cancel, hq', LinearMap.lTensor_zero, LinearMap.zero_apply] at h

/-- On the filtration step `F^a V`, projecting the coaction onto weight `a` after restriction
to the dynamic parabolic agrees with applying the constant coefficient of conjugation to
the coaction of the projected vector. -/
theorem map_cocharacterWeightProj_coact_of_mem_weightFiltration
    (l : H →ₐc[R] LaurentPolynomial R) {q : H →ₗ[R] N}
    (hq : ∀ h ∈ parabolicDefiningHopfIdeal l, q h = 0) {a : ℤ} {v : V}
    (hv : v ∈ l.weightFiltration V a) :
    TensorProduct.map (l.cocharacterWeightProj V a) q (Comodule.coact v) =
      (q ∘ₗ conjugationCoeff l 0).lTensor V (Comodule.coact (l.cocharacterWeightProj V a v)) := by
  refine l.weightFiltration_induction_on hv ?_ ?_
  · intro i hi v hv
    rcases hi.eq_or_lt with rfl | h
    · rw [l.cocharacterWeightProj_of_mem hv]
      simpa only [add_zero] using
        l.map_cocharacterWeightProj_coact_of_mem_cocharacterWeightSpace q hv 0
    · rw [l.cocharacterWeightProj_of_mem_of_ne h.ne hv, map_zero, map_zero]
      exact l.map_cocharacterWeightProj_coact_eq_zero_of_lt hq h hv
  · intro x y hx hy
    simp only [map_add, hx, hy]

/-- **Functionals on the dynamic parabolic preserve the weight filtration.** Let `f` be a linear
functional on `H` that vanishes on the defining ideal of `P(l)`, such as a point of `P(l)` or a
tangent vector to `P(l)` at the identity. Its action `v ↦ ∑ f(v₁) v₀` maps every step `F^a V` of the
weight filtration into itself. -/
theorem convolutionAction_mem_weightFiltration (l : H →ₐc[R] LaurentPolynomial R)
    {f : WithConv (H →ₗ[R] R)} (hf : ∀ h ∈ parabolicDefiningHopfIdeal l, f.ofConv h = 0) {a : ℤ}
    {v : V} (hv : v ∈ l.weightFiltration V a) :
    convolutionAction (M := V) f v ∈ l.weightFiltration V a := by
  refine l.weightFiltration_induction_on hv (fun i hi v hv ↦ ?_) fun x y hx hy ↦ by
    rw [map_add]
    exact add_mem hx hy
  refine l.mem_weightFiltration_iff.mpr fun m hm ↦ ?_
  have h := l.map_cocharacterWeightProj_coact_eq_zero_of_lt hf (hm.trans_le hi) hv
  simpa only [LinearMap.tensorComponent_map, LinearMap.id_comp, map_zero,
    ← convolutionAction_apply] using congrArg (LinearMap.tensorComponent LinearMap.id) h

/-- **Functionals on the dynamic parabolic act on the graded pieces through the limit.** Let `f` be
a linear functional on `H` that vanishes on the defining ideal of `P(l)`, such as a point of `P(l)`
or a tangent vector to `P(l)` at the identity. For `v` in the step `F^a V` of the weight filtration,
the component of weight `a` of the action of `f` on `v` is the action on the component of weight `a`
of `v` of the functional `f ∘ c₀`, where `c₀` is the constant coefficient of universal
conjugation. -/
theorem cocharacterWeightProj_convolutionAction (l : H →ₐc[R] LaurentPolynomial R)
    {f : WithConv (H →ₗ[R] R)} (hf : ∀ h ∈ parabolicDefiningHopfIdeal l, f.ofConv h = 0) {a : ℤ}
    {v : V} (hv : v ∈ l.weightFiltration V a) :
    l.cocharacterWeightProj V a (convolutionAction (M := V) f v) =
      convolutionAction (M := V) (toConv (f.ofConv ∘ₗ conjugationCoeff l 0))
        (l.cocharacterWeightProj V a v) := by
  have h := l.map_cocharacterWeightProj_coact_of_mem_weightFiltration hf hv
  rw [convolutionAction_apply, convolutionAction_apply, ofConv_toConv]
  simpa only [LinearMap.tensorComponent_map, LinearMap.tensorComponent_lTensor,
    LinearMap.id_comp] using congrArg (LinearMap.tensorComponent LinearMap.id) h

/-- **The dynamic parabolic acts on the graded pieces of the weight filtration through the limit.**
For a point `g` of `P(l)` and a vector `v` in the step `F^a V`, the component of weight `a` of
`g · v` is `g₀ · vₐ`, where `g₀` is the limit of `l(t) g l(t)⁻¹` at `t = 0` and `vₐ` is the
component of weight `a` of `v`. -/
theorem cocharacterWeightProj_basePointsRepresentation (l : H →ₐc[R] LaurentPolynomial R)
    (g : parabolic R l) {a : ℤ} {v : V} (hv : v ∈ l.weightFiltration V a) :
    l.cocharacterWeightProj V a (basePointsRepresentation V (g : WithConv (H →ₐ[R] R)) v) =
      basePointsRepresentation V (limit R l g) (l.cocharacterWeightProj V a v) := by
  have hP {g : WithConv (H →ₐ[R] R)} (hg : g ∈ parabolic R l) :
      ∀ h ∈ parabolicDefiningHopfIdeal l, g.ofConv h = 0 := by
    rwa [← quotientPointsSubgroup_parabolicDefiningHopfIdeal,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hg
  rw [basePointsRepresentation_eq_convolutionAction, basePointsRepresentation_eq_convolutionAction,
    l.cocharacterWeightProj_convolutionAction (hP g.property) hv]
  congr 2
  refine WithConv.ext (LinearMap.ext fun h ↦ ?_)
  simp [limit_apply_eq_coeff_conjugate, coeff_conjugate, -conjugate_apply]

/-- **Functionals on the piece of lowest weight are semi-invariant for the dynamic parabolic.** Let
no weight of `V` be below `a`, and let the limit of `l(t) g l(t)⁻¹` at `t = 0` multiply the vectors
of weight `a` by `d(g)`, for `g` in `P(l)`. Then `φ (pₐ (g v)) = d(g) φ (pₐ v)` for every functional
`φ` and every vector `v`. More generally, one can apply any linear map `q` vanishing on the defining
ideal of `P(l)` to the coefficients of the coaction. -/
theorem comp_cocharacterWeightProj_mem_semiInvariantFunctionals
    (l : H →ₐc[R] LaurentPolynomial R) {q : H →ₗ[R] N}
    (hq : ∀ h ∈ parabolicDefiningHopfIdeal l, q h = 0) {a : ℤ}
    (ha : l.weightFiltration V a = ⊤) {d : N}
    (hd : ∀ v ∈ l.cocharacterWeightSpace V a,
      (q ∘ₗ conjugationCoeff l 0).lTensor V (Comodule.coact v) = v ⊗ₜ[R] d)
    (φ : Module.Dual R V) : φ ∘ₗ l.cocharacterWeightProj V a ∈ q.semiInvariantFunctionals d V := by
  refine LinearMap.mem_semiInvariantFunctionals.mpr fun v ↦ ?_
  have hv := l.map_cocharacterWeightProj_coact_of_mem_weightFiltration hq
    (ha ▸ Submodule.mem_top : v ∈ l.weightFiltration V a)
  rw [hd _ (l.cocharacterWeightProj_mem a v)] at hv
  calc q (matrixCoefficient (φ ∘ₗ l.cocharacterWeightProj V a) v)
      = TensorProduct.lid R N
          (TensorProduct.map (φ ∘ₗ l.cocharacterWeightProj V a) q (Comodule.coact v)) := by
        rw [matrixCoefficient_def]
        exact (LinearMap.congr_fun
          (CoassocSimps.lid_comp_map (φ ∘ₗ l.cocharacterWeightProj V a) q)
          (Comodule.coact v)).symm
    _ = φ (l.cocharacterWeightProj V a v) • d := by
        rw [← LinearMap.rTensor_comp_map, LinearMap.comp_apply, hv, LinearMap.rTensor_tmul,
          TensorProduct.lid_tmul]

/-- **The limit of a point of the dynamic unipotent subgroup acts trivially.** Let `q` be a
linear map vanishing on the defining ideal of the dynamic unipotent subgroup `U(l)`, such as the
restriction of functions to a subgroup of `U(l)`. Applying `q` after the constant coefficient of
universal conjugation to the coaction `∑ v₀ ⊗ v₁` of any vector `v` gives `v ⊗ q(1)`: the limit
of `l(t) g l(t)⁻¹` at `t = 0` is the identity for `g` in `U(l)`. -/
theorem lTensor_comp_conjugationCoeff_zero_coact (l : H →ₐc[R] LaurentPolynomial R)
    {q : H →ₗ[R] N} (hq : ∀ h ∈ l.unipotentDefiningHopfIdeal, q h = 0) (v : V) :
    (q ∘ₗ conjugationCoeff l 0).lTensor V (Comodule.coact v) = v ⊗ₜ[R] q 1 := by
  have hq' : q ∘ₗ conjugationCoeff l 0 = q ∘ₗ Algebra.linearMap R H ∘ₗ Coalgebra.counit := by
    ext h
    -- The difference `c₀(h) - ε(h)` lies in the defining ideal of `U(l)`, where `q` vanishes.
    have h₀ : q ((conjugationAlgHom l h).coeff 0 - algebraMap R H (Coalgebra.counit h) +
        algebraMap R H (Coalgebra.counit h)) = q (algebraMap R H (Coalgebra.counit h)) := by
      rw [map_add, hq _ (coeff_conjugationAlgHom_sub_counit_mem_unipotentDefiningHopfIdeal l h),
        zero_add]
    simpa using h₀
  rw [hq', LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply,
    Comodule.lTensor_counit_coact, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
    Algebra.linearMap_apply, map_one]

/-- For a vector `v` of weight `n` and a point `g` of the dynamic unipotent subgroup `U(l)`,
the component of weight `n` of `g · v` is `v`. More generally, projecting the coaction of `v` onto
weight `n` and applying any linear map `q` vanishing on the defining ideal of `U(l)` gives
`v ⊗ q(1)`. -/
theorem map_cocharacterWeightProj_coact_eq_tmul_map_one (l : H →ₐc[R] LaurentPolynomial R)
    {q : H →ₗ[R] N} (hq : ∀ h ∈ l.unipotentDefiningHopfIdeal, q h = 0) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) :
    TensorProduct.map (l.cocharacterWeightProj V n) q (Comodule.coact v) = v ⊗ₜ[R] q 1 := by
  have h := l.map_cocharacterWeightProj_coact_of_mem_cocharacterWeightSpace q hv 0
  rwa [add_zero, lTensor_comp_conjugationCoeff_zero_coact l hq] at h

/-- **The dynamic unipotent subgroup fixes the vectors of highest weight.** Let `v` be a vector of
weight `n` for the cocharacter `l`, where the weight spaces of all weights above `n` are zero, and
let `q` be a linear map vanishing on the defining ideal of the dynamic unipotent subgroup `U(l)`,
such as the restriction of functions to a subgroup of `U(l)`. Applying `q` to the coaction
`∑ v₀ ⊗ v₁` of `v` gives `v ⊗ q(1)`. In particular, the points of `U(l)` fix `v`. -/
theorem lTensor_coact_eq_tmul_map_one_of_forall_cocharacterWeightSpace_eq_bot
    (l : H →ₐc[R] LaurentPolynomial R) {q : H →ₗ[R] N}
    (hq : ∀ h ∈ l.unipotentDefiningHopfIdeal, q h = 0) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n)
    (htop : ∀ m, n < m → l.cocharacterWeightSpace V m = ⊥) :
    q.lTensor V (Comodule.coact v) = v ⊗ₜ[R] q 1 := by
  -- Compare the components of every weight `m` of the two sides.
  refine l.eq_of_forall_rTensor_cocharacterWeightProj_eq V fun m ↦ ?_
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, LinearMap.rTensor_tmul]
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · -- Below the weight of `v`, the dynamic parabolic preserves the weight filtration.
    rw [l.map_cocharacterWeightProj_coact_eq_zero_of_lt
        (fun h hh ↦ hq h (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l hh)) hmn hv,
      l.cocharacterWeightProj_of_mem_of_ne hmn.ne hv, TensorProduct.zero_tmul]
  · -- At the weight of `v`, the dynamic unipotent subgroup acts trivially on the graded piece.
    rw [l.map_cocharacterWeightProj_coact_eq_tmul_map_one hq hv, l.cocharacterWeightProj_of_mem hv]
  · -- Above the weight of `v`, the weight space is zero.
    have h₀ : l.cocharacterWeightProj V m = 0 := by
      rw [← LinearMap.range_eq_bot, range_cocharacterWeightProj, htop m hmn]
    simp [h₀]

/-- **The dynamic unipotent subgroup fixes the vectors of its stable lines.** Let `v` be a vector of
a representation over a field, with coaction `∑ v₀ ⊗ v₁`, and let `q` be a linear map vanishing on
the defining ideal of the dynamic unipotent subgroup `U(l)`, such as the restriction of functions to
a subgroup of `U(l)`. If `∑ v₀ ⊗ q(v₁) = v ⊗ d` for some `d`, then `∑ v₀ ⊗ q(v₁) = v ⊗ q(1)`.

This fails over a ring with nilpotent elements: over `k[ε]`, the matrix `[[1, x], [0, 1]]` sends
`(1, ε)` to `(1 + ε x) (1, ε)`. -/
theorem lTensor_coact_eq_tmul_map_one_of_eq_tmul {k H V N : Type*} [Field k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup V] [Module k V] [Comodule k H V] [AddCommMonoid N] [Module k N]
    (l : H →ₐc[k] LaurentPolynomial k) {q : H →ₗ[k] N}
    (hq : ∀ h ∈ l.unipotentDefiningHopfIdeal, q h = 0) {v : V} {d : N}
    (hd : q.lTensor V (Comodule.coact v) = v ⊗ₜ[k] d) :
    q.lTensor V (Comodule.coact v) = v ⊗ₜ[k] q 1 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  -- Let `n` be the lowest weight at which `v` has a nonzero component.
  obtain ⟨n, hn, hvn⟩ := l.exists_cocharacterWeightProj_ne_zero_and_mem_weightFiltration hv
  -- `U(l)` raises weights, so it fixes the component of weight `n`; compare with `v ⊗ d`.
  have h := l.map_cocharacterWeightProj_coact_of_mem_weightFiltration
    (fun h hh ↦ hq h (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l hh)) hvn
  rw [l.lTensor_comp_conjugationCoeff_zero_coact hq, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply, hd, LinearMap.rTensor_tmul] at h
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hn
  have hdq : d = q 1 := by
    simpa [hφ] using congrArg (TensorProduct.lid k N ∘ φ.rTensor N) h
  rw [hd, hdq]

end BialgHom
