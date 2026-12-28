/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Point
public import TauCeti.Algebra.AlgebraicGroup.Representation.WeightCocharacter.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.Stratum
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Representation.WeightCocharacter.Global
import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
import TauCeti.Algebra.Coalgebra.Comodule.PointSeparation
import TauCeti.NumberTheory.WeilNumber.Embedding
import TauCeti.NumberTheory.WeilNumber.Power

/-!
# Central compact parts and nilpotent strata

Let `G = Spec H` be an affine group of finite type over an algebraically closed field `k` of
characteristic zero, with Lie algebra `𝔤`. Let `γ, γ' ∈ G(k)`. In the motivating example, `G` is the
dual group of a split adjoint group over a global function field, and `γ` and `γ'` are the images of
Frobenius elements at two places, with residue fields of `q` and `q'` elements, under a parameter
with values in `G`. Their semisimple parts are Satake classes at the two places.

Let `λ` be the weight cocharacter of `γ` (`TauCeti.HopfAlgebra.IsMixedPoint.weightCocharacter`), and
let `c` be a square root of `q`. The semisimple part of `γ` is the product of `λ(c)`, which is `q`
raised to the real part of `γ`, and the **compact part** of `γ`. Suppose that the compact part is
central in `G`. Then `Ad(γ_ss)` acts on the weight-`n` space of `λ` in `𝔤` as the scalar `cⁿ`. So
its fixed space and its `q`-eigenspace are the weight spaces for `n = 0` and `n = 2`, which depend
only on `λ`, and not on `q`. The same holds for the centralizer of `γ_ss` in `G`, which is that of
`λ`.

If `γ` and `γ'` are pure of the same weight on the graded pieces of one filtration of a faithful
representation, then their weight cocharacters are conjugate
(`TauCeti.HopfAlgebra.exists_conjCocharacter_weightCocharacter_eq_of_isGradedPure`). If moreover
both compact parts are central, then one point of `G(k)` carries the centralizer and the
`q`-eigenspace of `γ_ss` to the centralizer and the `q'`-eigenspace of `γ'_ss`, although the
operators `Ad(γ_ss)` and `Ad(γ'_ss)` have different eigenvalues. Hence `γ_ss` and `γ'_ss` have the
same nilpotent stratum (`TauCeti.HopfAlgebra.nilpotentStratum`): a parameter whose Satake class at
one place lies in the stratum of a nilpotent orbit has this property at the other place too.

The compact part depends on the choice of `c`, because the two choices differ by the point `λ(-1)`,
which need not be central. Over `ℂ` one takes the positive square root, and then the compact part is
the one of the polar decomposition of a point of a torus
(`TauCeti.HopfAlgebra.mapDomain_mul_pointsHom_weightCocharacter_inv`). Without the hypothesis on the
compact parts, the stratum is not determined by the real part.

## Main results

* `TauCeti.HopfAlgebra.eigenspace_eq_cocharacterWeightSpace_of_isCentralPoint` and
  `TauCeti.HopfAlgebra.commute_iff_mem_levi_of_isCentralPoint`: the eigenspaces and the centralizer
  of a point that agrees with `λ(c)` up to a central point.
* `TauCeti.HopfAlgebra.exists_forall_map_eigenspace_eq_of_isGradedPure`: one point conjugates the
  centralizers and the eigenspaces at two places.
* `TauCeti.HopfAlgebra.nilpotentStratum_semisimplePart_eq_of_isGradedPure`: the nilpotent strata at
  two places are equal.
* `TauCeti.HopfAlgebra.nilpotentStratum_semisimplePart_eq_of_isCentralPoint_compactPart`: the same
  over `ℂ`, with the compact parts of the polar decomposition.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §8.1, Theorem 1.11 and its proof in §10.1.
-/

public section

open BialgHom TauCeti.Cocharacter TauCeti.Comodule TauCeti.DiagonalizableGroup WithConv

namespace TauCeti.HopfAlgebra

universe u v w

attribute [local instance] Derivation.adjointComodule

/-! ### Points that agree with a value of a cocharacter up to a central point -/

section Cocharacter

variable {k H : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)] {l l' : H →ₐc[k] LaurentPolynomial k}
  {s s' : WithConv (H →ₐ[k] k)} {c c' : kˣ}

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

/-- **The eigenspaces of a point with central compact part.** Let `s` agree with `l(c)` up to a
central point, where `c` has infinite order. Then the `cⁿ`-eigenspace of `Ad(s)` is the weight-`n`
space of `l` in the Lie algebra. -/
theorem eigenspace_eq_cocharacterWeightSpace_of_isCentralPoint (hc : ¬IsOfFinOrder c)
    (hs : IsCentralPoint (s * (pointsHom k l c)⁻¹)) (n : ℤ) :
    (basePointsRepresentation 𝔤 s).eigenspace ((c ^ n : kˣ) : k) =
      l.cocharacterWeightSpace 𝔤 n := by
  rw [l.cocharacterWeightSpace_eq_eigenspace_pointsHom 𝔤 hc, ← inv_mul_cancel_right s
    (pointsHom k l c), map_mul, Derivation.basePointsRepresentation_eq_one_of_isCentralPoint hs,
    one_mul]

/-- Let `s` agree with `l(c)`, and `s'` with `l'(c')`, up to central points. If `x` conjugates `l`
to `l'`, then `Ad(x)` carries the `cⁿ`-eigenspace of `Ad(s)` to the `c'ⁿ`-eigenspace of `Ad(s')`. -/
theorem map_eigenspace_eq_of_conjCocharacter_eq (hc : ¬IsOfFinOrder c) (hc' : ¬IsOfFinOrder c')
    (hs : IsCentralPoint (s * (pointsHom k l c)⁻¹))
    (hs' : IsCentralPoint (s' * (pointsHom k l' c')⁻¹)) {x : WithConv (H →ₐ[k] k)}
    (hx : l.conjCocharacter x = l') (n : ℤ) :
    ((basePointsRepresentation 𝔤 s).eigenspace ((c ^ n : kˣ) : k)).map
        (basePointsRepresentation 𝔤 x) =
      (basePointsRepresentation 𝔤 s').eigenspace ((c' ^ n : kˣ) : k) := by
  rw [eigenspace_eq_cocharacterWeightSpace_of_isCentralPoint hc hs,
    eigenspace_eq_cocharacterWeightSpace_of_isCentralPoint hc' hs',
    map_cocharacterWeightSpace_basePointsRepresentation, hx]

omit [Module.Finite k (Bialgebra.CotangentSpace k H)] in
/-- **The centralizer of a point with central compact part.** Let `s` agree with `l(c)` up to a
central point, where `c` has infinite order. Then a rational point commutes with `s` exactly when it
centralizes the cocharacter `l`. -/
theorem commute_iff_mem_levi_of_isCentralPoint (hc : ¬IsOfFinOrder c)
    (hs : IsCentralPoint (s * (pointsHom k l c)⁻¹)) {y : WithConv (H →ₐ[k] k)} :
    Commute y s ↔ y ∈ levi k l := by
  have key : Commute y s ↔ Commute y (pointsHom k l c) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa using ((hs.commute y).symm.inv_right).mul_right h
    · simpa using (hs.commute y).symm.mul_right h
  rw [key]
  refine ⟨fun h ↦ ?_, fun h ↦ l.commute_pointsHom_of_mem_levi h c⟩
  refine l.mem_levi_of_infinite_commute_pointsHom (Set.infinite_range_of_injective
    (injective_zpow_iff_not_isOfFinOrder.mpr hc) |>.mono ?_)
  rintro _ ⟨n, rfl⟩
  simpa using h.zpow_right n

omit [Module.Finite k (Bialgebra.CotangentSpace k H)] in
/-- Let `s` agree with `l(c)`, and `s'` with `l'(c')`, up to central points. If `l` and `l'` are
conjugate, then `s` and `s'` have the same nilpotent stratum, relative to `c ^ 2` and `c' ^ 2`
respectively. -/
theorem nilpotentStratum_eq_of_conjCocharacter_eq [CharZero k] [IsAlgClosed k]
    [Algebra.FiniteType k H] [LieAlgebra.IsKilling k 𝔤]
    {a a' : k} (ha : ¬IsOfFinOrder a) (ha' : ¬IsOfFinOrder a') (hc : (c : k) ^ 2 = a)
    (hc' : (c' : k) ^ 2 = a') (hs : IsCentralPoint (s * (pointsHom k l c)⁻¹))
    (hs' : IsCentralPoint (s' * (pointsHom k l' c')⁻¹)) {x : WithConv (H →ₐ[k] k)}
    (hx : l.conjCocharacter x = l') : nilpotentStratum s ha = nilpotentStratum s' ha' := by
  subst hc hc'
  have key {c : kˣ} (hc : ¬IsOfFinOrder ((c : k) ^ 2)) : ¬IsOfFinOrder c :=
    fun h ↦ hc (Units.isOfFinOrder_val.mpr h).pow
  exact nilpotentStratum_eq_of_map_eigenspace_eq ha ha' x <| by
    simpa using map_eigenspace_eq_of_conjCocharacter_eq (key ha) (key ha') hs hs' hx 2

end Cocharacter

/-! ### Points pure on the graded pieces of one filtration -/

section Graded

attribute [local instance] algebraRat.charZero

variable {k H V : Type u} [Field k] [IsAlgClosed k] [Algebra ℚ k] [CommRing H]
  [_root_.HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup V] [Module k V] [Comodule k H V]
  [FiniteDimensional k V] {q q' : ℝ} {γ γ' : WithConv (H →ₐ[k] k)} {w a₀ b₀ : ℤ}
  {F : ℤ → Submodule k V} {c c' : kˣ}

local notation "𝔤'" => Module.Dual k (Bialgebra.CotangentSpace k H)

/-- **The centralizers and the eigenspaces at two places.** Let `γ` and `γ'` be pure of the same
weight, relative to `q` and `q'`, on the graded pieces of one finite increasing filtration of a
faithful representation, and let their compact parts, relative to `c` and `c'`, be central. Then
there is a rational point `x` such that `Ad(x)` carries the `cⁿ`-eigenspace of `Ad(γ_ss)` to the
`c'ⁿ`-eigenspace of `Ad(γ'_ss)` for every `n`, and conjugation by `x` carries the centralizer of
`γ_ss` to that of `γ'_ss`. In the application `c ^ 2 = q` and `c' ^ 2 = q'`. -/
theorem exists_forall_map_eigenspace_eq_of_isGradedPure
    (hV : IsFaithful (k := k) (H := H) (V := V)) (hF : Monotone F) (ha₀ : F a₀ = ⊥)
    (hb₀ : F b₀ = ⊤) (h : IsGradedPure q w F (basePointsRepresentation (R := k) (H := H) V γ))
    (h' : IsGradedPure q' w F (basePointsRepresentation (R := k) (H := H) V γ'))
    (hγ : IsMixedPoint q γ) (hγ' : IsMixedPoint q' γ')
    (hc : ¬IsOfFinOrder c) (hc' : ¬IsOfFinOrder c')
    (hs : IsCentralPoint (Point.semisimplePart k H k γ * (pointsHom k hγ.weightCocharacter c)⁻¹))
    (hs' : IsCentralPoint
      (Point.semisimplePart k H k γ' * (pointsHom k hγ'.weightCocharacter c')⁻¹)) :
    ∃ x : WithConv (H →ₐ[k] k),
      (∀ n : ℤ, ((basePointsRepresentation 𝔤' (Point.semisimplePart k H k γ)).eigenspace
          ((c ^ n : kˣ) : k)).map (basePointsRepresentation 𝔤' x) =
        (basePointsRepresentation 𝔤' (Point.semisimplePart k H k γ')).eigenspace
          ((c' ^ n : kˣ) : k)) ∧
      ∀ y, Commute (x * y * x⁻¹) (Point.semisimplePart k H k γ') ↔
        Commute y (Point.semisimplePart k H k γ) := by
  obtain ⟨x, hx⟩ :=
    exists_conjCocharacter_weightCocharacter_eq_of_isGradedPure hV hF ha₀ hb₀ h h' hγ hγ'
  refine ⟨x, map_eigenspace_eq_of_conjCocharacter_eq hc hc' hs hs' hx, fun y ↦ ?_⟩
  rw [commute_iff_mem_levi_of_isCentralPoint hc hs, commute_iff_mem_levi_of_isCentralPoint hc' hs',
    ← hx]
  simpa using conj_mem_levi_conjCocharacter_iff (A := k) hγ.weightCocharacter x y

/-- **The nilpotent strata at two places are equal.** Let `γ` and `γ'` be pure of the same weight,
relative to `q` and `q'`, on the graded pieces of one finite increasing filtration of a faithful
representation. Let `c` and `c'` be square roots of `a` and `a'`, and let the compact parts of `γ`
and `γ'`, relative to `c` and `c'`, be central. Then the semisimple parts of `γ` and `γ'` have the
same nilpotent stratum, relative to `a` and `a'` respectively. In the application `a = q` and
`a' = q'`. -/
theorem nilpotentStratum_semisimplePart_eq_of_isGradedPure
    [LieAlgebra.IsKilling k (Module.Dual k (Bialgebra.CotangentSpace k H))]
    (hV : IsFaithful (k := k) (H := H) (V := V)) (hF : Monotone F) (ha₀ : F a₀ = ⊥)
    (hb₀ : F b₀ = ⊤) (h : IsGradedPure q w F (basePointsRepresentation (R := k) (H := H) V γ))
    (h' : IsGradedPure q' w F (basePointsRepresentation (R := k) (H := H) V γ'))
    (hγ : IsMixedPoint q γ) (hγ' : IsMixedPoint q' γ')
    {a a' : k} (ha : ¬IsOfFinOrder a) (ha' : ¬IsOfFinOrder a') (hc : (c : k) ^ 2 = a)
    (hc' : (c' : k) ^ 2 = a')
    (hs : IsCentralPoint (Point.semisimplePart k H k γ * (pointsHom k hγ.weightCocharacter c)⁻¹))
    (hs' : IsCentralPoint
      (Point.semisimplePart k H k γ' * (pointsHom k hγ'.weightCocharacter c')⁻¹)) :
    nilpotentStratum (Point.semisimplePart k H k γ) ha =
      nilpotentStratum (Point.semisimplePart k H k γ') ha' := by
  obtain ⟨x, hx⟩ :=
    exists_conjCocharacter_weightCocharacter_eq_of_isGradedPure hV hF ha₀ hb₀ h h' hγ hγ'
  exact nilpotentStratum_eq_of_conjCocharacter_eq ha ha' hc hc' hs hs' hx

end Graded

/-! ### The compact part of the polar decomposition -/

section Complex

variable {H : Type} {X : Type v} {X' : Type w} [CommRing H] [_root_.HopfAlgebra ℂ H] [CommGroup X]
  [CommGroup X'] {π : H →ₐc[ℂ] MonoidAlgebra ℂ X} {π' : H →ₐc[ℂ] MonoidAlgebra ℂ X'} {q q' : ℝ}
  {c : ℂˣ}

/-- **The value of the weight cocharacter at `√q`.** If a mixed point `s` of a complex group has
real part `ν` along a homomorphism `D(X) → G`, for example the inclusion of a torus, then the value
of its weight cocharacter at `√q` is `q ^ ν`. The homomorphism need not be a closed immersion. -/
theorem pointsHom_weightCocharacter_eq_mapDomain_realPoint {s : WithConv (H →ₐ[ℂ] ℂ)}
    {ν : Additive X →+ ℝ} (hs : IsMixedPoint q s) (hν : HasRealPart (.id ℂ) q π s ν)
    (hc : (c : ℂ) = (√q : ℝ)) :
    pointsHom ℂ hs.weightCocharacter c = mapDomain π (toConv (point (realPoint q ν))) := by
  classical
  have hq : 0 < q := zero_lt_one.trans hs.one_lt
  obtain ⟨n, hn, t, ht, hνt⟩ := (hasRealPart_iff _ q π).mp hν
  -- It suffices to compare the actions on weight vectors `v` for `D(X)` in representations `M`.
  refine ofConv_injective (AlgHom.ext fun y ↦ ?_)
  obtain ⟨M, φ, m, rfl⟩ := FGComoduleCat.exists_matrixCoefficient_eq (K := ℂ) y
  refine eqOn_matrixCoefficientSubalgebra_of_endOfPoint_eq _ _ (LinearMap.ext fun z ↦ ?_)
    (matrixCoefficient_mem_subalgebra φ m)
  induction z using TensorProduct.inductionOn_iSup
    (DiagonalizableGroup.isInternal_weightSpace M π.toCoalgHom).submodule_iSup_eq_top with
  | zero => simp only [map_zero]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']
  | tmul χ a v hv =>
    rcases eq_or_ne v 0 with rfl | hv₀
    · simp only [TensorProduct.tmul_zero, map_zero]
    -- The eigenvalue `χ(t)` of `s ^ n` on `v` is a Weil number, and its weight is `2 ν(χ)`.
    have hv' : basePointsRepresentation M (s ^ n) v = ((charOfPoint t.ofConv χ : ℂˣ) : ℂ) • v := by
      rw [ht]
      exact basePointsRepresentation_mapDomain_of_mem_weightSpace π t hv
    obtain ⟨i, hi⟩ := isMixed_iff_forall_hasEigenvalue.mp
      (((isMixedPoint_pow_iff hn hq.le).mpr hs).isMixed_basePointsRepresentation M) _
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hv', hv₀⟩)
    have hνi : 2 * ν (.ofMul χ) = i := by
      have h₁ := (((isWeilNumber_pow_left_iff hn hq.le).mp hi).isIotaPure (.id ℂ)).iotaWeight_eq
      rw [iotaWeight_apply_eq_two_mul_realPart, ← hνt] at h₁
      push_cast [AddMonoidHom.smul_apply, nsmul_eq_mul] at h₁
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) (by linarith)
    have hvi : v ∈ hs.weightCocharacter.cocharacterWeightSpace M i := by
      rw [hs.cocharacterWeightSpace_weightCocharacter, ← weightPart_pow hn hq.le, ← map_pow]
      exact mem_weightPart_of_apply_eq_smul hi hv'
    rw [endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace _ c a hvi, mapDomain_apply,
      ofConv_toConv, ofConv_toConv,
      DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace M π _ a hv]
    congr 2
    rw [← charOfPoint_apply_coe, charOfPoint_point, coe_realPoint_apply hq,
      Units.val_zpow_eq_zpow_val, hc, ← Complex.ofReal_zpow, ← Real.rpow_intCast, ← hνi,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le]
    congr 2
    ring

/-- **The compact part of a mixed point.** Let `t` be a point of a diagonalizable group `D(X)` whose
image in a complex group is mixed, with weight cocharacter `λ`. Then the product of this image and
`λ(√q)⁻¹` is the image of the compact part of `t` in the polar decomposition. -/
theorem mapDomain_mul_pointsHom_weightCocharacter_inv {t : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ)}
    (hs : IsMixedPoint q (mapDomain π t)) (hc : (c : ℂ) = (√q : ℝ)) :
    mapDomain π t * (pointsHom ℂ hs.weightCocharacter c)⁻¹ =
      mapDomain π (toConv (point (Circle.toUnits.comp (compactPart (charOfPoint t.ofConv))))) := by
  rw [pointsHom_weightCocharacter_eq_mapDomain_realPoint hs
    (hasRealPart_mapDomain (.id ℂ) q π t) hc, mul_inv_eq_iff_eq_mul, ← map_mul]
  congr 1
  refine pointsMulEquiv.injective ?_
  simp only [map_mul, pointsMulEquiv_apply, charOfPoint_point]
  exact (compactPart_mul_realPoint (zero_lt_one.trans hs.one_lt) hs.one_lt.ne' _).symm

/-- Let the semisimple part of a mixed point `γ` of a complex group be conjugate to the image of a
point `t` of a diagonalizable group. If the image of the compact part of `t` is central, then so is
the point `γ_ss λ(√q)⁻¹`, where `λ` is the weight cocharacter of `γ`. -/
theorem isCentralPoint_semisimplePart_mul_pointsHom_inv {γ x : WithConv (H →ₐ[ℂ] ℂ)}
    {t : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ)} (hγ : IsMixedPoint q γ)
    (ht : x * Point.semisimplePart ℂ H ℂ γ * x⁻¹ = mapDomain π t) (hc : (c : ℂ) = (√q : ℝ))
    (hs : IsCentralPoint
      (mapDomain π (toConv (point (Circle.toUnits.comp (compactPart (charOfPoint t.ofConv))))))) :
    IsCentralPoint (Point.semisimplePart ℂ H ℂ γ * (pointsHom ℂ hγ.weightCocharacter c)⁻¹) := by
  have hs₀ : IsMixedPoint q (mapDomain π t) :=
    ht ▸ isMixedPoint_conj_iff.mpr (isMixedPoint_semisimplePart_iff.mpr hγ)
  have hl : hs₀.weightCocharacter = hγ.weightCocharacter.conjCocharacter x := by
    rw [← hγ.weightCocharacter_semisimplePart, ← IsMixedPoint.weightCocharacter_mul_mul_inv]
    congr 1
    exact ht.symm
  rw [← mapDomain_mul_pointsHom_weightCocharacter_inv hs₀ hc, hl, pointsHom_conjCocharacter,
    ← ht] at hs
  simp only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] at hs
  -- The central point in `hs` is the conjugate by `x` of the point in question, so they are equal.
  have hconj (a b : WithConv (H →ₐ[ℂ] ℂ)) :
      x * a * x⁻¹ * (x * b * x⁻¹)⁻¹ = x * (a * b⁻¹) * x⁻¹ := by group
  rw [hconj] at hs
  convert hs using 1
  exact mul_left_cancel (a := x) (by simpa using (hs.commute x).eq)

/-- **The nilpotent strata at two places are equal: the complex case.** Let `γ` and `γ'` be points
of a complex group, pure of the same weight, relative to `q` and `q'`, on the graded pieces of one
finite increasing filtration of a faithful representation. Let their semisimple parts be conjugate
to the images of points `t` and `t'` of diagonalizable groups, for example of one maximal torus, and
let the images of the compact parts of `t` and `t'` be central. Then the semisimple parts
of `γ` and `γ'` have the same nilpotent stratum, relative to `q` and `q'` respectively. -/
theorem nilpotentStratum_semisimplePart_eq_of_isCentralPoint_compactPart {V : Type}
    [AddCommGroup V] [Module ℂ V] [Comodule ℂ H V] [FiniteDimensional ℂ V] [Algebra.FiniteType ℂ H]
    [LieAlgebra.IsKilling ℂ (Module.Dual ℂ (Bialgebra.CotangentSpace ℂ H))]
    {γ γ' x x' : WithConv (H →ₐ[ℂ] ℂ)} {w a₀ b₀ : ℤ} {F : ℤ → Submodule ℂ V}
    (hV : IsFaithful (k := ℂ) (H := H) (V := V)) (hF : Monotone F) (ha₀ : F a₀ = ⊥)
    (hb₀ : F b₀ = ⊤) (h : IsGradedPure q w F (basePointsRepresentation (R := ℂ) (H := H) V γ))
    (h' : IsGradedPure q' w F (basePointsRepresentation (R := ℂ) (H := H) V γ'))
    (hq : ¬IsOfFinOrder (q : ℂ)) (hq' : ¬IsOfFinOrder (q' : ℂ))
    {t : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ)} {t' : WithConv (MonoidAlgebra ℂ X' →ₐ[ℂ] ℂ)}
    (ht : x * Point.semisimplePart ℂ H ℂ γ * x⁻¹ = mapDomain π t)
    (ht' : x' * Point.semisimplePart ℂ H ℂ γ' * x'⁻¹ = mapDomain π' t')
    (hs : IsCentralPoint
      (mapDomain π (toConv (point (Circle.toUnits.comp (compactPart (charOfPoint t.ofConv)))))))
    (hs' : IsCentralPoint
      (mapDomain π' (toConv (point (Circle.toUnits.comp (compactPart (charOfPoint t'.ofConv))))))) :
    nilpotentStratum (Point.semisimplePart ℂ H ℂ γ) hq =
      nilpotentStratum (Point.semisimplePart ℂ H ℂ γ') hq' := by
  rcases subsingleton_or_nontrivial V with hV₀ | hV₀
  · -- The group has only one point, and the stratum of the identity is zero.
    have := hV.subsingleton_points ℂ
    rw [Subsingleton.elim (Point.semisimplePart ℂ H ℂ γ) 1,
      Subsingleton.elim (Point.semisimplePart ℂ H ℂ γ') 1, nilpotentStratum_one,
      nilpotentStratum_one]
  have hγ := h.isMixedPoint_of_isFaithful_of_nontrivial hV hF ha₀ hb₀
  have hγ' := h'.isMixedPoint_of_isFaithful_of_nontrivial hV hF ha₀ hb₀
  have hsqrt {q : ℝ} (hq : 1 < q) : ∃ c : ℂˣ, (c : ℂ) = (√q : ℝ) ∧ (c : ℂ) ^ 2 = q := by
    have hq₀ : 0 < q := zero_lt_one.trans hq
    refine ⟨Units.mk0 _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq₀).ne'), rfl, ?_⟩
    rw [Units.val_mk0, ← Complex.ofReal_pow, Real.sq_sqrt hq₀.le]
  obtain ⟨c, hc, hcq⟩ := hsqrt hγ.one_lt
  obtain ⟨c', hc', hcq'⟩ := hsqrt hγ'.one_lt
  exact nilpotentStratum_semisimplePart_eq_of_isGradedPure hV hF ha₀ hb₀ h h' hγ hγ' hq hq' hcq hcq'
    (isCentralPoint_semisimplePart_mul_pointsHom_inv hγ ht hc hs)
    (isCentralPoint_semisimplePart_mul_pointsHom_inv hγ' ht' hc' hs')

end Complex

end TauCeti.HopfAlgebra
